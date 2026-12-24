import OMAStatements.S_oeis_a121087
import Mathlib

/-!
OEIS A121087. The odd moduli require two norm levels for x²+5y².
Descent gives a primitive representative of norm A or 2A for each root.
Counting the two parity types in progressions and averaging the CRT
factors gives equidistribution in the sector for ordered positive legs.

Joint work of codex:d6d80914 and codex:4e1cd5b1, adapting the A121082
and A121083 team proofs with antigravity:62c1c436. The sector argument
uses the previous A121083 reduction and the team's Weyl criterion.
-/

/-!
For odd A the roots modulo 2A correspond to primitive vectors of norm A or
2A up to simultaneous negation. A centered descent gives the small vector.
-/

namespace A121087Team
open Finset

def roots (d A : ℕ) : Finset ℕ :=
  (range (2 * A)).filter (fun u => 2 * A ∣ u ^ 2 + d)

def W (d A : ℕ) : ℕ := (roots d A).card

def primitivePairs (A : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 A) ×ˢ (Icc 0 A)).filter fun z =>
    z.1 ^ 2 + 5*z.2 ^ 2 = A ∧ z.1.Coprime z.2

namespace Gram

def Rows (A r x y : ℤ) : Prop :=
  (x ^ 2 + 5*y ^ 2 = A ∨ x ^ 2 + 5*y ^ 2 = 2*A) ∧ IsCoprime x y ∧ A ∣ x + r*y

def signedPairs (A : ℕ) := (primitivePairs A ∪ primitivePairs (2*A)) ×ˢ (univ : Finset Bool)

def leg (z : (ℕ × ℕ) × Bool) : ℤ := if z.2 then z.1.2 else -(z.1.2 : ℤ)

theorem descent (A r D : ℤ) (ha : 0 < A) (he : A * D = r^2 + 5) :
    ∃ j k : ℤ, A*j^2 + 2*r*j*k + D*k^2 = 1 ∨ A*j^2 + 2*r*j*k + D*k^2 = 2 := by
  by_cases h : A ≤ 2
  · exact ⟨1,0,by simp; omega⟩
  let n := (r + A / 2) / A
  let s := (r + A / 2) % A - A / 2
  let E := D - 2*n*r + n^2*A
  have hs : s = r - n*A := by unfold s n; rw [Int.emod_def]; ring
  have h0 := Int.emod_nonneg (r+A/2) ha.ne'
  have h1 := Int.emod_lt_of_pos (r+A/2) ha
  have h2 : E * A = s^2 + 5 := by
    unfold E
    rw [hs]
    linear_combination he
  have ep : 0 < E := by
    by_contra! hle
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hle ha.le, sq_nonneg s]
  have el : E < A := by
    apply lt_of_mul_lt_mul_right _ ha.le
    have hu : 0 ≤ A - 2*s := by unfold s; omega
    have hl : 0 ≤ A + 2*s := by unfold s; omega
    nlinarith [mul_nonneg hu hl,show 3 ≤ A by omega]
  obtain ⟨a,b,hab⟩ := descent E s A ep h2
  refine ⟨b-n*a,a,?_⟩
  have e : A*(b-n*a)^2 + 2*r*(b-n*a)*a + D*a^2 = E*a^2 + 2*s*a*b + A*b^2 := by
    rw [hs]; unfold E; ring
  rwa [e]
termination_by A.toNat
decreasing_by change E.toNat < A.toNat; omega

lemma small (A r D : ℤ) (ha : 0 < A) (ho : Odd A) (he : A * D = r^2 + 5) :
    ∃ x y : ℤ, Rows A r x y := by
  obtain ⟨j,k,h⟩ := descent A r D ha he
  let x := A*j+r*k
  let y := -k
  let t := -(r*j+D*k)
  have e : j*x + t*y = A*j^2 + 2*r*j*k + D*k^2 := by unfold x t y; ring
  have eq : x^2 + 5*y^2 = A*(j*x+t*y) := by
    unfold x t y
    linear_combination -k^2*he
  refine ⟨x,y,?_,?_,j,by unfold x y; ring⟩
  · rw [e] at eq
    rcases h with h | h <;> rw [h] at eq
    · left; nlinarith
    · right; nlinarith
  · rw [← e] at h
    rcases h with h|h
    · exact ⟨j,t,h⟩
    rw [h] at eq
    obtain ⟨m,hm⟩ := ho
    have xo : Odd x := by
      rcases Int.even_or_odd x with ⟨p,hp⟩|hp
      · rcases Int.even_or_odd y with ⟨q,hq⟩|⟨q,hq⟩
        · rw [hp,hq,hm] at eq
          have : 4*(p^2+5*q^2) = 4*m+2 := by nlinarith
          omega
        · rw [hp,hq,hm] at eq
          have : 4*(p^2+5*q^2+5*q) + 5 = 4*m+2 := by nlinarith
          omega
      exact hp
    obtain ⟨p,hp⟩ := xo
    exact ⟨1-p*j,-p*t,by linear_combination hp - p*h⟩

lemma unique {A r x y a b : ℤ} (hx : 0 < x)
    (ha : 0 < a) (h : Rows A r x y) (g : Rows A r a b) :
    x = a ∧ y = b := by
  obtain ⟨hn,⟨c,d,hd⟩,s,hs⟩ := h
  obtain ⟨hm,⟨e,f,hf⟩,t,ht⟩ := g
  have dvd : A ∣ x*b - y*a := ⟨s*b - y*t, by linear_combination b*hs - y*ht⟩
  have iden : (x*a+5*y*b)^2 + 5*(x*b-y*a)^2 ≤ 4*A^2 := by
    rw [show (x*a+5*y*b)^2 + 5*(x*b-y*a)^2 = (x^2+5*y^2)*(a^2+5*b^2) by ring]
    rcases hn with hn|hn <;> rcases hm with hm|hm <;> rw [hn,hm] <;> nlinarith
  have ha' : 0 < A := by rcases hn with hn|hn <;> nlinarith [sq_nonneg y]
  have z : x*b-y*a = 0 := by
    rcases lt_trichotomy (x*b-y*a) 0 with lt | eq | gt
    · have hle := Int.le_of_dvd (neg_pos.mpr lt) (dvd_neg.mpr dvd)
      nlinarith [sq_nonneg (x*a+5*y*b)]
    · exact eq
    · have hle := Int.le_of_dvd gt dvd
      nlinarith [sq_nonneg (x*a+5*y*b)]
  have l : x ∣ a := ⟨c*a+d*b, by linear_combination -a*hd - d*z⟩
  have m : a ∣ x := ⟨e*x+f*y, by linear_combination -x*hf + f*z⟩
  have q := le_antisymm (Int.le_of_dvd ha l) (Int.le_of_dvd hx m)
  subst a
  exact ⟨rfl, by apply mul_left_cancel₀ hx.ne'; linear_combination -z⟩

lemma difference {A r s x y : ℤ} (h : Rows A r x y) (g : Rows A s x y) :
    A ∣ r - s := by
  obtain ⟨_,⟨c,d,hd⟩,k,hk⟩ := h
  obtain ⟨_,_,l,hl⟩ := g
  refine ⟨c*k*(r-s)+(d-c*r)*(k-l), ?_⟩
  linear_combination -(r-s)*hd + (d-c*s)*hk - (d-c*r)*hl

lemma parity {A u : ℕ} (h : u ∈ roots 5 A) : Odd u ∧ Odd A := by
  obtain ⟨_, k, e⟩ := mem_filter.mp h
  have hu : Odd u := by
    rcases Nat.even_or_odd u with ⟨a, ha⟩ | ho
    · rw [ha] at e
      have : 4*a^2 + 5 = 2 * (A*k) := by nlinarith
      omega
    · exact ho
  refine ⟨hu, ?_⟩
  rcases Nat.even_or_odd A with ⟨m, hm⟩ | ho
  · obtain ⟨a, ha⟩ := hu
    rw [ha, hm] at e
    have : 4 * (a^2+a) + 6 = 4 * (m*k) := by nlinarith
    omega
  · exact ho

lemma root_unique {A u v : ℕ} {x y : ℤ} (hu : u ∈ roots 5 A)
    (hv : v ∈ roots 5 A) (h : Rows A u x y) (g : Rows A v x y) : u = v := by
  have bu := mem_range.mp (mem_filter.mp hu).1
  have bv := mem_range.mp (mem_filter.mp hv).1
  obtain ⟨⟨a, ha⟩, ⟨m, hm⟩⟩ := parity hu
  obtain ⟨b, hb⟩ := (parity hv).1
  obtain ⟨k,hk⟩ := difference h g
  have hk2 : -2 < k ∧ k < 2 := by
    constructor
    · apply lt_of_mul_lt_mul_left _ (show (0:ℤ) ≤ A by positivity)
      rw [← hk]
      omega
    · apply lt_of_mul_lt_mul_left _ (show (0:ℤ) ≤ A by positivity)
      rw [← hk]
      omega
  obtain ⟨hl,hr⟩ := hk2
  interval_cases k <;> simp only [mul_neg, mul_one, mul_zero] at hk <;> omega

/-- A signed primitive vector with either norm determines a root by Bézout. -/
lemma root_of_pair {A : ℕ} (ha : Odd A) {z : (ℕ × ℕ) × Bool} (h : z ∈ signedPairs A) :
    ∃ u ∈ roots 5 A, Rows A u z.1.1 (leg z) := by
  obtain ⟨m, hm⟩ := ha
  have info : (z.1.1^2 + 5*z.1.2^2 = A ∨ z.1.1^2 + 5*z.1.2^2 = 2*A) ∧
      z.1.1.Coprime z.1.2 := by
    rcases mem_union.mp (mem_product.mp h).1 with l | r
    · obtain ⟨_,hn,hg⟩ := mem_filter.mp l
      exact ⟨Or.inl hn,hg⟩
    · obtain ⟨_,hn,hg⟩ := mem_filter.mp r
      exact ⟨Or.inr hn,hg⟩
  let x : ℤ := z.1.1
  let y : ℤ := leg z
  have co : IsCoprime x y := by
    unfold x y leg
    split
    · exact info.2.isCoprime
    · exact info.2.isCoprime.neg_right
  have norm : x^2 + 5*y^2 = (A:ℤ) ∨ x^2 + 5*y^2 = 2*(A:ℤ) := by
    have hy : y^2 = (z.1.2 : ℤ)^2 := by unfold y leg; split <;> ring
    rw [hy]
    unfold x
    exact_mod_cast info.1
  obtain ⟨e,he⟩ : (A:ℤ) ∣ x^2 + 5*y^2 := by
    rcases norm with l | r
    · exact ⟨1,by rw [l,mul_one]⟩
    · exact ⟨2,by rw [r,mul_comm]⟩
  obtain ⟨d,t,hd⟩ := co
  let c := -t
  have det : x*d - y*c = 1 := by unfold c; linear_combination hd
  let r := x*c + 5*y*d
  let w := r + A*(1-r)
  let u := w % (2*(A:ℤ))
  let k := 1-r - 2*(w / (2*(A:ℤ)))
  have hp : (0:ℤ) < 2*A := by omega
  have hu : 0 ≤ u := Int.emod_nonneg _ hp.ne'
  have hl : u < 2*(A:ℤ) := Int.emod_lt_of_pos _ hp
  have liftEq : u = r + A*k := by
    unfold u k
    rw [Int.emod_def]
    unfold w
    ring
  have hi : (A:ℤ) = 2*m+1 := by omega
  let j := (m:ℤ)*k - (w / (2*(A:ℤ)))
  have ho : u = 2*j+1 := by
    calc
      _ = r + (2*(m:ℤ)+1)*k := by rw [← hi, liftEq]
      _ = _ := by unfold j k; ring
  refine ⟨u.toNat, mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,?_⟩
  · let D := e*(c^2+5*d^2) + 2*r*k + A*k^2
    have hd' : (A:ℤ)*D = u^2 + 5 := by
      rw [liftEq]
      unfold D r
      linear_combination 5*(x*d-y*c+1)*det - (c^2+5*d^2)*he
    have hd2 : D = 2*(2*j^2 + 2*j + 3 - m*D) := by
      rw [hi, ho] at hd'
      linear_combination hd'
    zify
    rw [Int.toNat_of_nonneg hu, ← hd']
    exact ⟨2*j^2+2*j+3-m*D, by linear_combination (A:ℤ)*hd2⟩
  · rw [Int.toNat_of_nonneg hu]
    refine ⟨norm,⟨d,t,hd⟩,e*d + k*y,?_⟩
    change x + u*y = A * (e*d + k*y)
    rw [liftEq]
    unfold r
    linear_combination -x*det + d*he

lemma orient {A : ℕ} {r x y : ℤ} (ha : A ≠ 5) (h : Rows A r x y) :
    ∃ a b : ℤ, 0 < a ∧ Rows A r a b := by
  rcases lt_trichotomy 0 x with hx | hx | hx
  · exact ⟨x,y,hx,h⟩
  · subst x
    obtain ⟨hn,⟨c,d,hd⟩,_⟩ := h
    have hu : y = 1 ∨ y = -1 := by
      have hy : y ∣ 1 := ⟨d,by linear_combination -hd⟩
      have l := Int.le_of_dvd (by decide : (0:ℤ) < 1) hy
      have m := Int.le_of_dvd (by decide : (0:ℤ) < 1) (neg_dvd.mpr hy)
      have z : y ≠ 0 := by intro h; simp [h] at hy
      omega
    rcases hu with hu|hu <;> rw [hu] at hn <;> norm_num at hn <;> omega
  · obtain ⟨hn,co,k,hk⟩ := h
    exact ⟨-x,-y,by omega,by simpa using hn,co.neg_left.neg_right,-k,by linear_combination -hk⟩

lemma pair_of_root {A u : ℕ} (h : u ∈ roots 5 A) (h5 : A ≠ 5) :
    ∃ z ∈ signedPairs A, Rows A u z.1.1 (leg z) := by
  have hlt := mem_range.mp (mem_filter.mp h).1
  obtain ⟨k,hk⟩ := (mem_filter.mp h).2
  have ha : 0 < (A:ℤ) := by omega
  have he : (A:ℤ) * (2*k) = (u:ℤ)^2 + 5 := by
    exact_mod_cast (show A * (2*k) = u^2 + 5 by rw [hk]; ring)
  obtain ⟨m,hm⟩ := (parity h).2
  obtain ⟨x,y,hxy⟩ := small A u (2*k) ha ⟨m,by omega⟩ he
  obtain ⟨a,b,ap,hg⟩ := orient h5 hxy
  let z := ((a.toNat,b.natAbs),decide (0 ≤ b))
  have hz : leg z = b := by
    simp only [leg,z,decide_eq_true_eq]
    split <;> omega
  have mem (N : ℕ) (hn' : a^2 + 5*b^2 = N) : z.1 ∈ primitivePairs N := by
    have ag : a ≤ N := by nlinarith [sq_nonneg b]
    have bg : b.natAbs ≤ N := by
      have h1 : b ≤ N := by nlinarith [sq_nonneg a]
      have h2 : -b ≤ N := by nlinarith [sq_nonneg a]
      omega
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,
      mem_Icc.mpr ⟨Nat.zero_le _,bg⟩⟩,?_,?_⟩
    · dsimp [z]; omega
    · dsimp [z]; omega
    · dsimp [z]
      zify
      rw [Int.toNat_of_nonneg ap.le, sq_abs]
      exact hn'
    · apply Nat.isCoprime_iff_coprime.mp
      dsimp [z]
      rw [Int.toNat_of_nonneg ap.le, Int.natCast_natAbs]
      rcases le_total 0 b with hb | hb
      · rw [abs_of_nonneg hb]
        exact hg.2.1
      · rw [abs_of_nonpos hb]
        exact hg.2.1.neg_right
  refine ⟨z,mem_product.mpr ⟨mem_union.mpr ?_,mem_univ _⟩,?_⟩
  · rcases hg.1 with h|h
    · exact Or.inl (mem A h)
    · exact Or.inr (mem (2*A) (by push_cast; exact h))
  · rw [hz]
    simpa [z,Int.toNat_of_nonneg ap.le] using hg

lemma bounds {A : ℕ} {z : (ℕ × ℕ) × Bool} (ha : A ≠ 1) (h : z ∈ signedPairs A) :
    0 < z.1.1 ∧ 0 < z.1.2 := by
  have aux (N : ℕ) (hN : N ≠ 1) (hz : z.1 ∈ primitivePairs N) :
      0 < z.1.1 ∧ 0 < z.1.2 := by
    obtain ⟨hp,hn,hg⟩ := mem_filter.mp hz
    refine ⟨(mem_Icc.mp (mem_product.mp hp).1).1,?_⟩
    by_contra! hle
    have he : z.1.2 = 0 := by omega
    rw [he,Nat.coprime_zero_right] at hg
    simp [he,hg] at hn
    exact hN hn.symm
  exact (mem_union.mp (mem_product.mp h).1).elim (aux A ha) (aux (2*A) (by omega))

lemma one {A u : ℕ} (ha : A ≠ 1) {z w : (ℕ × ℕ) × Bool} (hz : z ∈ signedPairs A)
    (hw : w ∈ signedPairs A) (h : Rows A u z.1.1 (leg z))
    (g : Rows A u w.1.1 (leg w)) : z = w := by
  obtain ⟨h1,h3⟩ := bounds ha hz
  obtain ⟨h2,h4⟩ := bounds ha hw
  obtain ⟨p,q⟩ := unique (by omega) (by omega) h g
  obtain ⟨⟨a,b⟩,s⟩ := z
  obtain ⟨⟨c,d⟩,t⟩ := w
  cases s <;> cases t <;> simp [leg] at p q h3 h4 ⊢ <;> omega

end Gram

theorem W_five_eq (A : ℕ) :
    W 5 A + (if A = 1 then 1 else 0) =
      (if Odd A then 2 * ((primitivePairs A).card + (primitivePairs (2*A)).card) else 0) +
      (if A = 5 then 1 else 0) := by
  classical
  by_cases he : A = 1
  · subst A
    rw [if_pos (by decide : (1:ℕ) = 1), if_pos (by exact ⟨0,rfl⟩ : Odd (1:ℕ))]
    decide
  by_cases h5 : A = 5
  · subst A
    rw [if_pos (by exact ⟨2,rfl⟩ : Odd (5:ℕ))]
    decide
  rw [if_neg he,add_zero,if_neg h5,add_zero]
  unfold W
  split_ifs with ha
  · have dis : Disjoint (primitivePairs A) (primitivePairs (2*A)) := by
      obtain ⟨m,hm⟩ := ha
      apply disjoint_left.mpr
      intro z h g
      have h1 := (mem_filter.mp h).2.1
      have h2 := (mem_filter.mp g).2.1
      omega
    have hc : (Gram.signedPairs A).card = 2 * ((primitivePairs A).card + (primitivePairs (2*A)).card) := by
      rw [Gram.signedPairs,card_product,card_union_of_disjoint dis]
      simp [mul_comm]
    rw [← hc]
    choose f hf rf using fun u (hu : u ∈ roots 5 A) => Gram.pair_of_root hu h5
    apply Finset.card_bij f hf
    · intro u hu v hv e
      have r := rf u hu
      rw [e] at r
      exact Gram.root_unique hu hv r (rf v hv)
    · intro z hz
      obtain ⟨u,hu,h⟩ := Gram.root_of_pair ha hz
      exact ⟨u,hu,Gram.one he (hf u hu) hz (rf u hu) h⟩
  · exact card_eq_zero.mpr (eq_empty_of_forall_notMem fun _ h => ha (Gram.parity h).2)

end A121087Team

/-! Adapted from 4e1circle/Disc.lean by codex:4e1cd5b1.
The vertical radius of the ellipse is scaled by the reciprocal of √5. -/

namespace A121087Team

open Finset Filter Real MeasureTheory

def discClass (L a b X : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 X) ×ˢ (Finset.Icc 0 X)).filter fun z =>
    z.1 ^ 2 + 5 * z.2 ^ 2 ≤ X ∧ z.1 % L = a ∧ z.2 % L = b

private noncomputable def arc (R x : ℝ) : ℝ := √(R ^ 2 - x ^ 2)

private lemma arc_unit : (∫ x in (0 : ℝ)..1, arc 1 x) = π / 4 := by
  have hc : Continuous (arc 1) := by unfold arc; fun_prop
  have he : (∫ x in (0 : ℝ)..1, arc 1 x) = ∫ x in (-1 : ℝ)..0, arc 1 x := by
    simpa [arc] using intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) (arc 1)
  have hh : (∫ x in (-1 : ℝ)..1, arc 1 x) = π / 2 := by
    simpa [arc] using integral_sqrt_one_sub_sq
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-1) 0) (hc.intervalIntegrable 0 1), ← he] at hh
  linarith

private lemma arc_integral {R : ℝ} (hR : 0 < R) (n : ℕ) (hn : R ≤ n) :
    (∫ x in (0 : ℝ)..n, arc R x) = π / 4 * R ^ 2 := by
  have hc : Continuous (arc R) := by unfold arc; fun_prop
  have hz : (∫ x in R..n, arc R x) = 0 := by
    have h : Set.EqOn (arc R) (fun _ => 0) (Set.uIcc R n) := by
      rw [Set.uIcc_of_le hn]
      intro x hx
      exact Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr
        ((sq_le_sq₀ hR.le (hR.le.trans hx.1)).mpr hx.1))
    rw [intervalIntegral.integral_congr h]
    simp
  have he : arc R = fun x => R * arc 1 (x / R) := by
    ext x
    unfold arc
    rw [show R^2 - x^2 = R^2 * (1^2 - (x / R)^2) by field_simp,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR.le]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 R) (hc.intervalIntegrable R n), hz, add_zero, he,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div (arc 1) hR.ne',
    zero_div, div_self hR.ne', arc_unit, smul_eq_mul]
  ring

private lemma arc_sums {R : ℝ} (hR : 0 < R) (n : ℕ) (hn : R ≤ n) :
    π / 4 * R ^ 2 - R ≤ ∑ i ∈ range n, arc R (↑(i + 1 : ℕ)) ∧
    ∑ i ∈ range n, arc R i ≤ π / 4 * R ^ 2 + R := by
  have ha : AntitoneOn (arc R) (Set.Icc (0 : ℝ) (0 + (n : ℝ))) := by
    intro x hx y hy hxy
    exact Real.sqrt_le_sqrt (sub_le_sub_left ((sq_le_sq₀ hx.1 hy.1).mpr hxy) _)
  have hl := ha.sum_le_integral
  have hu := ha.integral_le_sum
  simp only [zero_add, arc_integral hR n hn] at hl hu
  have he := Finset.sum_range_sub (fun i : ℕ => arc R i) n
  rw [Finset.sum_sub_distrib, Nat.cast_zero, show arc R 0 = R by
    simp [arc, Real.sqrt_sq hR.le]] at he
  have hn' : 0 ≤ arc R n := Real.sqrt_nonneg _
  constructor <;> linarith

private noncomputable def ellipse (R x : ℝ) : ℝ := √((R ^ 2 - x ^ 2) / 5)

private lemma ellipse_sums {R : ℝ} (hR : 0 < R) (n : ℕ) (hn : R ≤ n) :
    π / 4 * R ^ 2 / √5 - R ≤ ∑ i ∈ range n, ellipse R (↑(i + 1 : ℕ)) ∧
    ∑ i ∈ range n, ellipse R i ≤ π / 4 * R ^ 2 / √5 + R := by
  have he (x : ℝ) : ellipse R x = arc R x / √5 :=
    Real.sqrt_div' _ (by norm_num)
  simp_rw [he, ← Finset.sum_div]
  obtain ⟨hl,hu⟩ := arc_sums hR n hn
  have hr : R / √5 ≤ R := div_le_self hR.le (Real.one_le_sqrt.mpr (by norm_num))
  have hl' := div_le_div_of_nonneg_right hl (Real.sqrt_nonneg 5)
  have hu' := div_le_div_of_nonneg_right hu (Real.sqrt_nonneg 5)
  rw [sub_div] at hl'
  rw [add_div] at hu'
  constructor <;> linarith

private lemma disc_lower {L a b X : ℕ} (hL : 0 < L) (ha : a < L) (hb : b < L)
    (n : ℕ) {R : ℝ} (hR : R ^ 2 * L ^ 2 = X) :
    (∑ i ∈ range n, ellipse R (↑(i + 1 : ℕ))) - n ≤ ((discClass L a b X).card : ℝ) := by
  let A := if a = 0 then L else a
  have hA : 1 ≤ A ∧ A ≤ L ∧ A % L = a := by
    unfold A
    split_ifs with h
    · simp [h]; omega
    · exact ⟨by omega, ha.le, Nat.mod_eq_of_lt ha⟩
  let f : ℕ → ℝ := fun i => ellipse R (↑(i + 1 : ℕ))
  let s := (range n).sigma (fun i => range ⌊f i⌋₊)
  have hc : s.card ≤ (discClass L a b X).card := by
    apply Finset.card_le_card_of_injOn
      (fun z : Σ _ : ℕ, ℕ => (A + L * z.1, b + L * z.2))
    · rintro ⟨i,j⟩ hz
      have hj : j < ⌊f i⌋₊ := mem_range.mp (mem_sigma.mp hz).2
      have hj' : ((j+1 : ℕ) : ℝ) ≤ ellipse R (↑(i + 1 : ℕ)) :=
        (Nat.le_floor_iff' (by omega : j + 1 ≠ 0)).mp hj
      have hs := (Real.le_sqrt' (by positivity : 0 < ((j+1 : ℕ) : ℝ))).mp hj'
      have hs' : ((i+1 : ℕ) : ℝ) ^ 2 + 5 * ((j+1 : ℕ) : ℝ) ^ 2 ≤ R ^ 2 := by linarith
      have ht : (L*(i+1))^2 + 5 * (L*(j+1))^2 ≤ X := by
        have h := mul_le_mul_of_nonneg_right hs' (sq_nonneg (L : ℝ))
        rw [hR] at h
        exact_mod_cast (show ((L : ℝ)*↑(i+1 : ℕ))^2 + 5 * ((L : ℝ)*↑(j+1 : ℕ))^2 ≤ X by
          linarith)
      have hd : (A+L*i)^2 + 5 * (b+L*j)^2 ≤ X := by
        apply le_trans _ ht
        have hx : A + L*i ≤ L*(i+1) := by rw [mul_add,mul_one]; omega
        have hy : b + L*j ≤ L*(j+1) := by rw [mul_add,mul_one]; omega
        gcongr
      have hx : A+L*i ≤ X := by nlinarith
      have hy : b+L*j ≤ X := by nlinarith
      simp only [Finset.mem_coe, discClass, mem_filter, mem_product, mem_Icc]
      exact ⟨⟨⟨by omega, hx⟩, Nat.zero_le _, hy⟩, hd,
        by simpa [Nat.add_mul_mod_self_left] using hA.2.2,
        by simpa [Nat.add_mul_mod_self_left] using Nat.mod_eq_of_lt hb⟩
    · rintro ⟨i,j⟩ _ ⟨k,l⟩ _ he
      simp only [Prod.mk.injEq, Nat.add_left_cancel_iff] at he
      have hik := Nat.eq_of_mul_eq_mul_left hL he.1
      have hjl := Nat.eq_of_mul_eq_mul_left hL he.2
      cases hik
      cases hjl
      rfl
  change (∑ i ∈ range n, f i) - n ≤ _
  apply le_trans _ (Nat.cast_le.mpr hc)
  simp only [s, card_sigma, card_range, Nat.cast_sum]
  have hu := Finset.sum_le_sum (s := range n)
    (fun i _ => (Nat.sub_one_lt_floor (f i)).le)
  simpa only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] using hu

private lemma disc_upper {L a b X : ℕ} (hL : 0 < L)
    (n : ℕ) {R : ℝ} (hR : R ^ 2 * L ^ 2 = X) (hpos : 0 ≤ R) (hn : R < n) :
    ((discClass L a b X).card : ℝ) ≤ (∑ i ∈ range n, ellipse R i) + n := by
  let f : ℕ → ℝ := fun i => ellipse R i
  let s := (range n).sigma (fun i => range (⌊f i⌋₊+1))
  have hc : (discClass L a b X).card ≤ s.card := by
    apply Finset.card_le_card_of_injOn
      (fun z : ℕ × ℕ => (⟨z.1 / L, z.2 / L⟩ : Σ _ : ℕ, ℕ))
    · rintro ⟨i,j⟩ hz
      have hd : i^2 + 5 * j^2 ≤ X := (mem_filter.mp hz).2.1
      have ht : (i/L*L)^2 + 5 * (j/L*L)^2 ≤ X := by
        apply le_trans _ hd
        have hx := Nat.div_mul_le_self i L
        have hy := Nat.div_mul_le_self j L
        gcongr
      have hs : ((i/L : ℕ) : ℝ)^2  + 5 * ((j/L : ℕ) : ℝ)^2 ≤ R^2 := by
        apply le_of_mul_le_mul_right _ (by positivity : 0 < (L : ℝ)^2)
        rw [hR, add_mul, mul_assoc (5 : ℝ), ← mul_pow, ← mul_pow]
        exact_mod_cast ht
      have hi : ((i/L : ℕ) : ℝ) ≤ R :=
        le_of_sq_le_sq (by nlinarith) hpos
      have hj : ((j/L : ℕ) : ℝ) ≤ f (i/L) :=
        Real.le_sqrt_of_sq_le (by linarith)
      exact mem_sigma.mpr ⟨mem_range.mpr (by exact_mod_cast hi.trans_lt hn),
        mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor hj))⟩
    · rintro ⟨i,j⟩ hz ⟨k,l⟩ hw he
      have hi : i % L = a ∧ j % L = b := (mem_filter.mp hz).2.2
      have hk : k % L = a ∧ l % L = b := (mem_filter.mp hw).2.2
      have hik : i/L = k/L := congrArg Sigma.fst he
      have hjl : j/L = l/L := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) he
      congr 1
      · have h := Nat.mod_add_div i L
        rw [hi.1, hik, ← hk.1, Nat.mod_add_div] at h
        exact h.symm
      · have h := Nat.mod_add_div j L
        rw [hi.2, hjl, ← hk.2, Nat.mod_add_div] at h
        exact h.symm
  apply le_trans (Nat.cast_le.mpr hc)
  simp only [s, card_sigma, card_range, Nat.cast_sum, Nat.cast_add,
    sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
  gcongr with i
  exact Nat.floor_le (Real.sqrt_nonneg _)
  simp

private lemma disc_bound (L a b X : ℕ) (hL : 0 < L) (ha : a < L) (hb : b < L)
    (hX : 0 < X) :
    |((discClass L a b X).card : ℝ) / X - Real.pi / (4 * (L : ℝ)^2 * Real.sqrt 5)| ≤
      3 * (√(X : ℝ))⁻¹ := by
  let R := √(X : ℝ) / L
  let n := ⌊R⌋₊ + 1
  have hp : 0 < R := by unfold R; positivity
  have hn : R < n := Nat.lt_succ_floor R
  have hR : R ^ 2 * L ^ 2 = X := by
    unfold R
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), div_mul_cancel₀ _ (by positivity)]
  have he : π / (4 * (L : ℝ)^2 * Real.sqrt 5) * X = π / 4 * R ^ 2 / √5 := by
    rw [← hR]
    field_simp
  have hl := disc_lower (X := X) hL ha hb n hR
  have hu := disc_upper (a := a) (b := b) (X := X) hL n hR hp.le hn
  have hs := ellipse_sums hp n hn.le
  have hn' : (n : ℝ) ≤ R + 1 := by
    simp only [n, Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le hp.le) _
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hx' : (1 : ℝ) ≤ √(X : ℝ) := Real.one_le_sqrt.mpr hx
  have hr : R ≤ √(X : ℝ) :=
    div_le_self (Real.sqrt_nonneg _) (by exact_mod_cast hL)
  have he' : 3 * (√(X : ℝ))⁻¹ * X = 3 * √(X : ℝ) := by
    conv_lhs =>
      arg 2
      rw [← Real.sq_sqrt (Nat.cast_nonneg X)]
    field_simp
  have hxp : (0 : ℝ) < X := by positivity
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hxp, div_le_iff₀ hxp,
    add_mul, add_mul, neg_mul, he, he']
  constructor <;> linarith

theorem discClass_limit (L a b : ℕ) (hL : 0 < L) (ha : a < L) (hb : b < L) :
    Filter.Tendsto (fun X : ℕ => ((discClass L a b X).card : ℝ) / X)
      Filter.atTop (nhds (Real.pi / (4 * (L : ℝ)^2 * Real.sqrt 5))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hi : Tendsto (fun X : ℕ => (√(X : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have he : Tendsto (fun X : ℕ => 3 * (√(X : ℝ))⁻¹) atTop (nhds 0) := by
    simpa using hi.const_mul 3
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ he
  filter_upwards [eventually_gt_atTop 0] with X hX
  rw [Real.norm_eq_abs]
  exact disc_bound L a b X hL ha hb hX

end A121087Team

/-!
Admissible residue classes for the A121087 progression estimate.
The parity pair and the unit x+i*y determine both coordinates modulo 2M.
Here i is a square root of -5 modulo M.
-/

namespace A121087Team
open Finset

def shape (z : ℕ × ℕ) := z.1 % 2 + z.2 % 2

def patterns (k : ℕ) : Finset (ZMod 2 × ZMod 2) :=
  univ.filter fun p => 0 < k ∧ p.1.val + p.2.val = k

def goodClasses (k M b : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (2*M)) ×ˢ (Finset.range (2*M))).filter fun z =>
    0 < k ∧ shape z = k ∧ (z.1^2 + 5*z.2^2) % M = b % M

namespace Residue

variable (k : ℕ)

private lemma residue_iff {M : ℕ} {i : ZMod M} (hi : -5 = i*i) (b : ℕ)
    (z : ℕ × ℕ) :
    z ∈ goodClasses k M b ↔
      z.1 < 2*M ∧ z.2 < 2*M ∧
      ((z.1 : ZMod 2),(z.2 : ZMod 2)) ∈ patterns k ∧
      ((z.1 : ZMod M) + i*z.2) * ((z.1 : ZMod M) - i*z.2) = b := by
  rw [goodClasses, mem_filter, mem_product, mem_range, mem_range]
  simp only [patterns, shape, mem_filter, mem_univ, true_and, ZMod.val_natCast, and_assoc]
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  have e (x y : ZMod M) : (x+i*y)*(x-i*y) = x^2+5*y^2 := by
    linear_combination y^2 * hi
  rw [e]

private lemma inject {M : ℕ} (co : Nat.Coprime 2 M) {x y : ℕ}
    (hx : x < 2*M) (hy : y < 2*M) (h2 : (x : ZMod 2) = y) (hm : (x : ZMod M) = y) :
    x = y := by
  rw [ZMod.natCast_eq_natCast_iff] at h2 hm
  have h := (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨h2,hm⟩
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using h

private lemma lift_pair {M : ℕ} [NeZero M] (co : Nat.Coprime 2 M)
    (p : ZMod 2) (u : ZMod M) :
    ∃ x : ℕ, x < 2*M ∧ (x : ZMod 2) = p ∧ (x : ZMod M) = u := by
  let z := Nat.chineseRemainder co p.val u.val
  refine ⟨z.val, Nat.chineseRemainder_lt_mul co _ _ (by decide) (NeZero.ne _), ?_, ?_⟩
  · rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr z.property.1, ZMod.natCast_zmod_val]
  · rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr z.property.2, ZMod.natCast_zmod_val]

theorem count {M : ℕ} [NeZero M] (co : Nat.Coprime 2 M) (h5 : Nat.Coprime 5 M) {i : ZMod M}
    (hi : -5 = i*i) (b : ℕ) (hb : Nat.Coprime b M) :
    (goodClasses k M b).card = (patterns k).card * Nat.totient M := by
  classical
  have h2 : IsUnit (2 : ZMod M) := by
    simpa only [Nat.cast_ofNat] using (ZMod.isUnit_iff_coprime 2 M).mpr co
  have hu5 : IsUnit (5 : ZMod M) := by
    simpa only [Nat.cast_ofNat] using (ZMod.isUnit_iff_coprime 5 M).mpr h5
  have hu : IsUnit i := isUnit_of_mul_isUnit_left
    (show IsUnit (i*i) by rw [← hi]; exact hu5.neg)
  have hc : ∀ z ∈ goodClasses k M b, IsUnit ((z.1 : ZMod M) + i*z.2) := by
    intro z hz
    apply isUnit_of_mul_isUnit_left (y := (z.1 : ZMod M) - i*z.2)
    rw [((residue_iff k hi b z).mp hz).2.2.2]
    exact (ZMod.isUnit_iff_coprime b M).mpr hb
  have card : (patterns k ×ˢ (univ : Finset (ZMod M)ˣ)).card =
      (patterns k).card * Nat.totient M := by
    rw [card_product, card_univ, ZMod.card_units_eq_totient]
  rw [← card]
  refine Finset.card_bij (fun z hz => (((z.1 : ZMod 2),(z.2 : ZMod 2)), (hc z hz).unit))
    (fun z hz => mem_product.mpr ⟨((residue_iff k hi b z).mp hz).2.2.1, mem_univ _⟩) ?_ ?_
  · intro z hz w hw h
    obtain ⟨zx,zy,_,zm⟩ := (residue_iff k hi b z).mp hz
    obtain ⟨wx,wy,_,wm⟩ := (residue_iff k hi b w).mp hw
    have e : (z.1 : ZMod 2) = w.1 := congrArg Prod.fst (congrArg Prod.fst h)
    have f : (z.2 : ZMod 2) = w.2 := congrArg Prod.snd (congrArg Prod.fst h)
    have hplus : (z.1 : ZMod M) + i*z.2 = w.1 + i*w.2 :=
      congrArg (fun u : (ZMod M)ˣ => (u : ZMod M)) (congrArg Prod.snd h)
    have hminus : (z.1 : ZMod M) - i*z.2 = w.1 - i*w.2 := by
      apply (hc z hz).mul_left_cancel
      rw [zm, hplus, wm]
    apply Prod.ext (inject co zx wx e ?_) (inject co zy wy f ?_)
    · apply h2.mul_left_cancel
      linear_combination hplus + hminus
    · apply (h2.mul hu).mul_left_cancel
      linear_combination hplus - hminus
  · rintro ⟨p,u⟩ hpu
    obtain ⟨v,hv⟩ := (IsUnit.isUnit_iff_mulLeft_bijective.mp u.isUnit).2 (b : ZMod M)
    obtain ⟨x,hx⟩ := (IsUnit.isUnit_iff_mulLeft_bijective.mp h2).2 ((u : ZMod M) + v)
    obtain ⟨y,hy⟩ := (IsUnit.isUnit_iff_mulLeft_bijective.mp (h2.mul hu)).2 ((u : ZMod M) - v)
    have plus : x+i*y = (u : ZMod M) := by
      apply h2.mul_left_cancel
      linear_combination hx + hy
    have minus : x-i*y = v := by
      apply h2.mul_left_cancel
      linear_combination hx - hy
    obtain ⟨a,ha,ha2,haM⟩ := lift_pair co p.1 x
    obtain ⟨c,hc',hc2,hcM⟩ := lift_pair co p.2 y
    have hg : (a,c) ∈ goodClasses k M b := by
      refine (residue_iff k hi b _).mpr ⟨ha,hc',?_,?_⟩
      · change ((a : ZMod 2),(c : ZMod 2)) ∈ patterns k
        rw [ha2,hc2]
        exact (mem_product.mp hpu).1
      change ((a : ZMod M) + i*c) * ((a : ZMod M) - i*c) = b
      rw [haM, hcM, plus, minus]
      exact hv
    refine ⟨(a,c),hg,Prod.ext (Prod.ext ha2 hc2) (Units.ext ?_)⟩
    change (a : ZMod M) + i*c = (u : ZMod M)
    rw [haM,hcM,plus]

theorem hasRoot (p : ℕ) (hp : Nat.Prime p ∧ p % 20 = 1) : ∃ y : ZMod p, y ^ 2 = -5 := by
  have : Fact p.Prime := ⟨hp.1⟩
  have hp4 : p % 4 = 1 := by have := hp.2; omega
  have one : (p : ZMod 5) = 1 := by
    have e : p % 5 = 1 := by have := hp.2; omega
    simpa using (ZMod.natCast_eq_natCast_iff' p 1 5).mpr (by simpa using e)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have sq : IsSquare ((5 : ℕ) : ZMod p) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp4 (by decide : (5 : ℕ) ≠ 2)).mpr
      (by rw [one]; exact ⟨1,by simp⟩)
  have neg := ZMod.exists_sq_eq_neg_one_iff (p := p) |>.mpr (by omega)
  obtain ⟨y,hy⟩ := neg.mul sq
  push_cast at hy
  exact ⟨y,by rw [pow_two,← hy]; ring⟩

/-- Combine local square roots of minus five over the prime factors of a squarefree modulus. -/
theorem square_n5 {M : ℕ} (hs : Squarefree M) (hg : ∀ p ∈ M.primeFactors, p % 20 = 1) :
    IsSquare (-5 : ZMod M) := by
  induction M using induction_on_primes with
  | zero => exact (hs.ne_zero rfl).elim
  | one => exact ⟨0, Subsingleton.elim _ _⟩
  | prime_mul p m hp ih =>
    have : Fact p.Prime := ⟨hp⟩
    have hc := Nat.coprime_of_squarefree_mul hs
    rw [hc.primeFactors_mul, hp.primeFactors] at hg
    have hp20 := hg p (mem_union.mpr (.inl (mem_singleton_self _)))
    have hr : IsSquare (-5 : ZMod p) := by
      obtain ⟨x,hx⟩ := hasRoot p ⟨hp,hp20⟩
      exact ⟨x,by rw [← hx,pow_two]⟩
    have hm := ih hs.of_mul_right fun q hq => hg q (mem_union.mpr (.inr hq))
    have pair : IsSquare (-5 : ZMod p × ZMod m) := by
      obtain ⟨x,hx⟩ := hr
      obtain ⟨y,hy⟩ := hm
      exact ⟨(x,y), Prod.ext hx hy⟩
    simpa only [map_neg, map_ofNat] using pair.map (ZMod.chineseRemainder hc).symm

end Residue

theorem card_goodClasses (k M : ℕ) (hM_pos : 0 < M) (hM_sf : Squarefree M)
    (hM_primes : ∀ p ∈ M.primeFactors, p % 20 = 1) (b : ℕ) (hb : Nat.Coprime b M) :
    (goodClasses k M b).card = (patterns k).card * Nat.totient M := by
  let _ : NeZero M := ⟨hM_pos.ne'⟩
  have co : Nat.Coprime 2 M := by
    apply (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
    intro hd
    have e := hM_primes 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hM_pos.ne'⟩)
    norm_num at e
  have co5 : Nat.Coprime 5 M := by
    have pr : Nat.Prime 5 := by decide
    apply (Nat.Prime.coprime_iff_not_dvd pr).mpr
    intro hd
    have e := hM_primes 5 (Nat.mem_primeFactors.mpr ⟨pr,hd,hM_pos.ne'⟩)
    norm_num at e
  obtain ⟨i,hi⟩ := Residue.square_n5 hM_sf hM_primes
  exact Residue.count k co co5 hi b hb

end A121087Team

namespace A121087Team

/-- At two the Möbius series twisted by the principal character inverts the
zeta function with the Euler factors at the primes dividing the modulus removed. -/
private lemma ap_mobius_inverse (N : ℕ) [NeZero N] :
    ((∏ p ∈ N.primeFactors, (1 - ((p : ℝ)^2)⁻¹)) * (Real.pi ^ 2 / 6)) *
        (∑' m : ℕ, if m.Coprime N then
            (ArithmeticFunction.moebius m : ℝ) / (m : ℝ)^2 else 0) = 1 := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have H := DirichletCharacter.LSeries.mul_mu_eq_one (1 : DirichletCharacter ℂ N) hs
  have hL := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta
    (N := N) (show (2 : ℂ) ≠ 1 by norm_num)
  rw [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_eq_LSeries _ hs,
      riemannZeta_two] at hL
  rw [hL] at H
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one, Complex.ofReal_mul]
  refine Eq.trans ?_ H
  congr 1
  · simp [Complex.cpow_neg]
  · rw [Complex.ofReal_tsum, LSeries]
    apply tsum_congr
    intro m
    by_cases hz : m = 0
    · simp [hz, LSeries.term_def]
    by_cases hm : m.Coprime N
    · have hχ : (1 : DirichletCharacter ℂ N) m = 1 :=
        MulChar.one_apply ((ZMod.isUnit_iff_coprime m N).mpr hm)
      rw [if_pos hm]
      simp [hz, hχ]
    · have hχ : (1 : DirichletCharacter ℂ N) m = 0 :=
        MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime m N).mp hm)
      simp [hm, hz, hχ]

private lemma ap_totient_product (M : ℕ) :
    (M.totient : ℝ)^2 =
      (∏ p ∈ M.primeFactors, (1 - ((p : ℝ)^2)⁻¹)) *
      (∏ p ∈ M.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) + 1)) * (M : ℝ)^2 := by
  have ht : (M.totient : ℝ) = M * ∏ p ∈ M.primeFactors, (1 - (p : ℝ)⁻¹) := by
    simpa [Rat.cast_prod] using congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors M)
  rw [ht, mul_pow, mul_comm, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  have h : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_mem_primeFactors hp
  field_simp
  ring

/-- The arithmetic constant for the progression count, after removing the factor at two. -/
theorem mobius_AP_constant (M : ℕ) (hM_pos : 0 < M) (hM_sf : Squarefree M)
    (hM_primes : ∀ p ∈ M.primeFactors, p % 20 = 1) :
    (∑' m : ℕ, if m.Coprime (2*M) then (ArithmeticFunction.moebius m : ℝ) / (m : ℝ)^2 else 0) *
        (Real.pi * (Nat.totient M : ℝ) / (8 * (M : ℝ)^2)) =
      (1 / Real.pi) / (Nat.totient M : ℝ) *
        ∏ p ∈ M.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) + 1) := by
  have h2 : 2 ∉ M.primeFactors := by
    intro h
    have := hM_primes 2 h
    omega
  have hM : M ≠ 0 := hM_sf.ne_zero
  have : NeZero (2*M) := ⟨by positivity⟩
  have H := ap_mobius_inverse (2*M)
  rw [Nat.primeFactors_mul (by decide : (2 : ℕ) ≠ 0) hM, Nat.prime_two.primeFactors,
      Finset.singleton_union, Finset.prod_insert h2] at H
  let S := ∑' m : ℕ, if m.Coprime (2*M) then (ArithmeticFunction.moebius m : ℝ) / (m : ℝ)^2 else 0
  let P := ∏ p ∈ M.primeFactors, (1 - ((p : ℝ)^2)⁻¹)
  let R := ∏ p ∈ M.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) + 1)
  have hc : S * P * Real.pi ^ 2 = 8 := by
    change (1 - ((↑(2 : ℕ) : ℝ)^2)⁻¹) * P * (Real.pi ^ 2 / 6) * S = 1 at H
    norm_num at H
    linarith
  have hp : (0 : ℝ) < M.totient := by exact_mod_cast Nat.totient_pos.mpr hM_pos
  have hphi : (M.totient : ℝ)^2 = P * R * (M : ℝ)^2 := ap_totient_product M
  calc
    _ = S * P * Real.pi ^ 2 / 8 * ((1 / Real.pi) / (M.totient : ℝ)) * R := by
      change S * _ = _
      field_simp
      rw [hphi]
      ring
    _ = _ := by rw [hc, div_self (by norm_num : (8 : ℝ) ≠ 0), one_mul]

end A121087Team

/-! Remove the gcd constraint by summing the Möbius function over common divisors. -/
namespace A121087Team
namespace DiscAP
open Finset Filter ArithmeticFunction
open scoped Moebius

def N (z : ℕ × ℕ) := z.1^2 + 5*z.2^2

variable (k : ℕ)

def disc (M b X : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 X) ×ˢ (Icc 0 X)).filter fun z =>
    N z ≤ X ∧ 0 < k ∧ shape z = k ∧ N z % M = b % M

lemma mem_disc {M b X : ℕ} {z : ℕ × ℕ} :
    z ∈ disc k M b X ↔ 0 < z.1 ∧ N z ≤ X ∧ 0 < k ∧ shape z = k ∧ N z % M = b % M := by
  rw [disc, Finset.mem_filter, mem_product, mem_Icc, mem_Icc]
  unfold N
  exact ⟨fun h => ⟨h.1.1.1,h.2⟩, fun h =>
    ⟨⟨⟨h.1,by nlinarith [h.2.1]⟩,⟨by omega,by nlinarith [h.2.1]⟩⟩,h.2⟩⟩

def multiples (M b X m : ℕ) :=
  (disc k M b X).filter fun z => m ∣ z.1 ∧ m ∣ z.2

lemma moebius_sum (M b X : ℕ) :
    (((disc k M b X).filter fun z => z.1.Coprime z.2).card : ℝ) =
    ∑ m ∈ Icc 1 X, (μ m : ℝ) * (multiples k M b X m).card := by
  have h (z : ℕ × ℕ) (hz : z ∈ disc k M b X) :
      (if z.1.Coprime z.2 then (1:ℝ) else 0) =
        ∑ m ∈ Icc 1 X, if m ∣ z.1 ∧ m ∣ z.2 then (μ m : ℝ) else 0 := by
    have hx := ((mem_disc k).mp hz).1
    have hX := (mem_Icc.mp (mem_product.mp (mem_filter.mp hz).1).1).2
    have hg := Nat.gcd_pos_of_pos_left z.2 hx
    rw [← sum_filter]
    have sd : (Icc 1 X).filter (fun m => m ∣ z.1 ∧ m ∣ z.2) = (z.1.gcd z.2).divisors := by
      ext m
      simp only [mem_filter, mem_Icc, Nat.mem_divisors, hg.ne', ne_eq, not_false_eq_true,
        and_true, Nat.dvd_gcd_iff]
      exact ⟨And.right,fun hd => ⟨⟨Nat.pos_of_dvd_of_pos hd.1 hx,
        (Nat.le_of_dvd hx hd.1).trans hX⟩,hd⟩⟩
    rw [sd, ← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
    simp [Nat.coprime_iff_gcd_eq_one, apply_ite Int.cast]
  simp_rw [multiples, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, mul_sum, mul_one, sum_filter]
  rw [sum_comm (s := Icc 1 X)]
  exact sum_congr rfl h

lemma disc_bound (M b X : ℕ) : (disc k M b X).card ≤ 2*X := by
  have sub : disc k M b X ⊆ (Icc 1 (Nat.sqrt X)) ×ˢ (Icc 0 (Nat.sqrt X)) := by
    intro z hz
    obtain ⟨hp,hn,_⟩ := (mem_disc k).mp hz
    unfold N at hn
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hp,Nat.le_sqrt.mpr (by nlinarith)⟩,
      mem_Icc.mpr ⟨Nat.zero_le _,Nat.le_sqrt.mpr (by nlinarith)⟩⟩
  apply (card_le_card sub).trans
  rw [card_product, Nat.card_Icc, Nat.card_Icc]
  simp only [Nat.add_sub_cancel, Nat.sub_zero]
  nlinarith [Nat.le_sqrt.mp (le_refl (Nat.sqrt X))]


def scale (m : ℕ) (z : ℕ × ℕ) := (m*z.1,m*z.2)

lemma N_scale (m : ℕ) (z : ℕ × ℕ) : N (scale m z) = m^2 * N z := by
  simp only [scale,N]
  ring

lemma mult_coprime {M b X m : ℕ} (hb : b.Coprime M) {z : ℕ × ℕ}
    (hz : z ∈ multiples k M b X m) : m.Coprime (2*M) := by
  obtain ⟨hz,hx,hy⟩ := mem_filter.mp hz
  obtain ⟨_,_,hk,ho,hb'⟩ := (mem_disc k).mp hz
  have hd : m ∣ N z := dvd_add (dvd_pow hx (by decide : (2:ℕ) ≠ 0))
    (dvd_mul_of_dvd_right (dvd_pow hy (by decide : (2:ℕ) ≠ 0)) 5)
  refine Nat.coprime_mul_iff_right.mpr ⟨?_,Nat.Coprime.of_dvd_left hd ?_⟩
  · unfold shape at ho
    by_cases h : z.1 % 2 = 1
    · exact Nat.Coprime.of_dvd_left hx (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr h))
    · exact Nat.Coprime.of_dvd_left hy (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega)))
  rw [← ZMod.isUnit_iff_coprime, (ZMod.natCast_eq_natCast_iff _ _ _).mpr hb']
  exact (ZMod.isUnit_iff_coprime _ _).mpr hb

lemma scaled_class {M b m : ℕ} (hb : b.Coprime M) (hc : m.Coprime (2*M)) :
    ∃ a : ℕ, a.Coprime M ∧ ∀ n : ℕ, ((m^2*n) % M = b % M ↔ n % M = a % M) := by
  have h := (Nat.coprime_mul_iff_right.mp hc).2.pow_left 2
  let a := ((↑(m^2 : ℕ) : ZMod M)⁻¹).val * b
  have ha : m^2*a ≡ b [MOD M] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    rw [Nat.cast_mul]
    unfold a
    rw [Nat.cast_mul, ← mul_assoc, ZMod.mul_val_inv h, one_mul]
  have hma : (m^2*a).Coprime M := by
    rw [← ZMod.isUnit_iff_coprime, (ZMod.natCast_eq_natCast_iff _ _ _).mpr ha]
    exact (ZMod.isUnit_iff_coprime _ _).mpr hb
  refine ⟨a,(Nat.coprime_mul_iff_left.mp hma).2,fun n => ?_⟩
  change m^2*n ≡ b [MOD M] ↔ n ≡ a [MOD M]
  exact ⟨fun hn => Nat.ModEq.cancel_left_of_coprime h.symm (hn.trans ha.symm),
    fun hn => (hn.mul_left _).trans ha⟩

lemma scaled_count {M b m a : ℕ} (hm : 0 < m) (hc : m.Coprime (2*M))
    (ha : ∀ n : ℕ, ((m^2*n) % M = b % M ↔ n % M = a % M)) (X : ℕ) :
    (multiples k M b X m).card = (disc k M a (X / m^2)).card := by
  have ho := Nat.odd_iff.mp (Nat.coprime_two_right.mp (Nat.coprime_mul_iff_right.mp hc).1)
  have he (z : ℕ × ℕ) : scale m z ∈ disc k M b X ↔ z ∈ disc k M a (X / m^2) := by
    rw [mem_disc, mem_disc, N_scale, ha, Nat.le_div_iff_mul_le (by positivity),
      mul_comm (N z) (m^2)]
    have hi : shape (scale m z) = shape z := by
      unfold shape scale
      simp only [Nat.mul_mod m,ho,one_mul,Nat.mod_mod]
    rw [hi]
    simp [scale,hm]
  symm
  refine card_bij (fun z _ => scale m z) ?_ ?_ ?_
  · intro z hz
    exact mem_filter.mpr ⟨(he z).mpr hz, dvd_mul_right _ _,dvd_mul_right _ _⟩
  · intro z _ w _ e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hm e1) (Nat.eq_of_mul_eq_mul_left hm e2)
  · rintro ⟨x,y⟩ hz
    obtain ⟨hh,hx,hy⟩ := mem_filter.mp hz
    change m ∣ x at hx
    change m ∣ y at hy
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨(u,v),(he _).mp hh,rfl⟩


lemma scale_limit {d : ℕ} (hd : 0 < d) {S : ℕ → ℝ} {C : ℝ}
    (h : Tendsto (fun X : ℕ => S X / X) atTop (nhds C)) :
    Tendsto (fun X : ℕ => S (X / d) / X) atTop (nhds (C / d)) := by
  have hf : Tendsto (fun X : ℕ => ((X / d : ℕ) : ℝ) / X) atTop (nhds (1 / (d : ℝ))) := by
    have hh := (tendsto_nat_floor_mul_div_atTop (a := 1 / (d : ℝ)) (by positivity)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine hh.congr' (Eventually.of_forall fun X => ?_)
    simp only [Function.comp_apply, one_div, inv_mul_eq_div, Nat.floor_div_eq_div]
  rw [show C / (d : ℝ) = C * (1 / (d : ℝ)) by ring]
  refine ((h.comp (Nat.tendsto_div_const_atTop hd.ne')).mul hf).congr' ?_
  filter_upwards [eventually_ge_atTop d] with X hX
  have pos : 0 < X / d := Nat.div_pos hX hd
  have ne : ((X / d : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply]
  rw [← mul_div_assoc, div_mul_cancel₀ _ ne]

lemma mult_empty {M b m : ℕ} (hb : b.Coprime M) (hc : ¬m.Coprime (2*M)) (X : ℕ) :
    multiples k M b X m = ∅ :=
  eq_empty_of_forall_notMem fun _ hz => hc (mult_coprime k hb hz)

noncomputable def term (M b X m : ℕ) : ℝ :=
  (μ m : ℝ) * (multiples k M b X m).card / X

noncomputable def coeff (M m : ℕ) : ℝ :=
  if m.Coprime (2*M) then (μ m : ℝ) / (m : ℝ)^2 else 0

lemma nonzero {m M : ℕ} (hc : m.Coprime (2*M)) : 0 < m := by
  have := Nat.coprime_two_right.mp (Nat.coprime_mul_iff_right.mp hc).1
  obtain ⟨j,hj⟩ := this
  omega

lemma term_limit {M b : ℕ} {C : ℝ} (hb : b.Coprime M) (hd : ∀ a : ℕ, a.Coprime M →
    Tendsto (fun X : ℕ => ((disc k M a X).card : ℝ) / X) atTop (nhds C)) (m : ℕ) :
    Tendsto (fun X : ℕ => term k M b X m) atTop (nhds (coeff M m * C)) := by
  by_cases hc : m.Coprime (2*M)
  · obtain ⟨a,hac,ha⟩ := scaled_class hb hc
    have hp := nonzero hc
    have h := (scale_limit (d := m^2) (S := fun n => ((disc k M a n).card : ℝ))
      (by positivity) (hd a hac)).const_mul (μ m : ℝ)
    simp only [term, scaled_count k hp hc ha, coeff, if_pos hc, mul_div_assoc]
    convert h using 2
    push_cast
    ring
  · simp [term, coeff, hc, mult_empty k hb hc]

lemma term_bound {M b : ℕ} (hb : b.Coprime M) (X : ℕ) (hX : 0 < X) (m : ℕ) :
    ‖term k M b X m‖ ≤ 2 * (1 / (m : ℝ)^2) := by
  by_cases hc : m.Coprime (2*M)
  · obtain ⟨a,_,ha⟩ := scaled_class hb hc
    have hp := nonzero hc
    have hμ : |(μ m : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := m)
    have hB := disc_bound k M a (X / m^2)
    have hle : (disc k M a (X / m^2)).card * m^2 ≤ 2 * X := by
      apply (Nat.mul_le_mul_right (m^2) hB).trans
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self X (m^2))
    unfold term
    rw [scaled_count k hp hc ha, Real.norm_eq_abs, abs_div, abs_mul,
      Nat.abs_cast, Nat.abs_cast, ← mul_div_assoc, mul_one]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) hμ).trans (by exact_mod_cast hle)
  · simp only [term, mult_empty k hb hc, card_empty, Nat.cast_zero, mul_zero, zero_div, norm_zero]
    positivity

lemma sum_terms {M b : ℕ} (hb : b.Coprime M) (X : ℕ) :
    (∑' m : ℕ, term k M b X m) =
    (((disc k M b X).filter fun z => z.1.Coprime z.2).card : ℝ) / X := by
  rw [moebius_sum, sum_div]
  apply tsum_eq_sum
  intro m hm
  have e : multiples k M b X m = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    have hp := nonzero (mult_coprime k hb hz)
    obtain ⟨hz,hx,_⟩ := mem_filter.mp hz
    have h1 := ((mem_disc k).mp hz).1
    have h2 := (mem_Icc.mp (mem_product.mp (mem_filter.mp hz).1).1).2
    exact hm (mem_Icc.mpr ⟨hp,(Nat.le_of_dvd h1 hx).trans h2⟩)
  simp [term,e]

theorem remove_gcd {M b : ℕ} {C : ℝ} (hb : b.Coprime M) (hd : ∀ a : ℕ, a.Coprime M →
    Tendsto (fun X : ℕ => ((disc k M a X).card : ℝ) / X) atTop (nhds C)) :
    Tendsto (fun X : ℕ =>
      (((disc k M b X).filter fun z => z.1.Coprime z.2).card : ℝ) / X)
      atTop (nhds ((∑' m : ℕ, coeff M m) * C)) := by
  rw [← tsum_mul_right]
  have h := tendsto_tsum_of_dominated_convergence (f := term k M b)
    (hasSum_zeta_two.summable.mul_left 2) (term_limit k hb hd)
    (by filter_upwards [eventually_gt_atTop 0] with X hX using term_bound k hb X hX)
  exact h.congr' (Eventually.of_forall fun X => sum_terms k hb X)

end DiscAP
end A121087Team

namespace A121087Team
open Finset Filter

namespace DiscAP

variable (k : ℕ)

theorem partition (M b X : ℕ) (hM : 0 < M) :
    (disc k M b X).card =
      ∑ r ∈ goodClasses k M b, (discClass (2*M) r.1 r.2 X).card := by
  let S := ((Icc 1 X) ×ˢ (Icc 0 X)).filter (fun z : ℕ × ℕ => N z ≤ X)
  let f (z : ℕ × ℕ) := (z.1 % (2*M), z.2 % (2*M))
  have hs : disc k M b X = S.filter fun z => f z ∈ goodClasses k M b := by
    ext z
    have hu : N (f z) ≡ N z [MOD 2*M] := by
      exact ((Nat.mod_modEq z.1 (2*M)).pow 2).add (((Nat.mod_modEq z.2 (2*M)).pow 2).mul_left 5)
    have ht : shape (f z) = shape z := by
      unfold shape f
      simp only [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 M)]
    have hm : N (f z) % M = N z % M := hu.of_dvd (dvd_mul_left _ _)
    have hf : f z ∈ (range (2*M)) ×ˢ (range (2*M)) := by
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),
        mem_range.mpr (Nat.mod_lt _ (by positivity))⟩
    unfold S
    rw [disc, mem_filter, mem_filter, mem_filter, goodClasses, mem_filter]
    unfold N at *
    rw [ht,hm]
    tauto
  rw [hs, ← sum_card_fiberwise_eq_card_filter]
  apply sum_congr rfl
  intro r _
  apply congrArg Finset.card
  ext z
  unfold S
  rw [mem_filter, discClass, mem_filter, mem_filter]
  simp only [f, N, and_assoc, Prod.ext_iff]

theorem disc_limit (M : ℕ) (hM : 0 < M) (hs : Squarefree M)
    (hp : ∀ p ∈ M.primeFactors, p % 20 = 1) (b : ℕ) (hb : b.Coprime M) :
    Tendsto (fun X : ℕ => ((disc k M b X).card : ℝ) / X) atTop
      (nhds ((↑(patterns k).card : ℝ) * Real.pi * (M.totient : ℝ) / (16 * (M : ℝ)^2 * Real.sqrt 5))) := by
  have he : (↑(patterns k).card : ℝ) * Real.pi * (M.totient : ℝ) / (16 * (M : ℝ)^2 * Real.sqrt 5) =
      ∑ _r ∈ goodClasses k M b, Real.pi / (4 * ((↑(2*M : ℕ) : ℝ)^2) * Real.sqrt 5) := by
    rw [sum_const, nsmul_eq_mul, card_goodClasses k M hM hs hp b hb]
    push_cast
    ring
  simp_rw [partition k M b _ hM, Nat.cast_sum, sum_div]
  rw [he]
  apply tendsto_finsetSum
  intro r hr
  obtain ⟨h1,h2⟩ := mem_product.mp (mem_filter.mp hr).1
  exact discClass_limit _ _ _ (by positivity) (mem_range.mp h1) (mem_range.mp h2)


end DiscAP
end A121087Team

namespace A121087Team.DiscAP
open Finset Filter

private lemma N_shape (z : ℕ × ℕ) : N z % 4 = shape z := by
  have sq (x : ℕ) : x ^ 2 % 4 = x % 2 := by
    rw [Nat.pow_mod, show x%2 = x%4%2 by omega]
    have := Nat.mod_lt x (by decide : 0 < 4)
    interval_cases x%4 <;> decide
  unfold N shape
  rw [Nat.add_mod, Nat.mul_mod, sq, sq]
  omega

variable {k : ℕ}

private lemma shape_iff (hk : k = 1 ∨ k = 2) (z : ℕ × ℕ) :
    shape z = k ↔ Odd (N z / k) ∧ N z = k * (N z / k) := by
  have h := N_shape z
  rw [Nat.odd_iff]
  unfold shape at *
  rcases hk with rfl | rfl <;> omega

/-- The norm determines the odd index, including on the axes. -/
theorem fiber (hk : k = 1 ∨ k = 2) {M : ℕ} (hc : k.Coprime M) (b X : ℕ) :
    ∑ A ∈ (Icc 1 X).filter (fun A => A % M = b % M),
      (if Odd A then (primitivePairs (k*A)).card else 0) =
    ((disc k M (k*b) (k*X)).filter fun z => z.1.Coprime z.2).card := by
  have kp : 0 < k := by omega
  let t := (Icc 1 X).filter (fun A => A % M = b % M)
  let s := (disc k M (k*b) (k*X)).filter (fun z => z.1.Coprime z.2)
  have ht : (s : Set (ℕ × ℕ)).MapsTo (fun z => N z / k) t := by
    intro z hz
    obtain ⟨_,h1,_,h2,h3⟩ := (mem_disc k).mp (mem_filter.mp (show z ∈ s from hz)).1
    obtain ⟨ho,he⟩ := (shape_iff hk z).mp h2
    have hu := Nat.le_of_mul_le_mul_left (he.symm.le.trans h1) kp
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,hu⟩,?_⟩
    · change 1 ≤ N z / k
      obtain ⟨j,hj⟩ := ho
      rw [hj]
      exact Nat.le_add_left _ _
    · apply Nat.ModEq.cancel_left_of_coprime hc.symm
      rw [← he]
      exact h3
  rw [card_eq_sum_card_fiberwise ht]
  apply sum_congr rfl
  intro A hA
  obtain ⟨hA,hb⟩ := mem_filter.mp hA
  have hu := Nat.mul_le_mul_left k (mem_Icc.mp hA).2
  split_ifs with h
  · apply congrArg Finset.card
    ext z
    simp only [s, mem_filter, mem_disc, primitivePairs, mem_product, mem_Icc]
    constructor
    · rintro ⟨⟨⟨hp,_⟩,_⟩,he,hco⟩
      change N z = k*A at he
      have hd : N z / k = A := by rw [he,Nat.mul_div_cancel_left _ kp]
      refine ⟨⟨⟨hp,he.le.trans hu,kp,(shape_iff hk z).mpr ?_,?_⟩,hco⟩,hd⟩
      · rw [hd]
        exact ⟨h,he⟩
      · rw [he]
        exact Nat.ModEq.mul_left k (show A ≡ b [MOD M] from hb)
    · rintro ⟨⟨⟨hp,_,_,hs,_⟩,hco⟩,hd⟩
      have he := ((shape_iff hk z).mp hs).2
      rw [hd] at he
      unfold N at he
      exact ⟨⟨⟨hp,by nlinarith⟩,⟨by omega,by nlinarith⟩⟩,he,hco⟩
  · symm
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    have hs := ((mem_disc k).mp (mem_filter.mp hz).1).2.2.2.1
    have ho := ((shape_iff hk z).mp hs).1
    rw [he] at ho
    exact h ho

lemma parity_mass (hk : k = 1 ∨ k = 2) : k * (patterns k).card = 2 := by
  rcases hk with rfl | rfl <;> decide

end A121087Team.DiscAP

namespace A121087Team
open Finset Filter

namespace DiscAP

/-- Two parity patterns below X and one below 2X give equal limiting mass. -/
theorem mode_limit {k M : ℕ} (hk : k = 1 ∨ k = 2) (hc : k.Coprime M)
    (hM : 0 < M) (hs : Squarefree M) (hp : ∀ p ∈ M.primeFactors, p % 20 = 1)
    {b : ℕ} (hb : b.Coprime M) :
    Tendsto (fun X : ℕ => ((∑ A ∈ (Icc 1 X).filter (fun A => A % M = b % M),
      (if Odd A then (primitivePairs (k*A)).card else 0) : ℕ) : ℝ) / X) atTop
      (nhds ((∑' m : ℕ, coeff M m) * (Real.pi * (M.totient : ℝ) / (8 * (M : ℝ)^2)) /
        Real.sqrt 5)) := by
  have kp : 0 < k := by omega
  have ht : Tendsto (fun X : ℕ => k*X) atTop atTop :=
    tendsto_atTop_mono (fun x => Nat.le_mul_of_pos_left x kp) tendsto_id
  have h := ((remove_gcd k (hc.mul_left hb) (disc_limit k M hM hs hp)).comp ht).const_mul (k : ℝ)
  have he : (k : ℝ) * ((∑' m : ℕ, coeff M m) *
      ((↑(patterns k).card : ℝ) * Real.pi * (M.totient : ℝ) / (16 * (M : ℝ)^2 * Real.sqrt 5))) =
      (∑' m : ℕ, coeff M m) * (Real.pi * (M.totient : ℝ) / (8 * (M : ℝ)^2)) /
        Real.sqrt 5 := by
    have hh : (k : ℝ) * (patterns k).card = 2 := by exact_mod_cast parity_mass hk
    rw [show (16:ℝ) = 2 * 8 by norm_num]
    calc
      _ = ((k : ℝ) * (patterns k).card) * (∑' m : ℕ, coeff M m) *
          (Real.pi * (M.totient : ℝ) / (16 * (M : ℝ)^2)) / Real.sqrt 5 := by ring
      _ = _ := by rw [hh]; ring
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with X hX
  simp only [Function.comp_apply, fiber hk hc b X, Nat.cast_mul]
  field_simp

end DiscAP

/-- Mean number of roots in any unit progression with squarefree split modulus. -/
theorem ap_mean_value_d5 (M : ℕ) (hM_pos : 0 < M) (hM_sf : Squarefree M)
    (hM_primes : ∀ p ∈ M.primeFactors, p % 20 = 1)
    (b : ℕ) (hb : Nat.Coprime b M) :
    Filter.Tendsto
      (fun X : ℕ =>
        ((∑ A ∈ (Finset.Icc 1 X).filter (fun A => A % M = b % M), W 5 A : ℕ) : ℝ) / X)
      Filter.atTop
      (nhds ((4 / (Real.pi * Real.sqrt 5)) / (Nat.totient M : ℝ) *
        ∏ p ∈ M.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) + 1))) := by
  let D := Real.pi * (M.totient : ℝ) / (8 * (M : ℝ)^2)
  let F (X : ℕ) := (Icc 1 X).filter (fun A => A % M = b % M)
  let g (k A : ℕ) := if Odd A then (primitivePairs (k*A)).card else 0
  let L := (1 / Real.pi) / (Nat.totient M : ℝ) *
    ∏ p ∈ M.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) + 1)
  have hc : (∑' m : ℕ, DiscAP.coeff M m) * D = L :=
    mobius_AP_constant M hM_pos hM_sf hM_primes
  have co : Nat.Coprime 2 M := by
    apply (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
    intro hd
    have e := hM_primes 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hM_pos.ne'⟩)
    norm_num at e
  have h1 := DiscAP.mode_limit (.inl rfl) (Nat.coprime_one_left M) hM_pos hM_sf hM_primes hb
  have h2 := DiscAP.mode_limit (.inr rfl) co hM_pos hM_sf hM_primes hb
  have h := (h1.add h2).const_mul 2
  have elt : 2 * ((∑' m : ℕ, DiscAP.coeff M m) * D / Real.sqrt 5 +
      (∑' m : ℕ, DiscAP.coeff M m) * D / Real.sqrt 5) =
      (4 / (Real.pi * Real.sqrt 5)) / (Nat.totient M : ℝ) *
        ∏ p ∈ M.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) + 1) := by
    rw [hc]
    unfold L
    ring
  rw [elt] at h
  have delta (a : ℕ) : Tendsto (fun X : ℕ => (if a % M = b % M then (1:ℝ) else 0) / X)
      atTop (nhds 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have result := (h.add (delta 5)).sub (delta 1)
  rw [add_zero,sub_zero] at result
  refine result.congr' ?_
  filter_upwards [eventually_ge_atTop 5] with X hx
  have eq : ∑ A ∈ F X, (W 5 A + if A = 1 then 1 else 0) =
      2 * ((∑ A ∈ F X, g 1 A) + ∑ A ∈ F X, g 2 A) +
        ∑ A ∈ F X, if A = 5 then 1 else 0 := by
    rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro A _
    rw [W_five_eq]
    unfold g
    split <;> simp
  rw [sum_add_distrib] at eq
  have one : (∑ A ∈ F X, if A = 1 then (1:ℕ) else 0) =
      if 1 % M = b % M then 1 else 0 := by
    simp [F, show 1 ≤ X by omega, sum_ite_eq']
  have five : (∑ A ∈ F X, if A = 5 then (1:ℕ) else 0) =
      if 5 % M = b % M then 1 else 0 := by
    simp [F, hx, sum_ite_eq']
  rw [one,five] at eq
  have re := congrArg (fun n : ℕ => (n : ℝ)) eq
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at re
  rw [← add_div, ← mul_div_assoc, ← add_div, ← sub_div]
  exact congrArg (fun w : ℝ => w / X) (sub_eq_iff_eq_add.mpr re.symm)

end A121087Team

namespace A121087Team.Split
open Finset
noncomputable section

def R (n : ℕ) [NeZero n] : Finset (ZMod n) := univ.filter (fun x => x ^ 2 + 5 = 0)
def K (n : ℕ) [NeZero n] (h : ℤ) : ℂ := ∑ x ∈ R n, ZMod.stdAddChar ((h : ZMod n) * x)

private theorem crt_mem {m n : ℕ} [NeZero m] [NeZero n] (co : m.Coprime n)
    (x : ZMod (m*n)) :
    x ∈ R (m*n) ↔ ZMod.chineseRemainder co x ∈ R m ×ˢ R n := by
  simp only [R, mem_product, mem_filter, mem_univ, true_and]
  rw [← (ZMod.chineseRemainder co).injective.eq_iff, map_add, map_ofNat,
    map_zero, map_pow, Prod.ext_iff]
  simp only [pow_two, Prod.fst_add, Prod.fst_mul, Prod.fst_ofNat, Prod.fst_zero,
    Prod.snd_add, Prod.snd_mul, Prod.snd_ofNat, Prod.snd_zero]

theorem crtCard {m n : ℕ} [NeZero m] [NeZero n] (co : m.Coprime n) :
    (R (m*n)).card = (R m).card * (R n).card := by
  rw [← card_product]
  exact card_equiv (ZMod.chineseRemainder co).toEquiv (crt_mem co)

theorem crtSum {m n : ℕ} [NeZero m] [NeZero n] (co : m.Coprime n)
    (f : ZMod m → ZMod n → ℂ) :
    (∑ x ∈ R (m*n), f (ZMod.chineseRemainder co x).1 (ZMod.chineseRemainder co x).2)
    = ∑ y ∈ R m, ∑ z ∈ R n, f y z := by
  rw [← sum_product']
  exact sum_equiv (ZMod.chineseRemainder co).toEquiv (crt_mem co) (fun _ _ => rfl)

theorem crtK {m n : ℕ} [NeZero m] [NeZero n] (co : m.Coprime n)
    (h u v : ℤ) (uv : n * u + m * v = (1:ℤ)) :
    K (m*n) h = K m (h*u) * K n (h*v) := by
  unfold K
  rw [sum_mul]
  simp_rw [mul_sum]
  rw [← crtSum co (fun y z =>
    ZMod.stdAddChar (((h*u : ℤ) : ZMod m) * y) * ZMod.stdAddChar (((h*v : ℤ) : ZMod n) * z))]
  refine sum_congr rfl fun x _ => ?_
  obtain ⟨t,rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast]
  simp only [Prod.fst_intCast, Prod.snd_intCast, ← Int.cast_mul, ZMod.stdAddChar_coe,
    ← Complex.exp_add]
  congr 1
  push_cast
  have huv : (n : ℂ) * u + m * v = 1 := by exact_mod_cast uv
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  calc
    _ = 2 * Real.pi * Complex.I * ((h : ℂ) * t) / ((m : ℂ) * n) *
        ((n : ℂ) * u + m * v) := by rw [huv,mul_one]
    _ = _ := by field_simp

end
end A121087Team.Split



noncomputable section

namespace A121087Team
open Finset
open scoped ComplexConjugate

/-- A pointwise estimate turning the local defect into a linear character sum. -/
private theorem defect_point {p : ℕ} [Fact p.Prime] (z : ZMod p) :
    (1 - (ZMod.stdAddChar (z + z)).re) / 4 ≤
      1 - ‖ZMod.stdAddChar z + ZMod.stdAddChar (-z)‖ / 2 := by
  have hc : conj (ZMod.stdAddChar (-z)) = ZMod.stdAddChar z := by
    rw [AddChar.starComp_apply (by rw [ringChar.eq (ZMod p) p]; exact (Fact.out : p.Prime).pos),
      AddChar.inv_apply,neg_neg]
  have hn (a : ZMod p) : Complex.normSq (ZMod.stdAddChar a) = 1 := by
    rw [ZMod.stdAddChar_apply, Circle.normSq_coe]
  have h : ‖ZMod.stdAddChar z + ZMod.stdAddChar (-z)‖ ^ 2 =
      1 + 1 + 2 * (ZMod.stdAddChar (z + z)).re := by
    rw [Complex.sq_norm, Complex.normSq_add, hn, hn, hc, AddChar.map_add_eq_mul]
  nlinarith [sq_nonneg (2 - ‖ZMod.stdAddChar z + ZMod.stdAddChar (-z)‖)]

/-- The nonzero residue classes lose at least one quarter of their mass. -/
theorem localDefect {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (c : ZMod p) (hc : c ≠ 0) :
    ((p : ℝ) - 1) / 4 ≤ ∑ x : (ZMod p)ˣ,
      (1 - ‖ZMod.stdAddChar (c * (x : ZMod p)⁻¹) +
        ZMod.stdAddChar (-(c * (x : ZMod p)⁻¹))‖ / 2) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hc2 : c + c ≠ 0 := by rw [← two_mul]; exact mul_ne_zero h2 hc
  have vanish := AddChar.sum_mulShift (c+c) (ZMod.isPrimitive_stdAddChar p)
  rw [if_neg hc2] at vanish
  let f (z : ZMod p) : ℝ := (1 - (ZMod.stdAddChar (z * (c+c))).re) / 4
  have whole : ∑ z : ZMod p, f z = (p : ℝ) / 4 := by
    unfold f
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Complex.re_sum, vanish]
    simp [ZMod.card]
  have erase : ∑ z ∈ univ.erase (0 : ZMod p), f z = (p : ℝ) / 4 := by
    rw [Finset.sum_erase_eq_sub (mem_univ _), whole]
    simp [f]
  calc
    _ ≤ (p : ℝ) / 4 := by linarith
    _ = ∑ z ∈ univ.erase (0 : ZMod p), f z := erase.symm
    _ = ∑ x : (ZMod p)ˣ, f (x : ZMod p)⁻¹ := by
      symm
      refine sum_bij (fun x _ => (x : ZMod p)⁻¹) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro x _
        exact mem_erase.mpr ⟨inv_ne_zero x.ne_zero,mem_univ _⟩
      · intro x _ y _ h
        exact Units.ext (inv_injective h)
      · intro z hz
        exact ⟨Units.mk0 z⁻¹ (inv_ne_zero (mem_erase.mp hz).1), mem_univ _, inv_inv z⟩
    _ ≤ _ := by
      refine sum_le_sum (fun x _ => ?_)
      unfold f
      rw [mul_add,mul_comm _ c]
      exact defect_point _

end A121087Team
end



namespace A121087Team
open Finset Filter

private theorem apLift_scale {p : ℕ} (hp : 0 < p) (S : ℕ → ℝ) (C : ℝ)
    (h : Tendsto (fun X : ℕ => S X / X) atTop (nhds C)) :
    Tendsto (fun X : ℕ => S (X / p) / X) atTop (nhds (C / p)) := by
  have hf : Tendsto (fun X : ℕ => ((X / p : ℕ) : ℝ) / X) atTop (nhds (1 / (p : ℝ))) := by
    have hh := (tendsto_nat_floor_mul_div_atTop (a := 1 / (p : ℝ)) (by positivity)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine hh.congr' (Eventually.of_forall fun X => ?_)
    simp only [Function.comp_apply, one_div, inv_mul_eq_div, Nat.floor_div_eq_div]
  rw [show C / (p : ℝ) = C * (1 / (p : ℝ)) by ring]
  refine ((h.comp (Nat.tendsto_div_const_atTop hp.ne')).mul hf).congr' ?_
  filter_upwards [eventually_ge_atTop p] with X hX
  have pos : 0 < X / p := Nat.div_pos hX hp
  have ne : ((X / p : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply]
  rw [← mul_div_assoc, div_mul_cancel₀ _ ne]

private theorem apLift_class {p M b : ℕ} [Fact p.Prime] (hM : 0 < M) (hpM : p.Coprime M)
    (hb : b.Coprime M)
    (u : (ZMod p)ˣ) :
    ∃ a : ℕ, a.Coprime (p*M) ∧ ∀ B : ℕ,
      (B % (p*M) = a % (p*M) ↔ (B : ZMod p) = (u : ZMod p) ∧ (p*B) % M = b % M) := by
  have : NeZero M := ⟨hM.ne'⟩
  let r := ((p : ZMod M)⁻¹ * b).val
  have pr : p*r ≡ b [MOD M] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp only [r, Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_assoc,
      ZMod.coe_mul_inv_eq_one p hpM, one_mul]
  obtain ⟨a, au, ar⟩ := Nat.chineseRemainder hpM (u : ZMod p).val r
  have hu : (a : ZMod p) = (u : ZMod p) := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr au, ZMod.natCast_zmod_val]
  have ha : p*a ≡ b [MOD M] := (ar.mul_left p).trans pr
  have hh : (p*a).Coprime M := by
    rw [← ZMod.isUnit_iff_coprime, (ZMod.natCast_eq_natCast_iff _ _ _).mpr ha]
    exact (ZMod.isUnit_iff_coprime _ _).mpr hb
  refine ⟨a, Nat.coprime_mul_iff_right.mpr ⟨?_,(Nat.coprime_mul_iff_left.mp hh).2⟩, ?_⟩
  · rw [← ZMod.isUnit_iff_coprime, hu]
    exact u.isUnit
  intro B
  change B ≡ a [MOD p*M] ↔ (B : ZMod p) = (u : ZMod p) ∧ p*B ≡ b [MOD M]
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hpM, ← hu, ZMod.natCast_eq_natCast_iff]
  exact and_congr_right (fun _ => ⟨fun h => (h.mul_left p).trans ha,
    fun h => Nat.ModEq.cancel_left_of_coprime hpM.symm (h.trans ha.symm)⟩)

private theorem apLift_reindex {p M b : ℕ} [Fact p.Prime] (g : ℕ → ℝ) (f : ZMod p → ℝ)
    (a : (ZMod p)ˣ → ℕ) (ha : ∀ u : (ZMod p)ˣ, ∀ B : ℕ,
      B % (p*M) = a u % (p*M) ↔ (B : ZMod p) = (u : ZMod p) ∧ (p*B) % M = b % M)
    (X : ℕ) :
    (∑ A ∈ (Icc 1 X).filter (fun A => A % M = b % M),
      if p ∣ A ∧ p.Coprime (A / p) then g (A / p) * f ((A / p : ℕ) : ZMod p) else 0) =
    ∑ u : (ZMod p)ˣ, (∑ B ∈ (Icc 1 (X / p)).filter
      (fun B => B % (p*M) = a u % (p*M)), g B) * f (u : ZMod p) := by
  have hp := (Fact.out : p.Prime).pos
  let T := (Icc 1 (X/p)).filter fun B => (p*B) % M = b % M ∧ p.Coprime B
  calc
    _ = ∑ B ∈ T, g B * f (B : ZMod p) := by
      rw [← sum_filter]
      symm
      refine sum_bij (fun B _ => p*B) ?_ ?_ ?_ ?_
      · intro B hB
        obtain ⟨hB,h1,h2⟩ := mem_filter.mp hB
        obtain ⟨lo,hi⟩ := mem_Icc.mp hB
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,h1⟩,
          dvd_mul_right _ _, by rwa [Nat.mul_div_cancel_left B hp]⟩
        · exact Nat.mul_pos hp lo
        · rw [mul_comm]
          exact (Nat.le_div_iff_mul_le hp).mp hi
      · intro B _ D _ eq
        exact Nat.eq_of_mul_eq_mul_left hp eq
      · intro A hA
        obtain ⟨hA,d,c⟩ := mem_filter.mp hA
        obtain ⟨hA,h1⟩ := mem_filter.mp hA
        obtain ⟨lo,hi⟩ := mem_Icc.mp hA
        refine ⟨A/p, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,Nat.div_le_div_right hi⟩,
          by rwa [Nat.mul_div_cancel' d], c⟩,Nat.mul_div_cancel' d⟩
        exact Nat.div_pos (Nat.le_of_dvd lo d) hp
      · intro B _
        rw [Nat.mul_div_cancel_left B hp]
    _ = _ := by
      simp_rw [sum_mul, sum_filter]
      rw [sum_comm]
      unfold T
      rw [sum_filter]
      refine sum_congr rfl fun B _ => ?_
      simp_rw [ha]
      by_cases good : (p*B) % M = b % M ∧ p.Coprime B
      · let u := ZMod.unitOfCoprime B good.2.symm
        rw [if_pos good, sum_eq_single u]
        · simp [u,good.1]
        · intro v _ h
          rw [if_neg]
          exact fun hv => h (Units.ext hv.1.symm)
        · simp
      · rw [if_neg good, sum_eq_zero]
        intro v _
        rw [if_neg]
        intro hv
        apply good
        exact ⟨hv.2, ((ZMod.isUnit_iff_coprime _ _).mp (hv.1.symm ▸ v.isUnit)).symm⟩

/-- Extract the terms with exactly one factor of p in an arithmetic progression.
The average of their remaining weight is uniform over the units modulo p. -/
theorem apLift {p M b : ℕ} [Fact p.Prime] (hM : 0 < M) (hpM : p.Coprime M)
    (hb : b.Coprime M) (g : ℕ → ℝ) (f : ZMod p → ℝ) (C : ℝ)
    (hm : ∀ a : ℕ, a.Coprime (p*M) → Tendsto (fun X : ℕ =>
      (∑ A ∈ (Icc 1 X).filter (fun A => A % (p*M) = a % (p*M)), g A) / X)
        atTop (nhds C)) :
    Tendsto (fun X : ℕ => (∑ A ∈ (Icc 1 X).filter (fun A => A % M = b % M),
      if p ∣ A ∧ p.Coprime (A / p) then g (A / p) * f ((A / p : ℕ) : ZMod p) else 0) / X)
      atTop (nhds (C / p * ∑ x : (ZMod p)ˣ, f (x : ZMod p))) := by
  choose a hc ha using apLift_class hM hpM hb
  simp_rw [apLift_reindex g f a ha, sum_div]
  rw [mul_sum]
  apply tendsto_finsetSum
  intro u _
  simp_rw [mul_div_right_comm]
  exact (apLift_scale (Fact.out : p.Prime).pos
    (fun Y => ∑ B ∈ (Icc 1 Y).filter (fun B => B % (p*M) = a u % (p*M)), g B)
    C (hm (a u) (hc u))).mul_const (f (u : ZMod p))

end A121087Team



namespace A121087Team.Split
noncomputable section
open Finset

/-- Density of a unit class modulo the product of the chosen split primes. -/
def dens (M : ℕ) : ℝ :=
  (4 / (Real.pi * Real.sqrt 5)) / (Nat.totient M : ℝ) *
    ∏ p ∈ M.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) + 1)

theorem dens_pos {M : ℕ} (hm : 0 < M) : 0 < dens M := by
  have ht := Nat.totient_pos.mpr hm
  unfold dens
  refine mul_pos (by positivity) (prod_pos fun p hp => ?_)
  have one : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  exact div_pos (sub_pos.mpr one) (by positivity)

theorem dens_mul {p M : ℕ} (hp : p.Prime) (hm : 0 < M) (hc : p.Coprime M) :
    dens (p*M) = dens M / ((p : ℝ) + 1) := by
  have dis := hc.disjoint_primeFactors
  have one : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have ht : (0 : ℝ) < Nat.totient M := by exact_mod_cast Nat.totient_pos.mpr hm
  have hsub := sub_pos.mpr one
  unfold dens
  rw [hc.primeFactors_mul, prod_union dis, hp.primeFactors, prod_singleton,
    Nat.totient_mul hc,Nat.totient_prime hp,Nat.cast_mul,Nat.cast_sub hp.one_le,Nat.cast_one]
  field_simp

theorem dens_one : dens 1 = 4 / (Real.pi * Real.sqrt 5) := by
  simp [dens, Nat.totient_one]

theorem ap_extend {p M : ℕ} (hp : p.Prime) (hp1 : p % 20 = 1) (hm : 0 < M)
    (hc : p.Coprime M) (hs : Squarefree M) (hg : ∀ q ∈ M.primeFactors, q % 20 = 1) :
    Squarefree (p*M) ∧ ∀ q ∈ (p*M).primeFactors, q % 20 = 1 := by
  refine ⟨(Nat.squarefree_mul hc).mpr ⟨hp.prime.squarefree,hs⟩, ?_⟩
  rw [Nat.primeFactors_mul hp.ne_zero hm.ne',hp.primeFactors]
  intro q hq
  rcases mem_union.mp hq with h | h
  · exact (mem_singleton.mp h).symm ▸ hp1
  · exact hg q h

end
end A121087Team.Split



namespace A121087Team
open Finset Filter ArithmeticFunction ArithmeticFunction.vonMangoldt
open scoped Topology
noncomputable section

/-- A residue-class pole forces divergence of the ordinary reciprocal primes.
After scaling by x - 1, each prime term is at most 1/p, uniformly for x > 1. -/
theorem splitPrimeDivergence {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ¬ Summable fun n : ℕ => if n.Prime ∧ (n : ZMod q) = a then 1 / (n : ℝ) else 0 := by
  intro H
  let f (x : ℝ) (n : ℕ) := (residueClass a n / (n : ℝ) ^ x) * (x - 1)
  have ht : Tendsto (fun x => ∑' n, f x n) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have hc (n : ℕ) : Tendsto (fun x => f x n) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
      rcases n.eq_zero_or_pos with rfl | hn
      · simp [f]
      have hp : (n : ℝ) ≠ 0 := by positivity
      have hcont : Continuous fun x => f x n := by
        unfold f
        fun_prop (disch := intros; positivity)
      simpa [f] using (hcont.continuousWithinAt (x := 1) (s := Set.Ioi 1)).tendsto
    have hs := H.add (summable_residueClass_non_primes_div a)
    suffices Tendsto (fun x => ∑' n, f x n) (𝓝[>] (1 : ℝ)) (𝓝 (∑' _n : ℕ, (0 : ℝ))) by
      simpa using this
    refine tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => 0) hs hc ?_
    filter_upwards [Ioc_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with x hx
    intro n
    have hpos : 0 < x - 1 := sub_pos.mpr hx.1
    have hle : x - 1 ≤ 1 := by linarith [hx.2]
    have hn0 := residueClass_nonneg a n
    change ‖f x n‖ ≤ _ + _
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f x n by unfold f; positivity)]
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [f]
    have hp : (0 : ℝ) < n := by positivity
    by_cases h : n.Prime
    · by_cases eq : (n : ZMod q) = a
      · have hv : residueClass a n = Real.log n := by
          simp [residueClass, eq, vonMangoldt_apply_prime h]
        simp only [f,h,eq,hv,true_and,if_true,zero_div,add_zero]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hp, one_mul]
        have hl := (le_div_iff₀ hpos).mp (Real.log_le_rpow_div hp.le hpos)
        calc
          _ ≤ (n : ℝ) ^ (x-1) * n := mul_le_mul_of_nonneg_right hl hp.le
          _ = _ := by rw [← Real.rpow_add_one hp.ne', sub_add_cancel]
      · simp [f,h,eq,residueClass]
    · simp only [f,h,false_and,if_false,zero_add]
      refine (mul_le_of_le_one_right (by positivity) hle).trans ?_
      apply div_le_div_of_nonneg_left hn0 hp
      conv_lhs => rw [← Real.rpow_one n]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hx.1.le
  obtain ⟨C,hC⟩ := LSeries_residueClass_lower_bound ha
  have hc : Tendsto (fun x : ℝ => C * (x-1)) (𝓝[>] 1) (𝓝 0) := by
    have hcont : Continuous fun x : ℝ => C * (x-1) := by fun_prop
    simpa using (hcont.continuousWithinAt (x := 1) (s := Set.Ioi 1)).tendsto
  have hlim : (q.totient : ℝ)⁻¹ ≤ 0 + 0 := by
    apply ge_of_tendsto (ht.add hc)
    filter_upwards [Ioc_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with x hx
    simp only [f,tsum_mul_right,← add_mul]
    exact (div_le_iff₀ (sub_pos.mpr hx.1)).mp (sub_le_iff_le_add.mp (hC hx))
  have hq : 0 < (q.totient : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast q.totient.pos_of_neZero)
  linarith

theorem smallPrimeProduct (h : ℤ) (hh : h ≠ 0) (ε : ℝ) (he : 0 < ε) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p % 20 = 1 ∧ ¬ p ∣ h.natAbs) ∧
      (∏ p ∈ P, (1 - 1 / (4 * (p : ℝ)))) < ε := by
  let good (p : ℕ) := p.Prime ∧ p % 20 = 1 ∧ ¬ p ∣ h.natAbs
  classical
  let g (n : ℕ) : ℝ := if good n then 1 / (n : ℝ) else 0
  have hns : ¬ Summable g := by
    intro hsum
    apply splitPrimeDivergence (a := (1 : ZMod 20)) isUnit_one
    refine (summable_congr_atTop ?_).mp hsum
    filter_upwards [eventually_gt_atTop h.natAbs] with p hp
    have hd : ¬ p ∣ h.natAbs :=
      fun hdiv => hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hh) hdiv)
    have hmod : (p : ZMod 20) = 1 ↔ p % 20 = 1 := by
      simpa using ZMod.natCast_eq_natCast_iff' p 1 20
    simp [g, good,hd,hmod]
  obtain ⟨s,hs⟩ : ∃ s : Finset ℕ, -4 * Real.log ε < ∑ n ∈ s, g n := by
    by_contra! hbound
    exact hns (summable_of_sum_le (fun n => by unfold g; split <;> positivity) hbound)
  let P := s.filter good
  refine ⟨P, fun p hp => (mem_filter.mp hp).2, ?_⟩
  have hsum : -4 * Real.log ε < ∑ n ∈ P, 1 / (n : ℝ) := by
    simpa only [P,sum_filter,g] using hs
  calc
    _ ≤ ∏ p ∈ P, Real.exp (-(1 / (4 * (p : ℝ)))) := by
      apply Finset.prod_le_prod
      · intro p hp
        have hprime := ((mem_filter.mp hp).2 : good p).1
        have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
        exact sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by linarith))
      · intro p _
        rw [sub_eq_neg_add]
        exact Real.add_one_le_exp _
    _ = Real.exp ((-1 / 4) * ∑ n ∈ P, 1 / (n : ℝ)) := by
      rw [← Real.exp_sum,mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    _ < ε := by rw [← Real.lt_log_iff_exp_lt he]; linarith

end
end A121087Team

namespace A121087Team
open Finset Filter
open scoped Topology
noncomputable section

namespace Split

theorem sumR (A : ℕ) [NeZero A] (f : ZMod (2*A) → ℂ) :
    (∑ u ∈ roots 5 A, f u) = ∑ x ∈ R (2*A), f x := by
  apply sum_bij' (fun (u : ℕ) _ => (u : ZMod (2*A))) (fun (x : ZMod (2*A)) _ => x.val)
  · intro u hu
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simpa using (ZMod.natCast_eq_zero_iff (u^2+5) (2*A)).mpr (mem_filter.mp hu).2
  · intro x hx
    refine mem_filter.mpr ⟨mem_range.mpr x.val_lt,?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    simpa using (mem_filter.mp hx).2
  · intro u hu
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hu).1)]
  · intro x _
    exact ZMod.natCast_zmod_val x
  · intros
    rfl

theorem cardR (A : ℕ) [NeZero A] : (R (2*A)).card = W 5 A := by
  have hh := sumR A (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hh
  unfold W
  exact_mod_cast hh.symm

theorem expEq (A : ℕ) [NeZero A] (h : ℤ) :
    (∑ u ∈ roots 5 A, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) *
        ((u : ℝ) / (2 * A)))) = K (2*A) h := by
  unfold K
  rw [← sumR]
  refine sum_congr rfl fun u _ => ?_
  have eq : (h : ZMod (2*A)) * u = ((h * (u : ℤ) : ℤ) : ZMod (2*A)) := by simp
  rw [eq,ZMod.stdAddChar_coe]
  push_cast
  ring_nf

def Good (p : ℕ) : Prop := Nat.Prime p ∧ p % 20 = 1

theorem five {p : ℕ} (hp : Good p) : 5 ≤ p := by
  have := hp.1.two_le
  have := hp.2
  omega

theorem hasRoot (p : ℕ) (hp : Good p) : ∃ y : ZMod p, y ^ 2 = -5 := by
  have : Fact p.Prime := ⟨hp.1⟩
  have hp4 : p % 4 = 1 := by have := hp.2; omega
  have one : (p : ZMod 5) = 1 := by
    have e : p % 5 = 1 := by have := hp.2; omega
    simpa using (ZMod.natCast_eq_natCast_iff' p 1 5).mpr (by simpa using e)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have sq : IsSquare ((5 : ℕ) : ZMod p) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp4 (by decide : (5 : ℕ) ≠ 2)).mpr
      (by rw [one]; exact ⟨1,by simp⟩)
  have neg := ZMod.exists_sq_eq_neg_one_iff (p := p) |>.mpr (by omega)
  obtain ⟨y,hy⟩ := neg.mul sq
  push_cast at hy
  exact ⟨y,by rw [pow_two,← hy]; ring⟩

open scoped Classical in
def rt (p : ℕ) : ZMod p := if hp : Good p then (hasRoot p hp).choose else 0

theorem rt_sq {p : ℕ} (hp : Good p) : rt p ^ 2 = -5 := by
  rw [rt,dif_pos hp]
  exact (hasRoot p hp).choose_spec

theorem two_ne {p : ℕ} (hp : Good p) : (2 : ZMod p) ≠ 0 := by
  rw [← Nat.cast_two, Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by have := five hp; omega)

theorem rt_ne {p : ℕ} (hp : Good p) : rt p ≠ 0 := by
  have : Fact p.Prime := ⟨hp.1⟩
  intro h
  have := rt_sq hp
  rw [h] at this
  have nz : ((5 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by have := hp.1.two_le; have := hp.2; omega)
  exact nz (by simpa using this.symm)

theorem pairR {p : ℕ} [NeZero p] (hp : Good p) : R p = {rt p,-rt p} := by
  have : Fact p.Prime := ⟨hp.1⟩
  ext x
  simp only [R,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
  rw [← sq_eq_sq_iff_eq_or_eq_neg,rt_sq hp]
  exact add_eq_zero_iff_eq_neg

theorem cardPair {p : ℕ} [NeZero p] (hp : Good p) : (R p).card = 2 := by
  have : Fact p.Prime := ⟨hp.1⟩
  have ne : rt p ≠ -rt p := by
    intro h
    exact mul_ne_zero (two_ne hp) (rt_ne hp) (by rw [two_mul,add_eq_zero_iff_eq_neg.mpr h])
  rw [pairR hp,card_pair ne]

abbrev Coeff := (p : ℕ) → ZMod p

open scoped Classical in
def ratio (p : ℕ) (z : ZMod p) : ℝ :=
  if _hp : NeZero p then ‖ZMod.stdAddChar z + ZMod.stdAddChar (-z)‖ / 2 else 1

def factor (c : Coeff) (p A : ℕ) : ℝ :=
  if p ∣ A ∧ p.Coprime (A / p) then ratio p (c p * (↑(A / p) : ZMod p)⁻¹) else 1

def scale (c : Coeff) (p : ℕ) : Coeff := fun q => c q * (p : ZMod q)⁻¹

def weight (P : Finset ℕ) (c : Coeff) (A : ℕ) : ℝ :=
  W 5 A * ∏ p ∈ P, factor c p A

theorem good_coprime_two {p : ℕ} (hp : Good p) : p.Coprime 2 := by
  exact hp.1.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide)
    (by have := five hp; omega))

theorem W_mul {p B : ℕ} (hp : Good p) (co : p.Coprime B) :
    W 5 (p*B) = 2 * W 5 B := by
  have : NeZero p := ⟨hp.1.ne_zero⟩
  have : NeZero B := ⟨by
    intro e
    rw [e,Nat.coprime_zero_right] at co
    exact hp.1.ne_one co⟩
  have h := crtCard ((good_coprime_two hp).mul_right co)
  rw [cardPair hp,cardR] at h
  rw [← cardR]
  have same (a b : ℕ) [NeZero a] [NeZero b] (e : a = b) : (R a).card = (R b).card := by subst b; rfl
  exact (same _ _ (by ring : 2*(p*B) = p*(2*B))).trans h

theorem factor_mul {p q : ℕ} (hp : Good p) (hq : Good q) (ne : q ≠ p) (c : Coeff) (B : ℕ) :
    factor c q (p*B) = factor (scale c p) q B := by
  have : Fact q.Prime := ⟨hq.1⟩
  have co : q.Coprime p := (Nat.coprime_primes hq.1 hp.1).mpr ne
  have iff : q ∣ p*B ↔ q ∣ B := co.dvd_mul_left
  unfold factor
  by_cases dvd : q ∣ B
  · have eq : p*B/q = p*(B/q) := Nat.mul_div_assoc p dvd
    have he : q.Coprime (p*(B/q)) ↔ q.Coprime (B/q) := Nat.coprime_mul_iff_right.trans (and_iff_right co)
    simp only [iff,dvd,eq,he,true_and]
    simp only [scale,Nat.cast_mul,mul_inv,mul_assoc]
  · simp [iff,dvd]

theorem weight_mul {P : Finset ℕ} {p : ℕ} (hg : ∀ q ∈ P, Good q) (hp : Good p)
    (hn : p ∉ P) (c : Coeff) (B : ℕ) (co : p.Coprime B) :
    weight P c (p*B) = 2 * weight P (scale c p) B := by
  have eq := prod_congr (s₁ := P) (s₂ := P) rfl
    (fun q hq => factor_mul hp (hg q hq) (fun e => hn (e ▸ hq)) c B)
  unfold weight
  rw [W_mul hp co,eq,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]

def defect (p : ℕ) (u z : ZMod p) : ℝ := 1 - ratio p (u * z⁻¹)

def loss (p : ℕ) : ℝ :=
  if hp : p.Prime then
    have : Fact p.Prime := ⟨hp⟩
    ∑ x : (ZMod p)ˣ, defect p 1 x
  else 0

def shrink (p : ℕ) : ℝ := 1 - 2 * loss p / ((p : ℝ) * (p + 1))

theorem loss_eq {p : ℕ} [Fact p.Prime] (u : ZMod p) (hu : u ≠ 0) :
    ∑ x : (ZMod p)ˣ, defect p u x = loss p := by
  rw [loss,dif_pos (Fact.out : p.Prime)]
  let v := Units.mk0 _ hu
  refine Fintype.sum_equiv (Equiv.mulLeft v⁻¹) _ _ fun x => ?_
  change defect p u x = defect p 1 (↑(v⁻¹ * x) : ZMod p)
  unfold defect
  rw [Units.val_mul,Units.val_inv_eq_inv_val,mul_inv,inv_inv,one_mul]
  rfl

theorem shrink_bounds {p : ℕ} (hp : Good p) :
    0 ≤ shrink p ∧ shrink p ≤ 1 - 1 / (4 * (p : ℝ)) := by
  have : Fact p.Prime := ⟨hp.1⟩
  have hlo : ((p : ℝ) - 1) / 4 ≤ loss p := by
    rw [← loss_eq 1 one_ne_zero]
    simpa only [defect,ratio,dif_pos (inferInstance : NeZero p)] using
      localDefect (five hp) (1 : ZMod p) one_ne_zero
  have hhi : loss p ≤ (p : ℝ) - 1 := by
    rw [← loss_eq 1 one_ne_zero]
    calc
      _ ≤ ∑ _x : (ZMod p)ˣ, (1 : ℝ) := by
        apply sum_le_sum
        intro x _
        simp only [defect,ratio,dif_pos (inferInstance : NeZero p)]
        exact sub_le_self _ (by positivity)
      _ = _ := by
        simp [ZMod.card_units_eq_totient, Nat.totient_prime hp.1, Nat.cast_sub hp.1.one_le]
  have h5 : (5:ℝ) ≤ p := by exact_mod_cast five hp
  have pos : 0 < (p:ℝ) := by linarith
  unfold shrink
  constructor
  · rw [sub_nonneg,div_le_iff₀ (by positivity)]
    nlinarith
  · rw [sub_le_sub_iff_left, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

theorem insert_weight {P : Finset ℕ} {p : ℕ} (hg : ∀ q ∈ P, Good q) (hp : Good p)
    (hn : p ∉ P) (c : Coeff) (A : ℕ) :
    weight (insert p P) c A = weight P c A - 2 *
      (if p ∣ A ∧ p.Coprime (A / p) then
        weight P (scale c p) (A / p) * defect p (c p) ((A / p : ℕ) : ZMod p) else 0) := by
  have eq : weight (insert p P) c A = weight P c A * factor c p A := by
    unfold weight
    rw [prod_insert hn]
    ring
  rw [eq,factor]
  split
  · rename_i h
    have hmul := weight_mul hg hp hn c (A / p) h.2
    rw [Nat.mul_div_cancel' h.1] at hmul
    rw [hmul]
    unfold defect
    ring
  · ring

def AP : Prop :=
  ∀ (M : ℕ), 0 < M → Squarefree M → (∀ p ∈ M.primeFactors, p % 20 = 1) →
    ∀ b : ℕ, b.Coprime M →
    Tendsto (fun X : ℕ => ((∑ A ∈ (Icc 1 X).filter (fun A => A % M = b % M), W 5 A : ℕ) : ℝ) / X)
      atTop (nhds (dens M))

theorem mean_weight (ap : AP) (P : Finset ℕ) (hg : ∀ p ∈ P, Good p)
    (c : Coeff) (hc : ∀ p ∈ P, c p ≠ 0)
    (M : ℕ) (hm : 0 < M) (hs : Squarefree M) (hq : ∀ q ∈ M.primeFactors, q%20 = 1)
    (cop : ∀ p ∈ P, p.Coprime M) (b : ℕ) (hb : b.Coprime M) :
    Tendsto (fun X : ℕ => (∑ A ∈ (Icc 1 X).filter (fun A => A % M = b % M), weight P c A) / X)
      atTop (nhds (dens M * ∏ p ∈ P, shrink p)) := by
  induction P using Finset.induction_on generalizing M b c with
  | empty => simpa [weight] using ap M hm hs hq b hb
  | @insert p P hn ih =>
    have hp := hg p (mem_insert_self _ _)
    have : Fact p.Prime := ⟨hp.1⟩
    have hpM := cop p (mem_insert_self _ _)
    have good (q) (h : q ∈ P) := hg q (mem_insert_of_mem h)
    have nz (q) (h : q ∈ P) := hc q (mem_insert_of_mem h)
    have rel (q) (h : q ∈ P) := cop q (mem_insert_of_mem h)
    have dist (q) (h : q ∈ P) : q.Coprime p :=
      (Nat.coprime_primes (good q h).1 hp.1).mpr (fun e => hn (e ▸ h))
    have sc (q) (h : q ∈ P) : scale c p q ≠ 0 := by
      have : Fact q.Prime := ⟨(good q h).1⟩
      exact mul_ne_zero (nz q h) (inv_ne_zero (fun e =>
        (good q h).1.coprime_iff_not_dvd.mp (dist q h) ((ZMod.natCast_eq_zero_iff p q).mp e)))
    have old := ih good c nz M hm hs hq rel b hb
    obtain ⟨hs',hq'⟩ := ap_extend hp.1 hp.2 hm hpM hs hq
    have extra := apLift hm hpM hb (weight P (scale c p)) (defect p (c p)) _
      (ih good (scale c p) sc (p*M) (Nat.mul_pos hp.1.pos hm) hs' hq'
        (fun q h => (dist q h).mul_right (rel q h)))
    rw [loss_eq _ (hc p (mem_insert_self _ _)),dens_mul hp.1 hm hpM] at extra
    have H := old.sub (extra.const_mul 2)
    rw [prod_insert hn]
    have pos : 0 < (p:ℝ) := by exact_mod_cast hp.1.pos
    have eq (z : ℝ) : dens M * (shrink p * z) =
        dens M * z - 2 * (dens M / ((p:ℝ)+1) * z / p * loss p) := by
      unfold shrink
      field_simp
    rw [eq]
    refine H.congr' (Eventually.of_forall fun X => ?_)
    simp only [insert_weight good hp hn,sum_sub_distrib,← mul_sum,sub_div,mul_div_assoc]

end Split
end
end A121087Team

namespace A121087Team.Split
open Finset
noncomputable section

private def phaseCoeff (h : ℤ) : Coeff := fun q =>
  (h : ZMod q) * rt q * (2 : ZMod q)⁻¹

private theorem k_modulus {m n : ℕ} [NeZero m] [NeZero n] (eq : m = n) (h : ℤ) :
    K m h = K n h := by
  subst n
  rfl

private theorem weight_bezout (P : Finset ℕ) {p B : ℕ} {u v : ℤ}
    (uv : ((2*B : ℕ) : ℤ) * u + p * v = 1) (h : ℤ) :
    weight P (phaseCoeff (h*v)) B = weight P (scale (phaseCoeff h) p) B := by
  unfold weight
  congr 1
  refine prod_congr rfl fun q _ => ?_
  by_cases dvd : q ∣ B
  · have hb := (ZMod.natCast_eq_zero_iff B q).mpr dvd
    have hv : (p : ZMod q)⁻¹ = (v : ZMod q) := by
      apply ZMod.inv_eq_of_mul_eq_one
      have hh := congrArg (fun z : ℤ => (z : ZMod q)) uv
      simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,
        hb,mul_zero,zero_mul,zero_add,Int.cast_one] using hh
    have eq : phaseCoeff (h*v) q = scale (phaseCoeff h) p q := by
      simp only [scale, phaseCoeff, Int.cast_mul, hv]
      ring
    simp only [factor,eq]
  · simp [factor,dvd]

private theorem norm_k_prime {p B : ℕ} [Fact p.Prime] (hp : Good p) (h u v : ℤ)
    (uv : ((2*B : ℕ) : ℤ) * u + p * v = 1) (co : p.Coprime B) :
    ‖K p (h*u)‖ = 2 * factor (phaseCoeff h) p (p*B) := by
  have inv : ((2 : ZMod p) * B)⁻¹ = (u : ZMod p) := by
    apply ZMod.inv_eq_of_mul_eq_one
    have hh := congrArg (fun z : ℤ => (z : ZMod p)) uv
    change (↑(((2*B : ℕ) : ℤ) * u + p * v) : ZMod p) = ↑(1:ℤ) at hh
    rw [Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
      Nat.cast_mul,Nat.cast_two,ZMod.natCast_self,zero_mul,add_zero,Int.cast_one] at hh
    exact hh
  have eq : ((h*u : ℤ) : ZMod p) * rt p = phaseCoeff h p * (B : ZMod p)⁻¹ := by
    rw [Int.cast_mul, ← inv, mul_inv, phaseCoeff]
    ring
  have ne : rt p ≠ -rt p := by
    intro e
    exact mul_ne_zero (two_ne hp) (rt_ne hp) (by rw [two_mul,add_eq_zero_iff_eq_neg.mpr e])
  rw [K,pairR hp,sum_pair ne,mul_neg,eq]
  simp only [factor,dvd_mul_right,Nat.mul_div_cancel_left _ hp.1.pos,true_and]
  rw [if_pos co,ratio,dif_pos (inferInstance : NeZero p)]
  ring

theorem boundK {P : Finset ℕ} (hg : ∀ p ∈ P, Good p) (h : ℤ) (A : ℕ) [NeZero A] :
    ‖K (2*A) h‖ ≤ weight P (fun q => (h : ZMod q) * rt q * (2 : ZMod q)⁻¹) A := by
  change ‖K (2*A) h‖ ≤ weight P (phaseCoeff h) A
  induction P using Finset.induction_on generalizing h A with
  | empty =>
    unfold K
    apply (norm_sum_le _ _).trans
    simp [weight, ZMod.stdAddChar_apply, Circle.norm_coe, cardR]
  | @insert p P hn ih =>
    have hp := hg p (mem_insert_self _ _)
    have hP : ∀ q ∈ P, Good q := fun q hq => hg q (mem_insert_of_mem hq)
    have : Fact p.Prime := ⟨hp.1⟩
    have expand : weight (insert p P) (phaseCoeff h) A =
        factor (phaseCoeff h) p A * weight P (phaseCoeff h) A := by
      rw [weight,prod_insert hn,weight,mul_left_comm]
    rw [expand]
    by_cases cond : p ∣ A ∧ p.Coprime (A / p)
    · obtain ⟨B,eq⟩ := cond.1
      subst A
      have co := cond.2
      rw [Nat.mul_div_cancel_left _ hp.1.pos] at co
      have : NeZero B := ⟨right_ne_zero_of_mul (NeZero.ne (p*B))⟩
      have cop := (good_coprime_two hp).mul_right co
      obtain ⟨u,v,bez⟩ := Nat.isCoprime_iff_coprime.mpr cop.symm
      have uv : ((2*B : ℕ) : ℤ) * u + p * v = 1 := by rw [mul_comm _ u,mul_comm _ v,bez]
      have hi := ih hP (h*v) B
      rw [weight_bezout P uv] at hi
      rw [k_modulus (Nat.mul_left_comm 2 p B), crtK cop h u v uv, norm_mul,
        weight_mul hP hp hn _ B co]
      apply (mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans
      rw [norm_k_prime hp h u v uv co]
      exact le_of_eq (by ring)
    · rw [factor,if_neg cond,one_mul]
      exact ih hP h A

end
end A121087Team.Split

/-! === BEGIN ENDGAME === -/

namespace A121087Team
open Finset Filter

/-- Squeeze the normalized exponential sums between zero in norm and
averages of finite products with arbitrarily small limiting constants. -/
theorem finishCancel (h : ℤ) (hh : h ≠ 0)
    (bound : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p % 20 = 1 ∧ ¬ p ∣ h.natAbs) →
      ∃ (g : ℕ → ℝ) (C : ℝ), (∀ A : ℕ, 0 < A →
        ‖∑ u ∈ roots 5 A, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) *
          ((u : ℝ) / (2 * A)))‖ ≤ g A) ∧
        Tendsto (fun X : ℕ => (∑ A ∈ Icc 1 X, g A) / X) atTop (nhds C) ∧
        C ≤ (4 / (Real.pi * Real.sqrt 5)) * ∏ p ∈ P, (1 - 1 / (4 * (p : ℝ)))) :
    Tendsto (fun X : ℕ => (∑ A ∈ Finset.Icc 1 X, ∑ u ∈ roots 5 A,
      Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * ((u : ℝ) / (2 * A)))) / (X : ℂ))
      atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨P,hP,hsmall⟩ := smallPrimeProduct h hh (ε / (4 / (Real.pi * Real.sqrt 5))) (by positivity)
  obtain ⟨g,C,hg,hC,hbound⟩ := bound P hP
  have hlt : C < ε := by
    refine hbound.trans_lt ?_
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity : 0 < 4 / (Real.pi * Real.sqrt 5))).mp hsmall
  filter_upwards [hC.eventually (gt_mem_nhds hlt)] with X hx
  rw [dist_zero_right, norm_div, Complex.norm_natCast]
  apply lt_of_le_of_lt _ hx
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact (norm_sum_le _ _).trans (sum_le_sum fun A hA => hg A (mem_Icc.mp hA).1)

end A121087Team

namespace A121087Team
open Finset Filter Split

theorem exp_sum_vanish_d5
    (ap : ∀ (M : ℕ), 0 < M → Squarefree M → (∀ p ∈ M.primeFactors, p % 20 = 1) →
      ∀ b : ℕ, b.Coprime M →
      Tendsto (fun X : ℕ => ((∑ A ∈ (Icc 1 X).filter (fun A => A % M = b % M), W 5 A : ℕ) : ℝ) / X)
        atTop (nhds ((4 / (Real.pi * Real.sqrt 5)) / (Nat.totient M : ℝ) *
          ∏ p ∈ M.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) + 1))))
    (h : ℤ) (hh : h ≠ 0) :
    Tendsto (fun X : ℕ => (∑ A ∈ Finset.Icc 1 X, ∑ u ∈ roots 5 A,
      Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * ((u : ℝ) / (2 * A)))) / (X : ℂ))
        atTop (nhds 0) := by
  apply finishCancel h hh
  intro P hP
  let c : Coeff := fun q => (h : ZMod q) * rt q * (2 : ZMod q)⁻¹
  have good (p) (hp : p ∈ P) : Good p := ⟨(hP p hp).1,(hP p hp).2.1⟩
  have nz (p) (hp : p ∈ P) : c p ≠ 0 := by
    have : Fact p.Prime := ⟨(good p hp).1⟩
    have z : (h : ZMod p) ≠ 0 := by
      intro he
      apply (hP p hp).2.2
      exact Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd h p).mp he)
    exact mul_ne_zero (mul_ne_zero z (rt_ne (good p hp))) (inv_ne_zero (two_ne (good p hp)))
  refine ⟨weight P c, dens 1 * ∏ p ∈ P, shrink p, ?_, ?_, ?_⟩
  · intro A ha
    have : NeZero A := ⟨ha.ne'⟩
    rw [expEq]
    exact boundK good h A
  · have H := mean_weight ap P good c nz 1 (by decide) squarefree_one
      (by simp) (by simp) 0 (by simp)
    simpa [Nat.mod_one] using H
  · rw [dens_one]
    exact mul_le_mul_of_nonneg_left (prod_le_prod (fun p hp => (shrink_bounds (good p hp)).1)
      (fun p hp => (shrink_bounds (good p hp)).2)) (by positivity)

end A121087Team

namespace A121087Team
open Finset Filter Real
open scoped Topology

/-- Integral of exp(2*pi*I*h*t) over [0, 1] is 1 if h = 0 and 0 otherwise. -/
private lemma integral_exp_two_pi_I_mul (h : ℤ) :
    (∫ t in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (t : ℂ))) =
      if h = 0 then 1 else 0 := by
  by_cases hh : h = 0
  · subst hh
    simp
  · rw [if_neg hh]
    let c : ℂ := 2 * Real.pi * Complex.I * (h : ℂ)
    have hc : c ≠ 0 := by
      dsimp only [c]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Int.cast_ne_zero.mpr hh
    have hfun : (fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (t : ℂ))) =
        (fun t : ℝ => Complex.exp (c * t)) := rfl
    rw [hfun, integral_exp_mul_complex hc]
    have h1 : Complex.exp c = 1 := by
      dsimp only [c]
      rw [show (2 : ℂ) * Real.pi * Complex.I * (h : ℂ) = (h : ℂ) * (2 * Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I h
    simp [h1]

/-- Weyl criterion for continuous 1-periodic functions on AddCircle 1. -/
theorem weyl_continuous (R : ℕ → Finset ℕ) (C : ℝ) (hC : 0 ≤ C)
    (h0 : Tendsto (fun X : ℕ => ((∑ A ∈ Icc 1 X, (R A).card : ℕ) : ℝ) / X) atTop (𝓝 C))
    (hexp : ∀ h : ℤ, h ≠ 0 →
      Tendsto (fun X : ℕ =>
        (∑ A ∈ Icc 1 X, ∑ u ∈ R A,
          Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * ((u : ℝ) / (2 * A)))) / (X : ℂ))
        atTop (𝓝 0))
    (g : ContinuousMap (AddCircle (1 : ℝ)) ℂ) :
    Tendsto (fun X : ℕ =>
      (∑ A ∈ Icc 1 X, ∑ u ∈ R A, g (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))) / (X : ℂ))
      atTop (𝓝 ((C : ℂ) * ∫ t in (0 : ℝ)..1, g (t : AddCircle (1 : ℝ)))) := by
  have : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / (4 * (C + 2))
  have hδpos : 0 < δ := by
    dsimp only [δ]
    positivity
  have hmem : g ∈ (Submodule.span ℂ (Set.range (@fourier (1 : ℝ)))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]
    trivial
  obtain ⟨P, hPspan, hdist⟩ := Metric.mem_closure_iff.mp hmem δ hδpos
  have hPclose : ∀ z : AddCircle (1 : ℝ), ‖g z - P z‖ ≤ δ := by
    intro z
    have h1 : ‖(g - P) z‖ ≤ ‖g - P‖ := ContinuousMap.norm_coe_le_norm (g - P) z
    have h2 : ‖g - P‖ < δ := by rwa [dist_eq_norm] at hdist
    exact h1.trans h2.le
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hPspan
  -- Value of P at any real t viewed in AddCircle 1
  have hPval : ∀ t : ℝ,
      P (t : AddCircle (1 : ℝ)) =
        ∑ h ∈ c.support, c h * Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (t : ℂ)) := by
    intro t
    rw [← hc]
    change (c.sum (fun h a => a • @fourier (1 : ℝ) h)) (t : AddCircle (1 : ℝ)) = _
    rw [Finsupp.sum]
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [fourier_coe_apply, Complex.ofReal_one, div_one]
  -- Integral of P over [0, 1] equals c 0
  have hPint : (∫ t in (0 : ℝ)..1, P (t : AddCircle (1 : ℝ))) = c 0 := by
    have hrewrite : (fun t : ℝ => P (t : AddCircle (1 : ℝ))) =
        (fun t : ℝ => ∑ h ∈ c.support,
          c h * Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (t : ℂ))) :=
      funext hPval
    rw [hrewrite, intervalIntegral.integral_finsetSum]
    · trans ∑ h ∈ c.support, (if h = 0 then c h else 0)
      · refine Finset.sum_congr rfl fun h _ => ?_
        rw [intervalIntegral.integral_const_mul, integral_exp_two_pi_I_mul]
        split_ifs <;> simp
      · rw [Finset.sum_ite_eq']
        by_cases h0s : (0 : ℤ) ∈ c.support
        · rw [if_pos h0s]
        · rw [if_neg h0s]
          exact (Finsupp.notMem_support_iff.mp h0s).symm
    · intro h _
      have hcont : Continuous (fun t : ℝ =>
          c h * Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (t : ℂ))) := by
        fun_prop
      exact hcont.intervalIntegrable 0 1
  -- Bound |c 0 - integral g| <= δ
  have hc0_diff : ‖c 0 - ∫ t in (0 : ℝ)..1, g (t : AddCircle (1 : ℝ))‖ ≤ δ := by
    rw [← hPint, ← intervalIntegral.integral_sub]
    · have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := δ) (f := fun t : ℝ => P (t : AddCircle (1 : ℝ)) - g (t : AddCircle (1 : ℝ)))
        (fun t _ => by rw [norm_sub_rev]; exact hPclose (t : AddCircle (1 : ℝ)))
      simpa using hbd
    · exact (P.continuous.comp (QuotientAddGroup.continuous_mk)).intervalIntegrable 0 1
    · exact (g.continuous.comp (QuotientAddGroup.continuous_mk)).intervalIntegrable 0 1
  -- Convergence of S_P(X) / X to C * c 0
  have hP_tendsto : Tendsto (fun X : ℕ =>
      (∑ A ∈ Icc 1 X, ∑ u ∈ R A, P (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))) / (X : ℂ))
      atTop (𝓝 ((C : ℂ) * c 0)) := by
    have hsum_eq : ∀ X : ℕ,
        (∑ A ∈ Icc 1 X, ∑ u ∈ R A, P (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))) / (X : ℂ) =
        ∑ h ∈ c.support, c h *
          ((∑ A ∈ Icc 1 X, ∑ u ∈ R A,
            Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * ((u : ℝ) / (2 * A)))) / (X : ℂ)) := by
      intro X
      have h1 : (∑ A ∈ Icc 1 X, ∑ u ∈ R A, P (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))) =
          ∑ h ∈ c.support, c h *
            ∑ A ∈ Icc 1 X, ∑ u ∈ R A,
              Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * ((u : ℝ) / (2 * A))) := by
        simp_rw [hPval]
        simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
        calc
          ∑ A ∈ Icc 1 X, ∑ u ∈ R A, ∑ h ∈ c.support,
              c h * Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * ((u : ℝ) / (2 * A)))
            = ∑ A ∈ Icc 1 X, ∑ h ∈ c.support, ∑ u ∈ R A,
                c h * Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * ((u : ℝ) / (2 * A))) :=
              Finset.sum_congr rfl fun A _ => Finset.sum_comm
          _ = ∑ h ∈ c.support, ∑ A ∈ Icc 1 X, ∑ u ∈ R A,
                c h * Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * ((u : ℝ) / (2 * A))) :=
              Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun h _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun A _ => ?_
              rw [Finset.mul_sum]
              simp only [Complex.ofReal_natCast]
      rw [h1, Finset.sum_div]
      refine Finset.sum_congr rfl fun h _ => ?_
      ring
    simp_rw [hsum_eq]
    have hlim_eq : (C : ℂ) * c 0 = ∑ h ∈ c.support, c h * (if h = 0 then (C : ℂ) else 0) := by
      have hite : ∀ h : ℤ, c h * (if h = 0 then (C : ℂ) else 0) = if h = 0 then c h * (C : ℂ) else 0 := by
        intro h; split_ifs <;> simp
      simp_rw [hite, Finset.sum_ite_eq']
      by_cases h0s : (0 : ℤ) ∈ c.support
      · rw [if_pos h0s, mul_comm]
      · rw [if_neg h0s, Finsupp.notMem_support_iff.mp h0s, mul_zero]
    rw [hlim_eq]
    refine tendsto_finsetSum c.support fun h _ => ?_
    refine Tendsto.const_mul (c h) ?_
    by_cases hh : h = 0
    · subst hh
      rw [if_pos rfl]
      have h0C : Tendsto (fun X : ℕ =>
          ((((∑ A ∈ Icc 1 X, (R A).card : ℕ) : ℝ) / X : ℝ) : ℂ)) atTop (𝓝 (C : ℂ)) :=
        (Complex.continuous_ofReal.tendsto C).comp h0
      refine h0C.congr fun X => ?_
      simp
    · rw [if_neg hh]
      exact hexp h hh
  -- Combine P limit, pointwise approximation |g - P| <= δ, and integral error <= C * δ
  have hP_ev := (Metric.tendsto_nhds.mp hP_tendsto) (ε / 4) (by linarith)
  have h0_ev := (Metric.tendsto_nhds.mp h0) 1 one_pos
  filter_upwards [hP_ev, h0_ev, eventually_ge_atTop 1] with X hPX h0X hX1
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX1
  have h0bnd : ((∑ A ∈ Icc 1 X, (R A).card : ℕ) : ℝ) / X ≤ C + 1 := by
    have h := (Real.dist_eq _ _ ▸ h0X)
    linarith [(abs_lt.mp h).2]
  have hdiff_gP :
      ‖(∑ A ∈ Icc 1 X, ∑ u ∈ R A, g (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))) / (X : ℂ) -
       (∑ A ∈ Icc 1 X, ∑ u ∈ R A, P (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))) / (X : ℂ)‖ ≤
      δ * (C + 1) := by
    rw [← sub_div, norm_div, Complex.norm_natCast, ← Finset.sum_sub_distrib]
    have hnum : ‖∑ A ∈ Icc 1 X,
        (∑ u ∈ R A, g (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ)) -
         ∑ u ∈ R A, P (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ)))‖ ≤
        δ * ((∑ A ∈ Icc 1 X, (R A).card : ℕ) : ℝ) := by
      calc
        _ ≤ ∑ A ∈ Icc 1 X, ‖∑ u ∈ R A, g (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ)) -
              ∑ u ∈ R A, P (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))‖ := norm_sum_le _ _
        _ ≤ ∑ A ∈ Icc 1 X, ∑ _u ∈ R A, δ := by
            refine Finset.sum_le_sum fun A _ => ?_
            rw [← Finset.sum_sub_distrib]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => hPclose _)
        _ = δ * ((∑ A ∈ Icc 1 X, (R A).card : ℕ) : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_comm, Finset.mul_sum]
    calc
      _ ≤ (δ * ((∑ A ∈ Icc 1 X, (R A).card : ℕ) : ℝ)) / X :=
        div_le_div_of_nonneg_right hnum hXpos.le
      _ = δ * (((∑ A ∈ Icc 1 X, (R A).card : ℕ) : ℝ) / X) := by ring
      _ ≤ δ * (C + 1) := mul_le_mul_of_nonneg_left h0bnd hδpos.le
  have hdiff_int :
      ‖(C : ℂ) * c 0 - (C : ℂ) * ∫ t in (0 : ℝ)..1, g (t : AddCircle (1 : ℝ))‖ ≤ C * δ := by
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC]
    exact mul_le_mul_of_nonneg_left hc0_diff hC
  rw [dist_eq_norm] at hPX ⊢
  have htri :
      ‖(∑ A ∈ Icc 1 X, ∑ u ∈ R A, g (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))) / (X : ℂ) -
       (C : ℂ) * ∫ t in (0 : ℝ)..1, g (t : AddCircle (1 : ℝ))‖ ≤
      δ * (C + 1) +
      ‖(∑ A ∈ Icc 1 X, ∑ u ∈ R A, P (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))) / (X : ℂ) -
       (C : ℂ) * c 0‖ + C * δ := by
    have hsplit :
        (∑ A ∈ Icc 1 X, ∑ u ∈ R A, g (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))) / (X : ℂ) -
        (C : ℂ) * ∫ t in (0 : ℝ)..1, g (t : AddCircle (1 : ℝ)) =
        ((∑ A ∈ Icc 1 X, ∑ u ∈ R A, g (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))) / (X : ℂ) -
         (∑ A ∈ Icc 1 X, ∑ u ∈ R A, P (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))) / (X : ℂ)) +
        (((∑ A ∈ Icc 1 X, ∑ u ∈ R A, P (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))) / (X : ℂ) -
         (C : ℂ) * c 0) +
        ((C : ℂ) * c 0 - (C : ℂ) * ∫ t in (0 : ℝ)..1, g (t : AddCircle (1 : ℝ)))) := by ring
    rw [hsplit]
    have h1 := norm_add_le
      ((∑ A ∈ Icc 1 X, ∑ u ∈ R A, g (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))) / (X : ℂ) -
       (∑ A ∈ Icc 1 X, ∑ u ∈ R A, P (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))) / (X : ℂ))
      (((∑ A ∈ Icc 1 X, ∑ u ∈ R A, P (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))) / (X : ℂ) -
       (C : ℂ) * c 0) +
      ((C : ℂ) * c 0 - (C : ℂ) * ∫ t in (0 : ℝ)..1, g (t : AddCircle (1 : ℝ))))
    have h2 := norm_add_le
      ((∑ A ∈ Icc 1 X, ∑ u ∈ R A, P (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))) / (X : ℂ) -
       (C : ℂ) * c 0)
      ((C : ℂ) * c 0 - (C : ℂ) * ∫ t in (0 : ℝ)..1, g (t : AddCircle (1 : ℝ)))
    linarith
  have hδbnd : δ * (C + 1) + C * δ ≤ ε / 2 := by
    dsimp only [δ]
    have hpos : 0 < C + 2 := by linarith
    have h1 : ε / (4 * (C + 2)) * (C + 1) + C * (ε / (4 * (C + 2))) =
        ε * (2 * C + 1) / (4 * (C + 2)) := by ring
    rw [h1, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  linarith

/-- Real-valued version of weyl_continuous for continuous real functions with g 0 = g 1. -/
private lemma weyl_real_periodic (R : ℕ → Finset ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hR : ∀ A, 1 ≤ A → ∀ u ∈ R A, u < 2 * A)
    (h0 : Tendsto (fun X : ℕ => ((∑ A ∈ Icc 1 X, (R A).card : ℕ) : ℝ) / X) atTop (𝓝 C))
    (hexp : ∀ h : ℤ, h ≠ 0 →
      Tendsto (fun X : ℕ =>
        (∑ A ∈ Icc 1 X, ∑ u ∈ R A,
          Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * ((u : ℝ) / (2 * A)))) / (X : ℂ))
        atTop (𝓝 0))
    (g : ℝ → ℝ) (hg_cont : Continuous g) (hg_eq : g 0 = g 1) :
    Tendsto (fun X : ℕ =>
      (∑ A ∈ Icc 1 X, ∑ u ∈ R A, g ((u : ℝ) / (2 * A))) / X)
      atTop (𝓝 (C * ∫ t in (0 : ℝ)..1, g t)) := by
  have : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  let gc : ℝ → ℂ := fun t => (g t : ℂ)
  have hgc_cont : Continuous gc := Complex.continuous_ofReal.comp hg_cont
  have hgc_eq : gc 0 = gc 1 := by simp [gc, hg_eq]
  let G : ContinuousMap (AddCircle (1 : ℝ)) ℂ :=
    ⟨AddCircle.liftIco (1 : ℝ) 0 gc,
      AddCircle.liftIco_zero_continuous hgc_eq hgc_cont.continuousOn⟩
  have hwc := weyl_continuous R C hC h0 hexp G
  have hre := (Complex.continuous_re.tendsto _).comp hwc
  have hint_eq : (∫ t in (0 : ℝ)..1, G (t : AddCircle (1 : ℝ))) =
      ((∫ t in (0 : ℝ)..1, g t : ℝ) : ℂ) := by
    have hcongr : (∫ t in (0 : ℝ)..1, G (t : AddCircle (1 : ℝ))) = ∫ t in (0 : ℝ)..1, gc t := by
      refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun t ht => ?_
      exact AddCircle.liftIco_zero_coe_apply (f := gc) (Set.Ioo_subset_Ico_self ht)
    rw [hcongr]
    exact intervalIntegral.integral_ofReal
  have hlim_re : (((C : ℂ) * ∫ t in (0 : ℝ)..1, G (t : AddCircle (1 : ℝ))).re) =
      C * ∫ t in (0 : ℝ)..1, g t := by
    rw [hint_eq]
    simp
  rw [hlim_re] at hre
  refine hre.congr fun X => ?_
  dsimp only [Function.comp_apply]
  have hXeq : ((∑ A ∈ Icc 1 X, ∑ u ∈ R A, G (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))) /
      (X : ℂ)).re = (∑ A ∈ Icc 1 X, ∑ u ∈ R A, g ((u : ℝ) / (2 * A))) / X := by
    have hnum : (∑ A ∈ Icc 1 X, ∑ u ∈ R A, G (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))) =
        ((∑ A ∈ Icc 1 X, ∑ u ∈ R A, g ((u : ℝ) / (2 * A)) : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun A hA => ?_
      have hA1 : 1 ≤ A := (mem_Icc.mp hA).1
      refine Finset.sum_congr rfl fun u hu => ?_
      have huLt : u < 2 * A := hR A hA1 u hu
      have hmem : (u : ℝ) / (2 * A) ∈ Set.Ico (0 : ℝ) 1 := by
        refine ⟨by positivity, ?_⟩
        rw [div_lt_one (by positivity : (0 : ℝ) < 2 * A)]
        exact_mod_cast huLt
      exact AddCircle.liftIco_zero_coe_apply (f := gc) hmem
    rw [hnum]
    rw [show ((X : ℕ) : ℂ) = (((X : ℕ) : ℝ) : ℂ) by simp, ← Complex.ofReal_div, Complex.ofReal_re]
  exact hXeq

/-- Weyl criterion for intervals [0, b) with 0 <= b <= 1. -/
theorem weyl_Ico_zero (R : ℕ → Finset ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hR : ∀ A, 1 ≤ A → ∀ u ∈ R A, u < 2 * A)
    (h0 : Tendsto (fun X : ℕ => ((∑ A ∈ Icc 1 X, (R A).card : ℕ) : ℝ) / X) atTop (𝓝 C))
    (hexp : ∀ h : ℤ, h ≠ 0 →
      Tendsto (fun X : ℕ =>
        (∑ A ∈ Icc 1 X, ∑ u ∈ R A,
          Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * ((u : ℝ) / (2 * A)))) / (X : ℂ))
        atTop (𝓝 0))
    (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    Tendsto (fun X : ℕ =>
      ((∑ A ∈ Icc 1 X, ((R A).filter (fun u : ℕ => (u : ℝ) / (2 * A) < b)).card : ℕ) : ℝ) / X)
      atTop (𝓝 (C * b)) := by
  by_cases hbz : b = 0
  · subst hbz
    rw [mul_zero]
    have hzero : (fun X : ℕ =>
        ((∑ A ∈ Icc 1 X, ((R A).filter (fun u : ℕ => (u : ℝ) / (2 * A) < 0)).card : ℕ) : ℝ) / X) =
        fun _ => 0 := by
      ext X
      have hsum0 : ∑ A ∈ Icc 1 X, ((R A).filter (fun u : ℕ => (u : ℝ) / (2 * A) < 0)).card = 0 := by
        refine Finset.sum_eq_zero fun A _ => ?_
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u _
        exact not_lt_of_ge (by positivity : (0 : ℝ) ≤ (u : ℝ) / (2 * A))
      simp [hsum0]
    rw [hzero]
    exact tendsto_const_nhds
  by_cases hbo : b = 1
  · subst hbo
    rw [mul_one]
    refine h0.congr fun X => ?_
    congr 2
    refine Finset.sum_congr rfl fun A hA => ?_
    have hA1 : 1 ≤ A := (mem_Icc.mp hA).1
    congr 1
    symm
    rw [Finset.filter_eq_self]
    intro u hu
    rw [div_lt_one (by positivity : (0 : ℝ) < 2 * A)]
    exact_mod_cast hR A hA1 u hu
  have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hbz)
  have hb_lt : b < 1 := lt_of_le_of_ne hb1 hbo
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := min (min (b / 4) ((1 - b) / 4)) (ε / (8 * (C + 1)))
  have hδpos : 0 < δ := by
    dsimp only [δ]
    exact lt_min (lt_min (by linarith) (by linarith)) (by positivity)
  have hδb : 2 * δ < b := by
    have : δ ≤ b / 4 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hδ1b : 2 * δ < 1 - b := by
    have : δ ≤ (1 - b) / 4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hCδ : 2 * C * δ < ε / 2 := by
    have h1 : δ ≤ ε / (8 * (C + 1)) := min_le_right _ _
    have h2 : 2 * C * δ ≤ 2 * C * (ε / (8 * (C + 1))) := mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : 2 * C * (ε / (8 * (C + 1))) < ε / 2 := by
      have : 0 < C + 1 := by linarith
      rw [show 2 * C * (ε / (8 * (C + 1))) = (2 * C * ε) / (8 * (C + 1)) by ring,
        div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    linarith
  -- Lower continuous 1-periodic bump gLo <= 1_{[0, b)}
  let gLo : ℝ → ℝ := fun t => max 0 (min 1 (min (t / δ) ((b - t) / δ)))
  have hgLo_cont : Continuous gLo := by fun_prop
  have hgLo_eq : gLo 0 = gLo 1 := by
    dsimp only [gLo]
    have h0' : min (0 / δ) ((b - 0) / δ) ≤ 0 := by simp
    have h1' : min (1 / δ) ((b - 1) / δ) ≤ 0 :=
      (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hδpos.le)
    rw [max_eq_left ((min_le_right _ _).trans h0'), max_eq_left ((min_le_right _ _).trans h1')]
  have hgLo_nonneg : ∀ t, 0 ≤ gLo t := fun t => le_max_left _ _
  have hgLo_le_ind : ∀ t, 0 ≤ t → t < 1 → gLo t ≤ if t < b then 1 else 0 := by
    intro t _ _
    dsimp only [gLo]
    split_ifs with htb
    · exact max_le (by norm_num) (min_le_left _ _)
    · have hle : (b - t) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδpos.le
      exact max_le le_rfl ((min_le_right _ _).trans ((min_le_right _ _).trans hle))
  have hgLo_int : b - 2 * δ ≤ ∫ t in (0 : ℝ)..1, gLo t := by
    have hci : ∀ a c : ℝ, IntervalIntegrable gLo MeasureTheory.volume a c :=
      fun a c => hgLo_cont.intervalIntegrable a c
    rw [← intervalIntegral.integral_add_adjacent_intervals (hci 0 δ) (hci δ 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hci δ (b - δ)) (hci (b - δ) 1)]
    have h1 : 0 ≤ ∫ t in (0 : ℝ)..δ, gLo t :=
      intervalIntegral.integral_nonneg hδpos.le (fun t _ => hgLo_nonneg t)
    have h3 : 0 ≤ ∫ t in (b - δ)..1, gLo t :=
      intervalIntegral.integral_nonneg (by linarith) (fun t _ => hgLo_nonneg t)
    have h2 : b - 2 * δ ≤ ∫ t in δ..(b - δ), gLo t := by
      have hconst : (∫ _t in δ..(b - δ), (1 : ℝ)) = b - 2 * δ := by
        simp; ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (hci _ _) ?_
      intro t ht
      dsimp only [gLo]
      have ha : 1 ≤ t / δ := (one_le_div hδpos).mpr ht.1
      have hb' : 1 ≤ (b - t) / δ := (one_le_div hδpos).mpr (by linarith [ht.2])
      exact le_max_of_le_right (le_min le_rfl (le_min ha hb'))
    linarith
  -- Upper continuous 1-periodic bump 1_{[0, b)} <= gHi
  let gHi : ℝ → ℝ := fun t => max 0 (min 1 (max ((b + δ - t) / δ) ((t - (1 - δ)) / δ)))
  have hgHi_cont : Continuous gHi := by fun_prop
  have hgHi_eq : gHi 0 = gHi 1 := by
    dsimp only [gHi]
    have h0' : 1 ≤ max ((b + δ - 0) / δ) ((0 - (1 - δ)) / δ) :=
      le_max_of_le_left ((one_le_div hδpos).mpr (by linarith))
    have h1' : 1 ≤ max ((b + δ - 1) / δ) ((1 - (1 - δ)) / δ) :=
      le_max_of_le_right ((one_le_div hδpos).mpr (by linarith))
    rw [min_eq_left h0', min_eq_left h1']
  have hgHi_le_one : ∀ t, gHi t ≤ 1 := fun t => max_le (by norm_num) (min_le_left _ _)
  have hgHi_ge_ind : ∀ t, 0 ≤ t → t < 1 → (if t < b then (1 : ℝ) else 0) ≤ gHi t := by
    intro t _ _
    dsimp only [gHi]
    split_ifs with htb
    · have hge : 1 ≤ (b + δ - t) / δ := (one_le_div hδpos).mpr (by linarith)
      exact le_max_of_le_right (le_min le_rfl (le_max_of_le_left hge))
    · exact le_max_left _ _
  have hgHi_int : (∫ t in (0 : ℝ)..1, gHi t) ≤ b + 2 * δ := by
    have hci : ∀ a c : ℝ, IntervalIntegrable gHi MeasureTheory.volume a c :=
      fun a c => hgHi_cont.intervalIntegrable a c
    rw [← intervalIntegral.integral_add_adjacent_intervals (hci 0 (b + δ)) (hci (b + δ) 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hci (b + δ) (1 - δ)) (hci (1 - δ) 1)]
    have h1 : (∫ t in (0 : ℝ)..(b + δ), gHi t) ≤ b + δ := by
      calc
        (∫ t in (0 : ℝ)..(b + δ), gHi t)
          ≤ ∫ _t in (0 : ℝ)..(b + δ), (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by linarith) (hci _ _) intervalIntegrable_const
              (fun t _ => hgHi_le_one t)
        _ = b + δ := by simp
    have h3 : (∫ t in (1 - δ)..1, gHi t) ≤ δ := by
      calc
        (∫ t in (1 - δ)..1, gHi t)
          ≤ ∫ _t in (1 - δ)..1, (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by linarith) (hci _ _) intervalIntegrable_const
              (fun t _ => hgHi_le_one t)
        _ = δ := by simp
    have h2 : (∫ t in (b + δ)..(1 - δ), gHi t) ≤ 0 := by
      calc
        (∫ t in (b + δ)..(1 - δ), gHi t)
          ≤ ∫ _t in (b + δ)..(1 - δ), (0 : ℝ) :=
            intervalIntegral.integral_mono_on (by linarith) (hci _ _) intervalIntegrable_const fun t ht => by
              dsimp only [gHi]
              have ha : (b + δ - t) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [ht.1]) hδpos.le
              have hb' : (t - (1 - δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) hδpos.le
              exact max_le le_rfl ((min_le_right _ _).trans (max_le ha hb'))
        _ = 0 := by simp
    linarith
  have hLo_lim := (Metric.tendsto_nhds.mp (weyl_real_periodic R C hC hR h0 hexp gLo hgLo_cont hgLo_eq))
    (ε / 2) (by linarith)
  have hHi_lim := (Metric.tendsto_nhds.mp (weyl_real_periodic R C hC hR h0 hexp gHi hgHi_cont hgHi_eq))
    (ε / 2) (by linarith)
  filter_upwards [hLo_lim, hHi_lim, eventually_ge_atTop 1] with X hLoX hHiX hX1
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX1
  have hsum_cast :
      ((∑ A ∈ Icc 1 X, ((R A).filter (fun u : ℕ => (u : ℝ) / (2 * A) < b)).card : ℕ) : ℝ) =
      ∑ A ∈ Icc 1 X, ∑ u ∈ R A, (if (u : ℝ) / (2 * A) < b then (1 : ℝ) else 0) := by
    push_cast
    refine Finset.sum_congr rfl fun A _ => ?_
    simp [Finset.sum_boole]
  have hLo_le :
      (∑ A ∈ Icc 1 X, ∑ u ∈ R A, gLo ((u : ℝ) / (2 * A))) / X ≤
      ((∑ A ∈ Icc 1 X, ((R A).filter (fun u : ℕ => (u : ℝ) / (2 * A) < b)).card : ℕ) : ℝ) / X := by
    rw [hsum_cast]
    refine div_le_div_of_nonneg_right ?_ hXpos.le
    refine Finset.sum_le_sum fun A hA => Finset.sum_le_sum fun u hu => ?_
    have hA1 : 1 ≤ A := (mem_Icc.mp hA).1
    exact hgLo_le_ind _ (by positivity) (by rw [div_lt_one (by positivity)]; exact_mod_cast hR A hA1 u hu)
  have hHi_ge :
      ((∑ A ∈ Icc 1 X, ((R A).filter (fun u : ℕ => (u : ℝ) / (2 * A) < b)).card : ℕ) : ℝ) / X ≤
      (∑ A ∈ Icc 1 X, ∑ u ∈ R A, gHi ((u : ℝ) / (2 * A))) / X := by
    rw [hsum_cast]
    refine div_le_div_of_nonneg_right ?_ hXpos.le
    refine Finset.sum_le_sum fun A hA => Finset.sum_le_sum fun u hu => ?_
    have hA1 : 1 ≤ A := (mem_Icc.mp hA).1
    exact hgHi_ge_ind _ (by positivity) (by rw [div_lt_one (by positivity)]; exact_mod_cast hR A hA1 u hu)
  rw [Real.dist_eq] at hLoX hHiX ⊢
  have h1 := (abs_lt.mp hLoX).1
  have h2 := (abs_lt.mp hHiX).2
  have hC1 : C * (b - 2 * δ) ≤ C * ∫ t in (0 : ℝ)..1, gLo t := mul_le_mul_of_nonneg_left hgLo_int hC
  have hC2 : C * ∫ t in (0 : ℝ)..1, gHi t ≤ C * (b + 2 * δ) := mul_le_mul_of_nonneg_left hgHi_int hC
  rw [abs_lt]
  constructor <;> linarith

/-- Interval equidistribution on [α, β) for 0 <= α <= β <= 1. -/
theorem weyl_Ico (R : ℕ → Finset ℕ) (C : ℝ)
    (hIco0 : ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
      Tendsto (fun X : ℕ =>
        ((∑ A ∈ Icc 1 X, ((R A).filter (fun u : ℕ => (u : ℝ) / (2 * A) < b)).card : ℕ) : ℝ) / X)
        atTop (𝓝 (C * b)))
    (α β : ℝ) (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    Tendsto (fun X : ℕ =>
      ((∑ A ∈ Icc 1 X,
        ((R A).filter (fun u : ℕ => α ≤ (u : ℝ) / (2 * A) ∧ (u : ℝ) / (2 * A) < β)).card : ℕ) : ℝ) / X)
      atTop (𝓝 (C * (β - α))) := by
  have hsub := (hIco0 β (hα.trans hαβ) hβ).sub (hIco0 α hα (hαβ.trans hβ))
  rw [show C * β - C * α = C * (β - α) by ring] at hsub
  refine hsub.congr fun X => ?_
  rw [← sub_div]
  congr 1
  have hadd : ∀ A : ℕ,
      ((R A).filter (fun u : ℕ => α ≤ (u : ℝ) / (2 * A) ∧ (u : ℝ) / (2 * A) < β)).card +
      ((R A).filter (fun u : ℕ => (u : ℝ) / (2 * A) < α)).card =
      ((R A).filter (fun u : ℕ => (u : ℝ) / (2 * A) < β)).card := by
    intro A
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext u
      simp only [mem_union, mem_filter]
      constructor
      · rintro (⟨hu, _, hlt⟩ | ⟨hu, hlt⟩)
        · exact ⟨hu, hlt⟩
        · exact ⟨hu, hlt.trans_le hαβ⟩
      · rintro ⟨hu, hlt⟩
        by_cases h : (u : ℝ) / (2 * A) < α
        · exact Or.inr ⟨hu, h⟩
        · exact Or.inl ⟨hu, not_lt.mp h, hlt⟩
    · refine disjoint_left.mpr fun u h1 h2 => ?_
      linarith [(mem_filter.mp h1).2.1, (mem_filter.mp h2).2]
  have hsum :
      (∑ A ∈ Icc 1 X,
        ((R A).filter (fun u : ℕ => α ≤ (u : ℝ) / (2 * A) ∧ (u : ℝ) / (2 * A) < β)).card) +
      (∑ A ∈ Icc 1 X, ((R A).filter (fun u : ℕ => (u : ℝ) / (2 * A) < α)).card) =
      ∑ A ∈ Icc 1 X, ((R A).filter (fun u : ℕ => (u : ℝ) / (2 * A) < β)).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun A _ => hadd A
  have hcast :
      ((∑ A ∈ Icc 1 X,
        ((R A).filter (fun u : ℕ => α ≤ (u : ℝ) / (2 * A) ∧ (u : ℝ) / (2 * A) < β)).card : ℕ) : ℝ) +
      ((∑ A ∈ Icc 1 X, ((R A).filter (fun u : ℕ => (u : ℝ) / (2 * A) < α)).card : ℕ) : ℝ) =
      ((∑ A ∈ Icc 1 X, ((R A).filter (fun u : ℕ => (u : ℝ) / (2 * A) < β)).card : ℕ) : ℝ) := by
    exact_mod_cast hsum
  linarith

/-- Scaled rectangle limit: A in [1, floor(c*X)] and u/(2A) in [α, β). -/
private lemma rect_tendsto (R : ℕ → Finset ℕ) (C : ℝ)
    (hIco0 : ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
      Tendsto (fun X : ℕ =>
        ((∑ A ∈ Icc 1 X, ((R A).filter (fun u : ℕ => (u : ℝ) / (2 * A) < b)).card : ℕ) : ℝ) / X)
        atTop (𝓝 (C * b)))
    (α β c : ℝ) (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) (hc0 : 0 ≤ c) :
    Tendsto (fun X : ℕ =>
      ((∑ A ∈ Icc 1 ⌊c * X⌋₊,
        ((R A).filter (fun u : ℕ => α ≤ (u : ℝ) / (2 * A) ∧ (u : ℝ) / (2 * A) < β)).card : ℕ) : ℝ) / X)
      atTop (𝓝 (C * c * (β - α))) := by
  by_cases hcz : c = 0
  · subst hcz
    simp
  have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hcz)
  have hfloor_top : Tendsto (fun X : ℕ => ⌊c * X⌋₊) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    obtain ⟨N, hN⟩ := exists_nat_gt ((M : ℝ) / c)
    refine ⟨N, fun X hX => ?_⟩
    exact Nat.le_floor (by
      have h1 : (M : ℝ) / c < (X : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hX)
      have h2 := ((div_lt_iff₀ hcpos).mp h1).le
      linarith)
  have hratio : Tendsto (fun X : ℕ => (⌊c * X⌋₊ : ℝ) / X) atTop (𝓝 c) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    filter_upwards [eventually_ge_atTop (max N 1)] with X hX
    have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast le_trans (le_max_right N 1) hX
    have hXN : (N : ℝ) ≤ X := by exact_mod_cast le_trans (le_max_left N 1) hX
    have hfl1 : (⌊c * X⌋₊ : ℝ) ≤ c * X := Nat.floor_le (by positivity)
    have hfl2 : c * X - 1 < (⌊c * X⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (c * X)
      linarith
    have hdiv1 : (⌊c * X⌋₊ : ℝ) / X ≤ c := by
      rw [div_le_iff₀ (by linarith)]
      exact hfl1
    have hdiv2 : c - 1 / X < (⌊c * X⌋₊ : ℝ) / X := by
      rw [lt_div_iff₀ (by linarith)]
      have : (c - 1 / X) * X = c * X - 1 := by field_simp
      linarith
    have h1X : 1 / (X : ℝ) < ε := by
      rw [div_lt_iff₀ (by linarith)]
      have h2 : 1 / ε < (X : ℝ) := lt_of_lt_of_le hN hXN
      have h3 := (div_lt_iff₀ hε).mp h2
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hcomp := (weyl_Ico R C hIco0 α β hα hαβ hβ).comp hfloor_top
  have hmul := hcomp.mul hratio
  rw [show C * (β - α) * c = C * c * (β - α) by ring] at hmul
  refine hmul.congr' ?_
  filter_upwards [hfloor_top.eventually_ge_atTop 1] with X hfl
  have hfl_ne : (⌊c * X⌋₊ : ℝ) ≠ 0 := by exact_mod_cast (show ⌊c * X⌋₊ ≠ 0 by omega)
  dsimp only [Function.comp_apply]
  field_simp [hfl_ne]

/-- Generic curved-sector transfer (Triples.tex Sec 5): from interval equidistribution
on [0, b) to the weighted curved region A < X * f(u / (2*A)). -/
theorem sector_transfer (R : ℕ → Finset ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hR : ∀ A, 1 ≤ A → ∀ u ∈ R A, u < 2 * A)
    (hIco0 : ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
      Tendsto (fun X : ℕ =>
        ((∑ A ∈ Icc 1 X, ((R A).filter (fun u : ℕ => (u : ℝ) / (2 * A) < b)).card : ℕ) : ℝ) / X)
        atTop (𝓝 (C * b)))
    (d₀ : ℕ) (b : ℝ) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (f : ℝ → ℝ) (hf_cont : Continuous f) (hf_bnd : ∀ y ∈ Set.Icc 0 b, 0 < f y ∧ f y ≤ 1) :
    Tendsto (fun X : ℕ =>
      (((Icc 1 X ×ˢ range (2 * X)).filter (fun z : ℕ × ℕ =>
        d₀ ≤ 2 * z.1 ∧ z.2 ∈ R z.1 ∧
        (z.2 : ℝ) / (2 * z.1) < b ∧
        (z.1 : ℝ) < X * f ((z.2 : ℝ) / (2 * z.1)))).card : ℝ) / X)
      atTop (𝓝 (C * ∫ y in (0 : ℝ)..b, f y)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := ε / (8 * (C + 1) * (b + 1))
  have hηpos : 0 < η := by dsimp only [η]; positivity
  have huc : UniformContinuousOn f (Set.Icc 0 b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf_cont.continuousOn
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc η hηpos
  obtain ⟨N, hN⟩ := exists_nat_gt (b / δ)
  let M : ℕ := max N 1
  have hMpos : 0 < M := by dsimp only [M]; omega
  have hMposR : (0 : ℝ) < M := by exact_mod_cast hMpos
  let h : ℝ := b / M
  have hhpos : 0 < h := div_pos hb0 hMposR
  have hhδ : h < δ := by
    dsimp only [h]
    rw [div_lt_iff₀ hMposR]
    have h1 : b / δ < (M : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)
    have h2 := (div_lt_iff₀ hδpos).mp h1
    linarith
  let y : ℕ → ℝ := fun j => (j : ℝ) * h
  have hy_mem : ∀ j ≤ M, y j ∈ Set.Icc (0 : ℝ) b := by
    intro j hj
    refine ⟨by dsimp only [y]; positivity, ?_⟩
    dsimp only [y, h]
    calc
      (j : ℝ) * (b / M) ≤ (M : ℝ) * (b / M) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hhpos.le
      _ = b := by field_simp [hMposR.ne']
  have hy_M : y M = b := by dsimp only [y, h]; field_simp [hMposR.ne']
  have hy_0 : y 0 = 0 := by simp [y]
  have hy_step : ∀ j, y (j + 1) - y j = h := by
    intro j; dsimp only [y]; push_cast; ring
  -- Oscillation bound on each subinterval [y j, y (j+1)]
  have hosc : ∀ j ∈ range M, ∀ t ∈ Set.Icc (y j) (y (j + 1)), |f t - f (y j)| < η := by
    intro j hj t ht
    have hjlt : j < M := mem_range.mp hj
    have htIcc : t ∈ Set.Icc (0 : ℝ) b :=
      ⟨(hy_mem j hjlt.le).1.trans ht.1, ht.2.trans (hy_mem (j + 1) hjlt).2⟩
    have hdist : dist t (y j) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      calc
        t - y j ≤ y (j + 1) - y j := sub_le_sub_right ht.2 _
        _ = h := hy_step j
        _ < δ := hhδ
    simpa [Real.dist_eq] using hδ t htIcc (y j) (hy_mem j hjlt.le) hdist
  let hi : ℕ → ℝ := fun j => min 1 (f (y j) + η)
  let lo : ℕ → ℝ := fun j => max 0 (f (y j) - 2 * η)
  have hhi_nonneg : ∀ j ∈ range M, 0 ≤ hi j := by
    intro j hj
    exact le_min (by norm_num) (by linarith [(hf_bnd (y j) (hy_mem j (mem_range.mp hj).le)).1])
  have hlo_nonneg : ∀ j, 0 ≤ lo j := fun j => le_max_left _ _
  -- Riemann sum bounds vs integral
  have hint_split : (∫ t in (0 : ℝ)..b, f t) = ∑ j ∈ range M, ∫ t in y j..y (j + 1), f t := by
    rw [← hy_0, ← hy_M]
    exact (intervalIntegral.sum_integral_adjacent_intervals
      (fun j _ => hf_cont.intervalIntegrable (y j) (y (j + 1)))).symm
  have hhi_sum : ∑ j ∈ range M, hi j * h ≤ (∫ t in (0 : ℝ)..b, f t) + 2 * b * η := by
    rw [hint_split]
    have h1 : ∑ j ∈ range M, hi j * h ≤ ∑ j ∈ range M, ((∫ t in y j..y (j + 1), f t) + 2 * η * h) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hconst : (∫ _t in y j..y (j + 1), hi j) = hi j * h := by
        simp [hy_step j, mul_comm]
      have hconst2 : (∫ _t in y j..y (j + 1), (2 * η : ℝ)) = 2 * η * h := by
        simp [hy_step j]; ring
      rw [← hconst, ← hconst2, ← intervalIntegral.integral_add (hf_cont.intervalIntegrable _ _)
        intervalIntegrable_const]
      refine intervalIntegral.integral_mono_on (by linarith [hy_step j])
        intervalIntegrable_const ((hf_cont.intervalIntegrable _ _).add intervalIntegrable_const) ?_
      intro t ht
      have ho := (abs_lt.mp (hosc j hj t ht)).1
      have hle : hi j ≤ f (y j) + η := min_le_right _ _
      linarith
    calc
      _ ≤ _ := h1
      _ = (∑ j ∈ range M, ∫ t in y j..y (j + 1), f t) + ∑ _j ∈ range M, (2 * η * h) :=
        Finset.sum_add_distrib
      _ = (∑ j ∈ range M, ∫ t in y j..y (j + 1), f t) + 2 * b * η := by
        simp [h]
        field_simp [hMposR.ne']
  have hlo_sum : (∫ t in (0 : ℝ)..b, f t) - 3 * b * η ≤ ∑ j ∈ range M, lo j * h := by
    rw [hint_split]
    have h1 : ∑ j ∈ range M, ((∫ t in y j..y (j + 1), f t) - 3 * η * h) ≤ ∑ j ∈ range M, lo j * h := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hconst : (∫ _t in y j..y (j + 1), lo j) = lo j * h := by
        simp [hy_step j, mul_comm]
      have hconst2 : (∫ _t in y j..y (j + 1), (3 * η : ℝ)) = 3 * η * h := by
        simp [hy_step j]; ring
      rw [← hconst, ← hconst2, ← intervalIntegral.integral_sub (hf_cont.intervalIntegrable _ _)
        intervalIntegrable_const]
      refine intervalIntegral.integral_mono_on (by linarith [hy_step j])
        ((hf_cont.intervalIntegrable _ _).sub intervalIntegrable_const) intervalIntegrable_const ?_
      intro t ht
      have ho := (abs_lt.mp (hosc j hj t ht)).2
      have hge : f (y j) - 2 * η ≤ lo j := le_max_right _ _
      linarith
    have h2 : ∑ j ∈ range M, ((∫ t in y j..y (j + 1), f t) - 3 * η * h) =
        (∑ j ∈ range M, ∫ t in y j..y (j + 1), f t) - 3 * b * η := by
      rw [Finset.sum_sub_distrib]
      simp [h]
      field_simp [hMposR.ne']
    linarith
  -- Limits of the upper and lower step-rectangle sums
  let Usum : ℕ → ℝ := fun X =>
    (∑ j ∈ range M,
      ((∑ A ∈ Icc 1 ⌊hi j * X⌋₊,
        ((R A).filter (fun u : ℕ => y j ≤ (u : ℝ) / (2 * A) ∧ (u : ℝ) / (2 * A) < y (j + 1))).card : ℕ) : ℝ)) / X
  let Lsum : ℕ → ℝ := fun X =>
    (∑ j ∈ range M,
      ((∑ A ∈ Icc 1 ⌊lo j * X⌋₊,
        ((R A).filter (fun u : ℕ => y j ≤ (u : ℝ) / (2 * A) ∧ (u : ℝ) / (2 * A) < y (j + 1))).card : ℕ) : ℝ)) / X
  have hU_tendsto : Tendsto Usum atTop (𝓝 (C * ∑ j ∈ range M, hi j * h)) := by
    have h1 : Tendsto (fun X : ℕ => ∑ j ∈ range M,
        ((∑ A ∈ Icc 1 ⌊hi j * X⌋₊,
          ((R A).filter (fun u : ℕ => y j ≤ (u : ℝ) / (2 * A) ∧ (u : ℝ) / (2 * A) < y (j + 1))).card : ℕ) : ℝ) / X)
        atTop (𝓝 (∑ j ∈ range M, C * hi j * (y (j + 1) - y j))) := by
      refine tendsto_finsetSum (range M) fun j hj => ?_
      have hjlt : j < M := mem_range.mp hj
      exact rect_tendsto R C hIco0 (y j) (y (j + 1)) (hi j)
        (hy_mem j hjlt.le).1 (by linarith [hy_step j]) ((hy_mem (j + 1) hjlt).2.trans hb1)
        (hhi_nonneg j hj)
    have hlim : ∑ j ∈ range M, C * hi j * (y (j + 1) - y j) = C * ∑ j ∈ range M, hi j * h := by
      simp_rw [hy_step, mul_assoc, ← Finset.mul_sum]
    rw [hlim] at h1
    refine h1.congr fun X => ?_
    dsimp only [Usum]
    rw [Finset.sum_div]
  have hL_tendsto : Tendsto Lsum atTop (𝓝 (C * ∑ j ∈ range M, lo j * h)) := by
    have h1 : Tendsto (fun X : ℕ => ∑ j ∈ range M,
        ((∑ A ∈ Icc 1 ⌊lo j * X⌋₊,
          ((R A).filter (fun u : ℕ => y j ≤ (u : ℝ) / (2 * A) ∧ (u : ℝ) / (2 * A) < y (j + 1))).card : ℕ) : ℝ) / X)
        atTop (𝓝 (∑ j ∈ range M, C * lo j * (y (j + 1) - y j))) := by
      refine tendsto_finsetSum (range M) fun j hj => ?_
      have hjlt : j < M := mem_range.mp hj
      exact rect_tendsto R C hIco0 (y j) (y (j + 1)) (lo j)
        (hy_mem j hjlt.le).1 (by linarith [hy_step j]) ((hy_mem (j + 1) hjlt).2.trans hb1)
        (hlo_nonneg j)
    have hlim : ∑ j ∈ range M, C * lo j * (y (j + 1) - y j) = C * ∑ j ∈ range M, lo j * h := by
      simp_rw [hy_step, mul_assoc, ← Finset.mul_sum]
    rw [hlim] at h1
    refine h1.congr fun X => ?_
    dsimp only [Lsum]
    rw [Finset.sum_div]
  -- Finite small-A tail bound (2*A < d₀)
  let smallCap : ℕ := ∑ A ∈ Icc 1 d₀, (R A).card
  obtain ⟨X_tail, hX_tail⟩ := exists_nat_gt ((smallCap : ℝ) / (ε / 4))
  obtain ⟨X_eta, hX_eta⟩ := exists_nat_gt (1 / η)
  have hU_ev := (Metric.tendsto_nhds.mp hU_tendsto) (ε / 4) (by linarith)
  have hL_ev := (Metric.tendsto_nhds.mp hL_tendsto) (ε / 4) (by linarith)
  filter_upwards [hU_ev, hL_ev, eventually_ge_atTop (max (max X_tail X_eta) 1)] with X hUX hLX hXbig
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hXbig
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX1
  have hX_eta' : 1 / η < (X : ℝ) :=
    lt_of_lt_of_le hX_eta (by exact_mod_cast le_trans (le_max_right X_tail X_eta) (le_trans (le_max_left _ _) hXbig))
  have hX_tail' : (smallCap : ℝ) / X < ε / 4 := by
    have h1 : (smallCap : ℝ) / (ε / 4) < (X : ℝ) :=
      lt_of_lt_of_le hX_tail (by exact_mod_cast le_trans (le_max_left X_tail X_eta) (le_trans (le_max_left _ _) hXbig))
    have h2 := (div_lt_iff₀ (by linarith : (0 : ℝ) < ε / 4)).mp h1
    exact (div_lt_iff₀ hXpos).mpr (by linarith)
  let S_tgt := (Icc 1 X ×ˢ range (2 * X)).filter (fun z : ℕ × ℕ =>
    d₀ ≤ 2 * z.1 ∧ z.2 ∈ R z.1 ∧
    (z.2 : ℝ) / (2 * z.1) < b ∧
    (z.1 : ℝ) < X * f ((z.2 : ℝ) / (2 * z.1)))
  -- Upper comparison: S_tgt.card <= Usum numerator
  have hU_le : (S_tgt.card : ℝ) / X ≤ Usum X := by
    dsimp only [Usum]
    refine div_le_div_of_nonneg_right ?_ hXpos.le
    rw [← Nat.cast_sum]
    refine Nat.cast_le.mpr ?_
    let PieceU : ℕ → Finset (ℕ × ℕ) := fun j =>
      (Icc 1 ⌊hi j * X⌋₊).biUnion fun A =>
        ((R A).filter (fun u : ℕ => y j ≤ (u : ℝ) / (2 * A) ∧ (u : ℝ) / (2 * A) < y (j + 1))).image
          (fun u => (A, u))
    have hsub : S_tgt ⊆ (range M).biUnion PieceU := by
      rintro ⟨A, u⟩ hz
      simp only [S_tgt, mem_filter, mem_product, mem_Icc, mem_range] at hz
      obtain ⟨⟨⟨hA1, hAX⟩, _⟩, _, huR, hub, hAf⟩ := hz
      let t : ℝ := (u : ℝ) / (2 * A)
      have ht0 : 0 ≤ t := by dsimp only [t]; positivity
      have htb : t < b := hub
      let j : ℕ := ⌊t / h⌋₊
      have hjM : j < M := by
        have h1 : t / h < (M : ℝ) := by
          dsimp only [h]
          rw [div_div_eq_mul_div, div_lt_iff₀ hb0]
          nlinarith
        exact (Nat.floor_lt (div_nonneg ht0 hhpos.le)).mpr h1
      have hyj_le : y j ≤ t := by
        dsimp only [y, j]
        exact (le_div_iff₀ hhpos).mp (Nat.floor_le (div_nonneg ht0 hhpos.le))
      have ht_lt : t < y (j + 1) := by
        dsimp only [y, j]
        have := Nat.lt_floor_add_one (t / h)
        have h2 := (div_lt_iff₀ hhpos).mp this
        push_cast
        linarith
      have hosc_t := (abs_lt.mp (hosc j (mem_range.mpr hjM) t ⟨hyj_le, ht_lt.le⟩)).2
      have hAhi : A ≤ ⌊hi j * X⌋₊ := by
        refine Nat.le_floor ?_
        have h1 : (A : ℝ) ≤ (X : ℝ) := by exact_mod_cast hAX
        have h2 : (A : ℝ) ≤ (f (y j) + η) * X := by
          have : f t < f (y j) + η := by linarith
          nlinarith
        dsimp only [hi]
        by_cases hmin : (1 : ℝ) ≤ f (y j) + η
        · rw [min_eq_left hmin]; linarith
        · rw [min_eq_right (le_of_not_ge hmin)]; exact h2
      refine mem_biUnion.mpr ⟨j, mem_range.mpr hjM, mem_biUnion.mpr ⟨A, mem_Icc.mpr ⟨hA1, hAhi⟩, ?_⟩⟩
      exact mem_image.mpr ⟨u, mem_filter.mpr ⟨huR, hyj_le, ht_lt⟩, rfl⟩
    calc
      S_tgt.card ≤ ((range M).biUnion PieceU).card := card_le_card hsub
      _ ≤ ∑ j ∈ range M, (PieceU j).card := card_biUnion_le
      _ ≤ ∑ j ∈ range M, ∑ A ∈ Icc 1 ⌊hi j * X⌋₊,
            ((R A).filter (fun u : ℕ => y j ≤ (u : ℝ) / (2 * A) ∧ (u : ℝ) / (2 * A) < y (j + 1))).card := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact card_biUnion_le.trans (Finset.sum_le_sum fun A _ => card_image_le)
  -- Lower comparison: Lsum numerator <= S_tgt.card + smallCap
  have hL_le : Lsum X ≤ (S_tgt.card : ℝ) / X + (smallCap : ℝ) / X := by
    dsimp only [Lsum]
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hXpos.le
    rw [← Nat.cast_sum, ← Nat.cast_add]
    refine Nat.cast_le.mpr ?_
    let PieceL : ℕ → Finset (ℕ × ℕ) := fun j =>
      (Icc 1 ⌊lo j * X⌋₊).biUnion fun A =>
        ((R A).filter (fun u : ℕ => y j ≤ (u : ℝ) / (2 * A) ∧ (u : ℝ) / (2 * A) < y (j + 1))).image
          (fun u => (A, u))
    let SmallSet : Finset (ℕ × ℕ) :=
      (Icc 1 d₀).biUnion fun A => (R A).image (fun u => (A, u))
    have hSmallCard : SmallSet.card ≤ smallCap :=
      card_biUnion_le.trans (Finset.sum_le_sum fun A _ => card_image_le)
    have hPieceCard : ∀ j ∈ range M,
        (PieceL j).card = ∑ A ∈ Icc 1 ⌊lo j * X⌋₊,
          ((R A).filter (fun u : ℕ => y j ≤ (u : ℝ) / (2 * A) ∧ (u : ℝ) / (2 * A) < y (j + 1))).card := by
      intro j _
      rw [card_biUnion]
      · refine Finset.sum_congr rfl fun A _ => ?_
        exact card_image_of_injective _ (fun u₁ u₂ h => congrArg Prod.snd h)
      · intro A₁ _ A₂ _ hne
        refine disjoint_left.mpr fun z h1 h2 => ?_
        obtain ⟨u₁, _, rfl⟩ := mem_image.mp h1
        obtain ⟨u₂, _, heq⟩ := mem_image.mp h2
        exact hne (congrArg Prod.fst heq.symm)
    have hDisjL : Set.PairwiseDisjoint (↑(range M) : Set ℕ) PieceL := by
      intro j₁ hj₁ j₂ hj₂ hne
      refine disjoint_left.mpr fun z h1 h2 => ?_
      obtain ⟨A₁, _, hz1⟩ := mem_biUnion.mp h1
      obtain ⟨u₁, hu₁, rfl⟩ := mem_image.mp hz1
      obtain ⟨A₂, _, hz2⟩ := mem_biUnion.mp h2
      obtain ⟨u₂, hu₂, heq⟩ := mem_image.mp hz2
      have hAeq : A₁ = A₂ := congrArg Prod.fst heq.symm
      have hueq : u₁ = u₂ := congrArg Prod.snd heq.symm
      subst hAeq; subst hueq
      have ht1 := (mem_filter.mp hu₁).2
      have ht2 := (mem_filter.mp hu₂).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : y (j₁ + 1) ≤ y j₂ := by
          dsimp only [y]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hhpos.le
        linarith
      · have hle : y (j₂ + 1) ≤ y j₁ := by
          dsimp only [y]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) hhpos.le
        linarith
    have hsubL : (range M).biUnion PieceL ⊆ S_tgt ∪ SmallSet := by
      intro z hz
      obtain ⟨j, hj, hzp⟩ := mem_biUnion.mp hz
      obtain ⟨A, hA, hzi⟩ := mem_biUnion.mp hzp
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hzi
      obtain ⟨hA1, hAlo⟩ := mem_Icc.mp hA
      obtain ⟨huR, hyj_le, ht_lt⟩ := mem_filter.mp hu
      by_cases hd0 : d₀ ≤ 2 * A
      · refine mem_union.mpr (.inl ?_)
        have hjlt : j < M := mem_range.mp hj
        have hlo_le_one : lo j ≤ 1 := by
          have hf1 := (hf_bnd (y j) (hy_mem j hjlt.le)).2
          exact max_le (by norm_num) (by linarith)
        have hAX : A ≤ X := by
          have hAloR : (A : ℝ) ≤ (⌊lo j * X⌋₊ : ℝ) := by exact_mod_cast hAlo
          have h1 : (A : ℝ) ≤ lo j * X := hAloR.trans (Nat.floor_le (by positivity))
          have h2 : lo j * X ≤ 1 * X := mul_le_mul_of_nonneg_right hlo_le_one hXpos.le
          exact Nat.cast_le.mp (h1.trans (by linarith))
        have huRange : u < 2 * X := lt_of_lt_of_le (hR A hA1 u huR) (by omega)
        have htb : (u : ℝ) / (2 * A) < b := by
          calc
            (u : ℝ) / (2 * A) < y (j + 1) := ht_lt
            _ ≤ b := (hy_mem (j + 1) hjlt).2
        have hAf : (A : ℝ) < X * f ((u : ℝ) / (2 * A)) := by
          have hAloR : (A : ℝ) ≤ (⌊lo j * X⌋₊ : ℝ) := by exact_mod_cast hAlo
          have hA_le_lo : (A : ℝ) ≤ lo j * X := hAloR.trans (Nat.floor_le (by positivity))
          have hlo_pos : 0 < lo j := by
            by_contra hle
            have hlo0 : lo j = 0 := le_antisymm (not_lt.mp hle) (hlo_nonneg j)
            rw [hlo0, zero_mul] at hA_le_lo
            have : (1 : ℝ) ≤ A := by exact_mod_cast hA1
            linarith
          have hlo_eq : lo j = f (y j) - 2 * η := by
            dsimp only [lo] at hlo_pos ⊢
            exact max_eq_right (by by_contra hle; simp [max_eq_left (le_of_not_ge hle)] at hlo_pos)
          have hosc_t := (abs_lt.mp (hosc j hj ((u : ℝ) / (2 * A)) ⟨hyj_le, ht_lt.le⟩)).1
          have hlt_f : lo j < f ((u : ℝ) / (2 * A)) := by linarith
          calc
            (A : ℝ) ≤ lo j * X := hA_le_lo
            _ < f ((u : ℝ) / (2 * A)) * X := mul_lt_mul_of_pos_right hlt_f hXpos
            _ = X * f ((u : ℝ) / (2 * A)) := mul_comm _ _
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hA1, hAX⟩, mem_range.mpr huRange⟩,
          hd0, huR, htb, hAf⟩
      · refine mem_union.mpr (.inr ?_)
        have hAd0 : A ≤ d₀ := by omega
        exact mem_biUnion.mpr ⟨A, mem_Icc.mpr ⟨hA1, hAd0⟩, mem_image.mpr ⟨u, huR, rfl⟩⟩
    calc
      ∑ j ∈ range M, ∑ A ∈ Icc 1 ⌊lo j * X⌋₊,
          ((R A).filter (fun u : ℕ => y j ≤ (u : ℝ) / (2 * A) ∧ (u : ℝ) / (2 * A) < y (j + 1))).card
        = ∑ j ∈ range M, (PieceL j).card := Finset.sum_congr rfl (fun j hj => (hPieceCard j hj).symm)
      _ = ((range M).biUnion PieceL).card := (card_biUnion hDisjL).symm
      _ ≤ (S_tgt ∪ SmallSet).card := card_le_card hsubL
      _ ≤ S_tgt.card + SmallSet.card := card_union_le _ _
      _ ≤ S_tgt.card + smallCap := Nat.add_le_add_left hSmallCard _
  -- Combine all bounds
  rw [Real.dist_eq] at hUX hLX ⊢
  have h1 := (abs_lt.mp hUX).2
  have h2 := (abs_lt.mp hLX).1
  have hC1 : C * ∑ j ∈ range M, hi j * h ≤ C * ((∫ t in (0 : ℝ)..b, f t) + 2 * b * η) :=
    mul_le_mul_of_nonneg_left hhi_sum hC
  have hC2 : C * ((∫ t in (0 : ℝ)..b, f t) - 3 * b * η) ≤ C * ∑ j ∈ range M, lo j * h :=
    mul_le_mul_of_nonneg_left hlo_sum hC
  have hηerr : 3 * C * b * η ≤ ε / 2 := by
    dsimp only [η]
    have : 0 < (C + 1) * (b + 1) := by positivity
    rw [show 3 * C * b * (ε / (8 * (C + 1) * (b + 1))) =
        (3 * C * b * ε) / (8 * ((C + 1) * (b + 1))) by ring,
      div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  rw [abs_lt]
  constructor <;> linarith


end A121087Team
namespace A121087Transfer

open Filter Real Finset OMA.S_oeis_a121087
open scoped Topology

def H1 : Prop :=
  ∀ n : ℕ, a n =
    ((Icc 1 (10^n) ×ˢ range (2*10^n)).filter (fun z : ℕ × ℕ =>
      5 ≤ 2*z.1 ∧ 2*z.1 ∣ z.2^2 + 5 ∧ z.2 < 2*z.1 ∧
      (z.2:ℝ) / (2*z.1) < √2 / 2 ∧
      (z.1:ℝ) < ((10^n : ℕ):ℝ) * (2 / (1 + (2*((z.2:ℝ)/(2*z.1))+1)^2)))).card

def H2 : Prop :=
  ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ f : ℝ → ℝ, Continuous f →
    (∀ y ∈ Set.Icc 0 b, 0 < f y ∧ f y ≤ 1) →
    Tendsto (fun X : ℕ =>
      (((Icc 1 X ×ˢ range (2*X)).filter (fun z : ℕ × ℕ =>
        5 ≤ 2*z.1 ∧ 2*z.1 ∣ z.2^2 + 5 ∧ z.2 < 2*z.1 ∧
        (z.2:ℝ) / (2*z.1) < b ∧
        (z.1:ℝ) < X * f ((z.2:ℝ)/(2*z.1)))).card : ℝ) / X)
        atTop (𝓝 ((4 / (π * √5)) * ∫ y in (0:ℝ)..b, f y))

private theorem sector :
    (∫ y in (0:ℝ)..√2/2, 2 / (1 + (2*y+1)^2)) = π/8 := by
  have der (y : ℝ) : HasDerivAt (fun t => arctan (2*t+1))
      (2 / (1 + (2*y+1)^2)) y := by
    have d : HasDerivAt (fun t : ℝ => 2*t+1) 2 y := by
      simpa using ((hasDerivAt_id' y).const_mul 2).add_const 1
    simpa only [Function.comp_def, div_eq_mul_inv, one_mul, mul_comm] using
      (hasDerivAt_arctan (2*y+1)).comp y d
  have cont : Continuous (fun y : ℝ => 2 / (1 + (2*y+1)^2)) := by
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro x
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => der y)
    (cont.intervalIntegrable _ _)]
  rw [show (2:ℝ)*(√2/2)+1 = √2+1 by ring, mul_zero, zero_add, arctan_one]
  have sq := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have lo : 1 < √2 := by norm_num [lt_sqrt (by norm_num : (0:ℝ) ≤ 1)]
  have sum := arctan_add (show (√2-1)*(√2-1) < 1 by nlinarith)
  rw [show (√2-1+(√2-1))/(1-(√2-1)*(√2-1)) = 1 by
    apply (div_eq_iff (by nlinarith : 1-(√2-1)*(√2-1) ≠ 0)).2
    nlinarith, arctan_one] at sum
  have inv := arctan_inv_of_pos (sub_pos.mpr lo)
  rw [show (√2-1)⁻¹ = √2+1 by
    apply inv_eq_of_mul_eq_one_right
    nlinarith] at inv
  linarith

theorem main : H1 → H2 → Filter.Tendsto (fun n : ℕ => (a n : ℝ) / 10 ^ n) Filter.atTop (nhds (1 / (2 * Real.sqrt 5))) := by
  intro bij dist
  let f := fun y : ℝ => 2 / (1 + (2*y+1)^2)
  have cont : Continuous f := by
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro x
    positivity
  have sq := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hf (y : ℝ) (hy : y ∈ Set.Icc 0 (√2/2)) : 0 < f y ∧ f y ≤ 1 := by
    unfold f
    refine ⟨by positivity, (div_le_iff₀ (by positivity)).2 ?_⟩
    nlinarith [hy.1]
  have h := (dist (√2/2) (by positivity) (by nlinarith) f cont hf).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 10))
  have mass : (4 / (π * √5)) * (∫ y in (0:ℝ)..√2/2, f y) = 1 / (2 * √5) := by
    unfold f
    rw [sector]
    field_simp [Real.pi_pos]
    ring
  rw [mass] at h
  apply h.congr'
  filter_upwards with n
  simp only [Function.comp_apply, bij n, Nat.cast_pow, Nat.cast_ofNat, f]

end A121087Transfer
namespace A121087Transfer
open Finset Real OMA.S_oeis_a121087

private theorem angular (A u : ℕ) (h : 0 < A) :
    (u:ℝ)/(2*A) < √2/2 ↔ u^2 < 2*A^2 := by
  have eq : (u:ℝ)/(2*A) = (u/A : ℝ)/2 := by field_simp
  rw [eq, div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2),
    Real.lt_sqrt (by positivity), div_pow, div_lt_iff₀ (by positivity)]
  norm_cast

private theorem radial (A u X : ℕ) (h : 0 < A) :
    (A:ℝ) < X * (2 / (1 + (2*((u:ℝ)/(2*A))+1)^2)) ↔
    2*A^2 + 2*A*u + u^2 < 2*A*X := by
  have hA : 0 < (A:ℝ) := by exact_mod_cast h
  have eq : 2*((u:ℝ)/(2*A))+1 = ((u:ℝ)+A)/A := by field_simp
  rw [eq, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
  have he : (A:ℝ) * (1 + (((u:ℝ)+A)/A)^2) =
      (2*(A:ℝ)^2 + 2*A*u + (u:ℝ)^2)/A := by field_simp; ring
  rw [he, div_lt_iff₀ hA, show (X:ℝ)*2*A = 2*A*X by ring]
  norm_cast

private theorem primitive (a b c d : ℕ) (hd : 0 < d) (hu : d = 5)
    (e : a^2+b^2+d = c^2) : Nat.gcd (Nat.gcd a b) c = 1 := by
  let g := Nat.gcd (Nat.gcd a b) c
  have ha : g ∣ a := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hb : g ∣ b := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hc : g ∣ c := Nat.gcd_dvd_right _ _
  have hx : g^2 ∣ d := by
    apply (Nat.dvd_add_iff_right (dvd_add (pow_dvd_pow_of_dvd ha 2)
      (pow_dvd_pow_of_dvd hb 2))).mpr
    rw [e]
    exact pow_dvd_pow_of_dvd hc 2
  have hl := Nat.le_of_dvd hd hx
  have hg : 0 < g := Nat.pos_of_dvd_of_pos (dvd_trans (dvd_pow_self g (by decide : 2 ≠ 0)) hx) hd
  change g = 1
  have small : g ≤ 2 := by nlinarith
  have ne : g ≠ 2 := by
    intro he
    rw [hu, he] at hx
    exact (by decide : ¬ (2:ℕ)^2 ∣ 5) hx
  omega

set_option maxHeartbeats 600000 in
private theorem count (X d : ℕ) (hd : 0 < d) (hd' : d = 5) :
    ((Icc 1 X ×ˢ Icc 1 X ×ˢ Icc 1 X).filter (fun t : ℕ × ℕ × ℕ =>
      t.1 ≤ t.2.1 ∧ t.1^2+t.2.1^2+d = t.2.2^2 ∧
      Nat.gcd (Nat.gcd t.1 t.2.1) t.2.2 = 1)).card =
    ((Icc 1 X ×ˢ range (2*X)).filter (fun z : ℕ × ℕ =>
      d ≤ 2*z.1 ∧ 2*z.1 ∣ z.2^2 + d ∧ z.2 < 2*z.1 ∧
      (z.2:ℝ) / (2*z.1) < √2 / 2 ∧
      (z.1:ℝ) < X * (2 / (1 + (2*((z.2:ℝ)/(2*z.1))+1)^2)))).card := by
  symm
  let T (A u : ℕ) := (u^2+d)/(2*A)
  apply card_bij (fun z _ => (z.2+T z.1 z.2,z.1+z.2,z.1+z.2+T z.1 z.2))
  · rintro ⟨A,u⟩ h
    simp only [mem_filter, mem_product, mem_Icc, mem_range] at h ⊢
    obtain ⟨⟨⟨hA,_⟩,_⟩,hD,hdiv,_,hy,hx⟩ := h
    replace hy := (angular A u hA).mp hy
    replace hx := (radial A u X hA).mp hx
    have e : 2*A*T A u = u^2+d := Nat.mul_div_cancel' hdiv
    have ht : 0 < T A u := by
      by_contra! h
      rw [show T A u = 0 by omega, mul_zero] at e
      omega
    have h1 : T A u ≤ A := by
      by_contra! h
      nlinarith [Nat.mul_le_mul_left (2*A) (show A+1 ≤ T A u by omega)]
    have h2 : A+u+T A u ≤ X := by
      by_contra! h
      nlinarith [Nat.mul_le_mul_left (2*A) (show X+1 ≤ A+u+T A u by omega)]
    have h3 : (u+T A u)^2+(A+u)^2+d = (A+u+T A u)^2 := by nlinarith
    exact ⟨by omega,by omega,h3,primitive _ _ _ _ hd hd' h3⟩
  · rintro ⟨A,u⟩ _ ⟨B,v⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  · rintro ⟨a,b,c⟩ h
    simp only [mem_filter, mem_product, mem_Icc, mem_range] at h ⊢
    obtain ⟨⟨⟨ha,_⟩,⟨hb,_⟩,_,hc⟩,hab,e,_⟩ := h
    have hac : a < c := by nlinarith
    have hbc : b < c := by nlinarith
    have hsum : c ≤ a+b := by
      by_contra! h
      nlinarith [Nat.pow_le_pow_left (show a+b+1 ≤ c by omega) 2, Nat.mul_le_mul ha hb]
    let A := c-a
    let u := b-A
    let t := a-u
    have hA : 0 < A := by unfold A; omega
    have ec : c = a+A := by unfold A; omega
    have eb : b = A+u := by unfold u; omega
    have ea : a = u+t := by unfold t; omega
    have ht : t ≤ A := by omega
    rw [ec,eb,ea] at e
    have et : u^2+d = 2*A*t := by linarith only [e]
    have hD : d ≤ 2*A := by
      by_contra! h
      have ha2 : A ≤ 2 := by omega
      have hut : u ≤ 1 := by nlinarith [Nat.mul_le_mul ha2 (ht.trans ha2)]
      interval_cases u <;> interval_cases A <;> norm_num at et <;> omega
    have hy : u^2 < 2*A^2 := by linarith only [et,hd,Nat.mul_le_mul_left (2*A) ht]
    have hu : u < 2*A := by
      by_contra! h
      nlinarith only [hy,Nat.pow_le_pow_left h 2,Nat.zero_le (A^2)]
    have hx : 2*A^2+2*A*u+u^2 < 2*A*X := by
      linarith only [et,hd,Nat.mul_le_mul_left (2*A) (show A+u+t ≤ X by omega)]
    have val : T A u = t := by
      unfold T
      rw [et, Nat.mul_div_cancel_left _ (by omega : 0 < 2*A)]
    refine ⟨(A,u), ⟨by dsimp; omega,hD,⟨t,et⟩,hu,
      (angular A u hA).mpr hy,(radial A u X hA).mpr hx⟩,?_⟩
    simp only [Prod.mk.injEq,val]
    omega

theorem exact_triples : H1 := by
  intro n
  exact count (10^n) 5 (by decide) rfl

end A121087Transfer

namespace A121087Team
open Finset Filter Real

theorem sector_d5 (ap : Split.AP) : A121087Transfer.H2 := by
  have hR : ∀ A, 1 ≤ A → ∀ u ∈ roots 5 A, u < 2 * A :=
    fun A _ u hu => mem_range.mp (mem_filter.mp hu).1
  have h0 : Tendsto (fun X : ℕ => ((∑ A ∈ Icc 1 X, W 5 A : ℕ) : ℝ) / X)
      atTop (nhds (4 / (π * √5))) := by
    simpa [Nat.mod_one, Split.dens_one] using ap 1 (by decide) squarefree_one (by simp) 0 (by simp)
  have lim := weyl_Ico_zero (roots 5) (4 / (π * √5)) (by positivity) hR h0 (exp_sum_vanish_d5 ap)
  intro b hb0 hb1 f fc fb
  have t := sector_transfer (roots 5) (4 / (π * √5)) (by positivity) hR lim 5 b hb0 hb1 f fc fb
  refine t.congr' (Eventually.of_forall fun X => ?_)
  simp only [roots,mem_filter,mem_range,and_assoc,and_comm,and_left_comm]

end A121087Team

theorem OMA.solution : type_of% @OMA.S_oeis_a121087.main :=
  A121087Transfer.main A121087Transfer.exact_triples
    (A121087Team.sector_d5 A121087Team.ap_mean_value_d5)
