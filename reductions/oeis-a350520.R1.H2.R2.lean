import OMAReductions.R_oeis_a350520_R1
import Mathlib

/-!
For equal compositional squares of degree n = 2^k, the nonzero degree b
of the difference is even. Every positive exponent in a derivative over
the binary field is even, so its substitution loses at least 2*(n-b) in
degree. The chain rule forces the derivative degree gap in the second
hypothesis. In particular, nonconstant derivatives require 3*b > 2*n.
For b at most four with derivative one, the support bounds leave only
affine linearized polynomials, whose positive parts commute.
The preliminary power-degree and support arguments follow reduction PR 124679.
-/

open Polynomial OMA.R_oeis_a350520_R1

namespace OMA.R_oeis_a350520_R1_H2_R2

private theorem vtwo_odd_mul (a oddPart : ℕ) (h : Odd oddPart) :
    ((2:ℕ)^a * oddPart).factorization 2 = a := by
  have hpos : oddPart ≠ 0 := by obtain ⟨z,hz⟩ := h; omega
  have hnd : ¬ 2 ∣ oddPart := by obtain ⟨z,hz⟩ := h; omega
  rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) hpos, Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]

/-- The degrees attached to exponents 2^s (2u+1) are distinct for different exponents. -/
theorem degree_index_injective {k b s t u v : ℕ} (hb : 0 < b) (hbn : b < 2^k)
    (h : 2^s * (2^(k+1)*u + b) = 2^t * (2^(k+1)*v + b)) : s = t ∧ u = v := by
  obtain ⟨r,m,hm,hbr⟩ := Nat.exists_eq_two_pow_mul_odd hb.ne'
  have hmpos : 1 ≤ m := by obtain ⟨z,hz⟩ := hm; omega
  have hsmall : 2^r ≤ b := by
    rw [hbr]
    simpa using Nat.mul_le_mul_left (2^r) hmpos
  have hr : r < k := by
    by_contra! hn
    exact (Nat.not_le_of_lt hbn) ((Nat.pow_le_pow_right (by decide : 0 < 2) hn).trans hsmall)
  have scale (x a : ℕ) :
      2^a * (2^(k+1)*x + b) = 2^(a+r) * (2^(k-r)*x*2+m) := by
    have hk : k+1 = r+(k-r)+1 := by omega
    rw [hbr, hk, pow_succ, pow_add, pow_add]
    ring
  have oddTerm (x : ℕ) : Odd (2^(k-r)*x*2 + m) := by
    obtain ⟨z,hz⟩ := hm
    exact ⟨2^(k-r)*x+z, by omega⟩
  have hj := congrArg (fun w : ℕ => w.factorization 2) h
  rw [scale u s, scale v t, vtwo_odd_mul _ _ (oddTerm u), vtwo_odd_mul _ _ (oddTerm v)] at hj
  have hst : s = t := by omega
  subst t
  have hsum := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2) (n := s)) h
  have huv : 2^(k+1)*u = 2^(k+1)*v := by omega
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2) (n := k+1)) huv⟩

theorem degree_at_index {k b j s u : ℕ} (hb : b ≤ 2^k)
    (hj : j = 2^s * (2*u+1)) :
    2^k*j - (2^k-b)*2^(j.factorization 2) = 2^s*(2^(k+1)*u+b) := by
  rw [hj, vtwo_odd_mul _ _ (show Odd (2*u+1) from ⟨u,rfl⟩)]
  have he : (2^k-b)*2^s + 2^s*(2^(k+1)*u+b) = 2^k*(2^s*(2*u+1)) := by
    calc
      _ = 2^s*(2^(k+1)*u + ((2^k-b)+b)) := by ring
      _ = _ := by rw [Nat.sub_add_cancel hb, pow_succ]; ring
  omega

/-- No two positive exponents give the same degree in the difference of powers. -/
theorem collision_degrees_injective {k b i j : ℕ} (hb : 0 < b) (hbn : b < 2^k)
    (hi : 0 < i) (hj : 0 < j)
    (h : 2^k*i - (2^k-b)*2^(i.factorization 2) =
         2^k*j - (2^k-b)*2^(j.factorization 2)) : i = j := by
  obtain ⟨s,_,⟨u,rfl⟩,hs⟩ := Nat.exists_eq_two_pow_mul_odd hi.ne'
  obtain ⟨t,_,⟨v,rfl⟩,ht⟩ := Nat.exists_eq_two_pow_mul_odd hj.ne'
  rw [degree_at_index hbn.le hs, degree_at_index hbn.le ht] at h
  obtain ⟨rfl,rfl⟩ := degree_index_injective hb hbn h
  exact hs.trans ht.symm

/-- A composition-degree bound restricts odd and non-additive exponents in the support. -/
theorem restrict_support_index {n b j : ℕ} (hb : 0 < b) (hn : b < n) (hj : 0 < j)
    (h : n*j-(n-b)*2^(j.factorization 2) ≤ n*b) :
    (Odd j → j ≤ b) ∧ ((∀ s : ℕ, j ≠ 2^s) → 2*j < 3*b) := by
  obtain ⟨s,_,⟨u,rfl⟩,hs⟩ := Nat.exists_eq_two_pow_mul_odd hj.ne'
  have hv : j.factorization 2 = s := by
    rw [hs, vtwo_odd_mul _ _ (show Odd (2*u+1) from ⟨u,rfl⟩)]
  rw [hv] at h
  have hp : 0 < (2:ℕ)^s := Nat.pow_pos (by decide : 0 < 2)
  have hmul : (n-b)*2^s < n*2^s := Nat.mul_lt_mul_of_pos_right (by omega) hp
  have hlt : n*j < n*(b+2^s) := by rw [Nat.mul_add]; omega
  have hjlt : j < b+2^s := by
    by_contra! hge
    exact (Nat.not_le_of_lt hlt) (Nat.mul_le_mul_left n hge)
  constructor
  · intro ho
    have hz : s = 0 := by
      have hf : j.factorization 2 = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        obtain ⟨w, hw⟩ := ho
        omega
      omega
    simpa [hz] using hjlt
  · intro hnp
    have hu : u ≠ 0 := by
      rintro rfl
      exact hnp s (by simpa using hs)
    have hsmall := Nat.mul_le_mul_left (2^s) (show 3 ≤ 2*u+1 by omega)
    omega

/-- The exact degree of a difference of equal powers over the binary field.
The odd part uses the geometric-sum estimate from the parent reduction.
The power of two acts by Frobenius. -/
theorem power_difference_degree {k b j : ℕ} {f g : (ZMod 2)[X]}
    (hf : IsMonicOfDegree f (2^k)) (hg : IsMonicOfDegree g (2^k))
    (hd : (f-g).natDegree = b) (hb : 0 < b) (hn : b < 2^k) (hj : 0 < j) :
    (f^j-g^j).natDegree = 2^k*j - (2^k-b)*2^(j.factorization 2) := by
  obtain ⟨s,_,⟨u,rfl⟩,hs⟩ := Nat.exists_eq_two_pow_mul_odd hj.ne'
  have hne : f ≠ g := by
    rintro rfl
    simp at hd
    omega
  have hodd : Odd (2*u+1) := ⟨u,rfl⟩
  have hm : (f^(2*u+1)-g^(2*u+1)).natDegree = 2^k*((2*u+1)-1) + (f-g).natDegree :=
    le_antisymm (powerSubBound hf.natDegree_eq hg.natDegree_eq _) (powerSubOdd hf hg hodd hne)
  rw [degree_at_index hn.le hs]
  have hor : j = (2*u+1)*2^s := hs.trans (Nat.mul_comm ..)
  rw [hor, pow_mul, pow_mul, ← sub_pow_char_pow (f^(2*u+1)) (g^(2*u+1)) s,
    natDegree_pow, hm, hd]
  simp only [Nat.add_sub_cancel, pow_succ]
  ring

theorem binary_comp_expansion (u v : (ZMod 2)[X]) :
    u.comp v = ∑ a ∈ u.support, v^a := by
  classical
  conv_lhs => lhs; rw [u.as_sum_support_C_mul_X_pow]
  simp only [Polynomial.sum_comp, mul_comp, C_comp, pow_comp, X_comp]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(binary _).resolve_left (mem_support_iff.mp hi), C_1, one_mul]

/-- The top degree cannot cancel when the summands have pairwise distinct
degrees. Binary coefficients let us sum only the powers in the support. -/
theorem index_le_comp_difference {k b : ℕ} {f g : (ZMod 2)[X]}
    (hb : 0 < b) (hbn : b < 2^k)
    (hp : ∀ j : ℕ, 0 < j → (f^j-g^j).natDegree =
      2^k*j-(2^k-b)*2^(j.factorization 2))
    (u : (ZMod 2)[X]) {j : ℕ} (hj : 0 < j) (hj' : j ∈ u.support) :
    2^k*j-(2^k-b)*2^(j.factorization 2) ≤ (u.comp f-u.comp g).natDegree := by
  classical
  rw [binary_comp_expansion u f, binary_comp_expansion u g, ← Finset.sum_sub_distrib, natDegree_sum_eq_of_disjoint]
  · rw [← hp j hj]
    exact Finset.le_sup (f := fun a : ℕ => (f^a-g^a).natDegree) hj'
  · intro a ha d hd had he
    have ha' : 0 < a := Nat.pos_of_ne_zero (fun e => ha.2 (by simp [e]))
    have hd' : 0 < d := Nat.pos_of_ne_zero (fun e => hd.2 (by simp [e]))
    change (f^a-g^a).natDegree = (f^d-g^d).natDegree at he
    rw [hp a ha', hp d hd'] at he
    exact had (collision_degrees_injective hb hbn ha' hd' he)

/-- For either polynomial in a collision, odd support is at most b and all
nonlinear exponents are strictly smaller than 3b/2. -/
theorem collision_support {k b : ℕ} {f g : (ZMod 2)[X]}
    (hb : 0 < b) (hbn : b < 2^k) (hg : g.natDegree = 2^k)
    (hdeg : (f-g).natDegree = b) (he : f.comp f = g.comp g)
    (hp : ∀ j : ℕ, 0 < j → (f^j-g^j).natDegree =
      2^k*j-(2^k-b)*2^(j.factorization 2))
    {j : ℕ} (hj : 0 < j) (hjs : j ∈ f.support) :
    (Odd j → j ≤ b) ∧ ((∀ s : ℕ, j ≠ 2^s) → 2*j < 3*b) := by
  apply restrict_support_index hb hbn hj
  have hh := index_le_comp_difference hb hbn hp f hj hjs
  rw [he, ← sub_comp, natDegree_comp, hg, ← natDegree_neg (g-f), neg_sub, hdeg, Nat.mul_comm b (2^k)] at hh
  exact hh

private lemma deriv_bounded {b : ℕ} (hb : 0 < b) (f : (ZMod 2)[X])
    (hs : ∀ j ∈ f.support, Odd j → j ≤ b) : f.derivative.natDegree < b := by
  suffices f.derivative.natDegree ≤ b-1 by omega
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_derivative]
  rcases Nat.even_or_odd (i+1) with ⟨t,ht⟩ | hodd
  · have hx : (i : ZMod 2)+1 = 0 := by
      rw [← Nat.cast_add_one, ht, Nat.cast_add, CharTwo.add_self_eq_zero]
    rw [hx, mul_zero]
  · have hnot : i+1 ∉ f.support := by intro h; have := hs _ h hodd; omega
    rw [notMem_support_iff.mp hnot, zero_mul]

private theorem derivative_support_even {p : (ZMod 2)[X]} {i : ℕ}
    (hi : i ∈ p.derivative.support) : Even i := by
  rcases Nat.even_or_odd i with h | ⟨j, hj⟩
  · exact h
  · exfalso
    have he : i + 1 = (j + 1) + (j + 1) := by omega
    have hz : (i : ZMod 2) + 1 = 0 := by
      rw [← Nat.cast_add_one, he, Nat.cast_add, CharTwo.add_self_eq_zero]
    exact (mem_support_iff.mp hi) (by rw [coeff_derivative, hz, mul_zero])

private theorem derivative_difference_upper {k b : ℕ} {f g u : (ZMod 2)[X]}
    (hp : ∀ j : ℕ, 0 < j → (f ^ j - g ^ j).natDegree =
      2 ^ k * j - (2 ^ k - b) * 2 ^ (j.factorization 2)) :
    (u.derivative.comp f - u.derivative.comp g).natDegree ≤
      2 ^ k * u.derivative.natDegree - 2 * (2 ^ k - b) := by
  rw [binary_comp_expansion u.derivative f, binary_comp_expansion u.derivative g,
    ← Finset.sum_sub_distrib]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl | hip
  · simp
  have hid := (Nat.prime_two.dvd_iff_one_le_factorization hip.ne').mp
    (even_iff_two_dvd.mp (derivative_support_even hi))
  have hgap : (2 : ℕ) ≤ 2 ^ i.factorization 2 :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hid
  rw [hp i hip]
  apply tsub_le_tsub (Nat.mul_le_mul_left _ (le_natDegree_of_mem_supp _ hi))
  simpa [Nat.mul_comm] using Nat.mul_le_mul_left (2 ^ k - b) hgap

private theorem comp_of_positive_degree_ne_zero {r v : (ZMod 2)[X]} (hr : r ≠ 0)
    (hv : 0 < v.natDegree) : r.comp v ≠ 0 := by
  intro h
  rcases comp_eq_zero_iff.mp h with h | h
  · exact hr h
  · have he := congrArg natDegree h.2
    simp at he
    omega

private theorem derivative_degrees {k : ℕ} {f g : (ZMod 2)[X]}
    (hf : f.natDegree = 2 ^ k) (hg : g.natDegree = 2 ^ k)
    (hdf : f.derivative ≠ 0) (he : f.comp f = g.comp g) :
    g.derivative ≠ 0 ∧ f.derivative.natDegree = g.derivative.natDegree := by
  have hcomp := comp_of_positive_degree_ne_zero hdf (show 0 < f.natDegree by rw [hf]; positivity)
  have hchain : f.derivative * f.derivative.comp f = g.derivative * g.derivative.comp g := by
    simpa only [derivative_comp] using congrArg derivative he
  have hdg : g.derivative ≠ 0 := by
    intro hg0
    apply mul_ne_zero hdf hcomp
    rw [hchain, hg0, zero_mul]
  have hq := comp_of_positive_degree_ne_zero hdg (show 0 < g.natDegree by rw [hg]; positivity)
  refine ⟨hdg, ?_⟩
  have hdeg := congrArg natDegree hchain
  simp only [natDegree_mul hdf hcomp, natDegree_mul hdg hq, natDegree_comp, hf, hg] at hdeg
  apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos (2 ^ k))
  simpa only [Nat.mul_succ, Nat.add_comm] using hdeg

theorem collision_degree_even {k b : ℕ} {f g : (ZMod 2)[X]}
    (hf : IsMonicOfDegree f (2 ^ k)) (hg : IsMonicOfDegree g (2 ^ k))
    (hd : (f - g).natDegree = b) (hb : 0 < b) (hbn : b < 2 ^ k)
    (hdf : f.derivative ≠ 0) (he : f.comp f = g.comp g) : Even b := by
  rcases Nat.even_or_odd b with hbEven | hbOdd
  · exact hbEven
  · exfalso
    obtain ⟨hdg, heq⟩ := derivative_degrees hf.1 hg.1 hdf he
    have hlow := deriv_bounded hb f (fun j hj ho =>
      (collision_support hb hbn hg.1 hd he (fun _ hi => power_difference_degree hf hg hd hb hbn hi)
        (by obtain ⟨r, hr⟩ := ho; omega) hj).1 ho)
    have heqCoeff : f.derivative.coeff (b - 1) = g.derivative.coeff (b - 1) := by
      by_cases hlt : f.derivative.natDegree < b - 1
      · rw [coeff_eq_zero_of_natDegree_lt hlt, coeff_eq_zero_of_natDegree_lt (heq ▸ hlt)]
      · have hfd : f.derivative.natDegree = b - 1 := by omega
        have hgd : g.derivative.natDegree = b - 1 := heq.symm.trans hfd
        have hc1 : f.derivative.coeff f.derivative.natDegree = 1 := P_monic _ hdf
        have hc2 : g.derivative.coeff g.derivative.natDegree = 1 := P_monic _ hdg
        rw [hfd] at hc1
        rw [hgd] at hc2
        exact hc1.trans hc2.symm
    have hsub : f - g ≠ 0 := by
      intro hn
      rw [hn, natDegree_zero] at hd
      omega
    have hbCoeff : (f - g).coeff b ≠ 0 := by
      rw [← hd]
      exact mem_support_iff.mp (natDegree_mem_support_of_nonzero hsub)
    have hbCast : (b : ZMod 2) = 1 := by
      obtain ⟨m, hm⟩ := hbOdd
      have hb' : b = m + m + 1 := by omega
      rw [hb', Nat.cast_add, Nat.cast_add, CharTwo.add_self_eq_zero, zero_add, Nat.cast_one]
    have hdCoeff : (f - g).derivative.coeff (b - 1) ≠ 0 := by
      rw [coeff_derivative, ← Nat.cast_add_one, show b - 1 + 1 = b by omega, hbCast, mul_one]
      exact hbCoeff
    rw [derivative_sub, coeff_sub, heqCoeff, sub_self] at hdCoeff
    exact hdCoeff rfl

theorem collision_derivative_gap {k b : ℕ} {f g : (ZMod 2)[X]}
    (hf : IsMonicOfDegree f (2 ^ k)) (hg : IsMonicOfDegree g (2 ^ k))
    (hd : (f - g).natDegree = b) (hb : 0 < b) (hbn : b < 2 ^ k)
    (hdf : f.derivative ≠ 0) (he : f.comp f = g.comp g) :
    (f.derivative = 1 ∧ g.derivative = 1) ∨
      (f.derivative ≠ g.derivative ∧
        (f.derivative - g.derivative).natDegree + 2 * (2 ^ k - b) ≤ f.derivative.natDegree) := by
  have hpf : ∀ j : ℕ, 0 < j → (f ^ j - g ^ j).natDegree =
        2 ^ k * j - (2 ^ k - b) * 2 ^ (j.factorization 2) :=
    fun _ hj => power_difference_degree hf hg hd hb hbn hj
  let p := f.derivative
  let q := g.derivative
  obtain ⟨q0, hdeq⟩ := derivative_degrees hf.1 hg.1 hdf he
  have p0 : p ≠ 0 := hdf
  have pf0 := comp_of_positive_degree_ne_zero p0 (show 0 < f.natDegree by rw [hf.1]; positivity)
  have chain : p * p.comp f = q * q.comp g := by
    simpa only [derivative_comp] using congrArg derivative he
  by_cases hpq : p = q
  · left
    have hcomp : p.comp f = p.comp g := by
      rw [← hpq] at chain
      exact mul_left_cancel₀ p0 chain
    have hpdeg : p.natDegree = 0 := by
      by_contra hp
      have hj := index_le_comp_difference hb hbn hpf p (Nat.pos_of_ne_zero hp)
        (natDegree_mem_support_of_nonzero p0)
      rw [hcomp, sub_self, natDegree_zero] at hj
      obtain ⟨s, m, ⟨u, rfl⟩, hx⟩ := Nat.exists_eq_two_pow_mul_odd hp
      have hpform := degree_at_index (k := k) (b := b) hbn.le hx
      rw [hpform] at hj
      have : 0 < 2 ^ s * (2 ^ (k + 1) * u + b) := Nat.mul_pos (by positivity) (by omega)
      omega
    have hp1 := (P_monic p p0).natDegree_eq_zero.mp hpdeg
    exact ⟨hp1, hpq.symm.trans hp1⟩
  · right
    refine ⟨hpq, ?_⟩
    have hne : p - q ≠ 0 := sub_ne_zero.mpr hpq
    have hpdeg : 0 < p.natDegree := by
      by_contra! hh
      have hpz : p.natDegree = 0 := by omega
      have hqz : q.natDegree = 0 := by simpa [p, q] using hdeq.symm.trans hpz
      exact hpq (((P_monic p p0).natDegree_eq_zero.mp hpz).trans
        ((P_monic q q0).natDegree_eq_zero.mp hqz).symm)
    have hdegrees : p.natDegree = q.natDegree := hdeq
    have hdlt := (show IsMonicOfDegree p p.natDegree from ⟨rfl, P_monic p p0⟩).natDegree_sub_lt
      hpdeg.ne' (show IsMonicOfDegree q p.natDegree from ⟨hdegrees.symm, P_monic q q0⟩)
    have heq : (p - q) * p.comp f = q * (q.comp g - p.comp f) := by
      rw [sub_mul, mul_sub, chain]
    have hrep : q.comp g - p.comp f = (q - p).comp g + (p.comp g - p.comp f) := by
      rw [sub_comp]
      ring
    have hupper := natDegree_add_le ((q - p).comp g) (p.comp g - p.comp f)
    rw [← hrep, natDegree_comp, hg.1, ← natDegree_neg (q - p), neg_sub] at hupper
    rw [← natDegree_neg (p.comp g - p.comp f), neg_sub] at hupper
    have hu := derivative_difference_upper (u := f) hpf
    have hprod := natDegree_mul_le (p := q) (q := q.comp g - p.comp f)
    rw [← heq, natDegree_mul hne pf0, natDegree_comp, hf.1, ← hdegrees] at hprod
    have hn : 1 < (2 : ℕ) ^ k := by omega
    rcases le_max_iff.mp hupper with hl | hl
    · have hh := Nat.mul_pos (show 0 < p.natDegree - (p - q).natDegree by omega)
          (show 0 < (2 : ℕ) ^ k - 1 by omega)
      have ha := Nat.sub_add_cancel hdlt.le
      have hn' := Nat.sub_add_cancel (show 1 ≤ (2 : ℕ) ^ k by omega)
      nlinarith only [hh, hprod, hl, ha, hn', congrArg (fun a => a * (2 ^ k - 1)) ha,
        congrArg (fun a => p.natDegree * a) hn', congrArg (fun a => (p - q).natDegree * a) hn']
    · have hpeven : Even p.natDegree := derivative_support_even (natDegree_mem_support_of_nonzero p0)
      have hp2 : 2 ≤ p.natDegree := by obtain ⟨m, hm⟩ := hpeven; omega
      have hle : 2 * (2 ^ k - b) ≤ 2 ^ k * p.natDegree := calc
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 (Nat.sub_le _ _)
        _ = 2 ^ k * 2 := Nat.mul_comm _ _
        _ ≤ _ := Nat.mul_le_mul_left _ hp2
      have hsub := Nat.sub_add_cancel hle
      change (p.comp f - p.comp g).natDegree ≤ 2 ^ k * p.natDegree - 2 * (2 ^ k - b) at hu
      change (p - q).natDegree + 2 * (2 ^ k - b) ≤ p.natDegree
      rw [Nat.mul_comm p.natDegree (2 ^ k)] at hprod
      omega

private theorem comp_add_of_power_support {u : (ZMod 2)[X]}
    (hu : ∀ i ∈ u.support, ∃ e : ℕ, i = 2 ^ e) (v w : (ZMod 2)[X]) :
    u.comp (v + w) = u.comp v + u.comp w := by
  rw [binary_comp_expansion u (v + w), binary_comp_expansion u v,
    binary_comp_expansion u w, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨e, rfl⟩ := hu i hi
  exact add_pow_char_pow (p := 2) _ _ _

private theorem power_comp_comm {u v : (ZMod 2)[X]}
    (hu : ∀ i ∈ u.support, ∃ e : ℕ, i = 2 ^ e)
    (hv : ∀ i ∈ v.support, ∃ e : ℕ, i = 2 ^ e) : u.comp v = v.comp u := by
  have hexp (p : (ZMod 2)[X]) : p = ∑ i ∈ p.support, X ^ i := by
    simpa only [comp_X] using binary_comp_expansion p X
  have power_expand (p : (ZMod 2)[X]) (j : ℕ) (hj : ∃ e : ℕ, j = 2 ^ e) :
      p ^ j = ∑ i ∈ p.support, X ^ (i * j) := by
    obtain ⟨e, rfl⟩ := hj
    conv_lhs => lhs; rw [hexp p]
    rw [sum_pow_char_pow (p := 2)]
    simp_rw [← pow_mul]
  rw [binary_comp_expansion u v, binary_comp_expansion v u]
  calc
    _ = ∑ i ∈ u.support, ∑ j ∈ v.support, X ^ (j * i) := by
      exact Finset.sum_congr rfl (fun i hi => power_expand v i (hu i hi))
    _ = ∑ j ∈ v.support, ∑ i ∈ u.support, X ^ (i * j) := by
      rw [Finset.sum_comm]
      simp_rw [Nat.mul_comm]
    _ = _ := (Finset.sum_congr rfl (fun j hj => power_expand u j (hv j hj))).symm

private theorem affine_power_collision {f g : (ZMod 2)[X]}
    (hf : ∀ i ∈ f.support, 0 < i → ∃ e : ℕ, i = 2 ^ e)
    (hg : ∀ i ∈ g.support, 0 < i → ∃ e : ℕ, i = 2 ^ e)
    (he : f.comp f = g.comp g) : (f - g).natDegree = 0 := by
  let u := f - C (f.coeff 0)
  let v := g - C (g.coeff 0)
  have hun (p : (ZMod 2)[X]) (hp : ∀ i ∈ p.support, 0 < i → ∃ e : ℕ, i = 2 ^ e) :
      ∀ i ∈ (p - C (p.coeff 0)).support, ∃ e : ℕ, i = 2 ^ e := by
    intro i hi
    have hi0 : i ≠ 0 := by
      rintro rfl
      exact (mem_support_iff.mp hi) (by simp)
    have hmem : i ∈ p.support := by
      simpa [mem_support_iff, coeff_C, hi0] using hi
    exact hp i hmem (Nat.pos_of_ne_zero hi0)
  have hu : ∀ i ∈ u.support, ∃ e : ℕ, i = 2 ^ e := hun f hf
  have hv : ∀ i ∈ v.support, ∃ e : ℕ, i = 2 ^ e := hun g hg
  have hjoined (p q : (ZMod 2)[X]) (c : ZMod 2) (hp : p = q + C c)
      (hq : ∀ i ∈ q.support, ∃ e : ℕ, i = 2 ^ e) :
      p.comp p = q.comp q + C (q.eval c + c) := by
    calc
      _ = (q + C c).comp (q + C c) := congrArg (fun r : (ZMod 2)[X] => r.comp r) hp
      _ = _ := by
        rw [add_comp, C_comp, comp_add_of_power_support hq, comp_C, map_add]
        ring
  have huf : f = u + C (f.coeff 0) := by dsimp [u]; ring
  have hvg : g = v + C (g.coeff 0) := by dsimp [v]; ring
  have he' := he
  rw [hjoined f u _ huf hu, hjoined g v _ hvg hv] at he'
  let leftConstant := u.eval (f.coeff 0) + f.coeff 0
  let rightConstant := v.eval (g.coeff 0) + g.coeff 0
  have hcomp : u.comp u - v.comp v = C (rightConstant - leftConstant) := by
    rw [map_sub]
    change u.comp u - v.comp v = C rightConstant - C leftConstant
    linear_combination he'
  let d := u - v
  have hd : ∀ i ∈ d.support, ∃ e : ℕ, i = 2 ^ e := by
    intro i hi
    by_cases hu' : i ∈ u.support
    · exact hu i hu'
    · apply hv i
      by_contra h
      exact (mem_support_iff.mp hi) (by simp [d, notMem_support_iff.mp hu', notMem_support_iff.mp h])
  have hsub : d.comp (u - v) = d.comp u - d.comp v := by
    rw [binary_comp_expansion d (u - v), binary_comp_expansion d u,
      binary_comp_expansion d v, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨e, rfl⟩ := hd i hi
    exact sub_pow_char_pow u v e
  have hdcomp : d.comp d = C (rightConstant - leftConstant) := by
    calc
      d.comp d = d.comp u - d.comp v := hsub
      _ = u.comp u - v.comp v := by
        have hdu : d.comp u = u.comp u - v.comp u := sub_comp
        have hdv : d.comp v = u.comp v - v.comp v := sub_comp
        rw [hdu, hdv, ← power_comp_comm hu hv]
        have hcross : u.comp v + u.comp v = 0 := CharTwo.add_self_eq_zero _
        have hself : v.comp v + v.comp v = 0 := CharTwo.add_self_eq_zero _
        linear_combination -hcross + hself
      _ = _ := hcomp
  have hzero := congrArg natDegree hdcomp
  rw [natDegree_comp, natDegree_C] at hzero
  have hdz : d.natDegree = 0 := (Nat.mul_eq_zero.mp hzero).elim id id
  have hsum : f - g = d + C (f.coeff 0 - g.coeff 0) := by
    rw [map_sub]
    dsimp [d, u, v]
    ring
  rw [hsum]
  exact Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by simp [hdz]))

private theorem small_support_of_derivative_one {p : (ZMod 2)[X]} {b : ℕ}
    (hb : b ≤ 4) (hp : p.derivative = 1)
    (hsp : ∀ i ∈ p.support, 0 < i → (∀ s : ℕ, i ≠ 2 ^ s) → 2 * i < 3 * b) :
    ∀ j ∈ p.support, 0 < j → ∃ e : ℕ, j = 2 ^ e := by
  intro j hj hjp
  by_contra! hn
  have hbound := hsp j hj hjp hn
  have hj1 : 1 < j := by
    by_contra! ht
    exact hn 0 (by simp; omega)
  have hje : Even j := by
    rcases Nat.even_or_odd j with h | ⟨r, hr⟩
    · exact h
    · exfalso
      have hjCast : (j : ZMod 2) = 1 := by
        have hj' : j = r + r + 1 := by omega
        rw [hj', Nat.cast_add, Nat.cast_add, CharTwo.add_self_eq_zero, zero_add, Nat.cast_one]
      have hcoeff := congrArg (fun p : (ZMod 2)[X] => p.coeff (j - 1)) hp
      change p.derivative.coeff (j - 1) = (1 : (ZMod 2)[X]).coeff (j - 1) at hcoeff
      rw [coeff_derivative, ← Nat.cast_add_one, show j - 1 + 1 = j by omega,
        hjCast, mul_one, coeff_one, if_neg (by omega)] at hcoeff
      exact (mem_support_iff.mp hj) hcoeff
  obtain ⟨m, hm⟩ := hje
  have hjCases : j = 2 ∨ j = 4 := by omega
  rcases hjCases with rfl | rfl
  · exact hn 1 (by decide)
  · exact hn 2 (by decide)

def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ f g : (ZMod 2)[X],
    IsMonicOfDegree f (2 ^ k) → IsMonicOfDegree g (2 ^ k) →
    ∀ b : ℕ, (f - g).natDegree = b → 6 ≤ b → b < 2 ^ k → Even b →
    (∀ p : (ZMod 2)[X], p = f ∨ p = g → ∀ j ∈ p.support, 0 < j →
      (Odd j → j ≤ b) ∧ ((∀ s : ℕ, j ≠ 2 ^ s) → 2 * j < 3 * b)) →
    f.derivative = 1 → g.derivative = 1 → f.comp f ≠ g.comp g

def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ f g : (ZMod 2)[X],
    IsMonicOfDegree f (2 ^ k) → IsMonicOfDegree g (2 ^ k) →
    ∀ b : ℕ, (f - g).natDegree = b → b < 2 ^ k → Even b → 2 * 2 ^ k < 3 * b →
    (∀ p : (ZMod 2)[X], p = f ∨ p = g → ∀ j ∈ p.support, 0 < j →
      (Odd j → j ≤ b) ∧ ((∀ s : ℕ, j ≠ 2 ^ s) → 2 * j < 3 * b)) →
    f.derivative ≠ 0 → f.derivative ≠ g.derivative →
    (f.derivative - g.derivative).natDegree + 2 * (2 ^ k - b) ≤ f.derivative.natDegree →
    f.comp f ≠ g.comp g

theorem main : H1 → H2 → OMA.R_oeis_a350520_R1.H2 := by
  intro hlinear hnonlinear k hk f g hfm hfn hgm hgn hd0 hcomp
  by_contra hd
  let b := (f - g).natDegree
  have hb : 0 < b := Nat.pos_of_ne_zero hd
  have hf : IsMonicOfDegree f (2 ^ k) := ⟨hfn, hfm⟩
  have hg : IsMonicOfDegree g (2 ^ k) := ⟨hgn, hgm⟩
  have hbn : b < 2 ^ k := hf.natDegree_sub_lt (by positivity) hg
  have hbe := collision_degree_even hf hg rfl hb hbn hd0 hcomp
  have hgb : (g - f).natDegree = b := by rw [← natDegree_neg (g - f), neg_sub]
  have hsparse {u v : (ZMod 2)[X]} (hu : IsMonicOfDegree u (2 ^ k))
      (hv : IsMonicOfDegree v (2 ^ k)) (huv : (u - v).natDegree = b)
      (hc : u.comp u = v.comp v) : ∀ j ∈ u.support, 0 < j →
      (Odd j → j ≤ b) ∧ ((∀ s : ℕ, j ≠ 2 ^ s) → 2 * j < 3 * b) :=
    fun _ hj hp => collision_support hb hbn hv.1 huv hc
      (fun _ hi => power_difference_degree hu hv huv hb hbn hi) hp hj
  have hboth (p : (ZMod 2)[X]) (hp : p = f ∨ p = g) : ∀ j ∈ p.support, 0 < j →
      (Odd j → j ≤ b) ∧ ((∀ s : ℕ, j ≠ 2 ^ s) → 2 * j < 3 * b) := by
    rcases hp with rfl | rfl
    · exact hsparse hf hg rfl hcomp
    · exact hsparse hg hf hgb hcomp.symm
  rcases collision_derivative_gap hf hg rfl hb hbn hd0 hcomp with h | h
  · by_cases hsmall : b ≤ 4
    · apply hd
      exact affine_power_collision
        (small_support_of_derivative_one hsmall h.1 (fun i hi hip => (hboth f (Or.inl rfl) i hi hip).2))
        (small_support_of_derivative_one hsmall h.2 (fun i hi hip => (hboth g (Or.inr rfl) i hi hip).2))
        hcomp
    · have hsix : 6 ≤ b := by obtain ⟨j, hj⟩ := hbe; omega
      exact hlinear k hk f g hf hg b rfl hsix hbn hbe hboth h.1 h.2 hcomp
  · have hsmall := deriv_bounded hb f (fun j hj ho =>
      (hboth f (Or.inl rfl) j hj (by obtain ⟨r, hr⟩ := ho; omega)).1 ho)
    have hlarge : 2 * (2 : ℕ) ^ k < 3 * b := by have := h.2; omega
    exact hnonlinear k hk f g hf hg b rfl hbn hbe hlarge hboth hd0 h.1 h.2 hcomp

end OMA.R_oeis_a350520_R1_H2_R2
