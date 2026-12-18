import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H2_R1

-- Credit: @damred

/-!
# The unramified quartic for signature (3,4,3)

Apply difference-of-squares factorization twice to 4v⁴ = u⁸ + 3t². The
coprime factors in each step are a square and three times a square. This
gives r⁴ − u⁴ = 2(r² − v)², where r and u are odd and coprime. Taking
their half-sum and half-difference reduces to Fermat's right triangle
theorem. No machinery for Eisenstein integers is required.
-/

namespace UnramifiedQuartic

lemma square_factor {a b c : ℤ} (ha : 0 ≤ a) (h : IsCoprime a b) (he : a*b = c^2) :
    ∃ r : ℤ, a = r^2 := by
  obtain ⟨r,hr|hr⟩ := Int.sq_of_isCoprime h he
  · exact ⟨r,hr⟩
  exact ⟨r,by nlinarith [sq_nonneg r]⟩

lemma no_twice_square {r u z : ℤ} (hu : 0 < u) (hr : 0 ≤ r) (hc : IsCoprime r u)
    (or₁ : r % 2 = 1) (ou : u % 2 = 1) (hz : z ≠ 0)
    (he : r^4 - u^4 = 2*z^2) : False := by
  have hur : u < r := by
    by_contra! hn
    nlinarith [pow_le_pow_left₀ hr hn 4, sq_pos_of_ne_zero hz]
  let p := (r+u)/2
  let q := (r-u)/2
  have hp : 0 < p := by unfold p; omega
  have hq : 0 < q := by unfold q; omega
  have hr' : r = p+q := by unfold p q; omega
  have hu' : u = p-q := by unfold p q; omega
  have hpq : IsCoprime p q := by
    obtain ⟨x,y,hxy⟩ := hc
    refine ⟨x+y,x-y,?_⟩
    rw [hr',hu'] at hxy
    linear_combination hxy
  have hprod : z^2 = 4*(p*q*(p^2+q^2)) := by
    rw [hr',hu'] at he
    nlinarith
  have h₂ : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  obtain ⟨w,hw⟩ := h₂.dvd_of_dvd_pow (show 2 ∣ z^2 by omega)
  have e : p*q*(p^2+q^2) = w^2 := by rw [hw] at hprod; nlinarith
  have hsum := Int.isCoprime_of_sq_sum' hpq
  obtain ⟨c,hc⟩ := square_factor (by positivity) hsum ((mul_comm ..).trans e)
  obtain ⟨a,ha⟩ := square_factor hp.le (hpq.mul_right hsum.of_mul_right_left.symm)
    ((mul_assoc ..).symm.trans e)
  obtain ⟨b,hb⟩ := square_factor hq.le (hpq.symm.mul_right hsum.of_mul_right_right.symm)
    ((mul_left_comm ..).trans ((mul_assoc ..).symm.trans e))
  apply not_fermat_42 (c:=c) (show a ≠ 0 by intro h; rw [h] at ha; nlinarith)
    (show b ≠ 0 by intro h; rw [h] at hb; nlinarith)
  rw [ha,hb] at hc
  linear_combination hc

lemma odd_two {a : ℤ} (ha : a % 2 = 1) : IsCoprime a 2 := by
  exact ⟨1,-(a/2),by omega⟩

lemma coprime_halves {a v : ℤ} (ha : a % 2 = 1) (hc : IsCoprime a v) :
    IsCoprime (2*v-a) (2*v+a) := by
  have ht : IsCoprime (2*v+a) 2 := odd_two (by omega)
  have hv : IsCoprime (2*v+a) v := hc.mul_add_right_left 2
  obtain ⟨x,y,hxy⟩ := (ht.mul_right ht).mul_right hv
  exact ⟨y,x+y,by linear_combination hxy⟩

lemma split_three {p q t : ℤ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hc : IsCoprime p q)
    (he : p*q = 3*t^2) (h3 : 3 ∣ q) :
    ∃ a b : ℤ, p = a^2 ∧ q = 3*b^2 := by
  obtain ⟨m,rfl⟩ := h3
  have hm := hc.of_mul_right_right
  have e : p*m = t^2 := by linarith
  obtain ⟨a,ha⟩ := square_factor hp hm e
  obtain ⟨b,hb⟩ := square_factor (show 0 ≤ m by omega) hm.symm ((mul_comm ..).trans e)
  exact ⟨a,b,ha,by rw [hb]⟩

lemma second_split {a b v : ℤ} (hv : 0 < v) (ha : a % 2 = 1)
    (hc : IsCoprime a v) (he : 4*v^2 = a^2 + 3*b^2) :
    ∃ r : ℤ, 0 ≤ r ∧ (r^2-2*v)^2 = a^2 := by
  have hp : 0 ≤ 2*v-a := by nlinarith [sq_nonneg b]
  have hq : 0 ≤ 2*v+a := by nlinarith [sq_nonneg b]
  have e : (2*v-a)*(2*v+a) = 3*b^2 := by nlinarith
  have cp := coprime_halves ha hc
  have h3 : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  rcases h3.dvd_or_dvd (show 3 ∣ (2*v-a)*(2*v+a) from ⟨_,e⟩) with h | h
  · obtain ⟨r,_,hr,_⟩ := split_three hq hp cp.symm ((mul_comm ..).trans e) h
    exact ⟨|r|, abs_nonneg _, by rw [sq_abs,← hr]; ring⟩
  · obtain ⟨r,_,hr,_⟩ := split_three hp hq cp e h
    exact ⟨|r|, abs_nonneg _, by rw [sq_abs,← hr]; ring⟩

lemma square_mod_two (a : ℤ) : a^2 % 2 = a % 2 := by
  have : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rw [sq, Int.mul_emod]; rcases this with h | h <;> rw [h] <;> decide

lemma square_mod_three {a : ℤ} (h : ¬ 3 ∣ a) : a^2 % 3 = 1 := by
  have : a % 3 = 1 ∨ a % 3 = 2 := by omega
  rw [sq, Int.mul_emod]; rcases this with h | h <;> rw [h] <;> decide

lemma unramified {u v t : ℤ} (hu : 0 < u) (hv : 0 < v) (huo : u%2 = 1)
    (hu3 : ¬ 3 ∣ u) (hv3 : ¬ 3 ∣ v) (hc : IsCoprime u v)
    (ht : u^4 < t) (he : 4*v^4 = u^8 + 3*t^2) : False := by
  have h4 : (u^2)^2 = u^4 := by ring
  have ho : u^4 % 2 = 1 := by rw [← h4,square_mod_two,square_mod_two,huo]
  have h3 : 3 ∣ 2*v^2 + u^4 := by
    have hu' : ¬ 3 ∣ u^2 := by have := square_mod_three hu3; omega
    have h₁ := square_mod_three hu'
    have h₂ := square_mod_three hv3
    rw [h4] at h₁
    omega
  have hp : 0 ≤ 2*v^2-u^4 := by nlinarith [sq_nonneg t,sq_nonneg v,sq_nonneg (u^2)]
  have hq : 0 ≤ 2*v^2+u^4 := by positivity
  have e : (2*v^2-u^4)*(2*v^2+u^4) = 3*t^2 := by nlinarith
  obtain ⟨a,b,ha,hb⟩ := split_three hp hq (coprime_halves ho hc.pow) e h3
  have oa : a%2 = 1 := by have := square_mod_two a; omega
  have cav : IsCoprime a v := by
    have H := (show IsCoprime (u^4) v from hc.pow_left).neg_left.mul_add_right_left (2*v)
    have : IsCoprime (a*a) v := by
      rw [← sq,← ha,sub_eq_add_neg,sq v,← mul_assoc]
      exact H
    exact this.of_mul_left_left
  obtain ⟨r,hr,hra⟩ := second_split hv oa cav (b:=b) (by linarith)
  have hor : r%2 = 1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hra with h | h <;>
      have := square_mod_two r <;> omega
  have cru : IsCoprime r u := by
    have H : IsCoprime (2*v^2) u := (odd_two huo).symm.mul_left hc.symm.pow_left
    apply (H.add_mul_right_left (u^3)).of_isCoprime_of_dvd_left
    exact ⟨r*(4*v-r^2),by nlinarith⟩
  have hn : r^2 - v ≠ 0 := by
    intro h
    have hru : u^4 = v^2 := by rw [sub_eq_zero.mp h] at hra; nlinarith
    rw [show u^8 = v^4 by rw [show u^8 = (u^4)^2 by ring,hru]; ring] at he
    rw [hru] at ht
    nlinarith [sq_nonneg v]
  exact no_twice_square hu hr cru hor huo hn (by nlinarith)

end UnramifiedQuartic

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H2_R1.H1 := by
  intro u v t hu hv _ ht huo _ _ hu3 hv3 hc _ _ _ he
  have hi : IsCoprime (u:ℤ) (v:ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using hc)
  exact UnramifiedQuartic.unramified (t:=(t:ℤ)) (by exact_mod_cast hu)
    (by exact_mod_cast hv) (by exact_mod_cast Nat.odd_iff.mp huo)
    (by exact_mod_cast hu3) (by exact_mod_cast hv3) hi
    (by exact_mod_cast ht) (by exact_mod_cast he)

