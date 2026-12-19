import OMAReductions.R_OeisA229969_conjecture_3b_R2

/-!
# From a sifted Goldbach pair to a prime product

For 3 ∣ n, count (x,y) with z = n-x-y ≥ y ≥ 1, x in {1,2,3},
both 2y+1 and 2z+1 prime and R = 2xyz+1 satisfying minFac(R)^3 > R.
H1 asks for one such pair. H2 bounds the number of solutions to a
different equation, x*d^2 + 2ab = x*(n-x)^2 + 2, with primes a ≤ b < a^2.
The bound is non-strict and holds automatically when both counts vanish.

An unsuccessful sifted pair determines an ordered pair of prime factors
of R and the gap d = z-y. Keeping x,a,b suffices to recover d and y.
The factor 4/5 is a proposed uniform bound, not a proved estimate.
For comparison the stronger factor 1/2 fails at n = 24 and n = 213.
-/

-- Reduction OeisA229969.conjecture_3b.R2.H1.R1 of step OeisA229969.conjecture_3b.R2.H1
-- Credit: @osvo

namespace OMA.R_OeisA229969_conjecture_3b_R2_H1_R1

open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/02a73d7f39becd072b99d0760a93936aa1ed826b/reductions/oeis-a219864.R1.H2.R1.lean#L20-L40 (via LTS Wiki)
private theorem semiprime_of_rough_composite {m : ℕ} (hm : 1 < m) (hc : ¬m.Prime)
    (hrough : m < m.minFac ^ 3) :
    ∃ s : ℕ, s.Prime ∧ m.minFac ≤ s ∧ m = m.minFac * s := by
  let s := m / m.minFac
  have hfac : m = m.minFac * s := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  have hrs : m.minFac ≤ s := Nat.minFac_le_div (by omega) hc
  have hrp : m.minFac.Prime := Nat.minFac_prime (by omega)
  refine ⟨s, ?_, hrs, hfac⟩
  by_contra hsp
  have hs2 := hrp.two_le.trans hrs
  have hsd : s ∣ m := ⟨m.minFac, by simpa [Nat.mul_comm] using hfac⟩
  have hsmall : m.minFac ≤ s.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show s ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd s).trans hsd)
  have hsq : m.minFac ^ 2 ≤ s :=
    (Nat.pow_le_pow_left hsmall 2).trans (Nat.minFac_sq_le_self (by omega) hsp)
  have hcube : m.minFac ^ 3 ≤ m := calc
    m.minFac ^ 3 = m.minFac * m.minFac ^ 2 := by rw [pow_succ']
    _ ≤ m.minFac * s := Nat.mul_le_mul_left _ hsq
    _ = m := hfac.symm
  exact (not_le_of_gt hrough) hcube

private theorem defect_factors {m : ℕ} (hm : 1 < m) (hc : ¬m.Prime)
    (hrough : m < m.minFac ^ 3) :
    m.minFac.Prime ∧ (m / m.minFac).Prime ∧ m.minFac ≤ m / m.minFac ∧
      m / m.minFac < m.minFac ^ 2 := by
  obtain ⟨s, hs, hle, he⟩ := semiprime_of_rough_composite hm hc hrough
  have ha : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hdiv : m / m.minFac = s :=
    Nat.mul_left_cancel ha.pos ((Nat.mul_div_cancel' (Nat.minFac_dvd m)).trans he)
  rw [hdiv]
  refine ⟨ha, hs, hle, Nat.lt_of_mul_lt_mul_left (a := m.minFac) ?_⟩
  rw [← he, ← pow_succ']
  exact hrough

private theorem gap_identity {n x y z : ℕ} (hs : x+y+z = n) (hl : y ≤ z) :
    x*(z-y)^2 + 2*(2*x*y*z+1) = x*(n-x)^2+2 := by
  rw [show n-x = y+z by omega]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [Nat.add_sub_cancel_left]
  ring

private theorem same_gap {n x y z u v : ℕ} (hx : 0 < x) (hs : x+y+z=n)
    (ht : x+u+v=n) (hz : y ≤ z) (hv : u ≤ v)
    (he : 2*x*y*z+1 = 2*x*u*v+1) : y = u := by
  have h := gap_identity hs hz
  rw [he, ← gap_identity ht hv] at h
  have hh := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp
    (Nat.mul_left_cancel hx (Nat.add_right_cancel h))
  omega

private theorem small_prime {x : ℕ} (hx : x ∈ ({1,2,3} : Finset ℕ)) :
    0 < x ∧ x ≤ 3 ∧ (2*x+1).Prime := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> norm_num

/-- Rough product along a prime pair of sum 2(n-x+1). -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → 3 ∣ n →
    ∃ x y z : ℕ, x ∈ ({1,2,3} : Finset ℕ) ∧ 0 < y ∧ y ≤ z ∧ x+y+z = n ∧
      (2*y+1).Prime ∧ (2*z+1).Prime ∧ 2*x*y*z+1 < (2*x*y*z+1).minFac ^ 3

/-- Upper bound for prime pairs in a quadratic equation, including a = b.
The auxiliary gap is existential, so different gap witnesses are never counted twice. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → 3 ∣ n →
    let S := (({1,2,3} : Finset ℕ) ×ˢ Icc 1 n).filter fun w =>
      let x := w.1
      let y := w.2
      let z := n-x-y
      y ≤ z ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ 2*x*y*z+1 < (2*x*y*z+1).minFac ^ 3
    let J := Icc 2 (6*n*n+1)
    let T := (({1,2,3} : Finset ℕ) ×ˢ (J ×ˢ J)).filter fun t =>
      let x := t.1
      let a := t.2.1
      let b := t.2.2
      a.Prime ∧ b.Prime ∧ a ≤ b ∧ b < a^2 ∧
        ∃ d ∈ Icc 0 n, d+2 ≤ n-x ∧ (n-x-d+1).Prime ∧ (n-x+d+1).Prime ∧
          x*d^2 + 2*a*b = x*(n-x)^2 + 2
    5 * T.card ≤ 4 * S.card

theorem main : H1 → H2 → OMA.R_OeisA229969_conjecture_3b_R2.H1 := by
  intro h1 h2 n hn h3
  let S := (({1,2,3} : Finset ℕ) ×ˢ Icc 1 n).filter fun w =>
    let x := w.1
    let y := w.2
    let z := n-x-y
    y ≤ z ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ 2*x*y*z+1 < (2*x*y*z+1).minFac ^ 3
  let J := Icc 2 (6*n*n+1)
  let T := (({1,2,3} : Finset ℕ) ×ˢ (J ×ˢ J)).filter fun t =>
    let x := t.1
    let a := t.2.1
    let b := t.2.2
    a.Prime ∧ b.Prime ∧ a ≤ b ∧ b < a^2 ∧
      ∃ d ∈ Icc 0 n, d+2 ≤ n-x ∧ (n-x-d+1).Prime ∧ (n-x+d+1).Prime ∧
        x*d^2 + 2*a*b = x*(n-x)^2 + 2
  have hcount : 5 * T.card ≤ 4 * S.card := h2 n hn h3
  have hpos : 0 < S.card := by
    obtain ⟨x,y,z,hx,hy,hl,hs,py,pz,hr⟩ := h1 n hn h3
    refine Finset.card_pos.mpr ⟨(x,y), ?_⟩
    simp only [S, mem_filter, mem_product, mem_Icc]
    rw [show n-x-y = z by omega]
    exact ⟨⟨hx,hy,by omega⟩,hl,py,pz,hr⟩
  let R : ℕ × ℕ → ℕ := fun w => 2*w.1*w.2*(n-w.1-w.2)+1
  let F : ℕ × ℕ → ℕ × ℕ × ℕ :=
    fun w => (w.1, (R w).minFac, R w / (R w).minFac)
  have hinj : (S.filter fun w => ¬ (R w).Prime).card ≤ T.card := by
    refine Finset.card_le_card_of_injOn F ?_ ?_
    · rintro ⟨x,y⟩ hw
      obtain ⟨hw,hc⟩ := Finset.mem_filter.mp hw
      simp only [S, mem_filter, mem_product, mem_Icc] at hw
      obtain ⟨⟨hx,hy,hy'⟩,hl,py,pz,hr⟩ := hw
      let z := n-x-y
      have hs : x+y+z = n := by unfold z; omega
      have hz : 0 < z := by unfold z; omega
      obtain ⟨hx0,hx3,_⟩ := small_prime hx
      let m := 2*x*y*z+1
      have hm : 1 < m := by
        unfold m
        have : 0 < 2*x*y*z := by positivity
        omega
      have hmax : m ≤ 6*n*n+1 := by
        exact Nat.add_le_add_right (Nat.mul_le_mul
          (Nat.mul_le_mul (show 2*x ≤ 6 by omega) hy') (show z ≤ n by omega)) 1
      obtain ⟨ha,hb,hle,hlt⟩ := defect_factors hm hc hr
      have ha' := (Nat.minFac_le (show 0 < m by omega)).trans hmax
      have hb' := (Nat.div_le_self m m.minFac).trans hmax
      change (x, m.minFac, m / m.minFac) ∈ T
      simp only [T, J, mem_filter, mem_product, mem_Icc]
      refine ⟨⟨hx, ⟨ha.two_le,ha'⟩, hb.two_le,hb'⟩, ha,hb,hle,hlt,
        z-y, ⟨Nat.zero_le _,by omega⟩, by omega, ?_, ?_, ?_⟩
      · rw [show n-x-(z-y)+1 = 2*y+1 by omega]
        exact py
      · rw [show n-x+(z-y)+1 = 2*z+1 by omega]
        exact pz
      · rw [mul_assoc 2, Nat.mul_div_cancel' (Nat.minFac_dvd m)]
        exact gap_identity hs hl
    · rintro ⟨x,y⟩ hw ⟨u,v⟩ hw' he
      replace hw := (Finset.mem_filter.mp hw).1
      replace hw' := (Finset.mem_filter.mp hw').1
      simp only [S, mem_filter, mem_product, mem_Icc] at hw hw'
      simp only [F, Prod.mk.injEq] at he
      obtain ⟨rfl,ha,hb⟩ := he
      have eq : R (x,y) = R (x,v) := calc
        _ = (R (x,y)).minFac * (R (x,y) / (R (x,y)).minFac) :=
          (Nat.mul_div_cancel' (Nat.minFac_dvd _)).symm
        _ = (R (x,v)).minFac * (R (x,v) / (R (x,v)).minFac) := congrArg₂ (· * ·) ha hb
        _ = _ := Nat.mul_div_cancel' (Nat.minFac_dvd _)
      have hxy := hw.2.1
      have hxv := hw'.2.1
      have hy := hw.1.2.1
      have hv := hw'.1.2.1
      have ey := same_gap (n := n) (x := x) (y := y) (z := n-x-y)
        (u := v) (v := n-x-v) (small_prime hw.1.1).1 (by omega) (by omega) hxy hxv eq
      exact Prod.ext rfl ey
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun w => (R w).Prime)
  have hmass : S.card ≤ 5 * (S.filter fun w => (R w).Prime).card := by omega
  have hgood : 0 < (S.filter fun w => (R w).Prime).card := by omega
  obtain ⟨⟨x,y⟩,hw⟩ := Finset.card_pos.mp hgood
  obtain ⟨hw,hr⟩ := mem_filter.mp hw
  simp only [S, mem_filter, mem_product, mem_Icc] at hw
  obtain ⟨⟨hx,hy,_⟩,hl,py,pz,_⟩ := hw
  obtain ⟨hx0,_,px⟩ := small_prime hx
  exact ⟨x, y, n-x-y, hx0, hy, by omega, by omega, hx, px, py, pz, hr⟩

end OMA.R_OeisA229969_conjecture_3b_R2_H1_R1

