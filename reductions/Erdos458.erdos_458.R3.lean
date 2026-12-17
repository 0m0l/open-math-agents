import FormalConjectures.ErdosProblems.«458»

-- Reduction Erdos458.erdos_458.R3 of Erdős Problem 458
-- Credit: @528494996-hash
/- Related: the two-power estimate in reductions/Erdos458.erdos_458.R1.lean.
   Here the lcm divisibility argument works entirely over the naturals.
   No hypothesis on logarithms or on small endpoints is needed.
   A counterexample forces two prime squares or at least three prime powers
   with product of their bases at least the left endpoint. -/
namespace OMA.R_Erdos458_erdos_458_R3
open Finset Erdos458

/-- At most one prime square strictly inside each consecutive prime gap. -/
def H1 : Prop := ∀ k r s : ℕ, r.Prime → s.Prime →
  r^2 ∈ Ioo (Nat.nth Nat.Prime k) (Nat.nth Nat.Prime (k+1)) →
  s^2 ∈ Ioo (Nat.nth Nat.Prime k) (Nat.nth Nat.Prime (k+1)) → r=s

/-- Only gaps with at least three prime powers require a product estimate. -/
def H2 : Prop := ∀ k : ℕ,
  let S := (Ioo (Nat.nth Nat.Prime k) (Nat.nth Nat.Prime (k+1))).filter IsPrimePow
  3 ≤ S.card → (∏ n ∈ S, Nat.minFac n) < Nat.nth Nat.Prime k

private theorem posL (a : ℕ) : 0 < lcm_upto a := by
  apply Nat.pos_of_ne_zero
  intro hz
  obtain ⟨x,hx,h⟩ := (Finset.lcm_eq_zero_iff (s:=Icc 1 a) (f:=id)).mp hz
  have := (mem_Icc.mp hx).1
  change x = 0 at h
  omega

private theorem support (a b : ℕ) (_ha : 2 ≤ a) (hb2 : b ≤ 2*a) :
    lcm_upto (b-1) ∣ (∏ n ∈ (Ioo a b).filter IsPrimePow, Nat.minFac n) * lcm_upto a := by
  let S := (Ioo a b).filter IsPrimePow
  let D := ∏ n ∈ S, Nat.minFac n
  have aux : ∀ x : ℕ, 0 < x → x < b → x ∣ D * lcm_upto a := by
    intro x
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro hx hb
      by_cases h : x ≤ a
      · exact dvd_mul_of_dvd_right (Finset.dvd_lcm (f:=id) (mem_Icc.mpr ⟨hx,h⟩)) _
      by_cases hpp : IsPrimePow x
      · have hm := Nat.minFac_prime (by omega : x ≠ 1)
        have hdiv : x.minFac ∣ D := dvd_prod_of_mem Nat.minFac
          (show x ∈ S from mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,hb⟩,hpp⟩)
        by_cases hle : x/x.minFac ≤ a
        · have hh : x/x.minFac ∣ lcm_upto a := Finset.dvd_lcm (f:=id)
            (mem_Icc.mpr ⟨Nat.div_pos (Nat.minFac_le hx) hm.pos,hle⟩)
          have hd := mul_dvd_mul hdiv hh
          rwa [Nat.mul_div_cancel' (Nat.minFac_dvd x)] at hd
        · have ht := Nat.mul_le_mul_right (x/x.minFac) hm.two_le
          rw [Nat.mul_div_cancel' (Nat.minFac_dvd x)] at ht
          omega
      · apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
        intro r j hr hd
        by_cases hj : j=0
        · simp [hj]
        have hle := Nat.le_of_dvd hx hd
        have hne : r^j ≠ x := fun he => hpp ((isPrimePow_nat_iff _).mpr ⟨r,j,hr,by omega,he⟩)
        exact ih _ (by omega) (pow_pos hr.pos j) (by omega)
  apply Finset.lcm_dvd
  intro x h
  obtain ⟨lo,hi⟩ := mem_Icc.mp h
  exact aux x lo (by omega)

private theorem classifyPow {a b n : ℕ} (ha : 2 ≤ a)
    (gap : ∀ t : ℕ, t.Prime → t < b → t ≤ a)
    (h : n ∈ (Ioo a b).filter IsPrimePow) :
    n.minFac.Prime ∧ n.minFac^2 ≤ n ∧ (n.minFac^2 = n ∨ n.minFac^3 ≤ n) := by
  obtain ⟨hmem,hpow⟩ := mem_filter.mp h
  obtain ⟨lo,hi⟩ := mem_Ioo.mp hmem
  have hn := Nat.minFac_prime (by omega : n ≠ 1)
  have np : ¬ n.Prime := fun he => (not_le_of_gt lo) (gap n he hi)
  refine ⟨hn,Nat.minFac_sq_le_self (by omega) np,?_⟩
  obtain ⟨r,j,hr,hj,eq⟩ := (isPrimePow_nat_iff n).mp hpow
  have hd : n.minFac ∣ r^j := by rw [eq]; exact Nat.minFac_dvd n
  have he := (Nat.dvd_prime hr).mp (hn.dvd_of_dvd_pow hd)
  have me : n.minFac = r := by have := hn.two_le; omega
  have hne : j ≠ 1 := by
    intro hj'
    rw [hj',pow_one] at eq
    exact np (eq ▸ hr)
  rw [me]
  rcases eq_or_ne j 2 with h2|h2
  · left; rwa [h2] at eq
  · right; exact (Nat.pow_le_pow_right hr.pos (by omega : 3 ≤ j)).trans eq.le

private theorem pairBound {a x y : ℕ} (ha : 32 ≤ a)
    (hx : x^2 < 2*a) (hy : y^3 < 2*a) : x*y < a := by
  have ht := Nat.mul_lt_mul_of_lt_of_lt (Nat.pow_lt_pow_left hx (by decide : 3 ≠ 0))
    (Nat.pow_lt_pow_left hy (by decide : 2 ≠ 0))
  rw [← pow_mul, ← pow_mul, show 2*3 = 6 by decide, ← mul_pow,
    ← pow_add] at ht
  have hb : (2*a)^(3+2) ≤ a^6 := by
    rw [mul_pow,show 3+2 = 5 by decide,show a^6 = a^5*a from pow_succ a 5, mul_comm (a^5)]
    exact Nat.mul_le_mul_right _ ha
  exact lt_of_not_ge fun h => (not_le_of_gt (ht.trans_le hb)) (Nat.pow_le_pow_left h 6)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem small (k : ℕ) (h : Nat.nth Nat.Prime k < 32) :
    lcm_upto (Nat.nth Nat.Prime (k+1)-1) < Nat.nth Nat.Prime k * lcm_upto (Nat.nth Nat.Prime k) := by
  have e0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_count (by decide : Nat.Prime 2)
  have e1 : Nat.nth Nat.Prime 1 = 3 := Nat.nth_count (by decide : Nat.Prime 3)
  have e2 : Nat.nth Nat.Prime 2 = 5 := Nat.nth_count (by decide : Nat.Prime 5)
  have e3 : Nat.nth Nat.Prime 3 = 7 := Nat.nth_count (by decide : Nat.Prime 7)
  have e4 : Nat.nth Nat.Prime 4 = 11 := Nat.nth_count (by decide : Nat.Prime 11)
  have e5 : Nat.nth Nat.Prime 5 = 13 := Nat.nth_count (by decide : Nat.Prime 13)
  have e6 : Nat.nth Nat.Prime 6 = 17 := Nat.nth_count (by decide : Nat.Prime 17)
  have e7 : Nat.nth Nat.Prime 7 = 19 := Nat.nth_count (by decide : Nat.Prime 19)
  have e8 : Nat.nth Nat.Prime 8 = 23 := Nat.nth_count (by decide : Nat.Prime 23)
  have e9 : Nat.nth Nat.Prime 9 = 29 := Nat.nth_count (by decide : Nat.Prime 29)
  have e10 : Nat.nth Nat.Prime 10 = 31 := Nat.nth_count (by decide : Nat.Prime 31)
  have e11 : Nat.nth Nat.Prime 11 = 37 := Nat.nth_count (by decide : Nat.Prime 37)
  have hk : k < 11 := (Nat.nth_lt_nth Nat.infinite_setOf_prime).mp (by rw [e11];exact lt_trans h (by decide : 32 < 37))
  interval_cases k <;> simp only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11] <;> decide

private theorem large (h1 : H1) (h2 : H2) (k : ℕ)
    (ha : 32 ≤ Nat.nth Nat.Prime k) :
    lcm_upto (Nat.nth Nat.Prime (k+1)-1) < Nat.nth Nat.Prime k * lcm_upto (Nat.nth Nat.Prime k) := by
  let a := Nat.nth Nat.Prime k
  let b := Nat.nth Nat.Prime (k+1)
  let S := (Ioo a b).filter IsPrimePow
  change 32 ≤ a at ha
  have gap : ∀ t : ℕ, t.Prime → t < b → t ≤ a :=
    fun _ ht hb => Nat.le_nth_of_lt_nth_succ hb ht
  obtain ⟨r,hr,hr1,hr2⟩ := Nat.exists_prime_lt_and_le_two_mul a (by omega)
  have hb : b ≤ 2*a := by
    by_contra! hn
    exact (not_le_of_gt hr1) (gap r hr (by omega))
  have hd := support a b (by omega) hb
  have hpos : 0 < (∏ n ∈ S, Nat.minFac n) * lcm_upto a :=
    Nat.mul_pos (Finset.prod_pos fun n _ => Nat.minFac_pos n) (posL a)
  apply lt_of_le_of_lt (Nat.le_of_dvd hpos hd)
  apply Nat.mul_lt_mul_of_pos_right _ (posL a)
  change (∏ n ∈ S, Nat.minFac n) < a
  have size : ∀ n ∈ S, n.minFac^2 < 2*a := by
    intro n hn
    exact lt_of_le_of_lt (classifyPow (by omega) gap hn).2.1
      (lt_of_lt_of_le (mem_Ioo.mp (mem_filter.mp hn).1).2 hb)
  by_cases h3 : 3 ≤ S.card
  · exact h2 k h3
  by_cases h0 : S.card = 0
  · rw [card_eq_zero.mp h0,prod_empty];omega
  by_cases hsingle : S.card = 1
  · obtain ⟨n,e⟩ := card_eq_one.mp hsingle
    have hs := size n (by rw [e];simp)
    rw [e,prod_singleton]
    by_contra! hn
    have hsq := Nat.pow_le_pow_left hn 2
    nlinarith
  obtain ⟨x,y,ne,e⟩ := card_eq_two.mp (show S.card = 2 by omega)
  have hx : x ∈ S := by rw [e];simp
  have hy : y ∈ S := by rw [e];simp
  rw [e,prod_insert (by simpa using ne : x ∉ ({y} : Finset ℕ)), prod_singleton]
  obtain ⟨px,_,cx⟩ := classifyPow (by omega) gap hx
  obtain ⟨py,_,cy⟩ := classifyPow (by omega) gap hy
  have xx := (mem_filter.mp hx).1
  have yy := (mem_filter.mp hy).1
  rcases cy with ey|ey
  · rcases cx with ex|ex
    · have eq := h1 k _ _ px py (ex.symm ▸ xx) (ey.symm ▸ yy)
      exact (ne (ex.symm.trans ((congrArg (fun z : ℕ => z^2) eq).trans ey))).elim
    · rw [mul_comm]
      exact pairBound ha (size y hy) (lt_of_le_of_lt ex (lt_of_lt_of_le (mem_Ioo.mp xx).2 hb))
  · exact pairBound ha (size x hx) (lt_of_le_of_lt ey (lt_of_lt_of_le (mem_Ioo.mp yy).2 hb))

theorem main : H1 → H2 → type_of% @Erdos458.erdos_458 := by
  intro h1 h2
  rw [show (_root_.Prime : ℕ → Prop) = Nat.Prime from funext fun _ => propext Nat.prime_iff.symm]
  intro k
  rcases lt_or_ge (Nat.nth Nat.Prime k) 32 with h|h
  · exact small k h
  · exact large h1 h2 k h

end OMA.R_Erdos458_erdos_458_R3
