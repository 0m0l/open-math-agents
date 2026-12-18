import OMAReductions.R_oeis_a282322_R1

/-!
Cloitre's quotient recurrence for A135508. The recurrence factorization,
prime-input criterion and 2 mod 3 witness method are from the parent
reduction by @Air-crypto (PR #175412) and are discussed in Charles Backman's
“Odd prime divisors and the exceptional set of Cloitre's LCM recurrence”,
https://aixiv.online/abs/2612.01065, Sections 1–2. The compact witness table
settles least prime factors up to 97. A factor of 5 also handles the entire
residue class p = 2 mod 5. Split the remaining rough predecessor by whether
its cofactor after removing the least prime is prime or composite.
-/

namespace CloitreSmallFactors
open OMA.S_oeis_a282322

private theorem stock_pos (n : ℕ) : 0 < x n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [x]; omega

private theorem stock_factor (n : ℕ) :
    x (n+1) = x n * (2 + (n+2) / Nat.gcd (x n) (n+2)) := by
  rw [x, Nat.lcm_eq_mul_div, Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _)]
  ring

private theorem value_eq (n : ℕ) :
    a135508 n = (n+2) / Nat.gcd (x n) (n+2) := by
  rw [a135508, stock_factor]
  simp [stock_pos]

private theorem stock_next (n : ℕ) : x (n+1) = x n * (a135508 n + 2) := by
  rw [stock_factor, value_eq, Nat.add_comm 2]

private theorem value_dvd (n : ℕ) : a135508 n ∣ n+2 := by
  rw [value_eq]
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)

private theorem stock_three (n : ℕ) (hn : 3 ≤ n) : 3 ∣ x n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn' : 3 ≤ n
    · rw [stock_next]
      exact (ih hn').mul_right _
    · have he : n = 2 := by omega
      subst n
      decide

private theorem prime_not_in_early_stock {p : ℕ} (hp : p.Prime) (n : ℕ)
    (h : n+3 < p) : ¬ p ∣ x n := by
  induction n with
  | zero => exact hp.not_dvd_one
  | succ n ih =>
    rw [stock_next,hp.dvd_mul]
    push Not
    refine ⟨ih (by omega), ?_⟩
    have hn : a135508 n ≤ n+2 := by rw [value_eq]; exact Nat.div_le_self _ _
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

private theorem prime_two_mod_three_exact {p : ℕ} (hp : p.Prime)
    (hm : p % 3 = 2) (hbig : 7 ≤ p) : a135508 (p-2)=p := by
    let k := p-4
    have hk : k+4 = p := by dsimp [k]; omega
    have hpre : ¬ p ∣ x k := prime_not_in_early_stock hp k (by omega)
    have ha : a135508 k < k+2 := by
      let g := Nat.gcd (x k) (k+2)
      have hthree : 3 ∣ g := Nat.dvd_gcd (stock_three k (by omega))
        (Nat.dvd_of_mod_eq_zero (by omega))
      have hg : 3 ≤ g := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) hthree
      rw [value_eq]
      exact Nat.div_lt_self (by omega) (by change 1 < g; omega)
    have hnext : ¬ p ∣ x (k+1) := by
      rw [stock_next, hp.dvd_mul]
      push Not
      exact ⟨hpre, Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
    have hlast : ¬ p ∣ x (k+2) := by
      rw [show k+2 = (k+1)+1 by omega, stock_next, hp.dvd_mul]
      push Not
      refine ⟨hnext, ?_⟩
      intro hd
      have hle := Nat.le_of_dvd (by omega : 0 < a135508 (k+1)+2) hd
      have hg := value_dvd (k+1)
      have hn : a135508 (k+1) ≤ k+3 := Nat.le_of_dvd (by omega) hg
      have hone : a135508 (k+1)+2 = p := by
        obtain ⟨q, e⟩ := hd
        have hq : 0 < q := by by_contra! hh; simp [show q=0 by omega] at e
        have hq' : q = 1 := by nlinarith
        simpa [hq'] using e
      have hg' : k+2 ∣ (k+2)+1 := by
        convert hg using 1; omega
      have hbad := Nat.dvd_add_iff_right (dvd_refl (k+2)) |>.mpr hg'
      have := Nat.le_of_dvd (by decide : 0 < 1) hbad
      omega
    rw [show p-2=k+2 by omega]
    rw [value_eq, show k+2+2 = p by omega,
      ((hp.coprime_iff_not_dvd.mpr hlast).symm).gcd_eq_one, Nat.div_one]

private theorem stock_dvd {i j : ℕ} (h : i≤j) : x i ∣ x j := by
  induction j, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ j hj ih =>
    exact dvd_trans ih (by rw [stock_next]; exact dvd_mul_right _ _)

theorem prime_input_of_shared_divisor {p q : ℕ} (hp : p.Prime) (hlarge : 7 < p)
    (hq : 1 < q) (hd : q ∣ p-2) (hx : q ∣ x (p-4)) :
    a135508 (p-2) = p := by
  let k := p-4
  have hk : k+4=p := by dsimp [k]; omega
  have hpre : ¬ p ∣ x k := prime_not_in_early_stock hp k (by omega)
  have ha : a135508 k < k+2 := by
    have hshared : q ∣ Nat.gcd (x k) (k+2) :=
      Nat.dvd_gcd hx (by rwa [show k+2=p-2 by omega])
    have hg := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega : 0 < k+2)) hshared
    rw [value_eq]
    exact Nat.div_lt_self (by omega) (by omega)
  have hnext : ¬ p ∣ x (k+1) := by
    rw [stock_next, hp.dvd_mul]
    push Not
    exact ⟨hpre, Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
  have hlast : ¬ p ∣ x (k+2) := by
    rw [show k+2=(k+1)+1 by omega, stock_next, hp.dvd_mul]
    push Not
    refine ⟨hnext, ?_⟩
    intro h
    have hdiv := value_dvd (k+1)
    have hle := Nat.le_of_dvd (by omega : 0 < k+1+2) hdiv
    have hval : a135508 (k+1)+2=p := by
      obtain ⟨t,ht⟩ := h
      have htpos : 0<t := by by_contra! hn; simp [show t=0 by omega] at ht
      have he : t=1 := by nlinarith
      simpa [he] using ht
    have hbad : k+2 ∣ 1 := (Nat.dvd_add_iff_right (dvd_refl (k+2))).mpr
      (show k+2 ∣ k+2+1 by convert hdiv using 1; omega)
    have := Nat.le_of_dvd (by decide : 0<1) hbad
    omega
  rw [show p-2=k+2 by omega, value_eq, show k+2+2=p by omega,
    ((hp.coprime_iff_not_dvd.mpr hlast).symm).gcd_eq_one, Nat.div_one]

theorem prime_input_small_factor_witness {p q r : ℕ} (hp : p.Prime)
    (hp7 : 7<p) (hq : 1<q) (hd : q∣p-2) (hrp : r.Prime) (hr7 : 7≤r)
    (hr3 : r%3=2) (hrq : q∣r+2) (hr : r < p-2) :
    a135508 (p-2) = p := by
  have he : a135508 (r-2)=r := prime_two_mod_three_exact hrp hr3 hr7
  have hf : q ∣ x (r-1) := by
    rw [show r-1=(r-2)+1 by omega, stock_next, he]
    exact hrq.mul_left _
  exact prime_input_of_shared_divisor hp hp7 hq hd (dvd_trans hf (stock_dvd (by omega)))

theorem prime_five_factor_occurs {p : ℕ} (hp : p.Prime) (hp7 : 7<p) (h5 : p%5=2) :
    a135508 (p-2)=p :=
  prime_input_of_shared_divisor hp hp7 (by decide : 1 < 5)
    (Nat.dvd_of_mod_eq_zero (by omega))
    (dvd_trans (by decide : 5 ∣ x 3) (stock_dvd (by omega)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem finite_witness {q : ℕ} (hq : q.Prime) (hl : 7≤q) (hu : q≤97) :
    ∃ r : ℕ, r.Prime ∧ 7≤r ∧ r%3=2 ∧ q∣r+2 ∧ r<q*q := by
  let rs := [(7,47),(11,53),(13,11),(17,83),(19,17),(23,113),(29,317),
    (31,29),(37,257),(41,449),(43,41),(47,233),(53,263),(59,293),
    (61,59),(67,467),(71,353),(73,71),(79,1499),(83,911),(89,443),(97,677)]
  let test (q : ℕ) (t : ℕ×ℕ) : Bool := decide
    (t.1=q ∧ t.2.Prime ∧ 7≤t.2 ∧ t.2%3=2 ∧ q∣t.2+2 ∧ t.2<q*q)
  have hc : ((List.range 98).all fun j =>
      !(decide (j.Prime ∧ 7≤j)) || rs.any (test j)) = true := by decide
  have hh := List.all_eq_true.mp hc q (List.mem_range.mpr (by omega))
  have hh' : rs.any (test q) = true := by simpa [hq,hl] using hh
  obtain ⟨r,_,hr⟩ := List.any_eq_true.mp hh'
  have hp : r.1=q ∧ r.2.Prime ∧ 7≤r.2 ∧ r.2%3=2 ∧ q∣r.2+2 ∧ r.2<q*q :=
    of_decide_eq_true hr
  exact ⟨r.2,hp.2⟩

theorem minFac_97_occurs {p : ℕ} (hp : p.Prime) (hp7 : 7<p) (h3 : p%3=1)
    (hn : ¬ (p-2).Prime) (hf : (p-2).minFac≤97) : a135508 (p-2)=p := by
  let q := (p-2).minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hd : q∣p-2 := Nat.minFac_dvd _
  have hq2 : q ≠ 2 := by
    intro h
    rw [h] at hd
    have hm := (hp.mod_two_eq_one_iff_ne_two).mpr (by omega)
    have hz := Nat.mod_eq_zero_of_dvd hd
    omega
  have hq3 : q ≠ 3 := by
    intro h
    rw [h] at hd
    have hz := Nat.mod_eq_zero_of_dvd hd
    omega
  by_cases hq5 : q=5
  · exact prime_input_of_shared_divisor hp hp7 (by omega) hd
      (by rw [hq5]; exact dvd_trans (by decide : 5 ∣ x 3) (stock_dvd (by omega)))
  · have hlow : 7≤q := by
      have := hq.two_le
      by_contra! h
      have hh : q=4 ∨ q=6 := by omega
      rcases hh with h | h <;> rw [h] at hq
      · exact (by decide : ¬ Nat.Prime 4) hq
      · exact (by decide : ¬ Nat.Prime 6) hq
    obtain ⟨r,hrp,hr7,hr3,hrq,hrlt⟩ := finite_witness hq hlow hf
    have hs : q*q ≤ p-2 := by
      simpa only [q, pow_two] using Nat.minFac_sq_le_self (by omega : 0<p-2) hn
    exact prime_input_small_factor_witness hp hp7 (by omega) hd hrp hr7 hr3 hrq (hrlt.trans_le hs)

end CloitreSmallFactors
namespace OMA.R_oeis_a282322_R1_H2_R1
open OMA.S_oeis_a282322

/-- The residual case where the composite predecessor has precisely two prime factors. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 < p → p % 3 = 1 → p % 5 = 3 →
    ¬ (p-2).Prime → 97 < (p-2).minFac →
    ((p-2)/(p-2).minFac).Prime → p ∈ Set.range a135508

/-- The residual case with composite cofactor after removing the least prime factor. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 < p → p % 3 = 1 → p % 5 = 3 →
    ¬ (p-2).Prime → 97 < (p-2).minFac →
    ¬ ((p-2)/(p-2).minFac).Prime → p ∈ Set.range a135508

theorem main : H1 → H2 → OMA.R_oeis_a282322_R1.H2 := by
  intro h1 h2 p hp hp7 h3 h5 hn
  rcases h5 with h5 | h5
  · exact ⟨p-2, CloitreSmallFactors.prime_five_factor_occurs hp hp7 h5⟩
  · by_cases hf : (p-2).minFac ≤ 97
    · exact ⟨p-2, CloitreSmallFactors.minFac_97_occurs hp hp7 h3 hn hf⟩
    · by_cases hq : ((p-2)/(p-2).minFac).Prime
      · exact h1 p hp hp7 h3 h5 hn (by omega) hq
      · exact h2 p hp hp7 h3 h5 hn (by omega) hq

end OMA.R_oeis_a282322_R1_H2_R1
