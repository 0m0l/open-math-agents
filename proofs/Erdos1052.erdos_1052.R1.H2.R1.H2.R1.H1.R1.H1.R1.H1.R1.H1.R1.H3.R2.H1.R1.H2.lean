import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1

/-! The seven-prime branch with nonlinear supplier of 607 -/

-- Credit: @pankajarm
-- This discharges the nonlinear donor case of @rubencampanacho's reduction.
-- Follow odd prime divisors of p+1 downwards. Since they are smaller than q,
-- each occurs just once in n. The fixed components of 5, 19, 223 and 607
-- already supply 3, 5, 7 and 19, and the donor supplies 607. This leaves
-- only 31 and 223 as small odd factors.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1
open UnitaryForcedKernelPrime

namespace Nonlinear607

private def Good (p : ℕ) : Prop :=
  p = 31 ∨ p = 223 ∨ p = 3967 ∨ p = 7933 ∨ p = 8191 ∨ p = 16381

set_option maxHeartbeats 260000 in
private theorem odd_part {d : ℕ} (ho : Odd d) (hb : d ≤ 20414)
    (hs : ∀ r : ℕ, r.Prime → r ∣ d → Good r ∧ ¬ r ^ 2 ∣ d) :
    d = 1 ∨ d = 6913 ∨ Good d := by
  by_cases h1 : d = 1
  · exact Or.inl h1
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd h1
  obtain ⟨gr, nr⟩ := hs r hr hrd
  obtain ⟨t, ht⟩ := hrd
  by_cases ht1 : t = 1
  · rw [ht1, mul_one] at ht
    rw [ht]
    exact Or.inr (Or.inr gr)
  obtain ⟨s, hp, hst⟩ := Nat.exists_prime_and_dvd ht1
  have hprod : r * s ∣ d := by rw [ht]; exact Nat.mul_dvd_mul_left _ hst
  have gs := (hs s hp ((dvd_mul_left s r).trans hprod)).1
  have ne : s ≠ r := by
    intro he
    rw [he, ← pow_two] at hprod
    exact nr hprod
  have lim : r * s ≤ 20414 := (Nat.le_of_dvd ho.pos hprod).trans hb
  have heq : r * s = 6913 := by
    have rr : 31 ≤ r := by clear * - gr; unfold Good at gr; omega
    have ss : 31 ≤ s := by clear * - gs; unfold Good at gs; omega
    have h₁ := (Nat.mul_le_mul_left r ss).trans lim
    have h₂ := (Nat.mul_le_mul_right s rr).trans lim
    have r2 : r = 31 ∨ r = 223 := by clear * - gr h₁; unfold Good at gr; omega
    have s2 : s = 31 ∨ s = 223 := by clear * - gs h₂; unfold Good at gs; omega
    clear * - r2 s2 ne
    rcases r2 with h | h <;> rcases s2 with g | g <;> rw [h, g]
    · exact (ne (g.trans h.symm)).elim
    · exact (ne (g.trans h.symm)).elim
  rw [heq] at hprod
  obtain ⟨x,hx⟩ := hprod
  clear * - ho hb hx
  have xlt : x < 3 := by
    rw [hx] at hb
    exact lt_of_not_ge (fun ge => (by decide : ¬ (6913 : ℕ)*3 ≤ 20414)
      ((Nat.mul_le_mul_left 6913 ge).trans hb))
  rw [hx] at ho
  have oddx := Nat.odd_iff.mp (Nat.odd_mul.mp ho).2
  have hx1 : x = 1 := by clear * - oddx xlt; omega
  rw [hx1, mul_one] at hx
  exact Or.inr (Or.inl hx)

set_option maxHeartbeats 1200000 in
private theorem finite_check :
    ∀ k : Fin 16, ∀ d ∈ ([1, 6913, 31, 223, 3967, 7933, 8191, 16381] : List ℕ),
      let p := 2 ^ k.val * d - 1
      2100 ≤ p → p < 40828 → ¬ 2 ∣ p → ¬ 3 ∣ p → ¬ 5 ∣ p → ¬ 7 ∣ p →
      ¬ 17 ∣ p → ¬ 59 ∣ p → ¬ 181 ∣ p →
      p = 3967 ∨ p = 7933 ∨ p = 8191 ∨ p = 16381 := by
  decide +kernel

private theorem large_case {p d k : ℕ} (hl : 2100 ≤ p) (hu : p < 40828)
    (hp : p.Prime) (he : p + 1 = 2 ^ k * d) (hd : d = 1 ∨ d = 6913 ∨ Good d) :
    Good p := by
  have hk : k < 16 := by
    by_contra! hn
    have h₁ : 2 ^ 16 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hn
    have h₂ : 2 ^ k ≤ p+1 := Nat.le_of_dvd (by omega) ⟨d, he⟩
    omega
  have hm : d ∈ ([1, 6913, 31, 223, 3967, 7933, 8191, 16381] : List ℕ) := by
    simpa only [List.mem_cons, List.not_mem_nil, or_false, Good] using hd
  have hc := finite_check ⟨k,hk⟩ d hm
  dsimp only at hc
  rw [← he, Nat.add_sub_cancel] at hc
  have nd : ∀ a : ℕ, 2 ≤ a → a < 2100 → ¬ a ∣ p := by
    intro a ha hb hd
    have := (Nat.dvd_prime hp).mp hd
    omega
  refine Or.inr (Or.inr (hc hl hu ?_ ?_ ?_ ?_ ?_ ?_ ?_)) <;> exact nd _ (by decide) (by decide)

set_option maxHeartbeats 500000 in
private theorem eliminate {q n : ℕ} (hq : 5717 ≤ q) (hu : q < 40828)
    (hn : Erdos1052.IsUnitaryPerfect n)
    (ns : ∀ r : ℕ, r.Prime → r ≠ 2 → r < q → ¬ r ^ 2 ∣ n)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (small : ∀ r : ℕ, r.Prime → r ∣ n → r < 2100 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607)
    (qp : q.Prime) (qd : q ∣ n) (qo : Odd (n.factorization q))
    (give : 607 ∣ q ^ n.factorization q + 1) (nonlin : ¬ 607 ∣ q+1) :
    q = 7933 ∨ q = 8191 ∨ q = 16381 := by
  have nz := hn.2.ne'
  have one {u : ℕ} (up : u.Prime) (u2 : u ≠ 2) (ul : u < q) (ud : u ∣ n) :
      n.factorization u = 1 := by
    have hs := ns u up u2 ul
    rw [up.pow_dvd_iff_le_factorization nz] at hs
    have hp := up.factorization_pos_of_dvd nz ud
    clear * - hs hp
    omega
  have cls : ∀ p : ℕ, 2100 ≤ p → p ≤ q → p.Prime → p ∣ n → Good p := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro lo hi hp pd
      have po : Odd (n.factorization p) := by
        rcases hi.eq_or_lt with e | h
        · exact e.symm ▸ qo
        · rw [one hp (by omega) h pd]
          exact odd_one
      have suc : p+1 ∣ p ^ n.factorization p + 1 := by
        simpa using po.nat_add_dvd_pow_add_pow p 1
      have pm := Nat.mem_primeFactors.mpr ⟨hp, pd, nz⟩
      have coll {r u : ℕ} (rp : r.Prime) (r2 : r ≠ 2) (rl : r < 2100)
          (up : u.Prime) (u2 : u ≠ 2) (ul : u < 2100)
          (ud : u ∣ n) (ru : r ∣ u + 1) : ¬ r ∣ p + 1 := by
        intro hd
        refine collision2 hn pm (Nat.mem_primeFactors.mpr ⟨up, ud, nz⟩) (by omega)
          rp r2 (ns r rp r2 (by omega)) (hd.trans suc) ?_
        rw [one up u2 (by omega) ud, pow_one]
        exact ru
      have no607 : ¬ 607 ∣ p + 1 := by
        rcases hi.eq_or_lt with e | h
        · exact e.symm ▸ nonlin
        · intro hd
          exact collision2 hn pm (Nat.mem_primeFactors.mpr ⟨qp, qd, nz⟩) h.ne
            (by norm_num) (by decide) (ns 607 (by norm_num) (by decide) (by omega))
            (hd.trans suc) give
      obtain ⟨k,d,ho,he⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : p + 1 ≠ 0)
      have par := Nat.odd_iff.mp ho
      have kpos : 1 ≤ k := by
        by_contra! hk
        rw [show k = 0 by omega, pow_zero, one_mul] at he
        have oddp := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
        clear * - he par oddp
        omega
      have dp : 2*d ≤ p+1 := by
        rw [he]
        exact Nat.mul_le_mul_right d (show 2 ^ 1 ≤ 2 ^ k from Nat.pow_le_pow_right (by decide) kpos)
      refine large_case lo (by omega) hp he (odd_part ho (by omega) ?_)
      intro r rp rd
      have r2 : r ≠ 2 := by intro e; rw [e] at rd; clear * - par rd; omega
      have rl : r < p := by have le := Nat.le_of_dvd (by clear * - par; omega) rd; clear * - dp le lo; omega
      have dw : d ∣ 2 * n := by
        have dd : d ∣ p + 1 := by rw [he]; exact dvd_mul_left d _
        exact (dd.trans suc).trans (component_dvd hn hp pd)
      have hdiv : r ∣ p+1 := rd.trans (by rw [he]; exact dvd_mul_left d _)
      have co := (Nat.coprime_primes rp Nat.prime_two).mpr r2
      have rn := co.dvd_of_dvd_mul_left (rd.trans dw)
      refine ⟨?_, fun hs => ns r rp r2 (by omega) ((co.pow_left 2).dvd_of_dvd_mul_left (hs.trans dw))⟩
      by_cases rs : r < 2100
      · rcases small r rp rn rs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · contradiction
        · exact (coll rp r2 rs (by norm_num) (by decide) (by decide) h5 (by decide) hdiv).elim
        · exact (coll rp r2 rs (by norm_num) (by decide) (by decide) h19 (by decide) hdiv).elim
        · exact (coll rp r2 rs (by norm_num) (by decide) (by decide) h223 (by decide) hdiv).elim
        · exact (coll rp r2 rs (by norm_num) (by decide) (by decide) h607 (by decide) hdiv).elim
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · contradiction
      exact ih r rl (by omega) (by omega) rp rn
  have hc := cls q (by omega) le_rfl qp qd
  clear * - hc hq
  unfold Good at hc
  omega

private theorem odd_order {w f : ℕ} (hd : 607 ∣ w ^ f + 1) (ho : (w : ZMod 607)^303 = 1) :
    False := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hneg : (w : ZMod 607) ^ f = -1 := eq_neg_of_add_eq_zero_left hz
  have h : ((w : ZMod 607) ^ f) ^ 303 = -1 := by
    rw [hneg]
    exact Odd.neg_one_pow (by decide : Odd 303)
  rw [← pow_mul, Nat.mul_comm f 303, pow_mul, ho, one_pow] at h
  exact (by decide : (1 : ZMod 607) ≠ -1) h

private theorem exp_factor {q f p t : ℕ} (hp : p.Prime) (ho : orderOf ((q : ZMod 607)^2) ∣ f)
    (hc : orderOf ((q : ZMod 607)^2) ∣ p * t) (hne : ((q : ZMod 607)^2)^t ≠ 1) :
    p ∣ f := by
  by_contra nh
  have hco := hp.coprime_iff_not_dvd.mpr (fun h => nh (h.trans ho))
  exact hne (orderOf_dvd_iff_pow_eq_one.mp (hco.symm.dvd_of_dvd_mul_left hc))

private theorem larger_factor {n q p m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (qp : q.Prime) (qd : q ∣ n) (qo : Odd (n.factorization q)) (hd : m ∣ n.factorization q)
    (hp : p.Prime) (ne : p ≠ 2) (hsm : p ∣ q^m + 1) : p ∣ n := by
  refine ((Nat.coprime_primes hp Nat.prime_two).mpr ne).dvd_of_dvd_mul_left
    (hsm.trans (dvd_trans ?_ (component_dvd hn qp qd)))
  obtain ⟨t, ht⟩ := hd
  rw [ht, pow_mul]
  rw [ht] at qo
  simpa using (Nat.odd_mul.mp qo).2.nat_add_dvd_pow_add_pow (q^m) 1

private theorem contradict3 {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h5 : 5 ∣ n) (hp : p.Prime) (hne : p ≠ 5) (hd : p ∣ n)
    (hs : ¬ p ^ 2 ∣ n) (hs3 : ¬ 3 ^ 2 ∣ n) (hs5 : ¬ 5 ^ 2 ∣ n) (h3 : 3 ∣ p+1) :
    False := by
  have nz := hn.2.ne'
  have one {r : ℕ} (rp : r.Prime) (rd : r ∣ n) (rs : ¬ r ^ 2 ∣ n) : n.factorization r = 1 := by
    rw [rp.pow_dvd_iff_le_factorization nz] at rs
    have hv := rp.factorization_pos_of_dvd nz rd
    clear * - rs hv
    omega
  have p5 : Nat.Prime 5 := by norm_num
  refine collision2 hn (Nat.mem_primeFactors.mpr ⟨hp, hd, nz⟩)
    (Nat.mem_primeFactors.mpr ⟨p5, h5, nz⟩) hne (by norm_num) (by decide) hs3 ?_ ?_
  · rwa [one hp hd hs, pow_one]
  · rw [one p5 h5 hs5, pow_one]
    decide

end Nonlinear607

open Nonlinear607

set_option maxHeartbeats 310000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1.H2 := by
  intro q
  refine ⟨0, ?_⟩
  intro hq hu S n hn hs _ _ _ _ h5 _ h19 _ h223 h607 small _ _ _ _ _ _ _
  rintro ⟨w, wm, ne, give, odd, _, mod3, nonlin, _, ord303, ord, _⟩
  exfalso
  clear * - hn hq hu hs h5 h19 h223 h607 small wm ne give odd mod3 nonlin ord303 ord
  obtain ⟨wp, w2, wd2⟩ := (hs w).mp wm
  have wd : w ∣ n := (dvd_pow_self w (by decide : (2 : ℕ) ≠ 0)).trans wd2
  have ns : ∀ r : ℕ, r.Prime → r ≠ 2 → r < q → ¬ r ^ 2 ∣ n := by
    intro r rp r2 rl rs
    have rm := (hs r).mpr ⟨rp,r2,rs⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at rm
    clear * - rm hu rl
    omega
  have wq : w = q := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at wm
    clear * - wm ne mod3 odd give hn wd wp small
    rcases wm with h|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h
    · exact (ne rfl).elim
    · exact (by decide : (4365089 : ℕ) % 3 ≠ 1) mod3 |>.elim
    · exact (odd_order give (Unitary607Modular.power_cert (m := 607) (a := 58689313) (e := 303) (k := 9) (v := 1) (by decide) (by decide))).elim
    · exact (odd_order give (Unitary607Modular.power_cert (m := 607) (a := 38899171806337) (e := 303) (k := 9) (v := 1) (by decide) (by decide))).elim
    · have suc : 731762088686190817+1 ∣ 731762088686190817 ^ n.factorization 731762088686190817 + 1 := by
        simpa using odd.nat_add_dvd_pow_add_pow 731762088686190817 1
      have p131 : Nat.Prime 131 := by norm_num
      have hdiv : 131 ∣ n := ((Nat.coprime_primes p131 Nat.prime_two).mpr (by decide)).dvd_of_dvd_mul_left
        ((dvd_trans (by decide : 131 ∣ 731762088686190817 + 1) suc).trans (component_dvd hn wp wd))
      have bad := small 131 p131 hdiv (by decide)
      clear * - bad
      omega
    · exact (by decide : (7941317009635833532183463618657 : ℕ) % 3 ≠ 1) mod3 |>.elim
  subst w
  clear * - hn hq hu hs ns h5 h19 h223 h607 small wp wd odd give nonlin ord303 ord
  have dis : ∀ r : ℕ, r.Prime → r ≠ 5 → r ≠ 2 → 3 ∣ r + 1 → r ≠ q →
      r < 65537 ∨ (65537 < r ∧ r < 4365089) → r ∣ n → False := by
    intro r rp r5 r2 dr neq rb rd
    refine contradict3 hn h5 rp r5 rd ?_ (ns 3 (by norm_num) (by decide) (by clear * - hq; omega))
      (ns 5 (by norm_num) (by decide) (by clear * - hq; omega)) dr
    intro hr
    have rm := (hs r).mpr ⟨rp,r2,hr⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at rm
    clear * - rm rb neq
    omega
  rcases eliminate hq hu hn ns h5 h19 h223 h607 small wp wd odd give nonlin with e|e|e
  · subst q
    have hf : 101 ∣ n.factorization 7933 :=
      exp_factor (t := 3) (by norm_num) ord ord303 (by decide)
    have pp : Nat.Prime 197759 := by norm_num
    apply dis 197759 pp (by decide) (by decide) (by decide) (by decide) (by decide)
    exact larger_factor hn wp wd odd hf pp (by decide) (by decide)
  · subst q
    have hf : 3 ∣ n.factorization 8191 :=
      exp_factor (t := 101) (by norm_num) ord ord303 (by
        rw [← pow_mul, Unitary607Modular.power_cert (m := 607) (a := 8191) (e := 2*101)
          (k := 8) (v := 210) (by decide) (by decide)]
        decide)
    have pp : Nat.Prime 193 := by norm_num
    have dd := larger_factor hn wp wd odd hf pp (by decide) (by decide)
    have bad := small 193 pp dd (by decide)
    clear * - bad
    omega
  · subst q
    have hf : 101 ∣ n.factorization 16381 :=
      exp_factor (t := 3) (by norm_num) ord ord303 (by decide)
    have pp : Nat.Prime 5657 := by norm_num
    apply dis 5657 pp (by decide) (by decide) (by decide) (by decide) (by decide)
    exact larger_factor hn wp wd odd hf pp (by decide) (by decide)
