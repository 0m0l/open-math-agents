import OMAStatements.S_oeis_a065129

open OMA.S_oeis_a065129

namespace OMA.P_oeis_a065129

lemma cq_irr {m : ℕ} (hm : ¬ IsSquare m) (i : ℕ) :
    Irrational (completeQuotient m i) := by
  induction i with
  | zero => exact irrational_sqrt_natCast_iff.mpr hm
  | succ i ih =>
    rw [completeQuotient]
    exact (ih.sub_intCast _).inv

lemma linear_indep {x : ℝ} (hx : Irrational x) (a b : ℤ)
    (h : (a : ℝ) * x + (b : ℝ) = 0) : a = 0 ∧ b = 0 := by
  by_cases ha : a = 0
  · subst a
    simp at h
    exact ⟨rfl, h⟩
  · exact False.elim ((hx.intCast_mul ha |>.add_intCast b).ne_zero h)

lemma orbit {m : ℕ} (hm : ¬ IsSquare m) (i : ℕ) :
    ∃ a b c d : ℤ,
      a*d-b*c = (-1)^i ∧
      completeQuotient m i * ((c : ℝ) * Real.sqrt m + (d : ℝ)) =
        (a : ℝ) * Real.sqrt m + (b : ℝ) := by
  induction i with
  | zero => exact ⟨1, 0, 0, 1, by norm_num, by simp [completeQuotient]⟩
  | succ i ih =>
    obtain ⟨a,b,c,d,hd,he⟩ := ih
    let f : ℤ := ⌊completeQuotient m i⌋
    refine ⟨c,d,a-f*c,b-f*d, ?_, ?_⟩
    · rw [pow_succ, ← hd]
      ring
    · have hz : completeQuotient m i - (f : ℝ) ≠ 0 :=
        sub_ne_zero.mpr ((cq_irr hm i).ne_int f)
      rw [completeQuotient]
      change (completeQuotient m i - (f : ℝ))⁻¹ * _ = _
      push_cast
      have hh : ((a : ℝ) - (f : ℝ)*c)*Real.sqrt m +
          ((b : ℝ) - (f : ℝ)*d) =
          (completeQuotient m i - (f : ℝ)) *
            ((c : ℝ)*Real.sqrt m + (d : ℝ)) := by
        linear_combination -he
      rw [hh, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]

lemma neg_pell {m k : ℕ} (hm : ¬ IsSquare m) (hk : Odd k)
    (hr : returns m k) : ∃ u v : ℤ, u^2 - (m : ℤ)*v^2 = -1 := by
  obtain ⟨a,b,c,d,hd,he⟩ := orbit hm (k+1)
  let f : ℤ := ⌊Real.sqrt m⌋
  have hx : Irrational (Real.sqrt m) := irrational_sqrt_natCast_iff.mpr hm
  have hz : Real.sqrt m - (f : ℝ) ≠ 0 := sub_ne_zero.mpr (hx.ne_int f)
  rw [hr.2] at he
  change (Real.sqrt m - (f : ℝ))⁻¹ * _ = _ at he
  have hh := congrArg (fun t : ℝ => (Real.sqrt m - (f : ℝ))*t) he
  rw [← mul_assoc, mul_inv_cancel₀ hz, one_mul] at hh
  have hs : (Real.sqrt m)^2 = (m : ℝ) := Real.sq_sqrt (by positivity)
  have hlin : ((c - b + f*a : ℤ) : ℝ)*Real.sqrt m +
      ((d - a*(m : ℤ) + f*b : ℤ) : ℝ) = 0 := by
    push_cast
    linear_combination hh + (a : ℝ)*hs
  obtain ⟨hc, hd'⟩ := linear_indep hx _ _ hlin
  have hc' : c = b-f*a := by omega
  have hd'' : d = a*(m : ℤ)-f*b := by omega
  rw [hc', hd'', pow_succ, hk.neg_one_pow] at hd
  refine ⟨b,a,?_⟩
  linear_combination -hd

lemma period_spec {m : ℕ} (h : 0 < period m) :
    ¬ IsSquare m ∧ returns m (period m) := by
  classical
  by_cases hs : IsSquare m
  · simp [period, hs] at h
  · by_cases he : ∃ k, returns m k
    · exact ⟨hs, by simpa [period, hs, he] using Nat.find_spec he⟩
    · simp [period, hs, he] at h

lemma prime_mod {m p : ℕ} (hk : Odd (period m)) (hp : p.Prime)
    (hd : p ∣ m) (h2 : p ≠ 2) : p % 4 = 1 := by
  have hpos : 0 < period m := by
    have := Nat.odd_iff.mp hk
    omega
  obtain ⟨hs,hr⟩ := period_spec hpos
  obtain ⟨u,v,hu⟩ := neg_pell hs hk hr
  letI : Fact p.Prime := ⟨hp⟩
  have hz : (m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff m p).mpr hd
  have hh := congrArg (fun t : ℤ => (t : ZMod p)) hu
  push_cast at hh
  rw [hz, zero_mul, sub_zero] at hh
  have hn := ZMod.mod_four_ne_three_of_sq_eq_neg_one hh
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  omega

end OMA.P_oeis_a065129

open OMA.P_oeis_a065129

theorem OMA.solution : type_of% @OMA.S_oeis_a065129.main := by
  classical
  constructor
  · intro m hm hd
    by_cases he : Even (period m)
    · exact Or.inl he
    · have ho : Odd (period m) := (Nat.not_even_iff_odd).mp he
      right
      refine ⟨by have := Nat.odd_iff.mp ho; omega, ?_⟩
      intro p hp hpdiv
      exact prime_mod ho hp (hpdiv.trans hd) (ho.ne_two_of_dvd_nat hpdiv)
  · intro n hn ho
    have he : ∃ m, realizes n m := by
      by_contra hc
      simp [entry, hc] at ho
    have hr : realizes n (entry n) := by
      simpa [entry, he] using Nat.find_spec he
    have hd : period (entry n) ∣ entry n := ⟨n, hr.2⟩
    have hk : Odd (period (entry n)) := ho.of_dvd_nat hd
    refine ⟨by have := Nat.odd_iff.mp ho; omega, ?_⟩
    intro p hp hpdiv
    exact prime_mod hk hp hpdiv (ho.ne_two_of_dvd_nat hpdiv)
