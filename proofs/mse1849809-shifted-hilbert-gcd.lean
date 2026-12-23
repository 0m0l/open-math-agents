import OMAStatements.S_mse1849809_shifted_hilbert_gcd
import Mathlib

namespace OMA_Helpers
open Finset

abbrev mc (a : ℤ) (l : ℕ) : ℤ := Ring.multichoose a l

def W (a : ℤ) (l : ℕ) : ℤ := ∏ h ∈ range l, (a + h)

lemma W_add (a : ℤ) (l m : ℕ) : W a (l + m) = W a l * W (a + l) m := by
  simp only [W, prod_range_add]
  congr 1
  exact prod_congr rfl fun x _ => by push_cast; ring

lemma W_one (a : ℤ) : W a 1 = a := by simp [W]

lemma mcW (a : ℤ) (l : ℕ) : (l.factorial : ℤ) * mc a l = W a l := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a l
  rw [Polynomial.ascPochhammer_smeval_eq_eval, nsmul_eq_mul] at h
  rw [mc, h]
  clear h
  induction l with
  | zero => simp [W]
  | succ l ih => rw [ascPochhammer_succ_eval, ih, W_add, W_one]

lemma W_mid (a : ℤ) (x y : ℕ) : W a (x + y + 1) = W a x * (a + x) * W (a + x + 1) y := by
  rw [show x + y + 1 = x + 1 + y by ring, W_add, W_add, W_one]
  push_cast
  rw [add_assoc a]

lemma W_swap (a : ℤ) (i i' j j' : ℕ) (h : i + i' = j + j') :
    W (a + i) j * W (a + j) j' = W (a + i) i' * W (a + j) i := by
  rcases le_total i j' with hh | hh
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hh
    obtain rfl : i' = j + s := by omega
    rw [W_add, W_add, show a + j + i = a + i + j by ring]; ring
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hh
    obtain rfl : j = i' + s := by omega
    rw [W_add (a + ((j' + s : ℕ) : ℤ)), W_add (a + ((i' + s : ℕ) : ℤ))]
    rw [show a + ((j' + s : ℕ) : ℤ) + i' = a + ((i' + s : ℕ) : ℤ) + j' by push_cast; ring]; ring

def T (M : ℕ) (k : ℤ) (i : ℕ) : ℤ := (M + 1) * (M.choose i) * mc (k + i + 1) (M + 1)

lemma chf (M i i' : ℕ) (h : i + i' = M) :
    ((i.factorial : ℤ) * i'.factorial) * ((M + 1) * M.choose i) = (M + 1).factorial := by
  subst h
  have := Nat.add_choose_mul_factorial_mul_factorial i i'
  rw [Nat.factorial_succ, ← this, Nat.choose_symm_add]; push_cast; ring

lemma T_fact (M : ℕ) (k : ℤ) (i i' : ℕ) (h : i + i' = M) :
    ((i.factorial : ℤ) * i'.factorial) * T M k i = W (k + i + 1) (M + 1) := by
  rw [T, ← mul_assoc, chf M i i' h, mcW]

def F1 (M : ℕ) (k : ℤ) (i i' j j' : ℕ) : ℤ :=
  (k + M + 1) * (mc (k + i + 1) j * mc (k + j + 1) j' * mc (k + i + j + 2) i' * mc (k + M + 2) i)

def F2 (M : ℕ) (k : ℤ) (i i' j : ℕ) : ℤ :=
  (M + 1) * (M.choose j * mc (k + i + 1) (M + 1) * mc (k + j + 1) i * mc (k + i + j + 2) i')

lemma fne (i i' j j' : ℕ) :
    ((i.factorial : ℤ) * i'.factorial) * ((j.factorial : ℤ) * j'.factorial) ≠ 0 := by
  positivity

lemma F1_eq (M : ℕ) (k : ℤ) (i i' j j' : ℕ) (h : i + i' = M) (h' : j + j' = M) :
    (k + i + j + 1) * F1 M k i i' j j' = T M k i * T M k j := by
  apply mul_left_cancel₀ (fne i i' j j')
  have e1 : W (k + i + 1) (M + 1) = W (k + i + 1) i' * (k + M + 1) * W (k + M + 2) i := by
    rw [← h, add_comm i i', W_mid]; push_cast
    congr 2 <;> ring
  have e2 : W (k + j + 1) (M + 1) = W (k + j + 1) i * (k + i + j + 1) * W (k + i + j + 2) i' := by
    rw [← h, W_mid]
    congr 2 <;> ring
  have e3 := W_swap (k + 1) i i' j j' (by omega)
  rw [show k + 1 + (i : ℤ) = k + i + 1 by ring, show k + 1 + (j : ℤ) = k + j + 1 by ring] at e3
  calc _ = (k + i + j + 1) * (k + M + 1) * ((j.factorial * mc (k + i + 1) j) *
        (j'.factorial * mc (k + j + 1) j')) * (i'.factorial * mc (k + i + j + 2) i') *
        (i.factorial * mc (k + M + 2) i) := by rw [F1]; ring
    _ = ((i.factorial : ℤ) * i'.factorial * T M k i) * (j.factorial * j'.factorial * T M k j) := by
      rw [T_fact M k i i' h, T_fact M k j j' h', e1, e2, mcW, mcW, mcW, mcW, e3]; ring
    _ = _ := by ring

lemma F2_eq (M : ℕ) (k : ℤ) (i i' j j' : ℕ) (h : i + i' = M) (h' : j + j' = M) :
    (k + i + j + 1) * F2 M k i i' j = T M k i * T M k j := by
  apply mul_left_cancel₀ (fne i i' j j')
  have e2 : W (k + j + 1) (M + 1) = W (k + j + 1) i * (k + i + j + 1) * W (k + i + j + 2) i' := by
    rw [← h, W_mid]
    congr 2 <;> ring
  calc _ = (k + i + j + 1) * (((j.factorial : ℤ) * j'.factorial) * ((M + 1) * M.choose j) *
        mc (k + i + 1) (M + 1)) * (i.factorial * mc (k + j + 1) i) *
        (i'.factorial * mc (k + i + j + 2) i') := by rw [F2]; ring
    _ = ((i.factorial : ℤ) * i'.factorial * T M k i) * (j.factorial * j'.factorial * T M k j) := by
      rw [T_fact M k i i' h, T_fact M k j j' h', chf M j j' h', e2, mcW, mcW, mcW]; ring
    _ = _ := by ring

open Polynomial in
lemma sumP (M c c' : ℕ) (h : c + c' = M) (a b : ℤ) :
    ∑ j ∈ range (M + 1), (-1 : ℤ) ^ (M - j) * M.choose j * (W (a + j) c * W (b + j) c') =
      M.factorial := by
  let P : ℤ[X] := (∏ h ∈ range c, (X + C (a + h))) * ∏ h ∈ range c', (X + C (b + h))
  have m1 : (∏ h ∈ range c, (X + C (a + (h : ℤ)))).Monic :=
    monic_prod_of_monic _ _ fun i _ => monic_X_add_C _
  have m2 : (∏ h ∈ range c', (X + C (b + (h : ℤ)))).Monic :=
    monic_prod_of_monic _ _ fun i _ => monic_X_add_C _
  have hm : P.Monic := m1.mul m2
  have hd : P.natDegree = M := by
    rw [m1.natDegree_mul m2, natDegree_prod_of_monic _ _ fun i _ => monic_X_add_C _,
      natDegree_prod_of_monic _ _ fun i _ => monic_X_add_C _]
    simp only [natDegree_X_add_C]
    simp [h]
  have := congrFun (Polynomial.fwdDiff_iter_degree_eq_factorial P) 0
  rw [hd, hm.leadingCoeff, fwdDiff_iter_eq_sum_shift] at this
  simp only [one_smul, Pi.natCast_apply] at this
  rw [← this]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul]
  congr 1
  simp only [P, eval_mul, eval_prod, W]
  congr 1 <;> refine prod_congr rfl fun x _ => ?_ <;> simp <;> ring

lemma sumT (M : ℕ) (k : ℤ) (c c' : ℕ) (h : c + c' = M)
    (ht : ∀ j ∈ range (M + 1), k + c + j + 1 ≠ 0) :
    ∑ j ∈ range (M + 1), (((-1 : ℤ) ^ (M - j) * T M k j : ℤ) : ℚ) / ((k + c + j + 1 : ℤ) : ℚ)
      = 1 := by
  have hM : (M.factorial : ℚ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hM
  rw [mul_one, mul_sum]
  have h2 := congrArg (Int.cast : ℤ → ℚ) (sumP M c c' h (k + 1) (k + c + 2))
  rw [Int.cast_natCast] at h2
  refine Eq.trans ?_ h2
  rw [Int.cast_sum]
  refine sum_congr rfl fun j hj => ?_
  have h3 : ((k + c + j + 1 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast ht j hj
  rw [mul_div_assoc', div_eq_iff h3, ← Int.cast_natCast M.factorial, ← Int.cast_mul,
    ← Int.cast_mul, Int.cast_inj]
  have e2 : W (k + j + 1) (M + 1) = W (k + j + 1) c * (k + c + j + 1) * W (k + c + j + 2) c' := by
    rw [← h, W_mid]
    congr 2 <;> ring
  have e4 : (M.factorial : ℤ) * T M k j = M.choose j * W (k + j + 1) (M + 1) := by
    rw [← mcW, Nat.factorial_succ, T]; push_cast; ring
  rw [show k + 1 + (j : ℤ) = k + j + 1 by ring, show k + c + 2 + (j : ℤ) = k + c + j + 2 by ring]
  calc _ = (-1) ^ (M - j) * ((M.factorial : ℤ) * T M k j) := by ring
    _ = _ := by rw [e4, e2]; ring

lemma diffmc (m : ℕ) : ∀ l : ℕ, (fwdDiff (1 : ℤ))^[m] (fun y : ℤ => mc y (l + m)) =
    fun y => mc (y + m) l := by
  induction m with
  | zero => intro l; simp
  | succ m ih =>
    intro l
    rw [Function.iterate_succ_apply', show l + (m + 1) = (l + 1) + m by ring, ih]
    ext y
    simp only [fwdDiff, mc]
    rw [show y + 1 + (m : ℤ) = (y + m) + 1 by ring, Ring.multichoose_succ_succ]
    push_cast
    rw [← add_assoc]; ring

lemma sumC (M r m : ℕ) (k : ℤ) (h : r + m = M) :
    ∑ i ∈ range (M + 1), (-1 : ℤ) ^ (M - i) * T M k i * i.choose r =
      (M + 1) * M.choose r * mc (k + M + 1) (r + 1) := by
  have h1 := congrFun (diffmc m (r + 1)) (k + r + 1)
  rw [fwdDiff_iter_eq_sum_shift] at h1
  simp only [smul_eq_mul] at h1
  rw [show k + r + 1 + (m : ℤ) = k + M + 1 by rw [← h]; push_cast; ring] at h1
  rw [← h1, ← h, show r + m + 1 = r + (m + 1) by ring, sum_range_add, mul_sum]
  rw [sum_eq_zero (s := range r), zero_add]
  · refine sum_congr rfl fun x hx => ?_
    have h2 := Nat.choose_mul (n := r + m) (k := r + x) (s := r) (by omega)
    rw [show r + m - r = m by omega, show r + x - r = x by omega] at h2
    have h3 : ((r + m).choose (r + x) : ℤ) * (r + x).choose r = (r + m).choose r * m.choose x := by
      exact_mod_cast h2
    rw [show r + m - (r + x) = m - x by omega, T, show r + 1 + m = r + m + 1 by ring,
      show k + ((r + x : ℕ) : ℤ) + 1 = k + r + 1 + x • 1 by simp; ring]
    linear_combination (-1) ^ (m - x) * (((r + m : ℕ) : ℤ) + 1) *
      mc (k + r + 1 + x • 1) (r + m + 1) * h3
  · intro x hx
    rw [Nat.choose_eq_zero_of_lt (mem_range.mp hx)]; simp

lemma mc_shift (m : ℤ) (j : ℕ) : ((j : ℤ) + 1) * mc m (j + 1) = m * mc (m + 1) j := by
  have h : (j.factorial : ℤ) ≠ 0 := by positivity
  apply mul_left_cancel₀ h
  have h1 := mcW m (j + 1)
  have h2 := mcW (m + 1) j
  rw [add_comm j 1, W_add, W_one] at h1
  push_cast at h1
  rw [← h2, add_comm 1 j, Nat.factorial_succ] at h1
  push_cast at h1
  linear_combination h1

lemma unitmc (p e : ℕ) (hp : p.Prime) (m : ℤ) (hm : ((p : ℤ) ^ e) ∣ m) (j : ℕ) (hj : j < p ^ e) :
    ¬ (p : ℤ) ∣ mc (m + 1) j := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  induction j with
  | zero => simpa [mc] using fun h => hp'.not_unit (isUnit_of_dvd_one h)
  | succ j ih =>
    have ih := ih (by omega)
    have h1 : (p : ℤ) ∣ mc m (j + 1) := by
      by_contra hc
      have h2 : ((p : ℤ) ^ e) ∣ ((j : ℤ) + 1) * mc m (j + 1) := by
        rw [mc_shift]; exact hm.mul_right _
      have h3 := hp'.pow_dvd_of_dvd_mul_right e hc h2
      have h4 : p ^ e ∣ j + 1 := by exact_mod_cast h3
      exact absurd (Nat.le_of_dvd (by omega) h4) (by omega)
    rw [mc, Ring.multichoose_succ_succ]
    exact fun h => ih ((dvd_add_right h1).mp h)

lemma choosemc (s : ℕ) : ∀ l : ℕ, ((s + l).choose l : ℤ) = mc ((s : ℤ) + 1) l := by
  induction s with
  | zero => intro l; simp [mc]
  | succ s ih =>
    intro l
    induction l with
    | zero => simp [mc]
    | succ l ihl =>
      rw [mc, Ring.multichoose_succ_succ]
      have := ih (l + 1)
      push_cast at ihl ⊢
      rw [← mc, ← mc, ← this, ← ihl, show s + 1 + (l + 1) = (s + 1 + l) + 1 by ring,
        Nat.choose_succ_succ, show s + (l + 1) = s + 1 + l by ring]
      push_cast; ring

lemma final (M : ℕ) (N : ℤ) (hN : N ≠ 0) (G : ℤ)
    (hG : ∀ r ≤ M, G ∣ (M + 1) * M.choose r * mc N (r + 1)) :
    G ∣ (Int.lcm ((M + 1 : ℕ) : ℤ) N : ℤ) := by
  rw [Int.dvd_natCast, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p t hp hpt
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpG : ((p : ℤ) ^ t) ∣ G := by
    have := Int.natCast_dvd.mpr hpt
    exact_mod_cast this
  have hd : Int.gcd ((M + 1 : ℕ) : ℤ) N ≠ 0 := by
    rw [Ne, Int.gcd_eq_zero_iff]; exact fun h => hN h.2
  obtain ⟨e, d', hd', hde⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd p hp.ne_one
  have q1 : p ^ e ∣ M + 1 := by
    have h1 : (Int.gcd ((M + 1 : ℕ) : ℤ) N : ℤ) ∣ ((M + 1 : ℕ) : ℤ) := Int.gcd_dvd_left ..
    rw [hde] at h1
    exact (Dvd.intro _ rfl).trans (Int.natCast_dvd_natCast.mp h1)
  have q2 : ((p : ℤ) ^ e) ∣ N := by
    have h1 : (Int.gcd ((M + 1 : ℕ) : ℤ) N : ℤ) ∣ N := Int.gcd_dvd_right ..
    rw [hde] at h1
    push_cast at h1
    exact (Dvd.intro _ rfl).trans h1
  have hq := Nat.le_of_dvd (by omega) q1
  have hq0 : 0 < p ^ e := pow_pos hp.pos e
  obtain ⟨r, hr⟩ : ∃ r, p ^ e = r + 1 := ⟨p ^ e - 1, by omega⟩
  obtain ⟨s, hs⟩ : ∃ s, M = s + r := ⟨M - r, by omega⟩
  have hsd : ((p : ℤ) ^ e) ∣ (s : ℤ) := by
    have : p ^ e ∣ s := by
      have h2 : p ^ e ∣ s + p ^ e := by rw [hr] at q1 ⊢; rwa [hs] at q1
      simpa using h2
    exact_mod_cast this
  have u1 := unitmc p e hp s hsd r (by omega)
  rw [← choosemc, ← hs] at u1
  have u2 := unitmc p e hp N q2 r (by omega)
  have key := hpG.trans (hG r (by omega))
  have hr' : (p : ℤ) ^ e = (r : ℤ) + 1 := by exact_mod_cast hr
  have k2 : (p : ℤ) ^ (t + e) ∣ (((M + 1 : ℕ) : ℤ) * N * M.choose r) * mc (N + 1) r := by
    rw [pow_add]
    have := mul_dvd_mul key (dvd_refl ((p : ℤ) ^ e))
    refine this.trans (dvd_of_eq ?_)
    rw [hr']
    push_cast
    linear_combination ((M : ℤ) + 1) * M.choose r * mc_shift N r
  have k3 := hp'.pow_dvd_of_dvd_mul_right _ u1 (hp'.pow_dvd_of_dvd_mul_right _ u2 k2)
  have k4 : p ^ (t + e) ∣ (((M + 1 : ℕ) : ℤ) * N).natAbs := by
    rw [← Int.natCast_dvd]; exact_mod_cast k3
  rw [Int.natAbs_mul, ← Int.gcd_mul_lcm, hde, add_comm, pow_add, mul_assoc] at k4
  have k5 := Nat.dvd_of_mul_dvd_mul_left hq0 k4
  exact (Nat.Coprime.pow_left t ((Nat.Prime.coprime_iff_not_dvd hp).mpr hd')).dvd_of_dvd_mul_left k5

lemma inv_aux (n : ℕ) (k : ℚ) (s : Fin n → ℚ)
    (ht : ∀ i j : Fin n, k + (i : ℕ) + (j : ℕ) + 1 ≠ 0)
    (hs : ∀ i : Fin n, ∑ j : Fin n, s j / (k + (i : ℕ) + (j : ℕ) + 1) = 1) :
    (Matrix.of fun i j : Fin n => 1 / (k + ((i : ℕ) : ℚ) + ((j : ℕ) : ℚ) + 1)) *
      (Matrix.of fun i j : Fin n => s i * s j / (k + ((i : ℕ) : ℚ) + ((j : ℕ) : ℚ) + 1)) = 1 := by
  set P := (Matrix.of fun i j : Fin n => 1 / (k + ((i : ℕ) : ℚ) + ((j : ℕ) : ℚ) + 1)) *
      (Matrix.of fun i j : Fin n => s i * s j / (k + ((i : ℕ) : ℚ) + ((j : ℕ) : ℚ) + 1)) with hP
  have off : ∀ i l, i ≠ l → P i l = 0 := by
    intro i l hil
    have hne : ((l : ℕ) : ℚ) - (i : ℕ) ≠ 0 := by
      rw [sub_ne_zero]
      intro h
      have h' : (l : ℕ) = (i : ℕ) := by exact_mod_cast h
      exact hil (Fin.ext h'.symm)
    have : P i l = s l / (((l : ℕ) : ℚ) - (i : ℕ)) *
        (∑ j : Fin n, s j / (k + (i : ℕ) + (j : ℕ) + 1) -
          ∑ j : Fin n, s j / (k + (l : ℕ) + (j : ℕ) + 1)) := by
      rw [← sum_sub_distrib, mul_sum, hP, Matrix.mul_apply]
      refine sum_congr rfl fun j _ => ?_
      simp only [Matrix.of_apply]
      have h1 := ht i j
      have h2 := ht l j
      rw [show k + ((j : ℕ) : ℚ) + (l : ℕ) + 1 = k + (l : ℕ) + (j : ℕ) + 1 by ring]
      field_simp
      ring
    rw [this, hs, hs]; ring
  have row : ∀ i, ∑ l, P i l = 1 := by
    intro i
    simp only [hP, Matrix.mul_apply, Matrix.of_apply]
    rw [sum_comm]
    refine Eq.trans ?_ (hs i)
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum]
    have : ∑ l : Fin n, s j * s l / (k + (j : ℕ) + (l : ℕ) + 1) = s j := by
      simp_rw [mul_div_assoc]
      rw [← mul_sum, hs, mul_one]
    rw [this]; ring
  ext i l
  rcases eq_or_ne i l with rfl | h
  · rw [Matrix.one_apply_eq, ← row i]
    exact (sum_eq_single i (fun b _ hb => off i b hb.symm) (by simp)).symm
  · rw [Matrix.one_apply_ne h, off i l h]

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mse1849809_shifted_hilbert_gcd.main := by
  intro n hn k hk
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 1 := ⟨n - 1, by omega⟩
  have hk' : ∀ c : ℕ, c ≤ 2 * M → k + c + 1 ≠ 0 := by
    intro c hc h
    apply hk
    rw [Set.mem_Icc]; push_cast; omega
  have ht : ∀ i j : ℕ, i ≤ M → j ≤ M → k + i + j + 1 ≠ 0 := by
    intro i j hi hj
    have := hk' (i + j) (by omega)
    push_cast at this
    rwa [← add_assoc] at this
  let S : ℕ → ℤ := fun i => (-1) ^ (M - i) * T M k i
  let b : ℕ → ℕ → ℤ := fun i j => (-1) ^ (M - i) * (-1) ^ (M - j) * F1 M k i (M - i) j (M - j)
  have hb : ∀ i j : ℕ, i ≤ M → j ≤ M →
      ((b i j : ℤ) : ℚ) = (S i : ℚ) * S j / ((k + i + j + 1 : ℤ) : ℚ) := by
    intro i j hi hj
    have h3 : ((k + i + j + 1 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast ht i j hi hj
    rw [eq_div_iff h3]
    have := F1_eq M k i (M - i) j (M - j) (by omega) (by omega)
    norm_cast
    simp only [b, S]
    linear_combination (-1) ^ (M - i) * (-1) ^ (M - j) * this
  have hsum : ∀ i : ℕ, i ≤ M →
      ∑ j ∈ Finset.range (M + 1), (S j : ℚ) / ((k + i + j + 1 : ℤ) : ℚ) = 1 := fun i hi =>
    sumT M k i (M - i) (by omega) fun j hj => ht i j hi (by simpa [Nat.lt_succ_iff] using hj)
  have hrow : ∀ i : ℕ, i ≤ M → ∑ j ∈ Finset.range (M + 1), b i j = S i := by
    intro i hi
    have : ((∑ j ∈ Finset.range (M + 1), b i j : ℤ) : ℚ) = S i := by
      rw [Int.cast_sum, ← mul_one (S i : ℚ), ← hsum i hi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hb i j hi (by simpa [Nat.lt_succ_iff] using hj), mul_div_assoc]
    exact_mod_cast this
  refine ⟨Matrix.of fun i j => b i j, ?_, ?_⟩
  · have h := inv_aux (M + 1) k (fun j => S j)
      (fun i j => by exact_mod_cast ht i j (by omega) (by omega))
      (fun i => by
        have := hsum i (by omega)
        rw [Finset.sum_range] at this
        push_cast at this
        exact this)
    have h2 := Matrix.inv_eq_right_inv h
    intro i j
    rw [OMA.S_mse1849809_shifted_hilbert_gcd.A, h2, Matrix.of_apply, Matrix.of_apply,
      hb i j (by omega) (by omega)]
    push_cast
    rfl
  · have hN : k + M + 1 ≠ 0 := hk' M (by omega)
    apply Int.dvd_antisymm
    · rw [← Finset.normalize_gcd]; exact Int.nonneg_of_normalize_eq_self (normalize_idem _)
    · positivity
    · rw [show k + M + 1 = ((M + 1 : ℕ) : ℤ) + k by push_cast; ring] at hN
      apply final M _ hN
      intro r hr
      have h1 := sumC M r (M - r) k (by omega)
      rw [show ((M + 1 : ℕ) : ℤ) + k = k + M + 1 by push_cast; ring, ← h1]
      refine Finset.dvd_sum fun i hi => Dvd.dvd.mul_right ?_ _
      have hi' : i < M + 1 := by simpa using hi
      change _ ∣ S i
      rw [← hrow i (by omega)]
      refine Finset.dvd_sum fun j hj => ?_
      have hj' : j < M + 1 := by simpa using hj
      exact Finset.gcd_dvd (f := fun p : Fin (M + 1) × Fin (M + 1) =>
        (Matrix.of fun i j : Fin (M + 1) => b i j) p.1 p.2)
        (Finset.mem_univ ((⟨i, hi'⟩, ⟨j, hj'⟩) : Fin (M + 1) × Fin (M + 1)))
    · apply Finset.dvd_gcd
      rintro ⟨i, j⟩ -
      have hi : (i : ℕ) ≤ M := by omega
      have hj : (j : ℕ) ≤ M := by omega
      have e1 := F1_eq M k i (M - i) j (M - j) (by omega) (by omega)
      have e2 := F2_eq M k i (M - i) j (M - j) (by omega) (by omega)
      have e := mul_left_cancel₀ (ht i j hi hj) (e1.trans e2.symm)
      simp only [Matrix.of_apply, b]
      apply Dvd.dvd.mul_left
      apply Int.coe_lcm_dvd
      · rw [e, F2]; push_cast; exact Dvd.intro _ rfl
      · rw [F1, show ((M + 1 : ℕ) : ℤ) + k = k + M + 1 by push_cast; ring]; exact Dvd.intro _ rfl
