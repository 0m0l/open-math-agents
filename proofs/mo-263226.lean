import OMAStatements.S_mo_263226

open OMA.S_mo_263226

namespace OMA.P_mo_263226

open Polynomial Polynomial.Chebyshev

lemma vS (n : ℕ) : V n = S ℤ (n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [V]
  | one => simp [V]
  | more n h0 h1 =>
    rw [V, h0, h1]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, S_add_two]

lemma vm (n : ℕ) : IsMonicOfDegree (V n) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [V]
  | one => simpa [V] using isMonicOfDegree_X ℤ
  | more n h0 h1 =>
    rw [V]
    have h := (isMonicOfDegree_X ℤ).mul h1
    have h' : IsMonicOfDegree (X * V (n + 1)) (n + 2) := by
      convert h using 1 <;> omega
    exact h'.sub (by rw [h0.natDegree_eq]; omega)

lemma reflect {A : Type*} [CommRing A] (f : ℤ → A) (x : A) (c : ℤ)
    (rec : ∀ t, f (t + 1) = x * f t - f (t - 1)) (hc : f c = 0) :
    ∀ t : ℤ, f (c + t) = -f (c - t) := by
  intro t
  induction t using Polynomial.Chebyshev.induct' with
  | zero => simp [hc]
  | one => rw [rec c, hc, mul_zero, zero_sub]
  | add_two n ih1 ih0 =>
    have h1 := rec (c + ((n : ℤ) + 1))
    rw [show c + ((n : ℤ) + 1) + 1 = c + ((n : ℤ) + 2) by omega,
      show c + ((n : ℤ) + 1) - 1 = c + (n : ℤ) by omega] at h1
    have h2 := rec (c - ((n : ℤ) + 1))
    rw [show c - ((n : ℤ) + 1) + 1 = c - (n : ℤ) by omega,
      show c - ((n : ℤ) + 1) - 1 = c - ((n : ℤ) + 2) by omega] at h2
    linear_combination h1 + h2 + x * ih1 - ih0
  | neg t ih =>
    rw [show c + -t = c - t by omega, show c - -t = c + t by omega, ih, neg_neg]

end OMA.P_mo_263226

open OMA.P_mo_263226 Polynomial Polynomial.Chebyshev

theorem OMA.solution : type_of% @OMA.S_mo_263226.main := by
  intro k
  let I : Ideal ℤ[X] := Ideal.span {V (k + 1)}
  let f : ℤ → ℤ[X] ⧸ I := fun t => Ideal.Quotient.mk I (S ℤ t)
  let c : ℤ := (k : ℤ) + 1
  have hf (n : ℕ) : Ideal.Quotient.mk I (V n) = f n := by rw [vS]
  have hc : f c = 0 := by
    rw [show c = ((k + 1 : ℕ) : ℤ) by simp [c], ← hf]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hrec (t : ℤ) : f (t + 1) = Ideal.Quotient.mk I X * f t - f (t - 1) := by
    simp only [f, S_add_one ℤ t, map_sub, map_mul]
  have hr (t : ℤ) : f t = -f (2 * c - t) := by
    have h := reflect f (Ideal.Quotient.mk I X) c hrec hc (t - c)
    rwa [show c + (t - c) = t by omega, show c - (t - c) = 2 * c - t by omega] at h
  have hneg (t : ℤ) : f (-t - 2) = -f t := by simp [f]
  have hzero : f (-1) = 0 := by simp [f]
  have hper (n : ℕ) : f (↑(n + 2 * (k + 2)) : ℤ) = f n := by
    rw [hr (↑(n + 2 * (k + 2))), show 2 * c - ↑(n + 2 * (k + 2)) = -(n : ℤ) - 2 by
      push_cast; dsimp [c]; omega, hneg, neg_neg]
  have hclass (n : ℕ) : f n = 0 ∨ ∃ r : ℕ, r ≤ k ∧ (f n = f r ∨ f n = -f r) := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : k ≥ n
      · exact Or.inr ⟨n, hn, Or.inl rfl⟩
      by_cases hlarge : 2 * (k + 2) ≤ n
      · have he : n - 2 * (k + 2) + 2 * (k + 2) = n := by omega
        have hp := hper (n - 2 * (k + 2))
        rw [he] at hp
        rw [hp]
        exact ih _ (by omega)
      by_cases he : n = k + 1
      · subst n
        exact Or.inl (by simpa [c] using hc)
      by_cases he' : n = 2 * k + 3
      · left
        rw [hr n, show 2 * c - (n : ℤ) = -1 by dsimp [c]; omega, hzero, neg_zero]
      · right
        refine ⟨2 * (k + 1) - n, by omega, Or.inr ?_⟩
        rw [hr n]
        congr 2
        dsimp [c]
        omega
  have hd (p : ℤ[X]) (hp : p.natDegree ≤ k) (hm : p ∈ I) : p = 0 := by
    by_contra h
    have hl := natDegree_le_of_dvd (Ideal.mem_span_singleton.mp hm) h
    rw [(vm (k + 1)).natDegree_eq] at hl
    omega
  have dv (a : ℕ) : (V a).natDegree = a := (vm a).natDegree_eq
  have cv (a : ℕ) : (V a).coeff a = 1 := by simpa only [dv a] using (vm a).monic.coeff_natDegree
  change (∀ n : ℕ, n ≤ k → V (n + k + 2) + V (k - n) ∈ I) ∧
    (∀ n : ℕ, V (n + 2 * (k + 2)) - V n ∈ I) ∧
    (∀ n : ℕ, V n ∈ I ∨ ∃ r : ℕ, r ≤ k ∧ (V n - V r ∈ I ∨ V n + V r ∈ I)) ∧
    (∀ a : ℕ, a ≤ k → V a ∉ I) ∧
    (∀ a b : ℕ, a ≤ k → b ≤ k → V a - V b ∈ I → a = b) ∧
    (∀ a b : ℕ, a ≤ k → b ≤ k → V a + V b ∉ I)
  simp only [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_sub, hf,
    sub_eq_zero, add_eq_zero_iff_eq_neg] at ⊢
  refine ⟨?_, hper, hclass, ?_, ?_, ?_⟩
  · intro n hn
    rw [hr (↑(n + k + 2))]
    congr 2
    dsimp [c]
    omega
  · intro a ha h
    exact (vm a).ne_zero (hd _ (by rwa [dv]) (Ideal.Quotient.eq_zero_iff_mem.mp ((hf a).trans h)))
  · intro a b ha hb h
    have hmem : V a - V b ∈ I := Ideal.Quotient.eq.mp ((hf a).trans (h.trans (hf b).symm))
    have he := hd _ ((natDegree_sub_le (V a) (V b)).trans (by rw [dv, dv]; exact max_le ha hb)) hmem
    exact (dv a).symm.trans (congrArg natDegree (sub_eq_zero.mp he)) |>.trans (dv b)
  · intro a b ha hb h
    have hmem : V a + V b ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by
      rw [map_add, hf, hf, h, neg_add_cancel])
    have he := hd _ ((natDegree_add_le (V a) (V b)).trans (by rw [dv, dv]; exact max_le ha hb)) hmem
    have hcoeff := congrArg (fun p : ℤ[X] => p.coeff (max a b)) he
    simp only [coeff_add, coeff_zero] at hcoeff
    rcases lt_trichotomy a b with hab | hab | hab
    · rw [max_eq_right hab.le, coeff_eq_zero_of_natDegree_lt (p := V a) (by simpa only [dv a] using hab), cv] at hcoeff
      omega
    · subst b
      rw [max_self, cv] at hcoeff
      omega
    · rw [max_eq_left hab.le, cv, coeff_eq_zero_of_natDegree_lt (p := V b) (by simpa only [dv b] using hab)] at hcoeff
      omega
