import OMAStatements.S_mo_424285

open OMA.S_mo_424285 Finset
noncomputable section
namespace FixedLayer

-- Averaging over one new coordinate cancels the mixed term in the square.
private theorem moment (k : ℕ) (hk : 3 ≤ k) (z : Fin k) (n : ℕ) :
    ∑ f : Fin n → Fin k, ((fiber f z).card - (n : ℝ) / k) ^ 2 ≤
      (n : ℝ) * (k : ℝ) ^ n := by
  have h : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  induction n with
  | zero => simp [fiber]
  | succ n ih =>
    let e := Fin.consEquiv (n := n) (fun _ => Fin k)
    rw [← e.sum_comp, Fintype.sum_prod_type, sum_comm]
    have aux (f : Fin n → Fin k) :
        ∑ a : Fin k, ((fiber (e (a,f)) z).card - ((n+1 : ℕ) : ℝ) / k) ^ 2 ≤
          k * (((fiber f z).card - (n : ℝ) / k) ^ 2 + 1) := by
      let t : ℝ := (fiber f z).card - (n : ℝ) / k
      have one (a : Fin k) :
          ((fiber (e (a,f)) z).card - ((n+1 : ℕ) : ℝ) / k) ^ 2 =
            (t - 1 / k) ^ 2 + (if a = z then 2 * (t - 1 / k) + 1 else 0) := by
        have cnt : (fiber (e (a,f)) z).card = (if a = z then 1 else 0) + (fiber f z).card := by
          simp only [fiber, card_filter, Fin.sum_univ_succ, e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
        rw [cnt]
        unfold t
        split <;> push_cast <;> ring
      simp_rw [one]
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [sum_ite_eq', mem_univ, if_true]
      change _ ≤ (k : ℝ) * (t ^ 2 + 1)
      have h1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      field_simp
      nlinarith [sq_nonneg ((k : ℝ) - 1)]
    refine (sum_le_sum (fun f _ => aux f)).trans ?_
    rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left ih h.le]

-- A window of radius 2√n contains at least three quarters of all the words.
private theorem layer (k n : ℕ) (hk : 3 ≤ k) (hn : 1 ≤ n) (z : Fin k) :
    ∃ m : ℕ, (1 / 8 : ℝ) * (k : ℝ)^n / Real.sqrt n ≤
      ((univ.filter (fun f : Fin n → Fin k => (fiber f z).card = m)).card : ℝ) := by
  let r := Real.sqrt n
  let u : ℝ := n / (k : ℝ)
  let D (f : Fin n → Fin k) := (fiber f z).card
  let I := Finset.Icc ⌈u - 2*r⌉₊ ⌊u + 2*r⌋₊
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr2 : r ^ 2 = n := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr : 1 ≤ r := by nlinarith
  have hu : 0 ≤ u := by unfold u; positivity
  have hi : (I.card : ℝ) ≤ 5*r := by
    unfold I
    rw [Nat.card_Icc]
    by_cases h : ⌈u - 2*r⌉₊ ≤ ⌊u + 2*r⌋₊ + 1
    · rw [Nat.cast_sub h]
      push_cast
      linarith [Nat.le_ceil (u - 2*r), Nat.floor_le (show 0 ≤ u + 2*r by positivity)]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h)]
      simp; positivity
  have bound (f : Fin n → Fin k) :
      4 * (n : ℝ) ≤ ((D f : ℝ) - u)^2 +
        4 * n * (if D f ∈ I then (1 : ℝ) else 0) := by
    split
    · nlinarith [sq_nonneg ((D f : ℝ) - u)]
    next h =>
      have far : ¬ (u - 2*r ≤ (D f : ℝ) ∧ (D f : ℝ) ≤ u + 2*r) :=
        fun H => h (mem_Icc.mpr ⟨Nat.ceil_le.mpr H.1, Nat.le_floor H.2⟩)
      rcases lt_or_ge ((D f : ℝ)) (u - 2*r) with h₁ | h₁
      · nlinarith [sq_nonneg ((D f : ℝ) - u + 2*r),
          mul_nonneg hr0 (sub_nonneg.mpr h₁.le)]
      · have h₂ : u + 2*r < (D f : ℝ) := lt_of_not_ge fun h₃ => far ⟨h₁,h₃⟩
        nlinarith [sq_nonneg ((D f : ℝ) - u - 2*r),
          mul_nonneg hr0 (sub_nonneg.mpr h₂.le)]
  have total := sum_le_sum (s := univ) (fun f _ => bound f)
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, sum_add_distrib, ← mul_sum, sum_boole] at total
  push_cast at total
  have mom : ∑ f, ((D f : ℝ) - u)^2 ≤ n * (k : ℝ)^n := moment k hk z n
  have hn0 : 0 < (n : ℝ) := by linarith
  have mass : 3 * (k : ℝ)^n ≤ 4 * ((univ.filter (fun f => D f ∈ I)).card : ℝ) := by
    apply le_of_mul_le_mul_left _ hn0
    nlinarith
  rw [← sum_card_fiberwise_eq_card_filter] at mass
  push_cast at mass
  by_contra! bad
  have upper := sum_le_sum (s := I) (fun m _ => (bad m).le)
  rw [sum_const, nsmul_eq_mul] at upper
  have hrp : 0 < r := by linarith
  have hK : 0 < (k : ℝ)^n := by positivity
  have hh := mul_le_mul_of_nonneg_right hi (show 0 ≤ 1 / 8 * (k : ℝ)^n / r by positivity)
  have he : 5 * r * (1 / 8 * (k : ℝ)^n / r) = 5 / 8 * (k : ℝ)^n := by field_simp
  rw [he] at hh
  change _ ≤ (I.card : ℝ) * (1 / 8 * (k : ℝ)^n / r) at upper
  exact (by linarith : False)

end FixedLayer

theorem OMA.solution : type_of% @OMA.S_mo_424285.main := by
  refine ⟨1 / 8, by norm_num, ?_⟩
  intro k n hk hn
  let z : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨1, by omega⟩
  have hb : b ≠ z := by simp [b, z]
  obtain ⟨m, hm⟩ := FixedLayer.layer k n hk hn z
  let S : Fin k → Set (Finset (Fin n)) := fun j => {s | j = z → s.card = m}
  refine ⟨S, ?_, hm.trans ?_⟩
  · rintro ⟨W, f, ⟨i, hi⟩, line⟩
    let g (j : Fin k) (t : Fin n) := if t ∈ W then j else f t
    have he (j : Fin k) : (fiber (g j) z).card = m := line j z rfl
    have sub : fiber (g b) z ⊂ fiber (g z) z := by
      constructor
      · intro t ht
        simp only [fiber, mem_filter, mem_univ, true_and, g] at ht ⊢
        split <;> simp_all
      · intro h
        have h' := h (show i ∈ fiber (g z) z by simp [fiber, g, hi])
        simp [fiber, g, hi, hb] at h'
    exact (card_lt_card sub).ne ((he b).trans (he z).symm)
  · apply Nat.cast_le.mpr
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    intro f hf j hj
    subst j
    exact (mem_filter.mp hf).2
