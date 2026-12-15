import OMAReductions.R_Erdos364_erdos_364_variants_strong_R1

/-!
A reduction of the case of three powerful numbers outside arithmetic progression.
Write the entries as `a, a+h, a+w`, with `0<h<w`. A fixed algebraic relation
with nonzero homogeneous section at `a=0` bounds `a` by a power of `w`, except
when `h/w` is a root of that section. The exponent in the fixed-ratio problem
can depend on the ratio because the exceptional set is finite.
-/

namespace OMA.R_Erdos364_erdos_364_variants_strong_R1_H1_R2

/-- A polynomial bound for each fixed gap ratio, with its own exponent. -/
def H1 : Prop :=
  ∀ r : ℚ, ∃ E : ℕ, ∀ a h w : ℕ, 0 < h → h < w → w ≠ 2 * h →
    Nat.Powerful a → Nat.Powerful (a + h) → Nat.Powerful (a + w) →
    (h : ℚ) / w = r → a ≤ w ^ E

/-- All sufficiently narrow triples lie on one fixed polynomial locus. Its
section at `a=0` is the nonzero binary form `w^(d+deg P) P(h/w)`. Any homogeneous
relation in `a,h,w` has this form after canceling common factors of `a`. -/
def H2 : Prop :=
  ∃ K d : ℕ, ∃ (P : Polynomial ℤ) (Q : MvPolynomial (Fin 3) ℤ), P ≠ 0 ∧
    ∀ a h w : ℕ, 0 < h → h < w → w ≠ 2 * h →
    Nat.Powerful a → Nat.Powerful (a + h) → Nat.Powerful (a + w) → w ^ K < a →
    (w : ℤ) ^ d * (P.scaleRoots (w : ℤ)).eval (h : ℤ) =
      (a : ℤ) * MvPolynomial.eval ![(a : ℤ), (h : ℤ), (w : ℤ)] Q

lemma scaled_eval (P : Polynomial ℤ) (h w : ℕ) (hw : 0 < w) :
    (((P.scaleRoots (w : ℤ)).eval (h : ℤ) : ℤ) : ℚ) =
      (w : ℚ) ^ P.natDegree * (P.map (Int.castRingHom ℚ)).eval ((h : ℚ) / w) := by
  let f := Int.castRingHom ℚ
  have hw' : (w : ℚ) ≠ 0 := by exact_mod_cast hw.ne'
  have he := Polynomial.scaleRoots_eval₂_mul (p := P) f ((h : ℚ) / w) (w : ℤ)
  have harg : f (w : ℤ) * ((h : ℚ) / w) = f (h : ℤ) := by
    change (w : ℚ) * ((h : ℚ) / w) = h
    field_simp
  rw [harg, Polynomial.eval₂_at_apply] at he
  simpa [f, Polynomial.eval_map] using he

lemma bounded_eval (P : Polynomial ℚ) : ∃ C : ℕ, ∀ r : ℚ, 0 ≤ r → r ≤ 1 → |P.eval r| ≤ C := by
  obtain ⟨C, hC⟩ := exists_nat_gt (∑ i ∈ P.support, |P.coeff i|)
  refine ⟨C, ?_⟩
  intro r hr hr1
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply le_trans _ hC.le
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul, abs_pow, abs_of_nonneg hr]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hr hr1)

lemma integer_bound (hf : H1) (hg : H2) : ∃ E : ℕ, ∀ a h w : ℕ,
    0 < h → h < w → w ≠ 2 * h → Nat.Powerful a → Nat.Powerful (a+h) → Nat.Powerful (a+w) →
    a ≤ w ^ E := by
  classical
  obtain ⟨K,d,P,Q,hP,relation⟩ := hg
  let p := P.map (Int.castRingHom ℚ)
  have hp : p ≠ 0 := (Polynomial.map_ne_zero_iff (f := Int.castRingHom ℚ) Int.cast_injective).mpr hP
  obtain ⟨C, bound⟩ := bounded_eval p
  choose exponent fixed using hf
  let roots := p.roots.toFinset
  let E := max K (max (roots.sup exponent) (C + (d + P.natDegree)))
  refine ⟨E, ?_⟩
  intro a h w hh hhw hn pa pb pc
  have hw : 0 < w := by omega
  have hw2 : 2 ≤ w := by omega
  have raise {m : ℕ} (hm : m ≤ E) : w ^ m ≤ w ^ E := Nat.pow_le_pow_right hw hm
  by_cases small : a ≤ w ^ K
  · exact small.trans (raise (le_max_left ..))
  let r := (h : ℚ) / w
  let z := MvPolynomial.eval ![(a : ℤ), (h : ℤ), (w : ℤ)] Q
  have he : (w : ℚ) ^ (d + P.natDegree) * p.eval r = (a : ℚ) * (z : ℚ) := by
    have hez := relation a h w hh hhw hn pa pb pc (by omega)
    have heq := congrArg (Int.castRingHom ℚ) hez
    change (Int.castRingHom ℚ) (_ * _) = (Int.castRingHom ℚ) ((a : ℤ) * z) at heq
    simp only [map_mul, map_pow, Int.coe_castRingHom, Int.cast_natCast] at heq
    rw [scaled_eval P h w hw] at heq
    simpa only [pow_add, mul_assoc] using heq
  by_cases hz : z = 0
  · have hroot : p.eval r = 0 := by
      rw [hz, Int.cast_zero, mul_zero] at he
      exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (by exact_mod_cast hw.ne'))
    have hrmem : r ∈ roots := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hroot)
    apply (fixed r a h w hh hhw hn pa pb pc rfl).trans
    apply raise
    exact (Finset.le_sup hrmem).trans ((le_max_left ..).trans (le_max_right ..))
  · have hz1 : (1 : ℚ) ≤ |(z : ℚ)| := by
      have hpos : (0 : ℤ) < |z| := abs_pos.mpr hz
      exact_mod_cast (show (1 : ℤ) ≤ |z| by omega)
    have hr0 : 0 ≤ r := by dsimp [r]; positivity
    have hr1 : r ≤ 1 := (div_le_one (by exact_mod_cast hw)).mpr (by exact_mod_cast hhw.le)
    have hab : (a : ℚ) ≤ (w : ℚ) ^ (d + P.natDegree) * (C : ℚ) := calc
      (a : ℚ) ≤ (a : ℚ) * |(z : ℚ)| := le_mul_of_one_le_right (Nat.cast_nonneg _) hz1
      _ = |(a : ℚ) * (z : ℚ)| := by rw [abs_mul, abs_of_nonneg (show (0 : ℚ) ≤ a from Nat.cast_nonneg a)]
      _ = |(w : ℚ) ^ (d + P.natDegree) * p.eval r| := congrArg abs he.symm
      _ = (w : ℚ) ^ (d + P.natDegree) * |p.eval r| := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (w : ℚ) ^ (d + P.natDegree))]
      _ ≤ _ := mul_le_mul_of_nonneg_left (bound r hr0 hr1) (by positivity)
    have hab' : a ≤ w ^ (d + P.natDegree) * C := by exact_mod_cast hab
    have hC : C ≤ w ^ C := (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left hw2 _)
    apply hab'.trans
    calc
      _ ≤ w ^ (d + P.natDegree) * w ^ C := Nat.mul_le_mul_left _ hC
      _ = w ^ (C + (d + P.natDegree)) := by rw [pow_add w C (d + P.natDegree), mul_comm]
      _ ≤ _ := raise ((le_max_right ..).trans (le_max_right ..))

theorem main : H1 → H2 → OMA.R_Erdos364_erdos_364_variants_strong_R1.H1 := by
  intro hf hg
  obtain ⟨E, hE⟩ := integer_bound hf hg
  let n := E + 1
  have hn : (0 : ℝ) < n := by dsimp [n]; positivity
  refine ⟨1 / (n : ℝ), by positivity, 1, ?_⟩
  intro a b c _ hab hbc pa pb pc hap
  let h := b - a
  let w := c - a
  have hsum : a + h = b := by dsimp [h]; omega
  have wsum : a + w = c := by dsimp [w]; omega
  have hw : 2 ≤ w := by dsimp [w]; omega
  have bound := hE a h w (by dsimp [h]; omega) (by dsimp [h,w]; omega)
    (by dsimp [h,w]; omega) pa (hsum.symm ▸ pb) (wsum.symm ▸ pc)
  have hlt : a < w ^ n := bound.trans_lt (by
    change w ^ E < w ^ (E + 1)
    exact pow_lt_pow_right₀ (by omega) (by omega))
  have hlt' : (a : ℝ) < (w : ℝ) ^ n := by exact_mod_cast hlt
  have hpow : (a : ℝ) ^ (1 / (n : ℝ)) < (w : ℝ) := calc
    _ < ((w : ℝ) ^ n) ^ (1 / (n : ℝ)) := Real.rpow_lt_rpow (by positivity) hlt' (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hn.ne', Real.rpow_one]
  simpa only [w, Nat.cast_sub (hab.trans hbc).le] using hpow

end OMA.R_Erdos364_erdos_364_variants_strong_R1_H1_R2
