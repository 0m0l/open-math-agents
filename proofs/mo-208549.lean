import OMAStatements.S_mo_208549
import Mathlib

namespace AlmostRat

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

lemma orbit (v : AbsoluteValue L ℝ) (hi : ∀ σ : L ≃ₐ[K] L, ∀ x, v (σ x) = v x)
    (σ : L ≃ₐ[K] L) (x z : L) (hz : σ z = z) :
    v (σ x - x) ≤ 2 * v (x - z) ∧
    ((∀ a b, v (a + b) ≤ max (v a) (v b)) → v (σ x - x) ≤ v (x - z)) := by
  have he : σ x - x = σ (x - z) + -(x - z) := by rw [map_sub, hz]; ring
  rw [he, two_mul]
  constructor
  · simpa only [hi, v.map_neg] using v.add_le (σ (x - z)) (-(x - z))
  · intro hu
    simpa only [hi, v.map_neg, max_self] using hu (σ (x - z)) (-(x - z))

lemma ultra {ι : Type*} (v : AbsoluteValue L ℝ)
    (hu : ∀ a b, v (a + b) ≤ max (v a) (v b)) (f : ι → L)
    (s : Finset ι) (e : ℝ) (he : 0 ≤ e) (hf : ∀ i, v (f i) ≤ e) :
    v (∑ i ∈ s, f i) ≤ e := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using he
  | @insert i s h ih =>
    rw [Finset.sum_insert h]
    exact (hu _ _).trans (max_le (hf i) ih)

end AlmostRat

open AlmostRat

theorem OMA.solution : type_of% @OMA.S_mo_208549.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K L _ _ _ _ _ _ n p
    classical
    letI : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
    let d := Module.finrank K L
    have hd : 0 < d := Module.finrank_pos
    have hc : Fintype.card (L ≃ₐ[K] L) = d :=
      Fintype.card_eq_nat_card.trans (IsGalois.card_aut_eq_finrank K L)
    let q := fun j => Algebra.trace K L (p j) / (d : K)
    have hsum (v : AbsoluteValue L ℝ) (j : Fin n) :
        v (p j - algebraMap K L (q j)) * v (d : L) =
          v (∑ σ : L ≃ₐ[K] L, (σ (p j) - p j)) := by
      have hn : (d : L) ≠ 0 := by exact_mod_cast hd.ne'
      rw [v.map_sub, ← map_mul, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, hc, nsmul_eq_mul, ← trace_eq_sum_automorphisms]
      dsimp [q]
      rw [map_div₀, map_natCast, sub_mul, div_mul_cancel₀ _ hn, mul_comm (p j)]
    refine ⟨q, ?_, ?_, ?_⟩
    · intro v e hv h j
      apply le_of_mul_le_mul_right _ (show (0 : ℝ) < d by exact_mod_cast hd)
      calc
        _ = v (∑ σ : L ≃ₐ[K] L, (σ (p j) - p j)) := by
          rw [← hsum, show v (d : L) = (d : ℝ) from hv]
        _ ≤ _ := (v.sum_le _ _).trans (Finset.sum_le_sum (fun σ _ => h σ j) |>.trans
          (by rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul, mul_comm]))
    · intro v hu hv
      have bound (j : Fin n) (e : ℝ) (he : 0 ≤ e)
          (h : ∀ σ : L ≃ₐ[K] L, v (σ (p j) - p j) ≤ e) :
          v (p j - algebraMap K L (q j)) ≤ e := by
        have h' := hsum v j
        rw [show v (d : L) = 1 from hv, mul_one] at h'
        rw [h']
        exact ultra v hu _ _ e he h
      exact ⟨fun e he h j => bound j e he (fun σ => h σ j),
        fun hi r j => bound j _ (v.nonneg _) (fun σ =>
          (orbit v hi σ (p j) _ (σ.commutes (r j))).2 hu)⟩
    · intro v r e hi h
      constructor
      · exact fun σ j => (orbit v hi σ (p j) _ (σ.commutes (r j))).1.trans
          (mul_le_mul_of_nonneg_left (h j) (by norm_num))
      · exact fun hu σ j => ((orbit v hi σ (p j) _ (σ.commutes (r j))).2 hu).trans (h j)
  · intro K L _ _ _ _ _ v hu hi x y h
    let E := IntermediateField.adjoin K ({y} : Set L)
    change x ∈ E
    rw [← IsGalois.fixedField_fixingSubgroup E, IntermediateField.mem_fixedField_iff]
    intro σ hs
    have hy : σ y = y := (IntermediateField.mem_fixingSubgroup_iff E σ).mp hs y
      (IntermediateField.subset_adjoin K _ (Set.mem_singleton y))
    by_contra hn
    have hh := h σ hn
    rw [v.map_sub y x] at hh
    exact hh.not_ge ((orbit v hi σ x y hy).2 hu)
  · intro K L _ _ _ _ _ v x
    constructor
    · rintro ⟨r, rfl⟩ e he σ
      simpa [σ.commutes] using he
    · intro h
      apply IntermediateField.mem_bot.mp
      apply (IsGalois.mem_bot_iff_fixed x).mpr
      intro σ
      by_contra hn
      exact lt_irrefl _ (h _ (v.pos (sub_ne_zero.mpr hn)) σ)
  · intro S hp N e he
    let P := ∏ q ∈ S, q ^ (N + 1)
    have hP : 0 < P := Finset.prod_pos fun q hq => pow_pos (hp q hq).pos _
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * Real.sqrt 2 / e)
    let D := P * k + 1
    have hD : 0 < D := Nat.succ_pos _
    let t : ℚ := (P : ℚ) / D
    have ht : 0 < t := by unfold t; positivity
    refine ⟨Real.sqrt 2 * t, 2 * t ^ 2, ?_, ?_, ?_, ?_⟩
    · rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast
      rfl
    · exact fun r => ((irrational_sqrt_two.mul_ratCast ht.ne').ne_rat r).symm
    · have h : 0 < Real.sqrt 2 * (t : ℝ) := by positivity
      rw [abs_of_neg (by linarith)]
      unfold t
      push_cast
      rw [show -( -(Real.sqrt 2 * ((P : ℝ) / D)) - Real.sqrt 2 * ((P : ℝ) / D)) =
          (2 * Real.sqrt 2 * P) / D by ring]
      apply (div_lt_iff₀ (by positivity : (0 : ℝ) < D)).mpr
      unfold D
      push_cast
      have hh := mul_lt_mul_of_pos_right ((div_lt_iff₀ he).mp hk)
        (show (0 : ℝ) < P by positivity)
      linarith
    · intro q hq
      have hpow : q ^ (N + 1) ∣ P := Finset.dvd_prod_of_mem (fun i => i ^ (N + 1)) hq
      have hqP : q ∣ P := (dvd_pow_self _ (Nat.succ_ne_zero N)).trans hpow
      have hqD : ¬ q ∣ D := by
        intro h
        exact (hp q hq).not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left hqP k)).mp h)
      refine ⟨8 * (P : ℤ) ^ 2, (D : ℤ) ^ 2, by positivity, ?_, ?_, ?_⟩
      · unfold t
        push_cast
        rw [div_pow]
        ring
      · have hN : q ^ N ∣ P := (pow_dvd_pow q (Nat.le_succ N)).trans hpow
        have hZ : (q : ℤ) ^ N ∣ (P : ℤ) := by exact_mod_cast hN
        rw [Nat.mul_comm, pow_mul]
        exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hZ 2) _
      · exact_mod_cast (show ¬ q ∣ D ^ 2 from fun h => hqD ((hp q hq).dvd_of_dvd_pow h))
