import OMAReductions.R_Erdos1152_erdos_1152_R2

/-!
# An exponential bound for divided differences

Alternate quantile slices of the restricted Lebesgue measure give interpolation
nodes in the set, with explicit lower bounds on their gaps. The products of
gaps in the Lagrange denominators are controlled by factorials. The factorial
estimate uses the finite binomial theorem and a finite geometric sum.

For the numerators, multiplying a polynomial by a linear factor expresses its
divided difference on a row in terms of two divided differences of the original
polynomial. On the interval `[-1, 1]`, this costs at most a factor
of three for each factor in a Lagrange numerator.
-/


open MeasureTheory Set

private theorem e1152_nodes (K : Set ℝ) (hK : MeasurableSet K)
    (hsub : K ⊆ Set.Icc (-1 : ℝ) 1) (hμ : 0 < (volume K).toReal) (d : ℕ) :
    ∃ t : Fin (d+1) → ℝ, (∀ i, t i ∈ K) ∧
      (∀ i j, i < j → ((j.val : ℝ) - (i.val : ℝ)) *
        ((volume K).toReal / (2*(d:ℝ)+2)) ≤ t j - t i) := by
  let F (x : ℝ) := volume.real (K ∩ Iic x)
  have hfin : volume K ≠ ⊤ := measure_ne_top_of_subset hsub (by simp)
  have hcut (x : ℝ) : volume (K ∩ Iic x) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hfin
  have monoF : Monotone F := fun a b hab =>
    measureReal_mono (inter_subset_inter_right K (Iic_subset_Iic.mpr hab)) (hcut b)
  have hdiff {a b : ℝ} (hab : a ≤ b) :
      volume.real (K ∩ Ioc a b) = F b - F a := by
    have heq : (K ∩ Iic b) \ (K ∩ Iic a) = K ∩ Ioc a b := by
      ext x
      simp only [mem_sdiff, mem_inter_iff, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨⟨hx, hxb⟩, hn⟩
        exact ⟨hx, lt_of_not_ge (fun hxa => hn ⟨hx, hxa⟩), hxb⟩
      · rintro ⟨hx, hax, hxb⟩
        exact ⟨⟨hx,hxb⟩, fun hh => (not_le_of_gt hax) hh.2⟩
    rw [← heq]
    exact measureReal_sdiff (inter_subset_inter_right K (Iic_subset_Iic.mpr hab))
      (hK.inter measurableSet_Iic) (hcut b)
  have hbound {a b : ℝ} (hab : a ≤ b) : F b - F a ≤ b - a := by
    rw [← hdiff hab, ← Real.volume_real_Ioc_of_le hab]
    exact measureReal_mono inter_subset_right (by simp)
  have hcont : Continuous F := by
    apply LipschitzWith.continuous (K := 1)
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    rcases le_total x y with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr (monoF h)), abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [hbound h]
    · rw [abs_of_nonneg (sub_nonneg.mpr (monoF h)), abs_of_nonneg (sub_nonneg.mpr h)]
      exact hbound h
  have hm : F (-1) = 0 := by
    have hs : K ∩ Iic (-1 : ℝ) ⊆ {(-1 : ℝ)} := by
      intro x hx
      exact le_antisymm hx.2 (hsub hx.1).1
    have hz : volume (K ∩ Iic (-1 : ℝ)) = 0 := measure_mono_null hs (by simp)
    simp [F, measureReal_def, hz]
  have hp : F 1 = (volume K).toReal := by
    have hs : K ⊆ Iic (1 : ℝ) := fun x hx => (hsub hx).2
    simp [F, inter_eq_left.mpr hs, measureReal_def]
  let δ : ℝ := (volume K).toReal / (2*(d:ℝ)+2)
  have hδ : 0 < δ := div_pos hμ (by positivity)
  have hδ_eq : (2*(d:ℝ)+2) * δ = (volume K).toReal := by
    dsimp [δ]
    field_simp
  have hfiber (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ (volume K).toReal) : ∃ x, F x = z := by
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (a := (-1 : ℝ)) (b := 1)
      (by norm_num) hcont.continuousOn (show z ∈ Icc (F (-1)) (F 1) by simpa [hm, hp] using And.intro hz hz')
    exact ⟨x,hx⟩
  have hex (j : Fin (d+1)) : ∃ x ∈ K,
      (2*(j.val:ℝ))*δ ≤ F x ∧ F x ≤ (2*(j.val:ℝ)+1)*δ := by
    have hj : (j.val : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show j.val ≤ d by omega)
    have hupper : (2*(j.val:ℝ)+1)*δ ≤ (volume K).toReal := by
      rw [← hδ_eq]
      exact mul_le_mul_of_nonneg_right (by linarith) hδ.le
    have hgap : (2*(j.val:ℝ))*δ < (2*(j.val:ℝ)+1)*δ :=
      mul_lt_mul_of_pos_right (by linarith) hδ
    obtain ⟨u, hu⟩ := hfiber _ (by positivity) (hgap.le.trans hupper)
    obtain ⟨v, hv⟩ := hfiber _ (by positivity) hupper
    have huv : u < v := by
      by_contra! h
      have := monoF h
      linarith
    have hpos : 0 < volume.real (K ∩ Ioc u v) := by rw [hdiff huv.le, hu, hv]; linarith
    have hne : (K ∩ Ioc u v).Nonempty := by
      by_contra! h
      simp [h] at hpos
    obtain ⟨x, hxK, hux, hxv⟩ := hne
    exact ⟨x, hxK, hu ▸ monoF hux.le, hv ▸ monoF hxv⟩
  choose t htK htr using hex
  refine ⟨t, htK, ?_⟩
  intro i j hij
  have hij' : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
    exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  have hlevel : (2*(i.val:ℝ)+1)*δ < (2*(j.val:ℝ))*δ :=
    mul_lt_mul_of_pos_right (by linarith) hδ
  have hFt : F (t i) < F (t j) :=
    (htr i).2.trans_lt (hlevel.trans_le (htr j).1)
  have htij : t i < t j := by
    by_contra! h
    exact (not_le_of_gt hFt) (monoF h)
  calc
    ((j.val : ℝ) - (i.val : ℝ)) * δ ≤
        (2*(j.val:ℝ))*δ - (2*(i.val:ℝ)+1)*δ := by
          rw [← sub_mul]
          exact mul_le_mul_of_nonneg_right (by linarith) hδ.le
    _ ≤ F (t j) - F (t i) := sub_le_sub (htr j).1 (htr i).2
    _ ≤ t j - t i := hbound htij.le


open Finset
open scoped BigOperators

private theorem e1152_recip_fact (m : ℕ) :
    ∑ k ∈ range (m+1), (1 : ℝ) / k.factorial ≤ 3 := by
  rw [sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, div_one]
  have h : (∑ k ∈ range m, (1:ℝ) / (k + 1).factorial) ≤ ∑ k ∈ range m, (1 / (2 : ℝ))^k := by
    refine sum_le_sum fun k _ => ?_
    rw [one_div_pow]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (show 2^k ≤ (k + 1).factorial from
      by simpa [Nat.add_comm] using Nat.factorial_mul_pow_le_factorial (m := 1) (n := k))
  have hgeom := geom_sum_mul_neg (1 / 2 : ℝ) m
  linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1 / 2) m]

private theorem e1152_pow_fact (n m : ℕ) : (n:ℝ)^m ≤ (3:ℝ)^n * m.factorial := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp
    | succ m => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_comm (n:ℝ) 1, add_pow]
    calc
      _ ≤ ∑ k ∈ range (m+1), (3:ℝ)^n * (m.factorial : ℝ) * (1 / (k.factorial : ℝ)) := by
        refine sum_le_sum fun k hk => ?_
        have hkm : k ≤ m := by simpa using (mem_range.mp hk)
        have he : (m.choose k : ℝ) * (k.factorial : ℝ) * ((m-k).factorial : ℝ) =
            (m.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
        simp only [one_pow, one_mul]
        calc
          _ ≤ (3:ℝ)^n * ((m-k).factorial : ℝ) * (m.choose k : ℝ) :=
            mul_le_mul_of_nonneg_right (ih _) (by positivity)
          _ = _ := by
            field_simp
            linear_combination he
      _ = (3:ℝ)^n * m.factorial * (∑ k ∈ range (m+1), (1:ℝ) / k.factorial) := by
        rw [mul_sum]
      _ ≤ (3:ℝ)^n * m.factorial * 3 :=
        mul_le_mul_of_nonneg_left (e1152_recip_fact m) (by positivity)
      _ = _ := by rw [pow_succ]; ring

private theorem e1152_index_product (d j : ℕ) (hj : j ≤ d) :
    ∏ k ∈ range (d + 1), (if k = j then 1 else (j - k) + (k - j)) =
      j.factorial * (d - j).factorial := by
  let f (k : ℕ) := if k = j then 1 else (j - k) + (k - j)
  change ∏ k ∈ range (d + 1), f k = _
  have hl : ∏ k ∈ range j, f k = j.factorial := by
    rw [Nat.factorial_eq_prod_range_add_one, ← prod_range_reflect (fun i => i + 1) j]
    refine prod_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    simp only [f, if_neg (Nat.ne_of_lt hk')]
    omega
  have hr : ∏ k ∈ range (d - j), f (j + 1 + k) = (d - j).factorial := by
    rw [Nat.factorial_eq_prod_range_add_one]
    refine prod_congr rfl fun k _ => ?_
    simp only [f, if_neg (show j + 1 + k ≠ j by omega)]
    omega
  rw [show d + 1 = (j + 1) + (d - j) by omega, prod_range_add, prod_range_succ, hl, hr]
  simp [f]

private theorem e1152_den (d : ℕ) (hd : 2 ≤ d) (μ : ℝ) (hμ : 0 < μ)
    (t : Fin (d+1) → ℝ)
    (ht : ∀ i j, i < j → ((j.val : ℝ) - (i.val : ℝ)) * (μ / (2*(d:ℝ)+2)) ≤ t j - t i)
    (j : Fin (d+1)) : (μ / 18)^d ≤ ∏ k ∈ Finset.univ.erase j, |t j - t k| := by
  classical
  let g := μ / (2 * (d : ℝ) + 2)
  have hg : 0 < g := by dsimp [g]; positivity
  have hj := Nat.le_of_lt_succ j.isLt
  let f (k : ℕ) := if k = j.val then 1 else (j.val - k) + (k - j.val)
  have hp : ∏ k ∈ univ.erase j, f k.val = j.val.factorial * (d - j.val).factorial := by
    rw [Finset.prod_erase (f := fun k : Fin (d+1) => f k.val) _ (show f j.val = 1 by simp [f])]
    exact (Fin.prod_univ_eq_prod_range f _).trans (e1152_index_product d j.val hj)
  have hp' : ∏ k ∈ univ.erase j, (f k.val : ℝ) =
      (j.val.factorial : ℝ) * ((d - j.val).factorial : ℝ) := by exact_mod_cast hp
  have hnodes : (j.val.factorial : ℝ) * ((d - j.val).factorial : ℝ) * g^d ≤
      ∏ k ∈ univ.erase j, |t j - t k| := by
    calc
      _ = ∏ k ∈ univ.erase j, (f k.val : ℝ) * g := by
        rw [prod_mul_distrib, hp']; simp
      _ ≤ _ := by
        refine prod_le_prod (fun k _ => by positivity) fun k hk => ?_
        have hne := ne_of_mem_erase hk
        have hv : k.val ≠ j.val := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hv with h | h
        · have hk' : k < j := h
          simpa [f, hv, Nat.sub_eq_zero_of_le h.le, Nat.cast_sub h.le, g] using
            (ht k j hk').trans (le_abs_self _)
        · have hk' : j < k := h
          rw [abs_sub_comm]
          simpa [f, hv, Nat.sub_eq_zero_of_le h.le, Nat.cast_sub h.le, g] using
            (ht j k hk').trans (le_abs_self _)
  have hfact := e1152_pow_fact d d
  have hbin : (d.factorial : ℝ) ≤ (2:ℝ)^d *
      ((j.val.factorial : ℝ) * ((d - j.val).factorial : ℝ)) := by
    exact_mod_cast (calc
      d.factorial = d.choose j.val * (j.val.factorial * (d - j.val).factorial) := by
        rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hj]
      _ ≤ 2^d * (j.val.factorial * (d - j.val).factorial) :=
        Nat.mul_le_mul_right _ (Nat.choose_le_two_pow ..))
  have hpow : (d : ℝ)^d ≤ (6 : ℝ)^d *
      ((j.val.factorial : ℝ) * ((d-j.val).factorial : ℝ)) := by
    calc
      _ ≤ (3 : ℝ)^d * ((2:ℝ)^d * _) :=
        hfact.trans (mul_le_mul_of_nonneg_left hbin (by positivity))
      _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hstep : μ / 18 ≤ ((d : ℝ) / 6) * g := by
    dsimp [g]
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hd') hμ.le]
  calc
    (μ / 18)^d ≤ (((d : ℝ) / 6) * g)^d := pow_le_pow_left₀ (by positivity) hstep d
    _ ≤ _ := by
      rw [mul_pow, div_pow]
      apply le_trans _ hnodes
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hg.le _)
      exact (div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hpow)


open Finset Polynomial
open scoped Classical

private noncomputable def e1152_D (s : Finset ℝ) (q : ℝ[X]) : ℝ :=
  ∑ x ∈ s, q.eval x * (∏ y ∈ s.erase x, (x - y))⁻¹

private theorem e1152_D_one (s : Finset ℝ) : |e1152_D s 1| ≤ 1 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [e1152_D]
  have hdeg : (1 : ℝ[X]).degree < (s.card : WithBot ℕ) := by
    rw [degree_one]
    exact_mod_cast hs.card_pos
  have h := Lagrange.coeff_eq_sum (s := s) (v := id) Function.injective_id.injOn hdeg
  have heq : e1152_D s 1 = (1 : ℝ[X]).coeff (s.card - 1) := by
    simpa [e1152_D, div_eq_mul_inv] using h.symm
  rw [heq, coeff_one]
  split_ifs <;> norm_num

private theorem e1152_D_mul (s : Finset ℝ) (a b : ℝ) (ha : a ∈ s) (q : ℝ[X]) :
    e1152_D s ((X - C b) * q) =
      e1152_D (s.erase a) q + (a - b) * e1152_D s q := by
  classical
  let w (x : ℝ) := (∏ y ∈ s.erase x, (x-y))⁻¹
  have hsplit : e1152_D s ((X - C b) * q) =
      (∑ x ∈ s, (x-a) * q.eval x * w x) + (a-b) * e1152_D s q := by
    simp only [e1152_D, eval_mul, eval_sub, eval_X, eval_C, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    dsimp [w]
    ring
  rw [hsplit]
  congr 1
  rw [← Finset.sum_erase_add _ _ ha]
  simp only [sub_self, zero_mul, add_zero, e1152_D]
  apply Finset.sum_congr rfl
  intro x hx
  have hxa := (Finset.mem_erase.mp hx).1
  have has : a ∈ s.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxa, ha⟩
  have hp := Finset.mul_prod_erase (s.erase x) (fun y => x - y) has
  rw [Finset.erase_right_comm] at hp
  dsimp [w]
  rw [← hp, mul_inv_rev]
  field_simp [sub_ne_zero.mpr hxa]

private theorem e1152_prod {ι : Type*} (s : Finset ℝ)
    (hs : ∀ x ∈ s, x ∈ Set.Icc (-1 : ℝ) 1) (u : Finset ι) (t : ι → ℝ)
    (ht : ∀ k ∈ u, t k ∈ Set.Icc (-1 : ℝ) 1) :
    |e1152_D s (∏ k ∈ u, (X - C (t k)))| ≤ 3^u.card := by
  classical
  induction u using Finset.induction_on generalizing s with
  | empty => simpa using e1152_D_one s
  | @insert i u hi ih =>
    rcases s.eq_empty_or_nonempty with rfl | sn
    · simp [e1152_D]
    obtain ⟨a, ha⟩ := sn
    have hu : ∀ k ∈ u, t k ∈ Set.Icc (-1 : ℝ) 1 :=
      fun k hk => ht k (Finset.mem_insert_of_mem hk)
    have hQ := ih s hs hu
    have hQ' := ih (s.erase a) (fun x hx => hs x (Finset.mem_of_mem_erase hx)) hu
    have hai := hs a ha
    have hti := ht i (Finset.mem_insert_self _ _)
    have hdiff : |a - t i| ≤ 2 := abs_le.mpr ⟨by linarith [hai.1, hti.2],
      by linarith [hai.2, hti.1]⟩
    rw [Finset.prod_insert hi, e1152_D_mul s a (t i) ha, Finset.card_insert_of_notMem hi, pow_succ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    linarith [mul_le_mul hdiff hQ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]

open Finset Polynomial MeasureTheory
open scoped Polynomial

private theorem e1152_D_sum {ι : Type*} (s : Finset ℝ) (u : Finset ι)
    (c : ι → ℝ) (q : ι → ℝ[X]) :
    e1152_D s (∑ i ∈ u, C (c i) * q i) = ∑ i ∈ u, c i * e1152_D s (q i) := by
  classical
  simp only [e1152_D, eval_finsetSum, eval_mul, eval_C, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem OMA.solution : OMA.R_Erdos1152_erdos_1152_R2.H1 := by
  classical
  intro K hK hsub hK₀
  let μ := (volume K).toReal
  have hμ : 0 < μ :=
    ENNReal.toReal_pos hK₀ ((measure_mono hsub).trans_lt measure_Icc_lt_top).ne
  refine ⟨3 * (54 / μ)^2, by positivity, ?_⟩
  intro s hne hs p B hB hp hbound
  let d := 2 * s.card
  have hd : 2 ≤ d := by dsimp [d]; have := hne.card_pos; omega
  obtain ⟨t, ht, hgap⟩ := e1152_nodes K hK hsub hμ d
  have hmono : StrictMono t := by
    intro i j hij
    have hji : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast (show i.val < j.val from hij)
    have hz : 0 < ((j.val : ℝ) - i.val) * (μ / (2 * (d : ℝ) + 2)) :=
      mul_pos (sub_pos.mpr hji) (div_pos hμ (by positivity))
    exact sub_pos.mp (hz.trans_le (hgap i j hij))
  let U : Finset (Fin (d+1)) := univ
  have hcard : U.card = d+1 := by simp [U]
  have hdeg : p.degree < (U.card : WithBot ℕ) := by
    apply lt_of_le_of_lt degree_le_natDegree
    exact_mod_cast (show p.natDegree < U.card by rw [hcard]; omega)
  let w (j : Fin (d+1)) := p.eval (t j) / ∏ k ∈ U.erase j, (t j - t k)
  let q (j : Fin (d+1)) : ℝ[X] := ∏ k ∈ U.erase j, (X - C (t k))
  have hinterp : p = ∑ j ∈ U, C (w j) * q j :=
    (Lagrange.eq_interpolate (s := U) hmono.injective.injOn hdeg).trans
      (Lagrange.interpolate_eq_sum _)
  have hterm (j : Fin (d+1)) : |w j * e1152_D s (q j)| ≤ B * (54 / μ)^d := by
    have hden := e1152_den d hd μ hμ t hgap j
    have hsmall : 0 < (μ / 18)^d := by positivity
    have hden' : (μ / 18)^d ≤ |∏ k ∈ U.erase j, (t j - t k)| := by
      rw [Finset.abs_prod]; exact hden
    have hw : |w j| ≤ B / (μ / 18)^d := by
      rw [show |w j| = |p.eval (t j)| / |∏ k ∈ U.erase j, (t j - t k)| from abs_div ..]
      exact div_le_div₀ hB (hbound _ (ht j)) hsmall hden'
    have hq := e1152_prod s hs (U.erase j) t (fun k _ => hsub (ht k))
    have hc : (U.erase j).card = d := by simp [U]
    rw [hc] at hq
    calc
      |w j * e1152_D s (q j)| = |w j| * |e1152_D s (q j)| := abs_mul ..
      _ ≤ (B / (μ / 18)^d) * 3^d := mul_le_mul hw hq (abs_nonneg _) (by positivity)
      _ = B * (54 / μ)^d := by
        rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
        congr 2
        field_simp
        ring
  change |e1152_D s p| ≤ _
  rw [hinterp, e1152_D_sum]
  calc
    |∑ j ∈ U, w j * e1152_D s (q j)| ≤ ∑ j ∈ U, |w j * e1152_D s (q j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ U, B * (54 / μ)^d := Finset.sum_le_sum (fun j _ => hterm j)
    _ = B * (U.card * (54 / μ)^d) := by simp [mul_left_comm]
    _ ≤ B * ((3:ℝ)^s.card * (54 / μ)^d) := by
      apply mul_le_mul_of_nonneg_left _ hB
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [hcard]
      simpa [d, add_comm, mul_comm, show (1 : ℝ) + 2 = 3 by norm_num] using
        (one_add_mul_le_pow (a := (2 : ℝ)) (by norm_num) s.card)
    _ = B * (3 * (54 / μ)^2)^s.card := by rw [mul_pow, ← pow_mul]
