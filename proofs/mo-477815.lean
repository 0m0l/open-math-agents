import OMAStatements.S_mo_477815

open OMA.S_mo_477815
open scoped BigOperators

namespace OMA.P_mo_477815

lemma stationary {n : ℕ} [Nonempty (Fin n)] (C : Matrix (Fin n) (Fin n) ℝ)
    (hC : ∀ i j, 0 ≤ C i j) (hc : ∀ j, ∑ i, C i j = 1) :
    ∃ u : Fin n → ℝ, (∀ i, 0 ≤ u i) ∧ (∃ i, 0 < u i) ∧
      ∀ i, (∑ j, C i j * u j) = u i := by
  classical
  have total (v : Fin n → ℝ) : (∑ i, ∑ j, C i j * v j) = ∑ j, v j := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hc, one_mul]
  let L := C.mulVecLin - LinearMap.id
  have hL (v : Fin n → ℝ) (i : Fin n) : L v i = (∑ j, C i j * v j) - v i := rfl
  have hn : ¬ Function.Surjective L := by
    intro hs
    obtain ⟨v, hv⟩ := hs (Function.const _ 1)
    have hz : (∑ i, L v i) = 0 := by simp_rw [hL, Finset.sum_sub_distrib, total, sub_self]
    rw [hv] at hz
    exact (Finset.sum_pos (fun _ _ => zero_lt_one) Finset.univ_nonempty).ne' hz
  obtain ⟨v, w, hvw, hne⟩ :=
    Function.not_injective_iff.mp (mt LinearMap.injective_iff_surjective.mp hn)
  have hf (i : Fin n) : (∑ j, C i j * (v j - w j)) = v i - w i := by
    have hh := congrFun hvw i
    simp only [hL] at hh
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    linarith
  let u (i : Fin n) := |v i - w i|
  have hu (i : Fin n) : 0 ≤ u i := abs_nonneg _
  have hp : ∃ i, 0 < u i := by
    by_contra! h
    apply hne
    funext i
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (h i) (hu i)))
  have hle (i : Fin n) : u i ≤ ∑ j, C i j * u j := by
    change |v i - w i| ≤ _
    rw [← hf i]
    simpa only [abs_mul, abs_of_nonneg (hC i _), u] using
      (Finset.abs_sum_le_sum_abs (fun j => C i j * (v j - w j)) Finset.univ)
  refine ⟨u, hu, hp, fun i => (hle i).antisymm' ?_⟩
  by_contra! h
  have hh := Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, h⟩
  rw [total] at hh
  exact (lt_irrefl _ hh)

lemma positive_box {n : ℕ} [Nonempty (Fin n)] (eqs : ∀ i, EqType n i)
    (hc : IsStronglyConnected eqs) (s : Fin n → ℝ) (hs : SatisfiesIneqs eqs s) :
    ∃ b : Fin n → ℝ, (∀ i, 0 < b i) ∧ (∀ i, 0 < evalS (fun _ => 1) eqs b i) := by
  classical
  let D (i : Fin n) := ∑ m, negCoeff (eqs m) i * s m
  have hD (i : Fin n) : 0 < D i :=
    (mul_pos (by cases eqs i <;> norm_num [posCoeff]) (hs.1 i)).trans (hs.2 i)
  have hN (i j : Fin n) : 0 ≤ negCoeff (eqs i) j := by
    cases eqs i <;> simp only [negCoeff] <;> split_ifs <;> norm_num
  let C : Matrix (Fin n) (Fin n) ℝ := fun i j => negCoeff (eqs i) j * s i / D j
  obtain ⟨u, hu, ⟨k, hk⟩, he⟩ := stationary C
    (fun i j => div_nonneg (mul_nonneg (hN i j) (hs.1 i).le) (hD j).le)
    (fun j => by dsimp [C]; rw [← Finset.sum_div, div_self (hD j).ne'])
  have hedge (i j : Fin n) (h : DepEdge eqs i j) : 0 < C i j := by
    have hn : 0 < negCoeff (eqs i) j := by
      cases hq : eqs i <;> simp only [DepEdge, hq] at h <;> subst_vars
      · rcases h with rfl | rfl <;> simp only [hq, negCoeff, if_pos rfl] <;>
          split_ifs <;> norm_num
      · simp [hq, negCoeff]
      · simp [hq, negCoeff]
    exact div_pos (mul_pos hn (hs.1 i)) (hD j)
  have hprop (i j : Fin n) (h : DepEdge eqs i j) (hj : 0 < u j) : 0 < u i := by
    rw [← he i]
    exact (mul_pos (hedge i j h) hj).trans_le
      (Finset.single_le_sum
        (fun l _ => mul_nonneg (div_nonneg (mul_nonneg (hN i l) (hs.1 i).le) (hD l).le) (hu l))
        (Finset.mem_univ j))
  have hpos (i : Fin n) : 0 < u i := by
    have hp := hc i k
    induction hp using Relation.ReflTransGen.head_induction_on with
    | refl => exact hk
    | head h _ ih => exact hprop _ _ h ih
  let v (i : Fin n) := u i / D i
  have hv (i : Fin n) : 0 < v i := div_pos (hpos i) (hD i)
  have hrow (i : Fin n) : posCoeff (eqs i) * v i < ∑ j, negCoeff (eqs i) j * v j := by
    apply lt_of_mul_lt_mul_left (a := s i) _ (hs.1 i).le
    have hf : s i * (∑ j, negCoeff (eqs i) j * v j) = u i := by
      rw [← he i, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [C, v]
      ring
    rw [hf]
    calc
      s i * (posCoeff (eqs i) * v i) = (posCoeff (eqs i) * s i) * v i := by ring
      _ < D i * v i := mul_lt_mul_of_pos_right (hs.2 i) (hv i)
      _ = u i := by dsimp [v]; field_simp [ne_of_gt (hD i)]
  refine ⟨fun i => Real.exp (-v i), fun i => Real.exp_pos _, fun i => ?_⟩
  have h := hrow i
  cases hi : eqs i with
  | prod j k hj hk =>
    simp [hi, negCoeff, posCoeff, add_mul, ite_mul, Finset.sum_add_distrib] at h
    simp only [evalS, hi, one_mul, sub_pos, ← Real.exp_add, Real.exp_lt_exp]
    linarith
  | lin j hj =>
    simp [hi, negCoeff, posCoeff, ite_mul] at h
    simp only [evalS, hi, one_mul, sub_pos, Real.exp_lt_exp]
    linarith
  | sq j hj =>
    simp [hi, negCoeff, posCoeff, ite_mul] at h
    simp only [evalS, hi, one_mul, sub_pos, pow_two, ← Real.exp_add, Real.exp_lt_exp]
    linarith

end OMA.P_mo_477815

open OMA.P_mo_477815

theorem OMA.solution : type_of% @OMA.S_mo_477815.main := by
  classical
  intro n a eqs ha hc hs
  rcases isEmpty_or_nonempty (Fin n) with h | h
  · exact ⟨fun _ => 1, fun i => isEmptyElim i, fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  obtain ⟨s, hs⟩ := hs
  obtain ⟨b, hb, he⟩ := positive_box eqs hc s hs
  have hab (i : Fin n) : 0 < evalS a eqs b i := by
    have hi := he i
    cases hh : eqs i <;> simp only [evalS, hh, one_mul] at hi ⊢ <;> exact mul_pos (ha i) hi
  let ratios := Finset.univ.image (fun i => evalS a eqs b i / s i)
  have hr : ratios.Nonempty := Finset.univ_nonempty.image _
  let t := ratios.min' hr
  have ht : 0 < t := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem ratios hr)
    change 0 < ratios.min' hr
    rw [← hi]
    exact div_pos (hab i) (hs.1 i)
  have ht' (i : Fin n) : t * s i ≤ evalS a eqs b i :=
    (le_div_iff₀ (hs.1 i)).mp (Finset.min'_le ratios _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  let d (i : Fin n) := t * s i / a i
  have hd (i : Fin n) : 0 < d i := div_pos (mul_pos ht (hs.1 i)) (ha i)
  have hd' (i : Fin n) : a i * d i = t * s i := by
    dsimp [d]
    field_simp [ne_of_gt (ha i)]
  have hdBound (i : Fin n) : a i * d i ≤ evalS a eqs b i := (hd' i).le.trans (ht' i)
  letI (i : Fin n) : Fact ((0 : ℝ) ≤ b i) := ⟨(hb i).le⟩
  let Box := ∀ i, Set.Icc (0 : ℝ) (b i)
  letI : CompleteLattice Box := inferInstanceAs (CompleteLattice (∀ i, Set.Icc (0 : ℝ) (b i)))
  let step (x : Box) (i : Fin n) : ℝ :=
    match eqs i with
    | .prod j k _ _ => (x j : ℝ) * (x k : ℝ) + d i
    | .lin j _ => (x j : ℝ) + d i
    | .sq j _ => Real.sqrt ((x j : ℝ) + d i)
  have hspos (x : Box) (i : Fin n) : 0 < step x i := by
    cases hi : eqs i with
    | prod j k _ _ =>
      simpa only [step, hi] using
        add_pos_of_nonneg_of_pos (mul_nonneg (x j).property.1 (x k).property.1) (hd i)
    | lin j _ =>
      simpa only [step, hi] using add_pos_of_nonneg_of_pos (x j).property.1 (hd i)
    | sq j _ =>
      simpa only [step, hi, Real.sqrt_pos] using add_pos_of_nonneg_of_pos (x j).property.1 (hd i)
  have hstep (x : Box) (i : Fin n) : step x i ≤ b i := by
    have hi := hdBound i
    cases hh : eqs i with
    | prod j k _ _ =>
      simp only [step, evalS, hh] at hi ⊢
      have hmul := mul_le_mul (x j).property.2 (x k).property.2 (x k).property.1 (hb j).le
      linarith [le_of_mul_le_mul_left hi (ha i), hmul]
    | lin j _ =>
      simp only [step, evalS, hh] at hi ⊢
      linarith [le_of_mul_le_mul_left hi (ha i), (x j).property.2]
    | sq j _ =>
      simp only [step, evalS, hh] at hi ⊢
      apply (Real.sqrt_le_left (hb i).le).mpr
      linarith [le_of_mul_le_mul_left hi (ha i), (x j).property.2]
  let F : Box →o Box :=
    ⟨fun x i => ⟨step x i, (hspos x i).le, hstep x i⟩, fun x y hxy i => by
      change step x i ≤ step y i
      have hle (j : Fin n) : (x j : ℝ) ≤ (y j : ℝ) := hxy j
      cases hi : eqs i with
      | prod j k _ _ =>
        simp only [step, hi]
        exact add_le_add (mul_le_mul (hle j) (hle k) (x k).property.1 (y j).property.1) le_rfl
      | lin j _ => simpa only [step, hi] using add_le_add (hle j) (le_refl (d i))
      | sq j _ =>
        simpa only [step, hi] using Real.sqrt_le_sqrt (add_le_add (hle j) (le_refl (d i)))⟩
  let x (i : Fin n) : ℝ := F.lfp i
  have hx (i : Fin n) : step F.lfp i = x i :=
    congrArg (fun y : Box => (y i : ℝ)) F.isFixedPt_lfp
  have hxpos (i : Fin n) : 0 < x i := hx i ▸ hspos F.lfp i
  have hex (i : Fin n) : evalS a eqs x i = t * s i := by
    rw [← hd' i]
    have h := hx i
    cases hi : eqs i with
    | prod j k _ _ =>
      simp only [step, hi] at h
      change x j * x k + d i = x i at h
      simp only [evalS, hi]
      congr 1
      linarith
    | lin j _ =>
      simp only [step, hi] at h
      change x j + d i = x i at h
      simp only [evalS, hi]
      congr 1
      linarith
    | sq j _ =>
      simp only [step, hi] at h
      change Real.sqrt (x j + d i) = x i at h
      have hh : x i ^ 2 = x j + d i := by
        rw [← h, Real.sq_sqrt (add_nonneg (hxpos j).le (hd i).le)]
      simp only [evalS, hi]
      congr 1
      linarith
  refine ⟨x, hxpos, fun i => hex i ▸ mul_pos ht (hs.1 i), fun i => ?_⟩
  simp_rw [hex, mul_left_comm _ t, ← Finset.mul_sum]
  exact mul_lt_mul_of_pos_left (hs.2 i) ht
