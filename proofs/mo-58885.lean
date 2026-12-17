import OMAStatements.S_mo_58885

open Set OMA.S_mo_58885

namespace OMA.Mo58885Proof

/-- The polygon through `p 0, p 1, ..., p (n+1)`, one unit of time per edge. -/
noncomputable def poly (n : ℕ) (p : ℕ → ℂ) (t : ℝ) : ℂ :=
  p 0 + ∑ i ∈ Finset.range (n + 1), ((max 0 (min 1 (t - i)) : ℝ) : ℂ) * (p (i + 1) - p i)

theorem poly_continuous (n : ℕ) (p : ℕ → ℂ) : Continuous (poly n p) := by
  unfold poly
  fun_prop

theorem poly_seg (n : ℕ) (p : ℕ → ℂ) (i : ℕ) (hi : i < n + 1) (t : ℝ)
    (ht : t ∈ Icc (i : ℝ) ((i : ℝ) + 1)) :
    poly n p t = p i + ((t - i : ℝ) : ℂ) * (p (i + 1) - p i) := by
  obtain ⟨h1, h2⟩ := ht
  unfold poly
  rw [← Finset.sum_range_add_sum_Ico _ (show i + 1 ≤ n + 1 by omega), Finset.sum_range_succ]
  have hlow : ∑ j ∈ Finset.range i, ((max 0 (min 1 (t - j)) : ℝ) : ℂ) * (p (j + 1) - p j) =
      p i - p 0 := by
    rw [← Finset.sum_range_sub p i]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj : (j : ℝ) + 1 ≤ i := by
      have := Finset.mem_range.1 hj; exact_mod_cast this
    rw [show max 0 (min 1 (t - j)) = (1 : ℝ) by
      rw [min_eq_left (by linarith), max_eq_right (by norm_num)]]
    simp
  have hhigh : ∑ j ∈ Finset.Ico (i + 1) (n + 1),
      ((max 0 (min 1 (t - j)) : ℝ) : ℂ) * (p (j + 1) - p j) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj : (i : ℝ) + 1 ≤ j := by
      have := (Finset.mem_Ico.1 hj).1; exact_mod_cast this
    rw [show max 0 (min 1 (t - j)) = (0 : ℝ) by
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]]
    simp
  rw [hlow, hhigh, show max 0 (min 1 (t - i)) = t - i by
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]]
  ring

theorem poly_nat (n : ℕ) (p : ℕ → ℂ) (i : ℕ) (hi : i ≤ n + 1) : poly n p i = p i := by
  rcases Nat.lt_or_ge i (n + 1) with h | h
  · rw [poly_seg n p i h i ⟨le_rfl, by linarith⟩]; simp
  · have hi' : i = n + 1 := by omega
    subst hi'
    rw [poly_seg n p n (by omega) ((n + 1 : ℕ) : ℝ) ⟨by push_cast; linarith, by push_cast; exact le_rfl⟩]
    push_cast
    ring

/-- One edge has variation at most its length. -/
theorem seg_var_le (n : ℕ) (p : ℕ → ℂ) (i : ℕ) (hi : i < n + 1) :
    eVariationOn (poly n p) (Icc (i : ℝ) ((i : ℝ) + 1)) ≤ edist (p (i + 1)) (p i) := by
  set v := p (i + 1) - p i
  let g : ℝ → ℂ := fun t => p i + ((t - i : ℝ) : ℂ) * v
  rw [eVariationOn.eq_of_eqOn (f' := g) (fun t ht => poly_seg n p i hi t ht)]
  have hL : LipschitzWith ‖v‖₊ g := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [g, dist_eq_norm]
    rw [show p i + ((x - i : ℝ) : ℂ) * v - (p i + ((y - i : ℝ) : ℂ) * v) =
      ((x - y : ℝ) : ℂ) * v by push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      coe_nnnorm, mul_comm]
  have h1 := (hL.lipschitzOnWith (s := univ)).comp_eVariationOn_le (g := id)
    (s := Icc (i : ℝ) ((i : ℝ) + 1)) (mapsTo_univ _ _)
  have h2 : eVariationOn (id : ℝ → ℝ) (Icc (i : ℝ) ((i : ℝ) + 1)) ≤ ENNReal.ofReal 1 := by
    have := (monotone_id.monotoneOn (s := univ)).eVariationOn_eq (mem_univ (i : ℝ))
      (mem_univ ((i : ℝ) + 1))
    rw [univ_inter] at this
    rw [this]
    simp
  calc eVariationOn g (Icc (i : ℝ) ((i : ℝ) + 1)) = eVariationOn (g ∘ id) _ := rfl
    _ ≤ ‖v‖₊ * eVariationOn (id : ℝ → ℝ) (Icc (i : ℝ) ((i : ℝ) + 1)) := h1
    _ ≤ ‖v‖₊ * ENNReal.ofReal 1 := by gcongr
    _ = edist (p (i + 1)) (p i) := by
      rw [ENNReal.ofReal_one, mul_one, edist_eq_enorm_sub]
      rfl

theorem var_le (n : ℕ) (p : ℕ → ℂ) :
    ∀ k ≤ n + 1, eVariationOn (poly n p) (Icc 0 (k : ℝ)) ≤
      ∑ i ∈ Finset.range k, edist (p (i + 1)) (p i) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [CharP.cast_eq_zero, Icc_self, Finset.range_zero, Finset.sum_empty]
    exact le_of_eq (eVariationOn.subsingleton _ subsingleton_singleton)
  | succ k ih =>
    intro hk
    have e := eVariationOn.Icc_add_Icc (poly n p) (s := univ) (a := (0 : ℝ)) (b := (k : ℝ))
      (c := ((k + 1 : ℕ) : ℝ)) (by positivity) (by push_cast; linarith) (mem_univ _)
    simp only [univ_inter] at e
    rw [← e, Finset.sum_range_succ]
    gcongr
    · exact ih (by omega)
    · have := seg_var_le n p k (by omega)
      push_cast
      exact this

theorem sum_le_var (n : ℕ) (p : ℕ → ℂ) :
    ∑ i ∈ Finset.range (n + 1), edist (p (i + 1)) (p i) ≤
      eVariationOn (poly n p) (Icc 0 ((n + 1 : ℕ) : ℝ)) := by
  have := eVariationOn.sum_le (f := poly n p) (s := Icc 0 ((n + 1 : ℕ) : ℝ)) (n := n + 1)
    (u := fun i => ((min i (n + 1) : ℕ) : ℝ))
    (fun a b hab => by simp only; exact_mod_cast min_le_min_right _ hab)
    (fun i => ⟨by positivity, by exact_mod_cast min_le_right _ _⟩)
  convert this using 2 with i hi
  have hi := Finset.mem_range.1 hi
  rw [min_eq_left (by omega), min_eq_left (by omega), poly_nat n p _ (by omega),
    poly_nat n p _ (by omega)]

end OMA.Mo58885Proof

open OMA.Mo58885Proof

theorem OMA.solution : type_of% @OMA.S_mo_58885.main := by
  intro n start finish w
  let L : Equiv.Perm (Fin n) → ENNReal := fun σ =>
    ∑ i ∈ Finset.range (n + 1),
      edist (orderedValues start finish w σ (i + 1)) (orderedValues start finish w σ i)
  obtain ⟨σ, hσ⟩ := Finite.exists_min L
  set p := orderedValues start finish w σ with hp
  have hvar : eVariationOn (poly n p) (Icc 0 ((n + 1 : ℕ) : ℝ)) = L σ :=
    le_antisymm (var_le n p (n + 1) le_rfl) (sum_le_var n p)
  refine ⟨σ, poly n p, (poly_continuous n p).continuousOn, ?_, hvar, ?_⟩
  · intro i hi t ht
    dsimp only
    rw [poly_seg n p i hi t ht, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      Complex.real_smul]
    ring
  · intro curve a b hab _ ha hb hw
    rw [hvar]
    choose t ht hct using hw
    let τ := Tuple.sort t
    have hmono : Monotone (t ∘ τ) := Tuple.monotone_sort t
    let u : ℕ → ℝ := fun i =>
      if i = 0 then a else if h : i - 1 < n then t (τ ⟨i - 1, h⟩) else b
    have hu_mem : ∀ i, u i ∈ Icc a b := by
      intro i
      simp only [u]
      split_ifs
      · exact ⟨le_rfl, hab⟩
      · exact ht _
      · exact ⟨hab, le_rfl⟩
    have hu_mono : Monotone u := by
      refine monotone_nat_of_le_succ fun i => ?_
      by_cases h0 : i = 0
      · subst h0
        simp only [u, if_pos rfl]
        exact (hu_mem 1).1
      by_cases h1 : i - 1 < n
      · by_cases h2 : i < n
        · simp only [u, if_neg h0, dif_pos h1, if_neg (Nat.succ_ne_zero i),
            show i + 1 - 1 = i by omega, dif_pos h2]
          exact hmono (show (⟨i - 1, h1⟩ : Fin n) ≤ ⟨i, h2⟩ from Fin.mk_le_mk.2 (by omega))
        · simp only [u, if_neg h0, dif_pos h1, if_neg (Nat.succ_ne_zero i),
            show i + 1 - 1 = i by omega, dif_neg h2]
          exact (ht _).2
      · have h3 : ¬ (i + 1 - 1 < n) := by omega
        simp only [u, if_neg h0, dif_neg h1, if_neg (Nat.succ_ne_zero i), dif_neg h3]
        exact le_rfl
    have hcu : ∀ i, curve (u i) = orderedValues start finish w τ i := by
      intro i
      simp only [u, orderedValues]
      split_ifs
      · exact ha
      · exact hct _
      · exact hb
    have := eVariationOn.sum_le (f := curve) (s := Icc a b) (n := n + 1) hu_mono hu_mem
    simp only [hcu] at this
    exact (hσ τ).trans this
