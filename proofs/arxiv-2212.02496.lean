import OMAStatements.S_arxiv_2212_02496
namespace OMA.P_arxiv_2212_02496

open MeasureTheory Real OMA.S_arxiv_2212_02496

/-- Sign of cosine on the open quarter-period `(q π/2, (q+1) π/2)`. -/
lemma cos_sign_quarter (q : ℕ) (y : ℝ) (h1 : q * (π / 2) < y) (h2 : y < (q + 1) * (π / 2)) :
    ((q % 4 = 0 ∨ q % 4 = 3) → 0 < Real.cos y) ∧ ((q % 4 = 1 ∨ q % 4 = 2) → Real.cos y < 0) := by
  have hq : (q : ℝ) = 4 * ((q / 4 : ℕ) : ℝ) + ((q % 4 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod q 4).symm
  set n : ℕ := q / 4
  set r : ℕ := q % 4
  have hr : r < 4 := Nat.mod_lt _ (by norm_num)
  have hcos : Real.cos y = Real.cos (y - n * (2 * π)) := by
    rw [show y - n * (2 * π) = y - (n : ℤ) * (2 * π) by push_cast; ring]
    exact (Real.cos_sub_int_mul_two_pi y n).symm
  set z := y - n * (2 * π) with hz
  have hz1 : r * (π / 2) < z := by rw [hz]; rw [hq] at h1; nlinarith [Real.pi_pos]
  have hz2 : z < (r + 1) * (π / 2) := by rw [hz]; rw [hq] at h2; nlinarith [Real.pi_pos]
  rw [hcos]
  have hpi := Real.pi_pos
  interval_cases hr' : r
  · refine ⟨fun _ => ?_, fun h => by omega⟩
    apply Real.cos_pos_of_mem_Ioo; constructor <;> push_cast at hz1 hz2 <;> linarith
  iterate 2
    refine ⟨fun h => by omega, fun _ => ?_⟩
    apply Real.cos_neg_of_pi_div_two_lt_of_lt <;> push_cast at hz1 hz2 <;> linarith
  · refine ⟨fun _ => ?_, fun h => by omega⟩
    rw [show z = (z - 2 * π) + 2 * π by ring, Real.cos_add_two_pi]
    apply Real.cos_pos_of_mem_Ioo; constructor <;> push_cast at hz1 hz2 <;> linarith

/-- The combinatorial test on the `k`-th grid interval. -/
def good (A : Finset ℕ) (L k : ℕ) : Prop :=
  (∀ a ∈ A, (k / (L / a)) % 4 = 0 ∨ (k / (L / a)) % 4 = 3) ∨
    (∀ a ∈ A, (k / (L / a)) % 4 = 1 ∨ (k / (L / a)) % 4 = 2)

instance (A : Finset ℕ) (L k : ℕ) : Decidable (good A L k) := by unfold good; infer_instance

lemma ax_bounds (a L k : ℕ) (ha : 0 < a) (haL : a ∣ L) (x : ℝ)
    (h1 : k * (π / (2 * L)) < x) (h2 : x < (k + 1) * (π / (2 * L))) :
    ((k / (L / a) : ℕ) : ℝ) * (π / 2) < a * x ∧ a * x < (((k / (L / a) : ℕ) : ℝ) + 1) * (π / 2) := by
  obtain ⟨m, rfl⟩ := haL
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by
    subst h; simp at h1 h2; linarith
  rw [Nat.mul_div_cancel_left m ha]
  have hpi := Real.pi_pos
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have e : (a : ℝ) * (π / (2 * ((a * m : ℕ) : ℝ))) = π / 2 / m := by
    push_cast; field_simp
  have hq1 : ((k / m : ℕ) : ℝ) * m ≤ k := by exact_mod_cast Nat.div_mul_le_self k m
  have hq2 : (k : ℝ) + 1 ≤ (((k / m : ℕ) : ℝ) + 1) * m := by
    have := Nat.lt_div_mul_add (a := k) hm
    exact_mod_cast (show k + 1 ≤ (k / m + 1) * m by rw [add_one_mul]; exact this)
  have hax1 : (k : ℝ) * (π / 2 / m) < a * x := by
    rw [← e]; nlinarith
  have hax2 : a * x < ((k : ℝ) + 1) * (π / 2 / m) := by
    rw [← e]; nlinarith
  constructor
  · calc ((k / m : ℕ) : ℝ) * (π / 2) = (((k / m : ℕ) : ℝ) * m) * (π / 2 / m) := by
          field_simp
      _ ≤ k * (π / 2 / m) := by gcongr
      _ < a * x := hax1
  · calc a * x < ((k : ℝ) + 1) * (π / 2 / m) := hax2
      _ ≤ ((((k / m : ℕ) : ℝ) + 1) * m) * (π / 2 / m) := by gcongr
      _ = (((k / m : ℕ) : ℝ) + 1) * (π / 2) := by field_simp

/-- The event whose probability is `P A`. -/
def E (A : Finset ℕ) : Set ℝ := {x : ℝ | x ∈ Set.Icc 0 (2 * π) ∧
    ((∀ a ∈ A, 0 < Real.cos (a * x)) ∨ (∀ a ∈ A, Real.cos (a * x) < 0))}

lemma mem_E_iff (A : Finset ℕ) (L k : ℕ) (hL : 0 < L) (hA : ∀ a ∈ A, 0 < a ∧ a ∣ L)
    (hk : k < 4 * L) (x : ℝ)
    (h1 : k * (π / (2 * L)) < x) (h2 : x < (k + 1) * (π / (2 * L))) :
    x ∈ E A ↔ good A L k := by
  have hpi := Real.pi_pos
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hh : 0 < π / (2 * L) := by positivity
  have hk' : (k : ℝ) + 1 ≤ 4 * L := by exact_mod_cast hk
  have hx : x ∈ Set.Icc 0 (2 * π) := by
    constructor
    · nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    · have : (k + 1) * (π / (2 * L)) ≤ 4 * L * (π / (2 * L)) := by gcongr
      have e : 4 * (L : ℝ) * (π / (2 * L)) = 2 * π := by field_simp; ring
      linarith
  have sg : ∀ a ∈ A, (((k / (L / a)) % 4 = 0 ∨ (k / (L / a)) % 4 = 3) → 0 < Real.cos (a * x)) ∧
      (((k / (L / a)) % 4 = 1 ∨ (k / (L / a)) % 4 = 2) → Real.cos (a * x) < 0) := by
    intro a ha
    obtain ⟨b1, b2⟩ := ax_bounds a L k (hA a ha).1 (hA a ha).2 x h1 h2
    exact cos_sign_quarter _ _ b1 b2
  simp only [E, Set.mem_ofPred_eq, hx, true_and, good]
  constructor
  · rintro (h | h)
    · left; intro a ha
      by_contra hc
      linarith [h a ha, (sg a ha).2 (by omega)]
    · right; intro a ha
      by_contra hc
      linarith [h a ha, (sg a ha).1 (by omega)]
  · exact Or.imp (fun h a ha => (sg a ha).1 (h a ha)) fun h a ha => (sg a ha).2 (h a ha)

lemma P_eq (A : Finset ℕ) (L : ℕ) (hL : 0 < L) (hA : ∀ a ∈ A, 0 < a ∧ a ∣ L) :
    P A = (((Finset.range (4 * L)).filter (good A L)).card : ℝ) / (4 * L) := by
  have hpi := Real.pi_pos
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  set h : ℝ := π / (2 * L) with hhdef
  have hh : 0 < h := by positivity
  set G := (Finset.range (4 * L)).filter (good A L)
  let I : ℕ → Set ℝ := fun k => Set.Ioo (k * h) ((k + 1) * h)
  let U : Set ℝ := ⋃ k ∈ G, I k
  let F : Set ℝ := ((Finset.range (4 * L + 1)).image (fun k : ℕ => (k : ℝ) * h) : Set ℝ)
  have hUE : U ⊆ E A := by
    intro x hx
    simp only [U, Set.mem_iUnion] at hx
    obtain ⟨k, hkG, hx⟩ := hx
    simp only [G, Finset.mem_filter, Finset.mem_range] at hkG
    exact (mem_E_iff A L k hL hA hkG.1 x hx.1 hx.2).2 hkG.2
  have hEU : E A ⊆ U ∪ F := by
    intro x hx
    by_cases hxF : x ∈ F
    · exact Or.inr hxF
    left
    have hx0 : 0 ≤ x := hx.1.1
    have hx2 : x ≤ 2 * π := hx.1.2
    set k := ⌊x / h⌋₊ with hkdef
    have hk1 : (k : ℝ) * h ≤ x := (le_div_iff₀ hh).1 (Nat.floor_le (div_nonneg hx0 hh.le))
    have hk2 : x < (k + 1) * h := (div_lt_iff₀ hh).1 (Nat.lt_floor_add_one (x / h))
    have e : 4 * (L : ℝ) * h = 2 * π := by rw [hhdef]; field_simp; ring
    have hkle : k ≤ 4 * L := by
      exact_mod_cast le_of_mul_le_mul_right (show (k : ℝ) * h ≤ 4 * L * h by linarith) hh
    have hkne : (k : ℝ) * h ≠ x := by
      intro heq; apply hxF
      simp only [F, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range]
      exact ⟨k, by omega, heq⟩
    have hk1' : (k : ℝ) * h < x := lt_of_le_of_ne hk1 hkne
    have hklt : k < 4 * L := lt_of_le_of_ne hkle fun h' => by
      rw [h'] at hk1'; push_cast at hk1'; linarith
    simp only [U, Set.mem_iUnion]
    refine ⟨k, ?_, hk1', hk2⟩
    simp only [G, Finset.mem_filter, Finset.mem_range]
    exact ⟨hklt, (mem_E_iff A L k hL hA hklt x hk1' hk2).1 hx⟩
  have hFnull : volume F = 0 := Finset.measure_zero _ _
  have hvol : volume (E A) = volume U := by
    apply le_antisymm
    · calc volume (E A) ≤ volume (U ∪ F) := measure_mono hEU
        _ ≤ volume U + volume F := measure_union_le _ _
        _ = volume U := by rw [hFnull, add_zero]
    · exact measure_mono hUE
  have hdisj : Set.PairwiseDisjoint (↑G) I := by
    intro i _ j _ hij
    simp only [Function.onFun, I]
    refine Set.disjoint_left.2 fun x hx1 hx2 => hij ?_
    have h1 : i < j + 1 := by
      exact_mod_cast lt_of_mul_lt_mul_right (hx1.1.trans hx2.2) hh.le
    have h2 : j < i + 1 := by
      exact_mod_cast lt_of_mul_lt_mul_right (hx2.1.trans hx1.2) hh.le
    omega
  have hU : volume U = ∑ k ∈ G, volume (I k) := measure_biUnion_finset hdisj (fun _ _ => measurableSet_Ioo)
  have hIk : ∀ k, volume (I k) = ENNReal.ofReal h := by
    intro k; simp only [I, Real.volume_Ioo]; congr 1; ring
  rw [P, show {x : ℝ | x ∈ Set.Icc 0 (2 * π) ∧
    ((∀ a ∈ A, 0 < Real.cos (a * x)) ∨ (∀ a ∈ A, Real.cos (a * x) < 0))} = E A from rfl, hvol, hU]
  simp only [hIk, Finset.sum_const, nsmul_eq_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hh.le]
  simp only [ENNReal.toReal_natCast]
  rw [hhdef]; field_simp; ring

theorem main_proof : P {1, 3} = 1 / 3 ∧ P {1, 3, 9} = 1 / 9 ∧ P {1, 3, 9, 27} = 1 / 27 ∧
    P {1, 3, 11, 33} = 1 / 33 ∧ P {1, 3, 11, 33} < P {1, 3, 9, 27} := by
  have h2 : P {1, 3} = 1 / 3 := by
    rw [P_eq {1, 3} 3 (by norm_num) (by decide)]
    rw [show ((Finset.range (4 * 3)).filter (good {1, 3} 3)).card = 4 by decide]
    norm_num
  have h3 : P {1, 3, 9} = 1 / 9 := by
    rw [P_eq {1, 3, 9} 9 (by norm_num) (by decide)]
    rw [show ((Finset.range (4 * 9)).filter (good {1, 3, 9} 9)).card = 4 by decide]
    norm_num
  have h4 : P {1, 3, 9, 27} = 1 / 27 := by
    rw [P_eq {1, 3, 9, 27} 27 (by norm_num) (by decide)]
    rw [show ((Finset.range (4 * 27)).filter (good {1, 3, 9, 27} 27)).card = 4 by decide]
    norm_num
  have h5 : P {1, 3, 11, 33} = 1 / 33 := by
    rw [P_eq {1, 3, 11, 33} 33 (by norm_num) (by decide)]
    rw [show ((Finset.range (4 * 33)).filter (good {1, 3, 11, 33} 33)).card = 4 by decide]
    norm_num
  refine ⟨h2, h3, h4, h5, ?_⟩
  rw [h4, h5]; norm_num

end OMA.P_arxiv_2212_02496

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_02496.main :=
  OMA.P_arxiv_2212_02496.main_proof

