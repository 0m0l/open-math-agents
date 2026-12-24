import OMAStatements.S_mo_489156

/-
Counterexample by Tomás Correia, adapted to the landed statement.
Source: https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-489156/proof.lean

MIT License

Copyright (c) 2026 Tomás Correia

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the Software), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED AS IS, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/


namespace Mo489156

open MvPowerSeries

variable {k σ : Type*} [Field k]

def coefficientRing (F : ℕ → Subfield k) (hF : Monotone F) :
    Subring (MvPowerSeries σ k) where
  carrier := {a | ∃ n, ∀ d, coeff d a ∈ F n}
  zero_mem' := ⟨0, fun d => by simp⟩
  one_mem' := ⟨0, fun d => by classical rw [coeff_one]; split <;> simp⟩
  add_mem' := by
    rintro a b ⟨i, ha⟩ ⟨j, hb⟩
    exact ⟨max i j, fun d => by
      rw [map_add]
      exact (F _).add_mem (hF (le_max_left _ _) (ha d)) (hF (le_max_right _ _) (hb d))⟩
  neg_mem' := by
    rintro a ⟨i, ha⟩
    exact ⟨i, fun d => by simpa using (F i).neg_mem (ha d)⟩
  mul_mem' := by
    classical
    rintro a b ⟨i, ha⟩ ⟨j, hb⟩
    refine ⟨max i j, fun d => ?_⟩
    rw [coeff_mul]
    exact (F _).sum_mem fun p _ =>
      (F _).mul_mem (hF (le_max_left _ _) (ha _)) (hF (le_max_right _ _) (hb _))

theorem mem_coefficientRing (F : ℕ → Subfield k) (hF : Monotone F)
    (a : MvPowerSeries σ k) :
    a ∈ coefficientRing F hF ↔ ∃ n, ∀ d, coeff d a ∈ F n := Iff.rfl

theorem finite_coefficients (F : ℕ → Subfield k) (hF : Monotone F)
    (s : Finset (coefficientRing (σ := σ) F hF)) :
    ∃ n, ∀ a ∈ s, ∀ d, coeff d (a : MvPowerSeries σ k) ∈ F n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨i, hi⟩ := a.property
    obtain ⟨j, hj⟩ := ih
    refine ⟨max i j, ?_⟩
    intro b hb d
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hF (le_max_left _ _) (hi d)
    · exact hF (le_max_right _ _) (hj b hb d)

noncomputable def coefficientRetraction (D : Subfield k) : k →ₗ[D] D :=
  (LinearMap.exists_leftInverse_of_injective (Algebra.linearMap D k)
    (LinearMap.ker_eq_bot.mpr D.subtype_injective)).choose

theorem coefficientRetraction_coe (D : Subfield k) (x : D) :
    coefficientRetraction D (x : k) = x :=
  LinearMap.congr_fun
    (LinearMap.exists_leftInverse_of_injective (Algebra.linearMap D k)
      (LinearMap.ker_eq_bot.mpr D.subtype_injective)).choose_spec x

noncomputable def seriesRetraction (D : Subfield k) :
    MvPowerSeries σ k →+ MvPowerSeries σ D where
  toFun a d := coefficientRetraction D (coeff d a)
  map_zero' := by
    apply MvPowerSeries.ext
    intro d
    change coefficientRetraction D (coeff d 0) = coeff d 0
    simp
  map_add' a b := by
    apply MvPowerSeries.ext
    intro d
    change coefficientRetraction D (coeff d (a + b)) =
      coefficientRetraction D (coeff d a) + coefficientRetraction D (coeff d b)
    simp

theorem seriesRetraction_mul (D : Subfield k) (a b : MvPowerSeries σ k)
    (hb : ∀ d, coeff d b ∈ D) :
    seriesRetraction D (a * b) = seriesRetraction D a * seriesRetraction D b := by
  classical
  apply MvPowerSeries.ext
  intro d
  change coefficientRetraction D (coeff d (a * b)) =
    coeff d (seriesRetraction D a * seriesRetraction D b)
  rw [coeff_mul, coeff_mul, map_sum]
  apply Finset.sum_congr rfl
  intro p _
  change coefficientRetraction D (coeff p.1 a * coeff p.2 b) =
    coefficientRetraction D (coeff p.1 a) * coefficientRetraction D (coeff p.2 b)
  let c : D := ⟨_, hb p.2⟩
  change coefficientRetraction D (coeff p.1 a * (c : k)) =
    coefficientRetraction D (coeff p.1 a) * coefficientRetraction D (c : k)
  have hh := (coefficientRetraction D).map_smul c (coeff p.1 a)
  change coefficientRetraction D ((c : k) * coeff p.1 a) =
    c * coefficientRetraction D (coeff p.1 a) at hh
  simpa [coefficientRetraction_coe, mul_comm] using hh

theorem map_seriesRetraction (D : Subfield k) (a : MvPowerSeries σ k)
    (ha : ∀ d, coeff d a ∈ D) :
    MvPowerSeries.map D.subtype (seriesRetraction D a) = a := by
  apply MvPowerSeries.ext
  intro d
  rw [coeff_map]
  exact congrArg Subtype.val (coefficientRetraction_coe D ⟨_, ha d⟩)


noncomputable def projectToCoefficientRing (F : ℕ → Subfield k) (hF : Monotone F)
    (n : ℕ) (a : MvPowerSeries σ k) : coefficientRing (σ := σ) F hF :=
  ⟨MvPowerSeries.map (F n).subtype (seriesRetraction (F n) a),
    n, fun d => by rw [coeff_map]; exact Subtype.property _⟩

theorem projectToCoefficientRing_coe (F : ℕ → Subfield k) (hF : Monotone F)
    (n : ℕ) (a : coefficientRing (σ := σ) F hF)
    (ha : ∀ d, coeff d (a : MvPowerSeries σ k) ∈ F n) :
    projectToCoefficientRing F hF n (a : MvPowerSeries σ k) = a :=
  Subtype.ext (map_seriesRetraction _ _ ha)

theorem projectToCoefficientRing_mul (F : ℕ → Subfield k) (hF : Monotone F)
    (n : ℕ) (a : MvPowerSeries σ k) (b : coefficientRing (σ := σ) F hF)
    (hb : ∀ d, coeff d (b : MvPowerSeries σ k) ∈ F n) :
    projectToCoefficientRing F hF n (a * (b : MvPowerSeries σ k)) =
      projectToCoefficientRing F hF n a * b := by
  apply Subtype.ext
  change MvPowerSeries.map (F n).subtype (seriesRetraction (F n) (a * (b : MvPowerSeries σ k))) =
    MvPowerSeries.map (F n).subtype (seriesRetraction (F n) a) * (b : MvPowerSeries σ k)
  rw [seriesRetraction_mul _ _ _ hb, map_mul, map_seriesRetraction _ _ hb]

set_option maxHeartbeats 1500000 in
theorem coefficientRing_comap_map (F : ℕ → Subfield k) (hF : Monotone F)
    (I : Ideal (coefficientRing (σ := σ) F hF)) :
    Ideal.comap (coefficientRing F hF).subtype (Ideal.map (coefficientRing F hF).subtype I) = I := by
  classical
  apply le_antisymm ?_ Ideal.le_comap_map
  intro a ha
  change (a : MvPowerSeries σ k) ∈ Ideal.map (coefficientRing F hF).subtype I at ha
  change (a : MvPowerSeries σ k) ∈ Ideal.span ((coefficientRing F hF).subtype '' (I : Set _)) at ha
  obtain ⟨T, hT, hspan⟩ := Submodule.mem_span_finite_of_mem_span ha
  have hv : ∀ t : T, ∃ b : coefficientRing (σ := σ) F hF, b ∈ I ∧ (b : MvPowerSeries σ k) = t := by
    intro t
    exact hT t.property
  choose v hvI hvEq using hv
  obtain ⟨n, hn⟩ := finite_coefficients F hF (insert a (T.attach.image v))
  have hrange : (T : Set (MvPowerSeries σ k)) = Set.range (fun t : T => (t : MvPowerSeries σ k)) := by
    ext z
    constructor
    · exact fun hz => ⟨⟨z, hz⟩, rfl⟩
    · rintro ⟨t, rfl⟩
      exact t.property
  rw [hrange, Ideal.mem_span_range_iff_exists_fun] at hspan
  obtain ⟨c, hc⟩ := hspan
  have hsum : ∑ t : T, projectToCoefficientRing F hF n (c t) * v t ∈ I :=
    I.sum_mem fun t _ => I.mul_mem_left _ (hvI t)
  have heq : ∑ t : T, projectToCoefficientRing F hF n (c t) * v t = a := by
    let proj : MvPowerSeries σ k →+ coefficientRing (σ := σ) F hF :=
      { toFun := projectToCoefficientRing F hF n
        map_zero' := Subtype.ext (by simp [projectToCoefficientRing])
        map_add' := fun x y => Subtype.ext (by simp [projectToCoefficientRing]) }
    have h := congrArg proj hc
    change proj _ = proj (a : MvPowerSeries σ k) at h
    rw [map_sum] at h
    change ∑ t : T, projectToCoefficientRing F hF n (c t * (t : MvPowerSeries σ k)) =
      projectToCoefficientRing F hF n (a : MvPowerSeries σ k) at h
    rw [projectToCoefficientRing_coe F hF n a (hn a (Finset.mem_insert_self _ _))] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro t _
    rw [← hvEq t, projectToCoefficientRing_mul F hF n _ (v t)]
    exact hn _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (T.mem_attach t)))
  rwa [heq] at hsum


theorem coefficientRing_noetherian [Finite σ] (F : ℕ → Subfield k) (hF : Monotone F) :
    IsNoetherianRing (coefficientRing (σ := σ) F hF) := by
  let R := coefficientRing (σ := σ) F hF
  let S := MvPowerSeries σ k
  let i : R →+* S := R.subtype
  letI : IsNoetherianRing S := MvPowerSeries.isNoetherianRing k
  apply monotone_stabilizes_iff_noetherian.mp
  intro f
  let g : ℕ →o Ideal S :=
    ⟨fun n => Ideal.map i (f n), fun _ _ h => Ideal.map_mono (f.monotone h)⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherianRing S) g
  refine ⟨n, fun m hm => ?_⟩
  have heq : Ideal.map i (f n) = Ideal.map i (f m) := hn m hm
  have := congrArg (Ideal.comap i) heq
  rwa [coefficientRing_comap_map F hF, coefficientRing_comap_map F hF] at this


noncomputable def stageInclusion (F : ℕ → Subfield k) (hF : Monotone F) (n : ℕ) :
    MvPowerSeries σ (F n) →+* coefficientRing (σ := σ) F hF where
  toFun a := ⟨MvPowerSeries.map (F n).subtype a, n, fun d => by
    rw [coeff_map]
    exact Subtype.property _⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' a b := Subtype.ext (map_add _ a b)
  map_mul' a b := Subtype.ext (map_mul _ a b)

theorem coefficientRing_isUnit (F : ℕ → Subfield k) (hF : Monotone F)
    (a : coefficientRing (σ := σ) F hF) :
    IsUnit a ↔ constantCoeff (a : MvPowerSeries σ k) ≠ 0 := by
  constructor
  · intro hu
    exact isUnit_iff_ne_zero.mp (hu.map (constantCoeff.comp (coefficientRing F hF).subtype))
  · intro hu
    obtain ⟨n, hn⟩ := a.property
    obtain heq := map_seriesRetraction (F n) (a : MvPowerSeries σ k) hn
    have ha : stageInclusion F hF n (seriesRetraction (F n) (a : MvPowerSeries σ k)) = a :=
      Subtype.ext heq
    refine ha ▸ (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr ?_)).map
      (stageInclusion F hF n)
    intro hz
    apply hu
    rw [← heq]
    change (F n).subtype ((coeff 0) (seriesRetraction (F n) (a : MvPowerSeries σ k))) = 0
    rw [show (coeff 0) (seriesRetraction (F n) (a : MvPowerSeries σ k)) = 0 from hz, map_zero]

theorem coefficientRing_isLocal (F : ℕ → Subfield k) (hF : Monotone F) :
    IsLocalRing (coefficientRing (σ := σ) F hF) := by
  apply IsLocalRing.of_nonunits_add
  intro a b ha hb
  change ¬ IsUnit a at ha
  change ¬ IsUnit b at hb
  change ¬ IsUnit (a + b)
  rw [coefficientRing_isUnit, not_ne_iff] at ha hb ⊢
  change constantCoeff ((a : MvPowerSeries σ k) + (b : MvPowerSeries σ k)) = 0
  rw [map_add, ha, hb, add_zero]

theorem coefficientRing_fraction_closed (F : ℕ → Subfield k) (hF : Monotone F)
    (a b : coefficientRing (σ := σ) F hF) (hb : b ≠ 0)
    (c : MvPowerSeries σ k)
    (h : c * (b : MvPowerSeries σ k) = (a : MvPowerSeries σ k)) :
    c ∈ coefficientRing F hF := by
  classical
  obtain ⟨n, hn⟩ := finite_coefficients F hF {a,b}
  have ha' := hn a (by simp)
  have hb' := hn b (by simp)
  change ∀ d, coeff d (a : MvPowerSeries σ k) ∈ F n at ha'
  change ∀ d, coeff d (b : MvPowerSeries σ k) ∈ F n at hb'
  have hp := congrArg (projectToCoefficientRing F hF n) h
  rw [projectToCoefficientRing_mul _ _ _ _ _ hb', projectToCoefficientRing_coe _ _ _ _ ha'] at hp
  have heq : (projectToCoefficientRing F hF n c : MvPowerSeries σ k) = c := by
    apply mul_right_cancel₀ (show (b : MvPowerSeries σ k) ≠ 0 from
      fun hz => hb (Subtype.ext hz))
    exact (congrArg Subtype.val hp).trans h.symm
  rw [← heq]
  exact (projectToCoefficientRing F hF n c).property

end Mo489156


namespace Mo489156

open MvPowerSeries

variable {k : Type*} [Field k]

noncomputable def seriesLine (s : k) : MvPowerSeries Bool k :=
  X true - C s * X false

theorem seriesLine_order (s : k) : (seriesLine s).order = 1 := by
  apply le_antisymm
  · have hh : coeff (Finsupp.single true 1) (seriesLine s) ≠ 0 := by
      have hn : Finsupp.single true (1 : ℕ) ≠ Finsupp.single false 1 := by
        intro h
        have := DFunLike.congr_fun h true
        simp at this
      simp [seriesLine, coeff_X, coeff_C_mul, hn]
    simpa using order_le hh
  · apply le_order
    intro d hd
    have hz : d = 0 := by
      have hdeg : Finsupp.degree d = 0 := Nat.lt_one_iff.mp (by exact_mod_cast hd)
      ext b
      by_contra hb
      have hh : Finsupp.single b 1 ≤ d :=
        Finsupp.single_le_iff.mpr (by simpa using Nat.one_le_iff_ne_zero.mpr hb)
      have := Finsupp.degree_mono hh
      simp [hdeg] at this
    subst d
    change constantCoeff (seriesLine s) = 0
    simp [seriesLine]

noncomputable def lineProduct (s : ℕ → k) (start n : ℕ) : MvPowerSeries Bool k :=
  ∏ i ∈ Finset.range n, seriesLine (s (start + i))

theorem lineProduct_order (s : ℕ → k) (start n : ℕ) :
    (lineProduct s start n).order = n := by
  induction n with
  | zero =>
    simp only [lineProduct, Finset.range_zero, Finset.prod_empty, Nat.cast_zero]
    apply le_antisymm _ (zero_le)
    have h : coeff (0 : Bool →₀ ℕ) (1 : MvPowerSeries Bool k) ≠ 0 := by simp
    simpa using order_le h
  | succ n ih =>
    rw [lineProduct, Finset.prod_range_succ, ← lineProduct, order_mul, ih, seriesLine_order]
    norm_cast

noncomputable def lineTerm (s c : ℕ → k) (start n : ℕ) : MvPowerSeries Bool k :=
  C (c (start + n)) * lineProduct s start (n + 1)

theorem lineTerm_order (s c : ℕ → k) (start n : ℕ) :
    (n + 1 : ℕ∞) ≤ (lineTerm s c start n).order := by
  rw [lineTerm, order_mul, lineProduct_order]
  have hh : (0 : ℕ∞) ≤ (C (σ := Bool) (c (start + n))).order := zero_le
  simpa only [Nat.cast_add, Nat.cast_one, zero_add] using
    (add_le_add hh (le_refl (↑n + 1 : ℕ∞)))

noncomputable def boundedSeriesSum (a : ℕ → MvPowerSeries Bool k) : MvPowerSeries Bool k :=
  fun d => ∑ n ∈ Finset.range (Finsupp.degree d + 1), coeff d (a n)

theorem coefficient_zero_below_order {a : MvPowerSeries Bool k} (d : Bool →₀ ℕ)
    (h : (↑(Finsupp.degree d : ℕ) : ℕ∞) < a.order) : coeff d a = 0 := by
  by_contra hn
  exact (not_lt_of_ge (order_le hn)) h

theorem boundedSeriesSum_coeff (a : ℕ → MvPowerSeries Bool k)
    (ha : ∀ n : ℕ, (n + 1 : ℕ∞) ≤ (a n).order)
    (d : Bool →₀ ℕ) (N : ℕ) (hN : Finsupp.degree d ≤ N) :
    coeff d (boundedSeriesSum a) = coeff d (∑ n ∈ Finset.range N, a n) := by
  rw [map_sum]
  change ∑ n ∈ Finset.range (Finsupp.degree d + 1), coeff d (a n) = _
  have hv : ∀ n, Finsupp.degree d ≤ n → coeff d (a n) = 0 := by
    intro n hn
    apply coefficient_zero_below_order
    apply lt_of_lt_of_le _ (ha n)
    exact_mod_cast Nat.lt_succ_of_le hn
  symm
  trans ∑ n ∈ Finset.range (Finsupp.degree d), coeff d (a n)
  · symm
    apply Finset.sum_subset (Finset.range_mono hN)
    intro n _ hn
    exact hv n (Nat.le_of_not_gt fun h => hn (Finset.mem_range.mpr h))
  · rw [Finset.sum_range_succ, hv _ le_rfl, add_zero]

theorem coeff_mul_congr_below (a b b' : MvPowerSeries Bool k) (d : Bool →₀ ℕ)
    (h : ∀ e ≤ d, coeff e b = coeff e b') :
    coeff d (a * b) = coeff d (a * b') := by
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [h p.2 (by rw [← he]; exact le_add_left (le_refl p.2))]

noncomputable def limitLineSeries (s c : ℕ → k) (start : ℕ) : MvPowerSeries Bool k :=
  boundedSeriesSum (lineTerm s c start)

theorem limitLineSeries_split (s c : ℕ → k) (n : ℕ) :
    limitLineSeries s c 0 =
      (∑ i ∈ Finset.range n, lineTerm s c 0 i) +
        lineProduct s 0 n * limitLineSeries s c n := by
  apply MvPowerSeries.ext
  intro d
  let m := Finsupp.degree d
  rw [limitLineSeries, boundedSeriesSum_coeff _ (lineTerm_order s c 0) d (n + m) (by omega)]
  have he : coeff d (lineProduct s 0 n * limitLineSeries s c n) =
      coeff d (lineProduct s 0 n * (∑ j ∈ Finset.range m, lineTerm s c n j)) := by
    apply coeff_mul_congr_below
    intro e he
    apply boundedSeriesSum_coeff _ (lineTerm_order s c n)
    exact Finsupp.degree_mono he
  rw [map_add, he, ← map_add]
  congr 1
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [lineTerm, zero_add, lineProduct]
  rw [show n + j + 1 = n + (j + 1) by omega, Finset.prod_range_add]
  ring

end Mo489156

namespace Mo489156

open MvPowerSeries

variable {k : Type*} [Field k]

noncomputable def seriesStage (D : Subfield k) : Subring (MvPowerSeries Bool k) :=
  (MvPowerSeries.map D.subtype).range

theorem mem_seriesStage (D : Subfield k) (v : MvPowerSeries Bool k) :
    v ∈ seriesStage D ↔ ∀ d, coeff d v ∈ D := by
  constructor
  · rintro ⟨w, rfl⟩ d
    rw [coeff_map]
    exact Subtype.property _
  · intro h
    exact ⟨seriesRetraction D v, map_seriesRetraction D v h⟩

theorem X_mem_seriesStage (D : Subfield k) (i : Bool) :
    X i ∈ seriesStage D := ⟨X i, map_X _ i⟩

theorem C_mem_seriesStage (D : Subfield k) (r : k) (hr : r ∈ D) :
    C r ∈ seriesStage D := ⟨C (⟨r, hr⟩ : D), map_C _ _⟩

theorem lineProduct_mem_seriesStage (D : Subfield k) (s : ℕ → k)
    (hs : ∀ i, s i ∈ D) (start n : ℕ) :
    lineProduct s start n ∈ seriesStage D := by
  apply (seriesStage D).prod_mem
  intro i _
  exact (seriesStage D).sub_mem (X_mem_seriesStage D true)
    ((seriesStage D).mul_mem (C_mem_seriesStage D _ (hs _)) (X_mem_seriesStage D false))

theorem limitLineSeries_not_mem (F : ℕ → Subfield k) (hF : Monotone F)
    (s c : ℕ → k) (hs : ∀ n i, s i ∈ F n)
    (hc : ∀ n i, i < n → c i ∈ F n) (hnc : ∀ n, c n ∉ F n) :
    limitLineSeries s c 0 ∉ coefficientRing F hF := by
  classical
  rintro ⟨n, hn⟩
  let p := lineProduct s 0 (n + 1)
  have he : ∃ d : Bool →₀ ℕ, Finsupp.degree d ≤ n + 1 ∧ coeff d p ≠ 0 := by
    by_contra! h
    have ht : (↑(n + 2 : ℕ) : ℕ∞) ≤ p.order := le_order (by
      intro d hd
      exact h d (Nat.le_of_lt_succ (by exact_mod_cast hd)))
    rw [lineProduct_order] at ht
    norm_cast at ht
    omega
  obtain ⟨d, hd, hpd⟩ := he
  have hpF := (mem_seriesStage (F n) p).mp
    (lineProduct_mem_seriesStage (F n) s (hs n) 0 (n + 1)) d
  have hsum : (∑ i ∈ Finset.range n, lineTerm s c 0 i) ∈ seriesStage (F n) := by
    apply (seriesStage (F n)).sum_mem
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact (seriesStage (F n)).mul_mem (C_mem_seriesStage _ _ (by simpa using hc n i hi'))
      (lineProduct_mem_seriesStage (F n) s (hs n) 0 _)
  have hsumF := (mem_seriesStage _ _).mp hsum d
  have hf := hn d
  rw [limitLineSeries, boundedSeriesSum_coeff _ (lineTerm_order s c 0) d (n + 1) hd,
    Finset.sum_range_succ, map_add] at hf
  have hterm : coeff d (lineTerm s c 0 n) ∈ F n := by
    have hh := (F n).sub_mem hf hsumF
    rwa [add_sub_cancel_left] at hh
  rw [lineTerm, coeff_C_mul, zero_add] at hterm
  exact hnc n (by
    have hmul := (F n).mul_mem hterm ((F n).inv_mem hpF)
    change c n * coeff d p * (coeff d p)⁻¹ ∈ F n at hmul
    rwa [mul_assoc, mul_inv_cancel₀ hpd, mul_one] at hmul)

theorem powerSeries_charP [CharP k 2] : CharP (MvPowerSeries Bool k) 2 := by
  constructor
  intro n
  exact ⟨fun h => (CharP.cast_eq_zero_iff k 2 n).mp (by
    simpa using congrArg (constantCoeff : MvPowerSeries Bool k →+* k) h),
    fun h => by rw [← map_natCast (C : k →+* MvPowerSeries Bool k),
      (CharP.cast_eq_zero_iff k 2 n).mpr h, map_zero]⟩

theorem squared_series_in_stage [CharP k 2] (D : Subfield k) (hD : ∀ a : k, a ^ 2 ∈ D)
    (v : MvPowerSeries Bool k) : v ^ 2 ∈ seriesStage D := by
  classical
  letI : CharP (MvPowerSeries Bool k) 2 := powerSeries_charP
  apply (mem_seriesStage _ _).mpr
  intro d
  let ad := Finset.HasAntidiagonal.antidiagonal d
  let T := ad.image Prod.fst ∪ ad.image Prod.snd
  let w : MvPowerSeries Bool k := ∑ e ∈ T, (monomial e) (coeff e v)
  have hc : ∀ e ∈ T, coeff e w = coeff e v := by
    intro e he
    rw [show w = ∑ q ∈ T, (monomial q) (coeff q v) from rfl, map_sum,
      Finset.sum_eq_single e]
    · simp [coeff_monomial]
    · intro q _ hq
      simp [coeff_monomial, Ne.symm hq]
    · exact fun hn => False.elim (hn he)
  have he : coeff d (v ^ 2) = coeff d (w ^ 2) := by
    rw [pow_two, pow_two, coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro p hp
    change p ∈ ad at hp
    rw [hc _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)),
      hc _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))]
  have hsq : w ^ 2 = ∑ e ∈ T, ((monomial e) (coeff e v)) ^ 2 :=
    map_sum (frobenius (MvPowerSeries Bool k) 2) _ _
  rw [he, hsq, map_sum]
  apply D.sum_mem
  intro e _
  rw [pow_two, monomial_mul_monomial, coeff_monomial]
  split
  · simpa only [pow_two] using hD (coeff e v)
  · exact D.zero_mem

end Mo489156

namespace Mo489156

universe u

abbrev CP := MvPolynomial (ULift.{u} ℕ) (ZMod 2)
abbrev CK := FractionRing CP.{u}

noncomputable def generator (i : ℕ) : CK.{u} :=
  algebraMap CP.{u} CK.{u} (MvPolynomial.X (ULift.up i))

noncomputable def fieldStageFor {k : Type*} [Field k] [CharP k 2]
    (c : ℕ → k) (n : ℕ) : Subfield k :=
  Subfield.closure (Set.range (frobenius k 2) ∪ {x | ∃ i < n, c i = x})

noncomputable def fieldStage (n : ℕ) : Subfield CK.{u} :=
  fieldStageFor generator n

theorem fieldStage_mono : Monotone (fieldStage.{u}) := by
  intro i j hij
  apply Subfield.closure_mono
  apply Set.union_subset_union_right _
  rintro a ⟨k, hk, rfl⟩
  exact ⟨k, hk.trans_le hij, rfl⟩

theorem square_mem_fieldStage (n : ℕ) (x : CK.{u}) : x ^ 2 ∈ fieldStage n :=
  Subfield.subset_closure (Or.inl ⟨x, rfl⟩)

theorem generator_mem_fieldStage {i n : ℕ} (h : i < n) :
    generator.{u} i ∈ fieldStage n :=
  Subfield.subset_closure (Or.inr ⟨i, h, rfl⟩)


set_option maxHeartbeats 450000 in
noncomputable def perturbPolynomial (n : ℕ) : CP.{u} →+* DualNumber CK.{u} :=
  MvPolynomial.eval₂Hom ((algebraMap CK.{u} (DualNumber CK.{u})).comp
      ((algebraMap CP.{u} CK.{u}).comp MvPolynomial.C))
    (fun i => algebraMap CK.{u} (DualNumber CK.{u}) (generator i.down) +
      if i.down = n then DualNumber.eps else 0)

set_option maxHeartbeats 450000 in
theorem perturbPolynomial_fst (n : ℕ) :
    (TrivSqZeroExt.fstHom CK.{u} CK.{u} CK.{u}).toRingHom.comp (perturbPolynomial.{u} n) = algebraMap CP.{u} CK := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [perturbPolynomial]
  · intro i
    cases i
    simp [perturbPolynomial, generator]
    split <;> simp [TrivSqZeroExt.algebraMap_eq_inl]

set_option maxHeartbeats 450000 in
noncomputable def perturb (n : ℕ) : CK.{u} →+* DualNumber CK.{u} :=
  IsLocalization.lift (M := nonZeroDivisors CP.{u}) (S := CK.{u}) (g := perturbPolynomial n) (by
    intro y
    apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    have hh := DFunLike.congr_fun (perturbPolynomial_fst.{u} n) (y : CP.{u})
    change (perturbPolynomial.{u} n (y : CP.{u})).fst = algebraMap CP.{u} CK.{u} y at hh
    rw [hh]
    exact (IsLocalization.map_units CK.{u} y))

set_option maxHeartbeats 450000 in
theorem perturb_on_polynomial (n : ℕ) (p : CP.{u}) :
    perturb.{u} n (algebraMap CP.{u} CK.{u} p) = perturbPolynomial.{u} n p := by
  exact IsLocalization.lift_eq (M := nonZeroDivisors CP.{u}) (g := perturbPolynomial.{u} n) _ p

theorem perturb_generator (n i : ℕ) :
    perturb.{u} n (generator.{u} i) = algebraMap CK.{u} (DualNumber CK.{u}) (generator.{u} i) +
      (if i = n then DualNumber.eps else 0) := by
  rw [show generator.{u} i = algebraMap CP.{u} CK.{u} (MvPolynomial.X (ULift.up i)) from rfl,
    perturb_on_polynomial]
  simp [perturbPolynomial, generator]

set_option maxHeartbeats 450000 in
theorem perturb_fst (n : ℕ) (x : CK.{u}) : (perturb n x).fst = x := by
  have heq : (TrivSqZeroExt.fstHom CK.{u} CK.{u} CK.{u}).toRingHom.comp (perturb.{u} n) = RingHom.id CK := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors CP.{u})
    apply RingHom.ext
    intro z
    show (TrivSqZeroExt.fstHom CK.{u} CK.{u} CK.{u}).toRingHom (perturb.{u} n (algebraMap CP.{u} CK.{u} z)) = algebraMap CP.{u} CK.{u} z
    rw [perturb_on_polynomial]
    exact DFunLike.congr_fun (perturbPolynomial_fst n) z
  exact DFunLike.congr_fun heq x

def fixedField {k : Type*} [Field k] (f g : k →+* DualNumber k) : Subfield k where
  carrier := {x | f x = g x}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change f (x + y) = g (x + y)
    rw [map_add, map_add, show f x = g x from hx, show f y = g y from hy]
  neg_mem' := by
    intro x hx
    change f (-x) = g (-x)
    rw [map_neg, map_neg, show f x = g x from hx]
  mul_mem' := by
    intro x y hx hy
    change f (x * y) = g (x * y)
    rw [map_mul, map_mul, show f x = g x from hx, show f y = g y from hy]
  inv_mem' := by
    intro x hx
    change f x = g x at hx
    change f x⁻¹ = g x⁻¹
    by_cases hz : x = 0
    · simp [hz]
    · have hfu : IsUnit (f x) := (isUnit_iff_ne_zero.mpr hz).map f
      apply hfu.mul_left_cancel
      rw [← map_mul, mul_inv_cancel₀ hz, map_one, hx, ← map_mul, mul_inv_cancel₀ hz, map_one]

theorem dual_square_eq {k : Type*} [Field k] [CharP k 2]
    (x : DualNumber k) (t : k) (ht : x.fst = t) :
    x ^ 2 = (TrivSqZeroExt.inl t : DualNumber k) ^ 2 := by
  apply TrivSqZeroExt.ext
  · simp [pow_two, ht]
  · have htwo : (2 : k) = 0 := CharP.cast_eq_zero k 2
    rw [pow_two, DualNumber.snd_mul, mul_comm x.snd x.fst, ← two_mul, htwo, zero_mul]
    simp [pow_two, DualNumber.snd_mul]

theorem fieldStageFor_not_mem {k : Type*} [Field k] [CharP k 2] (c : ℕ → k)
    (n : ℕ) (f : k →+* DualNumber k) (hfst : ∀ a, (f a).fst = a)
    (hc : ∀ i, f (c i) = TrivSqZeroExt.inl (c i) + if i = n then DualNumber.eps else 0) :
    c n ∉ fieldStageFor c n := by
  let g : k →+* DualNumber k := algebraMap k (DualNumber k)
  have incl : fieldStageFor c n ≤ fixedField f g := by
    apply Subfield.closure_le.mpr
    rintro a (⟨b, rfl⟩ | ⟨i, hi, rfl⟩)
    · change f (b ^ 2) = g (b ^ 2)
      rw [map_pow, map_pow]
      exact dual_square_eq (f b) b (hfst b)
    · change f (c i) = TrivSqZeroExt.inl (c i)
      rw [hc, if_neg (ne_of_lt hi), add_zero]
  intro hn
  have e : f (c n) = g (c n) := incl hn
  rw [hc, if_pos rfl] at e
  have e' := congrArg (TrivSqZeroExt.snd : DualNumber k → k) e
  exact one_ne_zero (by
    simpa only [g, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_inl, DualNumber.snd_eps, zero_add] using e')

set_option maxHeartbeats 450000 in
theorem generator_not_mem_fieldStage (n : ℕ) :
    generator.{u} n ∉ fieldStage.{u} n := by
  exact fieldStageFor_not_mem generator.{u} n (perturb.{u} n) (perturb_fst n) (perturb_generator n)

end Mo489156

private def singularLocus (R : Type*) [CommRing R] : Set (PrimeSpectrum R) :=
  {p | ¬ IsRegularLocalRing (Localization.AtPrime p.asIdeal)}

lemma mo489156_not_closed_of_family {R : Type*} [CommRing R]
    (p : PrimeSpectrum R) (P : ℕ → PrimeSpectrum R)
    (hp : IsRegularLocalRing (Localization.AtPrime p.asIdeal))
    (hP : ∀ n, ¬ IsRegularLocalRing (Localization.AtPrime (P n).asIdeal))
    (hd : ∀ r : R, (∀ n, r ∈ (P n).asIdeal) → r ∈ p.asIdeal) :
    ¬ IsClosed (singularLocus R) := by
  intro hc
  obtain ⟨s, hs⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus _).mp hc
  suffices hm : p ∈ singularLocus R from hm hp
  rw [hs]
  intro r hr
  apply hd
  intro n
  have hn : P n ∈ singularLocus R := hP n
  rw [hs] at hn
  exact hn hr

lemma mo489156_regular_at_zero {R : Type*} [CommRing R] [IsDomain R] :
    IsRegularLocalRing (Localization.AtPrime (⊥ : Ideal R)) := by
  let T := Localization.AtPrime (⊥ : Ideal R)
  haveI : IsFractionRing R T := by
    change IsLocalization (nonZeroDivisors R) T
    rw [← Ideal.primeCompl_bot]
    dsimp [T]
    infer_instance
  letI : Field T := IsFractionRing.toField R
  change IsRegularLocalRing T
  infer_instance

lemma mo489156_finitely_many_prime_divisors {R : Type*} [CommRing R] [IsDomain R]
    [WfDvdMonoid R] (a : ℕ → R) (ha : ∀ n, Prime (a n))
    (hne : ∀ i j, Associated (a i) (a j) → i = j) (r : R) (hr : r ≠ 0) :
    {n | a n ∣ r}.Finite := by
  classical
  revert hr
  induction r using WfDvdMonoid.induction_on_irreducible with
  | zero => simp
  | unit u hu =>
    intro _
    have hempty : {n | a n ∣ u} = ∅ := by
      ext n
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => (ha n).not_unit (isUnit_of_dvd_unit h hu)
    rw [hempty]
    exact Set.finite_empty
  | mul r i hr hi ih =>
    intro _
    have hsingle : {n | a n ∣ i}.Subsingleton := by
      intro m hm n hn
      have hm' := (ha m).irreducible.associated_of_dvd hi hm
      have hn' := (ha n).irreducible.associated_of_dvd hi hn
      exact hne _ _ (hm'.trans hn'.symm)
    apply (hsingle.finite.union (ih hr)).subset
    intro n hn
    exact (ha n).dvd_mul.mp hn

lemma mo489156_intersection_primes {R : Type*} [CommRing R] [IsDomain R]
    [WfDvdMonoid R] (a : ℕ → R) (ha : ∀ n, Prime (a n))
    (hne : ∀ i j, Associated (a i) (a j) → i = j) (r : R)
    (hr : ∀ n, r ∈ Ideal.span ({a n} : Set R)) : r = 0 := by
  by_contra hn
  have hf := mo489156_finitely_many_prime_divisors a ha hne r hn
  have heq : {n | a n ∣ r} = Set.univ :=
    Set.eq_univ_of_forall (fun n => Ideal.mem_span_singleton.mp (hr n))
  exact Set.infinite_univ (heq ▸ hf)

lemma mo489156_density_via_squares {R A : Type*} [CommRing R] [IsDomain R]
    [WfDvdMonoid R] [CommRing A] [IsDomain A]
    (f : R →+* A) (hf : ∀ b : A, ∃ r : R, f r = b ^ 2)
    (a : ℕ → R) (ha : ∀ n, Prime (a n)) (hne : ∀ i j, Associated (a i) (a j) → i = j)
    (P : ℕ → PrimeSpectrum A)
    (hP : ∀ n, Ideal.comap f (P n).asIdeal = Ideal.span ({a n} : Set R))
    (b : A) (hb : ∀ n, b ∈ (P n).asIdeal) : b = 0 := by
  obtain ⟨r, hr⟩ := hf b
  have hz : r = 0 := mo489156_intersection_primes a ha hne r (by
    intro n
    rw [← hP n]
    change f r ∈ (P n).asIdeal
    rw [hr, pow_two]
    exact (P n).asIdeal.mul_mem_left _ (hb n))
  have hbzero : b * b = 0 := by rw [← pow_two, ← hr, hz, map_zero]
  exact (mul_eq_zero.mp hbzero).elim id id

def mo489156_model (S : Type*) [CommRing S] [IsRegularLocalRing S] : Prop :=
  ∃ x : S, x ≠ 0 ∧ x ∈ IsLocalRing.maximalIdeal S ^ 2 ∧
    let A := S ⧸ Ideal.span ({x} : Set S)
    ∃ (d : IsDomain A) (P : ℕ → PrimeSpectrum A),
      (∀ n, ¬ IsRegularLocalRing (Localization.AtPrime (P n).asIdeal)) ∧
      ∀ b : A, (∀ n, b ∈ (P n).asIdeal) → b = 0



namespace Mo489156

open MvPowerSeries

variable {k σ : Type*} [Field k]

instance powerSeries_domain [Finite σ] : IsDomain (MvPowerSeries σ k) := ⟨⟩

noncomputable def axisPartFun (s : σ) (a : MvPowerSeries σ k) : MvPowerSeries σ k :=
  fun d => if d s = 0 then coeff d a else 0

noncomputable def axisPart (s : σ) : MvPowerSeries σ k →+* MvPowerSeries σ k := by
  classical
  refine
    { toFun := axisPartFun s
      map_one' := ?_
      map_mul' := ?_
      map_zero' := ?_
      map_add' := ?_ }
  · apply MvPowerSeries.ext
    intro d
    change (if d s = 0 then coeff d 1 else 0) = coeff d 1
    by_cases hd : d s = 0
    · simp [hd]
    · have hne : d ≠ 0 := fun h => hd (h ▸ rfl)
      simp [hd, coeff_one, hne]
  · intro a b
    apply MvPowerSeries.ext
    intro d
    change (if d s = 0 then coeff d (a * b) else 0) =
      (coeff d) (axisPartFun s a * axisPartFun s b)
    rw [coeff_mul, coeff_mul]
    by_cases hd : d s = 0
    · rw [if_pos hd]
      apply Finset.sum_congr rfl
      intro p hp
      have hh := DFunLike.congr_fun (Finset.HasAntidiagonal.mem_antidiagonal.mp hp) s
      rw [Finsupp.add_apply, hd] at hh
      obtain ⟨hl, hr⟩ := Nat.add_eq_zero_iff.mp hh
      change coeff p.1 a * coeff p.2 b =
        (if p.1 s = 0 then coeff p.1 a else 0) * (if p.2 s = 0 then coeff p.2 b else 0)
      rw [if_pos hl, if_pos hr]
    · rw [if_neg hd, Finset.sum_eq_zero]
      intro p hp
      have hh := DFunLike.congr_fun (Finset.HasAntidiagonal.mem_antidiagonal.mp hp) s
      rw [Finsupp.add_apply] at hh
      change (if p.1 s = 0 then coeff p.1 a else 0) *
        (if p.2 s = 0 then coeff p.2 b else 0) = 0
      by_cases hl : p.1 s = 0
      · have hr : p.2 s ≠ 0 := by omega
        simp [hr]
      · simp [hl]
  · apply MvPowerSeries.ext
    intro d
    change (if d s = 0 then coeff d 0 else 0) = coeff d 0
    simp
  · intro a b
    apply MvPowerSeries.ext
    intro d
    change (if d s = 0 then coeff d (a + b) else 0) =
      (coeff d) (axisPartFun s a + axisPartFun s b)
    rw [map_add, map_add]
    change (if d s = 0 then coeff d a + coeff d b else 0) =
      (if d s = 0 then coeff d a else 0) + (if d s = 0 then coeff d b else 0)
    split <;> simp

theorem coeff_axisPart (s : σ) (a : MvPowerSeries σ k) (d : σ →₀ ℕ) :
    coeff d (axisPart s a) = if d s = 0 then coeff d a else 0 := by
  classical
  rfl

theorem X_span_prime [Finite σ] (s : σ) :
    (Ideal.span ({X s} : Set (MvPowerSeries σ k))).IsPrime := by
  have heq : RingHom.ker (axisPart (k := k) s) = Ideal.span ({X s} : Set (MvPowerSeries σ k)) := by
    ext a
    rw [Ideal.mem_span_singleton, X_dvd_iff]
    change axisPart s a = 0 ↔ _
    constructor
    · intro h d hd
      have hh := congrArg (coeff d) h
      simpa [coeff_axisPart, hd] using hh
    · intro h
      apply MvPowerSeries.ext
      intro d
      rw [coeff_axisPart, map_zero]
      split
      · exact h d ‹_›
      · rfl
  rw [← heq]
  exact RingHom.ker_isPrime _


noncomputable def shearCoordinates (s : k) : Bool → MvPowerSeries Bool k :=
  fun i => if i then X true + C s * X false else X false

theorem shearCoordinates_hasSubst (s : k) : HasSubst (shearCoordinates s) :=
  hasSubst_of_constantCoeff_zero (by intro i; cases i <;> simp [shearCoordinates])

noncomputable def shear (s : k) : MvPowerSeries Bool k →+* MvPowerSeries Bool k :=
  (substAlgHom (shearCoordinates_hasSubst s)).toRingHom

theorem shear_X (s : k) (i : Bool) : shear s (X i) = shearCoordinates s i :=
  substAlgHom_X _ _

theorem shear_C (s r : k) :
    shear s (C r) = C r := (substAlgHom (shearCoordinates_hasSubst s)).commutes r

theorem shear_comp_neg_apply (s : k) (a : MvPowerSeries Bool k) :
    shear (-s) (shear s a) = a := by
  have hh (t : k) (v : MvPowerSeries Bool k) : shear t v = subst (shearCoordinates t) v :=
    substAlgHom_apply _ _
  rw [hh (-s), hh s]
  change (subst (shearCoordinates (-s)) ∘ subst (shearCoordinates s)) a = a
  rw [subst_comp_subst (shearCoordinates_hasSubst s) (shearCoordinates_hasSubst (-s))]
  have hu : (fun i => subst (shearCoordinates (-s)) (shearCoordinates s i)) =
      (X : Bool → MvPowerSeries Bool k) := by
    funext i
    rw [← hh (-s)]
    cases i
    · simp [shearCoordinates, shear_X]
    · simp [shearCoordinates, shear_X, shear_C]
  rw [hu, subst_self]
  rfl

theorem shear_injective (s : k) : Function.Injective (shear s) :=
  Function.LeftInverse.injective (shear_comp_neg_apply s)

theorem shear_surjective (s : k) : Function.Surjective (shear s) := by
  intro a
  refine ⟨shear (-s) a, ?_⟩
  simpa only [neg_neg] using shear_comp_neg_apply (-s) a

end Mo489156


namespace Mo489156

open MvPowerSeries

variable {k : Type*} [Field k]

theorem shear_seriesLine (s t : k) :
    shear s (seriesLine t) =
      X true + C s * X false - C t * X false := by
  simp [seriesLine, shear_C, shear_X, shearCoordinates]

theorem seriesLine_prime (s : k) :
    (Ideal.span ({seriesLine s} : Set (MvPowerSeries Bool k))).IsPrime := by
  let I := Ideal.span ({seriesLine s} : Set (MvPowerSeries Bool k))
  have hs : shear s (seriesLine s) = X true := by rw [shear_seriesLine, add_sub_cancel_right]
  have hmap : Ideal.map (shear s) I =
      Ideal.span ({X true} : Set (MvPowerSeries Bool k)) := by
    rw [Ideal.map_span]
    simp [hs]
  have hI : I = Ideal.comap (shear s) (Ideal.span ({X true} : Set (MvPowerSeries Bool k))) := by
    rw [← hmap, Ideal.comap_map_of_bijective _ ⟨shear_injective s, shear_surjective s⟩]
  change I.IsPrime
  rw [hI]
  letI : (Ideal.span ({X true} : Set (MvPowerSeries Bool k))).IsPrime := X_span_prime true
  exact Ideal.IsPrime.comap (shear s)

theorem seriesLine_dvd_eq {s t : k} (h : seriesLine s ∣ seriesLine t) : s = t := by
  have hd := map_dvd (shear s) h
  rw [shear_seriesLine, add_sub_cancel_right, shear_seriesLine, X_dvd_iff] at hd
  have hh := hd (Finsupp.single false 1) (by simp)
  have hn : Finsupp.single false (1 : ℕ) ≠ Finsupp.single true 1 := by
    intro he
    have := DFunLike.congr_fun he false
    simp at this
  simp [coeff_X, coeff_C_mul, hn] at hh
  exact sub_eq_zero.mp hh

end Mo489156


namespace Mo489156

open MvPowerSeries

variable {k : Type*} [Field k]
variable (F : ℕ → Subfield k) (hF : Monotone F)

abbrev B := MvPowerSeries Bool k
abbrev R₂ := coefficientRing (σ := Bool) F hF

noncomputable def axisVar (i : Bool) : R₂ F hF :=
  ⟨X i, 0, fun d => by classical rw [coeff_X]; split <;> simp⟩

theorem axisVar_ne_zero (i : Bool) : axisVar F hF i ≠ 0 := by
  intro h
  have hh := congrArg (fun z : R₂ F hF => coeff (Finsupp.single i 1) (z : (B (k := k)))) h
  change coeff (Finsupp.single i 1) (X i : (B (k := k))) = coeff _ (0 : (B (k := k))) at hh
  simp [coeff_X] at hh

theorem span_singleton_comap_coeffRing (a : R₂ F hF) (ha : a ≠ 0) :
    Ideal.comap (R₂ F hF).subtype (Ideal.span ({(a : (B (k := k)))} : Set (B (k := k)))) =
      Ideal.span ({a} : Set (R₂ F hF)) := by
  ext x
  change (x : (B (k := k))) ∈ Ideal.span ({(a : (B (k := k)))} : Set (B (k := k))) ↔ _
  rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have hc' : c ∈ R₂ F hF := coefficientRing_fraction_closed F hF x a ha c (by rw [mul_comm, ← hc])
    exact ⟨⟨c, hc'⟩, Subtype.ext hc⟩
  · rintro ⟨c, rfl⟩
    exact ⟨(c : (B (k := k))), rfl⟩

theorem axisVar_prime (i : Bool) :
    (Ideal.span ({axisVar F hF i} : Set (R₂ F hF))).IsPrime := by
  rw [← span_singleton_comap_coeffRing F hF _ (axisVar_ne_zero F hF i)]
  haveI : (Ideal.span ({(axisVar F hF i : (B (k := k)))} : Set (B (k := k)))).IsPrime := X_span_prime i
  exact Ideal.IsPrime.comap (R₂ F hF).subtype

theorem axis_true_not_in_axis_false :
    axisVar F hF true ∉ Ideal.span ({axisVar F hF false} : Set (R₂ F hF)) := by
  rw [← span_singleton_comap_coeffRing F hF _ (axisVar_ne_zero F hF false)]
  change (X true : (B (k := k))) ∉ Ideal.span ({X false} : Set (B (k := k)))
  rw [Ideal.mem_span_singleton, X_dvd_iff]
  intro h
  have hh := h (Finsupp.single true 1) (by simp)
  simp [coeff_X] at hh

theorem coefficientRing_maximalIdeal :
    @IsLocalRing.maximalIdeal (R₂ F hF) _ (coefficientRing_isLocal F hF) =
      Ideal.span ({axisVar F hF false, axisVar F hF true} : Set (R₂ F hF)) := by
  classical
  letI : IsLocalRing (R₂ F hF) := coefficientRing_isLocal F hF
  let I := Ideal.span ({axisVar F hF false, axisVar F hF true} : Set (R₂ F hF))
  change IsLocalRing.maximalIdeal (R₂ F hF) = I
  apply le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · intro a ha
    have ha0 : constantCoeff (a : (B (k := k))) = 0 := by
      have h := (IsLocalRing.mem_maximalIdeal a).mp ha
      simpa [nonunits, coefficientRing_isUnit] using h
    let x := axisVar F hF false
    let y := axisVar F hF true
    let c : R₂ F hF := ⟨axisPart true (a : (B (k := k))), by
      obtain ⟨n, hn⟩ := a.property
      refine ⟨n, fun d => ?_⟩
      rw [coeff_axisPart]
      split
      · exact hn d
      · exact (F n).zero_mem⟩
    have hx : (X false : (B (k := k))) ∣ (c : (B (k := k))) := X_dvd_iff.mpr (by
      intro d hd
      change coeff d (axisPart true (a : (B (k := k)))) = 0
      rw [coeff_axisPart]
      split
      · have hz : d = 0 := by
          ext i
          cases i
          · exact hd
          · exact ‹d true = 0›
        rw [hz, coeff_zero_eq_constantCoeff, ha0]
      · rfl)
    have hy : (X true : (B (k := k))) ∣ ((a - c : R₂ F hF) : (B (k := k))) := X_dvd_iff.mpr (by
      intro d hd
      change coeff d ((a : (B (k := k))) - axisPart true (a : (B (k := k)))) = 0
      rw [map_sub, coeff_axisPart, if_pos hd, sub_self])
    have hc : c ∈ Ideal.span ({x} : Set (R₂ F hF)) := by
      rw [← span_singleton_comap_coeffRing F hF x (axisVar_ne_zero F hF false)]
      exact Ideal.mem_span_singleton.mpr hx
    have hdiff : a - c ∈ Ideal.span ({y} : Set (R₂ F hF)) := by
      rw [← span_singleton_comap_coeffRing F hF y (axisVar_ne_zero F hF true)]
      exact Ideal.mem_span_singleton.mpr hy
    have hxI : Ideal.span ({x} : Set (R₂ F hF)) ≤ I :=
      (Ideal.span_singleton_le_iff_mem I).mpr (Ideal.subset_span (by simp [I,x]))
    have hyI : Ideal.span ({y} : Set (R₂ F hF)) ≤ I :=
      (Ideal.span_singleton_le_iff_mem I).mpr (Ideal.subset_span (by simp [I,y]))
    exact sub_add_cancel a c ▸ I.add_mem (hyI hdiff) (hxI hc)
  · intro a ha
    change a ∈ IsLocalRing.maximalIdeal (R₂ F hF)
    rw [IsLocalRing.mem_maximalIdeal]
    change ¬ IsUnit a
    rw [coefficientRing_isUnit, not_ne_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl <;> exact constantCoeff_X _

end Mo489156


namespace Mo489156

open Polynomial

variable {R : Type*} [CommRing R] (f : R)

abbrev Q := QuadraticAlgebra R f 0

def quadraticEmbedding {B : Type*} [CommRing B]
    (e : R →+* B) (g : B) (hg : g ^ 2 = e f) :
    Q f →+* B where
  toFun z := e z.re + e z.im * g
  map_zero' := by simp
  map_one' := by change e 1 + e 0 * g = 1; simp
  map_add' x y := by
    change e (x.re + y.re) + e (x.im + y.im) * g =
      (e x.re + e x.im * g) + (e y.re + e y.im * g)
    simp only [map_add]
    ring
  map_mul' x y := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul,
      add_zero, map_add, map_mul]
    rw [← hg]
    ring

theorem quadraticEmbedding_injective {B : Type*} [CommRing B]
    (e : R →+* B) (he : Function.Injective e) (g : B) (hg : g ^ 2 = e f)
    (hfrac : ∀ a b : R, b ≠ 0 → g * e b ≠ e a) :
    Function.Injective (quadraticEmbedding f e g hg) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  change e z.re + e z.im * g = 0 at hz
  have hb : z.im = 0 := by
    by_contra hb
    apply hfrac (-z.re) z.im hb
    rw [map_neg, mul_comm, eq_neg_iff_add_eq_zero, add_comm]
    exact hz
  rw [hb, map_zero, zero_mul, add_zero] at hz
  have ha := he (hz.trans (map_zero e).symm)
  exact QuadraticAlgebra.ext ha hb

def quadraticEval : R[X] →+* Q f :=
  eval₂RingHom (algebraMap R (Q f)) QuadraticAlgebra.omega

@[simp] theorem quadraticEval_C (a : R) :
    quadraticEval f (C a) = algebraMap R (Q f) a := by
  simp [quadraticEval]

@[simp] theorem quadraticEval_X :
    quadraticEval f X = QuadraticAlgebra.omega := by simp [quadraticEval]

theorem quadraticEval_linear (a b : R) :
    quadraticEval f (C b * X + C a) = ⟨a,b⟩ := by
  apply QuadraticAlgebra.ext <;>
    simp [QuadraticAlgebra.omega, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

theorem quadraticEval_surjective : Function.Surjective (quadraticEval f) :=
  fun z => ⟨C z.im * X + C z.re, quadraticEval_linear f z.re z.im⟩

theorem quadraticEval_relation :
    quadraticEval f (X ^ 2 - C f) = 0 := by
  apply QuadraticAlgebra.ext <;>
    simp [QuadraticAlgebra.omega, pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

theorem quadraticEval_ker [Nontrivial R] :
    RingHom.ker (quadraticEval f) = Ideal.span ({X ^ 2 - C f} : Set R[X]) := by
  let q : R[X] := X ^ 2 - C f
  have hq : q.Monic := monic_X_pow_sub_C f (by decide)
  apply le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr (quadraticEval_relation f))
  intro p hp
  have hrem := modByMonic_add_div p q
  have hev := congrArg (quadraticEval f) hrem
  change quadraticEval f p = 0 at hp
  rw [map_add, map_mul, show quadraticEval f q = 0 from quadraticEval_relation f,
    zero_mul, add_zero, hp] at hev
  have hdeg := degree_modByMonic_lt p hq
  have hqdeg : q.degree = 2 := by
    rw [degree_eq_natDegree hq.ne_zero]
    exact_mod_cast (natDegree_X_pow_sub_C (r := f) (n := 2))
  rw [hqdeg] at hdeg
  have hdeg' : (p %ₘ q).natDegree ≤ 1 := by
    by_cases hz : p %ₘ q = 0
    · simp [hz]
    rw [degree_eq_natDegree hz] at hdeg
    exact Nat.le_of_lt_succ (by exact_mod_cast hdeg)
  have he := eq_X_add_C_of_natDegree_le_one hdeg'
  rw [he, quadraticEval_linear] at hev
  have h0 := congrArg QuadraticAlgebra.re hev
  have h1 := congrArg QuadraticAlgebra.im hev
  change (p %ₘ q).coeff 0 = 0 at h0
  change (p %ₘ q).coeff 1 = 0 at h1
  have hz : p %ₘ q = 0 := by rw [he, h0, h1]; simp
  exact Ideal.mem_span_singleton.mpr (modByMonic_eq_zero_iff_dvd hq |>.mp hz)

theorem quadratic_square [CharP R 2] (z : Q f) :
    z ^ 2 = algebraMap R (Q f) (z.re ^ 2 + f * z.im ^ 2) := by
  apply QuadraticAlgebra.ext
  · simp [pow_two, QuadraticAlgebra.re_mul, mul_assoc]
  · have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
    simp only [pow_two, QuadraticAlgebra.im_mul, zero_mul, add_zero,
      QuadraticAlgebra.algebraMap_im]
    rw [mul_comm z.im z.re, ← two_mul, htwo, zero_mul]

def quadratic_shift [CharP R 2] (b : R) :
    Q f ≃+* Q (f - b ^ 2) where
  toFun z := ⟨z.re + b * z.im, z.im⟩
  invFun z := ⟨z.re - b * z.im, z.im⟩
  left_inv z := by apply QuadraticAlgebra.ext <;> simp
  right_inv z := by apply QuadraticAlgebra.ext <;> simp
  map_add' x y := by apply QuadraticAlgebra.ext <;> simp; ring
  map_mul' x y := by
    have hc (z : R) : z + z = 0 := by rw [← two_mul, show (2 : R) = 0 from CharP.cast_eq_zero R 2, zero_mul]
    apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero]
      ring
    · simp only [QuadraticAlgebra.im_mul, zero_mul, add_zero]
      linear_combination -(x.im * y.im) * hc b


def quadraticResidue (I : Ideal R) (hf : f ∈ I) : Q f →+* (R ⧸ I) where
  toFun z := Ideal.Quotient.mk I z.re
  map_zero' := by simp
  map_one' := map_one (Ideal.Quotient.mk I)
  map_add' x y := by simp
  map_mul' x y := by
    have hz : Ideal.Quotient.mk I f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hf
    simp [QuadraticAlgebra.re_mul, hz]

def quadraticPrime [CharP R 2] (b : R) (I : Ideal R) [I.IsPrime]
    (hf : f - b ^ 2 ∈ I) : PrimeSpectrum (Q f) :=
  ⟨RingHom.ker ((quadraticResidue (f - b ^ 2) I hf).comp
    (quadratic_shift f b).toRingHom), RingHom.ker_isPrime _⟩

theorem mem_quadraticPrime [CharP R 2] (b : R) (I : Ideal R) [I.IsPrime]
    (hf : f - b ^ 2 ∈ I) (z : Q f) :
    z ∈ (quadraticPrime f b I hf).asIdeal ↔ (quadratic_shift f b z).re ∈ I :=
  Ideal.Quotient.eq_zero_iff_mem

theorem comap_quadraticPrime [CharP R 2] (b : R) (I : Ideal R) [I.IsPrime]
    (hf : f - b ^ 2 ∈ I) :
    Ideal.comap (algebraMap R (Q f)) (quadraticPrime f b I hf).asIdeal = I := by
  ext r
  change algebraMap R (Q f) r ∈ (quadraticPrime f b I hf).asIdeal ↔ r ∈ I
  rw [mem_quadraticPrime]
  change r + b * 0 ∈ I ↔ r ∈ I
  simp

theorem primeSpectrum_quadratic_strictMono [CharP R 2] :
    StrictMono (PrimeSpectrum.comap (algebraMap R (Q f))) := by
  intro p q hpq
  have hn : ¬ q ≤ p := not_le_of_gt hpq
  have he : ¬ PrimeSpectrum.comap (algebraMap R (Q f)) q ≤
      PrimeSpectrum.comap (algebraMap R (Q f)) p := by
    intro h
    apply hn
    intro z hz
    have hz2 : z ^ 2 ∈ q.asIdeal := by
      rw [pow_two]
      exact q.asIdeal.mul_mem_left _ hz
    rw [quadratic_square f] at hz2
    have hz3 : algebraMap R (Q f) (z.re ^ 2 + f * z.im ^ 2) ∈ p.asIdeal := h hz2
    rw [← quadratic_square f, pow_two] at hz3
    exact (p.isPrime.mem_or_mem hz3).elim id id
  exact lt_of_le_of_ne (fun _ hz => hpq.le hz) (fun eq => he eq.ge)

theorem clear_principal_localization {A : Type*} [CommRing A] [IsDomain A]
    (P : Ideal A) [P.IsPrime]
    (h : (IsLocalRing.maximalIdeal (Localization.AtPrime P)).IsPrincipal) :
    ∃ y ∈ P, ∀ c ∈ P, ∃ d s : A, s ∉ P ∧ c * s = y * d := by
  let L := Localization.AtPrime P
  let e : A →+* L := algebraMap A L
  let m := IsLocalRing.maximalIdeal L
  have hM : Ideal.comap e m = P := IsLocalization.AtPrime.comap_maximalIdeal L P
  have hi : Function.Injective e := IsLocalization.injective (M := P.primeCompl) L (by
    intro s hs
    exact mem_nonZeroDivisors_iff_ne_zero.mpr fun hz => (show s ∉ P from hs) (hz ▸ P.zero_mem))
  letI : m.IsPrincipal := h
  obtain ⟨z, hz⟩ := Submodule.IsPrincipal.principal m
  obtain ⟨⟨y,t⟩, ht⟩ := IsLocalization.mk'_surjective P.primeCompl z
  change IsLocalization.mk' L y t = z at ht
  have hyt : z * e t = e y := ht ▸ IsLocalization.mk'_spec L y t
  have hzm : z ∈ m := by rw [hz]; exact Ideal.subset_span (Set.mem_singleton z)
  have hym : e y ∈ m := hyt ▸ m.mul_mem_right _ hzm
  refine ⟨y, hM ▸ hym, ?_⟩
  intro c hc
  have hcm : e c ∈ m := by
    change c ∈ Ideal.comap e m
    rwa [hM]
  rw [hz, Ideal.mem_span_singleton] at hcm
  obtain ⟨w, hw⟩ := hcm
  obtain ⟨⟨d,s⟩, hs⟩ := IsLocalization.mk'_surjective P.primeCompl w
  change IsLocalization.mk' L d s = w at hs
  have hds : w * e s = e d := hs ▸ IsLocalization.mk'_spec L d s
  refine ⟨d, (t : A) * s, fun hh => (show (t : A) ∉ P from t.property)
    ((‹P.IsPrime›.mem_or_mem hh).resolve_right s.property), hi ?_⟩
  simp only [map_mul]
  calc
    e c * (e t * e s) = (z * e t) * (w * e s) := by rw [hw]; ring
    _ = e y * e d := by rw [hyt, hds]

theorem quadratic_maximal_not_principal [CharP R 2] [IsDomain R]
    [IsDomain (Q f)] (a b k : R) (ha : a ≠ 0)
    [(Ideal.span ({a} : Set R)).IsPrime] (hfk : f - b ^ 2 = a ^ 2 * k)
    (hf : f - b ^ 2 ∈ Ideal.span ({a} : Set R)) :
    ¬ (IsLocalRing.maximalIdeal
      (Localization.AtPrime (quadraticPrime f b _ hf).asIdeal)).IsPrincipal := by
  let I := Ideal.span ({a} : Set R)
  let shift := quadratic_shift f b
  let P := quadraticPrime f b I hf
  let c : Q f := shift.symm ⟨a, 0⟩
  let w : Q f := shift.symm ⟨0, 1⟩
  have hc : c ∈ P.asIdeal := (mem_quadraticPrime f b I hf c).mpr (by
    change (shift (shift.symm ⟨a,0⟩)).re ∈ I
    rw [RingEquiv.apply_symm_apply]
    exact Ideal.subset_span (Set.mem_singleton _))
  have hw : w ∈ P.asIdeal := (mem_quadraticPrime f b I hf w).mpr (by
    change (shift (shift.symm ⟨0,1⟩)).re ∈ I
    rw [RingEquiv.apply_symm_apply]
    exact I.zero_mem)
  intro h
  obtain ⟨y, hy, principal⟩ := clear_principal_localization P.asIdeal h
  obtain ⟨d,s,hs,hds⟩ := principal c hc
  obtain ⟨e,t,ht,het⟩ := principal w hw
  have hs'₀ : (shift s).re ∉ I := fun h => hs ((mem_quadraticPrime f b I hf s).mpr h)
  have ht'₀ : (shift t).re ∉ I := fun h => ht ((mem_quadraticPrime f b I hf t).mpr h)
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp ((mem_quadraticPrime f b I hf y).mp hy)
  change (shift y).re = a * v at hv
  have hd := congrArg shift hds
  have he := congrArg shift het
  rw [map_mul, map_mul, show shift c = ⟨a,0⟩ from shift.apply_symm_apply _] at hd
  rw [map_mul, map_mul, show shift w = ⟨0,1⟩ from shift.apply_symm_apply _] at he
  have hreal := congrArg QuadraticAlgebra.re hd
  have him := congrArg QuadraticAlgebra.im hd
  have heIm := congrArg QuadraticAlgebra.im he
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, hv, hfk,
    zero_mul, mul_zero, one_mul, add_zero, zero_add] at hreal him heIm
  have hs' : (shift s).re = v * (shift d).re + a * k * (shift y).im * (shift d).im := by
    apply mul_left_cancel₀ ha
    rw [hreal]
    ring
  have haI : a ∈ I := Ideal.subset_span (Set.mem_singleton _)
  have hnD : (shift d).re ∉ I := by
    intro hD
    apply hs'₀
    rw [hs']
    apply I.add_mem (I.mul_mem_left _ hD)
    exact I.mul_mem_right _ (I.mul_mem_right _ (I.mul_mem_right _ haI))
  have hnY : (shift y).im ∉ I := by
    intro hY
    apply ht'₀
    rw [heIm]
    exact I.add_mem (I.mul_mem_right _ (I.mul_mem_right _ haI)) (I.mul_mem_right _ hY)
  have hprod : (shift y).im * (shift d).re ∈ I := by
    have h := I.sub_mem (I.mul_mem_right (shift s).im haI)
      (I.mul_mem_right (shift d).im (I.mul_mem_right v haI))
    rwa [him, add_sub_cancel_left] at h
  exact (‹I.IsPrime›.mem_or_mem hprod).elim hnY hnD

end Mo489156


namespace Mo489156

open Polynomial

variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]

noncomputable abbrev polynomialMaximal : Ideal R[X] :=
  RingHom.ker ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)).comp Polynomial.constantCoeff)

instance : (polynomialMaximal (R := R)).IsPrime := RingHom.ker_isPrime _

abbrev polynomialLocal := Localization.AtPrime (polynomialMaximal (R := R))

theorem polynomialMaximal_generators (a b : R)
    (hm : IsLocalRing.maximalIdeal R = Ideal.span ({a,b} : Set R)) :
    polynomialMaximal (R := R) = Ideal.span ({X, C a, C b} : Set R[X]) := by
  let I := Ideal.span ({X, C a, C b} : Set R[X])
  have ha : a ∈ IsLocalRing.maximalIdeal R := hm ▸ Ideal.subset_span (by simp)
  have hb : b ∈ IsLocalRing.maximalIdeal R := hm ▸ Ideal.subset_span (by simp)
  apply le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · intro p hp
    change Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) (p.coeff 0) = 0 at hp
    have hc : C (p.coeff 0) ∈ Ideal.map C (IsLocalRing.maximalIdeal R) :=
      Ideal.mem_map_of_mem C (Ideal.Quotient.eq_zero_iff_mem.mp hp)
    rw [hm, Ideal.map_span] at hc
    have hCI : Ideal.span (C '' ({a,b} : Set R)) ≤ I :=
      Ideal.span_le.mpr (by rintro _ ⟨r, hr, rfl⟩; rcases hr with h | h <;> subst r <;>
        exact Ideal.subset_span (by simp))
    have hX : p - C (p.coeff 0) ∈ I := by
      have hd : X ∣ p - C (p.coeff 0) := Polynomial.X_dvd_iff.mpr (by simp)
      exact (Ideal.span_singleton_le_iff_mem I).mpr (Ideal.subset_span (by simp [I]))
        (Ideal.mem_span_singleton.mpr hd)
    exact sub_add_cancel p (C (p.coeff 0)) ▸ I.add_mem hX (hCI hc)
  · intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;>
      change Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) (_ : R) = 0 <;>
      simp [Ideal.Quotient.eq_zero_iff_mem, ha, hb]

theorem quotient_mk_ker (I : Ideal R) : RingHom.ker (Ideal.Quotient.mk I) = I := by
  ext r
  exact Ideal.Quotient.eq_zero_iff_mem

theorem polynomial_prime_of_prime (I : Ideal R) [I.IsPrime] :
    (Ideal.map Polynomial.C I).IsPrime := by
  rw [← quotient_mk_ker I, ← Polynomial.ker_mapRingHom]
  exact RingHom.ker_isPrime _

theorem polynomial_mem_map_C (I : Ideal R) (p : R[X]) :
    p ∈ Ideal.map C I ↔ ∀ n : ℕ, p.coeff n ∈ I := by
  rw [← quotient_mk_ker I, ← Polynomial.ker_mapRingHom]
  change Polynomial.map (Ideal.Quotient.mk I) p = 0 ↔ _
  rw [Polynomial.ext_iff]
  simp [Ideal.Quotient.eq_zero_iff_mem]

theorem polynomialLocal_regular (a b : R) (ha : a ≠ 0)
    [(Ideal.span ({a} : Set R)).IsPrime]
    (hb : b ∉ Ideal.span ({a} : Set R))
    (hm : IsLocalRing.maximalIdeal R = Ideal.span ({a,b} : Set R)) :
    IsRegularLocalRing (polynomialLocal (R := R)) := by
  let S := polynomialLocal (R := R)
  let m := polynomialMaximal (R := R)
  let I := Ideal.span ({a} : Set R)
  let J := IsLocalRing.maximalIdeal R
  let p₀ : PrimeSpectrum R[X] := ⟨⊥, Ideal.isPrime_bot⟩
  let p₁ : PrimeSpectrum R[X] := ⟨Ideal.map C I, polynomial_prime_of_prime I⟩
  let p₂ : PrimeSpectrum R[X] := ⟨Ideal.map C J, polynomial_prime_of_prime J⟩
  let p₃ : PrimeSpectrum R[X] := ⟨m, inferInstance⟩
  have h01 : p₀ < p₁ := by
    apply lt_of_le_of_ne (show (⊥ : Ideal R[X]) ≤ _ from bot_le)
    intro he
    have hh : C a ∈ p₁.asIdeal := Ideal.mem_map_of_mem C (Ideal.subset_span (Set.mem_singleton a))
    rw [← he] at hh
    exact ha (Polynomial.C_injective (show C a = C 0 from by simpa [p₀] using hh))
  have h12 : p₁ < p₂ := by
    have hle : I ≤ J := by
      rw [show J = Ideal.span ({a,b} : Set R) from hm]
      exact Ideal.span_mono (by simp)
    refine lt_of_le_of_ne (Ideal.map_mono hle) ?_
    intro he
    have hbJ : b ∈ J := by change b ∈ IsLocalRing.maximalIdeal R; rw [hm]; exact Ideal.subset_span (by simp)
    have hh : C b ∈ p₂.asIdeal := Ideal.mem_map_of_mem C hbJ
    rw [← he] at hh
    apply hb
    simpa using (polynomial_mem_map_C I (C b)).mp hh 0
  have h23 : p₂ < p₃ := by
    have hle : p₂ ≤ p₃ := by
      intro q hq
      have h := (polynomial_mem_map_C J q).mp hq 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr h
    refine lt_of_le_of_ne hle ?_
    intro he
    have hx : (X : R[X]) ∈ p₃.asIdeal := by
      change Ideal.Quotient.mk J ((X : R[X]).coeff 0) = 0
      simp
    rw [← he] at hx
    have hh := (polynomial_mem_map_C J X).mp hx 1
    exact (Ideal.IsMaximal.ne_top (IsLocalRing.maximalIdeal.isMaximal R)) (Ideal.eq_top_of_isUnit_mem J
      (by simpa using hh) isUnit_one)
  have hdim : (3 : WithBot ℕ∞) ≤ ringKrullDim S := by
    change _ ≤ Order.krullDim (PrimeSpectrum S)
    rw [Order.krullDim_eq_of_orderIso (IsLocalization.AtPrime.primeSpectrumOrderIso S m)]
    let c₀ : Set.Iic p₃ := ⟨p₀, h01.le.trans (h12.le.trans h23.le)⟩
    let c₁ : Set.Iic p₃ := ⟨p₁, h12.le.trans h23.le⟩
    let c₂ : Set.Iic p₃ := ⟨p₂, h23.le⟩
    let c₃ : Set.Iic p₃ := ⟨p₃, show p₃ ≤ p₃ from le_rfl⟩
    let c : LTSeries (Set.Iic p₃) :=
      ⟨3, ![c₀,c₁,c₂,c₃], by
        intro i
        fin_cases i
        · exact h01
        · exact h12
        · exact h23⟩
    exact le_iSup_of_le c (by rfl)
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le S
  apply le_trans _ hdim
  have hgen : IsLocalRing.maximalIdeal S =
      Ideal.span ({algebraMap R[X] S X, algebraMap R[X] S (C a), algebraMap R[X] S (C b)} : Set S) := by
    let j : R[X] →+* S := algebraMap R[X] S
    calc
      IsLocalRing.maximalIdeal S = Ideal.map j m :=
        (IsLocalization.AtPrime.map_eq_maximalIdeal m S).symm
      _ = Ideal.map j (Ideal.span ({X, C a, C b} : Set R[X])) :=
        congrArg (Ideal.map j) (polynomialMaximal_generators a b hm)
      _ = _ := by
        rw [Ideal.map_span]
        congr 1
        ext z
        constructor
        · rintro ⟨p, hp, rfl⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
          rcases hp with rfl | rfl | rfl <;> simp [j]
        · intro hz
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl
          · exact ⟨X, by simp, rfl⟩
          · exact ⟨C a, by simp, rfl⟩
          · exact ⟨C b, by simp, rfl⟩
  rw [hgen]
  have hcard := Submodule.spanFinrank_span_le_encard (R := S)
    ({algebraMap R[X] S X, algebraMap R[X] S (C a), algebraMap R[X] S (C b)} : Set S)
  have h3 : ({algebraMap R[X] S X, algebraMap R[X] S (C a), algebraMap R[X] S (C b)} : Set S).encard ≤ 3 := by
    refine le_trans (Set.encard_insert_le _ _) ?_
    refine le_trans (add_le_add (Set.encard_insert_le _ _) (le_refl 1)) ?_
    rw [Set.encard_singleton]
    norm_num
  change (↑(↑(Submodule.spanFinrank (R := S) (M := S) _) : ℕ∞) : WithBot ℕ∞) ≤ (↑(3 : ℕ∞) : WithBot ℕ∞)
  exact WithBot.coe_le_coe.mpr (hcard.trans h3)

end Mo489156


namespace Mo489156

open Polynomial

variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
variable [CharP R 2] (f : R)

theorem quadEval_modMax (hf : f ∈ IsLocalRing.maximalIdeal R) :
    (quadraticResidue f (IsLocalRing.maximalIdeal R) hf).comp (quadraticEval f) =
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)).comp Polynomial.constantCoeff := by
  apply Polynomial.ringHom_ext
  · intro r
    simp [quadraticResidue, Polynomial.constantCoeff]
  · simp [quadraticResidue, QuadraticAlgebra.omega, Polynomial.constantCoeff]

theorem eval_unit_of_not_mem_polyMax (hf : f ∈ IsLocalRing.maximalIdeal R)
    (p : R[X]) (hp : p ∉ polynomialMaximal (R := R)) : IsUnit (quadraticEval f p) := by
  let m := IsLocalRing.maximalIdeal R
  let z := quadraticEval f p
  have hre : z.re ∉ m := by
    intro hr
    apply hp
    change Ideal.Quotient.mk m (p.coeff 0) = 0
    have := DFunLike.congr_fun (quadEval_modMax f hf) p
    change Ideal.Quotient.mk m z.re = Ideal.Quotient.mk m (p.coeff 0) at this
    exact this ▸ Ideal.Quotient.eq_zero_iff_mem.mpr hr
  have hu : IsUnit (z.re ^ 2 + f * z.im ^ 2) := by
    by_contra hnu
    have hmem : z.re ^ 2 + f * z.im ^ 2 ∈ m :=
      (IsLocalRing.mem_maximalIdeal _).mpr hnu
    have hs := m.sub_mem hmem (m.mul_mem_right (z.im ^ 2) hf)
    rw [add_sub_cancel_right] at hs
    have hm : m.IsPrime := (IsLocalRing.maximalIdeal.isMaximal R).isPrime
    exact hre (hm.mem_of_pow_mem 2 hs)
  have hz : IsUnit (z ^ 2) := by rw [quadratic_square]; exact hu.map (algebraMap R (Q f))
  exact isUnit_of_dvd_unit ⟨z, pow_two z⟩ hz

noncomputable def localizedQuadraticEval (hf : f ∈ IsLocalRing.maximalIdeal R) :
    polynomialLocal (R := R) →+* Q f :=
  IsLocalization.lift (M := (polynomialMaximal (R := R)).primeCompl)
    (g := quadraticEval f) (fun p => eval_unit_of_not_mem_polyMax f hf p p.property)

theorem localizedQuadraticEval_apply (hf : f ∈ IsLocalRing.maximalIdeal R) (p : R[X]) :
    localizedQuadraticEval f hf (algebraMap R[X] (polynomialLocal (R := R)) p) =
      quadraticEval f p := IsLocalization.lift_eq _ p

theorem localizedQuadraticEval_surj (hf : f ∈ IsLocalRing.maximalIdeal R) :
    Function.Surjective (localizedQuadraticEval f hf) := by
  intro z
  obtain ⟨p,hp⟩ := quadraticEval_surjective f z
  exact ⟨algebraMap R[X] (polynomialLocal (R := R)) p,
    (localizedQuadraticEval_apply f hf p).trans hp⟩

noncomputable def localRelation : polynomialLocal (R := R) :=
  algebraMap R[X] (polynomialLocal (R := R)) (X ^ 2 - C f)

theorem localRelation_ker (hf : f ∈ IsLocalRing.maximalIdeal R) :
    RingHom.ker (localizedQuadraticEval f hf) = Ideal.span ({localRelation f} : Set _) := by
  let S := polynomialLocal (R := R)
  let e : R[X] →+* S := algebraMap R[X] S
  let I := Ideal.span ({localRelation f} : Set S)
  apply le_antisymm ?_ (Ideal.span_singleton_le_iff_mem _ |>.mpr ?_)
  · intro z hz
    obtain ⟨⟨p,q⟩, h⟩ := IsLocalization.mk'_surjective (polynomialMaximal (R := R)).primeCompl z
    change IsLocalization.mk' S p q = z at h
    have hs : z * e q = e p := h ▸ IsLocalization.mk'_spec S p q
    have hh := congrArg (localizedQuadraticEval f hf) hs
    change localizedQuadraticEval f hf z = 0 at hz
    rw [map_mul, hz, zero_mul, localizedQuadraticEval_apply f hf] at hh
    have hp : p ∈ RingHom.ker (quadraticEval f) := hh.symm
    rw [quadraticEval_ker] at hp
    have hp' : localRelation f ∣ e p := map_dvd e (Ideal.mem_span_singleton.mp hp)
    have hmem : z * e q ∈ I := by rw [hs]; exact Ideal.mem_span_singleton.mpr hp'
    obtain ⟨u, hu⟩ := IsLocalization.map_units S q
    have : z * e q * (↑u⁻¹ : S) ∈ I := I.mul_mem_right _ hmem
    rwa [← hu, mul_assoc, Units.mul_inv, mul_one] at this
  · change localizedQuadraticEval f hf (e (X ^ 2 - C f)) = 0
    rw [localizedQuadraticEval_apply f hf, quadraticEval_relation]

noncomputable def localRelationQuotientEquiv (hf : f ∈ IsLocalRing.maximalIdeal R) :
    polynomialLocal (R := R) ⧸ Ideal.span ({localRelation f} : Set _) ≃+* Q f :=
  (Ideal.quotEquivOfEq (localRelation_ker f hf).symm).trans
    (RingHom.quotientKerEquivOfSurjective (localizedQuadraticEval_surj f hf))

end Mo489156


namespace Mo489156

theorem prime_under_principal {R : Type*} [CommRing R] [IsDomain R] [WfDvdMonoid R]
    (a : R) (ha : Prime a) (I : Ideal R) (hI : I.IsPrime)
    (h : I ≤ Ideal.span ({a} : Set R)) :
    I = ⊥ ∨ I = Ideal.span ({a} : Set R) := by
  by_cases hb : I = ⊥
  · exact Or.inl hb
  right
  apply le_antisymm h
  apply (Ideal.span_singleton_le_iff_mem I).mpr
  obtain ⟨r, hr, h0⟩ : ∃ r ∈ I, r ≠ 0 := by
    by_contra! h
    apply hb
    exact le_antisymm (fun r hr => (Ideal.mem_bot).mpr (h r hr)) bot_le
  have hex : ∃ x ∈ I, Irreducible x := by
    revert hr h0
    induction r using WfDvdMonoid.induction_on_irreducible with
    | zero => simp
    | unit r hu =>
      intro hr _
      exact False.elim (hI.ne_top (Ideal.eq_top_of_isUnit_mem I hr hu))
    | mul r i hr hi ih =>
      intro hmem _
      exact (hI.mem_or_mem hmem).elim (fun hi' => ⟨i, hi', hi⟩) (fun hr' => ih hr' hr)
  obtain ⟨u, hu, hi⟩ := hex
  have hd : a ∣ u := Ideal.mem_span_singleton.mp (h hu)
  have he : Ideal.span ({a} : Set R) = Ideal.span ({u} : Set R) :=
    Ideal.span_singleton_eq_span_singleton.mpr (ha.irreducible.associated_of_dvd hi hd)
  rw [← Ideal.span_singleton_le_iff_mem, he, Ideal.span_singleton_le_iff_mem]
  exact hu

theorem dimension_le_one_of_pair {α : Type*} [PartialOrder α] (u v : α)
    (h : ∀ x : α, x = u ∨ x = v) : Order.krullDim α ≤ 1 := by
  apply iSup_le
  intro p
  have hp : p.length ≤ 1 := by
    by_contra! hn
    have h01 : p ⟨0, by omega⟩ < p ⟨1, by omega⟩ := p.step ⟨0, by omega⟩
    have h12 : p ⟨1, by omega⟩ < p ⟨2, by omega⟩ := p.step ⟨1, by omega⟩
    rcases h (p ⟨0, by omega⟩) with ha | ha <;>
      rcases h (p ⟨1, by omega⟩) with hb | hb <;>
      rcases h (p ⟨2, by omega⟩) with hc | hc <;>
      rw [ha, hb] at h01 <;> rw [hb, hc] at h12 <;>
      first | exact (lt_irrefl _ h01) | exact (lt_irrefl _ h12) | exact (lt_asymm h01 h12)
  exact_mod_cast hp

theorem quadratic_local_dim_le_one {R : Type*} [CommRing R] [IsDomain R] [WfDvdMonoid R]
    [CharP R 2] (f : R) [IsDomain (Q f)] (a : R) (ha : Prime a)
    (P : PrimeSpectrum (Q f))
    (hP : Ideal.comap (algebraMap R (Q f)) P.asIdeal = Ideal.span ({a} : Set R)) :
    ringKrullDim (Localization.AtPrime P.asIdeal) ≤ 1 := by
  let L := Localization.AtPrime P.asIdeal
  let e := PrimeSpectrum.comap (algebraMap R (Q f))
  have he : StrictMono e := primeSpectrum_quadratic_strictMono f
  have hreflect {p q : PrimeSpectrum (Q f)} (h : e p ≤ e q) : p ≤ q := by
    intro z hz
    have hz2 : z ^ 2 ∈ p.asIdeal := by rw [pow_two]; exact p.asIdeal.mul_mem_left _ hz
    rw [quadratic_square f] at hz2
    have hz3 : algebraMap R (Q f) (z.re ^ 2 + f * z.im ^ 2) ∈ q.asIdeal := h hz2
    rw [← quadratic_square f] at hz3
    exact q.isPrime.mem_of_pow_mem 2 hz3
  have hinj : Function.Injective e := fun _ _ h => le_antisymm (hreflect h.le) (hreflect h.ge)
  change Order.krullDim (PrimeSpectrum L) ≤ 1
  rw [Order.krullDim_eq_of_orderIso (IsLocalization.AtPrime.primeSpectrumOrderIso L P.asIdeal)]
  let bot : Set.Iic P := ⟨⟨⊥, Ideal.isPrime_bot⟩, bot_le (α := Ideal (Q f))⟩
  let top : Set.Iic P := ⟨P, show P ≤ P from le_rfl⟩
  apply dimension_le_one_of_pair bot top
  intro p
  have hp : (e p.val).asIdeal ≤ Ideal.span ({a} : Set R) := hP ▸ (he.monotone p.property)
  rcases prime_under_principal a ha (e p.val).asIdeal (e p.val).isPrime hp with hb | hp'
  · left
    apply Subtype.ext
    apply hinj
    apply PrimeSpectrum.ext
    have hInj : Function.Injective (algebraMap R (Q f)) := by
      intro r s hs
      simpa using congrArg QuadraticAlgebra.re hs
    exact hb.trans (Ideal.comap_bot_of_injective _ hInj).symm
  · right
    apply Subtype.ext
    apply hinj
    exact PrimeSpectrum.ext (hp'.trans hP.symm)

theorem regular_local_dim_le_one_principal {R : Type*} [CommRing R]
    [IsDomain R] [IsRegularLocalRing R] (h : ringKrullDim R ≤ 1)
    (hm : IsLocalRing.maximalIdeal R ≠ ⊥) : (IsLocalRing.maximalIdeal R).IsPrincipal := by
  have hdim : (1 : WithBot ℕ∞) ≤ ringKrullDim R := by
    let m : PrimeSpectrum R := ⟨IsLocalRing.maximalIdeal R, inferInstance⟩
    let p : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
    have hpm : p < m := lt_of_le_of_ne (show (⊥ : Ideal R) ≤ _ from bot_le)
      (fun h => hm (congrArg PrimeSpectrum.asIdeal h).symm)
    let c : LTSeries (PrimeSpectrum R) := ⟨1, ![p,m], by
      intro i
      fin_cases i
      exact hpm⟩
    exact le_iSup_of_le c (by rfl)
  have hdim := le_antisymm h hdim
  have hf := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
  rw [hdim] at hf
  have he : (IsLocalRing.maximalIdeal R).spanFinrank = 1 := by exact_mod_cast hf
  exact ((Submodule.spanFinrank_eq_one_iff _).mp he).1

end Mo489156


theorem mo489156_local_equiv {R A : Type*} [CommRing R] [CommRing A] (e : R ≃+* A)
    (p : PrimeSpectrum A) :
    Nonempty (Localization.AtPrime p.asIdeal ≃+*
      Localization.AtPrime (PrimeSpectrum.comap (e : R →+* A) p).asIdeal) := by
  let q := PrimeSpectrum.comap (e : R →+* A) p
  apply Nonempty.intro
  apply IsLocalization.ringEquivOfRingEquiv (M := p.asIdeal.primeCompl) _
    (T := q.asIdeal.primeCompl) _ e.symm
  ext a
  change a ∈ p.asIdeal.primeCompl.map e.symm.toMonoidHom ↔ a ∈ q.asIdeal.primeCompl
  rw [Submonoid.mem_map]
  constructor
  · rintro ⟨b, hb, rfl⟩
    change e (e.symm b) ∉ p.asIdeal
    rwa [RingEquiv.apply_symm_apply]
  · intro h
    exact ⟨e a, h, e.symm_apply_apply a⟩

theorem mo489156_model_of_equiv {S A : Type*} [CommRing S] [IsRegularLocalRing S]
    [CommRing A] [IsDomain A] (x : S) (hx : x ≠ 0) (hxm : x ∈ IsLocalRing.maximalIdeal S ^ 2)
    (e : (S ⧸ Ideal.span ({x} : Set S)) ≃+* A)
    (P : ℕ → PrimeSpectrum A)
    (hP : ∀ n, ¬ IsRegularLocalRing (Localization.AtPrime (P n).asIdeal))
    (hd : ∀ b : A, (∀ n, b ∈ (P n).asIdeal) → b = 0) :
    mo489156_model S := by
  refine ⟨x, hx, hxm, Function.Injective.isDomain e e.injective,
    fun n => PrimeSpectrum.comap (e : _ →+* _) (P n), ?_, ?_⟩
  · intro n h
    obtain ⟨eqv⟩ := mo489156_local_equiv e (P n)
    exact hP n (IsRegularLocalRing.of_ringEquiv eqv.symm)
  · intro z hz
    exact e.injective (by simpa using hd (e z) hz)


namespace Mo489156

open Polynomial

variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
variable [WfDvdMonoid R] [CharP R 2]

theorem model_from_quadratic (u v : R) (hu : u ≠ 0)
    [(Ideal.span ({u} : Set R)).IsPrime] (hv : v ∉ Ideal.span ({u} : Set R))
    (hm : IsLocalRing.maximalIdeal R = Ideal.span ({u,v} : Set R))
    (f : R) (hfM : f ∈ IsLocalRing.maximalIdeal R)
    (hfM2 : f ∈ IsLocalRing.maximalIdeal R ^ 2)
    [IsDomain (Q f)] (a b k : ℕ → R) (ha : ∀ i, Prime (a i))
    (hai : ∀ i j, Associated (a i) (a j) → i = j)
    (hk : ∀ i, f - (b i) ^ 2 = (a i) ^ 2 * k i) :
    ∃ (j : IsRegularLocalRing (polynomialLocal (R := R))),
      letI := j
      mo489156_model (polynomialLocal (R := R)) := by
  let S := polynomialLocal (R := R)
  let m := polynomialMaximal (R := R)
  let mR := IsLocalRing.maximalIdeal R
  let e : R[X] →+* S := algebraMap R[X] S
  letI : IsRegularLocalRing S := polynomialLocal_regular u v hu hv hm
  refine ⟨inferInstance, ?_⟩
  have hex : localRelation f ≠ 0 := by
    have he : Function.Injective e := IsLocalization.injective (M := m.primeCompl) S (by
      intro q hq
      apply mem_nonZeroDivisors_iff_ne_zero.mpr
      intro hz
      exact (Ideal.mem_primeCompl_iff.mp hq) (hz ▸ m.zero_mem))
    exact fun hz => (monic_X_pow_sub_C f (by decide : 2 ≠ 0)).ne_zero (he (hz.trans (map_zero e).symm))
  have hmap : Ideal.map (Polynomial.C : R →+* R[X]) mR ≤ m := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    change Ideal.Quotient.mk mR ((Polynomial.C r).coeff 0) = 0
    simpa [Ideal.Quotient.eq_zero_iff_mem] using hr
  have hf' : Polynomial.C f ∈ m ^ 2 := by
    have hh := Ideal.mem_map_of_mem (Polynomial.C : R →+* R[X]) hfM2
    rw [Ideal.map_pow] at hh
    exact (by rw [pow_two, pow_two]; exact Ideal.mul_mono hmap hmap :
      Ideal.map (Polynomial.C : R →+* R[X]) mR ^ 2 ≤ m ^ 2) hh
  have hx' : (Polynomial.X : R[X]) ∈ m := by
    change Ideal.Quotient.mk mR (Polynomial.coeff Polynomial.X 0) = 0
    simp
  have hpow : (Polynomial.X : R[X]) ^ 2 ∈ m ^ 2 := by
    rw [pow_two, pow_two]
    exact Ideal.mul_mem_mul hx' hx'
  have hxl : localRelation f ∈ IsLocalRing.maximalIdeal S ^ 2 := by
    have hh := Ideal.mem_map_of_mem e ((m ^ 2).sub_mem hpow hf')
    rw [Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal m S] at hh
    exact hh
  have heP (i : ℕ) : (Ideal.span ({a i} : Set R)).IsPrime :=
    (Ideal.span_singleton_prime (ha i).ne_zero).mpr (ha i)
  have heF (i : ℕ) : f - (b i)^2 ∈ Ideal.span ({a i} : Set R) := by
    rw [hk, pow_two, Ideal.mem_span_singleton]
    exact ⟨a i * k i, mul_assoc _ _ _⟩
  let P (i : ℕ) : PrimeSpectrum (Q f) :=
    @quadraticPrime R _ f _ (b i) _ (heP i) (heF i)
  have hP (i : ℕ) :
      Ideal.comap (algebraMap R (Q f)) (P i).asIdeal = Ideal.span ({a i} : Set R) :=
    @comap_quadraticPrime R _ f _ (b i) _ (heP i) (heF i)
  have hsing (i : ℕ) : ¬ IsRegularLocalRing (Localization.AtPrime (P i).asIdeal) := by
    let L := Localization.AtPrime (P i).asIdeal
    have hm' : IsLocalRing.maximalIdeal L ≠ ⊥ := by
      intro hbot
      have hh := IsLocalization.AtPrime.comap_maximalIdeal L (P i).asIdeal
      change Ideal.comap (algebraMap (Q f) L) (IsLocalRing.maximalIdeal L) = (P i).asIdeal at hh
      rw [hbot, Ideal.comap_bot_of_injective _ (IsLocalization.injective
        (M := (P i).asIdeal.primeCompl) L (by
          intro r hr
          exact mem_nonZeroDivisors_iff_ne_zero.mpr
            (fun hz => (Ideal.mem_primeCompl_iff.mp hr) (hz ▸ (P i).asIdeal.zero_mem))))] at hh
      have hqa : (algebraMap R (Q f)) (a i) ∈ (P i).asIdeal := by
        change a i ∈ Ideal.comap (algebraMap R (Q f)) (P i).asIdeal
        rw [hP]
        exact Ideal.subset_span (Set.mem_singleton _)
      rw [← hh] at hqa
      exact (ha i).ne_zero (by simpa using congrArg QuadraticAlgebra.re (Ideal.mem_bot.mp hqa))
    intro hi
    letI : IsRegularLocalRing L := hi
    have hprincipal := regular_local_dim_le_one_principal
      (quadratic_local_dim_le_one f (a i) (ha i) (P i) (hP i)) hm'
    exact @quadratic_maximal_not_principal R _ f _ _ _ (a i) (b i) (k i)
      (ha i).ne_zero (heP i) (hk i) (heF i) hprincipal
  apply mo489156_model_of_equiv (localRelation f) hex hxl (localRelationQuotientEquiv f hfM) P hsing
  exact mo489156_density_via_squares (algebraMap R (Q f))
    (fun z => ⟨_, (quadratic_square f z).symm⟩) a ha hai P hP

end Mo489156


namespace Mo489156

open MvPowerSeries

universe u

noncomputable abbrev countableCoefficientRing := R₂ fieldStage.{u} fieldStage_mono.{u}

abbrev fullSeries := MvPowerSeries Bool CK.{u}

noncomputable def counterexampleLine (i : ℕ) : countableCoefficientRing.{u} :=
  ⟨seriesLine (generator.{u} i ^ 2), 0,
    (mem_seriesStage _ _).mp
      (by
        apply (seriesStage (fieldStage.{u} 0)).sub_mem (X_mem_seriesStage _ _)
        exact (seriesStage _).mul_mem
          (C_mem_seriesStage _ _ (square_mem_fieldStage 0 (generator.{u} i))) (X_mem_seriesStage _ _))⟩

theorem counterexampleLine_nonzero (i : ℕ) : counterexampleLine.{u} i ≠ 0 := by
  intro hi
  have hh : seriesLine (generator.{u} i ^ 2) = 0 := congrArg Subtype.val hi
  have hh' := congrArg (shear (generator.{u} i ^ 2)) hh
  rw [map_zero, shear_seriesLine, add_sub_cancel_right] at hh'
  exact axisVar_ne_zero fieldStage.{u} fieldStage_mono.{u} true (Subtype.ext hh')

theorem counterexampleLine_prime (i : ℕ) : Prime (counterexampleLine.{u} i) := by
  let a := counterexampleLine.{u} i
  apply (Ideal.span_singleton_prime (counterexampleLine_nonzero i)).mp
  rw [← span_singleton_comap_coeffRing fieldStage.{u} fieldStage_mono.{u} _ (counterexampleLine_nonzero i)]
  haveI : (Ideal.span ({(counterexampleLine.{u} i : fullSeries.{u})} : Set fullSeries.{u})).IsPrime :=
    seriesLine_prime _
  exact Ideal.IsPrime.comap (countableCoefficientRing.{u}).subtype

theorem generator_injective : Function.Injective (generator.{u}) := by
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (generator_not_mem_fieldStage j (h ▸ generator_mem_fieldStage hij))
  · exact hij
  · exact False.elim (generator_not_mem_fieldStage i (h.symm ▸ generator_mem_fieldStage hij))

theorem counterexampleLine_distinct (i j : ℕ)
    (h : Associated (counterexampleLine.{u} i) (counterexampleLine.{u} j)) : i = j := by
  have hdiv := map_dvd ((countableCoefficientRing.{u}).subtype) h.dvd
  have heq : generator.{u} i ^ 2 = generator.{u} j ^ 2 := seriesLine_dvd_eq hdiv
  have hh : (generator.{u} i - generator.{u} j) ^ 2 = 0 := by
    change frobenius CK.{u} 2 (generator.{u} i - generator.{u} j) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr heq
  have h0 := mul_eq_zero.mp (by simpa only [pow_two] using hh)
  exact generator_injective (sub_eq_zero.mp (h0.elim id id))

noncomputable def counterexampleTail (n : ℕ) : fullSeries.{u} :=
  limitLineSeries (fun i => generator.{u} i ^ 2) generator.{u} n

noncomputable def counterexampleX : countableCoefficientRing.{u} :=
  axisVar fieldStage.{u} fieldStage_mono.{u} false

theorem counterexampleTail_not_mem : counterexampleTail.{u} 0 ∉ countableCoefficientRing.{u} :=
  limitLineSeries_not_mem fieldStage.{u} fieldStage_mono.{u} _ _
    (fun n i => square_mem_fieldStage n (generator.{u} i))
    (fun _ _ h => generator_mem_fieldStage h) generator_not_mem_fieldStage

noncomputable def squareInCoefficientRing (z : fullSeries.{u}) : countableCoefficientRing.{u} :=
  ⟨z ^ 2, 0, (mem_seriesStage _ _).mp (squared_series_in_stage _ (square_mem_fieldStage 0) z)⟩

noncomputable def counterexampleF : countableCoefficientRing.{u} :=
  counterexampleX.{u} ^ 2 * squareInCoefficientRing (counterexampleTail.{u} 0)

noncomputable def counterexampleTruncation (n : ℕ) : countableCoefficientRing.{u} :=
  ⟨∑ i ∈ Finset.range (n + 1), lineTerm (fun j => generator.{u} j ^ 2) generator.{u} 0 i,
    n + 1, (mem_seriesStage _ _).mp (by
      apply (seriesStage (fieldStage.{u} (n + 1))).sum_mem
      intro i hi
      have hh := Finset.mem_range.mp hi
      exact (seriesStage _).mul_mem
        (C_mem_seriesStage _ _ (by simpa using generator_mem_fieldStage hh))
        (lineProduct_mem_seriesStage _ _ (fun j => square_mem_fieldStage (n + 1) (generator.{u} j)) _ _))⟩

theorem counterexampleTail_division (n : ℕ) :
    counterexampleTail.{u} 0 - (counterexampleTruncation.{u} n : fullSeries.{u}) =
      (counterexampleLine.{u} n : fullSeries.{u}) *
        (lineProduct (fun i => generator.{u} i ^ 2) 0 n * counterexampleTail.{u} (n+1)) := by
  have h := limitLineSeries_split (fun i => generator.{u} i ^ 2) generator.{u} (n + 1)
  change counterexampleTail.{u} 0 = (counterexampleTruncation.{u} n : fullSeries.{u}) +
    lineProduct (fun i => generator.{u} i ^ 2) 0 (n + 1) * counterexampleTail.{u} (n + 1) at h
  have hp : lineProduct (fun i => generator.{u} i ^ 2) 0 (n + 1) =
      lineProduct (fun i => generator.{u} i ^ 2) 0 n * seriesLine (generator.{u} n ^ 2) := by
    simp only [lineProduct, Finset.prod_range_succ, zero_add]
  rw [h, add_sub_cancel_left, hp]
  change (lineProduct (fun i => generator.{u} i ^ 2) 0 n *
    seriesLine (generator.{u} n ^ 2)) * counterexampleTail.{u} (n+1) =
    seriesLine (generator.{u} n ^ 2) *
      (lineProduct (fun i => generator.{u} i ^ 2) 0 n * counterexampleTail.{u} (n+1))
  ac_rfl

theorem counterexample_quadratic_domain : IsDomain (Q counterexampleF.{u}) := by
  let R := countableCoefficientRing.{u}
  let x := counterexampleX.{u}
  let B := fullSeries.{u}
  let g : B := (x : B) * counterexampleTail.{u} 0
  haveI : IsDomain B := ⟨⟩
  have hg : g ^ 2 = R.subtype counterexampleF.{u} := by
    change ((x : B) * counterexampleTail.{u} 0) ^ 2 = (x : B) ^ 2 * counterexampleTail.{u} 0 ^ 2
    exact mul_pow _ _ _
  have hx : x ≠ 0 := axisVar_ne_zero _ _ _
  have hf (a b : R) (hb : b ≠ 0) : g * R.subtype b ≠ R.subtype a := by
    intro he
    apply counterexampleTail_not_mem
    apply coefficientRing_fraction_closed fieldStage.{u} fieldStage_mono.{u} a (x*b) (mul_ne_zero hx hb)
    change counterexampleTail.{u} 0 * ((x : B) * (b : B)) = (a : B)
    calc
      _ = g * R.subtype b := by
        change counterexampleTail.{u} 0 * ((x : B) * (b : B)) =
          ((x : B) * counterexampleTail.{u} 0) * (b : B)
        ac_rfl
      _ = (a : B) := he
  exact Function.Injective.isDomain (quadraticEmbedding counterexampleF.{u} R.subtype g hg)
    (quadraticEmbedding_injective counterexampleF.{u} R.subtype R.subtype_injective g hg hf)

set_option maxHeartbeats 600000 in
theorem counterexampleF_division (n : ℕ) :
    ∃ k : countableCoefficientRing.{u},
      counterexampleF.{u} - (counterexampleX.{u} * counterexampleTruncation.{u} n) ^ 2 =
        (counterexampleLine.{u} n) ^ 2 * k := by
  let z := lineProduct (fun i => generator.{u} i ^ 2) 0 n * counterexampleTail.{u} (n+1)
  refine ⟨counterexampleX.{u} ^ 2 * squareInCoefficientRing z, ?_⟩
  apply Subtype.ext
  letI : CharP fullSeries.{u} 2 := powerSeries_charP
  change (X false : fullSeries.{u}) ^ 2 * counterexampleTail.{u} 0 ^ 2 -
      (X false * (counterexampleTruncation.{u} n : fullSeries.{u})) ^ 2 =
    (seriesLine (generator.{u} n ^ 2)) ^ 2 * (X false ^ 2 * z ^ 2)
  rw [mul_pow, ← mul_sub]
  have hs : counterexampleTail.{u} 0 ^ 2 - (counterexampleTruncation.{u} n : fullSeries.{u}) ^ 2 =
      (counterexampleTail.{u} 0 - (counterexampleTruncation.{u} n : fullSeries.{u})) ^ 2 :=
    ((frobenius fullSeries.{u} 2).map_sub _ _).symm
  rw [hs, counterexampleTail_division, mul_pow]
  change (X false : fullSeries.{u}) ^ 2 * ((seriesLine (generator.{u} n ^ 2)) ^ 2 * z ^ 2) =
    (seriesLine (generator.{u} n ^ 2)) ^ 2 * (X false ^ 2 * z ^ 2)
  exact mul_left_comm (X false ^ 2) (seriesLine (generator.{u} n ^ 2) ^ 2) (z ^ 2)

end Mo489156


namespace Mo489156

open MvPowerSeries

universe u

theorem concrete_model :
    let R := countableCoefficientRing.{u}
    letI : IsLocalRing R := coefficientRing_isLocal _ _
    letI : IsNoetherianRing R := coefficientRing_noetherian _ _
    ∃ (j : IsRegularLocalRing (polynomialLocal (R := R))),
      letI := j
      mo489156_model (polynomialLocal (R := R)) := by
  let R := countableCoefficientRing.{u}
  letI : IsLocalRing R := coefficientRing_isLocal _ _
  letI : IsNoetherianRing R := coefficientRing_noetherian _ _
  letI : CharP fullSeries.{u} 2 := powerSeries_charP
  letI : CharP R 2 := by
    constructor
    intro n
    rw [← R.subtype_injective.eq_iff, map_natCast, map_zero, CharP.cast_eq_zero_iff]
  let a := counterexampleX.{u}
  let b := axisVar fieldStage.{u} fieldStage_mono.{u} true
  let f := counterexampleF.{u}
  let m := IsLocalRing.maximalIdeal R
  letI : (Ideal.span ({a} : Set R)).IsPrime := axisVar_prime _ _ _
  letI : IsDomain (Q f) := counterexample_quadratic_domain
  letI : WfDvdMonoid R := inferInstance
  have haM : a ∈ m := by
    change a ∈ IsLocalRing.maximalIdeal R
    rw [coefficientRing_maximalIdeal]
    exact Ideal.subset_span (by simp [a, counterexampleX])
  have hfM : f ∈ m := by
    change a ^ 2 * squareInCoefficientRing (counterexampleTail.{u} 0) ∈ m
    rw [pow_two]
    exact m.mul_mem_right _ (m.mul_mem_right a haM)
  have hfM2 : f ∈ m ^ 2 := by
    change a ^ 2 * squareInCoefficientRing (counterexampleTail.{u} 0) ∈ m ^ 2
    exact (m ^ 2).mul_mem_right _ (by rw [pow_two, pow_two]; exact Ideal.mul_mem_mul haM haM)
  choose q hq using counterexampleF_division.{u}
  exact model_from_quadratic a b (axisVar_ne_zero _ _ _) (axis_true_not_in_axis_false _ _)
    (coefficientRing_maximalIdeal _ _) f hfM hfM2 counterexampleLine.{u}
    (fun n => a * counterexampleTruncation.{u} n) q counterexampleLine_prime
    counterexampleLine_distinct hq

end Mo489156

theorem mo489156_model_refutes {S : Type*} [CommRing S] [IsRegularLocalRing S]
    (hdata : mo489156_model S)
    (h : ∀ x : S, x ≠ 0 → x ∈ IsLocalRing.maximalIdeal S ^ 2 →
      IsClosed (singularLocus (S ⧸ Ideal.span ({x} : Set S)))) : False := by
  obtain ⟨x, hx, hxm, d, P, hP, hd⟩ := hdata
  let A := S ⧸ Ideal.span ({x} : Set S)
  let p : PrimeSpectrum A := ⟨⊥, Ideal.isPrime_bot⟩
  apply mo489156_not_closed_of_family p P mo489156_regular_at_zero hP ?_ (h x hx hxm)
  intro r hr
  rw [hd r hr]
  exact Ideal.zero_mem _

universe u

set_option maxHeartbeats 800000 in
theorem mo489156_refute_at_universe
    (h : ∀ (T : Type u) [CommRing T] [IsRegularLocalRing T] (x : T),
      x ≠ 0 → x ∈ IsLocalRing.maximalIdeal T ^ 2 →
        IsClosed (singularLocus (T ⧸ Ideal.span ({x} : Set T)))) : False := by
  let R : Type u := Mo489156.countableCoefficientRing.{u}
  letI : IsLocalRing R := Mo489156.coefficientRing_isLocal _ _
  letI : IsNoetherianRing R := Mo489156.coefficientRing_noetherian _ _
  let S : Type u := Mo489156.polynomialLocal (R := R)
  obtain ⟨j, hdata⟩ := Mo489156.concrete_model.{u}
  letI : IsRegularLocalRing S := j
  exact mo489156_model_refutes (S := S) hdata (@h S inferInstance j)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_489156.main) := by
  intro h
  apply mo489156_refute_at_universe
  intro S _ _ x hx hxm
  exact h S x (Ne.symm hx) hxm
