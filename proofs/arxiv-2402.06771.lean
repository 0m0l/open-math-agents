/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @xdaybreakerx (upstream commit 73486c86112c8d798730146892a271de15f106ba).
Proof from @MattGaiser (PR #187392, commit a0aeb651866c952c4cedb19cfaee953112fddb71).
Source: https://github.com/MattGaiser/open-math-agents/blob/a0aeb651866c952c4cedb19cfaee953112fddb71/proofs/arxiv-2402.06771.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAStatements.S_arxiv_2402_06771

namespace OMA.BurauProof

open OMA.S_arxiv_2402_06771 Polynomial Matrix

noncomputable abbrev gen := burauGenerator
noncomputable abbrev wordProduct (l : List Bool) := (l.map burauGenerator).prod
noncomputable abbrev quad : Polynomial ℂ := X ^ 2 + X + 1

theorem wordProduct_append (a b : List Bool) :
    wordProduct (a ++ b) = wordProduct a * wordProduct b := by
  simp [wordProduct]

theorem burau_eq_product (w : ℕ → Bool) (n : ℕ) :
    burau w n = wordProduct (List.ofFn fun i : Fin n => w i) := by
  simp [burau, wordProduct, List.map_ofFn, Function.comp_def]

theorem det_letter (b : Bool) : (gen b).det = -(X : Polynomial ℂ) := by
  cases b <;> simp [gen, burauGenerator, Matrix.det_fin_two]

theorem det_word (l : List Bool) :
    (wordProduct l).det = (-(X : Polynomial ℂ)) ^ l.length := by
  induction l with
  | nil => simp [wordProduct]
  | cons b l ih =>
    change (gen b * wordProduct l).det = _ 
    rw [Matrix.det_mul, det_letter, ih, List.length_cons, pow_succ']

theorem det_sub_one (M : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) :
    (M - 1).det = 1 + M.det - (M 0 0 + M 1 1) := by
  simp [Matrix.det_fin_two]
  ring

theorem central_block :
    wordProduct [true,false,true,false,true,false] =
      (X ^ 3 : Polynomial ℂ) • (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [wordProduct, burauGenerator, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

noncomputable def fixedColumn : Fin 2 → Polynomial ℂ := ![1, 1 + X]

theorem letter_column (b : Bool) (i : Fin 2) :
    quad ∣ (gen b *ᵥ fixedColumn) i - fixedColumn i := by
  cases b <;> fin_cases i <;>
    simp [gen, burauGenerator, fixedColumn, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨-1, by simp [quad]; ring⟩

theorem mul_column (A B : Matrix (Fin 2) (Fin 2) (Polynomial ℂ))
    (hA : ∀ i, quad ∣ (A *ᵥ fixedColumn) i - fixedColumn i)
    (hB : ∀ i, quad ∣ (B *ᵥ fixedColumn) i - fixedColumn i) (i : Fin 2) :
    quad ∣ ((A * B) *ᵥ fixedColumn) i - fixedColumn i := by
  have h := dvd_add (dvd_add (dvd_mul_of_dvd_right (hB 0) (A i 0))
    (dvd_mul_of_dvd_right (hB 1) (A i 1))) (hA i)
  rw [← Matrix.mulVec_mulVec]
  convert h using 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem word_column (l : List Bool) (i : Fin 2) :
    quad ∣ (wordProduct l *ᵥ fixedColumn) i - fixedColumn i := by
  induction l generalizing i with
  | nil => simp [wordProduct]
  | cons b l ih => exact mul_column _ _ (letter_column b) ih i

theorem quad_dvd (l : List Bool) : quad ∣ (wordProduct l - 1).det := by
  let M := wordProduct l
  have h := dvd_sub (dvd_mul_of_dvd_right (word_column l 0) (M 1 1 - 1))
    (dvd_mul_of_dvd_right (word_column l 1) (M 0 1))
  change quad ∣ (M - 1).det
  change quad ∣ (M 1 1 - 1) * ((M *ᵥ fixedColumn) 0 - fixedColumn 0) -
    M 0 1 * ((M *ᵥ fixedColumn) 1 - fixedColumn 1) at h
  convert h using 1
  simp [Matrix.det_fin_two, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, fixedColumn]
  ring

end OMA.BurauProof

namespace OMA.BurauProof

open Finset

variable {α : Type*}

noncomputable def cutMass (f : α →₀ ℝ) (D : Set α) : ℝ := by
  classical
  exact ∑ x ∈ f.support.filter (· ∈ D), (f x) ^ 2

noncomputable def energy (f : α →₀ ℝ) (u : Equiv.Perm α) : ℝ :=
  cutMass (f - Finsupp.equivMapDomain u.symm f) Set.univ

theorem cutMass_compl (f : α →₀ ℝ) (D : Set α) :
    cutMass f D + cutMass f Dᶜ = cutMass f Set.univ := by
  classical
  simpa [cutMass] using
    Finset.sum_filter_add_sum_filter_not f.support (fun x => x ∈ D) (fun x => (f x) ^ 2)

theorem sum_le_cutMass (f : α →₀ ℝ) (s : Finset α) (D : Set α) (hs : ∀ x ∈ s, x ∈ D) :
    ∑ x ∈ s, (f x) ^ 2 ≤ cutMass f D := by
  classical
  have he : ∑ x ∈ s, (f x) ^ 2 = ∑ x ∈ s.filter (· ∈ f.support), (f x) ^ 2 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases h : f x = 0 <;> simp [Finsupp.mem_support_iff, h]
  rw [he]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨hx, hx'⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx', hs x hx⟩
  · intro x _ _
    exact sq_nonneg _

theorem sum_le_energy (f : α →₀ ℝ) (s : Finset α) (u : Equiv.Perm α) :
    ∑ x ∈ s, (f x - f (u x)) ^ 2 ≤ energy f u :=
  sum_le_cutMass (f - Finsupp.equivMapDomain u.symm f) s Set.univ (by simp)

theorem sum_inverse_le_energy (f : α →₀ ℝ) (s : Finset α) (u : Equiv.Perm α) :
    ∑ x ∈ s, (f x - f (u.symm x)) ^ 2 ≤ energy f u := by
  have h := sum_le_energy f (s.map u.symm.toEmbedding) u
  rw [Finset.sum_map] at h
  simp only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem cut_mass_twice (f : α →₀ ℝ) (D : Set α) (u : Equiv.Perm α)
    (hu : ∀ x ∈ D, u x ∈ Dᶜ) (hi : ∀ x ∈ D, u.symm x ∈ Dᶜ)
    (hdis : ∀ x ∈ D, ∀ y ∈ D, u x ≠ u.symm y) :
    2 * cutMass f D ≤ (3 / 2) * cutMass f Dᶜ + 6 * energy f u := by
  classical
  let s := f.support.filter (· ∈ D)
  have hs (x : α) (hx : x ∈ s) : x ∈ D := (Finset.mem_filter.mp hx).2
  let a := s.map u.toEmbedding
  let b := s.map u.symm.toEmbedding
  have ha : Disjoint a b := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    rcases Finset.mem_map.mp ht with ⟨x, hx, rfl⟩
    rcases Finset.mem_map.mp ht' with ⟨y, hy, h⟩
    exact hdis x (hs x hx) y (hs y hy) h.symm
  have hu' : ∀ x ∈ a ∪ b, x ∈ Dᶜ := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
      exact hu y (hs y hy)
    · rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
      exact hi y (hs y hy)
  have himg := sum_le_cutMass f (a ∪ b) Dᶜ hu'
  rw [Finset.sum_union ha] at himg
  simp [a, b, Finset.sum_map] at himg
  have key (g : α → α) :
      (∑ x ∈ s, (f x)^2) ≤ (3/2) * (∑ x ∈ s, (f (g x))^2) +
        3 * ∑ x ∈ s, (f x - f (g x))^2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    nlinarith [sq_nonneg (2 * f x - 3 * f (g x))]
  have h1 := key u
  have h2 := key u.symm
  have e1 := sum_le_energy f s u
  have e2 := sum_inverse_le_energy f s u
  change 2 * (∑ x ∈ s, (f x)^2) ≤ _
  linarith

theorem ping_gap (f : α →₀ ℝ) (D : Set α) (u v : Equiv.Perm α)
    (hu : ∀ x ∈ D, u x ∈ Dᶜ) (hi : ∀ x ∈ D, u.symm x ∈ Dᶜ)
    (hd : ∀ x ∈ D, ∀ y ∈ D, u x ≠ u.symm y)
    (hv : ∀ x ∈ Dᶜ, v x ∈ D) (hj : ∀ x ∈ Dᶜ, v.symm x ∈ D)
    (he : ∀ x ∈ Dᶜ, ∀ y ∈ Dᶜ, v x ≠ v.symm y) :
    cutMass f Set.univ ≤ 12 * (energy f u + energy f v) := by
  have h1 := cut_mass_twice f D u hu hi hd
  have h2 := cut_mass_twice f Dᶜ v (by simpa using hv) (by simpa using hj) he
  rw [compl_compl] at h2
  linarith [cutMass_compl f D]

end OMA.BurauProof

namespace OMA.BurauProof

open Finset
variable {α ι : Type*} [Fintype ι] [Nonempty ι]

noncomputable abbrev mass (p : α →₀ ℝ) := cutMass p Set.univ

theorem mass_eq_sum (p : α →₀ ℝ) (s : Finset α) (hs : p.support ⊆ s) :
    mass p = ∑ x ∈ s, (p x)^2 := by
  classical
  simp [mass, cutMass]
  apply Finset.sum_subset hs
  intro x _ hx
  simp [Finsupp.notMem_support_iff.mp hx]

theorem perm_mass (p : α →₀ ℝ) (u : Equiv.Perm α) :
    mass (Finsupp.equivMapDomain u p) = mass p := by
  classical
  simp [mass, cutMass, Finsupp.equivMapDomain, Finset.sum_map]

noncomputable def meanPush (q : ι → α →₀ ℝ) : α →₀ ℝ :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i, q i

theorem meanPush_spec (q : ι → α →₀ ℝ) (x : α) :
    (∑ i, q i x) = (Fintype.card ι : ℝ) * meanPush q x := by
  classical
  have h : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp [meanPush, Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul, h]

omit [Nonempty ι] in
theorem sample_variance (f : ι → ℝ) (y : ℝ) (h : ∑ i, f i = (Fintype.card ι : ℝ)*y) :
    ∑ i, (f i - y)^2 = (∑ i, (f i)^2) - (Fintype.card ι : ℝ) * y^2 := by
  have term (i : ι) : (f i-y)^2 = (f i)^2 - (2*y)*f i + y^2 := by ring
  simp_rw [term]
  simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h]
  ring

omit [Nonempty ι] in
theorem variance_three (f : ι → ℝ) (y : ℝ) (a b c : ι) :
    (f a - f b)^2 + (f a - f c)^2 ≤ 8 * ∑ i, (f i - y)^2 := by
  have hi (j : ι) : (f j-y)^2 ≤ ∑ i, (f i-y)^2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg (f i-y)) (Finset.mem_univ j)
  nlinarith [hi a, hi b, hi c, sq_nonneg (f a + f b - 2*y),
    sq_nonneg (f a + f c - 2*y)]

theorem variance_mass (q : ι → α →₀ ℝ) (a b c : ι) :
    mass (q a - q b) + mass (q a - q c) ≤
      8 * ((∑ i, mass (q i)) - (Fintype.card ι : ℝ) * mass (meanPush q)) := by
  classical
  let s : Finset α := ((Finset.univ.biUnion fun i => (q i).support) ∪
    (meanPush q).support) ∪ ((q a - q b).support ∪ (q a - q c).support)
  have hq (i : ι) : (q i).support ⊆ s := by
    intro x hx
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩))
  have hm : (meanPush q).support ⊆ s :=
    (Finset.subset_union_right).trans Finset.subset_union_left
  have hab : (q a - q b).support ⊆ s :=
    (Finset.subset_union_left).trans Finset.subset_union_right
  have hac : (q a - q c).support ⊆ s :=
    (Finset.subset_union_right).trans Finset.subset_union_right
  rw [mass_eq_sum _ _ hab, mass_eq_sum _ _ hac, mass_eq_sum _ _ hm]
  simp_rw [fun i => mass_eq_sum _ _ (hq i)]
  rw [Finset.sum_comm (s := Finset.univ) (t := s), Finset.mul_sum,
    ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  simp only [Finsupp.sub_apply]
  rw [← sample_variance (fun i => q i x) (meanPush q x) (meanPush_spec q x)]
  exact variance_three (fun i => q i x) (meanPush q x) a b c

theorem walk_contract (g : ι → Equiv.Perm α) (a b c : ι) (f : α →₀ ℝ)
    (ha : g a = Equiv.refl α)
    (gap : mass f ≤ 12 * (energy f (g b).symm + energy f (g c).symm)) :
    mass (meanPush fun i => Finsupp.equivMapDomain (g i) f) ≤
      (1 - 1 / (96 * Fintype.card ι : ℝ)) * mass f := by
  let q (i : ι) := Finsupp.equivMapDomain (g i) f
  have h := variance_mass q a b c
  have hq (i : ι) : mass (q i) = mass f := perm_mass _ _
  simp_rw [hq] at h
  have hab : q a = f := by simp [q, ha]
  rw [hab] at h
  change mass f ≤ 12 * (mass (f - q b) + mass (f - q c)) at gap
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  field_simp [ne_of_gt hn]
  linarith

end OMA.BurauProof

namespace OMA.BurauProof

open OMA.S_arxiv_2402_06771 MeasureTheory ProbabilityTheory Filter Matrix Polynomial
open scoped Topology Matrix.Norms.Frobenius

abbrev W (n : ℕ) := Fin n → Bool

def joinEquiv (m n : ℕ) : W m × W n ≃ W (m+n) where
  toFun a := Fin.append a.1 a.2
  invFun w := (fun i => w (i.castAdd n), fun i => w (i.natAdd m))
  left_inv := by rintro ⟨a,b⟩; simp [Fin.append_left, Fin.append_right]
  right_inv := fun _ => Fin.append_castAdd_natAdd

noncomputable def av {n : ℕ} (f : W n → ℝ) : ℝ := (∑ w, f w) / (2:ℝ)^n

theorem card_words (n : ℕ) : Fintype.card (W n) = 2^n := by simp [W]

theorem av_const (n : ℕ) (r : ℝ) : av (fun _ : W n => r) = r := by
  simp [av, nsmul_eq_mul]

theorem av_mono {n} {f g : W n → ℝ} (h : ∀ w, f w ≤ g w) : av f ≤ av g := by
  unfold av
  gcongr with w
  exact h w

theorem av_add {n} (f g : W n → ℝ) : av (fun w => f w + g w) = av f + av g := by
  simp [av, Finset.sum_add_distrib, add_div]

theorem av_join {m n} (f : W (m+n) → ℝ) :
    av f = av (fun a : W m => av (fun b : W n => f (Fin.append a b))) := by
  unfold av
  rw [← (joinEquiv m n).sum_comp f, Fintype.sum_prod_type]
  simp only [joinEquiv, Equiv.coe_fn_mk]
  rw [← Finset.sum_div, div_div, pow_add, mul_comm ((2:ℝ)^n)]

noncomputable def pm {n : ℕ} (w : W n) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (wordProduct (List.ofFn w)).map (Polynomial.eval z)

theorem pm_join {m n} (a : W m) (b : W n) (z : ℂ) :
    pm (Fin.append a b) z = pm a z * pm b z := by
  unfold pm
  rw [List.ofFn_fin_append, wordProduct_append]
  exact (Polynomial.evalRingHom z).mapMatrix.map_mul _ _

theorem pm_det {n} (w : W n) (z : ℂ) : (pm w z).det = (-z)^n := by
  change ((Polynomial.evalRingHom z).mapMatrix (wordProduct (List.ofFn w))).det = _
  rw [← RingHom.map_det, det_word]
  simp

theorem norm_det_bound (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖M.det‖ ≤ ‖M‖^2 := by
  have hs : 0 ≤ ∑ i, ∑ j, ‖M i j‖ ^ (2:ℝ) := by positivity
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt hs, Matrix.det_fin_two]
  apply (norm_sub_le _ _).trans
  simp only [norm_mul, Fin.sum_univ_two, Real.rpow_two]
  nlinarith [sq_nonneg (‖M 0 0‖ - ‖M 1 1‖), sq_nonneg (‖M 0 1‖ - ‖M 1 0‖),
    sq_nonneg ‖M 0 0‖, sq_nonneg ‖M 0 1‖, sq_nonneg ‖M 1 0‖, sq_nonneg ‖M 1 1‖]

theorem pm_norm_pos {n} (w : W n) {z : ℂ} (hz : z ≠ 0) : 0 < ‖pm w z‖ := by
  apply norm_pos_iff.mpr
  intro h
  have e := pm_det w z
  rw [h, Matrix.det_zero] at e
  exact pow_ne_zero n (neg_ne_zero.mpr hz) e.symm

theorem pm_log_lower {n} (w : W n) {z : ℂ} (hz : z ≠ 0) :
    (n : ℝ) * (Real.log ‖z‖ / 2) ≤ Real.log ‖pm w z‖ := by
  have h := norm_det_bound (pm w z)
  rw [pm_det, norm_pow, norm_neg] at h
  have hh := Real.log_le_log (pow_pos (norm_pos_iff.mpr hz) n) h
  rw [Real.log_pow, Real.log_pow] at hh
  norm_num at hh
  linarith

theorem log_subadd {z : ℂ} (hz : z ≠ 0) :
    Subadditive (fun n => av (fun w : W n => Real.log ‖pm w z‖)) := by
  intro m n
  dsimp only
  rw [av_join (m := m) (n := n)]
  calc
    _ ≤ av (fun a : W m => av (fun b : W n => Real.log ‖pm a z‖ + Real.log ‖pm b z‖)) := by
      apply av_mono
      intro a
      apply av_mono
      intro b
      rw [← Real.log_mul (pm_norm_pos a hz).ne' (pm_norm_pos b hz).ne', pm_join]
      apply Real.log_le_log
      · simpa only [← pm_join] using pm_norm_pos (Fin.append a b) hz
      · exact Matrix.frobenius_norm_mul _ _
    _ = _ := by simp_rw [av_add, av_const]

theorem finite_log_limit {z : ℂ} (hz : z ≠ 0) :
    ∃ L : ℝ, Tendsto (fun n => av (fun w : W n => Real.log ‖pm w z‖) / n) atTop (𝓝 L) := by
  refine ⟨(log_subadd hz).lim, (log_subadd hz).tendsto_lim ?_⟩
  refine ⟨min 0 (Real.log ‖z‖ / 2), ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n = 0
  · subst n
    simp
  · have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    apply (min_le_right _ _).trans
    apply (le_div_iff₀ hn').mpr
    rw [mul_comm, ← av_const n ((n : ℝ) * (Real.log ‖z‖ / 2))]
    exact av_mono fun w => pm_log_lower w hz

noncomputable abbrev coin : Measure Bool :=
  bernoulliMeasure true false ⟨1/2, by norm_num, by norm_num⟩

instance fair_probability : IsProbabilityMeasure fairWord := by
  unfold fairWord
  infer_instance

theorem coin_real (b : Bool) : coin.real {b} = 1/2 := by
  cases b <;> norm_num [coin, bernoulliMeasure_real_apply, unitInterval.toNNReal,
    unitInterval.symm]

def prefixWord (n : ℕ) (w : ℕ → Bool) : W n := fun i => w i

theorem measurable_prefix (n : ℕ) : Measurable (prefixWord n) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (i:ℕ)

theorem prefix_atom (n : ℕ) (a : W n) :
    (fairWord.map (prefixWord n)).real {a} = (1/2:ℝ)^n := by
  classical
  let I := Finset.range n
  let b (i : I) := a ⟨i.1, Finset.mem_range.mp i.2⟩
  have he : prefixWord n ⁻¹' {a} = (I.restrict (π := fun _ => Bool)) ⁻¹' {b} := by
    ext w
    change (prefixWord n w = a) ↔ (I.restrict w = b)
    constructor
    · intro h
      funext i
      exact congrFun h ⟨i.1, Finset.mem_range.mp i.2⟩
    · intro h
      funext i
      exact congrFun h ⟨i.1, Finset.mem_range.mpr i.2⟩
  rw [measureReal_def, Measure.map_apply (measurable_prefix n) (measurableSet_singleton _), he,
    ← Measure.map_apply (Finset.measurable_restrict I) (measurableSet_singleton _)]
  change ((Measure.map I.restrict (Measure.infinitePi (fun _ : ℕ => coin))) {b}).toReal = _
  rw [Measure.infinitePi_map_restrict, Measure.pi_singleton, ENNReal.toReal_prod]
  change (∏ i : I, coin.real {b i}) = _
  simp [coin_real, I]

theorem integral_prefix {n : ℕ} (f : W n → ℝ) :
    (∫ w, f (prefixWord n w) ∂fairWord) = av f := by
  classical
  rw [← integral_map (measurable_prefix n).aemeasurable
    (Measurable.of_discrete (f := f)).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  simp [av, prefix_atom, ← Finset.mul_sum, div_eq_inv_mul]

theorem averaged_root_exponent {z : ℂ} (hz : z ≠ 0) :
    ∃ L : ℝ, Tendsto (fun n => averageLogNorm n z) atTop (𝓝 L) := by
  have he (n : ℕ) : averageLogNorm n z = av (fun w : W n => Real.log ‖pm w z‖) / n := by
    unfold averageLogNorm
    rw [← integral_prefix]
    simp only [pm, burau_eq_product]
    rfl
  simpa only [he] using finite_log_limit hz

end OMA.BurauProof

namespace OMA.BurauProof

open Matrix OMA.S_arxiv_2402_06771

abbrev Plane := Fin 2 → ℂ
abbrev Line := Projectivization ℂ Plane
abbrev SG := Matrix.SpecialLinearGroup (Fin 2) ℂ

noncomputable def cone (i j : Fin 2) (c : ℂ) : Set Line :=
  {p | ‖p.rep i - c * p.rep j‖ ≤ ‖p.rep j‖}

theorem cone_mk (v : Plane) (hv : v ≠ 0) (i j : Fin 2) (c : ℂ) :
    Projectivization.mk ℂ v hv ∈ cone i j c ↔ ‖v i - c * v j‖ ≤ ‖v j‖ := by
  obtain ⟨b,hb⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  change ‖(Projectivization.mk ℂ v hv).rep i - c * _‖ ≤ _ ↔ _
  rw [← hb]
  change ‖(b:ℂ) * v i - c * ((b:ℂ) * v j)‖ ≤ ‖(b:ℂ) * v j‖ ↔ _
  rw [show (b:ℂ) * v i - c * ((b:ℂ) * v j) = (b:ℂ) * (v i - c*v j) by ring,
    norm_mul, norm_mul, mul_le_mul_iff_right₀ (norm_pos_iff.mpr b.ne_zero)]

theorem coords_ne (v : Plane) (hv : v ≠ 0) {i j : Fin 2} (hij : i ≠ j)
    (hi : v i = 0) (hj : v j = 0) : False := by
  apply hv
  ext k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

theorem small_j_pos {v : Plane} (hv : v ≠ 0) {i j : Fin 2} (hij : i ≠ j)
    (h : ‖v i‖ ≤ ‖v j‖) : 0 < ‖v j‖ := by
  apply norm_pos_iff.mpr
  intro hj
  rw [hj, norm_zero] at h
  exact coords_ne v hv hij (norm_le_zero_iff.mp h) hj

noncomputable def shearPerm {i j : Fin 2} (hij : i ≠ j) (c : ℂ) : Equiv.Perm Line :=
  MulAction.toPerm (Matrix.SpecialLinearGroup.transvection hij c)

theorem shear_symm {i j : Fin 2} (hij : i ≠ j) (c : ℂ) :
    (shearPerm hij c).symm = shearPerm hij (-c) := by
  ext p
  change (Matrix.SpecialLinearGroup.transvection hij c)⁻¹ • p =
    (Matrix.SpecialLinearGroup.transvection hij (-c)) • p
  rw [Matrix.SpecialLinearGroup.transvection_inv]

theorem shear_coords {i j : Fin 2} (hij : i ≠ j) (c : ℂ) (v : Plane) :
    ((Matrix.SpecialLinearGroup.transvection hij c) • v) i = v i + c*v j ∧
    ((Matrix.SpecialLinearGroup.transvection hij c) • v) j = v j := by
  simp [Matrix.SpecialLinearGroup.smul_def, Matrix.SpecialLinearGroup.transvection_coe,
    Matrix.add_mulVec, Matrix.single_mulVec_eq, hij.symm]

theorem shear_cone {i j : Fin 2} (hij : i ≠ j) (c d : ℂ) (p : Line) :
    shearPerm hij c p ∈ cone i j d ↔ p ∈ cone i j (d-c) := by
  induction p using Projectivization.ind with
  | h v hv =>
    change (Matrix.SpecialLinearGroup.transvection hij c) •
      Projectivization.mk ℂ v hv ∈ _ ↔ _
    rw [Projectivization.smul_mk, cone_mk, cone_mk,
      (shear_coords hij c v).1, (shear_coords hij c v).2]
    ring

theorem shear_out {i j : Fin 2} (hij : i ≠ j) {c : ℂ} (hc : ‖c‖ = 6)
    (p : Line) (hp : p ∈ cone i j 0) : shearPerm hij c p ∉ cone i j 0 := by
  rw [shear_cone, zero_sub]
  change ¬ ‖p.rep i - -c * p.rep j‖ ≤ ‖p.rep j‖
  change ‖p.rep i - 0 * p.rep j‖ ≤ ‖p.rep j‖ at hp
  simp only [zero_mul, sub_zero] at hp
  have hpos := small_j_pos p.rep_nonzero hij hp
  have h := norm_sub_le (p.rep i - -c * p.rep j) (p.rep i)
  rw [show p.rep i - -c * p.rep j - p.rep i = c * p.rep j by ring, norm_mul, hc] at h
  linarith

theorem shear_disjoint {i j : Fin 2} (hij : i ≠ j) {c : ℂ} (hc : ‖c‖ = 6)
    (p : Line) (hp : p ∈ cone i j 0) (r : Line) (hr : r ∈ cone i j 0) :
    shearPerm hij c p ≠ (shearPerm hij c).symm r := by
  rw [shear_symm]
  intro he
  let s := shearPerm hij c p
  have h1 : s ∈ cone i j c := by simpa [s, shear_cone] using hp
  have h2 : s ∈ cone i j (-c) := by
    change shearPerm hij c p ∈ _
    rw [he, shear_cone, sub_self]
    exact hr
  change ‖s.rep i - c * s.rep j‖ ≤ ‖s.rep j‖ at h1
  change ‖s.rep i - -c * s.rep j‖ ≤ ‖s.rep j‖ at h2
  have hh := norm_sub_le (s.rep i - -c * s.rep j) (s.rep i - c * s.rep j)
  rw [show s.rep i - -c * s.rep j - (s.rep i - c * s.rep j) = 2 * c * s.rep j by ring,
    norm_mul, norm_mul, hc] at hh
  norm_num at hh
  simp only [neg_mul, sub_neg_eq_add] at h2
  have hj : s.rep j = 0 := norm_le_zero_iff.mp (by linarith)
  have hi : s.rep i = 0 := norm_le_zero_iff.mp (by simpa [hj] using h1)
  exact coords_ne _ s.rep_nonzero hij hi hj

theorem outside_opposite {i j : Fin 2} {p : Line} (hp : p ∉ cone i j 0) :
    p ∈ cone j i 0 := by
  change ¬ ‖p.rep i - 0 * p.rep j‖ ≤ ‖p.rep j‖ at hp
  change ‖p.rep j - 0 * p.rep i‖ ≤ ‖p.rep i‖
  simp only [zero_mul, sub_zero, not_le] at *
  exact hp.le

theorem projective_gap (f : Line →₀ ℝ) {c d : ℂ} (hc : ‖c‖ = 6) (hd : ‖d‖ = 6) :
    mass f ≤ 12 * (energy f (shearPerm (zero_ne_one : (0:Fin 2) ≠ 1) c) +
      energy f (shearPerm (one_ne_zero : (1:Fin 2) ≠ 0) d)) := by
  apply ping_gap f (cone 0 1 0)
  · exact shear_out _ hc
  · rw [shear_symm]
    exact shear_out _ (by simpa using hc)
  · exact shear_disjoint _ hc
  · intro x hx
    exact outside_opposite (shear_out _ hd x (outside_opposite hx))
  · rw [shear_symm]
    intro x hx
    exact outside_opposite (shear_out _ (by simpa using hd) x (outside_opposite hx))
  · intro x hx y hy
    exact shear_disjoint _ hd x (outside_opposite hx) y (outside_opposite hy)

end OMA.BurauProof

namespace OMA.BurauProof

open Matrix OMA.S_arxiv_2402_06771 Polynomial
open Classical

noncomputable def sgWord {n} (w : W n) : SG :=
  ⟨pm w (-1), by simp [pm_det]⟩

noncomputable def backward {n} (w : W n) : Equiv.Perm Line :=
  MulAction.toPerm (sgWord w)⁻¹

theorem backward_join {m n} (a : W m) (b : W n) (x : Line) :
    backward (Fin.append a b) x = backward b (backward a x) := by
  have h : sgWord (Fin.append a b) = sgWord a * sgWord b :=
    Subtype.ext (pm_join a b _)
  change (sgWord (Fin.append a b))⁻¹ • x = (sgWord b)⁻¹ • (sgWord a)⁻¹ • x
  rw [h, _root_.mul_inv_rev, mul_smul]

def mid6 : W 6 := ![true,false,true,false,true,false]
def top6 : W 6 := fun _ => true
def bot6 : W 6 := fun _ => false

theorem mid6_matrix : (sgWord mid6).1 = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  change (wordProduct (List.ofFn mid6)).map (eval (-1)) = _
  rw [show List.ofFn mid6 = [true,false,true,false,true,false] by decide, central_block]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num

theorem mid6_id : backward mid6 = Equiv.refl Line := by
  ext p
  change (sgWord mid6)⁻¹ • p = p
  rw [inv_smul_eq_iff]
  induction p using Projectivization.ind with
  | h v hv =>
    rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
    refine ⟨-1, ?_⟩
    change (-1:ℂ) • ((sgWord mid6).1 *ᵥ v) = v
    rw [mid6_matrix]
    simp
    funext i
    fin_cases i <;> rfl

theorem top6_matrix :
    sgWord top6 = Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0:Fin 2) ≠ 1) 6 := by
  apply Subtype.ext
  change (wordProduct (List.ofFn top6)).map (eval (-1)) = _
  rw [show List.ofFn top6 = [true,true,true,true,true,true] by decide]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [wordProduct, burauGenerator, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.SpecialLinearGroup.transvection_coe, Matrix.single]

theorem bot6_matrix :
    sgWord bot6 = Matrix.SpecialLinearGroup.transvection (one_ne_zero : (1:Fin 2) ≠ 0) (-6) := by
  apply Subtype.ext
  change (wordProduct (List.ofFn bot6)).map (eval (-1)) = _
  rw [show List.ofFn bot6 = [false,false,false,false,false,false] by decide]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [wordProduct, burauGenerator, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.SpecialLinearGroup.transvection_coe, Matrix.single]

theorem block_decay (f : Line →₀ ℝ) :
    mass (meanPush fun w : W 6 => Finsupp.equivMapDomain (backward w) f) ≤
      (1 - 1/6144:ℝ) * mass f := by
  have h := walk_contract (fun w : W 6 => backward w) mid6 top6 bot6 f mid6_id
  have hu : (backward top6).symm = shearPerm (zero_ne_one : (0:Fin 2) ≠ 1) 6 := by
    ext p
    change (sgWord top6)⁻¹⁻¹ • p = _
    rw [inv_inv, top6_matrix]
    rfl
  have hv : (backward bot6).symm = shearPerm (one_ne_zero : (1:Fin 2) ≠ 0) (-6) := by
    ext p
    change (sgWord bot6)⁻¹⁻¹ • p = _
    rw [inv_inv, bot6_matrix]
    rfl
  rw [hu,hv] at h
  convert h (projective_gap _ (by norm_num) (by norm_num)) using 1
  norm_num [card_words, W]

theorem mean_av {n} (q : W n → Line →₀ ℝ) (x : Line) :
    meanPush q x = av (fun w => q w x) := by
  simp [meanPush, av, W, Finsupp.smul_apply, Finsupp.finsetSum_apply, div_eq_inv_mul]

noncomputable def law (n : ℕ) (p : Line) : Line →₀ ℝ :=
  meanPush fun w : W n => Finsupp.single (backward w p) (1:ℝ)

theorem law_apply (n : ℕ) (p x : Line) :
    law n p x = av (fun w : W n => if backward w p = x then 1 else 0) := by
  classical
  simp [law, mean_av, Finsupp.single_apply]

theorem av_comm {m n : ℕ} (f : W m → W n → ℝ) :
    av (fun a => av (fun b => f a b)) = av (fun b => av (fun a => f a b)) := by
  unfold av
  simp_rw [← Finset.sum_div, div_div]
  rw [Finset.sum_comm, mul_comm]

theorem law_join (m n : ℕ) (p : Line) :
    law (m+n) p = meanPush (fun b : W n => Finsupp.equivMapDomain (backward b) (law m p)) := by
  classical
  ext x
  rw [law_apply, av_join, av_comm, mean_av]
  simp only [Finsupp.equivMapDomain_apply, law_apply, backward_join,
    ← Equiv.eq_symm_apply]

theorem one_atom_mass (p : Line) : mass (Finsupp.single p (1:ℝ)) = 1 := by
  classical
  simp [mass, cutMass]

theorem law_mass_le (n : ℕ) (p : Line) : mass (law n p) ≤ 1 := by
  let q (w : W n) := Finsupp.single (backward w p) (1:ℝ)
  let a : W n := fun _ => true
  have h := variance_mass q a a a
  have h1 (w : W n) : mass (q w) = 1 := one_atom_mass _
  simp_rw [h1] at h
  simp only [sub_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  have z : mass (0 : Line →₀ ℝ) = 0 := by simp [mass, cutMass]
  rw [z] at h
  change mass (meanPush q) ≤ 1
  have hn : (0:ℝ) < Fintype.card (W n) := by exact_mod_cast Fintype.card_pos
  nlinarith

theorem law_mass_decay (n : ℕ) (p : Line) :
    mass (law n p) ≤ (1 - 1/6144:ℝ)^(n/6) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 6
    · simpa [Nat.div_eq_of_lt hn] using law_mass_le n p
    · have he : n - 6 + 6 = n := by omega
      have hh := block_decay (law (n-6) p)
      rw [← law_join, he] at hh
      calc
        mass (law n p) ≤ _ := hh
        _ ≤ (1 - 1/6144:ℝ) * (1 - 1/6144:ℝ)^((n-6)/6) := by
          gcongr
          exact ih _ (by omega)
        _ = _ := by rw [← pow_succ', show (n-6)/6+1 = n/6 by omega]

theorem atom_sqr (n : ℕ) (p x : Line) :
    (law n p x)^2 ≤ (1 - 1/6144:ℝ) ^ (n/6) := by
  classical
  apply le_trans _ (law_mass_decay n p)
  simpa using sum_le_cutMass (law n p) {x} Set.univ (by simp)

end OMA.BurauProof

namespace OMA.BurauProof

open Matrix Module FiniteDimensional

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
abbrev Flat := AffineSubspace ℂ Mat

theorem invariant_plane (G : Set SG) (hn : ¬ ∃ p : Line, ∀ g ∈ G, g • p = p)
    (S : Submodule ℂ Plane) (hS : ∀ g ∈ G, ∀ x ∈ S, g • x ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  by_contra! h
  have h0 := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr h.1)
  have h2 := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h.2)
  have hplane : finrank ℂ Plane = 2 := by simp [Plane]
  simp only [finrank_bot] at h0
  simp only [finrank_top, hplane] at h2
  have hdim : finrank ℂ S = 1 := by omega
  obtain ⟨v,hv,hall⟩ := finrank_eq_one_iff'.mp hdim
  have hv' : (v : Plane) ≠ 0 := by simpa using hv
  apply hn
  refine ⟨Projectivization.mk ℂ (v:Plane) hv', ?_⟩
  intro g hg
  rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
  obtain ⟨c,hc⟩ := hall ⟨g • (v:Plane), hS g hg v v.2⟩
  exact ⟨c, congrArg Subtype.val hc⟩

def colAt (j : Fin 2) : Mat →ₗ[ℂ] Plane where
  toFun M := M.col j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem col_left (g : SG) (M : Mat) (j : Fin 2) :
    colAt j (g.1 * M) = g • colAt j M := rfl

theorem column_dichotomy (G : Set SG) (hn : ¬ ∃ p : Line, ∀ g ∈ G, g • p = p)
    (V : Submodule ℂ Mat) (hs : ∀ g ∈ G, ∀ M ∈ V, g.1 * M ∈ V) (j : Fin 2) :
    V.map (colAt j) = ⊥ ∨ V.map (colAt j) = ⊤ := by
  apply invariant_plane G hn
  rintro g hg _ ⟨M, hM, rfl⟩
  exact ⟨g.1 * M, hs g hg M hM, col_left g M j⟩

theorem cols_ext {A B : Mat} (h0 : colAt 0 A = colAt 0 B) (h1 : colAt 1 A = colAt 1 B) :
    A = B := by
  apply Matrix.ext
  intro i j
  fin_cases j
  · exact congrFun h0 i
  · exact congrFun h1 i

theorem column_common_kernel (G : Set SG) (hn : ¬ ∃ p : Line, ∀ g ∈ G, g • p = p)
    (V : Submodule ℂ Mat) (hV : V ≠ ⊤) (hs : ∀ g ∈ G, ∀ M ∈ V, g.1 * M ∈ V) :
    ∃ v : Plane, v ≠ 0 ∧ ∀ M ∈ V, M *ᵥ v = 0 := by
  classical
  rcases column_dichotomy G hn V hs 0 with hz | hfull
  · refine ⟨![1,0], fun h => one_ne_zero (congrFun h 0), ?_⟩
    intro M hM
    have h : colAt 0 M ∈ V.map (colAt 0) := ⟨M,hM,rfl⟩
    rw [hz, Submodule.mem_bot] at h
    funext i
    have hi : M i 0 = 0 := congrFun h i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hi]
  let K := V ⊓ LinearMap.ker (colAt 0)
  have hsK : ∀ g ∈ G, ∀ M ∈ K, g.1 * M ∈ K := by
    intro g hg M hM
    refine ⟨hs g hg M hM.1, ?_⟩
    change colAt 0 (g.1*M) = 0
    rw [col_left, show colAt 0 M = 0 from hM.2, smul_zero]
  have hsur : ∀ x : Plane, ∃ M ∈ V, colAt 0 M = x := by
    intro x
    have hx : x ∈ V.map (colAt 0) := hfull.symm ▸ Submodule.mem_top
    exact hx
  rcases column_dichotomy G hn K hsK 1 with hk | hk
  case inr =>
    exfalso
    apply hV
    rw [eq_top_iff]
    intro M _
    obtain ⟨A,hA,ha⟩ := hsur (colAt 0 M)
    have hx : colAt 1 M - colAt 1 A ∈ K.map (colAt 1) := hk.symm ▸ Submodule.mem_top
    obtain ⟨B,hB,hb⟩ := hx
    have h : A+B = M := cols_ext (by rw [map_add, show colAt 0 B = 0 from hB.2, add_zero, ha])
      (by rw [map_add, hb]; abel)
    exact h ▸ V.add_mem hA hB.1
  let c₀ := (colAt 0).comp V.subtype
  have hinj : Function.Injective c₀ := by
    intro A B hAB
    have hz : (A:Mat) - (B:Mat) ∈ K := ⟨V.sub_mem A.2 B.2, by
      change colAt 0 ((A:Mat)-(B:Mat)) = 0
      rw [map_sub, sub_eq_zero]
      exact hAB⟩
    have h1 : colAt 1 ((A:Mat)-(B:Mat)) ∈ K.map (colAt 1) := ⟨_, hz, rfl⟩
    rw [hk, Submodule.mem_bot, map_sub, sub_eq_zero] at h1
    exact Subtype.ext (cols_ext hAB h1)
  let e := LinearEquiv.ofBijective c₀ ⟨hinj, fun x => by
    obtain ⟨M,hM,hm⟩ := hsur x
    exact ⟨⟨M,hM⟩,hm⟩⟩
  let F : Module.End ℂ Plane := ((colAt 1).comp V.subtype).comp e.symm.toLinearMap
  have hgraf (M : Mat) (hM : M ∈ V) : F (colAt 0 M) = colAt 1 M := by
    change colAt 1 (e.symm (e ⟨M,hM⟩) : V) = _
    rw [e.symm_apply_apply]
  have hcomm (g : SG) (hg : g ∈ G) (x : Plane) : F (g • x) = g • F x := by
    obtain ⟨M,hM,rfl⟩ := hsur x
    rw [← col_left, hgraf _ (hs g hg M hM), hgraf M hM, col_left]
  obtain ⟨ev,hev⟩ := F.exists_eigenvalue
  have hstab : ∀ g ∈ G, ∀ x ∈ F.eigenspace ev, g • x ∈ F.eigenspace ev := by
    intro g hg x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    rw [hcomm g hg, hx, smul_comm]
  rcases invariant_plane G hn _ hstab with hem | hem
  · exact (hev hem).elim
  refine ⟨![-ev,1], fun h => one_ne_zero (congrFun h 1), ?_⟩
  intro M hM
  have h : colAt 0 M ∈ F.eigenspace ev := hem.symm ▸ Submodule.mem_top
  rw [Module.End.mem_eigenspace_iff, hgraf M hM] at h
  funext i
  have hh : M i 1 = ev * M i 0 := congrFun h i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hh]
  ring

def preserver (L : Flat) : Set SG := {g | ∀ M ∈ L, g.1 * M ∈ L}

theorem fixed_line (L : Flat) (hL : L ≠ ⊤) (X : SG) (hX : X.1 ∈ L) :
    ∃ p : Line, ∀ g ∈ preserver L, g • p = p := by
  by_contra hn
  have hproper : L.direction ≠ ⊤ := by
    intro h
    apply hL
    rw [eq_top_iff]
    intro M _
    have hm : M - X.1 ∈ L.direction := h.symm ▸ Submodule.mem_top
    simpa using (AffineSubspace.vadd_mem_of_mem_direction hm hX)
  have hstable (g : SG) (hg : g ∈ preserver L) (M : Mat) (hM : M ∈ L.direction) :
      g.1 * M ∈ L.direction := by
    have hmx : M + X.1 ∈ L := AffineSubspace.vadd_mem_of_mem_direction hM hX
    have hh := AffineSubspace.vsub_mem_direction (hg _ hmx) (hg _ hX)
    simpa [mul_add] using hh
  obtain ⟨v,hv,h⟩ := column_common_kernel _ hn L.direction hproper hstable
  apply hn
  refine ⟨Projectivization.mk ℂ (X • v) ((smul_ne_zero_iff_ne X).mpr hv), ?_⟩
  intro g hg
  have hd : g.1*X.1-X.1 ∈ L.direction := AffineSubspace.vsub_mem_direction (hg _ hX) hX
  have hvec := h _ hd
  rw [Matrix.sub_mulVec, sub_eq_zero, ← Matrix.mulVec_mulVec] at hvec
  rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
  exact ⟨1, by rw [one_smul]; exact hvec.symm⟩

end OMA.BurauProof

namespace OMA.BurauProof

open Classical Matrix Module

noncomputable def mark (p : Prop) : ℝ := if p then 1 else 0

theorem mark_bounds (p : Prop) : 0 ≤ mark p ∧ mark p ≤ 1 := by
  unfold mark
  split <;> norm_num

theorem mark_and (p q : Prop) : mark (p ∧ q) = mark p * mark q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [mark, hp, hq]

theorem av_pos {n} {f : W n → ℝ} (hf : ∀ w, 0 ≤ f w) : 0 ≤ av f := by
  rw [← av_const n 0]
  exact av_mono hf

theorem av_scale {n} (c : ℝ) (f : W n → ℝ) : av (fun w => c * f w) = c * av f := by
  simp [av, ← Finset.mul_sum]
  ring

theorem av_sq {n} (f : W n → ℝ) : (av f)^2 ≤ av (fun w => (f w)^2) := by
  have hs : ∑ w, f w = (Fintype.card (W n) : ℝ) * av f := by
    simp [av, W]
    field_simp
  have h := sample_variance f (av f) hs
  have hh : 0 ≤ ∑ w, (f w - av f)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [h] at hh
  change (av f)^2 ≤ (∑ w, (f w)^2) / (2:ℝ)^n
  rw [le_div_iff₀ (by positivity : 0 < (2:ℝ)^n)]
  simpa only [card_words, Nat.cast_pow, Nat.cast_ofNat, mul_comm ((2:ℝ)^n)] using (sub_nonneg.mp hh)

theorem av_sq_as_pair {n} (f : W n → ℝ) :
    (av f)^2 = av (fun a => av (fun b => f a * f b)) := by
  simp_rw [av_scale]
  conv_rhs => congr; ext x; rw [mul_comm]
  rw [av_scale, sq]

noncomputable def hit (L : Flat) (n : ℕ) : ℝ := av (fun w : W n => mark ((sgWord w).1 ∈ L))

theorem hit_bounds (L : Flat) (n : ℕ) : 0 ≤ hit L n ∧ hit L n ≤ 1 := by
  refine ⟨av_pos fun _ => (mark_bounds _).1, ?_⟩
  rw [← av_const n 1]
  exact av_mono fun w => (mark_bounds _).2

theorem hit_bot (n : ℕ) : hit ⊥ n = 0 := by simp [hit, mark, av, AffineSubspace.notMem_bot]

theorem sg_cancel (g : SG) (M : Mat) : g.1 * ((g⁻¹).1 * M) = M := by
  rw [← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, one_mul]

noncomputable def leftIso (g : SG) : Mat ≃ₗ[ℂ] Mat where
  toFun M := g.1 * M
  invFun M := (g⁻¹).1 * M
  left_inv M := by simpa only [inv_inv] using sg_cancel g⁻¹ M
  right_inv := sg_cancel g
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := mul_smul_comm _ _ _

noncomputable def preflat (g : SG) (L : Flat) : Flat :=
  L.comap (leftIso g).toAffineEquiv.toAffineMap

theorem preflat_mem (g : SG) (L : Flat) (M : Mat) : M ∈ preflat g L ↔ g.1 * M ∈ L := Iff.rfl

noncomputable def flatRank (L : Flat) : ℕ :=
  if L = ⊥ then 0 else finrank ℂ L.direction + 1

theorem rank_preflat (g : SG) (L : Flat) : flatRank (preflat g L) = flatRank L := by
  unfold preflat
  rw [← AffineSubspace.map_symm]
  unfold flatRank
  simp only [AffineSubspace.map_eq_bot_iff]
  by_cases h : L = ⊥
  · simp [h]
  · simp only [if_neg h, Nat.add_right_cancel_iff]
    rw [AffineSubspace.map_direction]
    exact (leftIso g).symm.finrank_map_eq _

theorem flatRank_lt {L M : Flat} (h : L < M) : flatRank L < flatRank M := by
  have hM : M ≠ ⊥ := ne_bot_of_gt h
  by_cases hL : L = ⊥
  · simp [flatRank, hM, hL]
  · have hd := AffineSubspace.direction_lt_of_nonempty h ((L.nonempty_iff_ne_bot).2 hL)
    simpa [flatRank, hM, hL] using Submodule.finrank_lt_finrank_of_lt hd

theorem coincident_line {g k : SG} (L : Flat) {p : Line}
    (hp : ∀ h ∈ preserver L, h • p = p) (he : preflat g L = preflat k L) :
    g⁻¹ • p = k⁻¹ • p := by
  have hm : k*g⁻¹ ∈ preserver L := by
    intro M hM
    have h : (g⁻¹).1 * M ∈ preflat g L := (preflat_mem _ _ _).2 (by rw [sg_cancel]; exact hM)
    rw [he] at h
    simpa only [Matrix.SpecialLinearGroup.coe_mul, mul_assoc] using (preflat_mem _ _ _).1 h
  have h := congrArg (fun x : Line => k⁻¹ • x) (hp _ hm)
  simpa [mul_smul] using h

theorem join_second_moment (L : Flat) (m n : ℕ) :
    (hit L (m+n))^2 ≤ av (fun a : W m => av (fun b : W m =>
      hit (preflat (sgWord a) L ⊓ preflat (sgWord b) L) n)) := by
  let f (a : W m) (b : W n) := mark (((sgWord a).1 * (sgWord b).1) ∈ L)
  have he : hit L (m+n) = av (fun b => av (fun a => f a b)) := by
    rw [hit, av_join, av_comm]
    simp [sgWord, pm_join, f]
  rw [he]
  apply (av_sq _).trans
  simp_rw [av_sq_as_pair]
  rw [av_comm]
  apply le_of_eq
  congr 1
  funext a
  rw [av_comm]
  congr 1
  funext b
  unfold hit
  congr 1
  funext w
  change f a w * f b w = mark (_ ∧ _)
  rw [mark_and]
  rfl

theorem rank_step (L : Flat) (hL : L ≠ ⊤) (m n : ℕ) (K A : ℝ) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hlow : ∀ T : Flat, flatRank T < flatRank L → hit T n ≤ K)
    (hatom : ∀ p x : Line, law m p x ≤ A) : (hit L (m+n))^2 ≤ K + A := by
  by_cases hi : ∃ X : SG, X.1 ∈ L
  case neg =>
    have hhit : hit L (m+n) = 0 := by
      have hn (w : W (m+n)) : (sgWord w).1 ∉ L := fun h => hi ⟨_,h⟩
      simp [hit, mark, hn, av]
    rw [hhit]
    simpa using add_nonneg hK hA
  obtain ⟨X,hX⟩ := hi
  obtain ⟨p,hp⟩ := fixed_line L hL X hX
  apply (join_second_moment L m n).trans
  apply le_trans (av_mono (g := fun _ : W m => K+A) ?_) (av_const m (K+A)).le
  intro a
  let T (b : W m) := preflat (sgWord b) L
  calc
    _ ≤ av (fun b : W m => K + mark (backward b p = backward a p)) := by
      apply av_mono
      intro b
      change hit (T a ⊓ T b) n ≤ _
      by_cases he : T b = T a
      · have hh : backward b p = backward a p := coincident_line L hp he
        simp only [mark, if_pos hh]
        linarith [(hit_bounds (T a ⊓ T b) n).2]
      · have rk (w : W m) : flatRank (T w) = flatRank L := rank_preflat _ _
        have hs : T a ⊓ T b < T a := by
          apply lt_of_le_of_ne inf_le_left
          intro heq
          have hle : T a ≤ T b := heq ▸ inf_le_right
          have hh := flatRank_lt (lt_of_le_of_ne hle (Ne.symm he))
          rw [rk, rk] at hh
          exact hh.false
        have hl := flatRank_lt hs
        rw [rk] at hl
        linarith [hlow _ hl, (mark_bounds (backward b p = backward a p)).1]
    _ = K + law m p (backward a p) := by rw [av_add, av_const, law_apply]; rfl
    _ ≤ K + A := by linarith [hatom p (backward a p)]

end OMA.BurauProof

namespace OMA.BurauProof

open Classical

theorem exp_sq_eq (x : ℝ) : (Real.exp x)^2 = Real.exp (2*x) := by
  rw [sq, two_mul, Real.exp_add]

theorem line_decay : ∃ A b : ℝ, 0 < A ∧ 0 < b ∧
    ∀ (n : ℕ) (p x : Line), law n p x ≤ A * Real.exp (-b * n) := by
  let q : ℝ := 1 - 1/6144
  have hq : 0 < q := by norm_num [q]
  have hl : Real.log q < 0 := Real.log_neg hq (by norm_num [q])
  let b := -Real.log q / 12
  have hb : 0 < b := div_pos (neg_pos.mpr hl) (by norm_num)
  refine ⟨Real.exp (6*b),b,Real.exp_pos _,hb,?_⟩
  intro n p x
  have hn : (n:ℝ) ≤ 6*((n/6:ℕ):ℝ)+6 := by exact_mod_cast (by omega : n ≤ 6*(n/6)+6)
  have hh : ((n/6:ℕ):ℝ)*Real.log q ≤ 2 * (6*b + -b*n) := by
    have hlog : Real.log q = -12*b := by dsimp [b]; ring
    rw [hlog]
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hn)]
  have e : q^(n/6) = Real.exp (((n/6:ℕ):ℝ)*Real.log q) := by
    rw [Real.exp_nat_mul, Real.exp_log hq]
  have hpos : 0 ≤ law n p x := by
    rw [law_apply]
    apply av_pos
    intro w
    split <;> norm_num
  apply (sq_le_sq₀ hpos (by positivity)).mp
  rw [← Real.exp_add, exp_sq_eq]
  exact (atom_sqr n p x).trans (e ▸ Real.exp_le_exp.mpr hh)

theorem halve_rate {A C b c : ℝ} (hA : 0 < A) (hC : 0 < C) (hb : 0 < b) (hc : 0 < c)
    (N : ℕ) (x : ℝ) (hx : 0 ≤ x)
    (hh : x^2 ≤ C * Real.exp (-c * (N-N/2 : ℕ)) + A * Real.exp (-b * (N/2:ℕ))) :
    x ≤ (C + A*Real.exp b + 1) * Real.exp (-(min c b / 4) * N) := by
  let d := min c b / 4
  have hdc : 4*d ≤ c := by dsimp [d]; linarith [min_le_left c b]
  have hdb : 4*d ≤ b := by dsimp [d]; linarith [min_le_right c b]
  have hN : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  have hn : (N:ℝ) ≤ 2*((N-N/2:ℕ):ℝ) := by exact_mod_cast (by omega : N ≤ 2*(N-N/2))
  have hm : (N:ℝ) ≤ 2*((N/2:ℕ):ℝ)+1 := by exact_mod_cast (by omega : N ≤ 2*(N/2)+1)
  have e1 : Real.exp (-c*(N-N/2:ℕ)) ≤ Real.exp (-d*N)^2 := by
    rw [exp_sq_eq, Real.exp_le_exp]
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) hc.le, mul_nonneg (sub_nonneg.mpr hdc) hN]
  have e2 : Real.exp (-b*(N/2:ℕ)) ≤ Real.exp b * Real.exp (-d*N)^2 := by
    rw [exp_sq_eq, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) hb.le, mul_nonneg (sub_nonneg.mpr hdb) hN]
  let s := C + A*Real.exp b
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hs' : s ≤ (s+1)^2 := by nlinarith [sq_nonneg s]
  have hsub := add_le_add (mul_le_mul_of_nonneg_left e1 hC.le) (mul_le_mul_of_nonneg_left e2 hA.le)
  change x ≤ (s+1) * Real.exp (-d*N)
  apply (sq_le_sq₀ hx (by positivity)).mp
  calc
    x^2 ≤ _ := hh.trans hsub
    _ = s * Real.exp (-d*N)^2 := by dsimp [s]; ring
    _ ≤ (s+1)^2 * Real.exp (-d*N)^2 := by gcongr
    _ = _ := by ring

theorem escape_rank (d : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (n : ℕ) (L : Flat),
      L ≠ ⊤ → flatRank L ≤ d → hit L n ≤ C * Real.exp (-c*n) := by
  induction d with
  | zero =>
    refine ⟨1,1,by norm_num,by norm_num,?_⟩
    intro n L _ hd
    by_cases hb : L = ⊥
    · rw [hb, hit_bot]
      positivity
    · simp [flatRank, hb] at hd
  | succ d ih =>
    obtain ⟨C,c,hC,hc,h⟩ := ih
    obtain ⟨A,b,hA,hb,ha⟩ := line_decay
    refine ⟨C + A*Real.exp b + 1,min c b / 4,by positivity,
      div_pos (lt_min hc hb) (by norm_num),?_⟩
    intro n L hL hd
    apply halve_rate hA hC hb hc n _ (hit_bounds L n).1
    have hh := rank_step L hL (n/2) (n-n/2) (C * Real.exp (-c*(n-n/2:ℕ)))
      (A * Real.exp (-b*(n/2:ℕ))) (by positivity) (by positivity) (by
        intro T hT
        have ht : T ≠ ⊤ := by
          rintro rfl
          exact (flatRank_lt (lt_top_iff_ne_top.mpr hL)).asymm hT
        exact h _ T ht (by omega)) (ha (n/2))
    simpa only [show n/2+(n-n/2) = n by omega] using hh

theorem exact_escape : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (n : ℕ) (L : Flat),
    L ≠ ⊤ → hit L n ≤ C * Real.exp (-c * n) := by
  obtain ⟨C,c,hC,hc,h⟩ := escape_rank (flatRank ⊤)
  exact ⟨C,c,hC,hc,fun n L hL => h n L hL (flatRank_lt (lt_top_iff_ne_top.mpr hL)).le⟩

end OMA.BurauProof

namespace OMA.BurauProof

open Polynomial Matrix OMA.S_arxiv_2402_06771

abbrev Coordinates := Fin 2 × Fin 2
abbrev Choice5 (n : ℕ) := W n × (Coordinates → W n)

noncomputable def zgen (b : Bool) : Matrix (Fin 2) (Fin 2) (Polynomial ℤ) :=
  if b then !![-X,1;0,1] else !![1,0;X,-X]

noncomputable def zprod (l : List Bool) := (l.map zgen).prod

noncomputable def liftZ : Polynomial ℤ →+* Polynomial ℂ := mapRingHom (Int.castRingHom ℂ)

theorem lift_zgen (b : Bool) : liftZ.mapMatrix (zgen b) = gen b := by
  apply Matrix.ext
  intro i j
  cases b <;> fin_cases i <;> fin_cases j <;> simp [liftZ, zgen, gen, burauGenerator]

theorem lift_zprod (l : List Bool) : liftZ.mapMatrix (zprod l) = wordProduct l := by
  induction l with
  | nil => simp [zprod, wordProduct]
  | cons b l ih =>
    change liftZ.mapMatrix (zgen b * zprod l) = gen b * wordProduct l
    rw [map_mul, lift_zgen, ih]

theorem zdeg (l : List Bool) (i j : Fin 2) : ((zprod l) i j).natDegree ≤ l.length := by
  have hg (b : Bool) (a c : Fin 2) : ((zgen b) a c).natDegree ≤ 1 := by
    cases b <;> fin_cases a <;> fin_cases c <;> simp [zgen]
  induction l generalizing i j with
  | nil =>
    fin_cases i <;> fin_cases j <;> simp [zprod]
  | cons b l ih =>
    change ((zgen b * zprod l) i j).natDegree ≤ l.length+1
    rw [Matrix.mul_apply]
    apply natDegree_sum_le_of_forall_le
    intro k _
    exact (natDegree_mul_le).trans (by linarith [hg b i k, ih k j])

noncomputable def zmat {n} (w : W n) := zprod (List.ofFn w)

noncomputable def frameMat {n} (d : Choice5 n) : Matrix Coordinates Coordinates (Polynomial ℤ) :=
  fun k j => zmat (d.2 k) j.1 j.2 - zmat d.1 j.1 j.2

noncomputable def frame {n} (d : Choice5 n) : Polynomial ℤ := (frameMat d).det

theorem frame_degree {n} (d : Choice5 n) : (frame d).natDegree ≤ 4*n := by
  have hd (w : W n) (i j : Fin 2) : (zmat w i j).natDegree ≤ n := by
    simpa [zmat] using zdeg (List.ofFn w) i j
  have hf (i j) : ((frameMat d) i j).natDegree ≤ n :=
    natDegree_sub_le _ _ |>.trans (max_le (hd _ _ _) (hd _ _ _))
  rw [frame, Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro e _
  apply (natDegree_smul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _ : Coordinates, n := Finset.sum_le_sum (fun i _ => hf _ _)
    _ = 4*n := by simp [Coordinates, Nat.mul_comm]

noncomputable def Mframe {n} (d : Choice5 n) (z : ℂ) : Matrix Coordinates Coordinates ℂ :=
  fun i j => pm (d.2 i) z j.1 j.2 - pm d.1 z j.1 j.2

theorem integer_pm {n} (w : W n) (z : ℂ) (i j : Fin 2) :
    (liftZ (zmat w i j)).eval z = pm w z i j := by
  have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) (Polynomial ℂ) => (A i j).eval z)
    (lift_zprod (List.ofFn w))
  exact h

theorem frame_eval {n} (d : Choice5 n) (z : ℂ) :
    (liftZ (frame d)).eval z = (Mframe d z).det := by
  let φ := (evalRingHom z).comp liftZ
  change φ (frameMat d).det = _
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  change ((liftZ (zmat (d.2 i) j.1 j.2 - zmat d.1 j.1 j.2)).eval z) = _
  rw [map_sub, eval_sub, integer_pm, integer_pm]
  rfl

theorem card_five (n : ℕ) : Fintype.card (Choice5 n) = 32^n := by
  simp [Choice5, Coordinates, W]
  calc
    2^n * (2^n)^4 = (2^n)^5 := by ring
    _ = (2^5)^n := by rw [← pow_mul, ← pow_mul, Nat.mul_comm n]
    _ = _ := rfl

noncomputable def frameRoots {n} (d : Choice5 n) : Finset ℂ := (liftZ (frame d)).roots.toFinset

theorem roots_card {n} (d : Choice5 n) : (frameRoots d).card ≤ 4*n := by
  apply (Multiset.toFinset_card_le _).trans
  apply (Polynomial.card_roots' _).trans
  exact (natDegree_map_le).trans (frame_degree d)

theorem root_product_lower (p : Polynomial ℤ) (hp : p ≠ 0) (z : ℂ)
    {r : ℝ} (hr : 0 ≤ r) (hd : ∀ x ∈ (liftZ p).roots, r ≤ ‖z-x‖) :
    r^(liftZ p).roots.card ≤ ‖(liftZ p).eval z‖ := by
  have hf : (liftZ p).leadingCoeff = (p.leadingCoeff : ℂ) :=
    Polynomial.leadingCoeff_map_of_injective (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective) _
  have hZ : 1 ≤ ‖(liftZ p).leadingCoeff‖ := by
    rw [hf, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hp)
  rw [(IsAlgClosed.splits _).eval_eq_prod_roots z, norm_mul]
  have hprod (s : Multiset ℂ) (h : ∀ x ∈ s, r ≤ ‖z-x‖) :
      r^s.card ≤ ‖(s.map (fun x => z-x)).prod‖ := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih =>
      simp only [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact mul_le_mul (h x (by simp)) (ih fun y hy => h y (by simp [hy]))
        (pow_nonneg hr _) (norm_nonneg _)
  exact (hprod _ hd).trans (le_mul_of_one_le_left (norm_nonneg _) hZ)

end OMA.BurauProof

namespace OMA.BurauProof

open MeasureTheory Set Filter Polynomial Metric
open scoped ENNReal NNReal Topology

noncomputable def rad (n : ℕ) : ℝ := (1/16:ℝ)^n

noncomputable def badArea (n : ℕ) : Set ℂ :=
  ⋃ d : Choice5 n, ⋃ x ∈ frameRoots d, ball x (rad n)

theorem rad_pos (n : ℕ) : 0 < rad n := pow_pos (by norm_num) _
theorem rad_le (n : ℕ) : rad n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

theorem ball_mass (x : ℂ) (n : ℕ) :
    volume (ball x (rad n)) = ENNReal.ofReal ((rad n)^2 * Real.pi) := by
  rw [Complex.volume_ball, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (rad_pos n).le,
    ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

theorem area_bound (n : ℕ) :
    volume (badArea n) ≤ ENNReal.ofReal ((4*Real.pi) * ((n:ℝ) * (1/8:ℝ)^n)) := by
  have hr : 0 ≤ (rad n)^2 * Real.pi := by positivity
  let A := ENNReal.ofReal ((rad n)^2 * Real.pi)
  have hi (d : Choice5 n) : volume (⋃ x ∈ frameRoots d, ball x (rad n)) ≤ (4*n) • A := by
    apply (measure_biUnion_finset_le _ _).trans
    simp only [ball_mass, Finset.sum_const]
    exact nsmul_le_nsmul_left (show 0 ≤ A from zero_le) (roots_card d)
  have he : (32:ℝ)^n * (rad n)^2 = (1/8:ℝ)^n := by
    unfold rad
    rw [← pow_mul, Nat.mul_comm n 2, pow_mul, ← mul_pow]
    norm_num
  calc
    volume (badArea n) ≤ ∑ d : Choice5 n, volume (⋃ x ∈ frameRoots d, ball x (rad n)) :=
      measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : Choice5 n, (4*n) • A := Finset.sum_le_sum (fun i _ => hi i)
    _ = ENNReal.ofReal ((32:ℝ)^n * ((4*n:ℝ) * ((rad n)^2 * Real.pi))) := by
      rw [Finset.sum_const, Finset.card_univ, card_five]
      simp [A, nsmul_eq_mul, ENNReal.ofReal_mul, ENNReal.ofReal_pow]
    _ = _ := by congr 1; rw [← he]; ring

theorem good_area : ∀ᵐ z : ℂ, ∀ᶠ n in atTop, z ∉ badArea n := by
  apply ae_eventually_notMem
  apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum area_bound)
  apply Summable.tsum_ofReal_ne_top
  apply Summable.mul_left
  simpa using summable_norm_pow_mul_geometric_of_norm_lt_one 1 (r := (1/8:ℝ)) (by norm_num)

theorem good_separation {n : ℕ} {z : ℂ} (hg : z ∉ badArea n) (d : Choice5 n) (h : frame d ≠ 0) :
    (rad n)^(4*n) ≤ ‖(Mframe d z).det‖ := by
  rw [← frame_eval]
  have hcard : (liftZ (frame d)).roots.card ≤ 4*n :=
    (card_roots' _).trans (natDegree_map_le.trans (frame_degree d))
  apply (pow_le_pow_of_le_one (rad_pos n).le (rad_le n) hcard).trans
  apply root_product_lower _ h _ (rad_pos n).le
  intro x hx
  by_contra! hh
  apply hg
  refine Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨?_,?_⟩⟩⟩
  · exact Multiset.mem_toFinset.mpr hx
  · simpa [Metric.mem_ball, dist_eq_norm] using hh

end OMA.BurauProof

namespace OMA.BurauProof

open Matrix Polynomial OMA.S_arxiv_2402_06771
open scoped Matrix.Norms.Frobenius

theorem frob_sq (M : Mat) : ‖M‖^2 = ∑ i, ∑ j, ‖M i j‖^2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two]

theorem entry_bound (M : Mat) (i j : Fin 2) : ‖M i j‖ ≤ ‖M‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [frob_sq]
  exact (Finset.single_le_sum (f := fun j => ‖M i j‖^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, ‖M i j‖^2)
      (fun _ _ => by positivity) (Finset.mem_univ i))

theorem big_entry (M : Mat) : ∃ i j, ‖M‖ ≤ 2*‖M i j‖ := by
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (fun k : Coordinates => ‖M k.1 k.2‖)
    Finset.univ_nonempty
  refine ⟨k.1,k.2,(sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_⟩
  rw [frob_sq]
  calc
    _ ≤ ∑ _ : Fin 2, ∑ _ : Fin 2, ‖M k.1 k.2‖^2 := by
      gcongr with i _ j _
      exact hk (i,j) (Finset.mem_univ _)
    _ = _ := by simp; ring

noncomputable def coefBound (z : ℂ) : ℝ :=
  2 + ‖(gen true).map (eval z)‖ + ‖(gen false).map (eval z)‖

theorem coef_two (z : ℂ) : 2 ≤ coefBound z := by
  unfold coefBound
  linarith [norm_nonneg ((gen true).map (eval z)), norm_nonneg ((gen false).map (eval z))]

theorem norm_word_upper (l : List Bool) (z : ℂ) :
    ‖(wordProduct l).map (eval z)‖ ≤ (coefBound z)^(l.length+1) := by
  have hgen (b : Bool) : ‖(gen b).map (eval z)‖ ≤ coefBound z := by
    cases b <;> unfold coefBound <;>
      linarith [norm_nonneg ((gen true).map (eval z)), norm_nonneg ((gen false).map (eval z))]
  induction l with
  | nil =>
    apply le_trans _ (by simpa using coef_two z)
    change ‖(evalRingHom z).mapMatrix (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℂ))‖ ≤ 2
    rw [map_one]
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [frob_sq]
    norm_num [Fin.sum_univ_two]
  | cons b l ih =>
    change ‖(evalRingHom z).mapMatrix (gen b * wordProduct l)‖ ≤ _
    rw [map_mul]
    apply (Matrix.frobenius_norm_mul _ _).trans
    rw [List.length_cons, pow_succ']
    exact mul_le_mul (hgen b) ih (norm_nonneg _) (by linarith [coef_two z])

noncomputable def frameBound (z : ℂ) (n : ℕ) : ℝ := 2 * (coefBound z)^(n+1)
noncomputable def width (z : ℂ) (n : ℕ) : ℝ := (rad n)^(4*n) / (100*(frameBound z n)^3)

theorem frameBound_pos (z : ℂ) (n : ℕ) : 0 < frameBound z n := by
  have h : 0 < coefBound z := by linarith [coef_two z]
  unfold frameBound
  positivity

theorem width_pos (z : ℂ) (n : ℕ) : 0 < width z n := by
  have := rad_pos n
  have := frameBound_pos z n
  unfold width
  positivity

theorem Mframe_bound {n} (d : Choice5 n) (z : ℂ) (i j : Coordinates) :
    ‖Mframe d z i j‖ ≤ frameBound z n := by
  have h (w : W n) : ‖pm w z j.1 j.2‖ ≤ (coefBound z)^(n+1) :=
    (entry_bound _ _ _).trans (by simpa [pm] using norm_word_upper (List.ofFn w) z)
  exact (norm_sub_le _ _).trans (by dsimp [frameBound]; linarith [h (d.2 i),h d.1])

theorem det_one_column (A : Matrix Coordinates Coordinates ℂ) (j : Coordinates)
    {B d : ℝ} (_hB : 0 ≤ B) (hd : 0 ≤ d) (hj : ∀ i, ‖A i j‖ ≤ d)
    (ho : ∀ i k, k ≠ j → ‖A i k‖ ≤ B) : ‖A.det‖ ≤ 24 * (d*B^3) := by
  classical
  rw [Matrix.det_apply]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Equiv.Perm Coordinates, d*B^3 := by
      apply Finset.sum_le_sum
      intro e _
      rw [norm_units_zsmul, norm_prod,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      apply mul_le_mul (hj _) _ (by positivity) hd
      calc
        _ ≤ ∏ _ ∈ Finset.univ.erase j, B := by
          apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
          intro k hk
          exact ho _ k (Finset.ne_of_mem_erase hk)
        _ = _ := by norm_num [Finset.card_erase_of_mem, Coordinates]
    _ = _ := by norm_num [Fintype.card_perm, Coordinates, Nat.factorial, nsmul_eq_mul]

noncomputable def functional (v : Coordinates → ℂ) (M : Mat) : ℂ :=
  ∑ i, M i.1 i.2 * v i

theorem tested_frame {n} (d : Choice5 n) (z : ℂ) (v : Coordinates → ℂ) (i : Coordinates) :
    (Mframe d z *ᵥ v) i = functional v (pm (d.2 i) z) - functional v (pm d.1 z) := by
  simp [Matrix.mulVec, dotProduct, Mframe, functional, sub_mul, Finset.sum_sub_distrib]

theorem cramer_column (M : Matrix Coordinates Coordinates ℂ) (v : Coordinates → ℂ) (j) :
    (M.updateCol j (M *ᵥ v)).det = M.det * v j := by
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
    Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

theorem frame_vanish {n} {z : ℂ} (hg : z ∉ badArea n)
    (d : Choice5 n) (v : Coordinates → ℂ) (j : Coordinates) (hj : v j ≠ 0) (c : ℂ)
    (h0 : ‖functional v (pm d.1 z) - c‖ ≤ width z n * ‖v j‖)
    (h : ∀ i, ‖functional v (pm (d.2 i) z) - c‖ ≤ width z n * ‖v j‖) :
    frame d = 0 := by
  by_contra hn
  let M := Mframe d z
  have hv := norm_pos_iff.mpr hj
  have hδ := width_pos z n
  have hB := frameBound_pos z n
  have hr := pow_pos (rad_pos n) (4*n)
  have ht (i) : ‖(M *ᵥ v) i‖ ≤ 2*width z n*‖v j‖ := by
    rw [show (M *ᵥ v) i = _ from tested_frame d z v i,
      show functional v (pm (d.2 i) z) - functional v (pm d.1 z) =
        (functional v (pm (d.2 i) z)-c) - (functional v (pm d.1 z)-c) by ring]
    exact (norm_sub_le _ _).trans (by linarith [h i])
  have H := det_one_column (M.updateCol j (M *ᵥ v)) j hB.le
    (show 0 ≤ 2*width z n*‖v j‖ by positivity)
    (fun i => by simpa only [Matrix.updateCol_self] using ht i)
    (fun i k hk => by simpa only [Matrix.updateCol_ne hk] using Mframe_bound d z i k)
  rw [cramer_column, norm_mul] at H
  have he : 24 * (2*width z n*‖v j‖*frameBound z n^3) =
      ((48:ℝ)/100) * ((rad n)^(4*n) * ‖v j‖) := by
    unfold width
    field_simp [ne_of_gt hB]
    ring
  rw [he] at H
  have H' := mul_le_mul_of_nonneg_right (good_separation hg d hn) hv.le
  change (rad n)^(4*n)*‖v j‖ ≤ ‖M.det‖*‖v j‖ at H'
  linarith [mul_pos hr hv]

end OMA.BurauProof

namespace OMA.BurauProof

open Classical Matrix Module Submodule Filter MeasureTheory

def vectorize : Mat ≃ₗ[ℂ] (Coordinates → ℂ) where
  toFun M i := M i.1 i.2
  invFun v i j := v (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem wordset_flat {n : ℕ} (S : Set (W n)) (hS : ∀ d : Choice5 n,
    d.1 ∈ S → (∀ i, d.2 i ∈ S) → (Mframe d (-1)).det = 0) :
    ∃ L : Flat, L ≠ ⊤ ∧ ∀ w ∈ S, (sgWord w).1 ∈ L := by
  classical
  by_cases hne : S.Nonempty
  case neg =>
    exact ⟨⊥, bot_ne_top, fun w hw => (hne ⟨w,hw⟩).elim⟩
  obtain ⟨a,ha⟩ := hne
  let val (w : S) := vectorize ((sgWord w.1).1 - (sgWord a).1)
  let V := span ℂ (Set.range val)
  have hV : V ≠ ⊤ := by
    intro htop
    obtain ⟨I,b,hb,hspan,hli⟩ := exists_linearIndependent' ℂ val
    let : Finite I := Finite.of_injective b hb
    let := Fintype.ofFinite I
    let basis := Basis.mk hli (show ⊤ ≤ span ℂ (Set.range (val ∘ b)) by rw [hspan]; exact htop.ge)
    have hcard : Fintype.card Coordinates = Fintype.card I := by
      simpa using (Module.finrank_eq_card_basis basis)
    obtain ⟨e⟩ := Fintype.card_eq.mp hcard
    let d : Choice5 n := (a, fun i => (b (e i)).1)
    have hrow : LinearIndependent ℂ (Mframe d (-1)).row := hli.comp e e.injective
    have hunit := Matrix.linearIndependent_rows_iff_isUnit.mp hrow
    have hd := hS d ha (fun i => (b (e i)).2)
    exact (hunit.map (Matrix.detMonoidHom : Matrix Coordinates Coordinates ℂ →* ℂ)).ne_zero hd
  let U := V.comap vectorize.toLinearMap
  let L := AffineSubspace.mk' (sgWord a).1 U
  refine ⟨L, ?_, ?_⟩
  · intro ht
    apply hV
    have hh := congrArg AffineSubspace.direction ht
    rw [AffineSubspace.direction_top, AffineSubspace.direction_mk'] at hh
    apply top_unique
    intro x _
    have hx : vectorize.symm x ∈ U := hh.symm ▸ Submodule.mem_top
    change vectorize (vectorize.symm x) ∈ V at hx
    simpa using hx
  · intro w hw
    exact Submodule.subset_span ⟨⟨w,hw⟩,rfl⟩

noncomputable def tubeEvent {n : ℕ} (z : ℂ) (v : Coordinates → ℂ) (j : Coordinates) (c : ℂ) :
    Set (W n) := {w | ‖functional v (pm w z) - c‖ ≤ width z n * ‖v j‖}

theorem tube_escape : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᵐ z : ℂ,
    ∀ᶠ n in atTop, ∀ (v : Coordinates → ℂ) (j : Coordinates), v j ≠ 0 →
    ∀ offset : ℂ, av (fun w : W n => mark (w ∈ tubeEvent z v j offset)) ≤ C*Real.exp (-c*n) := by
  obtain ⟨C,c,hC,hc,he⟩ := exact_escape
  refine ⟨C,c,hC,hc,?_⟩
  filter_upwards [good_area] with z hz
  filter_upwards [hz] with n hn
  intro v j hj offset
  let S : Set (W n) := tubeEvent z v j offset
  obtain ⟨L,hL,h⟩ := wordset_flat S (by
    intro d ha hb
    rw [← frame_eval, frame_vanish hn d v j hj offset ha hb, map_zero, Polynomial.eval_zero])
  apply le_trans _ (he n L hL)
  apply av_mono
  intro w
  by_cases hw : w ∈ S
  · change mark (w ∈ S) ≤ mark ((sgWord w).1 ∈ L)
    simp [mark, hw, h w hw]
  · change mark (w ∈ S) ≤ _
    rw [mark, if_neg hw]
    exact (mark_bounds _).1

theorem width_cost (z : ℂ) : ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ,
    -D * ((n:ℝ)+1)^2 ≤ Real.log (width z n / 4) := by
  let a := -Real.log (1/16:ℝ)
  let b := Real.log 100 + Real.log 4 + 3 * Real.log 2
  let c := 3 * Real.log (coefBound z)
  have ha : 0 < a := neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hc : 0 ≤ c := by
    apply mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [coef_two z]))
  refine ⟨4*a+b+c,by positivity,?_⟩
  intro n
  have hC : 0 < coefBound z := by linarith [coef_two z]
  have hB := frameBound_pos z n
  have hr := rad_pos n
  have hδ := width_pos z n
  have he : Real.log (width z n/4) = -(4*a*(n:ℝ)^2 + b + c*((n:ℝ)+1)) := by
    rw [Real.log_div hδ.ne' (by norm_num)]
    unfold width
    rw [Real.log_div (pow_pos hr _).ne' (by positivity), Real.log_pow,
      Real.log_mul (by norm_num) (pow_pos hB _).ne', Real.log_pow]
    unfold rad frameBound
    rw [Real.log_pow, Real.log_mul (by norm_num) (pow_pos hC _).ne', Real.log_pow]
    push_cast
    dsimp [a,b,c]
    ring
  rw [he]
  have hN : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have h1 : (1:ℝ) ≤ ((n:ℝ)+1)^2 := by nlinarith [sq_nonneg (n:ℝ)]
  have h2 : ((n:ℝ)+1) ≤ ((n:ℝ)+1)^2 := by nlinarith [sq_nonneg (n:ℝ)]
  have h3 : (n:ℝ)^2 ≤ ((n:ℝ)+1)^2 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) hb, mul_nonneg (sub_nonneg.mpr h2) hc,
    mul_nonneg (sub_nonneg.mpr h3) ha.le]

end OMA.BurauProof

namespace OMA.BurauProof

open Classical MeasureTheory Set Filter OMA.S_arxiv_2402_06771
open scoped ENNReal Topology

theorem prefix_event {n : ℕ} (P : W n → Prop) :
    fairWord {w | P (prefixWord n w)} = ENNReal.ofReal (av (fun w => mark (P w))) := by
  let S := {w | P (prefixWord n w)}
  have hs : MeasurableSet S :=
    (MeasurableSet.of_discrete (s := {a : W n | P a})).preimage (measurable_prefix n)
  have he : (fun w => mark (P (prefixWord n w))) = S.indicator (fun _ => (1:ℝ)) := by
    funext w
    simp [S, Set.indicator, mark]
  rw [← integral_prefix, he]
  change fairWord S = ENNReal.ofReal (∫ w, S.indicator 1 w ∂fairWord)
  rw [integral_indicator_one hs, ofReal_measureReal]

theorem exp_conditional {B η : ℝ} (hB : 0 < B) (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ ∀ n (f : W n → ℝ), (∀ w, |f w| ≤ B) →
      av f ≤ -η → av (fun w => Real.exp (t * f w)) ≤ Real.exp (-t*η/2) := by
  let t := min (1/B) (η/(2*B^2))
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have h1 : t*B ≤ 1 := (le_div_iff₀ hB).mp (min_le_left _ _)
  have h2 : t*(2*B^2) ≤ η := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨t,ht,?_⟩
  intro n f hf hav
  have hterm (w : W n) : Real.exp (t * f w) ≤ 1 + t*f w + (t*B)^2 := by
    have hab : |t*f w| ≤ t*B := by
      rw [abs_mul, abs_of_pos ht]
      exact mul_le_mul_of_nonneg_left (hf w) ht.le
    have he := Real.abs_exp_sub_one_sub_id_le (hab.trans h1)
    have hsq : (t*f w)^2 ≤ (t*B)^2 := by
      rw [← sq_abs (t*f w)]
      exact pow_le_pow_left₀ (abs_nonneg _) hab _
    linarith [(le_abs_self (Real.exp (t*f w)-1-t*f w)).trans he]
  apply (av_mono hterm).trans
  simp_rw [av_add, av_const, av_scale]
  apply le_trans _ (Real.add_one_le_exp _)
  nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.le (show av f + η ≤ 0 by linarith),
    mul_nonneg ht.le (sub_nonneg.mpr h2)]

theorem geometric_bound_of_stride (M : ℕ) (hM : 0 < M) (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n)
    {q : ℝ} (hq : 0 < q) (hstep : ∀ n, u (n+M) ≤ q^M * u n) :
    ∃ K : ℝ, ∀ n, u n ≤ K*q^n := by
  let K := ∑ i ∈ Finset.range M, u i / q^i
  refine ⟨K,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < M
    · apply (div_le_iff₀ (pow_pos hq n)).mp
      exact Finset.single_le_sum (f := fun i => u i / q^i)
        (fun i _ => div_nonneg (hu i) (pow_pos hq _).le) (Finset.mem_range.mpr h)
    · have he : n-M+M = n := by omega
      have hh := hstep (n-M)
      rw [he] at hh
      calc
        _ ≤ _ := hh
        _ ≤ q^M * (K*q^(n-M)) := by gcongr; exact ih _ (by omega)
        _ = K*q^n := by rw [← he, Nat.add_sub_cancel, pow_add]; ring

theorem drift_eventually (Y : ∀ n : ℕ, W n → ℝ) (slope : ℝ) {M : ℕ} (hM : 0 < M)
    (s : ∀ n : ℕ, W n → W M → ℝ) {B η : ℝ} (hB : 0 < B) (hη : 0 < η)
    (hstep : ∀ n (a : W n) (b : W M),
      slope * M + Y n a - Y (n+M) (Fin.append a b) ≤ s n a b)
    (hbnd : ∀ n a b, |s n a b| ≤ B) (hmean : ∀ n a, av (s n a) ≤ -η) :
    ∀ᵐ w ∂fairWord, ∀ᶠ n in atTop, slope*n < Y n (prefixWord n w) := by
  obtain ⟨t,ht,htest⟩ := exp_conditional hB hη
  have hMr : 0 < (M:ℝ) := by exact_mod_cast hM
  let q := Real.exp (-t*η/(2*M))
  have hq : 0 < q := Real.exp_pos _
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos ht) hη) (by positivity))
  have hpow : q^M = Real.exp (-t*η/2) := by
    rw [show q = Real.exp (-t*η/(2*M)) by rfl, ← Real.exp_nat_mul]
    congr 1
    field_simp [ne_of_gt hMr]
  let weight (n : ℕ) (a : W n) := Real.exp (t * (slope*n - Y n a))
  let U (n : ℕ) := av (weight n)
  have hU (n : ℕ) : 0 ≤ U n := av_pos (fun _ => (Real.exp_pos _).le)
  have hstride (n : ℕ) : U (n+M) ≤ q^M * U n := by
    change av (weight (n+M)) ≤ q^M * av (weight n)
    rw [av_join, ← av_scale]
    apply av_mono
    intro a
    calc
      _ ≤ av (fun b => weight n a * Real.exp (t * s n a b)) := by
        apply av_mono
        intro b
        unfold weight
        rw [← Real.exp_add, Real.exp_le_exp, Nat.cast_add]
        nlinarith [mul_nonneg ht.le (sub_nonneg.mpr (hstep n a b))]
      _ = weight n a * av (fun b => Real.exp (t * s n a b)) := av_scale _ _
      _ ≤ weight n a * q^M := by
        rw [hpow]
        exact mul_le_mul_of_nonneg_left (htest M (s n a) (hbnd n a) (hmean n a))
          (Real.exp_pos _).le
      _ = q^M * weight n a := mul_comm _ _
  obtain ⟨K,hK⟩ := geometric_bound_of_stride M hM U hU hq hstride
  let bad (n : ℕ) := {w | Y n (prefixWord n w) ≤ slope*n}
  have hbad (n : ℕ) : fairWord (bad n) ≤ ENNReal.ofReal (K*q^n) := by
    change fairWord {w | (fun a => Y n a ≤ slope*n) (prefixWord n w)} ≤ _
    rw [prefix_event (n := n) (fun a => Y n a ≤ slope*n)]
    apply ENNReal.ofReal_le_ofReal
    apply le_trans _ (hK n)
    apply av_mono
    intro a
    change mark (Y n a ≤ slope*n) ≤ Real.exp _
    by_cases h : Y n a ≤ slope*n
    · rw [mark, if_pos h]
      exact Real.one_le_exp (mul_nonneg ht.le (sub_nonneg.mpr h))
    · rw [mark, if_neg h]
      exact (Real.exp_pos _).le
  have hsum := ((summable_geometric_of_lt_one hq.le hq').mul_left K).tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum hbad))]
    with w hw
  exact hw.mono (fun n hn => lt_of_not_ge hn)

end OMA.BurauProof

namespace OMA.BurauProof

open Matrix Polynomial Filter MeasureTheory OMA.S_arxiv_2402_06771
open scoped Matrix.Norms.Frobenius Topology

noncomputable def growth (z : ℂ) := 1 + Real.log (coefBound z) + |Real.log ‖z‖|
noncomputable def logWord (z : ℂ) {n : ℕ} (w : W n) := Real.log ‖pm w z‖
noncomputable def avgWord (z : ℂ) (n : ℕ) := av (fun w : W n => logWord z w)
noncomputable def Lexp (z : ℂ) := limsup (fun n : ℕ => avgWord z n / n) atTop

theorem exponent_limit {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun n : ℕ => avgWord z n / n) atTop (𝓝 (Lexp z)) := by
  obtain ⟨r,hr⟩ := finite_log_limit hz
  change Tendsto (fun n : ℕ => avgWord z n / n) atTop (𝓝 r) at hr
  simpa [Lexp, hr.limsup_eq] using hr

theorem registered_exponent {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun n => averageLogNorm n z) atTop (𝓝 (Lexp z)) := by
  have h (n : ℕ) : averageLogNorm n z = avgWord z n / n := by
    unfold averageLogNorm avgWord logWord
    rw [← integral_prefix]
    simp only [pm, burau_eq_product]
    rfl
  simpa only [h] using exponent_limit hz

theorem logWord_measurable {n} (w : W n) : Measurable (fun z => logWord z w) := by
  have hc : Continuous (fun z => ‖pm w z‖) := by
    simp only [Matrix.frobenius_norm_def, pm, Matrix.map_apply]
    fun_prop (disch := first | positivity | exact Polynomial.continuous _)
  exact Real.measurable_log.comp hc.measurable

theorem Lexp_measurable : Measurable Lexp := by
  apply Measurable.limsup
  intro n
  apply Measurable.div_const
  exact (Finset.measurable_sum _ (fun w _ => logWord_measurable w)).div_const _

theorem growth_pos (z : ℂ) : 0 < growth z := by
  have h := Real.log_nonneg (show 1 ≤ coefBound z by linarith [coef_two z])
  unfold growth
  linarith [abs_nonneg (Real.log ‖z‖)]

theorem logWord_upper (z : ℂ) {n} (w : W n) (hz : z ≠ 0) :
    logWord z w ≤ ((n:ℝ)+1)*Real.log (coefBound z) := by
  have h : ‖pm w z‖ ≤ (coefBound z)^(n+1) := by
    simpa [pm] using norm_word_upper (List.ofFn w) z
  simpa [logWord, Real.log_pow] using Real.log_le_log (pm_norm_pos w hz) h

theorem logWord_abs {z : ℂ} (hz : z ≠ 0) {n} (w : W n) :
    |logWord z w| ≤ ((n:ℝ)+1)*growth z := by
  have h := logWord_upper z w hz
  have hl := pm_log_lower w hz
  change (n:ℝ) * (Real.log ‖z‖ / 2) ≤ logWord z w at hl
  have hC := Real.log_nonneg (show 1 ≤ coefBound z by linarith [coef_two z])
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hlog := abs_nonneg (Real.log ‖z‖)
  unfold growth
  apply abs_le.mpr
  constructor
  · nlinarith [mul_nonneg hn hC, mul_nonneg hn hlog,
      mul_nonneg hn (show 0 ≤ Real.log ‖z‖ + |Real.log ‖z‖| by linarith [neg_abs_le (Real.log ‖z‖)])]
  · nlinarith [mul_nonneg hn hlog]

theorem adj_norm (M : Mat) : ‖M.adjugate‖ = ‖M‖ := by
  have hh : ‖M.adjugate‖^2 = ‖M‖^2 := by
    rw [frob_sq, frob_sq, Matrix.adjugate_fin_two]
    simp [Fin.sum_univ_two]
    ring
  nlinarith [norm_nonneg M, norm_nonneg M.adjugate]

theorem norm_increment {z : ℂ} (hz : z ≠ 0) (X : Mat) (hx : 0 < ‖X‖) {n} (w : W n) :
    |Real.log ‖X * pm w z‖ - Real.log ‖X‖| ≤ ((n:ℝ)+1)*growth z := by
  let Y := pm w z
  have hY : 0 < ‖Y‖ := pm_norm_pos w hz
  have hd : ‖Y.det‖ = ‖z‖^n := by simp [Y, pm_det]
  have hdet : 0 < ‖Y.det‖ := hd ▸ pow_pos (norm_pos_iff.mpr hz) _
  have ha : (X*Y)*Y.adjugate = Y.det • X := by
    rw [mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, mul_one]
  have hbound := Matrix.frobenius_norm_mul (X*Y) Y.adjugate
  rw [ha, norm_smul, adj_norm] at hbound
  have hxy : 0 < ‖X*Y‖ := pos_of_mul_pos_left ((mul_pos hdet hx).trans_le hbound) hY.le
  have hu := Real.log_le_log hxy (Matrix.frobenius_norm_mul X Y)
  have hl := Real.log_le_log (mul_pos hdet hx) hbound
  rw [Real.log_mul hx.ne' hY.ne'] at hu
  rw [Real.log_mul hdet.ne' hx.ne', Real.log_mul hxy.ne' hY.ne', hd, Real.log_pow] at hl
  have h := logWord_upper z w hz
  change Real.log ‖Y‖ ≤ _ at h
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hlog := abs_nonneg (Real.log ‖z‖)
  change |Real.log ‖X*Y‖ - Real.log ‖X‖| ≤ _
  unfold growth
  apply abs_le.mpr
  constructor
  · nlinarith [mul_nonneg hn (show 0 ≤ Real.log ‖z‖ + |Real.log ‖z‖| by linarith [neg_abs_le (Real.log ‖z‖)])]
  · nlinarith [mul_nonneg hn hlog]

theorem entry_functional (X Y S : Mat) (r s : Fin 2) :
    functional (fun i : Coordinates => X r i.1 * Y i.2 s) S = ((X*S)*Y) r s := by
  simp [functional, Fintype.sum_prod_type, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem bridge_lower {k : ℕ} (z : ℂ) (X Y : Mat) (hx : 0 < ‖X‖) (hy : 0 < ‖Y‖) :
    ∃ (v : Coordinates → ℂ) (j : Coordinates), v j ≠ 0 ∧ ∀ s : W k,
      s ∉ tubeEvent z v j 0 →
      Real.log (width z k / 4) + Real.log ‖X‖ + Real.log ‖Y‖ ≤ Real.log ‖(X * pm s z) * Y‖ := by
  obtain ⟨r,i,hr⟩ := big_entry X
  obtain ⟨j,c,hc⟩ := big_entry Y
  have hi : 0 < ‖X r i‖ := by linarith
  have hj : 0 < ‖Y j c‖ := by linarith
  let v (k : Coordinates) := X r k.1 * Y k.2 c
  refine ⟨v,(i,j),mul_ne_zero (norm_pos_iff.mp hi) (norm_pos_iff.mp hj),?_⟩
  intro b hb
  have he := lt_of_not_ge (show ¬ ‖functional v (pm b z) - 0‖ ≤ width z k * ‖v (i,j)‖ from hb)
  simp only [v, sub_zero, entry_functional, norm_mul] at he
  have hw := width_pos z k
  rw [← Real.log_mul (div_pos hw (by norm_num)).ne' hx.ne',
    ← Real.log_mul (mul_pos (div_pos hw (by norm_num)) hx).ne' hy.ne']
  apply Real.log_le_log (by positivity)
  apply le_trans _ (he.le.trans (entry_bound _ _ _))
  have hprod := mul_le_mul hr hc hy.le (by positivity)
  nlinarith [mul_nonneg hw.le (sub_nonneg.mpr hprod)]

end OMA.BurauProof

namespace OMA.BurauProof

open Classical Matrix Filter MeasureTheory OMA.S_arxiv_2402_06771
open scoped Matrix.Norms.Frobenius Topology

def tubeBound (z : ℂ) (k : ℕ) (p : ℝ) : Prop :=
  ∀ (v : Coordinates → ℂ) (j : Coordinates), v j ≠ 0 → ∀ c : ℂ,
    av (fun s : W k => mark (s ∈ tubeEvent z v j c)) ≤ p

theorem av_sub {n} (f g : W n → ℝ) : av (fun w => f w - g w) = av f - av g := by
  simp [av, Finset.sum_sub_distrib, sub_div]

theorem bridge_mean {z : ℂ} (hz : z ≠ 0) {k : ℕ} {p D : ℝ} (hD : 0 < D)
    (hδ : -D*((k:ℝ)+1)^2 ≤ Real.log (width z k/4)) (ht : tubeBound z k p)
    (l : ℕ) {m : ℕ} (a : W m) :
    avgWord z l - D*((k:ℝ)+1)^2 - (2*((k:ℝ)+l+1)*growth z)*p ≤
      av (fun u : W (k+l) => logWord z (Fin.append a u) - logWord z a) := by
  let T := 2*((k:ℝ)+l+1)*growth z
  have hG := growth_pos z
  have hT : 0 ≤ T := by dsimp [T]; positivity
  let gain (s : W k) (b : W l) := logWord z (Fin.append a (Fin.append s b)) - logWord z a
  have hgain (b : W l) :
      logWord z b - D*((k:ℝ)+1)^2 - T*p ≤ av (fun s : W k => gain s b) := by
    obtain ⟨v,j,hj,hmix⟩ := bridge_lower (k := k) z (pm a z) (pm b z) (pm_norm_pos _ hz) (pm_norm_pos _ hz)
    let bad (s : W k) := mark (s ∈ tubeEvent z v j 0)
    calc
      _ ≤ logWord z b - D*((k:ℝ)+1)^2 - T*av bad := by
        gcongr
        exact ht v j hj 0
      _ = av (fun s : W k => (logWord z b - D*((k:ℝ)+1)^2) - T*bad s) := by
        rw [av_sub, av_const, av_scale]
      _ ≤ _ := by
        apply av_mono
        intro s
        by_cases h : s ∈ tubeEvent z v j 0
        · have hinc := (abs_le.mp (norm_increment hz (pm a z) (pm_norm_pos a hz) (Fin.append s b))).1
          have hgain' : -(((k:ℝ)+l+1)*growth z) ≤ gain s b := by
            simpa only [gain, logWord, pm_join, Nat.cast_add, mul_assoc] using hinc
          have hb := (abs_le.mp (logWord_abs hz b)).2
          simp only [bad, mark, if_pos h, mul_one, T]
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hG.le,
            mul_nonneg hD.le (sq_nonneg ((k:ℝ)+1))]
        · have hx := hmix s h
          change _ + Real.log ‖pm a z‖ + Real.log ‖pm b z‖ ≤ _ at hx
          simp only [bad, mark, if_neg h, mul_zero, sub_zero, gain, logWord, pm_join, mul_assoc] at *
          linarith
  rw [av_join (m := k) (n := l), av_comm]
  change avgWord z l - D*((k:ℝ)+1)^2 - T*p ≤ av (fun b : W l => av (fun s : W k => gain s b))
  apply le_trans _ (av_mono hgain)
  rw [av_sub, av_sub, av_const, av_const]
  exact le_rfl

theorem eventually_upper {z : ℂ} (hz : z ≠ 0) {q : ℝ} (hq : Lexp z < q) :
    ∀ᵐ w ∂fairWord, ∀ᶠ n in atTop, logWord z (prefixWord n w) < q*n := by
  obtain ⟨M,hav,hM⟩ := (((exponent_limit hz).eventually_lt_const hq).and
    (eventually_gt_atTop (0:ℕ))).exists
  have hMr : 0 < (M:ℝ) := by exact_mod_cast hM
  have hh : avgWord z M < q*M := (div_lt_iff₀ hMr).mp hav
  let s (u : W M) := -q*M + logWord z u
  have hG := growth_pos z
  have h := drift_eventually (fun _ a => -logWord z a) (-q) hM (fun _ _ u => s u)
    (B := |q| * M + ((M:ℝ)+1)*growth z + 1) (η := q*M-avgWord z M) (by positivity) (sub_pos.mpr hh)
    (by
      intro n a b
      have hb := Real.log_le_log (pm_norm_pos (Fin.append a b) hz)
        (show ‖pm (Fin.append a b) z‖ ≤ ‖pm a z‖*‖pm b z‖ by rw [pm_join]; exact Matrix.frobenius_norm_mul _ _)
      rw [Real.log_mul (pm_norm_pos a hz).ne' (pm_norm_pos b hz).ne'] at hb
      dsimp [s,logWord]
      linarith)
    (by
      intro n a b
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_neg, abs_of_nonneg hMr.le]
      linarith [logWord_abs hz b])
    (by intro n a; simp only [s,av_add,av_const]; change _ + avgWord z M ≤ _; linarith)
  filter_upwards [h] with w hw
  exact hw.mono (fun n hn => by linarith)

theorem decay_to_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.exp (-c*n)) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-c)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))
  exact h.congr (fun n => by rw [← Real.exp_nat_mul, mul_comm])

theorem choose_long {z : ℂ} (hz : z ≠ 0) (k : ℕ) (q D p : ℝ)
    (hq : q+2*growth z*p < Lexp z) :
    ∃ l : ℕ, 0 < l ∧ q*((k:ℝ)+l) <
      avgWord z l - D*((k:ℝ)+1)^2 - 2*((k:ℝ)+l+1)*growth z*p := by
  let s := q + 2*growth z*p
  let t := (s+Lexp z)/2
  have ht : t < Lexp z := by dsimp [t,s]; linarith
  have hts : 0 < t-s := by change 0 < (s+Lexp z)/2-s; change s < Lexp z at hq; linarith
  let K := q*k + D*((k:ℝ)+1)^2 + 2*((k:ℝ)+1)*growth z*p
  obtain ⟨N,hN⟩ := exists_nat_gt (K/(t-s))
  obtain ⟨l,havg,hl,hNl⟩ := (((exponent_limit hz).eventually_const_lt ht).and
    ((eventually_gt_atTop (0:ℕ)).and (eventually_ge_atTop N))).exists
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  have hNl' : (N:ℝ) ≤ l := by exact_mod_cast hNl
  have hK : K < (l:ℝ)*(t-s) :=
    ((div_lt_iff₀ hts).mp hN).trans_le (mul_le_mul_of_nonneg_right hNl' hts.le)
  have hlt := (lt_div_iff₀ hl').mp havg
  dsimp [K,s] at hK
  exact ⟨l,hl,by linarith⟩

theorem eventually_lower {z : ℂ} (hz : z ≠ 0) {C c : ℝ} (hc : 0 < c)
    (he : ∀ᶠ k in atTop, tubeBound z k (C*Real.exp (-c*k))) {q : ℝ} (hq : q < Lexp z) :
    ∀ᵐ w ∂fairWord, ∀ᶠ n in atTop, q*n < logWord z (prefixWord n w) := by
  obtain ⟨D,hD,hcost⟩ := width_cost z
  have hn : Tendsto (fun k : ℕ => q+2*growth z*(C*Real.exp (-c*k))) atTop (𝓝 q) := by
    simpa using (tendsto_const_nhds (x := q)).add (((decay_to_zero hc).const_mul C).const_mul (2*growth z))
  obtain ⟨k,htube,hk⟩ := (he.and (hn.eventually_lt_const hq)).exists
  let p := C * Real.exp (-c*k)
  obtain ⟨l,hl,hs⟩ := choose_long hz k q D p hk
  let M := k+l
  let gain := avgWord z l - D*((k:ℝ)+1)^2 - 2*((k:ℝ)+l+1)*growth z*p
  have hM : 0 < M := by dsimp [M]; omega
  have hgap : q*M < gain := by simpa [M, gain, Nat.cast_add] using hs
  let s (n : ℕ) (a : W n) (u : W M) := q*M - (logWord z (Fin.append a u) - logWord z a)
  have hG := growth_pos z
  apply drift_eventually (fun _ a => logWord z a) q hM s
    (B := |q| * M + ((M:ℝ)+1)*growth z + 1) (η := gain-q*M) (by positivity) (sub_pos.mpr hgap)
  · intro n a b
    dsimp [s]
    linarith
  · intro n a u
    apply (abs_sub _ _).trans
    rw [abs_mul, show |(M:ℝ)| = (M:ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
    have hi := norm_increment hz (pm a z) (pm_norm_pos a hz) u
    rw [← pm_join] at hi
    change |logWord z (Fin.append a u) - logWord z a| ≤ _ at hi
    linarith
  · intro n a
    simp only [s,av_sub,av_const]
    have h := bridge_mean hz hD (hcost k) htube l a
    change gain ≤ _ at h
    rw [av_sub, av_const] at h
    linarith

theorem norm_word_law {z : ℂ} (hz : z ≠ 0) {C c : ℝ} (hc : 0 < c)
    (he : ∀ᶠ k in atTop, tubeBound z k (C*Real.exp (-c*k))) :
    ∀ᵐ w ∂fairWord, Tendsto (fun n => logWord z (prefixWord n w)/n) atTop (𝓝 (Lexp z)) := by
  have hl (q : ℚ) : ∀ᵐ w ∂fairWord, (q:ℝ) < Lexp z →
      ∀ᶠ n in atTop, (q:ℝ)*n < logWord z (prefixWord n w) := by
    by_cases h : (q:ℝ) < Lexp z
    · exact (eventually_lower hz hc he h).mono (fun _ hw _ => hw)
    · exact ae_of_all _ (by simp [h])
  have hu (q : ℚ) : ∀ᵐ w ∂fairWord, Lexp z < (q:ℝ) →
      ∀ᶠ n in atTop, logWord z (prefixWord n w) < (q:ℝ)*n := by
    by_cases h : Lexp z < (q:ℝ)
    · exact (eventually_upper hz h).mono (fun _ hw _ => hw)
    · exact ae_of_all _ (by simp [h])
  filter_upwards [ae_all_iff.mpr hl, ae_all_iff.mpr hu] with w hlo hup
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨q,haq,hq⟩ := exists_rat_btwn ha
    filter_upwards [hlo q hq, eventually_gt_atTop (0:ℕ)] with n hn hn'
    exact haq.trans ((lt_div_iff₀ (by exact_mod_cast hn')).mpr hn)
  · intro a ha
    obtain ⟨q,hq,haq⟩ := exists_rat_btwn ha
    filter_upwards [hup q hq, eventually_gt_atTop (0:ℕ)] with n hn hn'
    exact ((div_lt_iff₀ (by exact_mod_cast hn')).mpr hn).trans haq

end OMA.BurauProof

namespace OMA.BurauProof

open Classical Matrix Polynomial Filter Set MeasureTheory OMA.S_arxiv_2402_06771
open scoped Matrix.Norms.Frobenius Topology ENNReal

noncomputable def numerator {n : ℕ} (w : W n) := (wordProduct (List.ofFn w) - 1).det

theorem numerator_eval {n} (w : W n) (z : ℂ) :
    (numerator w).eval z = 1+(-z)^n - (pm w z 0 0 + pm w z 1 1) := by
  simp [numerator, det_sub_one, det_word, pm]

theorem trace_functional (X S : Mat) :
    functional (fun i : Coordinates => X i.2 i.1) S = (X*S) 0 0 + (X*S) 1 1 := by
  simp [functional, Fintype.sum_prod_type, Matrix.mul_apply, Fin.sum_univ_two]
  ring

noncomputable def smallSuffix (z : ℂ) (k n : ℕ) : Set (ℕ → Bool) :=
  {w | ‖(numerator (prefixWord n w)).eval z‖ < width z k / 2 * ‖pm (prefixWord (n-k) w) z‖}

theorem suffix_measure (z : ℂ) (hz : z ≠ 0) {k n : ℕ} (hkn : k ≤ n) {p : ℝ}
    (ht : tubeBound z k p) : fairWord (smallSuffix z k n) ≤ ENNReal.ofReal p := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hkn
  let P (b : W (m+k)) := ‖(numerator b).eval z‖ < width z k / 2 *
    ‖pm (fun i : Fin m => b (i.castAdd k)) z‖
  have he : smallSuffix z k (m+k) = {w | P (prefixWord (m+k) w)} := by
    ext w
    change (‖(numerator (prefixWord (m+k) w)).eval z‖ < width z k / 2 * ‖pm (prefixWord (m+k-k) w) z‖) ↔ _
    rw [show m+k-k = m by omega]
    rfl
  rw [he, prefix_event P]
  apply ENNReal.ofReal_le_ofReal
  rw [av_join]
  apply le_trans (av_mono (g := fun _ : W m => p) ?_) (av_const m p).le
  intro a
  obtain ⟨r,s,hs⟩ := big_entry (pm a z)
  have hpos := pm_norm_pos a hz
  let v (i : Coordinates) := pm a z i.2 i.1
  have hv : v (s,r) ≠ 0 := norm_pos_iff.mp (by change 0 < ‖pm a z r s‖; linarith)
  let c := 1+(-z)^(m+k)
  apply le_trans _ (ht v (s,r) hv c)
  apply av_mono
  intro b
  by_cases h : P (Fin.append a b)
  · have hh : b ∈ tubeEvent z v (s,r) c := by
      change ‖functional v (pm b z) - c‖ ≤ _
      rw [show functional v (pm b z) = _ from trace_functional (pm a z) (pm b z), norm_sub_rev]
      simp only [P, numerator_eval, pm_join, Fin.append_left] at h
      have hw := width_pos z k
      change _ ≤ width z k * ‖pm a z r s‖
      exact h.le.trans (by nlinarith [mul_nonneg hw.le (sub_nonneg.mpr hs)])
    simp [mark, h, hh]
  · rw [mark, if_neg h]
    exact (mark_bounds _).1

def cubeIndex (n : ℕ) := Nat.nthRoot 3 n

theorem cube_range (n : ℕ) : cubeIndex n ^ 3 ≤ n ∧ n < (cubeIndex n + 1)^3 :=
  ⟨Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide)), Nat.lt_pow_nthRoot_add_one (by decide) n⟩

theorem cube_atTop : Tendsto cubeIndex atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (b^3)] with n hn
  by_contra! h
  have hh := Nat.pow_le_pow_left (show cubeIndex n+1 ≤ b by omega) 3
  exact (cube_range n).2.not_ge (hh.trans hn)

theorem cube_cost : Tendsto (fun n : ℕ => ((cubeIndex n:ℝ)+1)^2/n) atTop (𝓝 0) := by
  have hlarge : Tendsto (fun n => (cubeIndex n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp cube_atTop
  apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) _
    ((tendsto_const_nhds (x := (4:ℝ))).div_atTop hlarge)
  filter_upwards [cube_atTop.eventually_gt_atTop 0] with n hn
  have hk : 1 ≤ (cubeIndex n:ℝ) := by exact_mod_cast hn
  have hr : (cubeIndex n:ℝ)^3 ≤ (n:ℝ) := by exact_mod_cast (cube_range n).1
  have hp : 0 < (cubeIndex n:ℝ) := by linarith
  have hnp : 0 < (n:ℝ) := (pow_pos hp 3).trans_le hr
  rw [div_le_div_iff₀ hnp hp]
  have hh : ((cubeIndex n:ℝ)+1)^2 ≤ (2*(cubeIndex n:ℝ))^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hh)]

theorem eventually_large_suffix {z : ℂ} (hz : z ≠ 0) {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (he : ∀ᶠ k in atTop, tubeBound z k (C*Real.exp (-c*k))) :
    ∀ᵐ w ∂fairWord, ∀ᶠ n in atTop, w ∉ smallSuffix z (cubeIndex n) n := by
  let p (k : ℕ) := C*Real.exp (-c*k)
  let group (k : ℕ) := if tubeBound z k (p k) then
    ⋃ n ∈ Finset.Ico (k^3) ((k+1)^3), smallSuffix z k n else ∅
  have hbound (k : ℕ) : fairWord (group k) ≤ ENNReal.ofReal (((k:ℝ)+1)^3*p k) := by
    by_cases h : tubeBound z k (p k)
    · simp only [group, if_pos h]
      apply (measure_biUnion_finset_le _ _).trans
      calc
        _ ≤ ∑ _ ∈ Finset.Ico (k^3) ((k+1)^3), ENNReal.ofReal (p k) := by
          apply Finset.sum_le_sum
          intro n hn
          have hk : k ≤ k^3 := Nat.le_self_pow (by decide) _
          exact suffix_measure z hz (hk.trans (Finset.mem_Ico.mp hn).1) h
        _ ≤ ((k+1)^3) • ENNReal.ofReal (p k) := by
          rw [Finset.sum_const]
          exact nsmul_le_nsmul_left (show 0 ≤ ENNReal.ofReal (p k) from zero_le) (by simp)
        _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity : 0 ≤ ((k:ℝ)+1)^3)]
          rw [show ((k:ℝ)+1)^3 = (((k+1)^3:ℕ):ℝ) by push_cast; rfl]
          rw [ENNReal.ofReal_natCast, nsmul_eq_mul]
    · simp [group,h]
  let r := Real.exp (-c)
  have hr : 0 < r := Real.exp_pos _
  have hr' : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
  have hs := (summable_pow_mul_geometric_of_norm_lt_one 3 (r := r)
    (by simpa [Real.norm_eq_abs, abs_of_pos hr] using hr')).comp_injective Nat.succ_injective
  have hsum : Summable (fun k : ℕ => ((k:ℝ)+1)^3*p k) := by
    apply ((hs.div_const r).mul_left C).congr
    intro n
    dsimp [p, Function.comp_def]
    rw [pow_succ]
    rw [show Real.exp (-c*(n:ℝ)) = r^n by rw [mul_comm, Real.exp_nat_mul]]
    push_cast
    field_simp [hr.ne']
    ring
  filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top
    (ENNReal.tsum_le_tsum hbound))] with w hw
  filter_upwards [cube_atTop.eventually hw, cube_atTop.eventually he] with n hn ht
  intro hs'
  apply hn
  rw [show group (cubeIndex n) = _ from if_pos (show tubeBound z (cubeIndex n) (p (cubeIndex n)) from ht)]
  simp only [Set.mem_iUnion]
  exact ⟨n, Finset.mem_Ico.mpr (cube_range n), hs'⟩

end OMA.BurauProof

namespace OMA.BurauProof

open Classical Matrix Polynomial Filter MeasureTheory Set OMA.S_arxiv_2402_06771
open scoped Matrix.Norms.Frobenius Topology

noncomputable def numAbs (w : ℕ → Bool) (z : ℂ) (n : ℕ) : ℝ :=
  ‖(numerator (prefixWord n w)).eval z‖
noncomputable def wordNorm (w : ℕ → Bool) (z : ℂ) (n : ℕ) :=
  ‖pm (prefixWord n w) z‖
noncomputable def baseRate (z : ℂ) := max 0 (Real.log ‖z‖)
noncomputable def potSeq (w : ℕ → Bool) (z : ℂ) (n : ℕ) :=
  Real.log (numAbs w z n) / n

theorem prefix_join (w : ℕ → Bool) (m k : ℕ) : prefixWord (m+k) w =
    Fin.append (prefixWord m w) (fun i : Fin k => w (m+i)) := by
  exact Fin.append_castAdd_natAdd.symm

theorem suffix_log {z : ℂ} (hz : z ≠ 0) (w : ℕ → Bool) {D : ℝ} (_hD : 0 < D)
    (hcost : ∀ k : ℕ, -D*((k:ℝ)+1)^2 ≤ Real.log (width z k/4)) {k n : ℕ}
    (hkn : k ≤ n) (hgood : w ∉ smallSuffix z k n) :
    0 < numAbs w z n ∧
      Real.log (wordNorm w z n) - (D+growth z)*((k:ℝ)+1)^2 ≤ Real.log (numAbs w z n) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hkn
  change ¬ numAbs w z (m+k) < width z k/2 * wordNorm w z (m+k-k) at hgood
  have H := le_of_not_gt hgood
  change width z k/2 * wordNorm w z (m+k-k) ≤ numAbs w z (m+k) at H
  rw [show m+k-k = m by omega] at H
  have hw := width_pos z k
  have hx : 0 < wordNorm w z m := pm_norm_pos _ hz
  have H' : width z k/4 * wordNorm w z m ≤ numAbs w z (m+k) :=
    (mul_le_mul_of_nonneg_right (by linarith : width z k/4 ≤ width z k/2) hx.le).trans H
  have hpos := mul_pos (div_pos hw (by norm_num : (0:ℝ)<4)) hx
  refine ⟨hpos.trans_le H',?_⟩
  have hh := Real.log_le_log hpos H'
  rw [Real.log_mul (div_pos hw (by norm_num)).ne' hx.ne'] at hh
  have hi := (abs_le.mp (norm_increment hz (pm (prefixWord m w) z) hx
    (fun i : Fin k => w (m+i)))).2
  rw [← pm_join, ← prefix_join] at hi
  change Real.log (wordNorm w z (m+k)) - Real.log (wordNorm w z m) ≤ _ at hi
  have hk : (k:ℝ)+1 ≤ ((k:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg (k:ℝ)]
  nlinarith [mul_nonneg (growth_pos z).le (sub_nonneg.mpr hk), hcost k]

theorem trace_ineq (M : Mat) : ‖M 0 0 + M 1 1‖ ≤ 2*‖M‖ :=
  (norm_add_le _ _).trans (by linarith [entry_bound M 0 0,entry_bound M 1 1])

theorem numerator_bounds (w : ℕ → Bool) (z : ℂ) (n : ℕ) :
    numAbs w z n ≤ 1+‖z‖^n+2*wordNorm w z n ∧
    1 ≤ numAbs w z n + ‖z‖^n + 2*wordNorm w z n ∧
    ‖z‖^n ≤ numAbs w z n + 1 + 2*wordNorm w z n := by
  let M := pm (prefixWord n w) z
  let a := (-z)^n
  let t := M 0 0 + M 1 1
  have h : numAbs w z n = ‖1+a-t‖ := by rw [numAbs, numerator_eval]
  have ht : ‖t‖ ≤ 2*wordNorm w z n := trace_ineq M
  have ha : ‖a‖ = ‖z‖^n := by simp [a]
  have htri (x y u : ℂ) : ‖x+y-u‖ ≤ ‖x‖+‖y‖+‖u‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have h1 := htri (1:ℂ) a t
  have h2 := htri (1+a-t) t a
  have h3 := htri (1+a-t) t 1
  rw [show 1+a-t+t-a=1 by ring] at h2
  rw [show 1+a-t+t-1=a by ring] at h3
  simp only [← h, ha, norm_one] at h1 h2 h3
  exact ⟨by linarith,by linarith,by linarith⟩

theorem word_rate_upper {z : ℂ} (hz : z ≠ 0) (w : ℕ → Bool) {n : ℕ} (hn : 0 < n)
    (hP : 0 < numAbs w z n) :
    potSeq w z n ≤ Real.log 4 / n + max (Real.log (wordNorm w z n)/n) (baseRate z) := by
  let u := max (Real.log (wordNorm w z n)/n) (baseRate z)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hu : 0 ≤ u := (le_max_left _ _).trans (le_max_right _ _)
  have hb : Real.log ‖z‖ ≤ u := (le_max_right _ _).trans (le_max_right _ _)
  have hw : Real.log (wordNorm w z n) ≤ u*n := (div_le_iff₀ hn').mp (le_max_left _ _)
  have h1 : 1 ≤ Real.exp (u*n) := Real.one_le_exp (mul_nonneg hu hn'.le)
  have h2 : ‖z‖^n ≤ Real.exp (u*n) := by
    rw [← Real.exp_log (pow_pos (norm_pos_iff.mpr hz) n), Real.exp_le_exp, Real.log_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right hb hn'.le
  have h3 : wordNorm w z n ≤ Real.exp (u*n) := by
    rw [← Real.exp_log (show 0 < wordNorm w z n from pm_norm_pos _ hz), Real.exp_le_exp]
    exact hw
  have ha : numAbs w z n ≤ 4*Real.exp (u*n) := by linarith [(numerator_bounds w z n).1]
  have hh := Real.log_le_log hP ha
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hh
  change Real.log (numAbs w z n)/n ≤ Real.log 4/n + u
  rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
  exact hh

theorem dominated_rate {z : ℂ} (hz : z ≠ 0) (w : ℕ → Bool)
    (hnorm : Tendsto (fun n : ℕ => Real.log (wordNorm w z n)/n) atTop (𝓝 (Lexp z)))
    (hL : Lexp z < baseRate z) :
    ∀ᶠ n : ℕ in atTop, Real.exp (baseRate z*n)/4 ≤ numAbs w z n := by
  let b := (Lexp z+baseRate z)/2
  have hb : Lexp z < b := by dsimp [b]; linarith
  have hbd : 0 < baseRate z-b := by dsimp [b]; linarith
  have hx : ∀ᶠ n : ℕ in atTop, wordNorm w z n ≤ Real.exp (b*n) := by
    filter_upwards [hnorm.eventually_lt_const hb, eventually_gt_atTop (0:ℕ)] with n h hn
    rw [← Real.exp_log (show 0 < wordNorm w z n from pm_norm_pos _ hz), Real.exp_le_exp]
    exact ((div_lt_iff₀ (by exact_mod_cast hn)).mp h).le
  have hratio : ∀ᶠ n : ℕ in atTop, wordNorm w z n ≤ Real.exp (baseRate z*n)/8 := by
    filter_upwards [hx, (decay_to_zero hbd).eventually_lt_const (by norm_num : (0:ℝ)<1/8)] with n hn hd
    have H : Real.exp (b*n) = Real.exp (-(baseRate z-b)*n) * Real.exp (baseRate z*n) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [H] at hn
    nlinarith [mul_nonneg (Real.exp_pos (baseRate z*n)).le (sub_nonneg.mpr hd.le)]
  by_cases hr : ‖z‖ < 1
  · have hd : baseRate z = 0 := max_eq_left (Real.log_nonpos (norm_nonneg _) hr.le)
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hr
    filter_upwards [hratio, hpow.eventually_lt_const (by norm_num : (0:ℝ)<1/4)] with n h hp
    simp only [hd, zero_mul, Real.exp_zero] at h ⊢
    linarith [(numerator_bounds w z n).2.1]
  have hr' := le_of_not_gt hr
  have hd : baseRate z = Real.log ‖z‖ := max_eq_right (Real.log_nonneg hr')
  have hpos : 0 < baseRate z := by
    by_contra! hn
    have he : baseRate z = 0 := le_antisymm hn (le_max_left _ _)
    have hzero : Real.log ‖z‖ = 0 := hd.symm.trans he
    have hu : 0 ≤ Lexp z := by
      apply ge_of_tendsto hnorm
      filter_upwards with n
      have h := pm_log_lower (prefixWord n w) hz
      rw [hzero] at h
      simp only [zero_div, mul_zero] at h
      exact div_nonneg h (Nat.cast_nonneg n)
    linarith
  have hp := (decay_to_zero hpos).eventually_lt_const (by norm_num : (0:ℝ)<1/4)
  filter_upwards [hratio,hp] with n h1 h2
  have he : Real.exp (baseRate z*n) = ‖z‖^n := by
    rw [hd, mul_comm, Real.exp_nat_mul, Real.exp_log (norm_pos_iff.mpr hz)]
  have h3 : 1 ≤ Real.exp (baseRate z*n)/4 := by
    have hh := mul_le_mul_of_nonneg_right h2.le (Real.exp_pos (baseRate z*n)).le
    rw [← Real.exp_add, show -baseRate z*n + baseRate z*n = 0 by ring, Real.exp_zero] at hh
    linarith
  have hh := (numerator_bounds w z n).2.2
  rw [← he] at hh
  linarith

end OMA.BurauProof

namespace OMA.BurauProof

open Classical Matrix Polynomial Filter MeasureTheory Set OMA.S_arxiv_2402_06771
open scoped Matrix.Norms.Frobenius Topology

theorem potential_word {z : ℂ} (hz : z ≠ 0) {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (he : ∀ᶠ k in atTop, tubeBound z k (C*Real.exp (-c*k))) :
    ∀ᵐ w ∂fairWord, Tendsto (potSeq w z) atTop (𝓝 (potential Lexp z)) := by
  obtain ⟨D,hD,hcost⟩ := width_cost z
  filter_upwards [norm_word_law hz hc he, eventually_large_suffix hz hC hc he] with w hnorm hag
  change Tendsto (fun n : ℕ => Real.log (wordNorm w z n)/n) atTop (𝓝 (Lexp z)) at hnorm
  have hh : ∀ᶠ n : ℕ in atTop, 0 < numAbs w z n ∧
      Real.log (wordNorm w z n) - (D+growth z)*((cubeIndex n:ℝ)+1)^2 ≤ Real.log (numAbs w z n) := by
    filter_upwards [hag] with n hn
    exact suffix_log hz w hD hcost ((Nat.le_self_pow (by decide) _).trans (cube_range n).1) hn
  have hfour : Tendsto (fun n : ℕ => Real.log 4 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hU : Tendsto (fun n : ℕ => Real.log 4/n + max (Real.log (wordNorm w z n)/n) (baseRate z))
      atTop (𝓝 (potential Lexp z)) := by
    simpa [potential, hz, baseRate] using hfour.add (hnorm.max (tendsto_const_nhds (x := baseRate z)))
  have hup : ∀ᶠ n : ℕ in atTop, potSeq w z n ≤
      Real.log 4/n + max (Real.log (wordNorm w z n)/n) (baseRate z) := by
    filter_upwards [hh, eventually_gt_atTop (0:ℕ)] with n hn hp
    exact word_rate_upper hz w hp hn.1
  rcases le_or_gt (baseRate z) (Lexp z) with hdom | hdom
  · have hc0 := cube_cost.const_mul (D+growth z)
    have hlow : Tendsto (fun n : ℕ => Real.log (wordNorm w z n)/n -
        (D+growth z)*(((cubeIndex n:ℝ)+1)^2/n)) atTop (𝓝 (potential Lexp z)) := by
      rw [potential, if_neg hz, show max (Lexp z) (max 0 (Real.log ‖z‖)) = Lexp z from max_eq_left hdom]
      simpa using hnorm.sub hc0
    apply hlow.squeeze' hU _ hup
    filter_upwards [hh] with n hn
    change _ ≤ Real.log (numAbs w z n)/n
    rw [← mul_div_assoc, ← sub_div]
    exact div_le_div_of_nonneg_right hn.2 (Nat.cast_nonneg n)
  · have hl := dominated_rate hz w hnorm hdom
    have hlow : Tendsto (fun n : ℕ => baseRate z - Real.log 4/n) atTop (𝓝 (potential Lexp z)) := by
      rw [potential, if_neg hz, show max (Lexp z) (max 0 (Real.log ‖z‖)) = baseRate z from max_eq_right hdom.le]
      simpa using (tendsto_const_nhds (x := baseRate z)).sub hfour
    apply hlow.squeeze' hU _ hup
    filter_upwards [hl, eventually_gt_atTop (0:ℕ)] with n hn hp
    have h := Real.log_le_log (div_pos (Real.exp_pos _) (by norm_num)) hn
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h
    change _ ≤ Real.log (numAbs w z n)/n
    have hp' : 0 < (n:ℝ) := by exact_mod_cast hp
    rw [le_div_iff₀ hp', sub_mul, div_mul_cancel₀ _ hp'.ne']
    exact h

theorem potential_measurable : Measurable (potential Lexp) := by
  unfold potential
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (Lexp_measurable.max (measurable_const.max (Real.measurable_log.comp continuous_norm.measurable)))

theorem potSeq_measurable (n : ℕ) : Measurable (fun p : ℂ × (ℕ → Bool) => potSeq p.2 p.1 n) := by
  have h : Measurable (fun a : ℂ × W n => Real.log ‖(numerator a.2).eval a.1‖ / n) := by
    apply measurable_from_prod_countable_left
    intro a
    exact (Real.measurable_log.comp (numerator a).continuous.norm.measurable).div_const _
  exact h.comp (measurable_fst.prodMk ((measurable_prefix n).comp measurable_snd))

theorem word_potential_ae : ∀ᵐ w ∂fairWord, ∀ᵐ z : ℂ,
    Tendsto (potSeq w z) atTop (𝓝 (potential Lexp z)) := by
  obtain ⟨C,c,hC,hc,ht⟩ := tube_escape
  apply (Measure.ae_ae_comm (μ := (volume : Measure ℂ)) (ν := fairWord)
    (p := fun z w => Tendsto (potSeq w z) atTop (𝓝 (potential Lexp z))) ?_).mp
  · filter_upwards [ht, (volume : Measure ℂ).ae_ne 0] with z h hz
    exact potential_word hz hC hc h
  · exact measurableSet_tendsto_fun (fun n => potSeq_measurable n) (potential_measurable.comp measurable_fst)

end OMA.BurauProof

namespace OMA.BurauProof

open Classical Matrix Polynomial Filter MeasureTheory OMA.S_arxiv_2402_06771
open scoped Topology

def extracted {n} (w : W n) (k : ℕ) : Prop :=
  ∃ l : List Bool, l.length + 6*k = n ∧
    wordProduct (List.ofFn w) = (X^(3*k) : Polynomial ℂ) • wordProduct l

noncomputable def score {n} (w : W n) := Nat.findGreatest (extracted w) n

theorem zero_extract {n} (w : W n) : extracted w 0 := ⟨List.ofFn w,by simp,by simp⟩
theorem extract_score {n} (w : W n) : extracted w (score w) :=
  Nat.findGreatest_spec (Nat.zero_le n) (zero_extract w)

theorem keep_extract {m n k} {a : W m} (b : W n) (h : extracted a k) :
    k ≤ score (Fin.append a b) := by
  obtain ⟨l,hl,he⟩ := h
  apply Nat.le_findGreatest (by omega)
  refine ⟨l ++ List.ofFn b,by simp; omega,?_⟩
  rw [List.ofFn_fin_append, wordProduct_append, he, wordProduct_append, smul_mul_assoc]

theorem grow_extract {m k} {a : W m} (h : extracted a k) :
    k+1 ≤ score (Fin.append a mid6) := by
  obtain ⟨l,hl,he⟩ := h
  apply Nat.le_findGreatest (by omega)
  refine ⟨l,by omega,?_⟩
  rw [List.ofFn_fin_append, wordProduct_append, he,
    show List.ofFn mid6 = [true,false,true,false,true,false] by decide, central_block,
    mul_smul_comm, smul_mul_assoc, mul_one, smul_smul, Nat.mul_succ, pow_add, mul_comm]

theorem linear_extract : ∀ᵐ w ∂fairWord, ∀ᶠ n : ℕ in atTop,
    (n:ℝ)/768 < score (prefixWord n w) := by
  let s (b : W 6) := (1/128:ℝ) - mark (b = mid6)
  have hav : av s = -(1/128:ℝ) := by
    unfold s
    rw [av_sub, av_const]
    have hsingle : (∑ w : W 6, mark (w = mid6)) = 1 := by
      rw [Finset.sum_eq_single mid6]
      · simp [mark]
      · intro b _ hb
        simp [mark,hb]
      · simp
    change (1:ℝ)/128 - (∑ w : W 6, mark (w = mid6))/2^6 = _
    rw [hsingle]
    norm_num
  have hh := drift_eventually (fun _ w => (score w:ℝ)) (1/768)
    (show 0 < 6 by decide) (fun _ _ b => s b) (B := 2) (η := 1/128) (by norm_num) (by norm_num) (by
      intro n a b
      by_cases hb : b = mid6
      · subst b
        have h : (score a:ℝ)+1 ≤ score (Fin.append a mid6) := by exact_mod_cast grow_extract (extract_score a)
        simp only [s,mark,if_true]
        norm_num
        linarith
      · have h : (score a:ℝ) ≤ score (Fin.append a b) := by exact_mod_cast keep_extract b (extract_score a)
        simp [s,mark,hb]
        linarith) (by
      intro n a b
      by_cases h : b = mid6 <;> norm_num [s,mark,h]) (fun _ _ => hav.le)
  filter_upwards [hh] with w hw
  exact hw.mono (fun n hn => by linarith)

theorem product_degree (l : List Bool) (i j : Fin 2) :
    ((wordProduct l) i j).natDegree ≤ l.length := by
  have h : wordProduct l i j = liftZ (zprod l i j) := by rw [← lift_zprod]; rfl
  rw [h]
  exact natDegree_map_le.trans (zdeg l i j)

theorem numerator_structure {n} (w : W n) (k : ℕ) (hk : 0 < k) (h : extracted w k) :
    (numerator w).natDegree = n ∧ ‖(numerator w).leadingCoeff‖ = 1 ∧ (numerator w).eval 0 = 1 := by
  obtain ⟨l,hl,hM⟩ := h
  let T := wordProduct l 0 0 + wordProduct l 1 1
  have ht : T.natDegree ≤ l.length := (natDegree_add_le _ _).trans
    (max_le (product_degree l 0 0) (product_degree l 1 1))
  have hnum : numerator w = (-(X:Polynomial ℂ))^n + (1 - X^(3*k)*T) := by
    rw [numerator, det_sub_one, det_word, List.length_ofFn, hM]
    simp [T, smul_eq_mul]
    ring
  have hlow : (1 - X^(3*k)*T).natDegree < n := by
    apply lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt _ _)
    · simp; omega
    · apply lt_of_le_of_lt (natDegree_mul_le)
      simp only [natDegree_X_pow]
      omega
  have hhigh : ((-(X:Polynomial ℂ))^n).natDegree = n := by simp [natDegree_pow]
  have hdom : (1 - X^(3*k)*T).natDegree < ((-(X:Polynomial ℂ))^n).natDegree := by rwa [hhigh]
  rw [hnum, natDegree_add_eq_left_of_natDegree_lt hdom,
    leadingCoeff_add_of_degree_lt' (degree_lt_degree hdom)]
  have hn : n ≠ 0 := by omega
  have hk' : 3*k ≠ 0 := by omega
  simp [hhigh, hn, hk', leadingCoeff_pow]

theorem quad_isMonic : quad.Monic := by unfold quad; monicity; decide
theorem quad_natDegree : quad.natDegree = 2 := by unfold quad; compute_degree!

theorem alex_factor (w : ℕ → Bool) (n : ℕ) :
    numerator (prefixWord n w) = quad * alexander w n := by
  rw [alexander, burau_eq_product]
  change numerator (prefixWord n w) = quad * ((numerator (prefixWord n w)) /ₘ quad)
  obtain ⟨q,hq⟩ := quad_dvd (List.ofFn (prefixWord n w))
  change numerator (prefixWord n w) = quad*q at hq
  rw [hq, mul_divByMonic_cancel_left _ quad_isMonic]

theorem polynomial_entry (l : List Bool) (z : ℂ) (i j : Fin 2) :
    ‖((wordProduct l) i j).eval z‖ ≤ (2*max 1 ‖z‖)^l.length := by
  have hg (b : Bool) (i j : Fin 2) : ‖((gen b) i j).eval z‖ ≤ max 1 ‖z‖ := by
    cases b <;> fin_cases i <;> fin_cases j <;>
      simp [gen, burauGenerator]
  induction l generalizing i j with
  | nil => fin_cases i <;> fin_cases j <;> simp [wordProduct]
  | cons b l ih =>
    change ‖((gen b * wordProduct l) i j).eval z‖ ≤ _
    rw [Matrix.mul_apply, Fin.sum_univ_two, eval_add, eval_mul, eval_mul, List.length_cons, pow_succ']
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    have h0 := mul_le_mul (hg b i 0) (ih 0 j) (norm_nonneg _) (le_trans (by norm_num : (0:ℝ) ≤ 1) (le_max_left _ _))
    have h1 := mul_le_mul (hg b i 1) (ih 1 j) (norm_nonneg _) (le_trans (by norm_num : (0:ℝ) ≤ 1) (le_max_left _ _))
    linarith

noncomputable def rootRadius : ℝ := 8^768

theorem bounded_zeros {n} (w : W n) (hn : 0 < n) {k : ℕ} (hk : n ≤ 768*k)
    (h : extracted w k) {z : ℂ} (hz : rootRadius ≤ ‖z‖) : (numerator w).eval z ≠ 0 := by
  obtain ⟨l,hl,hM⟩ := h
  have h8 : (8:ℝ) ≤ rootRadius := by
    simpa only [pow_one, rootRadius] using
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) (by decide : 1 ≤ 768))
  have h1 : 1 ≤ ‖z‖ := by linarith
  have h4 : (4:ℝ) ≤ ‖z‖^n := by
    apply le_trans _ (show ‖z‖^1 ≤ ‖z‖^n from pow_le_pow_right₀ h1 hn)
    simp; linarith
  have hleft : (8:ℝ)^n ≤ ‖z‖^(3*k) := calc
    (8:ℝ)^n ≤ 8^(768*k) := pow_le_pow_right₀ (by norm_num) hk
    _ = rootRadius^k := pow_mul _ _ _
    _ ≤ ‖z‖^k := pow_le_pow_left₀ (by dsimp [rootRadius]; positivity) hz _
    _ ≤ ‖z‖^(3*k) := pow_le_pow_right₀ h1 (by omega)
  have htwo : 4*(2:ℝ)^l.length ≤ ‖z‖^(3*k) := by
    apply le_trans _ hleft
    have he : (8:ℝ)^n = 4^n * 2^n := by rw [← mul_pow]; norm_num
    rw [he]
    apply mul_le_mul _ (pow_le_pow_right₀ (by norm_num) (show l.length ≤ n by omega)) (by positivity) (by positivity)
    simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hn)
  have hT : ‖(wordProduct l 0 0).eval z + (wordProduct l 1 1).eval z‖ ≤ 2*(2*‖z‖)^l.length := by
    have h0 := polynomial_entry l z 0 0
    have h1' := polynomial_entry l z 1 1
    rw [max_eq_right h1] at h0 h1'
    exact (norm_add_le _ _).trans (by linarith)
  have htrace : pm w z 0 0 + pm w z 1 1 = z^(3*k) *
      ((wordProduct l 0 0).eval z + (wordProduct l 1 1).eval z) := by
    simp [pm, hM, smul_eq_mul, mul_add]
  intro hz0
  rw [numerator_eval, htrace, sub_eq_zero] at hz0
  have hh : ‖(-z)^n‖ ≤ ‖z^(3*k)*((wordProduct l 0 0).eval z + (wordProduct l 1 1).eval z)‖ + 1 := by
    rw [← hz0]
    simpa using norm_sub_le (1+(-z)^n) (1:ℂ)
  rw [norm_mul, norm_pow, norm_pow, norm_neg] at hh
  rw [mul_pow] at hT
  have hfac : ‖z‖^(3*k) * ‖z‖^l.length * ‖z‖^(3*k) = ‖z‖^n := by
    rw [← pow_add, ← pow_add, show 3*k+l.length+3*k=n by omega]
  have hpos : 0 ≤ ‖z‖^(3*k) * ‖z‖^l.length := by positivity
  nlinarith [mul_nonneg (pow_nonneg (norm_nonneg z) (3*k)) (sub_nonneg.mpr hT),
    mul_nonneg hpos (sub_nonneg.mpr htwo)]

end OMA.BurauProof

namespace OMA.BurauProof

open InnerProductSpace MeasureTheory Complex Filter Set
open scoped Topology Laplacian ContDiff

noncomputable def axis (v : ℂ) (f : ℂ → ℝ) (x : ℂ) := fderiv ℝ f x v

theorem axis_smooth {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (v : ℂ) :
    ContDiff ℝ ∞ (axis v f) := by
  exact ((ContinuousLinearMap.apply ℝ ℝ v).contDiff).comp (hf.fderiv_right (by simp))

theorem axis_compact {f : ℂ → ℝ} (hf : HasCompactSupport f) (v : ℂ) :
    HasCompactSupport (axis v f) := hf.fderiv_apply ℝ v

theorem laplace_axis {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) :
    Δ f = fun z => axis 1 (axis 1 f) z + axis I (axis I f) z := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have h (v z : ℂ) : axis v (axis v f) z = fderiv ℝ (fderiv ℝ f) z v v := by
    have hh := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z (hd z).hasFDerivAt
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ f) z v = _
    rw [hh.fderiv]
    rfl
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  funext z
  simp [iteratedFDeriv_two_apply, h]

theorem laplace_cont {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) : Continuous (Δ f) := by
  rw [laplace_axis hf]
  exact (axis_smooth (axis_smooth hf _) _).continuous.add (axis_smooth (axis_smooth hf _) _).continuous

theorem laplace_compact {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    HasCompactSupport (Δ f) := by
  rw [laplace_axis hf]
  exact (axis_compact (axis_compact hs _) _).add (axis_compact (axis_compact hs _) _)

theorem ibp_axis {f g : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (v : ℂ) :
    (∫ z, f z * axis v g z) = -∫ z, axis v f z * g z := by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact ((axis_smooth hf v).continuous.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
  · exact (hf.continuous.mul (axis_smooth hg v).continuous).integrable_of_hasCompactSupport
      (axis_compact hgc v).mul_left
  · exact (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
  · exact fun x _ => hf.differentiable (by simp) x
  · exact fun x _ => hg.differentiable (by simp) x

theorem move_laplace {f g : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) : (∫ z, f z * (Δ g) z) = ∫ z, (Δ f) z * g z := by
  have h (v : ℂ) : (∫ z, f z * axis v (axis v g) z) = ∫ z, axis v (axis v f) z * g z := by
    rw [ibp_axis hf (axis_smooth hg v) (axis_compact hgc v), ibp_axis (axis_smooth hf v) hg hgc, neg_neg]
  have hi (v : ℂ) : Integrable (fun z => f z * axis v (axis v g) z) :=
    (hf.continuous.mul (axis_smooth (axis_smooth hg _) _).continuous).integrable_of_hasCompactSupport
      (axis_compact (axis_compact hgc _) _).mul_left
  have hj (v : ℂ) : Integrable (fun z => axis v (axis v f) z * g z) :=
    ((axis_smooth (axis_smooth hf _) _).continuous.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
  simp only [laplace_axis hf,laplace_axis hg,mul_add,add_mul,integral_add (hi _) (hi _),
    integral_add (hj _) (hj _),h]

noncomputable def denReg (r : ℝ) (z : ℂ) := r^2 + z.re^2 + z.im^2
noncomputable def logReg (r : ℝ) (z : ℂ) := Real.log (denReg r z) / 2
noncomputable def pkernel (r : ℝ) (z : ℂ) := 2*r^2/(r^2+‖z‖^2)^2

theorem denReg_rad (r : ℝ) (z : ℂ) : denReg r z = r^2 + ‖z‖^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  unfold denReg
  ring

theorem denReg_pos {r : ℝ} (hr : 0 < r) (z : ℂ) : 0 < denReg r z := by
  rw [denReg_rad]
  positivity

theorem logReg_smooth {r : ℝ} (hr : 0 < r) : ContDiff ℝ ∞ (logReg r) := by
  have h : ContDiff ℝ ∞ (denReg r) :=
    (contDiff_const.add (reCLM.contDiff.pow 2)).add (imCLM.contDiff.pow 2)
  exact (h.log (fun z => (denReg_pos hr z).ne')).div_const _

noncomputable def denLin (z : ℂ) : ℂ →L[ℝ] ℝ := (2*z.re) • reCLM + (2*z.im) • imCLM

theorem den_deriv (r : ℝ) (z : ℂ) : HasFDerivAt (denReg r) (denLin z) z := by
  have h := ((hasFDerivAt_const (𝕜 := ℝ) (r^2) z).add
    (reCLM.hasFDerivAt.mul reCLM.hasFDerivAt)).add
    (imCLM.hasFDerivAt.mul imCLM.hasFDerivAt)
  have hf : denReg r = (fun _ : ℂ => r^2) + (⇑reCLM * ⇑reCLM) + (⇑imCLM * ⇑imCLM) := by
    funext x
    simp [denReg,sq]
  have hL : denLin z = 0 + (reCLM z • reCLM + reCLM z • reCLM) + (imCLM z • imCLM + imCLM z • imCLM) := by
    ext v
    simp [denLin]
    ring
  rw [hf,hL]
  exact h

theorem log_axes {r : ℝ} (hr : 0 < r) :
    axis 1 (logReg r) = (fun z => z.re/denReg r z) ∧
      axis I (logReg r) = (fun z => z.im/denReg r z) := by
  have h (z : ℂ) := ((Real.hasDerivAt_log (denReg_pos hr z).ne').comp_hasFDerivAt z
    (den_deriv r z)).mul_const (1/2)
  have hh (z v : ℂ) : axis v (logReg r) z =
      (1/2)*(denReg r z)⁻¹*(2*z.re*v.re+2*z.im*v.im) := by
    have he := congrArg (fun A : ℂ →L[ℝ] ℝ => A v) (h z).fderiv
    change fderiv ℝ (fun x => Real.log (denReg r x)/2) z v = _
    simp only [div_eq_mul_inv, one_mul] at he ⊢
    convert he using 1 <;> simp [denLin, smul_eq_mul]; ring
  constructor <;> funext z <;> rw [hh] <;> simp [div_eq_mul_inv] <;> ring

theorem laplace_logReg {r : ℝ} (hr : 0 < r) : Δ (logReg r) = pkernel r := by
  rw [laplace_axis (logReg_smooth hr)]
  funext z
  simp only [(log_axes hr).1,(log_axes hr).2]
  have hi := (hasDerivAt_inv (denReg_pos hr z).ne').comp_hasFDerivAt z (den_deriv r z)
  have hx := reCLM.hasFDerivAt.mul hi
  have hy := imCLM.hasFDerivAt.mul hi
  unfold axis
  simp only [div_eq_mul_inv]
  change fderiv ℝ ((⇑reCLM) * (Inv.inv ∘ denReg r)) z 1 +
    fderiv ℝ ((⇑imCLM) * (Inv.inv ∘ denReg r)) z I = _
  rw [hx.fderiv,hy.fderiv]
  have hd := (denReg_pos hr z).ne'
  simp [denLin, smul_eq_mul, pkernel, ← denReg_rad]
  field_simp [hd]
  simp [denReg]
  ring

end OMA.BurauProof

namespace OMA.BurauProof

open MeasureTheory MeasureTheory.Measure Complex Set Filter Real
open scoped Topology ContDiff Laplacian

theorem compact_function_bound {f : ℂ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖f z‖ ≤ C := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun z => ?_⟩
  by_cases hz : z ∈ tsupport f
  · exact (hC z hz).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]
    exact le_max_right _ _

theorem radial_mass : (∫ x in Ioi (0:ℝ), 2*x/(1+x^2)^2) = 1 := by
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => -(1+x^2)⁻¹) (2*x/(1+x^2)^2) x := by
    have h0 : (1+x^2 : ℝ) ≠ 0 := by positivity
    have hh := ((((hasDerivAt_id x).pow 2).const_add (1:ℝ)).inv h0).neg
    convert! hh using 1
    norm_num [div_eq_mul_inv]
  have ht : Tendsto (fun x : ℝ => 1+x^2) atTop atTop :=
    tendsto_atTop_mono (f := fun x : ℝ => x^2) (fun x => by linarith)
      (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have ht' : Tendsto (fun x : ℝ => -(1+x^2)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp ht).neg
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => hd x)
    (fun x (hx : x ∈ Ioi (0:ℝ)) => by have h : 0 < x := hx; positivity) ht'

theorem kernel_mass : (∫ z : ℂ, pkernel 1 z) = 2 * π := by
  calc
    _ = ∫ x in Ioi (0:ℝ) ×ˢ Ioo (-π) π, x.1 * (2/(1+|x.1|^2)^2) := by
      rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
      simp [pkernel, smul_eq_mul]
    _ = (∫ x in Ioi (0:ℝ), 2*x/(1+x^2)^2) * ∫ _ in Ioo (-π) π, (1:ℝ) := by
      rw [← setIntegral_prod_mul, volume_eq_prod]
      congr 1
      funext x
      simp [sq_abs]
      ring
    _ = _ := by
      rw [radial_mass, one_mul,integral_const, measureReal_restrict_apply MeasurableSet.univ,
        Set.univ_inter,volume_real_Ioo_of_le (by linarith [pi_nonneg] : -π ≤ π)]
      simp [smul_eq_mul]
      ring

theorem kernel_integrable : Integrable (pkernel 1) := by
  by_contra h
  have h0 := integral_undef h
  rw [kernel_mass] at h0
  linarith [pi_pos]

theorem kernel_scale {r : ℝ} (hr : 0 < r) (f : ℂ → ℝ) :
    (∫ z : ℂ, pkernel r z * f z) = ∫ u : ℂ, pkernel 1 u * f (r • u) := by
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ)
    (fun z => pkernel r z * f z) r (hR := hr.le)
  rw [Complex.finrank_real_complex, smul_eq_mul] at h
  have he (u : ℂ) : pkernel r (r • u) = (r^2)⁻¹ * pkernel 1 u := by
    simp [pkernel,Real.norm_eq_abs,abs_of_pos hr]
    have hz : 0 < 1+‖u‖^2 := by positivity
    have hrz : 0 < r^2+(r*‖u‖)^2 := by positivity
    field_simp
  simp_rw [he,mul_assoc] at h
  rw [integral_const_mul] at h
  exact (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ hr.ne')) h).symm

noncomputable def smoothRadius (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
theorem smoothRadius_pos (n : ℕ) : 0 < smoothRadius n := by unfold smoothRadius; positivity
theorem smoothRadius_le (n : ℕ) : smoothRadius n ≤ 1 := by
  unfold smoothRadius
  apply (div_le_iff₀ (by positivity)).mpr
  simp
theorem smoothRadius_zero : Tendsto smoothRadius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem kernel_test {f : ℂ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    Tendsto (fun n => ∫ z : ℂ, pkernel (smoothRadius n) z * f z) atTop (𝓝 (2*π*f 0)) := by
  simp_rw [kernel_scale (smoothRadius_pos _) f]
  obtain ⟨C,_,hC⟩ := compact_function_bound hf hs
  have hm : Measurable (pkernel 1) := by unfold pkernel; fun_prop
  have hpos (z : ℂ) : 0 ≤ pkernel 1 z := by unfold pkernel; positivity
  have hh := tendsto_integral_of_dominated_convergence (μ := (volume : Measure ℂ))
    (F := fun n u => pkernel 1 u * f (smoothRadius n • u))
    (f := fun u => pkernel 1 u * f 0) (fun z => pkernel 1 z * C)
    (fun n => (hm.mul (hf.measurable.comp (continuous_const_smul (smoothRadius n)).measurable)).aestronglyMeasurable)
    (kernel_integrable.mul_const C)
    (fun n => Eventually.of_forall fun u => by
      rw [norm_mul,Real.norm_of_nonneg (hpos u)]
      exact mul_le_mul_of_nonneg_left (hC _) (hpos u))
    (Eventually.of_forall fun u => tendsto_const_nhds.mul
      (hf.continuousAt.tendsto.comp (by simpa using smoothRadius_zero.smul (tendsto_const_nhds (x := u)))))
  simpa only [integral_mul_const,kernel_mass] using hh

end OMA.BurauProof

namespace OMA.BurauProof

open MeasureTheory Complex Set Filter
open scoped Topology ContDiff Laplacian

noncomputable def negTail (A : ℝ) (z : ℂ) := max 0 (-A-Real.log ‖z‖)

theorem negTail_meas (A : ℝ) : Measurable (negTail A) :=
  measurable_const.max (measurable_const.sub (Real.measurable_log.comp continuous_norm.measurable))

theorem negTail_nonneg (A : ℝ) (z : ℂ) : 0 ≤ negTail A z := le_max_left _ _

theorem negTail_zero_integrable : Integrable (negTail 0) := by
  have h : IntegrableOn (negTail 0) (Metric.ball 0 1) :=
    integrableOn_ball_of_norm_le_rpow (μ := (volume : Measure ℂ)) (C := 1) (α := 1)
      (by rw [Complex.finrank_real_complex]; decide) (by simp [Complex.finrank_real_complex])
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (negTail_nonneg _ _), one_mul, Real.rpow_neg_one]
        simp only [negTail,neg_zero,zero_sub,max_le_iff]
        exact ⟨inv_nonneg.mpr (norm_nonneg _),by
          rw [← Real.log_inv]
          exact Real.log_le_self (inv_nonneg.mpr (norm_nonneg _))⟩)
      (negTail_meas _).aestronglyMeasurable
  have he : (Metric.ball (0:ℂ) 1).indicator (negTail 0) = negTail 0 := by
    funext z
    by_cases hz : z ∈ Metric.ball (0:ℂ) 1
    · exact Set.indicator_of_mem hz _
    · rw [Set.indicator_of_notMem hz]
      have h1 : 1 ≤ ‖z‖ := by simpa [Metric.mem_ball,dist_zero_right] using hz
      simp [negTail,max_eq_left (neg_nonpos.mpr (Real.log_nonneg h1))]
  rw [← he]
  exact (integrable_indicator_iff measurableSet_ball).mpr h

theorem negTail_le {A : ℝ} (hA : 0 ≤ A) (z : ℂ) : negTail A z ≤ negTail 0 z := by
  unfold negTail
  apply max_le_max_left
  linarith

theorem negTail_integrable {A : ℝ} (hA : 0 ≤ A) : Integrable (negTail A) := by
  apply negTail_zero_integrable.mono' (negTail_meas _).aestronglyMeasurable
  exact Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (negTail_nonneg _ _)]; exact negTail_le hA z

theorem negTail_integral_zero :
    Tendsto (fun n : ℕ => ∫ z : ℂ, negTail n z) atTop (𝓝 0) := by
  have hl (z : ℂ) : ∀ᶠ n : ℕ in atTop, negTail n z = 0 := by
    obtain ⟨N,hN⟩ := exists_nat_gt (-Real.log ‖z‖)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hh : (N:ℝ) ≤ n := by exact_mod_cast hn
    exact max_eq_left (by linarith)
  have hh := tendsto_integral_of_dominated_convergence (μ := (volume : Measure ℂ))
    (F := fun n z => negTail n z) (f := fun _ => (0:ℝ)) (negTail 0)
    (fun n => (negTail_meas _).aestronglyMeasurable) negTail_zero_integrable
    (fun n => Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (negTail_nonneg _ _)]; exact negTail_le (Nat.cast_nonneg n) _)
    (Eventually.of_forall fun z => tendsto_const_nhds.congr' ((hl z).mono fun _ h => h.symm))
  simpa using hh

theorem log_mult_integrable {g : ℂ → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) :
    Integrable (fun z => Real.log ‖z‖ * g z) := by
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn (f := (id : ℂ → ℂ)) continuous_id.continuousOn
  obtain ⟨C,hC,hgC⟩ := compact_function_bound hg hs
  have hg1 : Integrable (fun z => ‖g z‖) := hg.norm.integrable_of_hasCompactSupport hs.norm
  apply ((hg1.const_mul (max B 0)).add (negTail_zero_integrable.mul_const C)).mono'
    ((Real.measurable_log.comp continuous_norm.measurable).mul hg.measurable).aestronglyMeasurable
  refine Eventually.of_forall fun z => ?_
  change ‖Real.log ‖z‖ * g z‖ ≤ max B 0 * ‖g z‖ + negTail 0 z * C
  rw [norm_mul,Real.norm_eq_abs]
  by_cases hz : z ∈ tsupport g
  · have hp : Real.log ‖z‖ ≤ max B 0 := (Real.log_le_self (norm_nonneg _)).trans ((hB z hz).trans (le_max_left _ _))
    have hn : -Real.log ‖z‖ ≤ negTail 0 z := by simp [negTail]
    have hh : |Real.log ‖z‖| ≤ max B 0 + negTail 0 z :=
      abs_le.mpr ⟨by linarith [le_max_right B 0],by linarith [negTail_nonneg 0 z]⟩
    nlinarith [mul_le_mul_of_nonneg_right hh (norm_nonneg (g z)),
      mul_le_mul_of_nonneg_left (hgC z) (negTail_nonneg 0 z)]
  · simp [image_eq_zero_of_notMem_tsupport hz, mul_nonneg (negTail_nonneg 0 z) hC]

end OMA.BurauProof

namespace OMA.BurauProof

open MeasureTheory Set Filter InnerProductSpace
open scoped Topology ContDiff Laplacian

theorem logReg_bounds {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) {z : ℂ} (hz : z ≠ 0) :
    Real.log ‖z‖ ≤ logReg r z ∧ logReg r z ≤ 1+‖z‖^2 := by
  have hp := norm_pos_iff.mpr hz
  have hlow := Real.log_le_log (sq_pos_of_pos hp) (by linarith [sq_nonneg r] : ‖z‖^2 ≤ r^2+‖z‖^2)
  rw [Real.log_pow] at hlow
  norm_num at hlow
  unfold logReg
  rw [denReg_rad]
  have hh := Real.log_le_self (by positivity : 0 ≤ r^2+‖z‖^2)
  constructor <;> nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr'), sq_nonneg ‖z‖]

theorem logReg_tendsto {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun n => logReg (smoothRadius n) z) atTop (𝓝 (Real.log ‖z‖)) := by
  have h0 : Tendsto (fun n => (smoothRadius n)^2+‖z‖^2) atTop (𝓝 (‖z‖^2)) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),zero_add] using (smoothRadius_zero.pow 2).add (tendsto_const_nhds (x := ‖z‖^2))
  have h := (Real.continuousAt_log (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))).tendsto.comp h0
  simpa [logReg,denReg_rad,Real.log_pow] using h.div_const 2

theorem logReg_test {g : ℂ → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) :
    Tendsto (fun n => ∫ z : ℂ, logReg (smoothRadius n) z * g z) atTop
      (𝓝 (∫ z : ℂ, Real.log ‖z‖ * g z)) := by
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn (f := (id : ℂ → ℂ)) continuous_id.continuousOn
  obtain ⟨C,hC,hgC⟩ := compact_function_bound hg hs
  have hgi : Integrable (fun z => ‖g z‖) := hg.norm.integrable_of_hasCompactSupport hs.norm
  apply tendsto_integral_of_dominated_convergence (fun z => (1+B^2)*‖g z‖ + negTail 0 z*C)
    (fun n => ((logReg_smooth (smoothRadius_pos n)).continuous.mul hg).aestronglyMeasurable)
    ((hgi.const_mul _).add (negTail_zero_integrable.mul_const _))
  · intro n
    filter_upwards [(volume : Measure ℂ).ae_ne 0] with z hz
    change ‖logReg (smoothRadius n) z * g z‖ ≤ _
    rw [norm_mul,Real.norm_eq_abs]
    by_cases hs' : z ∈ tsupport g
    · obtain ⟨hl,hu⟩ := logReg_bounds (smoothRadius_pos n) (smoothRadius_le n) hz
      have hh : ‖z‖ ≤ B := hB z hs'
      have hneg : -Real.log ‖z‖ ≤ negTail 0 z := by simp [negTail]
      have hab : |logReg (smoothRadius n) z| ≤ 1+B^2+negTail 0 z :=
        abs_le.mpr ⟨by nlinarith [sq_nonneg B],by nlinarith [sq_le_sq' (by linarith [norm_nonneg z]) hh,negTail_nonneg 0 z]⟩
      nlinarith [mul_le_mul_of_nonneg_right hab (norm_nonneg (g z)),
        mul_le_mul_of_nonneg_left (hgC z) (negTail_nonneg 0 z)]
    · simp [image_eq_zero_of_notMem_tsupport hs', mul_nonneg (negTail_nonneg 0 z) hC]
  · filter_upwards [(volume : Measure ℂ).ae_ne 0] with z hz
    exact (logReg_tendsto hz).mul_const _

theorem green_origin {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    (∫ z : ℂ, Real.log ‖z‖ * (Δ f) z) = 2*Real.pi*f 0 := by
  have hh := logReg_test (laplace_cont hf) (laplace_compact hf hs)
  simp_rw [move_laplace (logReg_smooth (smoothRadius_pos _)) hf hs,
    laplace_logReg (smoothRadius_pos _)] at hh
  exact tendsto_nhds_unique hh (kernel_test hf.continuous hs)

theorem green_translate (s : ℂ) {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    (∫ z : ℂ, Real.log ‖z-s‖ * (Δ f) z) = 2*Real.pi*f s := by
  let g := fun z : ℂ => f (z+s)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_id.add contDiff_const)
  have hgc : HasCompactSupport g := hs.comp_homeomorph (Homeomorph.addRight s)
  have hd (z : ℂ) : (Δ g) z = (Δ f) (z+s) := by
    simp [g,laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_comp_add_right]
  calc
    _ = ∫ z : ℂ, Real.log ‖(z+s)-s‖ * (Δ f) (z+s) :=
      (integral_add_right_eq_self (fun z : ℂ => Real.log ‖z-s‖*(Δ f) z) s).symm
    _ = ∫ z : ℂ, Real.log ‖z‖ * (Δ g) z := by simp_rw [hd,add_sub_cancel_right]
    _ = _ := by simpa [g] using green_origin hg hgc

theorem log_translate_integrable (s : ℂ) {g : ℂ → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) :
    Integrable (fun z : ℂ => Real.log ‖z-s‖ * g z) := by
  have hi := log_mult_integrable (hg.comp (continuous_id.add continuous_const) :
    Continuous (fun z : ℂ => g (z+s))) (hs.comp_homeomorph (Homeomorph.addRight s))
  have hh := (measurePreserving_add_right (volume : Measure ℂ) (-s)).integrable_comp_of_integrable hi
  simpa [Function.comp_def,sub_eq_add_neg] using hh

end OMA.BurauProof

namespace OMA.BurauProof

open Polynomial Filter MeasureTheory Set Classical OMA.S_arxiv_2402_06771
open scoped Topology

noncomputable abbrev numPoly (w : ℕ → Bool) (n : ℕ) := numerator (prefixWord n w)

theorem good_polys : ∀ᵐ w ∂fairWord, ∀ᶠ n : ℕ in atTop,
    2 < n ∧ (numPoly w n).roots.card = n ∧ ‖(numPoly w n).leadingCoeff‖ = 1 ∧
      (numPoly w n).eval 0 = 1 ∧ ∀ z ∈ (numPoly w n).roots, ‖z‖ ≤ rootRadius := by
  filter_upwards [linear_extract] with w hw
  filter_upwards [hw,eventually_gt_atTop 2] with n hn hn2
  let k := score (prefixWord n w)
  have hk : 0 < k := by
    have hh : 0 < (k:ℝ) := lt_of_le_of_lt (by positivity) hn
    exact_mod_cast hh
  have hk' : n ≤ 768*k := by
    have hh : (n:ℝ) ≤ 768*k := by change (n:ℝ)/768 < k at hn; linarith
    exact_mod_cast hh
  obtain ⟨hd,hl,h0⟩ := numerator_structure _ k hk (extract_score _)
  refine ⟨hn2,(splits_iff_card_roots.mp (IsAlgClosed.splits _)).trans hd,hl,h0,?_⟩
  intro z hz
  by_contra! h
  exact bounded_zeros _ (by omega) hk' (extract_score _) h.le (isRoot_of_mem_roots hz)

noncomputable def pts (w : ℕ → Bool) (n : ℕ) : Fin n → ℂ :=
  if h : (numPoly w n).roots.card = n ∧ (∀ z ∈ (numPoly w n).roots, ‖z‖ ≤ rootRadius) then
    fun i => (numPoly w n).roots.toList[i.val]'(by simp [h.1, i.isLt])
  else fun _ => 0

theorem pts_bound (w : ℕ → Bool) (n : ℕ) (i : Fin n) : ‖pts w n i‖ ≤ rootRadius := by
  unfold pts
  split_ifs with h
  · apply h.2
    exact Multiset.mem_toList.mp (List.getElem_mem ..)
  · simp [rootRadius]

theorem pts_enum {w : ℕ → Bool} {n : ℕ} (hc : (numPoly w n).roots.card = n)
    (hR : ∀ z ∈ (numPoly w n).roots, ‖z‖ ≤ rootRadius) :
    (List.ofFn (pts w n) : Multiset ℂ) = (numPoly w n).roots := by
  have hl : ((numPoly w n).roots.toList).length = n := by simpa using hc
  have he : List.ofFn (pts w n) = (numPoly w n).roots.toList := by
    apply List.ext_getElem
    · simpa using hl.symm
    · intro i hi hj
      simp only [List.getElem_ofFn,pts,dif_pos (And.intro hc hR)]
  rw [he,Multiset.coe_toList]

noncomputable def meanPts {n : ℕ} (a : Fin n → ℂ) (f : ℂ → ℝ) : ℝ := (∑ i, f (a i)) / n

theorem sum_pts {w : ℕ → Bool} {n : ℕ} (hc : (numPoly w n).roots.card = n)
    (hR : ∀ z ∈ (numPoly w n).roots, ‖z‖ ≤ rootRadius) (f : ℂ → ℝ) :
    ((numPoly w n).roots.map f).sum = ∑ i, f (pts w n i) := by
  rw [← pts_enum hc hR]
  change ((List.ofFn (pts w n)).map f).sum = _
  rw [List.map_ofFn, Fin.sum_ofFn]
  rfl

theorem log_pts {w : ℕ → Bool} {n : ℕ} (hc : (numPoly w n).roots.card = n)
    (hl : ‖(numPoly w n).leadingCoeff‖ = 1) (hR : ∀ z ∈ (numPoly w n).roots, ‖z‖ ≤ rootRadius) :
    ∀ᵐ z : ℂ, potSeq w z n = meanPts (pts w n) (fun s => Real.log ‖z-s‖) := by
  have he (z : ℂ) : (numPoly w n).eval z = (numPoly w n).leadingCoeff * ∏ i, (z-pts w n i) := by
    rw [(IsAlgClosed.splits _).eval_eq_prod_roots,← pts_enum hc hR]
    congr 1
    change ((List.ofFn (pts w n)).map (fun s => z-s)).prod = _
    rw [List.map_ofFn, Fin.prod_ofFn]
    rfl
  have hdist : ∀ᵐ z : ℂ, ∀ i, z ≠ pts w n i := ae_all_iff.mpr (fun i => (volume : Measure ℂ).ae_ne _)
  filter_upwards [hdist] with z hz
  change Real.log ‖(numPoly w n).eval z‖ / n = _
  simp [he,hl,norm_prod,Real.log_prod (fun i _ => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hz i))),meanPts]

end OMA.BurauProof

namespace OMA.BurauProof

open MeasureTheory Set Filter
open scoped Topology ContDiff Laplacian

noncomputable def logMean {n} (a : Fin n → ℂ) (z : ℂ) : ℝ := (∑ i, Real.log ‖z-a i‖)/n
noncomputable def tailMean {n} (a : Fin n → ℂ) (A : ℝ) (z : ℂ) : ℝ := (∑ i, negTail A (z-a i))/n

theorem logMean_meas {n} (a : Fin n → ℂ) : Measurable (logMean a) := by
  unfold logMean
  fun_prop

theorem logMean_upper {n} (a : Fin n → ℂ) {R : ℝ} (hR : 0 ≤ R) (ha : ∀ i, ‖a i‖ ≤ R) (z : ℂ) :
    logMean a z ≤ ‖z‖ + R := by
  by_cases hn : n = 0
  · subst n
    simp [logMean,add_nonneg (norm_nonneg z) hR]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin n) _ =>
    calc Real.log ‖z-a i‖ ≤ ‖z-a i‖ := Real.log_le_self (norm_nonneg _)
         _ ≤ ‖z‖+R := (norm_sub_le _ _).trans (add_le_add_right (ha i) _)
  simp at hh
  exact (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr (by nlinarith)

theorem tailMean_nonneg {n} (a : Fin n → ℂ) (A : ℝ) (z : ℂ) : 0 ≤ tailMean a A z :=
  div_nonneg (Finset.sum_nonneg (fun _ _ => negTail_nonneg _ _)) (Nat.cast_nonneg _)

theorem trunc_loss {n} (a : Fin n → ℂ) {A : ℝ} (hA : 0 ≤ A) (z : ℂ) :
    max (-A) (logMean a z) - logMean a z ≤ tailMean a A z := by
  apply sub_le_iff_le_add.mpr
  apply max_le _ (le_add_of_nonneg_left (tailMean_nonneg _ _ _))
  by_cases hn : n = 0
  · subst n
    simpa [tailMean,logMean] using neg_nonpos.mpr hA
  have hh := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin n) _ =>
    (le_max_right (0:ℝ) (-A-Real.log ‖z-a i‖))
  change (∑ i, (-A-Real.log ‖z-a i‖)) ≤ ∑ i, negTail A (z-a i) at hh
  rw [Finset.sum_sub_distrib] at hh
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  unfold tailMean logMean
  rw [← add_div, le_div_iff₀ (by positivity : 0 < (n:ℝ))]
  linarith

theorem tail_trans_int {A : ℝ} (hA : 0 ≤ A) (s : ℂ) : Integrable (fun z : ℂ => negTail A (z-s)) := by
  simpa [Function.comp_def,sub_eq_add_neg] using
    (measurePreserving_add_right (volume : Measure ℂ) (-s)).integrable_comp_of_integrable (negTail_integrable hA)

theorem tailMean_int {n} (a : Fin n → ℂ) {A : ℝ} (hA : 0 ≤ A) : Integrable (tailMean a A) :=
  (integrable_finsetSum Finset.univ (fun i _ => tail_trans_int hA (a i))).div_const _

theorem tailMean_mass {n} (hn : n ≠ 0) (a : Fin n → ℂ) {A : ℝ} (hA : 0 ≤ A) :
    (∫ z : ℂ, tailMean a A z) = ∫ z : ℂ, negTail A z := by
  simp only [tailMean,integral_div,integral_finsetSum Finset.univ (fun i _ => tail_trans_int hA (a i))]
  simp_rw [sub_eq_add_neg, integral_add_right_eq_self]
  simp [hn]

theorem logMean_int {n} (a : Fin n → ℂ) {g : ℂ → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) :
    Integrable (fun z => logMean a z * g z) := by
  have he (z) : logMean a z * g z = (∑ i, Real.log ‖z-a i‖ * g z)/n := by
    rw [← Finset.sum_mul,logMean]; ring
  simp_rw [he]
  exact (integrable_finsetSum Finset.univ (fun i _ => log_translate_integrable (a i) hg hs)).div_const _

theorem logMean_green {n} (a : Fin n → ℂ) {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    (∫ z : ℂ, logMean a z * (Δ f) z) = 2*Real.pi*((∑ i, f (a i))/n) := by
  have he (z) : logMean a z * (Δ f) z = (∑ i, Real.log ‖z-a i‖ * (Δ f) z)/n := by
    rw [← Finset.sum_mul,logMean]; ring
  simp_rw [he]
  rw [integral_div,integral_finsetSum Finset.univ (fun i _ =>
    log_translate_integrable (a i) (laplace_cont hf) (laplace_compact hf hs))]
  simp_rw [green_translate _ hf hs]
  rw [← Finset.mul_sum]
  ring

end OMA.BurauProof

namespace OMA.BurauProof

open MeasureTheory Filter Set
open scoped Topology ContDiff Laplacian

theorem mean_limit {a : (n : ℕ) → Fin n → ℂ} {R : ℝ} (hR : 0 ≤ R) (ha : ∀ n i, ‖a n i‖ ≤ R)
    {u : ℂ → ℝ} (hu : Measurable u) (hu0 : ∀ z, 0 ≤ u z)
    (hconv : ∀ᵐ z : ℂ, Tendsto (fun n => logMean (a n) z) atTop (𝓝 (u z)))
    {g : ℂ → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) :
    Integrable (fun z => u z*g z) ∧
      Tendsto (fun n => ∫ z : ℂ, logMean (a n) z * g z) atTop (𝓝 (∫ z : ℂ, u z*g z)) := by
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn (f := (id : ℂ → ℂ)) continuous_id.continuousOn
  obtain ⟨C,hC,hgC⟩ := compact_function_bound hg hs
  let M := max 0 (B+R)
  have hM : 0 ≤ M := le_max_left _ _
  have hgi : Integrable (fun z => ‖g z‖) := hg.norm.integrable_of_hasCompactSupport hs.norm
  have hub n z (hz : z ∈ tsupport g) : logMean (a n) z ≤ M :=
    (logMean_upper _ hR (ha n) z).trans ((show ‖z‖+R ≤ B+R by
      have hh : ‖z‖ ≤ B := hB z hz
      linarith).trans (le_max_right _ _))
  have hi : Integrable (fun z => u z*g z) := by
    apply (hgi.const_mul M).mono' (hu.mul hg.measurable).aestronglyMeasurable
    filter_upwards [hconv] with z hz
    change ‖u z*g z‖ ≤ M*‖g z‖
    rw [norm_mul,Real.norm_of_nonneg (hu0 z)]
    by_cases hz' : z ∈ tsupport g
    · exact mul_le_mul_of_nonneg_right
        (le_of_tendsto hz (Eventually.of_forall fun n => hub n z hz')) (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hz']
  refine ⟨hi,?_⟩
  let b (A : ℕ) n z := max (-(A:ℝ)) (logMean (a n) z) * g z
  have hb (A n : ℕ) : AEStronglyMeasurable (b A n) (volume : Measure ℂ) :=
    ((measurable_const.max (logMean_meas _)).mul hg.measurable).aestronglyMeasurable
  have hbound (A n : ℕ) (z : ℂ) : ‖b A n z‖ ≤ (A+M)*‖g z‖ := by
    unfold b
    rw [norm_mul,Real.norm_eq_abs]
    by_cases hz : z ∈ tsupport g
    · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply abs_le.mpr
      constructor
      · linarith [le_max_left (-(A:ℝ)) (logMean (a n) z)]
      · exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) A])
          ((hub n z hz).trans (by linarith [Nat.cast_nonneg (α := ℝ) A]))
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hbi (A n) : Integrable (b A n) :=
    (hgi.const_mul _).mono' (hb A n) (Eventually.of_forall (hbound A n))
  have ht (A : ℕ) : Tendsto (fun n => ∫ z : ℂ, b A n z) atTop (𝓝 (∫ z : ℂ, u z*g z)) := by
    apply tendsto_integral_of_dominated_convergence _ (hb A) (hgi.const_mul _)
      (fun n => Eventually.of_forall (hbound A n))
    filter_upwards [hconv] with z hz
    have hh := ((tendsto_const_nhds (x := -(A:ℝ))).max hz).mul_const (g z)
    simpa only [b,max_eq_right ((neg_nonpos.mpr (Nat.cast_nonneg A)).trans (hu0 z))] using hh
  have herr (A n : ℕ) (hn : n ≠ 0) : |(∫ z : ℂ, logMean (a n) z*g z) - (∫ z : ℂ, b A n z)| ≤
      (∫ z : ℂ, negTail A z)*C := by
    have hai := logMean_int (a n) hg hs
    have hdiff := hai.sub (hbi A n)
    rw [← integral_sub hai (hbi A n)]
    apply abs_integral_le_integral_abs.trans
    calc
      _ ≤ ∫ z : ℂ, tailMean (a n) A z * C := by
        apply integral_mono hdiff.abs ((tailMean_int _ (Nat.cast_nonneg A)).mul_const C)
        intro z
        change |logMean (a n) z*g z - max _ _ *g z| ≤ _
        rw [← sub_mul,abs_mul,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (le_max_right _ _))]
        exact mul_le_mul (trunc_loss _ (Nat.cast_nonneg A) _) (hgC z) (abs_nonneg _) (tailMean_nonneg _ _ _)
      _ = _ := by rw [integral_mul_const,tailMean_mass hn _ (Nat.cast_nonneg A)]
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hzero : Tendsto (fun A : ℕ => (∫ z : ℂ, negTail A z)*C) atTop (𝓝 0) := by
    simpa using negTail_integral_zero.mul_const C
  obtain ⟨A,hA⟩ := (hzero.eventually_lt_const (half_pos hε)).exists
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (ht A) (ε/2) (half_pos hε)
  refine ⟨max N 1,fun n hn => ?_⟩
  have hn1 := (le_max_right N 1).trans hn
  have hnN := (le_max_left N 1).trans hn
  apply lt_of_le_of_lt (dist_triangle _ (∫ z : ℂ, b A n z) _)
  have hh := herr A n (by omega)
  rw [Real.dist_eq] at *
  linarith [hN n hnN]

end OMA.BurauProof

namespace OMA.BurauProof

open Set Filter Polynomial MeasureTheory OMA.S_arxiv_2402_06771
open scoped Topology ContDiff Laplacian

def normalPoly (w : ℕ → Bool) (n : ℕ) : Prop :=
  2 < n ∧ (numPoly w n).roots.card = n ∧ ‖(numPoly w n).leadingCoeff‖ = 1 ∧
    (numPoly w n).eval 0 = 1 ∧ ∀ z ∈ (numPoly w n).roots, ‖z‖ ≤ rootRadius

def typical (w : ℕ → Bool) : Prop :=
  (∀ᶠ n : ℕ in atTop, normalPoly w n) ∧
    ∀ᵐ z : ℂ, Tendsto (fun n => logMean (pts w n) z) atTop (𝓝 (potential Lexp z))

theorem typical_ae : ∀ᵐ w ∂fairWord, typical w := by
  filter_upwards [good_polys,word_potential_ae] with w hw hconv
  refine ⟨hw,?_⟩
  have he : ∀ᵐ z : ℂ, ∀ n : ℕ, normalPoly w n → potSeq w z n = logMean (pts w n) z := by
    apply ae_all_iff.mpr
    intro n
    by_cases h : normalPoly w n
    · filter_upwards [log_pts h.2.1 h.2.2.1 h.2.2.2.2] with z hz
      exact fun _ => hz
    · exact Eventually.of_forall fun _ hp => (h hp).elim
  filter_upwards [hconv,he] with z hc hz
  exact hc.congr' (hw.mono fun n hn => hz n hn)

noncomputable def testValue (f : ℂ → ℝ) :=
  (∫ z : ℂ, potential Lexp z * (Δ f) z)/(2*Real.pi)

theorem surface_test {w : ℕ → Bool} (hw : typical w) {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) : Integrable (fun z => potential Lexp z * (Δ f) z) ∧
      Tendsto (fun n => meanPts (pts w n) f) atTop (𝓝 (testValue f)) := by
  have hu (z : ℂ) : 0 ≤ potential Lexp z := by
    unfold potential
    split_ifs <;> first | rfl | exact (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨hi,hh⟩ := mean_limit (by unfold rootRadius; positivity) (pts_bound w) potential_measurable hu hw.2
    (laplace_cont hf) (laplace_compact hf hs)
  refine ⟨hi,?_⟩
  have he (n) : (∫ z : ℂ, logMean (pts w n) z*(Δ f) z)/(2*Real.pi) = meanPts (pts w n) f := by
    rw [logMean_green _ hf hs,meanPts]
    field_simp
  simpa only [he,testValue] using hh.div_const (2*Real.pi)

theorem quotient_limit {w : ℕ → Bool} (hw : typical w) (f : ℂ → ℝ) {l : ℝ}
    (h : Tendsto (fun n => meanPts (pts w n) f) atTop (𝓝 l)) :
    Tendsto (fun n => rootAverage w n f) atTop (𝓝 l) := by
  classical
  let S := (quad.roots.map f).sum
  have hS : Tendsto (fun n : ℕ => S/(n:ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat S
  have h2 : Tendsto (fun n : ℕ => (2:ℝ)/n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 2
  have hh := (h.sub hS).div ((tendsto_const_nhds (x := (1:ℝ))).sub h2) (by norm_num)
  apply (show Tendsto (fun n : ℕ => (meanPts (pts w n) f - S/n)/(1-2/n)) atTop (𝓝 l) by
    simpa [Pi.div_def,Pi.sub_def] using hh).congr'
  filter_upwards [hw.1] with n hn
  obtain ⟨hn,hc,hl,h0,hR⟩ := hn
  have hp : numPoly w n ≠ 0 := fun he => by rw [he] at h0; simp at h0
  have hpq : quad*alexander w n ≠ 0 := by rwa [← alex_factor]
  have hroots : (numPoly w n).roots = quad.roots + (alexander w n).roots := by
    rw [numPoly,alex_factor,roots_mul hpq]
  have hquad : quad.roots.card = 2 := (splits_iff_card_roots.mp (IsAlgClosed.splits _)).trans quad_natDegree
  have hcard : n = 2+(alexander w n).roots.card := by simpa [hroots,hquad] using hc.symm
  have hfilt : (alexander w n).roots.filter (fun z => z ≠ 0) = (alexander w n).roots := by
    apply Multiset.filter_eq_self.mpr
    intro z hz h
    subst z
    have hz' := isRoot_of_mem_roots hz
    rw [numPoly,alex_factor,eval_mul] at h0
    change (alexander w n).eval 0 = 0 at hz'
    simp [hz'] at h0
  have hsum : ∑ i, f (pts w n i) = S+((alexander w n).roots.map f).sum := by
    rw [← sum_pts hc hR,hroots,Multiset.map_add,Multiset.sum_add]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hcr : (n:ℝ) = 2+((alexander w n).roots.card:ℝ) := by exact_mod_cast hcard
  have hcr' : ((alexander w n).roots.card:ℝ) ≠ 0 := by exact_mod_cast (show (alexander w n).roots.card ≠ 0 by omega)
  simp only [rootAverage,hfilt,meanPts,hsum]
  have hd : (n:ℝ)-2 ≠ 0 := (sub_pos.mpr (by exact_mod_cast hn : (2:ℝ) < n)).ne'
  field_simp [hn',hcr',hd]
  rw [hcr]
  ring

end OMA.BurauProof

namespace OMA.BurauProof

open MeasureTheory Set Filter OMA.S_arxiv_2402_06771
open scoped Topology ContDiff Laplacian BoundedContinuousFunction

abbrev rootDisk := Metric.closedBall (0:ℂ) rootRadius
abbrev Disk := ↥rootDisk

noncomputable def diskPoint (w : ℕ → Bool) (n : ℕ) (i : Fin n) : Disk :=
  ⟨pts w n i,by simpa [rootDisk,Metric.mem_closedBall] using pts_bound w n i⟩

noncomputable def empirical (w : ℕ → Bool) (n : ℕ) : ProbabilityMeasure Disk :=
  let p : ProbabilityMeasure (Fin (n+1)) := ⟨(PMF.uniformOfFintype (Fin (n+1))).toMeasure,inferInstance⟩
  p.map (measurable_of_finite (diskPoint w (n+1))).aemeasurable

theorem empirical_test (w : ℕ → Bool) (n : ℕ) {f : ℂ → ℝ} (hf : Continuous f) :
    (∫ s : Disk, f s ∂(empirical w n : Measure Disk)) = meanPts (pts w (n+1)) f := by
  change (∫ s : Disk, f s ∂Measure.map (diskPoint w (n+1)) (PMF.uniformOfFintype (Fin (n+1))).toMeasure) = _
  rw [integral_map (f := fun s : Disk => f (s:ℂ)) (measurable_of_finite (diskPoint w (n+1))).aemeasurable (hf.comp continuous_subtype_val).aestronglyMeasurable,
    PMF.integral_eq_sum]
  simp [PMF.uniformOfFintype_apply, smul_eq_mul, meanPts, ← Finset.mul_sum, diskPoint,div_eq_inv_mul]
  left
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp

theorem limit_on_disk : ∃ μ : ProbabilityMeasure Disk, ∀ {f : ℂ → ℝ}, ContDiff ℝ ∞ f → HasCompactSupport f →
    (∫ s : Disk, f s ∂(μ : Measure Disk)) = testValue f := by
  obtain ⟨w,hw⟩ := typical_ae.exists
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let V := Ultrafilter.map (empirical w) U
  let μ := V.lim
  have hm : Tendsto (empirical w) (U : Filter ℕ) (𝓝 μ) :=
    show (V : Filter (ProbabilityMeasure Disk)) ≤ 𝓝 V.lim from V.le_nhds_lim
  refine ⟨μ,fun {f} hf hs => ?_⟩
  let F : C(Disk,ℝ) := ⟨fun s => f s,(hf.continuous.comp continuous_subtype_val)⟩
  have hh := (ProbabilityMeasure.continuous_integral_continuousMap F).continuousAt.tendsto.comp hm
  have h : Tendsto (fun n => meanPts (pts w (n+1)) f) (U : Filter ℕ) (𝓝 (testValue f)) :=
    ((surface_test hw hf hs).2.comp (tendsto_add_atTop_nat 1)).mono_left (Ultrafilter.of_le _)
  apply tendsto_nhds_unique _ h
  exact hh.congr (fun n => empirical_test w n hf.continuous)

noncomputable def planeMeasure (μ : ProbabilityMeasure Disk) : Measure ℂ :=
  Measure.map ((↑) : Disk → ℂ) (μ : Measure Disk)

theorem plane_prob (μ : ProbabilityMeasure Disk) : IsProbabilityMeasure (planeMeasure μ) :=
  (μ : Measure Disk).isProbabilityMeasure_map measurable_subtype_coe.aemeasurable

theorem plane_support (μ : ProbabilityMeasure Disk) : planeMeasure μ rootDiskᶜ = 0 := by
  rw [planeMeasure,Measure.map_apply measurable_subtype_coe Metric.isClosed_closedBall.measurableSet.compl]
  simp

theorem plane_test (μ : ProbabilityMeasure Disk) {f : ℂ → ℝ} (hf : Continuous f) :
    (∫ z, f z ∂planeMeasure μ) = ∫ s : Disk, f s ∂(μ : Measure Disk) :=
  integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable

theorem approx_disk {f : ℂ → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ∀ z ∈ rootDisk, dist (g z) (f z) < ε := by
  let b : ContDiffBump (0:ℂ) := ⟨rootRadius,rootRadius+1,by unfold rootRadius; positivity,by linarith⟩
  let h := fun z : ℂ => b z*f z
  have hc : Continuous h := b.continuous.mul hf
  have hs : HasCompactSupport h := b.hasCompactSupport.mul_right
  obtain ⟨g,hg,hgf,hgs⟩ := hc.exists_contDiff_approx (⊤ : ℕ∞) (ε := fun _ => ε) continuous_const (fun _ => hε)
  refine ⟨g,hg,hs.mono' (hgs.trans (subset_tsupport h)),fun z hz => ?_⟩
  have hb : b z = 1 := b.one_of_mem_closedBall hz
  simpa [h,hb] using hgf z

theorem smooth_test_dense {μ : ProbabilityMeasure Disk}
    (hμ : ∀ {f : ℂ → ℝ}, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ s : Disk, f s ∂(μ : Measure Disk)) = testValue f)
    {w : ℕ → Bool} (hw : typical w) (f : ℂ →ᵇ ℝ) :
    Tendsto (fun n => meanPts (pts w n) f) atTop (𝓝 (∫ s : Disk, f s ∂(μ : Measure Disk))) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨g,hg,hs,hgf⟩ := approx_disk f.continuous (by linarith : 0 < ε/3)
  have hmean := (surface_test hw hg hs).2
  rw [← hμ hg hs] at hmean
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hmean (ε/3) (by linarith)
  have hdist : dist (∫ s : Disk, g s ∂(μ : Measure Disk)) (∫ s : Disk, f s ∂(μ : Measure Disk)) ≤ ε/3 := by
    have hi {q : ℂ → ℝ} (hq : Continuous q) : Integrable (fun s : Disk => q s) (μ : Measure Disk) :=
      (hq.comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [dist_eq_norm,← integral_sub (hi hg.continuous) (hi f.continuous)]
    have hh := norm_integral_le_of_norm_le_const (μ := (μ : Measure Disk))
      (f := fun s : Disk => g s - f s) (Eventually.of_forall fun s => (hgf s s.property).le)
    simpa using hh
  refine ⟨max N 1,fun n hn => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnear : dist (meanPts (pts w n) f) (meanPts (pts w n) g) ≤ ε/3 := by
    have hd i : |f (pts w n i)-g (pts w n i)| ≤ ε/3 := by
      rw [abs_sub_comm]
      exact (hgf _ (diskPoint w n i).property).le
    have hb := (Finset.abs_sum_le_sum_abs (fun i => f (pts w n i)-g (pts w n i)) Finset.univ).trans
      (Finset.sum_le_sum (fun i _ => hd i))
    rw [Real.dist_eq,meanPts,meanPts,← sub_div,← Finset.sum_sub_distrib,abs_div,abs_of_pos hn0,div_le_iff₀ hn0]
    simpa [mul_comm] using hb
  exact (dist_triangle _ (meanPts (pts w n) g) _).trans_lt (by
    have hd := dist_triangle (meanPts (pts w n) g) (∫ s : Disk, g s ∂(μ : Measure Disk)) (∫ s : Disk, f s ∂(μ : Measure Disk))
    linarith [hN n ((le_max_left N 1).trans hn)])

end OMA.BurauProof

namespace OMA.BurauProof

open MeasureTheory Filter Set OMA.S_arxiv_2402_06771
open scoped Topology Laplacian ContDiff BoundedContinuousFunction

theorem root_convergence :
    ∃ (lyapunov : ℂ → ℝ) (ν : Measure ℂ),
      (∀ z : ℂ, z ≠ 0 → Tendsto (fun n => averageLogNorm n z) atTop (𝓝 (lyapunov z))) ∧
      IsProbabilityMeasure ν ∧
      (∃ K : Set ℂ, IsCompact K ∧ ν Kᶜ = 0) ∧
      (∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        Integrable (fun z => potential lyapunov z * (Δ f) z) ∧
        (∫ z, f z ∂ν) = (∫ z, potential lyapunov z * (Δ f) z) / (2 * Real.pi)) ∧
      ∀ᵐ word ∂fairWord, ∀ f : ℂ →ᵇ ℝ,
        Tendsto (fun n => rootAverage word n f) atTop (𝓝 (∫ z, f z ∂ν)) := by
  obtain ⟨μ,hμ⟩ := limit_on_disk
  refine ⟨Lexp,planeMeasure μ,fun _ hz => registered_exponent hz,plane_prob μ,
    ⟨rootDisk,isCompact_closedBall _ _,plane_support μ⟩,?_,?_⟩
  · intro f hf hs
    obtain ⟨w,hw⟩ := typical_ae.exists
    exact ⟨(surface_test hw hf hs).1,(plane_test μ hf.continuous).trans (hμ hf hs)⟩
  · filter_upwards [typical_ae] with w hw
    intro f
    rw [plane_test μ f.continuous]
    exact quotient_limit hw f (smooth_test_dense hμ hw f)

end OMA.BurauProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_06771.main := by
  exact OMA.BurauProof.root_convergence
