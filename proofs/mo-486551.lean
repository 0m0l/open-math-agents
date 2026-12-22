import OMAStatements.S_mo_486551

section
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open Module Ideal OMA.S_mo_486551
open scoped nonZeroDivisors

noncomputable section
namespace PrimeBoxes

variable {K : Type} [Field K] [NumberField K] {d : ℕ} {I : Ideal (𝓞 K)}

/-!
# Coordinates of an ideal in the mixed embedding

The integer basis maps to a basis of a full lattice. Its continuous real
coordinate map controls both directions of the comparison. A unit moves
any generator into the fundamental cone. Scaling by the reciprocal of the
target radius then puts the image in the bounded norm-one region.
-/

/-- The number of coefficients is the field degree. -/
theorem degree_eq (hI : I ≠ ⊥) (b : Basis (Fin d) ℤ I) : d = finrank ℚ K := by
  have h : finrank ℤ I = finrank ℤ (𝓞 K) :=
    Ideal.finrank_eq_finrank (Free.chooseBasis ℤ (𝓞 K)) I hI
  rwa [finrank_eq_card_basis b, Fintype.card_fin, RingOfIntegers.rank] at h

theorem degree_pos (hI : I ≠ ⊥) (b : Basis (Fin d) ℤ I) : 0 < d :=
  degree_eq hI b ▸ Module.finrank_pos

def emb (a : 𝓞 K) := mixedEmbedding K (a : K)

theorem emb_norm (a : 𝓞 K) :
    mixedEmbedding.norm (emb a) = (absNorm (Ideal.span {a}) : ℝ) := by
  rw [emb, mixedEmbedding.norm_eq_norm, absNorm_span_singleton, Nat.cast_natAbs,
    ← Rat.cast_intCast, Int.cast_abs, Algebra.coe_norm_int]

/-- Identify an integral ideal with its image lattice. -/
def latticeEquiv (J : (Ideal (𝓞 K))⁰) :
    (J : Ideal (𝓞 K)) ≃ₗ[ℤ] idealLattice K (FractionalIdeal.mk0 K J) := by
  let f : (J : Ideal (𝓞 K)) →ₗ[ℤ] idealLattice K (FractionalIdeal.mk0 K J) :=
    { toFun := fun a ↦ ⟨emb a.val, by
        rw [mem_idealLattice, FractionalIdeal.coe_mk0]
        exact ⟨_, ⟨_, a.property, rfl⟩, rfl⟩⟩
      map_add' := fun a b ↦ Subtype.ext (by simp [emb])
      map_smul' := fun n a ↦ Subtype.ext (by simp [emb]) }
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro a b h
    exact Subtype.ext (RingOfIntegers.ext ((mixedEmbedding_injective K)
      (congrArg Subtype.val h)))
  · rintro ⟨x, hx⟩
    rw [mem_idealLattice, FractionalIdeal.coe_mk0] at hx
    obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := hx
    exact ⟨⟨a, ha⟩, rfl⟩

open scoped Classical in
theorem real_coordinates (hI : I ≠ ⊥) (b : Basis (Fin d) ℤ I) :
    ∃ e : mixedSpace K ≃L[ℝ] (Fin d → ℝ),
      ∀ a : I, e (emb a.val) = fun i ↦ (b.equivFun a i : ℝ) := by
  let J : (Ideal (𝓞 K))⁰ := ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩
  let f := latticeEquiv J
  let b' := b.map f
  refine ⟨(b'.ofZLatticeBasis ℝ (idealLattice K (FractionalIdeal.mk0 K J))).equivFunL, fun a ↦ ?_⟩
  funext i
  rw [Basis.equivFunL_apply]
  change (b'.ofZLatticeBasis ℝ (idealLattice K (FractionalIdeal.mk0 K J))).repr (f a).val i = _
  rw [Basis.ofZLatticeBasis_repr_apply]
  simp [b', Basis.equivFun_apply]

def InBox (B : ℕ) (x : Fin d → ℤ) : Prop :=
  ∀ i, -(B : ℤ) ≤ x i ∧ x i ≤ (B : ℤ)

theorem inBox_iff (B : ℕ) (x : Fin d → ℤ) :
    InBox B x ↔ ‖fun i ↦ (x i : ℝ)‖ ≤ (B : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  simp only [InBox, Real.norm_eq_abs, abs_le]
  norm_cast

open scoped Classical in
theorem box_bounds (hI : I ≠ ⊥) (b : Basis (Fin d) ℤ I) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : I,
      ‖fun i ↦ (b.equivFun a i : ℝ)‖ ≤ C * ‖emb a.val‖ ∧
      ‖emb a.val‖ ≤ C * ‖fun i ↦ (b.equivFun a i : ℝ)‖ := by
  obtain ⟨e, he⟩ := real_coordinates hI b
  let C := 1 + ‖e.toContinuousLinearMap‖ + ‖e.symm.toContinuousLinearMap‖
  refine ⟨C, by unfold C; positivity, fun a ↦ ?_⟩
  rw [← he]
  constructor
  · exact (e.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (by unfold C; linarith [norm_nonneg e.symm.toContinuousLinearMap])
        (norm_nonneg _))
  · have h := e.symm.toContinuousLinearMap.le_opNorm (e (emb a.val))
    rw [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (by unfold C; linarith [norm_nonneg e.toContinuousLinearMap]) (norm_nonneg _))


open scoped Classical in
theorem balanced (K : Type) [Field K] [NumberField K] :
    ∃ M : ℝ, 0 < M ∧ ∀ (a : 𝓞 K), a ≠ 0 → ∀ R : ℝ, 0 < R →
      (absNorm (Ideal.span {a}) : ℝ) ≤ R ^ finrank ℚ K →
      ∃ y : 𝓞 K, Ideal.span {y} = Ideal.span {a} ∧ ‖emb y‖ ≤ M * R := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (isBounded_normLeOne K)
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro a ha R hR hn
  have hne : mixedEmbedding.norm (emb a) ≠ 0 := by
    rw [emb, mixedEmbedding.norm_eq_norm]
    simp [ha]
  obtain ⟨u, hu⟩ := exists_unit_smul_mem hne
  have h : R⁻¹ • (u • emb a) ∈ normLeOne K := by
    refine mem_normLeOne.mpr ⟨smul_mem_of_mem hu (inv_ne_zero hR.ne'), ?_⟩
    rw [mixedEmbedding.norm_smul, norm_unit_smul, emb_norm, abs_of_pos (inv_pos.mpr hR),
      inv_pow, inv_mul_le_iff₀ (pow_pos hR _), mul_one]
    exact hn
  refine ⟨u.val * a, Ideal.span_singleton_mul_left_unit u.isUnit a, ?_⟩
  have he : emb (u.val * a) = u • emb a := unit_smul_eq_iff_mul_eq.mpr rfl |>.symm
  have hb := (hM _ h).trans (le_max_left M 1)
  rw [_root_.norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_le_iff₀ hR] at hb
  rwa [he, mul_comm]

end PrimeBoxes
end
end

section
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open Module Ideal OMA.S_mo_486551
open scoped nonZeroDivisors

noncomputable section
namespace PrimeBoxes

variable {K : Type} [Field K] [NumberField K] {d : ℕ} {I : Ideal (𝓞 K)}

/-!
# Counting primes by their generators

For a prime of inverse class, the product with the original ideal is
principal. A choice of a sufficiently small generator gives a point of
the inclusive box. Cancellation of the original ideal recovers the prime.
-/

/-- Tuples counted by the source statement. -/
abbrev Good (b : Basis (Fin d) ℤ I) (B : ℕ) :=
  {x : Fin d → ℤ // InBox B x ∧
    ∃ P : Ideal (𝓞 K), P.IsPrime ∧ P ≠ ⊥ ∧
      Ideal.span {((∑ i, x i • b i : I) : 𝓞 K)} = I * P}

instance goodFinite (b : Basis (Fin d) ℤ I) (B : ℕ) : Finite (Good b B) := by
  let f : Good b B → Set.Icc (fun _ : Fin d ↦ -(B : ℤ)) (fun _ ↦ (B : ℤ)) :=
    fun x ↦ ⟨x.val, fun i ↦ (x.property.1 i).1, fun i ↦ (x.property.1 i).2⟩
  refine Finite.of_injective f ?_
  intro x y h
  have hxy := congrArg Subtype.val h
  exact Subtype.ext hxy

abbrev ClassPrimes (C : ClassGroup (𝓞 K)) (X : ℝ) :=
  {P : (Ideal (𝓞 K))⁰ // (P : Ideal (𝓞 K)).IsPrime ∧
    ClassGroup.mk0 P = C ∧ (absNorm P.val : ℝ) ≤ X}

def invClass (hI : I ≠ ⊥) : ClassGroup (𝓞 K) :=
  (ClassGroup.mk0 (⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩ : (Ideal (𝓞 K))⁰))⁻¹

theorem small_generator (hI : I ≠ ⊥) (b : Basis (Fin d) ℤ I) :
    ∃ α : ℝ, 0 < α ∧ ∀ B : ℕ, 0 < B →
      ∀ P : ClassPrimes (invClass hI) (α * (B : ℝ) ^ d),
        ∃ x : Fin d → ℤ, InBox B x ∧
          Ideal.span {((∑ i, x i • b i : I) : 𝓞 K)} = I * P.val.val := by
  classical
  obtain ⟨C, hC, hc⟩ := box_bounds hI b
  obtain ⟨M, hM, hm⟩ := balanced K
  have hN : 0 < (absNorm I : ℝ) := by
    exact_mod_cast absNorm_pos_of_nonZeroDivisors
      (⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩ : (Ideal (𝓞 K))⁰)
  refine ⟨((C * M) ^ d * absNorm I : ℝ)⁻¹, by positivity, ?_⟩
  intro B hB P
  obtain ⟨a, ha, he⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp P.property.2.1
  change P.val.val * I = Ideal.span {a} at he
  rw [mul_comm] at he
  have hn : (absNorm (Ideal.span {a}) : ℝ) ≤ ((B : ℝ) / (C * M)) ^ finrank ℚ K := by
    rw [← he, map_mul, Nat.cast_mul, ← degree_eq hI b, div_pow, le_div_iff₀ (by positivity)]
    have h := P.property.2.2
    rw [le_inv_mul_iff₀ (by positivity)] at h
    convert h using 1
    ring
  obtain ⟨y, hy, hb⟩ := hm a ha _ (by positivity) hn
  rw [← he] at hy
  have hym : y ∈ I := Ideal.mul_le_left (hy ▸ Ideal.mem_span_singleton_self y : y ∈ I * P.val.val)
  let z : I := ⟨y, hym⟩
  refine ⟨b.equivFun z, (inBox_iff _ _).mpr ?_, ?_⟩
  · refine (hc z).1.trans ((mul_le_mul_of_nonneg_left hb hC.le).trans ?_)
    exact le_of_eq (by field_simp)
  · rw [← Basis.equivFun_symm_apply, LinearEquiv.symm_apply_apply]
    exact hy

/-- A lower bound before applying any prime distribution result. -/
theorem lower_reduction (hI : I ≠ ⊥) (b : Basis (Fin d) ℤ I) :
    ∃ α : ℝ, 0 < α ∧ ∀ B : ℕ, 0 < B →
      Nat.card (ClassPrimes (invClass hI) (α * (B : ℝ) ^ d)) ≤ goodTuples b B := by
  obtain ⟨α, hα, h⟩ := small_generator hI b
  refine ⟨α, hα, fun B hB ↦ ?_⟩
  choose x hx hxP using h B hB
  let f : ClassPrimes (invClass hI) (α * (B : ℝ) ^ d) → Good b B :=
    fun P ↦ ⟨x P, hx P, P.val.val, P.property.1, nonZeroDivisors.coe_ne_zero P.val, hxP P⟩
  refine Nat.card_le_card_of_injective (β := Good b B) f ?_
  intro P Q he
  have h' : x P = x Q := Subtype.ext_iff.mp he
  exact Subtype.ext (Subtype.ext (mul_left_cancel₀ (show I ≠ 0 from hI)
    (by rw [← hxP P, ← hxP Q, h'])))

open Filter

/-- The one-sided estimate required for a single ideal class. -/
def PrimeLower (A : ClassGroup (𝓞 K)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop,
    c * X / Real.log X ≤ (Nat.card (ClassPrimes A X) : ℝ)

theorem lower_bound (hI : I ≠ ⊥) (b : Basis (Fin d) ℤ I)
    (hp : PrimeLower (invClass hI)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ B : ℕ in atTop, c / Real.log B ≤
      (goodTuples b B : ℝ) / (2 * (B : ℝ)) ^ d := by
  obtain ⟨α, hα, h⟩ := lower_reduction hI b
  obtain ⟨c, hc, hp⟩ := hp
  have hd := degree_pos hI b
  have ht : Tendsto (fun B : ℕ ↦ α * (B : ℝ) ^ d) atTop atTop :=
    Tendsto.const_mul_atTop hα ((tendsto_pow_atTop hd.ne').comp tendsto_natCast_atTop_atTop)
  refine ⟨c * α / ((d + 1 : ℝ) * 2 ^ d), by positivity, ?_⟩
  filter_upwards [ht.eventually hp, ht.eventually (eventually_gt_atTop 1),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop α),
    eventually_gt_atTop 1] with B hp' hx hB hb
  have h1 : (1 : ℝ) < B := by exact_mod_cast hb
  have hL := Real.log_pos h1
  have hX := Real.log_pos hx
  have hlog : Real.log (α * (B : ℝ) ^ d) ≤ (d + 1 : ℝ) * Real.log B := by
    rw [Real.log_mul hα.ne' (by positivity), Real.log_pow]
    linarith [Real.log_le_log hα hB]
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (hp'.trans (Nat.cast_le.mpr (h B (by omega))))
  refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) hX hlog)
  rw [mul_pow]
  exact le_of_eq (by field_simp)

end PrimeBoxes
end
end

section
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open Module Ideal OMA.S_mo_486551
open scoped nonZeroDivisors

noncomputable section
namespace PrimeBoxes

variable {K : Type} [Field K] [NumberField K] {d : ℕ} {I : Ideal (𝓞 K)}

open InfinitePlace Finset

theorem card_by_fibers {A D : Type} (s : Finset A) (t : Finset D) (f : A → D)
    (h : ∀ a ∈ s, f a ∈ t) (N : ℕ)
    (hb : ∀ u : Finset A, u ⊆ s → (∀ x ∈ u, ∀ y ∈ u, f x = f y) → u.card ≤ N) :
    s.card ≤ t.card * N := by
  classical
  have hm : Set.MapsTo f (s : Set A) (t : Set D) := fun _ ha ↦ h _ ha
  rw [card_eq_sum_card_fiberwise hm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun i _ ↦ hb _ (filter_subset _ _) ?_
  exact fun _ hx _ hy ↦ (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm

def smallInts (K : Type) [Field K] [NumberField K] :=
  {a : 𝓞 K | ∀ w : InfinitePlace K, w (a : K) ≤ Real.exp 1}

theorem finite_smallInts : (smallInts K).Finite := by
  refine Set.Finite.of_finite_image ?_ (RingOfIntegers.coe_injective (K := K)).injOn
  refine (Embeddings.finite_of_norm_le K ℂ (Real.exp 1)).subset ?_
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨a.property, (InfinitePlace.le_iff_le _ _).mp ha⟩

def deficit (R : ℝ) (a : 𝓞 K) (w : InfinitePlace K) :=
  Real.log R - Real.log (w (a : K))

theorem deficit_bound {a : 𝓞 K} (ha : a ≠ 0) {R : ℝ} (hR : 0 < R)
    (hb : ∀ w : InfinitePlace K, w (a : K) ≤ R) {p : ℝ} (hp : 0 < p)
    (hn : p ≤ absNorm (Ideal.span {a})) (w : InfinitePlace K) :
    0 ≤ deficit R a w ∧ deficit R a w ≤ Real.log (R ^ finrank ℚ K / p) := by
  classical
  have hv (v : InfinitePlace K) : 0 < v (a : K) :=
    InfinitePlace.pos_iff.mpr (RingOfIntegers.coe_ne_zero_iff.mpr ha)
  have h (v : InfinitePlace K) : 0 ≤ deficit R a v :=
    sub_nonneg.mpr (Real.log_le_log (hv v) (hb v))
  refine ⟨h w, ?_⟩
  calc
    _ ≤ (mult w : ℝ) * deficit R a w :=
      le_mul_of_one_le_left (h w) (by exact_mod_cast (mult_pos (w := w)))
    _ ≤ ∑ v : InfinitePlace K, (mult v : ℝ) * deficit R a v :=
      single_le_sum (f := fun v : InfinitePlace K ↦ (mult v : ℝ) * deficit R a v)
        (fun v _ ↦ mul_nonneg (by positivity) (h v)) (mem_univ w)
    _ = Real.log (R ^ finrank ℚ K) - Real.log (absNorm (Ideal.span {a})) := by
      rw [← emb_norm, emb, mixedEmbedding.norm_eq_norm, ← prod_eq_abs_norm,
        Real.log_prod (fun v _ ↦ (pow_pos (hv v) _).ne'), Real.log_pow]
      simp only [deficit, mul_sub, sum_sub_distrib, Real.log_pow, ← sum_mul,
        ← Nat.cast_sum, sum_mult_eq]
    _ ≤ _ := by
      rw [Real.log_div (by positivity) hp.ne']
      exact sub_le_sub_left (Real.log_le_log hp hn) _

def cell (R : ℝ) (a : 𝓞 K) (w : InfinitePlace K) := ⌊deficit R a w⌋₊

theorem small_of_cell {R : ℝ} {a b : 𝓞 K} (ha : a ≠ 0) (hb : b ≠ 0)
    (_hR : 0 < R) (hba : ∀ w : InfinitePlace K, w (b : K) ≤ R)
    (hc : cell R a = cell R b) {u : 𝓞 K} (hu : a * u = b) :
    u ∈ smallInts K := by
  intro w
  have hv : 0 < w (a : K) :=
    InfinitePlace.pos_iff.mpr (RingOfIntegers.coe_ne_zero_iff.mpr ha)
  have hw : 0 < w (b : K) :=
    InfinitePlace.pos_iff.mpr (RingOfIntegers.coe_ne_zero_iff.mpr hb)
  have h₁ := Nat.lt_floor_add_one (deficit R a w)
  have h₂ := Nat.floor_le (show 0 ≤ deficit R b w from
    sub_nonneg.mpr (Real.log_le_log hw (hba w)))
  have h₃ : ⌊deficit R a w⌋₊ = ⌊deficit R b w⌋₊ := congrFun hc w
  rw [h₃] at h₁
  unfold deficit at h₁ h₂
  have h : w (b : K) ≤ w (a : K) * Real.exp 1 := by
    rw [← Real.log_le_log_iff hw (by positivity), Real.log_mul hv.ne' (by positivity),
      Real.log_exp]
    linarith
  rw [← hu, show ((a * u : 𝓞 K) : K) = (a : K) * (u : K) from rfl, map_mul] at h
  exact (mul_le_mul_iff_right₀ hv).mp h

theorem packed {A : Type} (s : Finset A) (a : A → 𝓞 K) (hi : Function.Injective a)
    {R p : ℝ} (hR : 0 < R) (hp : 0 < p)
    (ha : ∀ x ∈ s, a x ≠ 0)
    (hb : ∀ x ∈ s, ∀ w : InfinitePlace K, w (a x : K) ≤ R)
    (hn : ∀ x ∈ s, p ≤ absNorm (Ideal.span {a x}))
    (he : ∀ x ∈ s, ∀ y ∈ s, Ideal.span {a x} = Ideal.span {a y}) :
    s.card ≤ (⌊Real.log (R ^ finrank ℚ K / p)⌋₊ + 1) ^ Fintype.card (InfinitePlace K) *
      Nat.card (smallInts K) := by
  classical
  let k := ⌊Real.log (R ^ finrank ℚ K / p)⌋₊
  let f (x : A) (w : InfinitePlace K) : Fin (k + 1) :=
    ⟨min (cell R (a x) w) k, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hf (x) (hx : x ∈ s) (w) : (f x w).val = cell R (a x) w :=
    min_eq_left (Nat.floor_mono (deficit_bound (ha x hx) hR (hb x hx) hp (hn x hx) w).2)
  have ht : (univ : Finset (InfinitePlace K → Fin (k + 1))).card =
      (k + 1) ^ Fintype.card (InfinitePlace K) := by simp
  change s.card ≤ (k + 1) ^ Fintype.card (InfinitePlace K) * _
  rw [← ht]
  refine card_by_fibers s _ f (fun _ _ ↦ mem_univ _) _ ?_
  intro t hts h
  rcases t.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  have hex (y : t) : ∃ u : smallInts K, a x * u.val = a y.val := by
    have hy := hts y.property
    obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (he x (hts hx) y.val hy)
    have hc : cell R (a x) = cell R (a y.val) := by
      ext w
      rw [← hf x (hts hx), ← hf _ hy, h x hx y.val y.property]
    exact ⟨⟨u.val, small_of_cell (ha x (hts hx)) (ha _ hy) hR (hb _ hy) hc hu⟩, hu⟩
  choose g hg using hex
  have : Finite (smallInts K) := finite_smallInts.to_subtype
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective g ?_
  intro y z hyz
  exact Subtype.ext (hi (by rw [← hg y, ← hg z, hyz]))

end PrimeBoxes
end
end

section
open Finset Real
noncomputable section
namespace PrimeBoxes

def level (T : ℝ) (p : ℕ) : ℕ := ⌊log (T / p)⌋₊ + 1

theorem prime_level {T : ℝ} {p : ℕ} (hp : p.Prime) (hle : (p : ℝ) ≤ T) :
    (p : ℝ) ≤ T * exp 1 * exp (-1) ^ level T p ∧
    log T ≤ 3 * (level T p : ℝ) * log p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hT : 0 < T := hp0.trans_le hle
  have h₁ := Nat.floor_le (log_nonneg ((one_le_div hp0).mpr hle))
  have h₂ := Nat.lt_floor_add_one (log (T / p))
  have h₃ : (level T p : ℝ) = (⌊log (T / p)⌋₊ : ℝ) + 1 := by simp [level]
  have h₄ : 1 ≤ (level T p : ℝ) := by rw [h₃]; simp
  rw [log_div hT.ne' hp0.ne'] at h₁ h₂ h₃
  constructor
  · rw [← log_le_log_iff hp0 (by positivity), log_mul (by positivity) (by positivity),
      log_mul hT.ne' (by positivity), log_pow, log_exp, log_exp]
    linarith
  · have hlog : 1 / 2 ≤ log p := by linarith [log_le_log (by norm_num) hp2, log_two_gt_d9]
    nlinarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ (level T p : ℝ) by positivity),
      le_mul_of_one_le_left (by linarith : 0 ≤ log p) h₄]

theorem prime_log_sum (s : Finset ℕ) (Y : ℝ) (hY : 0 ≤ Y)
    (hs : ∀ p ∈ s, p.Prime ∧ (p : ℝ) ≤ Y) :
    ∑ p ∈ s, log p ≤ log 4 * Y := by
  refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x hY)
  unfold Chebyshev.theta
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro p h
    obtain ⟨hp, hy⟩ := hs p h
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos, Nat.le_floor hy⟩, hp⟩
  · intro p h _
    exact log_nonneg (by exact_mod_cast (mem_filter.mp h).2.one_le)

def moment (r : ℕ) := ∑' k : ℕ, (k : ℝ) ^ (r + 1) * exp (-1) ^ k

/-- Sum over logarithmic intervals. Chebyshev controls the sum of prime logarithms
in each interval, leaving a convergent polynomial moment of a geometric series. -/
theorem weighted_prime_sum (s : Finset ℕ) (T : ℝ) (hT : 0 < T)
    (hs : ∀ p ∈ s, p.Prime ∧ (p : ℝ) ≤ T) (r : ℕ) :
    ∑ p ∈ s, (level T p : ℝ) ^ r * log T ≤
      3 * log 4 * exp 1 * T * moment r := by
  let f (k : ℕ) := (k : ℝ) ^ (r + 1) * exp (-1) ^ k
  have hf : Summable f := summable_pow_mul_geometric_of_norm_lt_one _
    (by rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_lt_one_iff]; norm_num)
  let u := s.image (level T)
  have ht (p) (h : p ∈ s) : level T p ∈ u := mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to ht]
  have h4 : 0 < log 4 := log_pos (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hf.sum_le_tsum u (fun k _ ↦ by positivity)) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun k _ ↦ ?_
  let t := s.filter fun p ↦ level T p = k
  have hs' (p) (h : p ∈ t) : p.Prime ∧ (p : ℝ) ≤ T * exp 1 * exp (-1) ^ k := by
    obtain ⟨h₁, h₂⟩ := mem_filter.mp h
    rw [← h₂]
    exact ⟨(hs p h₁).1, (prime_level (hs p h₁).1 (hs p h₁).2).1⟩
  calc
    _ ≤ ∑ p ∈ t, 3 * (k : ℝ) ^ (r + 1) * log p := by
      refine sum_le_sum fun p h ↦ ?_
      obtain ⟨h₁, h₂⟩ := mem_filter.mp h
      rw [← h₂, pow_succ]
      exact (mul_le_mul_of_nonneg_left (prime_level (hs p h₁).1 (hs p h₁).2).2
        (by positivity : 0 ≤ (level T p : ℝ) ^ r)).trans_eq (by ring)
    _ ≤ 3 * (k : ℝ) ^ (r + 1) * (log 4 * (T * exp 1 * exp (-1) ^ k)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (prime_log_sum t _ (by positivity) hs') (by positivity)
    _ = _ := by ring

theorem chebyshev_fibers {A : Type} (s : Finset A) (p : A → ℕ) {T : ℝ} (hT : 1 ≤ T)
    (hp : ∀ x ∈ s, (p x).Prime ∧ (p x : ℝ) ≤ T)
    (r D : ℕ) (h : ∀ t : Finset A, t ⊆ s → ∀ q : ℕ,
      (∀ x ∈ t, p x = q) → t.card ≤ D * level T q ^ r) :
    s.card * log T ≤ (D : ℝ) * (3 * log 4 * exp 1 * T * moment r) := by
  have hs (q) (hq : q ∈ s.image p) : q.Prime ∧ (q : ℝ) ≤ T := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hq
    exact hp x hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (weighted_prime_sum _ T (by linarith) hs r) (Nat.cast_nonneg D))
  rw [card_eq_sum_card_image p s, Nat.cast_sum, sum_mul, mul_sum]
  refine sum_le_sum fun q _ ↦ ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (log_nonneg hT)
  exact_mod_cast h _ (filter_subset _ _) q (fun _ hx ↦ (mem_filter.mp hx).2)

open NumberField Module Ideal

variable {K : Type} [Field K] [NumberField K]

theorem rational_below (P : Ideal (𝓞 K)) (hP : P.IsPrime) (hne : P ≠ ⊥) :
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ P ∧ p ≤ absNorm P := by
  have : P.IsMaximal := hP.isMaximal hne
  obtain ⟨p, n, hn, hm, hp, he⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  exact ⟨p, hp, hm, he.symm ▸ Nat.le_self_pow hn.ne' p⟩

theorem primes_over (K : Type) [Field K] [NumberField K] {p : ℕ} (hp : p.Prime) :
    ∃ t : Finset (Ideal (𝓞 K)), t.card ≤ finrank ℚ K ∧
      ∀ P : Ideal (𝓞 K), P.IsPrime → (p : 𝓞 K) ∈ P → P ∈ t := by
  have h := Nat.prime_iff_prime_int.mp hp
  have : (Ideal.span {(p : ℤ)}).IsMaximal := h.isMaximal_span_singleton
  classical
  let J := Ideal.span {(p : ℤ)}
  let S := J.primesOver (𝓞 K)
  refine ⟨S.toFinset, ?_, ?_⟩
  · rw [Set.toFinset_card, ← RingOfIntegers.rank,
      ← Ideal.sum_ramification_inertia_eq_finrank J (𝓞 K), ← Finset.card_univ, card_eq_sum_ones]
    exact sum_le_sum fun q _ ↦ Nat.mul_pos (Ideal.ramificationIdx_pos q.val ℤ)
      (Ideal.inertiaDeg_pos q.val ℤ)
  intro P hP hm
  refine Set.mem_toFinset.mpr ⟨hP, (Ideal.liesOver_span_iff hP.ne_top h).mpr ?_⟩
  simpa using hm

end PrimeBoxes
end
end

section
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open Module Ideal OMA.S_mo_486551
open scoped nonZeroDivisors

noncomputable section
namespace PrimeBoxes

variable {K : Type} [Field K] [NumberField K] {d : ℕ} {I : Ideal (𝓞 K)}

open Finset

def multiplicity (K : Type) [Field K] [NumberField K] :=
  finrank ℚ K * Nat.card (smallInts K)

theorem fiber_bound {A : Type} (s : Finset A) (a : A → 𝓞 K) (hi : Function.Injective a)
    (P : A → Ideal (𝓞 K)) {R : ℝ} (hR : 0 < R) {p : ℕ} (hp : p.Prime)
    (ha : ∀ x ∈ s, a x ≠ 0)
    (hb : ∀ x ∈ s, ∀ w : InfinitePlace K, w (a x : K) ≤ R)
    (hn : ∀ x ∈ s, (p : ℝ) ≤ absNorm (Ideal.span {a x}))
    (he : ∀ x ∈ s, Ideal.span {a x} = I * P x)
    (hP : ∀ x ∈ s, (P x).IsPrime ∧ (p : 𝓞 K) ∈ P x) :
    s.card ≤ multiplicity K * level (R ^ finrank ℚ K) p ^ Fintype.card (InfinitePlace K) := by
  obtain ⟨t, ht, h⟩ := primes_over K hp
  let m := level (R ^ finrank ℚ K) p ^ Fintype.card (InfinitePlace K)
  have hcard : s.card ≤ t.card * (m * Nat.card (smallInts K)) := by
    refine card_by_fibers s t P (fun x hx ↦ h _ (hP x hx).1 (hP x hx).2) _ ?_
    intro u hu hsame
    refine packed u a hi hR (Nat.cast_pos.mpr hp.pos)
      (fun x hx ↦ ha x (hu hx)) (fun x hx ↦ hb x (hu hx)) (fun x hx ↦ hn x (hu hx)) ?_
    intro x hx y hy
    rw [he x (hu hx), he y (hu hy), hsame x hx y hy]
  refine hcard.trans ((Nat.mul_le_mul_right _ ht).trans_eq ?_)
  unfold multiplicity m
  ring

def upperConst (K : Type) [Field K] [NumberField K] : ℝ :=
  multiplicity K * (3 * Real.log 4 * Real.exp 1 * moment (Fintype.card (InfinitePlace K)))

theorem count_bound {A : Type} [Fintype A] (a : A → 𝓞 K) (hi : Function.Injective a)
    (hI : I ≠ ⊥) (P : A → Ideal (𝓞 K)) {R : ℝ} (hR : 1 ≤ R)
    (hb : ∀ x, ∀ w : InfinitePlace K, w (a x : K) ≤ R)
    (he : ∀ x, Ideal.span {a x} = I * P x)
    (hP : ∀ x, (P x).IsPrime ∧ P x ≠ ⊥) :
    Fintype.card A * Real.log (R ^ finrank ℚ K) ≤ upperConst K * R ^ finrank ℚ K := by
  classical
  choose p hp hm hle using fun x ↦ rational_below (P x) (hP x).1 (hP x).2
  have ha (x) : a x ≠ 0 := by
    rw [Ne, ← Ideal.span_singleton_eq_bot, he]
    exact mul_ne_zero (show I ≠ 0 from hI) (show P x ≠ 0 from (hP x).2)
  have hn (x) : (p x : ℝ) ≤ absNorm (Ideal.span {a x}) := by
    rw [he, map_mul]
    have hN := absNorm_pos_of_nonZeroDivisors
      (⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩ : (Ideal (𝓞 K))⁰)
    exact_mod_cast (hle x).trans (Nat.le_mul_of_pos_left _ hN)
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have hT (x) : (p x : ℝ) ≤ R ^ finrank ℚ K := by
    have hpx := Nat.cast_pos (α := ℝ) |>.mpr (hp x).pos
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    have h := deficit_bound (ha x) hR' (hb x) hpx (hn x) w
    exact (one_le_div hpx).mp ((Real.log_nonneg_iff (by positivity)).mp (h.1.trans h.2))
  rw [← card_univ]
  refine (chebyshev_fibers univ p (one_le_pow₀ hR) (fun x _ ↦ ⟨hp x, hT x⟩)
    (Fintype.card (InfinitePlace K)) (multiplicity K) ?_).trans_eq (by unfold upperConst; ring)
  intro t _ q hq
  rcases t.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  have hprime : q.Prime := hq x hx ▸ hp x
  refine fiber_bound t a hi P hR' hprime (fun y _ ↦ ha y) (fun y _ ↦ hb y)
    (fun y hy ↦ by rw [← hq y hy]; exact hn y) (fun y _ ↦ he y) ?_
  intro y hy
  rw [← hq y hy]
  exact ⟨(hP y).1, hm y⟩

open Filter

/-- Uniform upper estimate for each fixed basis. -/
theorem upper_bound (hI : I ≠ ⊥) (b : Basis (Fin d) ℤ I) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℕ in atTop, (goodTuples b B : ℝ) / (2 * (B : ℝ)) ^ d ≤
      C / Real.log B := by
  classical
  obtain ⟨c, _, hc⟩ := box_bounds hI b
  let D := max c 1
  have hD : 1 ≤ D := le_max_right _ _
  let U := max (upperConst K) 1
  have hU : 1 ≤ U := le_max_right _ _
  refine ⟨U * D ^ d / 2 ^ d, by have := zero_lt_one.trans_le hU; have := zero_lt_one.trans_le hD
                                positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 1] with B hB
  have hb : (1 : ℝ) < B := by exact_mod_cast hB
  have hR : (B : ℝ) ≤ D * B := le_mul_of_one_le_left (by positivity) hD
  let := Fintype.ofFinite (Good b B)
  let a (x : Good b B) : 𝓞 K := (b.equivFun.symm x.val).val
  have hi : Function.Injective a := fun _ _ h ↦
    Subtype.ext (b.equivFun.symm.injective (Subtype.ext h))
  choose P hP hn he using fun x : Good b B ↦ x.property.2
  have he' (x) : Ideal.span {a x} = I * P x := by
    simpa only [a, Basis.equivFun_symm_apply] using he x
  have h (x : Good b B) (w : InfinitePlace K) : w (a x : K) ≤ D * B := by
    have hx := (hc (b.equivFun.symm x.val)).2
    rw [LinearEquiv.apply_symm_apply] at hx
    have hxb := (inBox_iff B _).mp x.property.1
    have hw : w (a x : K) ≤ ‖emb (a x)‖ := by
      rw [norm_eq_sup'_normAtPlace, ← normAtPlace_apply]
      exact le_sup' (fun v ↦ normAtPlace v (emb (a x))) (mem_univ w)
    exact hw.trans (hx.trans (mul_le_mul (le_max_left _ _) hxb (norm_nonneg _)
      (zero_le_one.trans hD)))
  have H := count_bound a hi hI P (hb.le.trans hR) h he' (fun x ↦ ⟨hP x, hn x⟩)
  rw [← degree_eq hI b] at H
  have ht : Real.log B ≤ Real.log ((D * B) ^ d) :=
    Real.log_le_log (by positivity) (hR.trans (le_self_pow₀ (hb.le.trans hR) (degree_pos hI b).ne'))
  change (Nat.card (Good b B) : ℝ) / _ ≤ _
  rw [Nat.card_eq_fintype_card, div_le_div_iff₀ (by positivity) (Real.log_pos hb)]
  refine (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans (H.trans ?_)
  refine (mul_le_mul_of_nonneg_right (show upperConst K ≤ U from le_max_left _ _)
    (by positivity)).trans_eq ?_
  rw [mul_pow, mul_pow]
  field_simp

end PrimeBoxes
end
end

section
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open Module Ideal OMA.S_mo_486551
open scoped nonZeroDivisors

noncomputable section
namespace PrimeBoxes

variable {K : Type} [Field K] [NumberField K] {d : ℕ} {I : Ideal (𝓞 K)}

open Finset Filter

def primesUpTo (K : Type) [Field K] [NumberField K] (X : ℝ) :
    Finset (Ideal (𝓞 K))⁰ := by
  classical
  exact ((Ideal.finite_setOfPred_absNorm_le₀ (S := 𝓞 K) ⌊X⌋₊).toFinset).filter
    (fun P ↦ P.val.IsPrime ∧ (absNorm P.val : ℝ) ≤ X)

theorem mem_primesUpTo {P : (Ideal (𝓞 K))⁰} {X : ℝ} :
    P ∈ primesUpTo K X ↔ P.val.IsPrime ∧ (absNorm P.val : ℝ) ≤ X := by
  classical
  simp only [primesUpTo, mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨And.right, fun h ↦ ⟨Nat.le_floor h.2, h⟩⟩

open scoped Classical in
def inClass (C : ClassGroup (𝓞 K)) (X : ℝ) :=
  (primesUpTo K X).filter fun P ↦ ClassGroup.mk0 P = C

theorem mem_inClass {P : (Ideal (𝓞 K))⁰} {X : ℝ} {C : ClassGroup (𝓞 K)} :
    P ∈ inClass C X ↔ P.val.IsPrime ∧ ClassGroup.mk0 P = C ∧
      (absNorm P.val : ℝ) ≤ X := by
  classical
  rw [inClass, mem_filter, mem_primesUpTo]
  tauto

theorem card_inClass (C : ClassGroup (𝓞 K)) (X : ℝ) :
    (inClass C X).card = Nat.card (ClassPrimes C X) := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_inClass)

def weight (P : (Ideal (𝓞 K))⁰) : ℝ :=
  Real.log (absNorm P.val) / absNorm P.val

def mass (C : ClassGroup (𝓞 K)) (X : ℝ) : ℝ :=
  ∑ P ∈ inClass C X, weight P

theorem mass_sub_le (C : ClassGroup (𝓞 K)) {X Y : ℝ} (hX : 1 < X)
    (hY : 0 < Y) (hle : Y ≤ X) :
    mass C X - mass C Y ≤ Nat.card (ClassPrimes C X) * (Real.log X / Y) := by
  classical
  have h : inClass C Y ⊆ inClass C X := by
    intro P hP
    obtain ⟨hp, hc, hy⟩ := mem_inClass.mp hP
    exact mem_inClass.mpr ⟨hp, hc, hy.trans hle⟩
  rw [mass, mass, ← sum_sdiff_eq_sub h, ← card_inClass]
  calc
    _ ≤ ∑ _P ∈ inClass C X \ inClass C Y, Real.log X / Y := by
      refine sum_le_sum fun P hP ↦ ?_
      obtain ⟨hx, hy⟩ := mem_sdiff.mp hP
      obtain ⟨hp, hc, hn⟩ := mem_inClass.mp hx
      have hl : Y < (absNorm P.val : ℝ) :=
        lt_of_not_ge (fun hle' ↦ hy (mem_inClass.mpr ⟨hp, hc, hle'⟩))
      exact div_le_div₀ (Real.log_pos hX).le (Real.log_le_log (hY.trans hl) hn) hY hl.le
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset))
        (div_nonneg (Real.log_pos hX).le hY.le)

def Mertens (C : ClassGroup (𝓞 K)) : Prop :=
  ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ X : ℝ in atTop,
    |(Fintype.card (ClassGroup (𝓞 K)) : ℝ) * mass C X - Real.log X| ≤ E

theorem primeLower_of_mertens {C : ClassGroup (𝓞 K)} (h : Mertens C) : PrimeLower C := by
  obtain ⟨E, hE, h⟩ := h
  let H : ℝ := Fintype.card (ClassGroup (𝓞 K))
  have hH : 0 < H := by unfold H; positivity
  let β := Real.exp (-(2 * E + H))
  have hβ : 0 < β := Real.exp_pos _
  have hβ' : β ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have ht : Tendsto (fun X : ℝ ↦ β * X) atTop atTop :=
    Tendsto.const_mul_atTop hβ tendsto_id
  refine ⟨β, hβ, ?_⟩
  filter_upwards [eventually_gt_atTop 1, h, ht.eventually h] with X hX hx hy
  have hx0 := zero_lt_one.trans hX
  have hx' : -E ≤ H * mass C X - Real.log X := (abs_le.mp hx).1
  have hy' : H * mass C (β * X) - Real.log (β * X) ≤ E := (abs_le.mp hy).2
  rw [Real.log_mul hβ.ne' hx0.ne', show Real.log β = -(2 * E + H) from Real.log_exp _] at hy'
  have hsub : 1 ≤ mass C X - mass C (β * X) := by
    apply (mul_le_mul_iff_right₀ hH).mp
    linarith
  have hβX := mul_pos hβ hx0
  have hs := hsub.trans (mass_sub_le C hX hβX (mul_le_of_le_one_left hx0.le hβ'))
  rw [← mul_div_assoc, le_div_iff₀ hβX, one_mul] at hs
  exact (div_le_iff₀ (Real.log_pos hX)).mpr hs

end PrimeBoxes
end

open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open Module Ideal OMA.S_mo_486551
open scoped nonZeroDivisors

noncomputable section
namespace PrimeBoxes

variable {K : Type} [Field K] [NumberField K] {d : ℕ} {I : Ideal (𝓞 K)}

open Finset Filter

abbrev Character (K : Type) [Field K] [NumberField K] :=
  AddChar (Additive (ClassGroup (𝓞 K))) ℂ

def twist (χ : Character K) (P : (Ideal (𝓞 K))⁰) : ℂ :=
  χ (Additive.ofMul (ClassGroup.mk0 P))

theorem twist_mul (χ : Character K) (P Q : (Ideal (𝓞 K))⁰) :
    twist χ (P * Q) = twist χ P * twist χ Q := by
  rw [twist, map_mul]
  exact χ.map_add_eq_mul (Additive.ofMul (ClassGroup.mk0 P)) (Additive.ofMul (ClassGroup.mk0 Q))

theorem norm_twist (χ : Character K) (P : (Ideal (𝓞 K))⁰) : ‖twist χ P‖ = 1 :=
  AddChar.norm_apply _ _

def twistedMass (χ : Character K) (X : ℝ) : ℂ :=
  ∑ P ∈ primesUpTo K X, twist χ P * weight P

def factor (C : ClassGroup (𝓞 K)) (χ : Character K) :=
  χ (-Additive.ofMul C)

open scoped Classical in
theorem isolate_class (C : ClassGroup (𝓞 K)) (P : (Ideal (𝓞 K))⁰) :
    ∑ χ : Character K, factor C χ * twist χ P =
      if ClassGroup.mk0 P = C then (Fintype.card (ClassGroup (𝓞 K)) : ℂ) else 0 := by
  simp only [factor, twist, ← AddChar.map_add_eq_mul, AddChar.sum_apply_eq_ite]
  rw [add_comm, ← sub_eq_add_neg]
  simp [sub_eq_zero]

theorem decompose (C : ClassGroup (𝓞 K)) (X : ℝ) :
    ∑ χ : Character K, factor C χ * twistedMass χ X =
      (Fintype.card (ClassGroup (𝓞 K)) : ℂ) * mass C X := by
  classical
  simp only [twistedMass, mul_sum, ← mul_assoc]
  rw [sum_comm, mass, inClass, sum_filter, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun P _ ↦ ?_
  rw [← sum_mul, isolate_class]
  split <;> simp_all

open scoped Classical in
def mainTerm (χ : Character K) (X : ℝ) : ℂ :=
  if χ = 0 then (Real.log X : ℂ) else 0

def TwistedMertens (χ : Character K) : Prop :=
  ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ X : ℝ in atTop, ‖twistedMass χ X - mainTerm χ X‖ ≤ E

theorem mertens_of_twisted (C : ClassGroup (𝓞 K)) (h : ∀ χ : Character K, TwistedMertens χ) :
    Mertens C := by
  classical
  unfold TwistedMertens at h
  choose E hE hb using h
  refine ⟨∑ χ, E χ, sum_nonneg (fun χ _ ↦ hE χ), ?_⟩
  filter_upwards [eventually_all.mpr hb] with X hx
  have he : ∑ χ : Character K, factor C χ * mainTerm χ X = (Real.log X : ℂ) := by
    simp [mainTerm, factor]
  have hsum : ‖∑ χ : Character K, factor C χ * (twistedMass χ X - mainTerm χ X)‖ ≤
      ∑ χ, E χ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ ↦ ?_)
    rw [norm_mul, factor, AddChar.norm_apply, one_mul]
    exact hx χ
  simp only [mul_sub, sum_sub_distrib, decompose, he] at hsum
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_natCast]
  exact hsum

theorem primeLower_of_twisted (C : ClassGroup (𝓞 K))
    (h : ∀ χ : Character K, TwistedMertens χ) : PrimeLower C :=
  primeLower_of_mertens (mertens_of_twisted C h)

end PrimeBoxes
end
end

section
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open Module Ideal OMA.S_mo_486551
open scoped nonZeroDivisors

noncomputable section
namespace PrimeBoxes

variable {K : Type} [Field K] [NumberField K] {d : ℕ} {I : Ideal (𝓞 K)}

open Finset Filter Asymptotics NumberField.InfinitePlace NumberField.Units
open scoped Topology Real

abbrev IdealsIn (C : ClassGroup (𝓞 K)) :=
  {A : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 A = C}

def size {C : ClassGroup (𝓞 K)} (A : IdealsIn C) := absNorm A.val.val

theorem size_pos {C : ClassGroup (𝓞 K)} (A : IdealsIn C) : 0 < size A :=
  absNorm_pos_of_nonZeroDivisors A.val

def classCoeff (C : ClassGroup (𝓞 K)) (n : ℕ) : ℝ :=
  Nat.card {A : IdealsIn C // size A = n}

theorem finite_size (C : ClassGroup (𝓞 K)) (n : ℕ) :
    {A : IdealsIn C | size A = n}.Finite := by
  refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
  refine (Ideal.finite_setOfPred_absNorm_le₀ n).subset ?_
  rintro _ ⟨A, hA, rfl⟩
  exact le_of_eq hA

theorem sum_coeff (C : ClassGroup (𝓞 K)) (n : ℕ) :
    ∑ k ∈ Icc 1 n, classCoeff C k =
      (Nat.card {A : (Ideal (𝓞 K))⁰ // (absNorm A.val : ℝ) ≤ (n : ℝ) ∧
        ClassGroup.mk0 A = C} : ℝ) := by
  simp only [classCoeff, ← Nat.cast_sum, Nat.cast_le]
  rw [← card_preimage_eq_sum_card_image_eq (fun k _ ↦ finite_size C k)]
  congr 1
  refine Nat.card_congr ?_
  refine { toFun := fun A ↦ ⟨A.val.val, (mem_Icc.mp A.property).2, A.val.property⟩
           invFun := fun A ↦ ⟨⟨A.val, A.property.2⟩,
             mem_Icc.mpr ⟨absNorm_pos_of_nonZeroDivisors A.val, A.property.1⟩⟩
           left_inv := fun _ ↦ rfl
           right_inv := fun _ ↦ rfl }

def density (K : Type) [Field K] [NumberField K] : ℝ :=
  (2 ^ nrRealPlaces K * (2 * π) ^ nrComplexPlaces K * regulator K) /
    (torsionOrder K * Real.sqrt |discr K|)

theorem density_pos (K : Type) [Field K] [NumberField K] : 0 < density K := by
  unfold density
  have := regulator_pos K
  have := torsionOrder_pos K
  have h : (discr K : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (discr_ne_zero K)
  positivity

theorem coeff_limit (C : ClassGroup (𝓞 K)) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Icc 1 n, classCoeff C k) / (n : ℝ))
      atTop (𝓝 (density K)) := by
  simp_rw [sum_coeff]
  exact (NumberField.Ideal.tendsto_norm_le_and_mk_eq_div_atTop K C).comp
    tendsto_natCast_atTop_atTop

def zetaCoeff (C : ClassGroup (𝓞 K)) (n : ℕ) : ℂ := classCoeff C n

theorem zeta_summable (C : ClassGroup (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (zetaCoeff C) s := by
  refine LSeriesSummable_of_sum_norm_bigO_and_nonneg (f := classCoeff C) ?_
    (fun n ↦ Nat.cast_nonneg _) zero_le_one hs
  apply isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (a := density K)
  simpa using coeff_limit C

theorem zeta_residue (C : ClassGroup (𝓞 K)) :
    Tendsto (fun s : ℝ ↦ (s - 1) * LSeries (zetaCoeff C) s)
      (𝓝[>] 1) (𝓝 (density K)) :=
  LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_and_nonneg
    (classCoeff C) (coeff_limit C) (fun _ ↦ Nat.cast_nonneg _)

def chiCoeff (χ : Character K) : ℕ → ℂ :=
  ∑ C : ClassGroup (𝓞 K), χ (Additive.ofMul C) • zetaCoeff C

def classL (χ : Character K) := LSeries (chiCoeff χ)

theorem classL_summable (χ : Character K) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (chiCoeff χ) s :=
  LSeriesSummable.sum fun C _ ↦ (zeta_summable C hs).smul _

theorem classL_analytic (χ : Character K) :
    AnalyticOnNhd ℂ (classL χ) {s | 1 < s.re} := by
  have h : LSeries.abscissaOfAbsConv (chiCoeff χ) ≤ (1 : ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      classL_summable χ (by simpa)
  exact fun s hs ↦ LSeries_analyticOnNhd _ s (h.trans_lt (EReal.coe_lt_coe_iff.mpr hs))

theorem classL_decompose (χ : Character K) {s : ℂ} (hs : 1 < s.re) :
    classL χ s = ∑ C : ClassGroup (𝓞 K), χ (Additive.ofMul C) * LSeries (zetaCoeff C) s := by
  unfold classL chiCoeff
  rw [LSeries_sum (fun C _ ↦ (zeta_summable C hs).smul (χ (Additive.ofMul C)))]
  simp only [LSeries_smul]

open scoped Classical in
theorem classL_residue (χ : Character K) :
    Tendsto (fun s : ℝ ↦ (s - 1) * classL χ s) (𝓝[>] 1)
      (𝓝 (if χ = 0 then (Fintype.card (ClassGroup (𝓞 K)) : ℂ) * density K else 0)) := by
  have h := tendsto_finsetSum (univ : Finset (ClassGroup (𝓞 K))) fun C _ ↦
    (zeta_residue C).const_mul (χ (Additive.ofMul C))
  have hs : ∑ C : ClassGroup (𝓞 K), χ (Additive.ofMul C) =
      if χ = 0 then (Fintype.card (ClassGroup (𝓞 K)) : ℂ) else 0 := by
    rw [Equiv.sum_comp (Additive.ofMul : ClassGroup (𝓞 K) ≃ _) χ, AddChar.sum_eq_ite]
    simp
  rw [← sum_mul, hs, ite_mul, zero_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs'
  have hx : 1 < s := hs'
  rw [classL_decompose χ (by simpa), mul_sum]
  refine sum_congr rfl fun C _ ↦ ?_
  ring

end PrimeBoxes
end

open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open Module Ideal OMA.S_mo_486551
open scoped nonZeroDivisors

noncomputable section
namespace PrimeBoxes

variable {K : Type} [Field K] [NumberField K] {d : ℕ} {I : Ideal (𝓞 K)}

open Finset

theorem tsum_by {A B : Type} (g : A → B) {f : A → ℂ} (hf : Summable f) :
    ∑' a, f a = ∑' b, ∑' a : {a // g a = b}, f a.val := by
  let e := Equiv.sigmaFiberEquiv g
  rw [← e.tsum_eq f]
  exact ((e.summable_iff.mpr hf).tsum_sigma)

theorem summable_by {A B : Type} (g : A → B) {f : A → ℂ}
    (h : ∀ b, Summable fun a : {a // g a = b} ↦ f a.val)
    (h' : Summable fun b ↦ ∑' a : {a // g a = b}, ‖f a.val‖) :
    Summable f := by
  refine Summable.of_norm ?_
  rw [summable_partition (s := fun b ↦ {a | g a = b}) (fun _ ↦ norm_nonneg _)
    (fun i ↦ ⟨g i, rfl, fun _ hi ↦ Eq.symm hi⟩)]
  exact ⟨fun b ↦ (h b).norm, h'⟩

def idealTerm (s : ℂ) (A : (Ideal (𝓞 K))⁰) := 1 / (absNorm A.val : ℂ) ^ s

theorem zeta_term (C : ClassGroup (𝓞 K)) (s : ℂ) (n : ℕ) :
    LSeries.term (zetaCoeff C) s n =
      ∑' A : {A : IdealsIn C // size A = n}, idealTerm s A.val.val := by
  classical
  have : Finite {A : IdealsIn C // size A = n} := (finite_size C n).to_subtype
  by_cases hn : n = 0
  · subst n
    rw [LSeries.term_def, if_pos rfl]
    have : IsEmpty {A : IdealsIn C // size A = 0} :=
      ⟨fun A ↦ (size_pos A.val).ne' A.property⟩
    simp
  rw [LSeries.term_of_ne_zero hn]
  have h (A : {A : IdealsIn C // size A = n}) :
      idealTerm s A.val.val = 1 / (n : ℂ) ^ s := by
    unfold idealTerm
    rw [show absNorm A.val.val.val = n from A.property]
  simp_rw [h]
  rw [tsum_const]
  simp [zetaCoeff, classCoeff, div_eq_mul_inv]

theorem zeta_norm_term (C : ClassGroup (𝓞 K)) (s : ℂ) (n : ℕ) :
    ‖LSeries.term (zetaCoeff C) s n‖ =
      ∑' A : {A : IdealsIn C // size A = n}, ‖idealTerm s A.val.val‖ := by
  have h (A : {A : IdealsIn C // size A = n}) :
      idealTerm s A.val.val = 1 / (n : ℂ) ^ s := by
    unfold idealTerm
    rw [show absNorm A.val.val.val = n from A.property]
  rw [zeta_term]
  simp_rw [h, tsum_const, nsmul_eq_mul, norm_mul, Complex.norm_natCast]

theorem zeta_ideal_summable (C : ClassGroup (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    Summable fun A : IdealsIn C ↦ idealTerm s A.val := by
  refine summable_by size (fun n ↦ ?_) ?_
  · have : Finite {A : IdealsIn C // size A = n} := (finite_size C n).to_subtype
    exact Summable.of_finite
  · simp_rw [← zeta_norm_term]
    exact (show Summable _ from zeta_summable C hs).norm

theorem zeta_ideals (C : ClassGroup (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    LSeries (zetaCoeff C) s = ∑' A : IdealsIn C, idealTerm s A.val := by
  rw [tsum_by size (zeta_ideal_summable C hs), LSeries]
  exact tsum_congr (zeta_term C s)

def twistedTerm (χ : Character K) (s : ℂ) (A : (Ideal (𝓞 K))⁰) :=
  twist χ A * idealTerm s A

theorem ideal_summable (K : Type) [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re) :
    Summable (idealTerm (K := K) s) :=
  summable_by ClassGroup.mk0 (fun C ↦ zeta_ideal_summable C hs) Summable.of_finite

theorem twisted_summable (χ : Character K) {s : ℂ} (hs : 1 < s.re) :
    Summable (twistedTerm χ s) :=
  (ideal_summable K hs).norm.of_norm_bounded fun A ↦ by simp [twistedTerm, norm_twist]

theorem classL_ideals (χ : Character K) {s : ℂ} (hs : 1 < s.re) :
    classL χ s = ∑' A, twistedTerm χ s A := by
  rw [classL_decompose χ hs, tsum_by ClassGroup.mk0 (twisted_summable χ hs), tsum_fintype]
  refine sum_congr rfl fun C _ ↦ ?_
  rw [zeta_ideals C hs, ← tsum_mul_left]
  refine tsum_congr fun A ↦ ?_
  simp only [twistedTerm, twist, A.property]

theorem twisted_mul (χ : Character K) (s : ℂ) (A B : (Ideal (𝓞 K))⁰) :
    twistedTerm χ s (A * B) = twistedTerm χ s A * twistedTerm χ s B := by
  simp only [twistedTerm, idealTerm, twist_mul, Submonoid.coe_mul, map_mul, Nat.cast_mul]
  rw [Complex.natCast_mul_natCast_cpow]
  simp only [div_eq_mul_inv, mul_inv]
  ring

end PrimeBoxes
end
end

section
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open Module Ideal OMA.S_mo_486551
open scoped nonZeroDivisors

noncomputable section
namespace PrimeBoxes

variable {K : Type} [Field K] [NumberField K] {d : ℕ} {I : Ideal (𝓞 K)}

open Filter Finset
open scoped Topology

abbrev Places (K : Type) [Field K] [NumberField K] :=
  {P : (Ideal (𝓞 K))⁰ // P.val.IsPrime}

theorem prime_val (P : Places K) : Prime P.val.val :=
  (Ideal.prime_iff_isPrime (nonZeroDivisors.coe_ne_zero P.val)).mpr P.property

theorem has_factor (A : (Ideal (𝓞 K))⁰) (ha : A ≠ 1) :
    ∃ P : Places K, P.val ∣ A := by
  have h : A.val ≠ ⊤ := fun h ↦ ha (Subtype.ext (h.trans Ideal.one_eq_top.symm))
  obtain ⟨Q, hQ, hle⟩ := Ideal.exists_le_maximal A.val h
  have h0 : Q ≠ ⊥ := fun he ↦ nonZeroDivisors.coe_ne_zero A
    (bot_unique (he ▸ hle) : A.val = ⊥)
  exact ⟨⟨⟨Q, mem_nonZeroDivisors_of_ne_zero h0⟩, hQ.isPrime⟩,
    nonZeroDivisors_dvd_iff_dvd_coe.mpr (Ideal.dvd_iff_le.mpr hle)⟩

def avoids (t : Finset (Places K)) (A : (Ideal (𝓞 K))⁰) :=
  ∀ P ∈ t, ¬P.val ∣ A

theorem avoids_mul (t : Finset (Places K)) {P : Places K} (hp : P ∉ t)
    (A : (Ideal (𝓞 K))⁰) : avoids t (P.val * A) ↔ avoids t A := by
  unfold avoids
  refine forall_congr' fun Q ↦ forall_congr' fun hq ↦ ?_
  have hn : ¬ Q.val.val ∣ P.val.val := by
    intro hd
    have h := associated_iff_eq.mp (((prime_val Q).dvd_prime_iff_associated (prime_val P)).mp hd)
    exact hp ((show Q = P from Subtype.ext (Subtype.ext h)) ▸ hq)
  rw [nonZeroDivisors_dvd_iff_dvd_coe, Submonoid.coe_mul, (prime_val Q).dvd_mul,
    or_iff_right hn, nonZeroDivisors_dvd_iff_dvd_coe]

open scoped Classical in
def sift (t : Finset (Places K)) (f : (Ideal (𝓞 K))⁰ → ℂ) (A : (Ideal (𝓞 K))⁰) :=
  if avoids t A then f A else 0

theorem sift_bound (t : Finset (Places K)) (f : (Ideal (𝓞 K))⁰ → ℂ)
    (A : (Ideal (𝓞 K))⁰) : ‖sift t f A‖ ≤ ‖f A‖ := by
  unfold sift
  split <;> simp

open scoped Classical in
theorem sieve_identity (χ : Character K) {s : ℂ} (hs : 1 < s.re) (t : Finset (Places K)) :
    ∑' A, sift t (twistedTerm χ s) A =
      (∏ P ∈ t, (1 - twistedTerm χ s P.val)) * classL χ s := by
  let f := twistedTerm χ s
  have hsum (u : Finset (Places K)) : Summable (sift u f) :=
    (twisted_summable χ hs).norm.of_norm_bounded (sift_bound u f)
  induction t using Finset.induction_on with
  | empty => simp [sift, avoids, classL_ideals χ hs]
  | @insert P t hp ih =>
    have hg : Function.Injective (fun A ↦ P.val * A) := mul_right_injective _
    let g (A) := sift t f A - sift (insert P t) f A
    have h : Function.support g ⊆ Set.range (fun A ↦ P.val * A) := by
      intro A hA
      by_contra hn
      have hd : ¬ P.val ∣ A := fun ⟨B, he⟩ ↦ hn ⟨B, he.symm⟩
      apply hA
      simp [g, sift, avoids, hd]
    have hg' (A) : g (P.val * A) = f P.val * sift t f A := by
      have hbad : ¬avoids (insert P t) (P.val * A) :=
        fun h ↦ h P (mem_insert_self _ _) (dvd_mul_right _ _)
      simp only [g, sift, if_neg hbad, sub_zero, avoids_mul t hp, mul_ite, mul_zero]
      simp [f, twisted_mul]
    have hh := hg.tsum_eq h
    simp_rw [hg', tsum_mul_left] at hh
    unfold g at hh
    rw [(hsum t).tsum_sub (hsum _)] at hh
    rw [prod_insert hp, mul_assoc, ← ih]
    change ∑' A, sift (insert P t) f A = (1 - f P.val) * ∑' A, sift t f A
    linear_combination hh

theorem sift_limit (χ : Character K) {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun t : Finset (Places K) ↦ ∑' A, sift t (twistedTerm χ s) A)
      atTop (𝓝 1) := by
  classical
  let g (A : (Ideal (𝓞 K))⁰) : ℂ := if A = 1 then 1 else 0
  have h : ∑' A, g A = 1 := by simp [g]
  rw [← h]
  refine tendsto_tsum_of_dominated_convergence (twisted_summable χ hs).norm ?_
    (Eventually.of_forall fun t ↦ sift_bound t _)
  intro A
  refine tendsto_const_nhds.congr' ?_
  by_cases ha : A = 1
  · subst A
    have ht (t : Finset (Places K)) : avoids t 1 :=
      fun P _ hd ↦ (prime_val P).not_isUnit (isUnit_of_dvd_one
        (nonZeroDivisors_dvd_iff_dvd_coe.mp hd))
    exact Eventually.of_forall fun t ↦ by
      simp [sift, ht, g, twistedTerm, idealTerm, twist]
  · obtain ⟨P, hp⟩ := has_factor A ha
    filter_upwards [eventually_ge_atTop ({P} : Finset (Places K))] with t ht
    have hn : ¬avoids t A := fun h ↦ h P (ht (mem_singleton_self P)) hp
    simp [sift, hn, g, ha]

theorem classL_ne_zero (χ : Character K) {s : ℂ} (hs : 1 < s.re) : classL χ s ≠ 0 := by
  intro he
  have h := sift_limit χ hs
  simp_rw [sieve_identity χ hs, he, mul_zero] at h
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h)

theorem euler_product (χ : Character K) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun P : Places K ↦ (1 - twistedTerm χ s P.val)⁻¹) (classL χ s) := by
  have h := (sift_limit χ hs).div_const (classL χ s)
  simp_rw [sieve_identity χ hs, mul_div_cancel_right₀ _ (classL_ne_zero χ hs), one_div] at h
  have hp : HasProd (fun P : Places K ↦ 1 - twistedTerm χ s P.val) (classL χ s)⁻¹ := h
  simpa using hp.inv₀ (inv_ne_zero (classL_ne_zero χ hs))

end PrimeBoxes
end
end

section
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open Module Ideal OMA.S_mo_486551
open scoped nonZeroDivisors

noncomputable section
namespace PrimeBoxes

variable {K : Type} [Field K] [NumberField K] {d : ℕ} {I : Ideal (𝓞 K)}

open Filter Finset
open scoped Topology

def localFactor (χ : Character K) (P : Places K) (s : ℂ) :=
  1 - twistedTerm χ s P.val

theorem localFactor_prod (χ : Character K) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun P ↦ localFactor χ P s) (classL χ s)⁻¹ := by
  have h := (euler_product χ hs).inv₀ (classL_ne_zero χ hs)
  simp only [inv_inv] at h
  exact h

theorem localFactor_ne_zero (χ : Character K) (P : Places K) {s : ℂ} (hs : 1 < s.re) :
    localFactor χ P s ≠ 0 := by
  intro h
  exact inv_ne_zero (classL_ne_zero χ hs)
    ((localFactor_prod χ hs).tprod_eq.symm.trans (tprod_of_exists_eq_zero ⟨P, h⟩))

theorem localFactor_deriv (χ : Character K) (P : Places K) (s : ℂ) :
    HasDerivAt (localFactor χ P)
      (Complex.log (absNorm P.val.val) * twistedTerm χ s P.val) s := by
  let n := absNorm P.val.val
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (absNorm_pos_of_nonZeroDivisors P.val).ne'
  have hn' : (n : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hn)
  have h := (hasDerivAt_id' s).const_cpow (c := (n : ℂ)) (Or.inl hn)
  have hd := ((h.inv hn').const_mul (twist χ P.val)).const_sub 1
  unfold localFactor
  simp only [twistedTerm, idealTerm, one_div]
  convert! hd using 1
  change Complex.log (n : ℂ) * (twist χ P.val * ((n : ℂ) ^ s)⁻¹) = _
  field_simp

theorem norm_term (χ : Character K) (s : ℂ) (A : (Ideal (𝓞 K))⁰) :
    ‖twistedTerm χ s A‖ = 1 / (absNorm A.val : ℝ) ^ s.re := by
  rw [twistedTerm, norm_mul, norm_twist, one_mul, idealTerm, norm_div, norm_one,
    Complex.norm_natCast_cpow_of_pos (absNorm_pos_of_nonZeroDivisors A)]

theorem norm_anti (χ : Character K) (A : (Ideal (𝓞 K))⁰) {z w : ℂ} (h : z.re ≤ w.re) :
    ‖twistedTerm χ w A‖ ≤ ‖twistedTerm χ z A‖ := by
  rw [norm_term, norm_term]
  have hA : 1 ≤ (absNorm A.val : ℝ) := by
    exact_mod_cast (absNorm_pos_of_nonZeroDivisors A)
  exact one_div_le_one_div_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_le hA h)

theorem local_uniform (χ : Character K) {r : ℝ} (hr : 1 < r) :
    TendstoLocallyUniformlyOn
      (fun t : Finset (Places K) ↦ fun z ↦ ∏ P ∈ t, localFactor χ P z)
      (fun z ↦ (classL χ z)⁻¹) atTop {z : ℂ | r < z.re} := by
  let u (P : Places K) := ‖twistedTerm χ r P.val‖
  have hu : Summable u :=
    (twisted_summable χ (s := (r : ℂ)) (by simpa)).norm.comp_injective Subtype.val_injective
  let V := {z : ℂ | r < z.re}
  have hv : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
  have ht : HasProdLocallyUniformlyOn (localFactor χ)
      (fun z ↦ ∏' P, localFactor χ P z) V := by
    have hc (P : Places K) : ContinuousOn (fun z ↦ -twistedTerm χ z P.val) V := by
      have hd : Continuous (localFactor χ P) :=
        continuous_iff_continuousAt.mpr fun z ↦ (localFactor_deriv χ P z).continuousAt
      have he : (fun z ↦ -twistedTerm χ z P.val) = fun z ↦ localFactor χ P z - 1 := by
        ext1 z
        unfold localFactor
        ring
      rw [he]
      exact (hd.sub continuous_const).continuousOn
    have hb (P : Places K) (z : ℂ) (hz : z ∈ V) : ‖-twistedTerm χ z P.val‖ ≤ u P := by
      change r < z.re at hz
      rw [norm_neg]
      exact norm_anti χ P.val (z := (r : ℂ)) (w := z) hz.le
    have H := Summable.hasProdLocallyUniformlyOn_one_add
      (f := fun (P : Places K) (z : ℂ) ↦ -twistedTerm χ z P.val) hv hu
      (Eventually.of_forall hb) hc
    simp only [← sub_eq_add_neg] at H
    exact H
  unfold HasProdLocallyUniformlyOn at ht
  exact ht.congr_right fun z hz ↦ (localFactor_prod χ (hr.trans hz)).tprod_eq

theorem logDerivative_sum (χ : Character K) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun P : Places K ↦ Complex.log (absNorm P.val.val) * twistedTerm χ s P.val /
      (1 - twistedTerm χ s P.val)) (-logDeriv (classL χ) s) := by
  obtain ⟨r, hr, hrs⟩ := exists_between hs
  have ho : IsOpen {z : ℂ | r < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd (P : Places K) (z : ℂ) : DifferentiableAt ℂ (localFactor χ P) z :=
    (localFactor_deriv χ P z).differentiableAt
  have h := Complex.logDeriv_tendsto ho (x := s) hrs (local_uniform χ hr)
    (Eventually.of_forall fun t ↦ DifferentiableOn.fun_finsetProd (f := localFactor χ)
      (fun P _ z _ ↦ (hd P z).differentiableWithinAt))
    (inv_ne_zero (classL_ne_zero χ hs))
  have hinv : logDeriv (fun z ↦ (classL χ z)⁻¹) s = -logDeriv (classL χ) s := by
    have hdiff := (classL_analytic χ s hs).differentiableAt
    simpa using logDeriv_fun_zpow hdiff (-1)
  rw [hinv] at h
  refine h.congr fun t ↦ ?_
  rw [logDeriv_prod (f := localFactor χ) (fun P _ ↦ localFactor_ne_zero χ P hs)
    (fun P _ ↦ hd P s)]
  refine sum_congr rfl fun P _ ↦ ?_
  rw [logDeriv_apply, (localFactor_deriv χ P s).deriv]
  rfl


theorem prime_norm_gt_one (P : Places K) : 1 < absNorm P.val.val := by
  have h := absNorm_pos_of_nonZeroDivisors P.val
  have hn : absNorm P.val.val ≠ 1 := fun he ↦ P.property.ne_top (absNorm_eq_one_iff.mp he)
  omega

theorem norm_twisted_lt_one (χ : Character K) (P : Places K) {s : ℂ} (hs : 0 < s.re) :
    ‖twistedTerm χ s P.val‖ < 1 := by
  rw [norm_term]
  have hn : (1 : ℝ) < absNorm P.val.val := by exact_mod_cast prime_norm_gt_one P
  rw [one_div]
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hn hs)

theorem local_series (χ : Character K) (P : Places K) {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun k : ℕ ↦ Complex.log (absNorm P.val.val) * twistedTerm χ s P.val ^ (k + 1))
      (Complex.log (absNorm P.val.val) * twistedTerm χ s P.val /
        (1 - twistedTerm χ s P.val)) := by
  have h := (hasSum_geometric_of_norm_lt_one (norm_twisted_lt_one χ P hs)).mul_left
    (Complex.log (absNorm P.val.val) * twistedTerm χ s P.val)
  simpa only [pow_succ', div_eq_mul_inv, mul_assoc] using h

end PrimeBoxes
end
end

section
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open Module Ideal OMA.S_mo_486551
open scoped nonZeroDivisors

noncomputable section
namespace PrimeBoxes

variable {K : Type} [Field K] [NumberField K] {d : ℕ} {I : Ideal (𝓞 K)}

open Filter Finset
open scoped Topology

def firstPower (χ : Character K) (P : Places K) (s : ℂ) :=
  Complex.log (absNorm P.val.val) * twistedTerm χ s P.val

def higherPowers (χ : Character K) (P : Places K) (s : ℂ) :=
  firstPower χ P s * twistedTerm χ s P.val / localFactor χ P s

def tailSum (χ : Character K) (s : ℂ) := ∑' P, higherPowers χ P s

theorem firstPower_summable (χ : Character K) {s : ℂ} (hs : 1 < s.re) :
    Summable fun P ↦ firstPower χ P s := by
  refine ((logDerivative_sum χ hs).summable.norm.mul_right 2).of_norm_bounded ?_
  intro P
  have h : ‖localFactor χ P s‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith [norm_twisted_lt_one χ P (zero_lt_one.trans hs)]
  change ‖firstPower χ P s‖ ≤ ‖firstPower χ P s / localFactor χ P s‖ * 2
  rw [norm_div, div_mul_eq_mul_div, le_div_iff₀ (norm_pos_iff.mpr (localFactor_ne_zero χ P hs))]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

theorem norm_sq (χ : Character K) (A : (Ideal (𝓞 K))⁰) (r : ℝ) :
    ‖twistedTerm χ (r : ℂ) A‖ ^ 2 = ‖twistedTerm χ ((2 * r : ℝ) : ℂ) A‖ := by
  have ha : (0 : ℝ) < absNorm A.val := Nat.cast_pos.mpr (absNorm_pos_of_nonZeroDivisors A)
  rw [norm_term, norm_term, Complex.ofReal_re, Complex.ofReal_re, div_pow, one_pow,
    ← Real.rpow_mul_natCast ha.le]
  norm_num [mul_comm]

theorem gap (χ : Character K) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ P : Places K, ∀ z : ℂ, r ≤ z.re → δ ≤ ‖localFactor χ P z‖ := by
  have h2 := Real.one_lt_rpow (show (1 : ℝ) < 2 by norm_num) hr
  refine ⟨1 - 1 / (2 : ℝ) ^ r, sub_pos.mpr (by rw [one_div]; exact inv_lt_one_of_one_lt₀ h2), ?_⟩
  intro P z hz
  refine le_trans ?_ (norm_sub_norm_le (1 : ℂ) (twistedTerm χ z P.val))
  rw [norm_one, norm_term]
  have hp : (2 : ℝ) ≤ absNorm P.val.val := by exact_mod_cast prime_norm_gt_one P
  apply sub_le_sub_left
  exact one_div_le_one_div_of_le (by positivity)
    ((Real.rpow_le_rpow (by norm_num) hp hr.le).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hz))

theorem majorant (χ : Character K) {r : ℝ} (hr : 1 / 2 < r) :
    ∃ u : Places K → ℝ, Summable u ∧ ∀ P (z : ℂ), r ≤ z.re → ‖higherPowers χ P z‖ ≤ u P := by
  obtain ⟨δ, hδ, hgap⟩ := gap χ (show 0 < r by linarith)
  have h := firstPower_summable χ (s := ((2 * r : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; linarith)
  refine ⟨_, h.norm.div_const δ, ?_⟩
  intro P z hz
  simp only [higherPowers, firstPower, norm_div, norm_mul]
  refine div_le_div₀ (by positivity) ?_ hδ (hgap P z hz)
  rw [mul_assoc, ← sq, ← norm_sq]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_anti χ P.val (z := (r : ℂ)) (w := z) hz) 2)
    (norm_nonneg _)

theorem tail_analytic (χ : Character K) :
    AnalyticOnNhd ℂ (tailSum χ) {s | 1 / 2 < s.re} := by
  intro s hs
  obtain ⟨r, hr, hrs⟩ := exists_between (show 1 / 2 < s.re from hs)
  let V := {z : ℂ | r < z.re}
  have ho : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
  obtain ⟨u, hu, hb⟩ := majorant χ hr
  have hd (P : Places K) : DifferentiableOn ℂ (higherPowers χ P) V := by
    intro z hz
    change r < z.re at hz
    have h := (localFactor_deriv χ P z).differentiableAt
    have ht : DifferentiableAt ℂ (fun w ↦ twistedTerm χ w P.val) z := by
      have he : (fun w ↦ twistedTerm χ w P.val) = fun w ↦ 1 - localFactor χ P w := by
        ext1 w
        simp [localFactor]
      rw [he]
      exact h.const_sub _
    have hn : localFactor χ P z ≠ 0 :=
      sub_ne_zero.mpr (fun he ↦ (norm_twisted_lt_one χ P (s := z) (by linarith)).ne
        (by rw [← he, norm_one]))
    exact (((ht.const_mul _).mul ht).div h hn).differentiableWithinAt
  have h := Complex.differentiableOn_tsum_of_summable_norm hu hd ho
    (fun P z hz ↦ hb P z (le_of_lt hz))
  exact h.analyticOnNhd ho s hrs

def primeSum (χ : Character K) (s : ℂ) := ∑' P, firstPower χ P s

theorem primeSum_eq (χ : Character K) {s : ℂ} (hs : 1 < s.re) :
    primeSum χ s = -logDeriv (classL χ) s - tailSum χ s := by
  obtain ⟨u, hu, hb⟩ := majorant χ (r := 1) (by norm_num)
  have h : Summable fun P ↦ higherPowers χ P s :=
    hu.of_norm_bounded fun P ↦ hb P s hs.le
  have h' := (logDerivative_sum χ hs).sub h.hasSum
  refine (HasSum.congr_fun h' ?_).tsum_eq
  intro P
  symm
  change firstPower χ P s / localFactor χ P s - higherPowers χ P s = firstPower χ P s
  unfold higherPowers
  rw [← sub_div, div_eq_iff (localFactor_ne_zero χ P hs)]
  unfold localFactor
  ring

/-- A regularized logarithmic derivative yields the same continuation
for the regularized series over primes, with the tail removed. -/
theorem subtract_tail (χ : Character K) (F pole : ℂ → ℂ)
    (ha : AnalyticOnNhd ℂ F {z | 1 ≤ z.re})
    (he : ∀ z : ℂ, 1 < z.re → F z = -logDeriv (classL χ) z - pole z) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G {z | 1 ≤ z.re} ∧
      ∀ z : ℂ, 1 < z.re → G z = primeSum χ z - pole z := by
  refine ⟨fun z ↦ F z - tailSum χ z, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · change 1 ≤ z.re at hz
    exact (ha z hz).sub (tail_analytic χ z (show 1 / 2 < z.re by linarith))
  · change F z - tailSum χ z = _
    rw [he z hz, primeSum_eq χ hz]
    ring

end PrimeBoxes
end
end

section
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open Module Ideal OMA.S_mo_486551
open scoped nonZeroDivisors

noncomputable section
namespace PrimeBoxes

variable {K : Type} [Field K] [NumberField K] {d : ℕ} {I : Ideal (𝓞 K)}

open Filter

def Estimate (b : Basis (Fin d) ℤ I) : Prop :=
  ∃ (c C : ℝ) (B₀ : ℕ), 0 < c ∧ 0 < C ∧ 2 ≤ B₀ ∧
    ∀ B : ℕ, B₀ ≤ B →
      let ratio := (goodTuples b B : ℝ) / (2 * (B : ℝ)) ^ d
      c / Real.log (B : ℝ) ≤ ratio ∧ ratio ≤ C / Real.log (B : ℝ)

theorem assemble (hI : I ≠ ⊥) (b : Basis (Fin d) ℤ I)
    (hl : ∃ c : ℝ, 0 < c ∧ ∀ᶠ B : ℕ in atTop, c / Real.log B ≤
      (goodTuples b B : ℝ) / (2 * (B : ℝ)) ^ d) : Estimate b := by
  obtain ⟨c, hc, h⟩ := hl
  obtain ⟨C, hC, H⟩ := upper_bound hI b
  obtain ⟨n, hn⟩ := eventually_atTop.mp (h.and H)
  exact ⟨c, C, max 2 n, hc, hC, le_max_left _ _, fun B hB ↦ hn B ((le_max_right _ _).trans hB)⟩

theorem from_prime_lower
    (H : ∀ (L : Type) [Field L] [NumberField L] (C : ClassGroup (𝓞 L)), PrimeLower C) :
    ∀ (L : Type) [Field L] [NumberField L] (J : Ideal (𝓞 L)), J ≠ ⊥ →
      ∀ (n : ℕ) (b : Basis (Fin n) ℤ J), Estimate b :=
  fun L _ _ _ hJ _ b ↦ assemble hJ b (lower_bound hJ b (H L _))

theorem from_twisted_mertens
    (H : ∀ (L : Type) [Field L] [NumberField L] (χ : Character L), TwistedMertens χ) :
    ∀ (L : Type) [Field L] [NumberField L] (J : Ideal (𝓞 L)), J ≠ ⊥ →
      ∀ (n : ℕ) (b : Basis (Fin n) ℤ J), Estimate b :=
  from_prime_lower fun L _ _ C ↦ primeLower_of_twisted C (H L)

open scoped Topology

/-- A convergent remainder for the weighted prime sum is sufficient. -/
def ConvergentRemainder (χ : Character K) : Prop :=
  ∃ z : ℂ, Tendsto (fun X : ℝ ↦ twistedMass χ X - mainTerm χ X) atTop (𝓝 z)

theorem bounded_remainder {χ : Character K} (h : ConvergentRemainder χ) :
    TwistedMertens χ := by
  obtain ⟨z, hz⟩ := h
  refine ⟨‖z‖ + 1, by positivity, ?_⟩
  exact hz.norm.eventually (ge_mem_nhds (by linarith : ‖z‖ < ‖z‖ + 1))

theorem from_convergent_remainders
    (H : ∀ (L : Type) [Field L] [NumberField L] (χ : Character L), ConvergentRemainder χ) :
    ∀ (L : Type) [Field L] [NumberField L] (J : Ideal (𝓞 L)), J ≠ ⊥ →
      ∀ (n : ℕ) (b : Basis (Fin n) ℤ J), Estimate b :=
  from_twisted_mertens fun L _ _ χ ↦ bounded_remainder (H L χ)

/-- The original estimate for one field with a prime count for its inverse class. -/
theorem estimate_of_class (hI : I ≠ ⊥) (b : Basis (Fin d) ℤ I)
    (h : PrimeLower (invClass hI)) : Estimate b :=
  assemble hI b (lower_bound hI b h)

omit [NumberField K] in
theorem basis_one (b : Basis (Fin 1) ℤ I) : Ideal.span {(b 0).val} = I := by
  apply le_antisymm (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (b 0).property))
  intro a ha
  let z : I := ⟨a, ha⟩
  have h := b.equivFun.symm_apply_apply z
  rw [Basis.equivFun_symm_apply, Fin.sum_univ_one] at h
  have hz := congrArg Subtype.val h
  change b.equivFun z 0 • (b 0).val = a at hz
  rw [← hz]
  rw [zsmul_eq_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

theorem one_dim_count (hI : I ≠ ⊥) (b : Basis (Fin 1) ℤ I) (B : ℕ) :
    B.primeCounting ≤ goodTuples b B := by
  have hd := degree_eq hI b
  have h (p : ↥B.primesLE) :
      InBox B (fun _ : Fin 1 ↦ (p.val : ℤ)) ∧
      ∃ P : Ideal (𝓞 K), P.IsPrime ∧ P ≠ ⊥ ∧
        Ideal.span {((∑ i : Fin 1, (p.val : ℤ) • b i : I) : 𝓞 K)} = I * P := by
    obtain ⟨hp, hprime⟩ := Nat.mem_primesLE.mp p.property
    refine ⟨fun _ ↦ by dsimp; omega, Ideal.span {(p.val : 𝓞 K)}, ?_, ?_, ?_⟩
    · apply Ideal.isPrime_of_irreducible_absNorm
      rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, ← hd, pow_one]
      exact hprime
    · exact mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hprime.ne_zero)
    · rw [Fin.sum_univ_one, mul_comm]
      conv_rhs => rw [← basis_one b, Ideal.span_singleton_mul_span_singleton]
      change Ideal.span {(p.val : ℤ) • (b 0).val} = _
      simp [zsmul_eq_mul]
  let f : ↥B.primesLE → Good b B := fun p ↦ ⟨fun _ ↦ (p.val : ℤ), h p⟩
  rw [← Nat.primesLE_card_eq_primeCounting, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective (β := Good b B) f ?_
  intro p q he
  have hh : (p.val : ℤ) = q.val := congrFun (congrArg Subtype.val he) 0
  exact Subtype.ext (by exact_mod_cast hh)

/-- Every nonzero ideal in a degree-one field satisfies the requested estimate.
The positive prime coefficients suffice for the lower bound. -/
theorem one_dim (hI : I ≠ ⊥) (b : Basis (Fin 1) ℤ I) : Estimate b := by
  apply assemble hI b
  refine ⟨1 / 20, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 16] with B hB
  have hb : (16 : ℝ) ≤ B := by exact_mod_cast hB
  have hlog := Real.log_pos (show (1 : ℝ) < B by linarith)
  have h : Real.log ((B : ℝ) + 1) ≤ B / 2 := by
    have h' := Real.log_le_sub_one_of_pos (show 0 < ((B : ℝ) + 1) / 4 by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at h'
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
  rw [pow_one, le_div_iff₀ (by positivity)]
  refine le_trans ?_ ((Chebyshev.pi_ge B).trans (Nat.cast_le.mpr (one_dim_count hI b B)))
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hlog.le
  nlinarith [Real.log_two_gt_d9]

end PrimeBoxes
end
end

section
open NumberField Ideal Finset Filter Module
open scoped nonZeroDivisors

noncomputable section
namespace PrimeBoxes

variable {K : Type} [Field K] [NumberField K]

abbrev NI (K : Type) [Field K] [NumberField K] := (Ideal (𝓞 K))⁰

def N (A : NI K) : ℝ := absNorm A.val

theorem N_one_le (A : NI K) : 1 ≤ N A := by
  unfold N
  exact_mod_cast absNorm_pos_of_nonZeroDivisors A

theorem N_pos (A : NI K) : 0 < N A := zero_lt_one.trans_le (N_one_le A)

theorem N_mul (A B : NI K) : N (A * B) = N A * N B := by
  simp [N]

def boxIdeals (K : Type) [Field K] [NumberField K] (X : ℝ) : Finset (NI K) := by
  classical
  exact (Ideal.finite_setOfPred_absNorm_le₀ (S := 𝓞 K) ⌊X⌋₊).toFinset.filter (fun A ↦ N A ≤ X)

theorem mem_box {X : ℝ} {A : NI K} : A ∈ boxIdeals K X ↔ N A ≤ X := by
  simp only [boxIdeals, mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨And.right, fun h ↦ ⟨Nat.le_floor h, h⟩⟩

open UniqueFactorizationMonoid

open scoped Classical in
def occ (P A : NI K) := (normalizedFactors A.val).count P.val

theorem occ_mul {P : NI K} (hp : P.val.IsPrime) (Q A : NI K) :
    occ Q (P * A) = (if Q = P then 1 else 0) + occ Q A := by
  classical
  have he : Q.val = P.val ↔ Q = P := Subtype.val_injective.eq_iff
  simp only [occ, Submonoid.coe_mul, normalizedFactors_mul (nonZeroDivisors.coe_ne_zero P)
    (nonZeroDivisors.coe_ne_zero A), normalizedFactors_irreducible (prime_val ⟨P, hp⟩).irreducible,
    Multiset.count_add, Multiset.count_singleton, normalize_eq, he]

theorem log_factors {X : ℝ} (A : NI K) (ha : N A ≤ X) :
    (Real.log (N A) : ℂ) =
      ∑ P ∈ primesUpTo K X, (occ P A : ℂ) * Real.log (N P) := by
  classical
  induction A using WellFounded.induction
      (measure (fun B : NI K ↦ absNorm B.val)).wf with
  | h A ih =>
    by_cases h1 : A = 1
    · subst A
      simp only [N, occ, Submonoid.coe_one, normalizedFactors_one, map_one]
      simp
    obtain ⟨P, B, rfl⟩ := has_factor A h1
    rw [N_mul] at ha ⊢
    have hP : 1 < N P.val := by unfold N; exact_mod_cast prime_norm_gt_one P
    have hB := (lt_mul_of_one_lt_left (N_pos B) hP)
    have hb : absNorm B.val < absNorm (P.val * B).val := by
      rw [← N_mul] at hB
      exact Nat.cast_lt.mp hB
    have hm : P.val ∈ primesUpTo K X := mem_primesUpTo.mpr ⟨P.property,
      (le_mul_of_one_le_right (N_pos P.val).le (N_one_le B)).trans ha⟩
    rw [Real.log_mul (N_pos _).ne' (N_pos _).ne', Complex.ofReal_add, ih B hb (hB.le.trans ha)]
    simp only [occ_mul P.property, Nat.cast_add, add_mul, sum_add_distrib]
    simp [ite_mul, hm]

open scoped Classical in
def atom (χ : Character K) (X : ℝ) (A : NI K) : ℂ :=
  twist χ A / (if χ = 0 then (X : ℂ) else (N A : ℂ))

def avg (χ : Character K) (X : ℝ) := ∑ A ∈ boxIdeals K X, atom χ X A

def avgLog (χ : Character K) (X : ℝ) :=
  ∑ A ∈ boxIdeals K X, atom χ X A * Real.log (N A)

def avgOcc (χ : Character K) (P : NI K) (X : ℝ) :=
  ∑ A ∈ boxIdeals K X, atom χ X A * (occ P A : ℂ)

theorem avgLog_eq (χ : Character K) (X : ℝ) :
    avgLog χ X = ∑ P ∈ primesUpTo K X, avgOcc χ P X * Real.log (N P) := by
  simp only [avgLog, avgOcc, sum_mul, mul_assoc]
  rw [sum_comm (s := primesUpTo K X)]
  exact sum_congr rfl fun A h ↦ by rw [log_factors A (mem_box.mp h), mul_sum]

theorem atom_mul (χ : Character K) (P A : NI K) (X : ℝ) :
    atom χ X (P * A) = twist χ P / N P * atom χ (X / N P) A := by
  have hn := Complex.ofReal_ne_zero.mpr (N_pos P).ne'
  simp only [atom, twist_mul, N_mul, Complex.ofReal_mul, Complex.ofReal_div]
  split
  · rw [div_div_eq_mul_div]
    field_simp
  · ring

theorem avgOcc_step (χ : Character K) {P : NI K} (hp : P.val.IsPrime) (X : ℝ) :
    avgOcc χ P X = twist χ P / N P * (avg χ (X / N P) + avgOcc χ P (X / N P)) := by
  classical
  unfold avgOcc avg
  rw [← sum_add_distrib, mul_sum]
  symm
  let s := (boxIdeals K X).filter fun A ↦ P ∣ A
  have hs : ∀ A : NI K, P * A ∈ s ↔ A ∈ boxIdeals K (X / N P) := by
    intro A
    simp only [s, mem_filter, mem_box, N_mul, dvd_mul_right, and_true,
      le_div_iff₀ (N_pos P), mul_comm (N P)]
  trans ∑ A ∈ s, atom χ X A * (occ P A : ℂ)
  · refine sum_bij (fun A _ ↦ P * A) (fun A h ↦ (hs A).mpr h)
      (fun _ _ _ _ h ↦ mul_left_cancel h) ?_ ?_
    · intro B h
      obtain ⟨A, rfl⟩ := (mem_filter.mp h).2
      exact ⟨A, (hs A).mp h, rfl⟩
    · intro A _
      rw [atom_mul, occ_mul hp, if_pos rfl, Nat.cast_add, Nat.cast_one]
      ring
  · refine sum_subset (filter_subset _ _) ?_
    intro A h hn
    have h0 : P.val ∉ normalizedFactors A.val := fun hm ↦ hn (mem_filter.mpr
      ⟨h, nonZeroDivisors_dvd_iff_dvd_coe.mpr (dvd_of_mem_normalizedFactors hm)⟩)
    simp [occ, Multiset.count_eq_zero_of_notMem h0]

end PrimeBoxes
end
end

section
open NumberField Ideal Finset Filter Module
open scoped nonZeroDivisors

noncomputable section
namespace PrimeBoxes

variable {K : Type} [Field K] [NumberField K]

open Real

def decay (δ X : ℝ) := exp (-δ * log X)

theorem decay_mul (δ : ℝ) {X Y : ℝ} (hx : 0 < X) (hy : 0 < Y) :
    decay δ (X * Y) = decay δ X * decay δ Y := by
  rw [decay, log_mul hx.ne' hy.ne', mul_add, exp_add]
  rfl

theorem decay_le {δ X : ℝ} (hd : 0 < δ) (hx : 1 ≤ X) : decay δ X ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (log_nonneg hx))

theorem weight_nn (P : NI K) : 0 ≤ weight P :=
  div_nonneg (log_nonneg (N_one_le P)) (N_pos P).le

def thetaConst (K : Type) [Field K] [NumberField K] :=
  |(finrank ℚ K : ℝ) * (3 * log 4 * exp 1 * moment 0)|

theorem theta_bound (s : Finset (NI K)) {X : ℝ} (hx : 1 ≤ X)
    (hs : ∀ P ∈ s, P.val.IsPrime ∧ N P ≤ X) :
    ∑ P ∈ s, log (N P) ≤ thetaConst K * X := by
  classical
  choose p hp hm hn using fun (P : NI K) (h : P ∈ s) ↦
    rational_below P.val (hs P h).1 (nonZeroDivisors.coe_ne_zero P)
  let q (P : NI K) := if h : P ∈ s then p P h else 0
  have hq (P) (h : P ∈ s) : q P = p P h := dif_pos h
  have hq' (P) (h : P ∈ s) : (q P).Prime ∧ (q P : ℝ) ≤ X := by
    rw [hq _ h]
    exact ⟨hp P h, (Nat.cast_le.mpr (hn P h)).trans (hs P h).2⟩
  refine (sum_le_card_nsmul s _ (log X) (fun P h ↦ log_le_log (N_pos P) (hs P h).2)).trans ?_
  rw [nsmul_eq_mul]
  refine (chebyshev_fibers s q hx hq' 0 (finrank ℚ K) ?_).trans ?_
  · intro t ht l hl
    rcases t.eq_empty_or_nonempty with rfl | ⟨P, hP⟩
    · simp
    have hl' : l.Prime := hl P hP ▸ (hq' P (ht hP)).1
    obtain ⟨u, hu, hu'⟩ := primes_over K hl'
    simp only [pow_zero, mul_one]
    refine le_trans ?_ hu
    rw [← card_image_of_injective t (Subtype.val_injective (p := fun x ↦ x ∈ NI K))]
    apply card_le_card
    intro A ha
    obtain ⟨Q, hQ, rfl⟩ := mem_image.mp ha
    apply hu' Q.val (hs Q (ht hQ)).1
    rw [← hl Q hQ, hq _ (ht hQ)]
    exact hm Q (ht hQ)
  · unfold thetaConst
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))

def primeError (K : Type) [Field K] [NumberField K] (δ : ℝ) :=
  2 * thetaConst K / (1 - decay δ 2)

theorem prime_decay_sum {δ : ℝ} (hd : 0 < δ) (X : ℝ) :
    ∑ P ∈ primesUpTo K X, weight P * decay δ (X / N P) ≤ primeError K δ := by
  classical
  have hr : decay δ 2 < 1 :=
    exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) (log_pos (by norm_num)))
  have ht : 0 ≤ thetaConst K := abs_nonneg _
  have he : 0 ≤ primeError K δ := div_nonneg (by positivity) (by linarith)
  induction X using WellFounded.induction (measure (fun x : ℝ ↦ ⌊x⌋₊)).wf with
  | h X ih =>
    by_cases hx : 2 ≤ X
    · have hx' : 1 ≤ X := by linarith
      have hx0 : 0 < X := by linarith
      have hlt : ⌊X / 2⌋₊ < ⌊X⌋₊ := by
        apply Nat.lt_of_succ_le
        apply Nat.le_floor
        push_cast
        linarith [Nat.floor_le (show 0 ≤ X / 2 by positivity)]
      have hsub : primesUpTo K (X / 2) ⊆ primesUpTo K X := by
        intro P hP
        obtain ⟨hp, hn⟩ := mem_primesUpTo.mp hP
        exact mem_primesUpTo.mpr ⟨hp, by linarith⟩
      let t := primesUpTo K X \ primesUpTo K (X / 2)
      have hs (P) (h : P ∈ t) : P.val.IsPrime ∧ N P ≤ X :=
        mem_primesUpTo.mp (mem_sdiff.mp h).1
      rw [← sum_sdiff hsub]
      refine le_trans (b := 2 * thetaConst K + decay δ 2 * primeError K δ)
        (add_le_add ?_ ?_) ?_
      · calc
          _ ≤ ∑ P ∈ t, log (N P) * (2 / X) := by
            refine sum_le_sum fun P h ↦ ?_
            have hl : X / 2 < N P := lt_of_not_ge fun hn ↦
              (mem_sdiff.mp h).2 (mem_primesUpTo.mpr ⟨(hs P h).1, hn⟩)
            refine (mul_le_of_le_one_right (weight_nn P)
              (decay_le hd ((one_le_div (N_pos P)).mpr (hs P h).2))).trans ?_
            change log (N P) / N P ≤ _
            rw [div_eq_mul_one_div]
            exact mul_le_mul_of_nonneg_left
              ((div_le_div_iff₀ (N_pos P) hx0).mpr (by linarith)) (log_nonneg (N_one_le P))
          _ ≤ _ := by
            rw [← sum_mul]
            exact (mul_le_mul_of_nonneg_right (theta_bound t hx' hs)
              (by positivity : 0 ≤ 2 / X)).trans_eq (by field_simp)
      · refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (X / 2) hlt) (exp_pos _).le)
        rw [mul_sum]
        refine sum_le_sum fun P _ ↦ le_of_eq ?_
        have hp := N_pos P
        rw [show X / N P = 2 * (X / 2 / N P) by ring, decay_mul δ (show (0 : ℝ) < 2 by norm_num) (show 0 < X / 2 / N P by positivity)]
        ring
      · have hh := div_mul_cancel₀ (2 * thetaConst K) (sub_pos.mpr hr).ne'
        unfold primeError
        linarith
    · have hem : primesUpTo K X = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun P h ↦ ?_
        obtain ⟨hp, hn⟩ := mem_primesUpTo.mp h
        exact hx (le_trans (by exact_mod_cast prime_norm_gt_one (K := K) ⟨P, hp⟩) hn)
      rw [hem, sum_empty]
      exact he

end PrimeBoxes
end
end

section
open NumberField Ideal Finset Filter Module
open scoped nonZeroDivisors

noncomputable section
namespace PrimeBoxes

variable {K : Type} [Field K] [NumberField K]

open Real

/-- For the trivial character the mean divides the count by the cutoff.
For all other characters it sums the reciprocal norms with the character. -/
def MeanError (χ : Character K) (c : ℂ) : Prop :=
  ∃ δ B : ℝ, 0 < δ ∧ 0 ≤ B ∧ ∀ X : ℝ, 1 ≤ X → ‖avg χ X - c‖ ≤ B * decay δ X

theorem avg_small (χ : Character K) {X : ℝ} (h : X < 1) : avg χ X = 0 := by
  have he : boxIdeals K X = ∅ := eq_empty_iff_forall_notMem.mpr fun A ha ↦
    h.not_ge ((N_one_le A).trans (mem_box.mp ha))
  rw [avg, he, sum_empty]

theorem avg_bound {χ : Character K} {c : ℂ} (h : MeanError χ c) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ X : ℝ, ‖avg χ X‖ ≤ D := by
  obtain ⟨δ, B, hd, hb, he⟩ := h
  refine ⟨B + ‖c‖, by positivity, fun X ↦ ?_⟩
  rcases lt_or_ge X 1 with hx | hx
  · rw [avg_small χ hx, norm_zero]
    positivity
  exact (norm_le_norm_sub_add (avg χ X) c).trans
    (add_le_add_left ((he X hx).trans (mul_le_of_le_one_right hb (decay_le hd hx))) _)

theorem avgOcc_bound {χ : Character K} {P : NI K} (hp : P.val.IsPrime)
    {D : ℝ} (hd : 0 ≤ D) (hb : ∀ X : ℝ, ‖avg χ X‖ ≤ D) (X : ℝ) :
    ‖avgOcc χ P X‖ ≤ 2 * D / N P := by
  have hn := N_pos P
  have hp2 : 2 ≤ N P := by unfold N; exact_mod_cast prime_norm_gt_one (K := K) ⟨P, hp⟩
  induction X using WellFounded.induction (measure (fun x : ℝ ↦ ⌊x⌋₊)).wf with
  | h X ih =>
    by_cases hx : X < 1
    · have he : boxIdeals K X = ∅ := eq_empty_iff_forall_notMem.mpr fun A ha ↦
        hx.not_ge ((N_one_le A).trans (mem_box.mp ha))
      rw [avgOcc, he, sum_empty, norm_zero]
      positivity
    have hlt : ⌊X / N P⌋₊ < ⌊X⌋₊ := by
      have hx' := le_of_not_gt hx
      have hh := Nat.floor_le (div_nonneg (by linarith : 0 ≤ X) hn.le)
      by_cases hy : X < 2
      · have hz : ⌊X / N P⌋₊ = 0 := Nat.floor_eq_zero.mpr ((div_lt_one hn).mpr (by linarith))
        rw [hz]
        exact Nat.floor_pos.mpr hx'
      apply Nat.lt_of_succ_le
      apply Nat.le_floor
      push_cast
      linarith [div_le_div_of_nonneg_left (by linarith : 0 ≤ X) (by norm_num : (0 : ℝ) < 2) hp2]
    rw [avgOcc_step χ hp, norm_mul, norm_div, norm_twist, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hn, one_div, inv_mul_eq_div]
    apply div_le_div_of_nonneg_right _ hn.le
    refine (norm_add_le _ _).trans ((add_le_add (hb _) (ih _ hlt)).trans ?_)
    have : 2 * D / N P ≤ D := (div_le_iff₀ hn).mpr (by nlinarith)
    linarith

theorem weight_tail (K : Type) [Field K] [NumberField K] :
    ∃ T : ℝ, ∀ X : ℝ, ∑ P ∈ primesUpTo K X, weight P / N P ≤ T := by
  classical
  have hs := (firstPower_summable (0 : Character K) (s := 2) (by norm_num)).norm
  refine ⟨∑' P : Places K, ‖firstPower 0 P 2‖, fun X ↦ ?_⟩
  let t := (primesUpTo K X).subtype fun P ↦ P.val.IsPrime
  refine le_trans ?_ (hs.sum_le_tsum t (fun _ _ ↦ norm_nonneg _))
  rw [← sum_subtype_of_mem (fun P : NI K ↦ weight P / N P)
    (p := fun P ↦ P.val.IsPrime) (fun _ h ↦ (mem_primesUpTo.mp h).1)]
  refine sum_le_sum fun P _ ↦ le_of_eq ?_
  have hn := N_pos P.val
  have he : Complex.log (absNorm P.val.val) = (log (N P.val) : ℂ) := by
    rw [N, Complex.ofReal_log (by positivity), Complex.ofReal_natCast]
  rw [firstPower, norm_mul, he, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (log_nonneg (N_one_le P.val)), norm_term]
  norm_num only [Complex.re_ofNat, Real.rpow_two]
  change log (N P.val) / N P.val / N P.val = log (N P.val) * (1 / N P.val ^ 2)
  ring

theorem mertens_compare {χ : Character K} {c : ℂ} (h : MeanError χ c) :
    ∃ E : ℝ, ∀ X : ℝ, ‖avgLog χ X - c * twistedMass χ X‖ ≤ E := by
  obtain ⟨D, hd, hb⟩ := avg_bound h
  obtain ⟨δ, B, hδ, hB, he⟩ := h
  obtain ⟨T, ht⟩ := weight_tail K
  refine ⟨B * primeError K δ + 2 * D * T, fun X ↦ ?_⟩
  rw [avgLog_eq, twistedMass, mul_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (prime_decay_sum (K := K) hδ X) hB)
    (mul_le_mul_of_nonneg_left (ht X) (by positivity : 0 ≤ 2 * D))))
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun P hP ↦ ?_
  obtain ⟨hp, hx⟩ := mem_primesUpTo.mp hP
  have hn := N_pos P
  have hy : 1 ≤ X / N P := (one_le_div hn).mpr hx
  rw [avgOcc_step χ hp]
  have hw : (weight P : ℂ) = (log (N P) : ℂ) / N P := Complex.ofReal_div _ _
  rw [show twist χ P / N P * (avg χ (X / N P) + avgOcc χ P (X / N P)) *
      (log (N P) : ℂ) - c * (twist χ P * weight P) =
      twist χ P * weight P * ((avg χ (X / N P) - c) + avgOcc χ P (X / N P)) by
        rw [hw]; ring]
  rw [norm_mul, norm_mul, norm_twist, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (weight_nn _)]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (he _ hy) (avgOcc_bound hp hd hb _))) (weight_nn P)).trans_eq ?_
  ring

theorem twisted_of_mean {χ : Character K} {c : ℂ} (hc : c ≠ 0) (h : MeanError χ c)
    (hl : ∃ D : ℝ, ∀ᶠ X in atTop, ‖avgLog χ X - c * mainTerm χ X‖ ≤ D) :
    TwistedMertens χ := by
  obtain ⟨D, hd⟩ := hl
  obtain ⟨E, he⟩ := mertens_compare h
  have hn := norm_pos_iff.mpr hc
  refine ⟨|E + D| / ‖c‖, by positivity, ?_⟩
  filter_upwards [hd] with X hx
  rw [le_div_iff₀ hn, mul_comm, ← norm_mul, mul_sub]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (avgLog χ X) _).trans ?_
  rw [norm_sub_rev]
  exact (add_le_add (he X) hx).trans (le_abs_self _)

end PrimeBoxes
end
end

section
open NumberField Ideal Finset Filter Module
open scoped nonZeroDivisors

noncomputable section
namespace PrimeBoxes

variable {K : Type} [Field K] [NumberField K]

open Real

theorem predecessor {X : ℝ} (hx : 1 < X) :
    ∃ Y : ℝ, 1 ≤ Y ∧ Y < X ∧ X ≤ 2 * Y ∧ ⌈Y⌉₊ < ⌈X⌉₊ ∧
      ∀ n : ℕ, (n : ℝ) ≤ X → Y < n → (n : ℝ) = X := by
  have hn : 1 < ⌈X⌉₊ := Nat.lt_ceil.mpr (by simpa)
  obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero (show ⌈X⌉₊ ≠ 0 by omega)
  have hl : (n : ℝ) < X := Nat.lt_ceil.mp (by omega)
  have hu := Nat.le_ceil X
  rw [hn', Nat.cast_succ] at hu
  have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  refine ⟨n, h1, hl, by linarith, by rw [Nat.ceil_natCast, hn']; omega, ?_⟩
  intro m hm hnm
  have : (n : ℝ) + 1 ≤ m := by exact_mod_cast (Nat.cast_lt.mp hnm : n < m)
  linarith

def remLog (χ : Character K) (X : ℝ) := avgLog χ X - avg χ X * (log X : ℂ)

theorem remLog_step (χ : Character K) {X Y r : ℝ} (hy : 1 ≤ Y) (hlt : Y < X)
    (h : ∀ n : ℕ, (n : ℝ) ≤ X → Y < n → (n : ℝ) = X)
    (hr : ∀ A : NI K, atom χ X A = (r : ℂ) * atom χ Y A) :
    remLog χ X = (r : ℂ) * (remLog χ Y - avg χ Y * log (X / Y)) := by
  have hy0 := zero_lt_one.trans_le hy
  have hx0 := hy0.trans hlt
  rw [remLog, remLog, log_div hx0.ne' hy0.ne', Complex.ofReal_sub]
  simp only [avgLog, avg, sum_mul, ← sum_sub_distrib, mul_sum]
  symm
  trans ∑ A ∈ boxIdeals K Y, (atom χ X A * (log (N A) : ℂ) - atom χ X A * log X)
  · exact sum_congr rfl fun A _ ↦ by rw [hr]; ring
  · refine sum_subset (fun A ha ↦ mem_box.mpr ((mem_box.mp ha).trans hlt.le)) ?_
    intro A ha hn
    rw [show N A = X from h _ (mem_box.mp ha) (lt_of_not_ge (mt mem_box.mpr hn)), sub_self]

theorem remLog_one (χ : Character K) : remLog χ 1 = 0 := by
  simp only [remLog, log_one, Complex.ofReal_zero, mul_zero, sub_zero, avgLog]
  exact sum_eq_zero fun A h ↦ by rw [le_antisymm (mem_box.mp h) (N_one_le A)]; simp

theorem trivial_rem {D : ℝ} (hb : ∀ X, ‖avg (0 : Character K) X‖ ≤ D)
    (X : ℝ) (hx : 1 ≤ X) : ‖remLog (0 : Character K) X‖ ≤ D := by
  induction X using WellFounded.induction (measure (fun x : ℝ ↦ ⌈x⌉₊)).wf with
  | h X ih =>
    rcases hx.eq_or_lt with rfl | hx
    · rw [remLog_one, norm_zero]
      exact (norm_nonneg _).trans (hb 1)
    obtain ⟨Y, hy, hlt, _, hceil, h⟩ := predecessor hx
    have hy0 := zero_lt_one.trans_le hy
    have hx0 := hy0.trans hlt
    have hyc := Complex.ofReal_ne_zero.mpr hy0.ne'
    have hr (A : NI K) : atom 0 X A = ((Y / X : ℝ) : ℂ) * atom 0 Y A := by
      simp [atom]
      field_simp
    rw [remLog_step 0 hy hlt h hr, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos hy0 hx0)]
    have hs := norm_sub_le (remLog (0 : Character K) Y) (avg (0 : Character K) Y * log (X / Y))
    have hl := log_nonneg ((one_le_div hy0).mpr hlt.le)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl] at hs
    refine (mul_le_mul_of_nonneg_left (hs.trans (add_le_add (ih Y hceil hy)
      (mul_le_mul (hb Y) (log_le_sub_one_of_pos (div_pos hx0 hy0)) hl
        ((norm_nonneg _).trans (hb Y))))) (div_pos hy0 hx0).le).trans_eq ?_
    field_simp
    ring

theorem decay_log {δ X : ℝ} (hd : 0 < δ) (_hx : 1 ≤ X) :
    decay δ X * log X ≤ 1 / δ := by
  have he := add_one_le_exp (δ * log X)
  rw [decay, neg_mul, exp_neg, inv_mul_eq_div, div_le_div_iff₀ (exp_pos _) hd]
  linarith

theorem decay_step {δ X Y : ℝ} (hd : 0 < δ) (hy : 1 ≤ Y) (hlt : Y < X) (hu : X ≤ 2 * Y) :
    decay δ Y * log (X / Y) ≤ (decay δ Y - decay δ X) / (δ * decay δ 2) := by
  have hy0 := zero_lt_one.trans_le hy
  have hx0 := hy0.trans hlt
  have hr := div_pos hx0 hy0
  have hl := log_nonneg ((one_le_div hy0).mpr hlt.le)
  have h2 : decay δ 2 ≤ decay δ (X / Y) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left (log_le_log hr ((div_le_iff₀ hy0).mpr hu))
      (by linarith))
  have he : decay δ (X / Y) * (δ * log (X / Y) + 1) ≤ 1 := by
    rw [decay, neg_mul, exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one]
    exact add_one_le_exp _
  have hn : 0 < decay δ Y := exp_pos _
  have hm := mul_le_mul_of_nonneg_left h2 (mul_nonneg hd.le hl)
  have hh : decay δ X = decay δ Y * decay δ (X / Y) := by
    rw [← decay_mul δ hy0 hr, mul_div_cancel₀ _ hy0.ne']
  rw [hh, le_div_iff₀ (mul_pos hd (show 0 < decay δ 2 from exp_pos _))]
  nlinarith [mul_le_mul_of_nonneg_left he hn.le, mul_le_mul_of_nonneg_left hm hn.le]

theorem nontrivial_rem {χ : Character K} (hne : χ ≠ 0) {c : ℂ} {B δ : ℝ}
    (hd : 0 < δ) (hb : 0 ≤ B) (he : ∀ X : ℝ, 1 ≤ X → ‖avg χ X - c‖ ≤ B * decay δ X)
    (X : ℝ) (hx : 1 ≤ X) :
    ‖remLog χ X + c * log X‖ ≤ B * (1 - decay δ X) / (δ * decay δ 2) := by
  induction X using WellFounded.induction (measure (fun x : ℝ ↦ ⌈x⌉₊)).wf with
  | h X ih =>
    rcases hx.eq_or_lt with rfl | hx
    · simp [remLog_one, decay]
    obtain ⟨Y, hy, hlt, hu, hceil, h⟩ := predecessor hx
    have hy0 := zero_lt_one.trans_le hy
    have hx0 := hy0.trans hlt
    have hr (A : NI K) : atom χ X A = ((1 : ℝ) : ℂ) * atom χ Y A := by
      simp [atom, hne]
    rw [remLog_step χ hy hlt h hr, Complex.ofReal_one, one_mul]
    rw [show remLog χ Y - avg χ Y * log (X / Y) + c * log X =
        (remLog χ Y + c * log Y) - (avg χ Y - c) * log (X / Y) by
          rw [log_div hx0.ne' hy0.ne', Complex.ofReal_sub]; ring]
    refine (norm_sub_le _ _).trans ?_
    have hl := log_nonneg ((one_le_div hy0).mpr hlt.le)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl]
    refine (add_le_add (ih Y hceil hy) (mul_le_mul_of_nonneg_right (he Y hy) hl)).trans ?_
    rw [mul_assoc B]
    exact (add_le_add_right (mul_le_mul_of_nonneg_left (decay_step hd hy hlt hu) hb) _).trans_eq
      (by ring)

theorem twisted_of_power_saving {χ : Character K} {c : ℂ} (hc : c ≠ 0)
    (h : MeanError χ c) : TwistedMertens χ := by
  classical
  apply twisted_of_mean hc h
  obtain ⟨D, _, hD⟩ := avg_bound h
  obtain ⟨δ, B, hd, hb, he⟩ := h
  have haux (X : ℝ) (hx : 1 ≤ X) :
      ‖(avg χ X - c) * (log X : ℂ)‖ ≤ B * (1 / δ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (log_nonneg hx)]
    refine (mul_le_mul_of_nonneg_right (he X hx) (log_nonneg hx)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (decay_log hd hx) hb
  by_cases hχ : χ = 0
  · subst χ
    refine ⟨D + B * (1 / δ), ?_⟩
    filter_upwards [eventually_ge_atTop 1] with X hx
    rw [mainTerm, if_pos rfl, show avgLog (0 : Character K) X - c * log X =
        remLog (0 : Character K) X + (avg (0 : Character K) X - c) * log X by unfold remLog; ring]
    exact (norm_add_le _ _).trans (add_le_add (trivial_rem hD X hx) (haux X hx))
  refine ⟨B / (δ * decay δ 2) + B * (1 / δ), ?_⟩
  filter_upwards [eventually_ge_atTop 1] with X hx
  rw [mainTerm, if_neg hχ, mul_zero, sub_zero, show avgLog χ X =
      (remLog χ X + c * log X) + (avg χ X - c) * log X by unfold remLog; ring]
  refine (norm_add_le _ _).trans (add_le_add ((nontrivial_rem hχ hd hb he X hx).trans ?_) (haux X hx))
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hb (sub_le_self _ (exp_pos _).le))
    (mul_nonneg hd.le (exp_pos _).le)

theorem from_mean_error
    (H : ∀ (L : Type) [Field L] [NumberField L] (χ : Character L),
      ∃ c : ℂ, c ≠ 0 ∧ MeanError χ c) :
    ∀ (L : Type) [Field L] [NumberField L] (J : Ideal (𝓞 L)), J ≠ ⊥ →
      ∀ (n : ℕ) (b : Basis (Fin n) ℤ J), Estimate b := by
  apply from_twisted_mertens
  intro L _ _ χ
  obtain ⟨_, hc, he⟩ := H L χ
  exact twisted_of_power_saving hc he

end PrimeBoxes
end
end

section
open NumberField Ideal Finset Filter Module
open scoped nonZeroDivisors

noncomputable section
namespace PrimeBoxes

variable {K : Type} [Field K] [NumberField K]

open Real
open scoped Topology

def normalizedSum (χ : Character K) (X : ℝ) :=
  ∑ A ∈ boxIdeals K X, twist χ A / X

def correction (χ : Character K) (X : ℝ) := avg χ X - normalizedSum χ X

theorem correction_step {χ : Character K} (hχ : χ ≠ 0) {X Y : ℝ}
    (hy : 1 ≤ Y) (hlt : Y < X)
    (h : ∀ n : ℕ, (n : ℝ) ≤ X → Y < n → (n : ℝ) = X) :
    correction χ X - correction χ Y = normalizedSum χ Y * ((1 - Y / X : ℝ) : ℂ) := by
  have hyc := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le hy).ne'
  rw [sub_eq_iff_eq_add, correction, correction, normalizedSum, normalizedSum, avg, avg,
    ← sum_sub_distrib, ← sum_sub_distrib, sum_mul, ← sum_add_distrib]
  symm
  trans ∑ A ∈ boxIdeals K Y, (atom χ X A - twist χ A / X)
  · refine sum_congr rfl fun A _ ↦ ?_
    simp only [atom, if_neg hχ, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one]
    field_simp
    ring
  · refine sum_subset (fun A ha ↦ mem_box.mpr ((mem_box.mp ha).trans hlt.le)) ?_
    intro A ha hn
    simp only [atom, if_neg hχ, show N A = X from h _ (mem_box.mp ha)
      (lt_of_not_ge (mt mem_box.mpr hn)), sub_self]

theorem correction_dist {χ : Character K} (hχ : χ ≠ 0) {B δ : ℝ}
    (hd : 0 < δ) (hb : 0 ≤ B)
    (he : ∀ X : ℝ, 1 ≤ X → ‖normalizedSum χ X‖ ≤ B * decay δ X)
    (Y X : ℝ) (hy : 1 ≤ Y) (hx : Y ≤ X) :
    dist (correction χ X) (correction χ Y) ≤
      B * (decay δ Y - decay δ X) / (δ * decay δ 2) := by
  induction X using WellFounded.induction (measure (fun x : ℝ ↦ ⌈x⌉₊)).wf with
  | h X ih =>
    rcases hx.eq_or_lt with rfl | hx
    · simp
    obtain ⟨Z, hz, hlt, hu, hceil, h⟩ := predecessor (hy.trans_lt hx)
    let W := max Z Y
    have hw : 1 ≤ W := hy.trans (le_max_right _ _)
    have hlt' : W < X := max_lt hlt hx
    have hw0 := zero_lt_one.trans_le hw
    have hx0 := hw0.trans hlt'
    have hs : dist (correction χ W) (correction χ Y) ≤
        B * (decay δ Y - decay δ W) / (δ * decay δ 2) := by
      unfold W
      rcases le_total Z Y with hh | hh
      · simp [max_eq_right hh]
      rw [max_eq_left hh]
      exact ih Z hceil hh
    refine (dist_triangle _ (correction χ W) _).trans ?_
    have hu' : X ≤ 2 * W := hu.trans (by unfold W; gcongr; exact le_max_left _ _)
    have hn : 0 ≤ 1 - W / X := sub_nonneg.mpr ((div_le_one hx0).mpr hlt'.le)
    have hl : 1 - W / X ≤ log (X / W) := by
      simpa only [inv_div] using one_sub_inv_le_log_of_pos (div_pos hx0 hw0)
    rw [dist_eq_norm, correction_step hχ hw hlt' (fun n hn' hn'' ↦ h n hn'
      ((le_max_left Z Y).trans_lt hn'')), norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hn]
    refine (add_le_add (mul_le_mul (he W hw) hl hn (mul_nonneg hb (exp_pos _).le)) hs).trans ?_
    rw [mul_assoc B]
    exact (add_le_add_left (mul_le_mul_of_nonneg_left (decay_step hd hw hlt' hu') hb) _).trans_eq
      (by ring)

theorem decay_limit {δ : ℝ} (hd : 0 < δ) : Tendsto (decay δ) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_log_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hd))

theorem mean_of_cancellation {χ : Character K} (hχ : χ ≠ 0) {B δ : ℝ}
    (hd : 0 < δ) (hb : 0 ≤ B)
    (he : ∀ X : ℝ, 1 ≤ X → ‖normalizedSum χ X‖ ≤ B * decay δ X) :
    ∃ c, MeanError χ c := by
  let D := B / (δ * decay δ 2)
  have hD : 0 ≤ D := div_nonneg hb (mul_nonneg hd.le (exp_pos _).le)
  have h (Y X : ℝ) (hy : 1 ≤ Y) (hx : Y ≤ X) :
      dist (correction χ X) (correction χ Y) ≤ D * decay δ Y := by
    refine (correction_dist hχ hd hb he Y X hy hx).trans ?_
    unfold D
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_self _ (exp_pos _).le) hb) (mul_nonneg hd.le (exp_pos _).le)
  have ht : Tendsto (fun X ↦ D * decay δ X) atTop (𝓝 0) := by
    simpa using (decay_limit hd).const_mul D
  have hs : CauchySeq (correction χ) := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε ↦ ?_
    obtain ⟨Y, hy, hy'⟩ := ((eventually_ge_atTop 1).and (ht.eventually (gt_mem_nhds hε))).exists
    exact ⟨Y, fun X hx ↦ (h Y X hy hx).trans_lt hy'⟩
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hs
  refine ⟨c, δ, B + D, hd, add_nonneg hb hD, fun Y hy ↦ ?_⟩
  have hh : dist c (correction χ Y) ≤ D * decay δ Y :=
    le_of_tendsto (hc.dist tendsto_const_nhds) (by
      filter_upwards [eventually_ge_atTop Y] with X hx
      exact h Y X hy hx)
  rw [dist_comm, dist_eq_norm] at hh
  rw [add_mul, show avg χ Y - c = normalizedSum χ Y + (correction χ Y - c) by
    unfold correction; ring]
  exact (norm_add_le _ _).trans (add_le_add (he Y hy) hh)

theorem avg_limit {χ : Character K} {c : ℂ} (h : MeanError χ c) :
    Tendsto (avg χ) atTop (𝓝 c) := by
  obtain ⟨δ, B, hd, _, he⟩ := h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (by filter_upwards [eventually_ge_atTop 1] with X hx; exact he X hx)
    (by simpa using (decay_limit hd).const_mul B)

/-- The power-saving constant term is unique. -/
theorem unique_mean {χ : Character K} {c d : ℂ} (hc : MeanError χ c)
    (hd : MeanError χ d) : c = d :=
  tendsto_nhds_unique (avg_limit hc) (avg_limit hd)

end PrimeBoxes
end
end

section
open NumberField Ideal Finset Filter Module
open scoped nonZeroDivisors

noncomputable section
namespace PrimeBoxes

variable {K : Type} [Field K] [NumberField K]

open Real
open scoped Topology

def classRatio (C : ClassGroup (𝓞 K)) (X : ℝ) : ℝ :=
  (Nat.card {A : (Ideal (𝓞 K))⁰ // (absNorm A.val : ℝ) ≤ X ∧ ClassGroup.mk0 A = C} : ℝ) / X

/-- Any positive exponent suffices for the finite Mertens argument. -/
def IdealClassError (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ δ B : ℝ, 0 < δ ∧ 0 ≤ B ∧ ∀ (C : ClassGroup (𝓞 K)) (X : ℝ), 1 ≤ X →
    |classRatio C X - density K| ≤ B * decay δ X

theorem ratio_limit (C : ClassGroup (𝓞 K)) :
    Tendsto (classRatio C) atTop (𝓝 (density K)) :=
  NumberField.Ideal.tendsto_norm_le_and_mk_eq_div_atTop K C

theorem normalized_by_class (χ : Character K) (X : ℝ) :
    normalizedSum χ X = ∑ C : ClassGroup (𝓞 K), χ (Additive.ofMul C) * classRatio C X := by
  classical
  rw [normalizedSum, ← sum_fiberwise _ ClassGroup.mk0]
  refine sum_congr rfl fun C _ ↦ ?_
  let s := (boxIdeals K X).filter fun A ↦ ClassGroup.mk0 A = C
  have hc : s.card = Nat.card {A : (Ideal (𝓞 K))⁰ //
      (absNorm A.val : ℝ) ≤ X ∧ ClassGroup.mk0 A = C} := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun A ↦ by
      simp only [s, mem_filter, mem_box, N])
  trans ∑ _A ∈ s, χ (Additive.ofMul C) / (X : ℂ)
  · exact sum_congr rfl fun A h ↦ by rw [twist, (mem_filter.mp h).2]
  rw [sum_const, nsmul_eq_mul, hc, classRatio, Complex.ofReal_div, Complex.ofReal_natCast]
  ring

open scoped Classical in
def principalCoeff (χ : Character K) : ℂ :=
  if χ = 0 then (Fintype.card (ClassGroup (𝓞 K)) : ℂ) * density K else 0

theorem sum_density (χ : Character K) :
    ∑ C : ClassGroup (𝓞 K), χ (Additive.ofMul C) * (density K : ℂ) = principalCoeff χ := by
  classical
  rw [← sum_mul, Equiv.sum_comp (Additive.ofMul : ClassGroup (𝓞 K) ≃ _) χ,
    AddChar.sum_eq_ite, principalCoeff]
  simp [ite_mul]

theorem normalized_limit (χ : Character K) :
    Tendsto (normalizedSum χ) atTop (𝓝 (principalCoeff χ)) := by
  rw [show normalizedSum χ = fun X ↦ ∑ C : ClassGroup (𝓞 K),
      χ (Additive.ofMul C) * classRatio C X from funext (normalized_by_class χ), ← sum_density]
  exact tendsto_finsetSum _ fun C _ ↦
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (ratio_limit C)).const_mul _

theorem normalized_error (h : IdealClassError K) (χ : Character K) :
    ∃ δ D : ℝ, 0 < δ ∧ 0 ≤ D ∧ ∀ X : ℝ, 1 ≤ X →
      ‖normalizedSum χ X - principalCoeff χ‖ ≤ D * decay δ X := by
  obtain ⟨δ, B, hd, hb, he⟩ := h
  refine ⟨δ, Fintype.card (ClassGroup (𝓞 K)) * B, hd, by positivity, fun X hx ↦ ?_⟩
  rw [normalized_by_class, ← sum_density, ← sum_sub_distrib, mul_assoc]
  refine (norm_sum_le _ _).trans ?_
  have hh := sum_le_card_nsmul (univ : Finset (ClassGroup (𝓞 K)))
    (fun C ↦ ‖χ (Additive.ofMul C) * (classRatio C X : ℂ) -
      χ (Additive.ofMul C) * (density K : ℂ)‖) (B * decay δ X) (by
        intro C _
        rw [← mul_sub, norm_mul, AddChar.norm_apply, one_mul, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
        exact he C X hx)
  rwa [card_univ, nsmul_eq_mul] at hh

theorem trivial_mean (h : IdealClassError K) :
    ∃ c : ℂ, c ≠ 0 ∧ MeanError (0 : Character K) c := by
  refine ⟨principalCoeff (0 : Character K), ?_, ?_⟩
  · have := density_pos K
    rw [principalCoeff, if_pos rfl]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
      (Complex.ofReal_ne_zero.mpr this.ne')
  · have he := normalized_error h (0 : Character K)
    simpa [MeanError, avg, atom, normalizedSum] using he

theorem nontrivial_mean (h : IdealClassError K) {χ : Character K} (hne : χ ≠ 0) :
    ∃ c : ℂ, MeanError χ c := by
  obtain ⟨δ, B, hd, hb, he⟩ := normalized_error h χ
  simp only [principalCoeff, if_neg hne, sub_zero] at he
  exact mean_of_cancellation hne hd hb he

theorem trivial_mertens (h : IdealClassError K) : TwistedMertens (0 : Character K) := by
  obtain ⟨_, hc, he⟩ := trivial_mean h
  exact twisted_of_power_saving hc he

def MeanNonzero (χ : Character K) : Prop := ¬ MeanError χ 0

theorem twisted_of_count (h : IdealClassError K) (χ : Character K)
    (hn : χ ≠ 0 → MeanNonzero χ) : TwistedMertens χ := by
  by_cases hχ : χ = 0
  · subst χ
    exact trivial_mertens h
  obtain ⟨c, hc⟩ := nontrivial_mean h hχ
  exact twisted_of_power_saving (fun he ↦ hn hχ (he ▸ hc)) hc

theorem mean_nonzero_of_limit {χ : Character K} {c : ℂ} (hc : c ≠ 0)
    (h : Tendsto (avg χ) atTop (𝓝 c)) : MeanNonzero χ :=
  fun he ↦ hc (tendsto_nhds_unique h (avg_limit he))

theorem nontrivial_mertens_of_limit (h : IdealClassError K)
    {χ : Character K} {c : ℂ} (hc : c ≠ 0) (ht : Tendsto (avg χ) atTop (𝓝 c)) :
    TwistedMertens χ :=
  twisted_of_count h χ (fun _ ↦ mean_nonzero_of_limit hc ht)

theorem from_count_nonzero
    (H : ∀ (L : Type) [Field L] [NumberField L], IdealClassError L)
    (Hn : ∀ (L : Type) [Field L] [NumberField L] (χ : Character L), χ ≠ 0 → MeanNonzero χ) :
    ∀ (L : Type) [Field L] [NumberField L] (J : Ideal (𝓞 L)), J ≠ ⊥ →
      ∀ (n : ℕ) (b : Basis (Fin n) ℤ J), Estimate b :=
  from_twisted_mertens fun L _ _ χ ↦ twisted_of_count (H L) χ (Hn L χ)

end PrimeBoxes
end
end

section
open NumberField Ideal Finset Filter Module
open scoped nonZeroDivisors

noncomputable section
namespace PrimeBoxes

variable {K : Type} [Field K] [NumberField K]

open Real
open scoped Topology

theorem tendsto_boxes (K : Type) [Field K] [NumberField K] :
    Tendsto (boxIdeals K) atTop atTop := by
  refine tendsto_atTop.mpr fun s ↦ ?_
  filter_upwards [eventually_ge_atTop (∑ A ∈ s, N A)] with X hx
  exact fun A ha ↦ mem_box.mpr ((single_le_sum (fun B _ ↦ (N_pos B).le) ha).trans hx)

theorem term_real (χ : Character K) (s : ℝ) (A : NI K) :
    twistedTerm χ s A = twist χ A * (decay s (N A) : ℂ) := by
  have he : decay s (N A) = 1 / N A ^ s := by
    rw [decay, neg_mul, exp_neg, mul_comm, rpow_def_of_pos (N_pos _), one_div]
  rw [twistedTerm, idealTerm, he, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_cpow (N_pos A).le]
  simp [N]

def boundaryDiff (χ : Character K) (c : ℂ) (t X : ℝ) :=
  (∑ A ∈ boxIdeals K X, twistedTerm χ ((1 + t : ℝ) : ℂ) A) -
    c - (avg χ X - c) * decay t X

theorem boundary_step {χ : Character K} (hne : χ ≠ 0) (c : ℂ) (t : ℝ) {X Y : ℝ}
    (hlt : Y < X) (h : ∀ n : ℕ, (n : ℝ) ≤ X → Y < n → (n : ℝ) = X) :
    boundaryDiff χ c t X = boundaryDiff χ c t Y +
      (avg χ Y - c) * ((decay t Y - decay t X : ℝ) : ℂ) := by
  have he : (∑ A ∈ boxIdeals K Y, twistedTerm χ ((1 + t : ℝ) : ℂ) A) -
      avg χ Y * decay t X = (∑ A ∈ boxIdeals K X, twistedTerm χ ((1 + t : ℝ) : ℂ) A) -
      avg χ X * decay t X := by
    simp only [avg, atom, if_neg hne, sum_mul, ← sum_sub_distrib]
    have hsub : boxIdeals K Y ⊆ boxIdeals K X := fun A ha ↦
      mem_box.mpr ((mem_box.mp ha).trans hlt.le)
    refine sum_subset (f := fun A ↦ twistedTerm χ ((1 + t : ℝ) : ℂ) A - twist χ A / (N A : ℂ) * decay t X) hsub ?_
    intro A ha hn
    have ha' : N A = X := h _ (mem_box.mp ha) (lt_of_not_ge (mt mem_box.mpr hn))
    have hd : decay (1 + t) (N A) = 1 / N A * decay t X := by
      rw [← ha', decay, decay, show -(1 + t) * log (N A) =
        -log (N A) + -t * log (N A) by ring, exp_add, exp_neg, exp_log (N_pos A), one_div]
    rw [term_real, hd, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]
    ring
  rw [boundaryDiff, boundaryDiff, Complex.ofReal_sub]
  linear_combination -he

theorem decay_difference {X Y t : ℝ} (hy : 1 ≤ Y) (hlt : Y < X) (ht : 0 < t) :
    |decay t Y - decay t X| ≤ t * log (X / Y) := by
  have hy0 := zero_lt_one.trans_le hy
  have hx0 := hy0.trans hlt
  have hh : decay t X = decay t Y * decay t (X / Y) := by
    rw [← decay_mul t hy0 (div_pos hx0 hy0), mul_div_cancel₀ _ hy0.ne']
  rw [hh, ← mul_one_sub, abs_of_nonneg (mul_nonneg (show 0 ≤ decay t Y from (exp_pos _).le)
    (sub_nonneg.mpr (decay_le ht ((one_le_div hy0).mpr hlt.le))))]
  refine (mul_le_of_le_one_left (sub_nonneg.mpr (decay_le ht ((one_le_div hy0).mpr hlt.le)))
    (decay_le ht hy)).trans ?_
  rw [decay, neg_mul]
  linarith [one_sub_le_exp_neg (t * log (X / Y))]

theorem boundary_bound {χ : Character K} (hne : χ ≠ 0) {c : ℂ} {B δ t : ℝ}
    (hd : 0 < δ) (hb : 0 ≤ B) (he : ∀ X : ℝ, 1 ≤ X → ‖avg χ X - c‖ ≤ B * decay δ X)
    (ht : 0 < t) (X : ℝ) (hx : 1 ≤ X) :
    ‖boundaryDiff χ c t X‖ ≤ B * t * (1 - decay δ X) / (δ * decay δ 2) := by
  induction X using WellFounded.induction (measure (fun x : ℝ ↦ ⌈x⌉₊)).wf with
  | h X ih =>
    rcases hx.eq_or_lt with rfl | hx
    · have ha : (∑ A ∈ boxIdeals K 1, twistedTerm χ ((1 + t : ℝ) : ℂ) A) = avg χ 1 := by
        refine sum_congr rfl fun A h ↦ ?_
        rw [term_real, atom, if_neg hne, le_antisymm (mem_box.mp h) (N_one_le A)]
        simp [decay]
      rw [boundaryDiff, ha]
      simp [decay]
    obtain ⟨Y, hy, hlt, hu, hceil, h⟩ := predecessor hx
    rw [boundary_step hne c t hlt h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (add_le_add (ih Y hceil hy) (mul_le_mul (he Y hy) (decay_difference hy hlt ht)
      (abs_nonneg _) (mul_nonneg hb (exp_pos _).le))).trans ?_
    rw [mul_mul_mul_comm B (decay δ Y)]
    exact (add_le_add_right (mul_le_mul_of_nonneg_left (decay_step hd hy hlt hu)
      (mul_nonneg hb ht.le)) _).trans_eq (by ring)

/-- A power saving for the reciprocal sum controls the approach from the right. -/
theorem boundary_lipschitz {χ : Character K} (hne : χ ≠ 0) {c : ℂ} (h : MeanError χ c) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s : ℝ, 1 < s → ‖classL χ s - c‖ ≤ D * (s - 1) := by
  have hc := avg_limit h
  obtain ⟨δ, B, hd, hb, he⟩ := h
  have hp : 0 < δ * decay δ 2 := mul_pos hd (exp_pos _)
  refine ⟨B / (δ * decay δ 2), div_nonneg hb hp.le, fun s hs ↦ ?_⟩
  have ht := sub_pos.mpr hs
  have hsum : HasSum (twistedTerm χ s) (classL χ s) := by
    rw [classL_ideals χ (by simpa)]
    exact (twisted_summable χ (by simpa : 1 < (s : ℂ).re)).hasSum
  have hl : Tendsto (boundaryDiff χ c (s - 1)) atTop (𝓝 (classL χ s - c)) := by
    have h₁ : Tendsto (fun X ↦ ∑ A ∈ boxIdeals K X, twistedTerm χ s A)
        atTop (𝓝 (classL χ s)) := (show Tendsto _ atTop _ from hsum).comp (tendsto_boxes K)
    have h₂ := (hc.sub_const c).mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (decay_limit ht))
    unfold boundaryDiff
    rw [show 1 + (s - 1) = s by ring]
    simpa [Function.comp_def] using (h₁.sub_const c).sub h₂
  apply le_of_tendsto hl.norm
  filter_upwards [eventually_ge_atTop 1] with X hx
  refine (boundary_bound hne hd hb he ht X hx).trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (mul_nonneg hb ht.le) (sub_le_self _ (exp_pos _).le)) hp.le

theorem zero_boundary_bound {χ : Character K} (hne : χ ≠ 0) (h : MeanError χ 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s : ℝ, 1 < s → ‖classL χ s‖ ≤ D * (s - 1) := by
  simpa using boundary_lipschitz hne h

end PrimeBoxes
end
end

section
open NumberField Ideal Finset Filter Module
open scoped nonZeroDivisors

noncomputable section
namespace PrimeBoxes

variable {K : Type} [Field K] [NumberField K]

open Real
open scoped Topology

theorem local_exp_bound (z : ℂ) (hz : ‖z‖ = 1) (r : ℝ) :
    ‖1 - z * r‖ ≤ exp (r ^ 2 / 2 - r * z.re) := by
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_ofReal,
    Complex.normSq_eq_norm_sq z, hz, Complex.normSq_one, one_mul, Complex.conj_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sq (exp _), ← exp_add]
  exact le_trans (le_of_eq (by ring)) (add_one_le_exp _)

theorem triple_local (z : ℂ) (hz : ‖z‖ = 1) {r u : ℝ}
    (hr : 0 ≤ r) (hu : r ^ 2 ≤ u) (hu' : u ≤ 1) :
    ‖1 - (r : ℂ)‖ ^ 3 * ‖1 - z * r‖ ^ 4 * ‖1 - z * z * r‖ * ‖1 - (u : ℂ)‖ ^ 4 ≤ 1 := by
  have h₀ := local_exp_bound 1 norm_one r
  rw [one_mul, Complex.one_re] at h₀
  have h₁ := local_exp_bound z hz r
  have h₂ := local_exp_bound (z * z) (by rw [norm_mul, hz, mul_one]) r
  have h₃ : ‖1 - (u : ℂ)‖ ≤ exp (-u) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hu')]
    exact one_sub_le_exp_neg _
  have hz' := Complex.normSq_eq_norm_sq z
  rw [hz, Complex.normSq_apply] at hz'
  have hpos : 0 ≤ 3 + 4 * z.re + (z * z).re := by
    rw [Complex.mul_re]
    nlinarith [sq_nonneg (2 * z.re + 1)]
  refine le_trans (mul_le_mul (mul_le_mul
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h₀ 3)
      (pow_le_pow_left₀ (norm_nonneg _) h₁ 4) (by positivity) (by positivity))
    h₂ (by positivity) (by positivity))
    (pow_le_pow_left₀ (norm_nonneg _) h₃ 4) (by positivity) (by positivity)) ?_
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add,
    exp_le_one_iff]
  push_cast
  nlinarith [mul_nonneg hr hpos]

theorem euler_local_le (χ : Character K) (P : Places K) {s : ℝ} (hs : 1 < s) :
    ‖localFactor 0 P s‖ ^ 3 * ‖localFactor χ P s‖ ^ 4 * ‖localFactor (χ + χ) P s‖ *
      ‖localFactor 0 P 2‖ ^ 4 ≤ 1 := by
  let r := decay s (N P.val)
  let u := decay 2 (N P.val)
  have hu : r ^ 2 ≤ u := by
    unfold r u decay
    rw [sq, ← exp_add, exp_le_exp]
    nlinarith [log_nonneg (N_one_le P.val)]
  have he := triple_local (twist χ P.val) (norm_twist χ _) (show 0 ≤ r from (exp_pos _).le)
    hu (decay_le (by norm_num) (N_one_le _))
  have h₂ : twistedTerm (0 : Character K) 2 P.val = (u : ℂ) := by
    simpa [twist, u] using term_real (0 : Character K) 2 P.val
  simp only [localFactor, h₂, term_real]
  simpa [twist, AddChar.add_apply, r] using he

theorem euler_global_le (χ : Character K) {s : ℝ} (hs : 1 < s) :
    ‖(classL (0 : Character K) s)⁻¹‖ ^ 3 * ‖(classL χ s)⁻¹‖ ^ 4 *
      ‖(classL (χ + χ) s)⁻¹‖ * ‖(classL (0 : Character K) 2)⁻¹‖ ^ 4 ≤ 1 := by
  have hs' : 1 < (s : ℂ).re := hs
  have h := ((((localFactor_prod (0 : Character K) hs').norm.pow 3).mul
    ((localFactor_prod χ hs').norm.pow 4)).mul (localFactor_prod (χ + χ) hs').norm).mul
      ((localFactor_prod (0 : Character K) (s := 2) (by norm_num)).norm.pow 4)
  apply le_of_tendsto (show Tendsto _ atTop _ from h)
  refine Eventually.of_forall fun t ↦ prod_le_one (fun P _ ↦ by positivity)
    (fun P _ ↦ euler_local_le χ P hs)

theorem euler_global_ge (χ : Character K) {s : ℝ} (hs : 1 < s) :
    1 ≤ ‖classL (0 : Character K) s‖ ^ 3 * ‖classL χ s‖ ^ 4 *
      ‖classL (χ + χ) s‖ * ‖classL (0 : Character K) 2‖ ^ 4 := by
  have hs' : 1 < (s : ℂ).re := hs
  have h₀ := norm_pos_iff.mpr (classL_ne_zero (0 : Character K) hs')
  have h₁ := norm_pos_iff.mpr (classL_ne_zero χ hs')
  have h₂ := norm_pos_iff.mpr (classL_ne_zero (χ + χ) hs')
  have h₃ := norm_pos_iff.mpr (classL_ne_zero (0 : Character K) (s := 2) (by norm_num))
  have h := euler_global_le χ hs
  simp only [norm_inv, inv_pow, ← mul_inv] at h
  exact (inv_le_one₀ (by positivity)).mp h

theorem complex_mean_nonzero (χ : Character K) (hne : χ + χ ≠ 0) : MeanNonzero χ := by
  have hχ : χ ≠ 0 := fun he ↦ hne (by simp [he])
  intro he
  obtain ⟨D, _, hD⟩ := zero_boundary_bound hχ he
  have h₂ : Tendsto (fun s : ℝ ↦ (s - 1) * classL (χ + χ) s) (𝓝[>] 1) (𝓝 0) := by
    simpa [hne] using classL_residue (χ + χ)
  have h := ((((classL_residue (0 : Character K)).norm.pow 3).mul_const (D ^ 4)).mul
    h₂.norm).mul_const (‖classL (0 : Character K) 2‖ ^ 4)
  have hh : 1 ≤ (0 : ℝ) := by
    simp only [norm_zero, mul_zero, zero_mul] at h
    refine ge_of_tendsto h ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 1 < s := hs
    refine (euler_global_ge χ hs').trans ?_
    simp only [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hs')]
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hD s hs') 4)
        (by positivity)) (norm_nonneg _)) (by positivity)) ?_
    exact le_of_eq (by ring)
  norm_num at hh

theorem complex_mertens (h : IdealClassError K) (χ : Character K) (hne : χ + χ ≠ 0) :
    TwistedMertens χ :=
  twisted_of_count h χ (fun _ ↦ complex_mean_nonzero χ hne)

theorem from_count_quadratic
    (H : ∀ (L : Type) [Field L] [NumberField L], IdealClassError L)
    (Hq : ∀ (L : Type) [Field L] [NumberField L] (χ : Character L),
      χ ≠ 0 → χ + χ = 0 → MeanNonzero χ) :
    ∀ (L : Type) [Field L] [NumberField L] (J : Ideal (𝓞 L)), J ≠ ⊥ →
      ∀ (n : ℕ) (b : Basis (Fin n) ℤ J), Estimate b := by
  apply from_count_nonzero H
  intro L _ _ χ hχ
  by_cases h : χ + χ = 0
  · exact Hq L χ hχ h
  exact complex_mean_nonzero χ h

end PrimeBoxes
end
end

section
open NumberField Ideal Finset Filter Module
open scoped nonZeroDivisors

noncomputable section
namespace PrimeBoxes

variable {K : Type} [Field K] [NumberField K]

open scoped ComplexOrder

open scoped Classical in
def divs (A : NI K) : Finset (NI K) := (boxIdeals K (N A)).filter (· ∣ A)

theorem mem_divs {A D : NI K} : D ∈ divs A ↔ D ∣ A := by
  classical
  rw [divs, mem_filter, mem_box]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  obtain ⟨B, rfl⟩ := h
  rw [N_mul]
  exact le_mul_of_one_le_right (N_pos D).le (N_one_le B)

def divisorSum (χ : Character K) (A : NI K) := ∑ D ∈ divs A, twist χ D

theorem divs_one (K : Type) [Field K] [NumberField K] : divs (1 : NI K) = {1} := by
  ext D
  rw [mem_divs, mem_singleton]
  refine ⟨fun h ↦ ?_, by rintro rfl; exact dvd_refl _⟩
  have hd := nonZeroDivisors_dvd_iff_dvd_coe.mp h
  exact Subtype.ext (associated_iff_eq.mp (associated_one_iff_isUnit.mpr (isUnit_of_dvd_one hd)))

theorem divisor_one (χ : Character K) : divisorSum χ 1 = 1 := by
  simp [divisorSum, divs_one, twist]

open scoped Classical in
def divisibleSum (χ : Character K) (P A : NI K) :=
  ∑ D ∈ divs A with P ∣ D, twist χ D

theorem divisible_step (χ : Character K) (P A : NI K) :
    divisibleSum χ P (P * A) = twist χ P * divisorSum χ A := by
  classical
  unfold divisorSum divisibleSum
  rw [mul_sum]
  symm
  refine sum_bij (fun D _ ↦ P * D) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_
    (fun D _ ↦ (twist_mul χ P D).symm)
  · intro D hd
    exact mem_filter.mpr ⟨mem_divs.mpr (mul_dvd_mul_left _ (mem_divs.mp hd)), dvd_mul_right _ _⟩
  · intro B hb
    obtain ⟨D, rfl⟩ := (mem_filter.mp hb).2
    obtain ⟨T, ht⟩ := mem_divs.mp (mem_filter.mp hb).1
    rw [mul_assoc] at ht
    exact ⟨D, mem_divs.mpr ⟨T, mul_left_cancel ht⟩, rfl⟩

theorem prime_cancel_dvd (P : Places K) {D A : NI K} (hn : ¬P.val ∣ D) :
    D ∣ P.val * A ↔ D ∣ A := by
  refine ⟨?_, fun h ↦ dvd_mul_of_dvd_right h _⟩
  rintro ⟨B, hb⟩
  have hd : P.val ∣ D * B := ⟨A, hb.symm⟩
  rw [nonZeroDivisors_dvd_iff_dvd_coe, Submonoid.coe_mul, (prime_val P).dvd_mul] at hd
  obtain ⟨T, rfl⟩ := nonZeroDivisors_dvd_iff_dvd_coe.mpr
    (hd.resolve_left (mt nonZeroDivisors_dvd_iff_dvd_coe.mpr hn))
  rw [mul_left_comm D] at hb
  exact ⟨T, mul_left_cancel hb⟩

theorem negative_step (χ : Character K) (P : Places K) (hp : twist χ P.val = -1) (A : NI K) :
    divisorSum χ (P.val * A) = -divisibleSum χ P.val A := by
  classical
  have hs : (divs (P.val * A)).filter (fun D ↦ ¬P.val ∣ D) =
      (divs A).filter (fun D ↦ ¬P.val ∣ D) := by
    ext D
    simp only [mem_filter, mem_divs]
    by_cases h : P.val ∣ D
    · simp [h]
    rw [prime_cancel_dvd P h]
  have hsplit (B : NI K) : divisibleSum χ P.val B +
      (∑ D ∈ divs B with ¬P.val ∣ D, twist χ D) = divisorSum χ B :=
    sum_filter_add_sum_filter_not _ _ _
  rw [← hsplit, divisible_step, hp, hs, ← hsplit A]
  ring

theorem smaller_factor (P : Places K) (A : NI K) :
    absNorm A.val < absNorm (P.val * A).val := by
  have hp : 1 < N P.val := by unfold N; exact_mod_cast prime_norm_gt_one P
  have h := lt_mul_of_one_lt_left (N_pos A) hp
  rw [← N_mul] at h
  exact Nat.cast_lt.mp h

theorem twist_sign {χ : Character K} (hq : χ + χ = 0) (D : NI K) :
    twist χ D = 1 ∨ twist χ D = -1 := by
  apply sq_eq_one_iff.mp
  rw [sq, twist, ← AddChar.add_apply, hq]
  rfl

theorem twist_of_good {χ : Character K} (hq : χ + χ = 0) (A : NI K)
    (h : ∀ P : Places K, P.val ∣ A → twist χ P.val ≠ -1) : twist χ A = 1 := by
  induction A using WellFounded.induction (measure (fun B : NI K ↦ absNorm B.val)).wf with
  | h A ih =>
    by_cases h1 : A = 1
    · simp [h1, twist]
    obtain ⟨P, B, rfl⟩ := has_factor A h1
    rw [twist_mul, (twist_sign hq P.val).resolve_right (h P (dvd_mul_right _ _)), one_mul]
    exact ih B (smaller_factor P B) fun Q hd ↦ h Q (dvd_mul_of_dvd_right hd _)

theorem divisor_nonneg {χ : Character K} (hq : χ + χ = 0) (A : NI K) :
    0 ≤ divisorSum χ A := by
  classical
  induction A using WellFounded.induction (measure (fun B : NI K ↦ absNorm B.val)).wf with
  | h A ih =>
    by_cases h : ∃ P : Places K, P.val ∣ A ∧ twist χ P.val = -1
    · obtain ⟨P, ⟨B, rfl⟩, hp⟩ := h
      rw [negative_step χ P hp]
      by_cases hd : P.val ∣ B
      · obtain ⟨T, rfl⟩ := hd
        rw [divisible_step, hp, neg_one_mul, neg_neg]
        exact ih T ((smaller_factor P T).trans (smaller_factor P _))
      have he : divisibleSum χ P.val B = 0 := by
        refine sum_eq_zero fun D hD ↦ ?_
        exact (hd ((mem_filter.mp hD).2.trans (mem_divs.mp (mem_filter.mp hD).1))).elim
      rw [he, neg_zero]
    · refine sum_nonneg fun D hD ↦ ?_
      rw [twist_of_good hq D (fun P hp hn ↦ h ⟨P, hp.trans (mem_divs.mp hD), hn⟩)]
      exact zero_le_one

end PrimeBoxes
end
end

section
open NumberField Ideal Finset Filter Module
open scoped nonZeroDivisors

noncomputable section
namespace PrimeBoxes

variable {K : Type} [Field K] [NumberField K]

open scoped ComplexOrder

theorem group_sum {A B : Type} (g : A → B) {f : A → ℂ} {F : B → ℂ} {z : ℂ}
    (hf : HasSum f z) (he : ∀ b, ∑' a : {a // g a = b}, f a.val = F b) :
    HasSum F z := by
  let e := Equiv.sigmaFiberEquiv g
  have hh := e.hasSum_iff.mpr hf
  refine hh.sigma (fun b ↦ ?_)
  rw [← he b]
  exact (hh.summable.sigma_factor b).hasSum

def mulFiber (A : NI K) := {p : NI K × NI K // p.1 * p.2 = A}

def divisorEquiv (A : NI K) : mulFiber A ≃ ↥(divs A) :=
  Equiv.ofBijective (fun p ↦ ⟨p.val.1, mem_divs.mpr ⟨p.val.2, p.property.symm⟩⟩) (by
    constructor
    · rintro ⟨⟨D, E⟩, h⟩ ⟨⟨D', E'⟩, h'⟩ he
      have hd : D = D' := congrArg Subtype.val he
      subst D'
      have he' : E = E' := mul_left_cancel (show D * E = D * E' from h.trans h'.symm)
      subst E'
      rfl
    · rintro ⟨D, hd⟩
      obtain ⟨E, he⟩ := mem_divs.mp hd
      exact ⟨⟨(D, E), he.symm⟩, rfl⟩)

theorem divisor_product (χ : Character K) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun A ↦ divisorSum χ A * idealTerm s A) (classL χ s * classL 0 (K := K) s) := by
  have h₁ := (twisted_summable χ hs).norm
  have h₂ := (twisted_summable (0 : Character K) hs).norm
  rw [classL_ideals χ hs, classL_ideals 0 hs, tsum_mul_tsum_of_summable_norm h₁ h₂]
  refine group_sum (fun p : NI K × NI K ↦ p.1 * p.2) (h₁.mul_norm h₂).of_norm.hasSum ?_
  intro A
  have hh (p : mulFiber A) : twistedTerm χ s p.val.1 * twistedTerm 0 s p.val.2 =
      twist χ (divisorEquiv A p).val * idealTerm s A := by
    have ht := twisted_mul (0 : Character K) s p.val.1 p.val.2
    rw [p.property] at ht
    simp [twistedTerm, twist] at ht
    change _ = twist χ p.val.1 * idealTerm s A
    simp [twistedTerm, twist, ht, mul_assoc]
  trans ∑' p : mulFiber A, twist χ (divisorEquiv A p).val * idealTerm s A
  · exact tsum_congr hh
  rw [(divisorEquiv A).tsum_eq (fun D ↦ twist χ D.val * idealTerm s A), tsum_fintype,
    ← sum_mul, sum_coe_sort (divs A) (twist χ), divisorSum]

def normLevel (K : Type) [Field K] [NumberField K] (n : ℕ) :=
  (boxIdeals K n).filter fun A ↦ absNorm A.val = n

theorem mem_level {n : ℕ} {A : NI K} : A ∈ normLevel K n ↔ absNorm A.val = n := by
  simp only [normLevel, mem_filter, mem_box, N, Nat.cast_le]
  exact ⟨And.right, fun h ↦ ⟨h.le, h⟩⟩

def productCoeff (χ : Character K) (n : ℕ) :=
  ∑ A ∈ normLevel K n, divisorSum χ A

theorem productCoeff_one (χ : Character K) : productCoeff χ 1 = 1 := by
  have he : normLevel K 1 = {1} := by
    ext A
    rw [mem_level, absNorm_eq_one_iff, mem_singleton]
    exact ⟨fun h ↦ Subtype.ext (h.trans Ideal.one_eq_top.symm), by rintro rfl; exact Ideal.one_eq_top⟩
  rw [productCoeff, he, sum_singleton, divisor_one]

theorem product_series (χ : Character K) {s : ℂ} (hs : 1 < s.re) :
    HasSum (LSeries.term (productCoeff χ) s) (classL χ s * classL (0 : Character K) s) := by
  refine group_sum (fun A : NI K ↦ absNorm A.val) (divisor_product χ hs) ?_
  intro n
  let e : ↥(normLevel K n) ≃ {A : NI K // absNorm A.val = n} :=
    Equiv.subtypeEquivRight fun _ ↦ mem_level
  rw [← e.tsum_eq, tsum_fintype]
  by_cases hn : n = 0
  · subst n
    have : IsEmpty ↥(normLevel K 0) :=
      ⟨fun A ↦ (absNorm_pos_of_nonZeroDivisors A.val).ne' (mem_level.mp A.property)⟩
    simp
  rw [LSeries.term_of_ne_zero hn, productCoeff, ← sum_coe_sort (normLevel K n) (divisorSum χ), sum_div]
  apply Finset.sum_congr (s₁ := (univ : Finset ↥(normLevel K n))) rfl
  intro A _
  change divisorSum χ A.val * idealTerm s A.val = _
  rw [idealTerm, mem_level.mp A.property]
  ring

/-- Under a zero at one, the remaining continuation input concerns only
the product. A single real zero anywhere on its continuation suffices. -/
def ProductContinuation (χ : Character K) : Prop :=
  MeanError χ 0 → ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
    (∀ s : ℂ, 1 < s.re → F s = classL χ s * classL (0 : Character K) s) ∧
    ∃ y : ℝ, F y = 0

theorem quadratic_mean_nonzero {χ : Character K} (hq : χ + χ = 0)
    (hc : ProductContinuation χ) : MeanNonzero χ := by
  intro he
  obtain ⟨F, hf, hF, y, hy⟩ := hc he
  have ha : 0 ≤ productCoeff χ := fun n ↦ sum_nonneg fun _ _ ↦ divisor_nonneg hq _
  have h₁ : 0 < productCoeff χ 1 := by rw [productCoeff_one]; exact zero_lt_one
  have hab : LSeries.abscissaOfAbsConv (productCoeff χ) ≤ (1 : ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx ↦
      (product_series χ (by simpa : 1 < (x : ℂ).re)).summable
  have hp := LSeries.positive_of_differentiable_of_eqOn ha h₁ hf hab
    (fun s hs ↦ (hF s hs).trans (product_series χ hs).tsum_eq.symm) y
  exact hp.ne hy.symm

theorem from_count_continuation
    (H : ∀ (L : Type) [Field L] [NumberField L], IdealClassError L)
    (Hq : ∀ (L : Type) [Field L] [NumberField L] (χ : Character L),
      χ ≠ 0 → χ + χ = 0 → ProductContinuation χ) :
    ∀ (L : Type) [Field L] [NumberField L] (J : Ideal (𝓞 L)), J ≠ ⊥ →
      ∀ (n : ℕ) (b : Basis (Fin n) ℤ J), Estimate b :=
  from_count_quadratic H fun L _ _ χ hn hq ↦ quadratic_mean_nonzero hq (Hq L χ hn hq)

end PrimeBoxes
end
end

section
open NumberField Ideal Finset Filter Module
open scoped nonZeroDivisors

noncomputable section
namespace PrimeBoxes

variable {K : Type} [Field K] [NumberField K]

open scoped Topology

/-- The partial zeta functions with the common pole removed. -/
def ZetaContinuation (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ C : ClassGroup (𝓞 K), ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
    (∀ s : ℂ, 1 < s.re → G s = (s - 1) * LSeries (zetaCoeff C) s) ∧ G (-2) = 0

theorem regularized_character (h : ZetaContinuation K) (χ : Character K) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
      (∀ s : ℂ, 1 < s.re → G s = (s - 1) * classL χ s) ∧ G (-2) = 0 := by
  unfold ZetaContinuation at h
  choose F hd he hz using h
  refine ⟨fun s ↦ ∑ C, χ (Additive.ofMul C) * F C s,
    Differentiable.fun_sum fun C _ ↦ (hd C).const_mul _, ?_, ?_⟩
  · intro s hs
    rw [classL_decompose χ hs, mul_sum]
    exact sum_congr rfl fun C _ ↦ by rw [he C s hs]; ring
  · exact sum_eq_zero fun C _ ↦ by rw [hz, mul_zero]

theorem entire_dslope {G : ℂ → ℂ} (hg : Differentiable ℂ G) :
    Differentiable ℂ (dslope G 1) :=
  differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr hg.differentiableOn)

theorem right_value {G : ℂ → ℂ} (hg : Differentiable ℂ G) {f : ℝ → ℂ} {z : ℂ}
    (h : Tendsto f (𝓝[>] 1) (𝓝 z)) (he : ∀ s : ℝ, 1 < s → G s = f s) :
    G 1 = z := by
  have ht : Tendsto (fun s : ℝ ↦ G s) (𝓝[>] 1) (𝓝 (G 1)) := by
    simpa [Function.comp_def] using ((hg.continuous.comp Complex.continuous_ofReal).continuousWithinAt
      (s := Set.Ioi 1) (x := (1 : ℝ)) |>.tendsto)
  exact tendsto_nhds_unique ht (h.congr' (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (he s hs).symm))

theorem regularized_value (C : ClassGroup (𝓞 K)) {G : ℂ → ℂ}
    (hg : Differentiable ℂ G)
    (he : ∀ s : ℂ, 1 < s.re → G s = (s - 1) * LSeries (zetaCoeff C) s) :
    G 1 = density K := by
  apply right_value hg (zeta_residue C)
  intro s hs
  exact he s (by simpa)

theorem unscale {G : ℂ → ℂ} (h : G 1 = 0) {s : ℂ} (hs : 1 < s.re) :
    dslope G 1 s = G s / (s - 1) := by
  have hn : s ≠ 1 := by rintro rfl; simp at hs
  rw [dslope_of_ne G hn, slope_def_field, h, sub_zero]

theorem classL_right {χ : Character K} (hn : χ ≠ 0) {c : ℂ} (he : MeanError χ c) :
    Tendsto (fun s : ℝ ↦ classL χ s) (𝓝[>] 1) (𝓝 c) := by
  obtain ⟨D, _, hD⟩ := boundary_lipschitz hn he
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun s : ℝ ↦ D * (s - 1)) (𝓝[>] 1) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds :
      𝓝[>] (1 : ℝ) ≤ 𝓝 1)).sub_const 1).const_mul D
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact hD s hs

theorem entire_twist (h : ZetaContinuation K) {χ : Character K} (hn : χ ≠ 0) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ s : ℂ, 1 < s.re → L s = classL χ s := by
  obtain ⟨G, hg, he, _⟩ := regularized_character h χ
  have hz : G 1 = 0 := by
    have hlim : Tendsto (fun s : ℝ ↦ (s - 1) * classL χ s) (𝓝[>] 1) (𝓝 0) := by
      simpa [hn] using classL_residue χ
    apply right_value hg hlim
    intro s hs
    exact he _ (by simpa)
  refine ⟨dslope G 1, entire_dslope hg, fun s hs ↦ ?_⟩
  have hne : s ≠ 1 := by rintro rfl; simp at hs
  rw [unscale hz hs, he s hs, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hne)]

theorem product_of_continuation (h : ZetaContinuation K) {χ : Character K} (hn : χ ≠ 0) :
    ProductContinuation χ := by
  intro hc
  obtain ⟨L, hl, he⟩ := entire_twist h hn
  obtain ⟨G, hg, hG, hz⟩ := regularized_character h 0
  have hzero : L 1 = 0 :=
    right_value hl (classL_right hn hc) (fun s hs ↦ he s (by simpa))
  refine ⟨fun s ↦ dslope L 1 s * G s, (entire_dslope hl).mul hg, ?_, -2, ?_⟩
  · intro s hs
    have hne : s ≠ 1 := by rintro rfl; simp at hs
    change dslope L 1 s * G s = _
    rw [unscale hzero hs, he _ hs, hG _ hs, ← mul_assoc, div_mul_cancel₀ _ (sub_ne_zero.mpr hne)]
  · push_cast
    rw [hz, mul_zero]

theorem quadratic_of_zeta (h : ZetaContinuation K) {χ : Character K} (hn : χ ≠ 0)
    (hq : χ + χ = 0) : MeanNonzero χ :=
  quadratic_mean_nonzero hq (product_of_continuation h hn)

theorem mertens_of_zeta (h : IdealClassError K) (hz : ZetaContinuation K)
    (χ : Character K) : TwistedMertens χ := by
  apply twisted_of_count h χ
  intro hn
  by_cases hq : χ + χ = 0
  · exact quadratic_mean_nonzero hq (product_of_continuation hz hn)
  exact complex_mean_nonzero χ hq

theorem estimate_of_zeta (h : IdealClassError K) (hz : ZetaContinuation K)
    {I : Ideal (𝓞 K)} (hi : I ≠ ⊥) {d : ℕ} (b : Basis (Fin d) ℤ I) : Estimate b :=
  estimate_of_class hi b (primeLower_of_twisted _ (mertens_of_zeta h hz))

theorem from_zeta
    (H : ∀ (L : Type) [Field L] [NumberField L], IdealClassError L)
    (Hz : ∀ (L : Type) [Field L] [NumberField L], ZetaContinuation L) :
    ∀ (L : Type) [Field L] [NumberField L] (J : Ideal (𝓞 L)), J ≠ ⊥ →
      ∀ (n : ℕ) (b : Basis (Fin n) ℤ J), Estimate b :=
  from_twisted_mertens fun L _ _ χ ↦ mertens_of_zeta (H L) (Hz L) χ

end PrimeBoxes
end
end

section
open NumberField Ideal Finset Filter Module
open scoped nonZeroDivisors

noncomputable section
namespace PrimeBoxes

variable {K : Type} [Field K] [NumberField K]

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open NumberField.Units Submodule
open scoped Topology

def coneRatio (J : NI K) (X : ℝ) : ℝ :=
  (Nat.card {a : idealSet K J //
    mixedEmbedding.norm (a : mixedSpace K) ≤ X * N J} : ℝ) / (torsionOrder K * X)

def principalBox (J : NI K) (X : ℝ) :=
  {A : NI K // J.val ∣ A.val ∧ IsPrincipal A.val ∧ N A ≤ X * N J}

theorem principal_mul_iff (J A : NI K) :
    IsPrincipal (J * A).val ↔ ClassGroup.mk0 A = (ClassGroup.mk0 J)⁻¹ := by
  rw [← ClassGroup.mk0_eq_one_iff (J * A).property]
  change ClassGroup.mk0 (J * A) = 1 ↔ _
  rw [map_mul, mul_eq_one_iff_inv_eq, eq_comm]

def principalEquiv (J : NI K) (X : ℝ) :
    {A : NI K // N A ≤ X ∧ ClassGroup.mk0 A = (ClassGroup.mk0 J)⁻¹} ≃ principalBox J X :=
  Equiv.ofBijective (fun A ↦ ⟨J * A.val, nonZeroDivisors_dvd_iff_dvd_coe.mp (dvd_mul_right _ _),
    (principal_mul_iff J A.val).mpr A.property.2, by
      rw [N_mul, mul_comm X]
      exact mul_le_mul_of_nonneg_left A.property.1 (N_pos J).le⟩) (by
        constructor
        · intro A B he
          exact Subtype.ext (mul_left_cancel (show J * A.val = J * B.val from
            congrArg Subtype.val he))
        · rintro ⟨B, hd, hp, hn⟩
          obtain ⟨A, rfl⟩ := nonZeroDivisors_dvd_iff_dvd_coe.mpr hd
          rw [N_mul, mul_comm X] at hn
          exact ⟨⟨A, (mul_le_mul_iff_right₀ (N_pos J)).mp hn, (principal_mul_iff J A).mp hp⟩, rfl⟩)

theorem cone_eq_ratio (J : NI K) (X : ℝ) :
    coneRatio J X = classRatio (ClassGroup.mk0 J)⁻¹ X := by
  have he : Nat.card (principalBox J X) * torsionOrder K =
      Nat.card {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) ≤ X * N J} :=
    card_isPrincipal_dvd_norm_le K J (X * N J)
  rw [coneRatio, ← he, ← Nat.card_congr (principalEquiv J X), Nat.cast_mul]
  have ht : (torsionOrder K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (torsionOrder_ne_zero K)
  rw [mul_comm _ (torsionOrder K : ℝ), mul_div_mul_left _ _ ht]
  rfl

theorem cone_limit (J : NI K) : Tendsto (coneRatio J) atTop (𝓝 (density K)) := by
  rw [show coneRatio J = classRatio (ClassGroup.mk0 J)⁻¹ from funext (cone_eq_ratio J)]
  exact ratio_limit _

/-- The leading constant can be recovered from the known qualitative limit.
The exponent and the implicit constant may depend on the lattice. -/
def ConeRate (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ J : NI K, ∃ a δ B : ℝ, 0 < δ ∧ 0 ≤ B ∧ ∀ X : ℝ, 1 ≤ X →
    |coneRatio J X - a| ≤ B * decay δ X

theorem rate_unique {J : NI K} {a δ B : ℝ} (hd : 0 < δ)
    (h : ∀ X : ℝ, 1 ≤ X → |coneRatio J X - a| ≤ B * decay δ X) : density K = a := by
  have ht : Tendsto (coneRatio J) atTop (𝓝 a) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (g := fun X ↦ B * decay δ X)
    · filter_upwards [eventually_ge_atTop 1] with X hx
      exact h X hx
    · simpa using (decay_limit hd).const_mul B
  exact tendsto_nhds_unique (cone_limit J) ht

theorem rate_class (h : ConeRate K) (C : ClassGroup (𝓞 K)) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 ≤ B ∧ ∀ X : ℝ, 1 ≤ X →
      |classRatio C X - density K| ≤ B * decay δ X := by
  obtain ⟨J, hJ⟩ := ClassGroup.mk0_surjective C⁻¹
  obtain ⟨a, δ, B, hd, hb, he⟩ := h J
  have ha := rate_unique hd he
  refine ⟨δ, B, hd, hb, fun X hx ↦ ?_⟩
  simpa only [cone_eq_ratio, hJ, inv_inv, ha] using he X hx

theorem count_of_cone (h : ConeRate K) : IdealClassError K := by
  classical
  choose δ B hd hb he using rate_class h
  obtain ⟨C, _, hc⟩ := univ.exists_min_image δ univ_nonempty
  obtain ⟨D, _, hd'⟩ := univ.exists_max_image B univ_nonempty
  refine ⟨δ C, B D, hd C, hb D, fun E X hx ↦ (he E X hx).trans ?_⟩
  have hle : decay (δ E) X ≤ decay (δ C) X :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (hc E (mem_univ _)))
      (Real.log_nonneg hx))
  exact mul_le_mul (hd' E (mem_univ _)) hle (Real.exp_pos _).le (hb _)

theorem cone_of_count (h : IdealClassError K) : ConeRate K := by
  obtain ⟨δ, B, hd, hb, he⟩ := h
  intro J
  refine ⟨density K, δ, B, hd, hb, fun X hx ↦ ?_⟩
  rw [cone_eq_ratio]
  exact he _ X hx

theorem count_iff_cone (K : Type) [Field K] [NumberField K] :
    IdealClassError K ↔ ConeRate K := ⟨cone_of_count, count_of_cone⟩

theorem trivial_mertens_of_cone (h : ConeRate K) : TwistedMertens (0 : Character K) :=
  trivial_mertens (count_of_cone h)

theorem character_mean_of_cone (h : ConeRate K) {χ : Character K} (hne : χ ≠ 0) :
    ∃ c, MeanError χ c := nontrivial_mean (count_of_cone h) hne

theorem decay_eq_rpow (δ : ℝ) {X : ℝ} (hx : 0 < X) :
    decay δ X = X ^ (-δ) := by
  rw [decay, Real.rpow_def_of_pos hx, mul_comm]

/-- Multiplication by the cutoff recovers the error in the count. -/
theorem rate_as_power {δ : ℝ} {X : ℝ} (hx : 0 < X) :
    X * decay δ X = X ^ (1 - δ) := by
  rw [decay_eq_rpow δ hx, sub_eq_add_neg, Real.rpow_add hx, Real.rpow_one]

end PrimeBoxes
end
end

section
open NumberField Ideal Finset Filter Module
open scoped nonZeroDivisors

noncomputable section
namespace PrimeBoxes

variable {K : Type} [Field K] [NumberField K]

open NumberField.InfinitePlace

def invArch (K : Type) [Field K] [NumberField K] (s : ℂ) :=
  (Complex.Gamma (s / 2))⁻¹ ^ nrRealPlaces K *
    (Complex.Gamma s)⁻¹ ^ nrComplexPlaces K

theorem invArch_entire (K : Type) [Field K] [NumberField K] :
    Differentiable ℂ (invArch K) :=
  ((Complex.differentiable_one_div_Gamma.comp
    (differentiable_id.div_const (2 : ℂ))).pow _).mul
    (Complex.differentiable_one_div_Gamma.pow _)

theorem arch_zero {s : ℂ} (h₁ : Complex.Gamma (s / 2) = 0) (h₂ : Complex.Gamma s = 0) :
    invArch K s = 0 := by
  have hp := Fintype.card_pos (α := InfinitePlace K)
  rw [card_eq_nrRealPlaces_add_nrComplexPlaces] at hp
  rw [invArch, h₁, h₂, inv_zero]
  by_cases h : nrRealPlaces K = 0
  · rw [zero_pow (show nrComplexPlaces K ≠ 0 by omega), mul_zero]
  rw [zero_pow h, zero_mul]

theorem invArch_zero (K : Type) [Field K] [NumberField K] : invArch K 0 = 0 :=
  arch_zero (by simp) Complex.Gamma_zero

theorem invArch_neg_two (K : Type) [Field K] [NumberField K] : invArch K (-2) = 0 := by
  apply arch_zero
  · rw [show (-2 : ℂ) / 2 = -(1 : ℕ) by norm_num]
    exact Complex.Gamma_neg_nat_eq_zero 1
  · simpa using Complex.Gamma_neg_nat_eq_zero 2

/-- The scale variable has been chosen so the weight is one.
The factor A can absorb powers of constants and the lattice normalization. -/
def ThetaMellin (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ C : ClassGroup (𝓞 K), ∃ (P : WeakFEPair ℂ) (A : ℂ → ℂ),
    P.k = 1 ∧ Differentiable ℂ A ∧ ∀ s : ℂ, 1 < s.re →
      LSeries (zetaCoeff C) s = A s * invArch K s * mellin (fun x ↦ P.f x - P.f₀) s

def archSlope (K : Type) [Field K] [NumberField K] : ℂ → ℂ := dslope (invArch K) 0

theorem archSlope_entire (K : Type) [Field K] [NumberField K] :
    Differentiable ℂ (archSlope K) :=
  differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr
    (invArch_entire K).differentiableOn)

theorem archSlope_eq (K : Type) [Field K] [NumberField K] {s : ℂ} (hs : s ≠ 0) :
    archSlope K s = invArch K s / s := by
  rw [archSlope, dslope_of_ne _ hs, slope_def_field, invArch_zero, sub_zero, sub_zero]

def thetaRegular (K : Type) [Field K] [NumberField K] (P : WeakFEPair ℂ) (s : ℂ) :=
  (s - 1) * (invArch K s * P.Λ₀ s - archSlope K s * P.f₀) +
    invArch K s * P.ε * P.g₀

theorem theta_entire (K : Type) [Field K] [NumberField K] (P : WeakFEPair ℂ) :
    Differentiable ℂ (thetaRegular K P) :=
  ((differentiable_id.sub_const 1).mul (((invArch_entire K).mul P.differentiable_Λ₀).sub
    ((archSlope_entire K).mul_const P.f₀))).add
    (((invArch_entire K).mul_const P.ε).mul_const P.g₀)

theorem theta_zero (K : Type) [Field K] [NumberField K] (P : WeakFEPair ℂ) :
    thetaRegular K P (-2) = 0 := by
  rw [thetaRegular, archSlope_eq K (by norm_num : (-2 : ℂ) ≠ 0), invArch_neg_two]
  ring

theorem theta_eq (K : Type) [Field K] [NumberField K] (P : WeakFEPair ℂ) (hk : P.k = 1)
    {s : ℂ} (hs : 1 < s.re) :
    thetaRegular K P s = (s - 1) * (invArch K s * mellin (fun x ↦ P.f x - P.f₀) s) := by
  have h₀ : s ≠ 0 := by rintro rfl; norm_num at hs
  have h₁ : 1 - s ≠ 0 := sub_ne_zero.mpr (by rintro rfl; norm_num at hs)
  rw [(P.hasMellin (show P.k < s.re by rwa [hk])).2, thetaRegular, archSlope_eq K h₀,
    WeakFEPair.Λ, hk, Complex.ofReal_one, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem zeta_of_theta (h : ThetaMellin K) : ZetaContinuation K := by
  intro C
  obtain ⟨P, A, hk, ha, he⟩ := h C
  refine ⟨fun s ↦ A s * thetaRegular K P s, ha.mul (theta_entire K P), ?_, ?_⟩
  · intro s hs
    change A s * thetaRegular K P s = _
    rw [he s hs, theta_eq K P hk hs]
    ring
  · exact mul_eq_zero_of_right _ (theta_zero K P)

theorem twisted_of_theta (h : ConeRate K) (ht : ThetaMellin K) (χ : Character K) :
    TwistedMertens χ :=
  mertens_of_zeta (count_of_cone h) (zeta_of_theta ht) χ

theorem estimate_of_theta (h : ConeRate K) (ht : ThetaMellin K)
    {I : Ideal (𝓞 K)} (hi : I ≠ ⊥) {d : ℕ} (b : Basis (Fin d) ℤ I) : Estimate b :=
  estimate_of_zeta (count_of_cone h) (zeta_of_theta ht) hi b

theorem estimate_without_quadratic (h : ConeRate K)
    (hq : ∀ χ : Character K, χ + χ = 0 → χ = 0)
    {I : Ideal (𝓞 K)} (hi : I ≠ ⊥) {d : ℕ} (b : Basis (Fin d) ℤ I) : Estimate b := by
  apply estimate_of_class hi b
  apply primeLower_of_twisted
  intro χ
  apply twisted_of_count (count_of_cone h) χ
  exact fun hn ↦ complex_mean_nonzero χ (mt (hq χ) hn)

theorem from_theta
    (H : ∀ (L : Type) [Field L] [NumberField L], ConeRate L)
    (Ht : ∀ (L : Type) [Field L] [NumberField L], ThetaMellin L) :
    ∀ (L : Type) [Field L] [NumberField L] (J : Ideal (𝓞 L)), J ≠ ⊥ →
      ∀ (n : ℕ) (b : Basis (Fin n) ℤ J), Estimate b :=
  from_twisted_mertens fun L _ _ χ ↦ twisted_of_theta (H L) (Ht L) χ

end PrimeBoxes
end
end

section
section
open Set Metric MeasureTheory Module Bornology
open scoped Classical Pointwise
noncomputable section
namespace PrimeBoxes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

def Thin (s : Set E) : Prop :=
  ∀ D : ℝ, 0 ≤ D → ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
    ∃ U : Set E, IsBounded U ∧ volume.real U ≤ C / t ∧
      ∀ x ∈ s, closedBall x (D / t) ⊆ U

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem thin_cover {α : Type} [Fintype α] {s : Set E} (f : α → Set E)
    (h : ∀ i, Thin (f i)) (hs : ∀ x ∈ s, ∃ i, x ∈ f i) : Thin s := by
  intro D hd
  choose C hc hC using fun i ↦ h i D hd
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ ↦ hc i, fun t ht ↦ ?_⟩
  choose U hb hv hu using fun i ↦ hC i t ht
  refine ⟨⋃ i, U i, isBounded_iUnion.mpr hb, ?_, fun x hx ↦ ?_⟩
  · rw [Finset.sum_div]
    exact (measureReal_iUnion_fintype_le U).trans (Finset.sum_le_sum fun i _ ↦ hv i)
  obtain ⟨i, hi⟩ := hs x hx
  exact (hu i x hi).trans (subset_iUnion U i)

variable {ι : Type} [Fintype ι]

def cubeFace (i : ι) (a : ℝ) : Set (ι → ℝ) :=
  {x | x ∈ Icc 0 1 ∧ x i = a}

def faceGrid (i : ι) (a t : ℝ) (k : {j // j ≠ i} → Fin (⌊t⌋₊ + 1)) (j : ι) : ℝ :=
  if h : j = i then a else (k ⟨j, h⟩).val / t

theorem grid_approx {i : ι} {a t : ℝ} (ht : 0 < t) {x : ι → ℝ}
    (hx : x ∈ cubeFace i a) :
    ∃ k, faceGrid i a t k ∈ Icc 0 1 ∧ dist x (faceGrid i a t k) ≤ 1 / t := by
  let k : {j // j ≠ i} → Fin (⌊t⌋₊ + 1) := fun j ↦
    ⟨⌊x j * t⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (mul_le_of_le_one_left ht.le (hx.1.2 j)))⟩
  have H (j : ι) : 0 ≤ faceGrid i a t k j ∧ faceGrid i a t k j ≤ x j ∧
      x j - faceGrid i a t k j ≤ 1 / t := by
    unfold faceGrid
    split
    · subst j
      rw [hx.2, sub_self]
      exact ⟨hx.2 ▸ (show 0 ≤ x i from hx.1.1 i), le_rfl, by positivity⟩
    change 0 ≤ (⌊x j * t⌋₊ : ℝ) / t ∧ _ ≤ x j ∧ x j - (⌊x j * t⌋₊ : ℝ) / t ≤ _
    refine ⟨by positivity, (div_le_iff₀ ht).mpr (Nat.floor_le (mul_nonneg (hx.1.1 j) ht.le)), ?_⟩
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ ht, add_comm]
    exact (Nat.lt_floor_add_one _).le
  refine ⟨k, ⟨fun j ↦ (H j).1, fun j ↦ (H j).2.1.trans (hx.1.2 j)⟩,
    (dist_pi_le_iff (by positivity)).mpr fun j ↦ ?_⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (H j).2.1)]
  exact (H j).2.2

theorem grid_volume_bound {d : ℕ} (hd : 0 < d) {R V t : ℝ}
    (hR : 0 ≤ R) (hV : 0 ≤ V) (ht : 1 ≤ t) :
    ((⌊t⌋₊ : ℝ) + 1) ^ (d - 1) * ((R / t) ^ d * V) ≤
      (2 ^ (d - 1) * R ^ d * V) / t := by
  have ht' : 0 < t := by linarith
  calc
    _ ≤ (2 * t) ^ (d - 1) * ((R / t) ^ d * V) := by
      gcongr
      linarith [Nat.floor_le ht'.le]
    _ = _ := by
      rw [mul_pow, div_pow, show t ^ d = t ^ (d - 1) * t by
        rw [← pow_succ, Nat.sub_add_cancel hd]]
      field_simp

theorem thin_face (f : (ι → ℝ) → E) (hf : ContDiff ℝ 1 f)
    (hd : finrank ℝ E = Fintype.card ι) (i : ι) (a : ℝ) :
    Thin (f '' cubeFace i a) := by
  obtain ⟨L, hL⟩ := hf.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1))
  intro D hD
  let d := Fintype.card ι
  have hp : 0 < d := Fintype.card_pos_iff.mpr ⟨i⟩
  refine ⟨2 ^ (d - 1) * (D + L) ^ d * volume.real (ball (0 : E) 1), by positivity,
    fun t ht ↦ ?_⟩
  have ht' : 0 < t := by linarith
  let U := fun k ↦ closedBall (f (faceGrid i a t k)) ((D + L) / t)
  refine ⟨⋃ k, U k, isBounded_iUnion.mpr fun _ ↦ isBounded_closedBall, ?_, ?_⟩
  · refine (measureReal_iUnion_fintype_le U).trans ?_
    simp only [U, Measure.addHaar_real_closedBall volume _ (show 0 ≤ (D + L) / t by positivity),
      hd, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_subtype_compl (fun j ↦ j = i), Fintype.card_subtype_eq,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    exact grid_volume_bound hp (by positivity) measureReal_nonneg ht
  rintro _ ⟨x, hx, rfl⟩ y hy
  obtain ⟨k, hk, hdist⟩ := grid_approx ht' hx
  apply mem_iUnion.mpr
  refine ⟨k, mem_closedBall.mpr ((dist_triangle y (f x) _).trans ?_)⟩
  rw [add_div, ← mul_one_div (L : ℝ)]
  exact add_le_add (mem_closedBall.mp hy)
    ((hL.dist_le_mul x hx.1 _ hk).trans (mul_le_mul_of_nonneg_left hdist L.2))

end PrimeBoxes
end
end

section
open NumberField NumberField.InfinitePlace NumberField.Units
  NumberField.Units.dirichletUnitTheorem NumberField.mixedEmbedding
  NumberField.mixedEmbedding.fundamentalCone MeasureTheory Set
open scoped Classical Pointwise

noncomputable section
namespace PrimeBoxes

variable (K : Type) [Field K] [NumberField K]

abbrev ConeIndex := InfinitePlace K ⊕ {w : InfinitePlace K // IsComplex w}
abbrev ConeSign := {w : InfinitePlace K // IsReal w} → Bool

theorem cone_dimension : Module.finrank ℝ (mixedSpace K) = Fintype.card (ConeIndex K) := by
  rw [mixedEmbedding.finrank, ← card_add_two_mul_card_eq_rank, Fintype.card_sum,
    card_eq_nrRealPlaces_add_nrComplexPlaces, two_mul, ← add_assoc]

variable {K}

def coneRadius (z : realSpace K) : realSpace K :=
  z w₀ • expMapBasis (fun w ↦ if w = w₀ then 0 else z w)

theorem radius_mem_interior {x : mixedSpace K} {z : realSpace K}
    (hz : ∀ w, z w ∈ Ioo (0 : ℝ) 1) (he : coneRadius z = normAtAllPlaces x) :
    x ∈ interior (normLeOne K) := by
  apply subset_interior_normLeOne
  refine ⟨fun w ↦ if w = w₀ then Real.log (z w₀) else z w, ?_, ?_⟩
  · rw [interior_paramSet, mem_univ_pi]
    intro w
    split_ifs
    · exact Real.log_neg (hz w₀).1 (hz w₀).2
    exact hz w
  · rw [expMapBasis_apply'', if_pos rfl, Real.exp_log (hz w₀).1, ← he, coneRadius]
    congr 2
    funext w
    split_ifs <;> rfl

theorem radius_boundary {x : mixedSpace K} (hx : x ∈ frontier (normLeOne K)) :
    ∃ z : realSpace K, z ∈ Icc 0 1 ∧ coneRadius z = normAtAllPlaces x ∧
      ∃ w, z w = 0 ∨ z w = 1 := by
  have hc : normAtAllPlaces x ∈ compactSet K := closure_normLeOne_subset K hx.1
  obtain ⟨c, hc, _, ⟨y, hy, rfl⟩, he⟩ := hc
  let z : realSpace K := fun w ↦ if w = w₀ then c else y w
  have hz (w) : z w ∈ Icc (0 : ℝ) 1 := by
    unfold z
    split_ifs with h
    · exact hc
    simpa [h] using hy w (mem_univ _)
  have he' : coneRadius z = normAtAllPlaces x := by
    rw [coneRadius, show z w₀ = c from if_pos rfl, ← he]
    congr 2
    funext w
    by_cases h : w = w₀
    · subst w
      simpa using (show y w₀ = 0 by simpa using hy w₀ (mem_univ _)).symm
    simp [z, h]
  refine ⟨z, ⟨fun w ↦ (hz w).1, fun w ↦ (hz w).2⟩, he', ?_⟩
  by_contra! h
  exact hx.2 (radius_mem_interior (fun w ↦
    ⟨lt_of_le_of_ne (hz w).1 (h w).1.symm, lt_of_le_of_ne (hz w).2 (h w).2⟩) he')

def coneChart (b : ConeSign K) (u : ConeIndex K → ℝ) : mixedSpace K :=
  let r := coneRadius (fun w ↦ u (.inl w))
  (fun w ↦ if b w then r w else -r w,
   fun w ↦ (r w : ℂ) * Complex.exp (((8 * u (.inr w) - 4 : ℝ) : ℂ) * Complex.I))

theorem smooth_coneChart (b : ConeSign K) : ContDiff ℝ 1 (coneChart b) := by
  let p : (ConeIndex K → ℝ) → realSpace K :=
    fun u w ↦ if w = w₀ then 0 else u (.inl w)
  have hp : ContDiff ℝ 1 p := by
    rw [contDiff_pi]
    intro w
    by_cases h : w = w₀ <;> simp only [p, h, if_true, if_false] <;> fun_prop
  have hq := (completeBasis K).equivFunL.symm.contDiff.comp hp
  have hr (w : InfinitePlace K) :
      ContDiff ℝ 1 (fun u : ConeIndex K → ℝ ↦ coneRadius (fun v ↦ u (.inl v)) w) := by
    change ContDiff ℝ 1 (fun u : ConeIndex K → ℝ ↦ u (.inl w₀) *
      Real.exp ((w.mult : ℝ)⁻¹ * (((completeBasis K).equivFunL.symm ∘ p) u w)))
    fun_prop
  apply ContDiff.prodMk
  · rw [contDiff_pi]
    intro w
    split_ifs <;> first | exact hr w | exact (hr w).neg
  · rw [contDiff_pi]
    intro w
    have h : ContDiff ℝ 1 (fun x : ConeIndex K → ℝ ↦ 8 * x (.inr w) - 4) := by fun_prop
    exact (Complex.ofRealCLM.contDiff.comp (hr w)).mul
      (((Complex.ofRealCLM.contDiff.comp h).mul contDiff_const).cexp)

theorem chart_boundary {x : mixedSpace K} (hx : x ∈ frontier (normLeOne K)) :
    ∃ (b : ConeSign K) (i : ConeIndex K) (c : Bool),
      x ∈ coneChart b '' cubeFace i (if c then 1 else 0) := by
  obtain ⟨z, hz, he, w, hw⟩ := radius_boundary hx
  let u : ConeIndex K → ℝ := Sum.elim z (fun v ↦ ((x.2 v).arg + 4) / 8)
  have hu : u ∈ Icc 0 1 := by
    constructor
    · rintro (v | v)
      · exact hz.1 v
      change 0 ≤ ((x.2 v).arg + 4) / 8
      linarith [Complex.neg_pi_lt_arg (x.2 v), Real.pi_lt_four]
    · rintro (v | v)
      · exact hz.2 v
      change ((x.2 v).arg + 4) / 8 ≤ 1
      linarith [Complex.arg_le_pi (x.2 v), Real.pi_lt_four]
  let b : ConeSign K := fun v ↦ decide (0 ≤ x.1 v)
  have hb : coneChart b u = x := by
    apply Prod.ext
    · funext v
      change (if b v then coneRadius z v else -coneRadius z v) = x.1 v
      rw [he, normAtAllPlaces_apply, normAtPlace_apply_of_isReal v.property, Real.norm_eq_abs]
      by_cases h : 0 ≤ x.1 v
      · simp [b, h, abs_of_nonneg h]
      simp [b, h, abs_of_neg (lt_of_not_ge h)]
    · funext v
      change (coneRadius z v : ℂ) * Complex.exp (((8 * (((x.2 v).arg + 4) / 8) - 4 : ℝ) : ℂ)
        * Complex.I) = x.2 v
      rw [he, normAtAllPlaces_apply, normAtPlace_apply_of_isComplex v.property,
        show 8 * (((x.2 v).arg + 4) / 8) - 4 = (x.2 v).arg by ring]
      exact Complex.norm_mul_exp_arg_mul_I _
  rcases hw with h | h
  · exact ⟨b, .inl w, false, u, ⟨hu, h⟩, hb⟩
  exact ⟨b, .inl w, true, u, ⟨hu, h⟩, hb⟩

theorem thin_cone (K : Type) [Field K] [NumberField K] : Thin (frontier (normLeOne K)) := by
  apply thin_cover (fun p : ConeSign K × ConeIndex K × Bool ↦
    coneChart p.1 '' cubeFace p.2.1 (if p.2.2 then 1 else 0))
  · exact fun _ ↦ thin_face _ (smooth_coneChart _) (cone_dimension K) _ _
  intro x hx
  obtain ⟨b, i, c, h⟩ := chart_boundary hx
  exact ⟨(b, i, c), h⟩

end PrimeBoxes
end
end
end

section
section
open Set Metric MeasureTheory Module Bornology
open scoped Classical Pointwise

noncomputable section
namespace PrimeBoxes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem near_frontier {s U : Set E} {r : ℝ}
    (h : ∀ z ∈ frontier s, closedBall z r ⊆ U) {x y : E}
    (hx : x ∈ s) (hy : y ∉ s) (hd : dist x y ≤ r) : x ∈ U ∧ y ∈ U := by
  have H {a b : E} {A : Set E} (ha : a ∈ A) (hb : b ∉ A) (he : frontier A = frontier s)
      (hab : dist a b ≤ r) : a ∈ U := by
    obtain ⟨z, hz, heq⟩ := exists_mem_frontier_infDist_compl_eq_dist ha
      (show A ≠ univ by rintro rfl; exact hb (mem_univ _))
    apply h z (he ▸ hz)
    rw [mem_closedBall, ← heq]
    exact (infDist_le_dist_of_mem (show b ∈ Aᶜ from hb)).trans hab
  exact ⟨H hx hy rfl hd, H (show y ∈ sᶜ from hy) (notMem_compl_iff.mpr hx)
    (frontier_compl s) (dist_comm x y ▸ hd)⟩

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem dilation_volume {t : ℝ} (ht : 0 < t) (s : Set E) :
    volume.real (t • s) = t ^ finrank ℝ E * volume.real s := by
  rw [measureReal_def, Measure.addHaar_smul_of_nonneg volume ht.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  rfl

variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

theorem cell_data : ∃ P : Set E, MeasurableSet P ∧ IsBounded P ∧ 0 < volume.real P ∧
    ∀ x : E, ∃! v : L, (-(v : E)) + x ∈ P := by
  let b := Free.chooseBasis ℤ L
  let e := b.ofZLatticeBasis ℝ L
  refine ⟨ZSpan.fundamentalDomain e, ZSpan.fundamentalDomain_measurableSet e,
    ZSpan.fundamentalDomain_isBounded e, ?_, fun x ↦ ?_⟩
  · rw [← ZLattice.covolume_eq_measure_fundamentalDomain L volume
      (ZLattice.isAddFundamentalDomain b volume)]
    exact ZLattice.covolume_pos L volume
  have H := ZSpan.exist_unique_vadd_mem_fundamentalDomain e x
  rw [show Submodule.span ℤ (range e) = L from Basis.ofZLatticeBasis_span ℝ L b] at H
  obtain ⟨v, hv, h⟩ := H
  refine ⟨-v, by change -((-v : L) : E) + x ∈ _; rw [Submodule.coe_neg, neg_neg]; exact hv, fun w hw ↦ ?_⟩
  rw [← h (-w) hw, neg_neg]

omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem cell_comparison {P : Set E} (hm : MeasurableSet P) (hb : IsBounded P)
    (hu : ∀ x : E, ∃! v : L, (-(v : E)) + x ∈ P)
    {D : ℝ} (hD : ∀ x ∈ P, ‖x‖ ≤ D)
    {s U : Set E} (hs : IsBounded s) (hU : IsBounded U)
    {t : ℝ} (ht : 0 < t) (h : ∀ z ∈ frontier s, closedBall z (D / t) ⊆ U)
    (hf : (t • s ∩ (L : Set E)).Finite) :
    |(Nat.card ↥(t • s ∩ (L : Set E)) : ℝ) * volume.real P -
      t ^ finrank ℝ E * volume.real s| ≤ t ^ finrank ℝ E * volume.real U := by
  let A := t • s ∩ (L : Set E)
  let : Fintype A := hf.fintype
  let f := fun v : A ↦ (fun x ↦ -v.val + x) ⁻¹' P
  have hf' (v : A) : IsBounded (f v) := by
    apply (hb.vadd v.val).subset
    intro x hx
    exact mem_vadd_set.mpr ⟨-v.val + x, hx, add_neg_cancel_left _ _⟩
  have hd : Pairwise (fun v w ↦ Disjoint (f v) (f w)) := by
    intro v w hv
    apply Set.disjoint_left.mpr
    intro x hx hy
    have he := (hu x).unique (y₁ := (⟨v.val, v.property.2⟩ : L))
      (y₂ := (⟨w.val, w.property.2⟩ : L)) hx hy
    exact hv (Subtype.ext (congrArg (fun a : L ↦ (a : E)) he))
  have hvol : volume.real (⋃ v, f v) = (Nat.card A : ℝ) * volume.real P := by
    rw [measureReal_iUnion_fintype hd (fun v ↦ hm.preimage (by fun_prop : Measurable
      (fun x : E ↦ -v.val + x))) (fun v ↦ (hf' v).measure_lt_top.ne)]
    simp [f, measureReal_def, measure_preimage_add, Nat.card_eq_fintype_card]
  have close (x v : E) (hv : -v + x ∈ P) : dist (t⁻¹ • x) (t⁻¹ • v) ≤ D / t := by
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), dist_eq_norm,
      sub_eq_neg_add, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hD _ hv) (by positivity)
  have H1 : (⋃ v, f v) ⊆ t • s ∪ t • U := by
    intro x hx
    obtain ⟨v, hv⟩ := mem_iUnion.mp hx
    rw [mem_union, mem_smul_set_iff_inv_smul_mem₀ ht.ne', mem_smul_set_iff_inv_smul_mem₀ ht.ne']
    apply or_iff_not_imp_left.mpr
    intro hnot
    have hv' := (mem_smul_set_iff_inv_smul_mem₀ ht.ne' s v.val).mp v.property.1
    exact (near_frontier h hv' hnot ((dist_comm _ _).trans_le (close x v.val hv))).2
  have H2 : t • s ⊆ (⋃ v, f v) ∪ t • U := by
    intro x hx
    obtain ⟨v, hv, _⟩ := hu x
    by_cases hvs : (v : E) ∈ t • s
    · exact Or.inl (mem_iUnion.mpr ⟨⟨v, hvs, v.property⟩, hv⟩)
    rw [mem_smul_set_iff_inv_smul_mem₀ ht.ne'] at hvs hx
    exact Or.inr ((mem_smul_set_iff_inv_smul_mem₀ ht.ne' U x).mpr
      (near_frontier h hx hvs (close x v hv)).1)
  have h1 := (measureReal_mono (μ := volume) H1
    ((hs.smul₀ t).union (hU.smul₀ t)).measure_lt_top.ne).trans (measureReal_union_le _ _)
  have h2 := (measureReal_mono (μ := volume) H2
    ((isBounded_iUnion.mpr hf').union (hU.smul₀ t)).measure_lt_top.ne).trans (measureReal_union_le _ _)
  rw [← dilation_volume ht, ← dilation_volume ht, ← hvol]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

theorem lattice_error {s : Set E} (hs : IsBounded s) (h : Thin (frontier s)) :
    ∃ a B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 1 ≤ t →
      |(Nat.card ↥(t • s ∩ (L : Set E)) : ℝ) / t ^ finrank ℝ E - a| ≤ B / t := by
  obtain ⟨P, hm, hb, hp, hu⟩ := cell_data L
  obtain ⟨D, hd⟩ := isBounded_iff_forall_norm_le.mp hb
  obtain ⟨C, hc, H⟩ := h |D| (abs_nonneg D)
  refine ⟨volume.real s / volume.real P, C / volume.real P, by positivity, fun t ht ↦ ?_⟩
  have ht' : 0 < t := by linarith
  obtain ⟨U, hU, hv, h'⟩ := H t ht
  have hf : (t • s ∩ (L : Set E)).Finite := by
    rw [← Basis.ofZLatticeBasis_span ℝ L (Free.chooseBasis ℤ L)]
    exact ZSpan.setFinite_inter _ (hs.smul₀ t)
  have he := cell_comparison L hm hb hu (fun x hx ↦ (hd x hx).trans (le_abs_self D))
    hs hU ht' h' hf
  have H' := he.trans (mul_le_mul_of_nonneg_left hv (by positivity))
  rw [div_sub_div _ _ (by positivity) hp.ne', abs_div,
    abs_of_pos (show 0 < t ^ finrank ℝ E * volume.real P by positivity),
    le_div_iff₀ ht', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hp]
  rw [mul_div_assoc', le_div_iff₀ ht'] at H'
  linarith [mul_le_mul_of_nonneg_right H' hp.le]

end PrimeBoxes
end
end

section
open NumberField NumberField.Units NumberField.mixedEmbedding
  NumberField.mixedEmbedding.fundamentalCone Set MeasureTheory
open scoped Classical Pointwise nonZeroDivisors

noncomputable section
namespace PrimeBoxes

variable {K : Type} [Field K] [NumberField K]

theorem dilated_cone {t : ℝ} (ht : 0 < t) (x : mixedSpace K) :
    x ∈ t • normLeOne K ↔ x ∈ fundamentalCone K ∧
      mixedEmbedding.norm x ≤ t ^ Module.finrank ℚ K := by
  rw [mem_smul_set_iff_inv_smul_mem₀ ht.ne', mem_normLeOne, smul_mem_iff_mem (inv_ne_zero ht.ne'),
    mixedEmbedding.norm_smul, abs_of_pos (inv_pos.mpr ht), inv_pow, inv_mul_le_iff₀ (by positivity),
    mul_one]

theorem integral_lattice_mem (J : NI K) (x : mixedSpace K) :
    x ∈ idealLattice K (FractionalIdeal.mk0 K J) ↔
      ∃ a ∈ (J : Ideal (𝓞 K)), mixedEmbedding K (a : K) = x := by
  rw [mem_idealLattice, FractionalIdeal.coe_mk0]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, h⟩
    exact ⟨a, ha, h⟩
  rintro ⟨a, ha, h⟩
  exact ⟨_, ⟨a, ha, rfl⟩, h⟩

theorem cone_card (J : NI K) {t : ℝ} (ht : 0 < t) :
    Nat.card ↥(t • normLeOne K ∩
        (idealLattice K (FractionalIdeal.mk0 K J) : Set (mixedSpace K))) =
      Nat.card {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) ≤
        t ^ Module.finrank ℚ K} := by
  apply Nat.card_congr
  refine (Equiv.subtypeEquivProp ?_).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (idealSet K J)
      (fun a ↦ mixedEmbedding.norm a ≤ t ^ Module.finrank ℚ K)).symm
  ext x
  simp only [mem_inter_iff, dilated_cone ht, SetLike.mem_coe, integral_lattice_mem]
  change _ ↔ x ∈ idealSet K J ∧ _
  rw [mem_idealSet]
  exact and_right_comm

def coneScale (J : NI K) (X : ℝ) : ℝ :=
  (X * N J) ^ ((Module.finrank ℚ K : ℝ)⁻¹)

theorem coneScale_ge (J : NI K) {X : ℝ} (hx : 1 ≤ X) : 1 ≤ coneScale J X :=
  Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hx (N_one_le J)) (by positivity)

theorem coneScale_pow (J : NI K) {X : ℝ} (hx : 1 ≤ X) :
    coneScale J X ^ Module.finrank ℚ K = X * N J :=
  Real.rpow_inv_natCast_pow (mul_nonneg (zero_le_one.trans hx) (N_pos J).le)
    Module.finrank_pos.ne'

theorem coneScale_decay (J : NI K) {X : ℝ} (hx : 1 ≤ X) :
    (coneScale J X)⁻¹ ≤ decay (Module.finrank ℚ K : ℝ)⁻¹ X := by
  have hx' := zero_lt_one.trans_le hx
  rw [decay_eq_rpow _ hx', Real.rpow_neg hx'.le]
  rw [← one_div, ← one_div (X ^ _)]
  apply one_div_le_one_div_of_le (by positivity)
  exact Real.rpow_le_rpow hx'.le (le_mul_of_one_le_right hx'.le (N_one_le J)) (by positivity)

theorem cone_rate_degree (J : NI K) :
    ∃ a B : ℝ, 0 ≤ B ∧ ∀ X : ℝ, 1 ≤ X →
      |coneRatio J X - a| ≤ B * decay (Module.finrank ℚ K : ℝ)⁻¹ X := by
  obtain ⟨a, B, hb, he⟩ := lattice_error (idealLattice K (FractionalIdeal.mk0 K J))
    (isBounded_normLeOne K) (thin_cone K)
  let R := N J / torsionOrder K
  have hn := N_pos J
  have hw : 0 < (torsionOrder K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (torsionOrder_ne_zero K))
  have hr : 0 < R := div_pos hn hw
  refine ⟨R * a, R * B, by positivity, fun X hx ↦ ?_⟩
  have hx' := zero_lt_one.trans_le hx
  have H := he _ (coneScale_ge J hx)
  rw [mixedEmbedding.finrank, cone_card J (zero_lt_one.trans_le (coneScale_ge J hx)),
    coneScale_pow J hx] at H
  have hr' (z : ℝ) : z / ((torsionOrder K : ℝ) * X) = R * (z / (X * N J)) := by
    unfold R
    field_simp
  rw [coneRatio, hr', ← mul_sub, abs_mul, abs_of_pos hr, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hr.le
  refine H.trans ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (coneScale_decay J hx) hb

theorem cone_rate (K : Type) [Field K] [NumberField K] : ConeRate K := by
  intro J
  obtain ⟨a, B, hb, he⟩ := cone_rate_degree J
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  exact ⟨a, _, B, inv_pos.mpr (Nat.cast_pos.mpr hd), hb, he⟩

theorem ideal_class_error (K : Type) [Field K] [NumberField K] : IdealClassError K :=
  count_of_cone (cone_rate K)

theorem estimate_odd (hq : ∀ χ : Character K, χ + χ = 0 → χ = 0)
    {I : Ideal (𝓞 K)} (hi : I ≠ ⊥) {d : ℕ} (b : Module.Basis (Fin d) ℤ I) : Estimate b :=
  estimate_without_quadratic (cone_rate K) hq hi b

theorem estimate_of_mellin (ht : ThetaMellin K)
    {I : Ideal (𝓞 K)} (hi : I ≠ ⊥) {d : ℕ} (b : Module.Basis (Fin d) ℤ I) : Estimate b :=
  estimate_of_theta (cone_rate K) ht hi b

theorem from_mellin
    (Ht : ∀ (L : Type) [Field L] [NumberField L], ThetaMellin L) :
    ∀ (L : Type) [Field L] [NumberField L] (J : Ideal (𝓞 L)), J ≠ ⊥ →
      ∀ (n : ℕ) (b : Module.Basis (Fin n) ℤ J), Estimate b :=
  from_theta cone_rate Ht

end PrimeBoxes
end
end
end

section
section
open Set Metric MeasureTheory UnitAddTorus Topology
open scoped Classical

noncomputable section
namespace PrimeBoxes

variable {ι : Type}

def intPoint (n : ι → ℤ) (i : ι) : ℝ := n i

def modOne (x : ι → ℝ) : UnitAddTorus ι := fun i ↦ x i

theorem torus_quotient : IsOpenQuotientMap (modOne (ι := ι)) :=
  IsOpenQuotientMap.piMap (f := fun _ : ι ↦ ((↑) : ℝ → UnitAddCircle))
    fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk

theorem modOne_shift (n : ι → ℤ) (x : ι → ℝ) : modOne (intPoint n + x) = modOne x := by
  funext i
  have h : ((n i : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n i, by simp⟩
  change (((n i : ℝ) + x i : ℝ) : UnitAddCircle) = _
  rw [QuotientAddGroup.mk_add, h, zero_add]
  rfl

def unitBox (ι : Type) := {x : ι → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) (0 + 1)}

theorem int_tiles (x : ι → ℝ) : ∃! n, x ∈ (intPoint n + ·) '' unitBox ι := by
  have hh (i : ι) := existsUnique_sub_zsmul_mem_Ioc (zero_lt_one : (0 : ℝ) < 1) (x i) 0
  choose k hk using fun i ↦ (hh i).exists
  refine ⟨k, ⟨x - intPoint k, fun i ↦ ?_, add_sub_cancel _ _⟩, ?_⟩
  · simpa [intPoint] using hk i
  rintro n ⟨y, hy, he⟩
  funext i
  apply (hh i).unique _ (hk i)
  rw [← he]
  simpa [intPoint] using hy i

variable [Fintype ι]

theorem integral_periodize {f : (ι → ℝ) → ℂ} (hf : Integrable f) :
    ∫ x in unitBox ι, ∑' n, f (intPoint n + x) = ∫ x, f x := by
  let s := fun n : ι → ℤ ↦ (intPoint n + ·) '' unitBox ι
  have emb (n : ι → ℤ) : MeasurableEmbedding (intPoint n + ·) :=
    (MeasurableEquiv.addLeft (intPoint n)).measurableEmbedding
  have hm (n) : MeasurableSet (s n) :=
    (emb n).measurableSet_image' (MeasurableSet.univ_pi' fun _ ↦ measurableSet_Ioc)
  have hd : Pairwise (fun n m ↦ Disjoint (s n) (s m)) := by
    intro n m h
    exact disjoint_left.mpr fun x hx hy ↦ h ((int_tiles x).unique hx hy)
  have hu : (⋃ n, s n) = univ := eq_univ_of_forall fun x ↦ mem_iUnion.mpr (int_tiles x).exists
  have hi (n) : IntegrableOn (fun x ↦ f (intPoint n + x)) (unitBox ι) :=
    (hf.comp_add_left (intPoint n)).integrableOn
  have hs : Summable fun n ↦ ∫ x in unitBox ι, ‖f (intPoint n + x)‖ := by
    have h := (hasSum_integral_iUnion hm hd hf.norm.integrableOn).summable
    simpa only [s, fun n ↦ (measurePreserving_add_left volume (intPoint n)).setIntegral_image_emb
      (emb n) (fun x ↦ ‖f x‖) (unitBox ι)] using h
  rw [← integral_tsum_of_summable_integral_norm hi hs, ← setIntegral_univ (f := f),
    ← hu, integral_iUnion hm hd hf.integrableOn]
  exact tsum_congr fun n ↦ ((measurePreserving_add_left volume (intPoint n)).setIntegral_image_emb
    (emb n) f (unitBox ι)).symm

def periodSum (f : (ι → ℝ) → ℂ) (x : ι → ℝ) := ∑' n, f (intPoint n + x)

omit [Fintype ι] in
theorem period_descent (f : (ι → ℝ) → ℂ) (hf : Continuous (periodSum f)) :
    ∃ g : C(UnitAddTorus ι, ℂ), ∀ x, g (modOne x) = periodSum f x := by
  choose rep hrep using (torus_quotient (ι := ι)).surjective
  have he (x) : periodSum f (rep (modOne x)) = periodSum f x := by
    have h (i) : ∃ n : ℤ, n • (1 : ℝ) = rep (modOne x) i - x i := by
      apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp
      rw [QuotientAddGroup.mk_sub]
      exact sub_eq_zero.mpr (congrFun (hrep (modOne x)) i)
    choose k hk using h
    have hr : rep (modOne x) = intPoint k + x := by
      funext i
      exact (eq_sub_iff_add_eq.mp (by simpa [intPoint] using hk i :
        intPoint k i = rep (modOne x) i - x i)).symm
    rw [hr, periodSum, periodSum]
    refine Eq.trans ?_ ((Equiv.addRight k).tsum_eq (fun n ↦ f (intPoint n + x)))
    exact tsum_congr fun n ↦ by simp [← add_assoc, show intPoint (n + k) = intPoint n + intPoint k
      by ext; simp [intPoint]]
  refine ⟨⟨periodSum f ∘ rep, torus_quotient.continuous_comp_iff.mp ?_⟩, he⟩
  exact (show (periodSum f ∘ rep) ∘ modOne = periodSum f from funext he).symm ▸ hf

def freqIntegral (f : (ι → ℝ) → ℂ) (m : ι → ℤ) :=
  ∫ x, mFourier (-m) (modOne x) * f x

theorem period_coeff {f : (ι → ℝ) → ℂ} (hi : Integrable f)
    {g : C(UnitAddTorus ι, ℂ)} (hg : ∀ x, g (modOne x) = periodSum f x) :
    mFourierCoeff g = freqIntegral f := by
  funext m
  have h : Integrable (fun x ↦ mFourier (-m) (modOne x) * f x) := by
    refine hi.norm.mono' (((mFourier (-m)).continuous.comp
      torus_quotient.continuous).aestronglyMeasurable.mul hi.1) (Filter.Eventually.of_forall ?_)
    intro x
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((ContinuousMap.norm_coe_le_norm _ _).trans_eq mFourier_norm)
  rw [freqIntegral, ← integral_periodize h, mFourierCoeff_eq_integral g m (0 : ι → ℝ)]
  apply setIntegral_congr_fun (MeasurableSet.univ_pi' fun _ ↦ measurableSet_Ioc)
  intro x _
  change mFourier (-m) (modOne x) * g (modOne x) = _
  simp_rw [hg, periodSum, modOne_shift, tsum_mul_left]

theorem multi_poisson {f : (ι → ℝ) → ℂ} (hi : Integrable f)
    (hc : Continuous (periodSum f)) (hs : Summable (freqIntegral f)) :
    ∑' n, f (intPoint n) = ∑' m, freqIntegral f m := by
  obtain ⟨g, hg⟩ := period_descent f hc
  have he := period_coeff hi hg
  have hh := hasSum_mFourier_series_apply_of_summable (f := g) (he.symm ▸ hs) 0
  have hz : modOne (0 : ι → ℝ) = 0 := rfl
  have hm (n : ι → ℤ) : mFourier n 0 = 1 := by
    simp only [mFourier, ContinuousMap.coe_mk, Pi.zero_apply, fourier_eval_zero, Finset.prod_const_one]
  rw [← hz, hg, periodSum] at hh
  simpa only [hz, he, hm, smul_eq_mul, mul_one, add_zero] using hh.tsum_eq.symm

end PrimeBoxes
end
end

section
open Set Metric MeasureTheory Module Filter Topology
open scoped Classical Real

noncomputable section
namespace PrimeBoxes

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem int_closed : IsClosedEmbedding (intPoint (ι := ι)) :=
  IsClosedEmbedding.piMap (f := fun _ : ι ↦ ((↑) : ℤ → ℝ)) fun _ ↦ Int.isClosedEmbedding_coe_real

theorem int_norm_top : Tendsto (fun n : ι → ℤ ↦ ‖intPoint n‖) cofinite atTop :=
  tendsto_norm_comp_cofinite_atTop_of_isClosedEmbedding int_closed

theorem lattice_pseries (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L]
    (g : (ι → ℤ) → L) (hg : Function.Injective g) (he : ∀ n, (g n).val = intPoint n) :
    ∃ r : ℝ, Summable fun n : ι → ℤ ↦ ‖intPoint n‖ ^ r := by
  let r := -(finrank ℤ L : ℝ) - 1
  refine ⟨r, ?_⟩
  have h := (ZLattice.summable_norm_rpow L r (sub_one_lt _)).comp_injective hg
  change Summable (fun n ↦ ‖(g n).val‖ ^ r) at h
  simpa only [he] using h

theorem int_pseries (ι : Type) [Fintype ι] :
    ∃ r : ℝ, Summable fun n : ι → ℤ ↦ ‖intPoint n‖ ^ r := by
  let L := Submodule.span ℤ (range (Pi.basisFun ℝ ι))
  let g : (ι → ℤ) → L := fun n ↦ ⟨intPoint n, by
    rw [Basis.mem_span_iff_repr_mem]
    exact fun i ↦ ⟨n i, by rw [Pi.basisFun_repr]; rfl⟩⟩
  have hg : Function.Injective g := fun _ _ he ↦
    int_closed.injective (congrArg (fun x : L ↦ x.val) he)
  exact lattice_pseries L g hg fun _ ↦ rfl

theorem int_gauss_sum {c : ℝ} (hc : 0 < c) :
    Summable fun n : ι → ℤ ↦ Real.exp (-c * ‖intPoint n‖ ^ 2) := by
  obtain ⟨r, hr⟩ := int_pseries ι
  have hh : (fun x : ℝ ↦ Real.exp (-x)) =o[atTop] fun x ↦ x ^ r := by
    simpa only [neg_one_mul] using isLittleO_exp_neg_mul_rpow_atTop zero_lt_one r
  have h := ((exp_neg_mul_sq_isLittleO_exp_neg hc).trans hh).bound zero_lt_one
  apply Summable.of_norm_bounded_eventually hr
  filter_upwards [int_norm_top.eventually h] with n hn
  simpa only [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r)] using hn

theorem int_gauss_majorant {c R : ℝ} (hc : 0 < c) :
    ∃ b : (ι → ℤ) → ℝ, Summable b ∧ ∀ n x, ‖x‖ ≤ R →
      Real.exp (-c * ‖intPoint n + x‖ ^ 2) ≤ b n := by
  refine ⟨_, (int_gauss_sum (ι := ι) (half_pos hc)).mul_left (Real.exp (c * R ^ 2)), ?_⟩
  intro n x hx
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 : ‖intPoint n‖ ≤ ‖intPoint n + x‖ + R := by
    linarith [norm_sub_le (intPoint n + x) x, show ‖intPoint n + x - x‖ = ‖intPoint n‖ by simp]
  have h2 : ‖intPoint n‖ ^ 2 ≤ 2 * (‖intPoint n + x‖ ^ 2 + R ^ 2) := by
    nlinarith [sq_nonneg (‖intPoint n + x‖ - R), norm_nonneg (intPoint n)]
  nlinarith [mul_le_mul_of_nonneg_left h2 hc.le]

def gauss (x : ι → ℝ) := Real.exp (-π * ∑ i, x i ^ 2)

theorem gauss_continuous : Continuous (gauss (ι := ι)) := by unfold gauss; fun_prop

theorem gauss_norm_bound (x : ι → ℝ) : gauss x ≤ Real.exp (-π * ‖x‖ ^ 2) := by
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr Real.pi_pos.le)
  have hn : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  rw [← Real.le_sqrt (norm_nonneg x) hn, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Real.le_sqrt (norm_nonneg _) hn, Real.norm_eq_abs, sq_abs]
  exact Finset.single_le_sum (f := fun j ↦ x j ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)

theorem gauss_decay (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, gauss (A x) ≤ Real.exp (-c * ‖x‖ ^ 2) := by
  let e := A.toContinuousLinearEquiv
  let C := ‖e.symm.toContinuousLinearMap‖ + 1
  have hc : 0 < C := by unfold C; positivity
  refine ⟨π / C ^ 2, by positivity, fun x ↦ (gauss_norm_bound (A x)).trans ?_⟩
  have h : ‖x‖ ≤ C * ‖A x‖ :=
    (e.antilipschitz.le_mul_norm (map_zero e) x).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  apply Real.exp_le_exp.mpr
  rw [neg_mul, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) Real.pi_pos.le
  nlinarith

theorem summable_gauss (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :
    Summable fun n ↦ gauss (A (intPoint n)) := by
  obtain ⟨c, hc, h⟩ := gauss_decay A
  exact (int_gauss_sum hc).of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) fun _ ↦ h _

theorem gauss_period_continuous (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :
    Continuous (periodSum (fun x ↦ (gauss (A x) : ℂ))) := by
  obtain ⟨c, hc, h⟩ := gauss_decay A
  rw [continuous_iff_continuousAt]
  intro y
  let R := ‖y‖ + 1
  obtain ⟨b, hb, hbound⟩ := int_gauss_majorant (ι := ι) (R := R) hc
  have hcont (n : ι → ℤ) :
      Continuous (fun x ↦ (gauss (A (intPoint n + x)) : ℂ)) :=
    Complex.continuous_ofReal.comp (gauss_continuous.comp
      (A.toContinuousLinearEquiv.continuous.comp (continuous_const.add continuous_id)))
  apply ContinuousOn.continuousAt (s := closedBall 0 R) _
    (closedBall_mem_nhds_of_mem (show y ∈ ball 0 R by simp [R]))
  refine continuousOn_tsum (fun n ↦ (hcont n).continuousOn) hb ?_
  intro n x hx
  rw [Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ gauss _ from Real.exp_nonneg _)]
  exact (h _).trans (hbound n x (mem_closedBall_zero_iff.mp hx))

end PrimeBoxes
end
end
end

section
section
open MeasureTheory Module Matrix UnitAddTorus
open scoped Classical Real

noncomputable section
namespace PrimeBoxes

variable {ι : Type} [Fintype ι]

def dualMap (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
  Matrix.toLinearEquiv (Pi.basisFun ℝ ι) (LinearMap.toMatrix' A.symm.toLinearMap)ᵀ
    (by rw [Matrix.det_transpose, LinearMap.det_toMatrix']; exact A.symm.isUnit_det')

theorem dual_dot (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (x y : ι → ℝ) :
    dualMap A y ⬝ᵥ A x = y ⬝ᵥ x := by
  rw [dualMap, Matrix.toLinearEquiv_apply, Matrix.toLin_eq_toLin', Matrix.toLin'_apply,
    Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, LinearMap.toMatrix'_mulVec]
  exact congrArg (dotProduct y) (A.symm_apply_apply x)

def wave (y x : ι → ℝ) := Complex.exp (((-2 * π * (y ⬝ᵥ x) : ℝ) : ℂ) * Complex.I)

theorem wave_torus (m : ι → ℤ) (x : ι → ℝ) :
    mFourier (-m) (modOne x) = wave (intPoint m) x := by
  simp only [mFourier, ContinuousMap.coe_mk, modOne, fourier_coe_apply, Pi.neg_apply,
    ← Complex.exp_sum, wave, dotProduct, intPoint]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

def gaussWave (t x : ℝ) :=
  Complex.exp (((-2 * π * x * t : ℝ) : ℂ) * Complex.I) *
    Complex.exp (-(π : ℂ) * 1 * (x : ℂ) ^ 2)

theorem gaussWave_integral (t : ℝ) :
    ∫ x, gaussWave t x = (Real.exp (-π * t ^ 2) : ℂ) := by
  have h := congrFun (fourier_gaussian_pi (b := 1) (by simp)) t
  rw [Real.fourier_real_eq_integral_exp_smul] at h
  simpa [gaussWave, smul_eq_mul, Complex.ofReal_exp] using h

theorem gauss_product (y x : ι → ℝ) :
    wave y x * (gauss x : ℂ) = ∏ i, gaussWave (y i) (x i) := by
  rw [wave, gauss, Complex.ofReal_exp]
  simp only [gaussWave, Finset.prod_mul_distrib, ← Complex.exp_sum, dotProduct]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  congr 2
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · simp

theorem gauss_transform (y : ι → ℝ) :
    ∫ x, wave y x * (gauss x : ℂ) = (gauss y : ℂ) := by
  simp_rw [gauss_product]
  rw [integral_fintype_prod_volume_eq_prod (fun i ↦ gaussWave (y i))]
  simp_rw [gaussWave_integral]
  rw [gauss, Finset.mul_sum, Real.exp_sum, Complex.ofReal_prod]

def jacInv (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) := |(LinearMap.det A.toLinearMap)⁻¹|

omit [Fintype ι] in
theorem jacInv_pos (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) : 0 < jacInv A :=
  abs_pos.mpr (inv_ne_zero A.isUnit_det'.ne_zero)

theorem integral_change (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (g : (ι → ℝ) → ℂ) :
    ∫ x, g (A x) = (jacInv A : ℂ) * ∫ y, g y := by
  have h : MeasurableEmbedding A.toLinearMap :=
    A.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  change ∫ x, g (A.toLinearMap x) = _
  rw [← h.integral_map, Measure.map_linearMap_addHaar_eq_smul_addHaar volume A.isUnit_det'.ne_zero,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), Complex.real_smul]
  rfl

theorem gauss_frequency (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : ι → ℤ) :
    freqIntegral (fun x ↦ (gauss (A x) : ℂ)) m =
      (jacInv A : ℂ) * gauss (dualMap A (intPoint m)) := by
  rw [freqIntegral, ← gauss_transform, ← integral_change]
  apply integral_congr_ae
  filter_upwards with x
  rw [wave_torus, wave, wave, dual_dot]

theorem gauss_integrable (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :
    Integrable (fun x ↦ (gauss (A x) : ℂ)) := by
  apply Integrable.of_integral_ne_zero
  have h := gauss_frequency A 0
  simp only [freqIntegral, neg_zero, mFourier_zero, ContinuousMap.one_apply, one_mul] at h
  rw [h]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (jacInv_pos A).ne')
    (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))

def thetaSum (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :=
  ∑' n, gauss (A (intPoint n))

theorem gaussian_poisson (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :
    thetaSum A = jacInv A * thetaSum (dualMap A) := by
  have hs : Summable (freqIntegral (fun x ↦ (gauss (A x) : ℂ))) := by
    rw [funext (gauss_frequency A)]
    exact (Complex.summable_ofReal.mpr (summable_gauss (dualMap A))).mul_left _
  apply Complex.ofReal_injective
  rw [thetaSum, Complex.ofReal_tsum, multi_poisson (gauss_integrable A)
    (gauss_period_continuous A) hs, funext (gauss_frequency A), tsum_mul_left,
    Complex.ofReal_mul, thetaSum, Complex.ofReal_tsum]

end PrimeBoxes
end
end

section
open Set Metric MeasureTheory Module Filter Topology
open scoped Classical Real
noncomputable section
namespace PrimeBoxes

abbrev BasisMap (ι : Type) := (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)

variable {ι : Type} [Fintype ι]

def scaleMap (A : BasisMap ι) {t : ℝ} (ht : 0 < t) : BasisMap ι :=
  A.trans (LinearEquiv.smulOfNeZero ℝ _ t ht.ne')

omit [Fintype ι] in
theorem scale_apply (A : BasisMap ι) {t : ℝ} (ht : 0 < t) (x : ι → ℝ) :
    scaleMap A ht x = t • A x := rfl

theorem scale_dual (A : BasisMap ι) {t : ℝ} (ht : 0 < t) (y : ι → ℝ) :
    dualMap (scaleMap A ht) y = t⁻¹ • dualMap A y := by
  apply dotProduct_eq_iff.mp
  intro z
  obtain ⟨x, rfl⟩ := (scaleMap A ht).surjective z
  rw [dual_dot, scale_apply, smul_dotProduct, dotProduct_smul, dual_dot, inv_smul_smul₀ ht.ne']

theorem scale_jac (A : BasisMap ι) {t : ℝ} (ht : 0 < t) :
    jacInv (scaleMap A ht) = (t ^ Fintype.card ι)⁻¹ * jacInv A := by
  have h : (scaleMap A ht).toLinearMap = t • A.toLinearMap := rfl
  rw [jacInv, h, LinearMap.det_smul, finrank_fintype_fun_eq_card, mul_inv, abs_mul,
    abs_of_pos (by positivity), jacInv]

def latticeTheta (A : BasisMap ι) (t : ℝ) : ℝ :=
  ∑' n, gauss (t • A (intPoint n))

theorem lattice_transform (A : BasisMap ι) {t : ℝ} (ht : 0 < t) :
    latticeTheta A t⁻¹ = t ^ Fintype.card ι * jacInv A * latticeTheta (dualMap A) t := by
  have h := gaussian_poisson (scaleMap A (inv_pos.mpr ht))
  rw [scale_jac, inv_pow, inv_inv, thetaSum, thetaSum] at h
  simpa only [scale_apply, scale_dual, inv_inv, latticeTheta] using h

theorem lattice_without_zero (A : BasisMap ι) {t : ℝ} (ht : 0 < t) :
    latticeTheta A t - 1 =
      ∑' n : {n : ι → ℤ // n ≠ 0}, gauss (t • A (intPoint n.val)) := by
  let f := fun n ↦ gauss (t • A (intPoint n))
  have hf : Summable f := summable_gauss (scaleMap A ht)
  have he := hf.tsum_subtype_add_tsum_subtype_compl ({0} : Set (ι → ℤ))
  have h0 : ∑' n : ↥({0} : Set (ι → ℤ)), f n.val = 1 := by
    rw [tsum_eq_single (⟨0, rfl⟩ : ↥({0} : Set (ι → ℤ)))]
    · change gauss (t • A (intPoint 0)) = 1
      rw [show intPoint (0 : ι → ℤ) = 0 by ext; simp [intPoint], map_zero, smul_zero]
      simp [gauss]
    exact fun n hn ↦ (hn (Subtype.ext n.property)).elim
  rw [h0] at he
  exact sub_eq_iff_eq_add'.mpr he.symm

theorem int_one_lower {n : ι → ℤ} (hn : n ≠ 0) : 1 ≤ ‖intPoint n‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  apply le_trans _ (norm_le_pi_norm (intPoint n) i)
  rw [intPoint, Real.norm_eq_abs]
  have h : (1 : ℤ) ≤ |n i| := Int.one_le_abs hi
  exact_mod_cast h

variable {Y : Type} [TopologicalSpace Y]

def Varies (A : Y → BasisMap ι) : Prop :=
  Continuous fun p : Y × (ι → ℝ) ↦ A p.1 p.2

theorem varies_dual {A : Y → BasisMap ι} (h : Varies (fun y ↦ (A y).symm)) :
    Varies (fun y ↦ dualMap (A y)) := by
  rw [Varies, continuous_pi_iff]
  intro i
  simp only [dualMap, Matrix.toLinearEquiv_apply, Matrix.toLin_eq_toLin', Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, LinearMap.toMatrix'_apply, LinearEquiv.coe_coe]
  apply continuous_finsetSum
  intro j _
  have hc : Continuous (fun p : Y × (ι → ℝ) ↦ (A p.1).symm (Pi.single i (1 : ℝ))) :=
    (show Continuous (fun q : Y × (ι → ℝ) ↦ (A q.1).symm q.2) from h).comp
      (continuous_fst.prodMk continuous_const)
  exact ((continuous_apply j).comp hc).mul (by fun_prop)

variable [Nonempty ι] [CompactSpace Y] [Nonempty Y]

theorem uniform_lower {A : Y → BasisMap ι} (ha : Varies A) :
    ∃ c : ℝ, 0 < c ∧ ∀ y x, c * ‖x‖ ≤ ‖A y x‖ := by
  have hs := isCompact_univ (X := Y) |>.prod (isCompact_sphere (0 : ι → ℝ) 1)
  have hn := Set.univ_nonempty (α := Y) |>.prod
    ((NormedSpace.sphere_nonempty (x := (0 : ι → ℝ))).mpr zero_le_one)
  obtain ⟨⟨y, v⟩, hv, hmin⟩ := hs.exists_isMinOn hn
    (show Continuous (fun p : Y × (ι → ℝ) ↦ A p.1 p.2) from ha).norm.continuousOn
  have hv' : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv.2
  refine ⟨‖A y v‖, norm_pos_iff.mpr ((map_ne_zero_iff _ (A y).injective).mpr ?_), fun z x ↦ ?_⟩
  · intro he
    simp [he] at hv'
  by_cases hx : x = 0
  · simp [hx]
  have hp := norm_pos_iff.mpr hx
  have he : ‖A y v‖ ≤ ‖A z (‖x‖⁻¹ • x)‖ :=
    hmin (show (z, ‖x‖⁻¹ • x) ∈ univ ×ˢ sphere (0 : ι → ℝ) 1 from
      ⟨mem_univ _, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ hp.ne'])⟩)
  rwa [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← div_eq_inv_mul,
    le_div_iff₀ hp] at he

theorem uniform_gauss {A : Y → BasisMap ι} (ha : Varies A) :
    ∃ b : ℝ, 0 < b ∧ ∀ y x (t : ℝ), 0 ≤ t →
      gauss (t • A y x) ≤ Real.exp (-b * (t * ‖x‖) ^ 2) := by
  obtain ⟨c, hc, he⟩ := uniform_lower ha
  refine ⟨π * c ^ 2, by positivity, fun y x t ht ↦ (gauss_norm_bound _).trans ?_⟩
  rw [norm_smul, Real.norm_of_nonneg ht, Real.exp_le_exp]
  have hh := mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (he y x) ht) 2) (neg_nonpos.mpr Real.pi_pos.le)
  exact hh.trans_eq (by ring)

end PrimeBoxes
end
end
end

section
section
open Set Metric MeasureTheory Module Filter Topology Asymptotics
open scoped Classical Real
noncomputable section
namespace PrimeBoxes

variable {ι Y : Type} [Fintype ι] [Nonempty ι] [TopologicalSpace Y]
  [CompactSpace Y] [Nonempty Y] {A : Y → BasisMap ι}

theorem theta_continuous (ha : Varies A) :
    Continuous fun p : Ioi (0 : ℝ) × Y ↦ latticeTheta (A p.2) p.1.val := by
  obtain ⟨b, hb, he⟩ := uniform_gauss ha
  rw [continuous_iff_continuousAt]
  intro p
  let r := p.1.val / 2
  have hr : 0 < r := half_pos p.1.property
  have hc : Continuous (fun q : Ioi (0 : ℝ) × Y ↦ q.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hA : Continuous (fun p : Y × (ι → ℝ) ↦ A p.1 p.2) := ha
  have hc' (n : ι → ℤ) : Continuous (fun q : Ioi (0 : ℝ) × Y ↦
      gauss (q.1.val • A q.2 (intPoint n))) :=
    gauss_continuous.comp (hc.smul (hA.comp (continuous_snd.prodMk continuous_const)))
  apply ContinuousOn.continuousAt (s := {q : Ioi (0 : ℝ) × Y | r < q.1.val}) _
    ((isOpen_lt continuous_const hc).mem_nhds (half_lt_self (show 0 < p.1.val from p.1.property)))
  refine continuousOn_tsum (fun n ↦ (hc' n).continuousOn)
    (int_gauss_sum (c := b * r ^ 2) (by positivity)) ?_
  intro n q hq
  rw [Real.norm_of_nonneg (show 0 ≤ gauss _ from Real.exp_nonneg _)]
  refine (he _ _ _ (show 0 ≤ q.1.val from (show r < q.1.val from hq).le.trans' hr.le)).trans ?_
  rw [Real.exp_le_exp, mul_pow, neg_mul, neg_mul, neg_le_neg_iff, ← mul_assoc]
  have : r ≤ q.1.val := (show r < q.1.val from hq).le
  gcongr

theorem theta_tail (ha : Varies A) :
    ∃ b C : ℝ, 0 < b ∧ 0 ≤ C ∧ ∀ y (t : ℝ), 1 ≤ t →
      |latticeTheta (A y) t - 1| ≤ C * Real.exp (-b * t ^ 2) := by
  obtain ⟨b, hb, he⟩ := uniform_gauss ha
  let S := {n : ι → ℤ // n ≠ 0}
  let g := fun n : S ↦ Real.exp (-(b / 2) * ‖intPoint n.val‖ ^ 2)
  have hg : Summable g := (int_gauss_sum (half_pos hb)).subtype _
  refine ⟨b / 2, ∑' n, g n, half_pos hb, tsum_nonneg fun _ ↦ Real.exp_nonneg _,
    fun y t ht ↦ ?_⟩
  have ht' := zero_lt_one.trans_le ht
  rw [lattice_without_zero _ ht', abs_of_nonneg (by exact tsum_nonneg fun _ ↦ Real.exp_nonneg _),
    ← tsum_mul_right]
  have hs := (summable_gauss (scaleMap (A y) ht')).subtype (fun n ↦ n ≠ 0)
  apply Summable.tsum_le_tsum _ hs (hg.mul_right _)
  intro n
  refine (he y (intPoint n.val) t ht'.le).trans ?_
  unfold g
  rw [← Real.exp_add, Real.exp_le_exp, mul_pow]
  have hn := int_one_lower n.property
  have h1 := one_le_pow₀ ht (n := 2)
  have h2 := one_le_pow₀ hn (n := 2)
  have h3 : ‖intPoint n.val‖ ^ 2 + t ^ 2 ≤ 2 * (t ^ 2 * ‖intPoint n.val‖ ^ 2) := by
    nlinarith
  linarith [mul_le_mul_of_nonneg_left h3 hb.le]

variable [MeasurableSpace Y] [OpensMeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]

def rootScale (ι : Type) [Fintype ι] (u : ℝ) := u ^ (Fintype.card ι : ℝ)⁻¹

def avgTheta (A : Y → BasisMap ι) (u : ℝ) :=
  ∫ y, (latticeTheta (A y) (rootScale ι u) : ℂ) ∂μ

omit [MeasurableSpace Y] [OpensMeasurableSpace Y] in
theorem theta_joint (ha : Varies A) :
    Continuous fun q : Ioi (0 : ℝ) × Y ↦
      (latticeTheta (A q.2) (rootScale ι q.1.val) : ℂ) := by
  have hr : Continuous (fun u : Ioi (0 : ℝ) ↦ (⟨rootScale ι u.val,
      Real.rpow_pos_of_pos u.property _⟩ : Ioi (0 : ℝ))) :=
    ((Real.continuous_rpow_const (by positivity : 0 ≤ (Fintype.card ι : ℝ)⁻¹)).comp
      continuous_subtype_val).subtype_mk _
  have hh := (theta_continuous ha).comp ((hr.comp (continuous_fst (Y := Y))).prodMk continuous_snd)
  exact Complex.continuous_ofReal.comp hh

theorem avg_continuous (ha : Varies A) : ContinuousOn (avgTheta μ A) (Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let : LocallyCompactSpace (Ioi (0 : ℝ)) := isOpen_Ioi.locallyCompactSpace
  have h := continuous_parametric_integral_of_continuous (μ := μ)
    (f := fun (x : Ioi (0 : ℝ)) y ↦ (latticeTheta (A y) (rootScale ι x.val) : ℂ))
    (theta_joint ha) (isCompact_univ (X := Y))
  simp only [setIntegral_univ] at h
  exact h

theorem theta_integrable (ha : Varies A) {u : ℝ} (hu : 0 < u) :
    Integrable (fun y ↦ (latticeTheta (A y) (rootScale ι u) : ℂ)) μ := by
  let p : Ioi (0 : ℝ) := ⟨u, hu⟩
  have hc : Continuous (fun y : Y ↦ (p, y)) := continuous_const.prodMk continuous_id
  have hi := (theta_joint ha).comp hc
  exact hi.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem avg_theta_bound (ha : Varies A) :
    ∃ b C : ℝ, 0 < b ∧ 0 ≤ C ∧ ∀ u : ℝ, 1 ≤ u →
      ‖avgTheta μ A u - (μ.real univ : ℂ)‖ ≤ C * Real.exp (-b * rootScale ι u ^ 2) := by
  obtain ⟨b, C, hb, hc, he⟩ := theta_tail ha
  refine ⟨b, C * μ.real univ, hb, by positivity, fun u hu ↦ ?_⟩
  have ht : 1 ≤ rootScale ι u := Real.one_le_rpow hu (by positivity)
  have hi := theta_integrable μ ha (zero_lt_one.trans_le hu)
  rw [avgTheta, show (μ.real univ : ℂ) = ∫ _ : Y, (1 : ℂ) ∂μ by simp [integral_const],
    ← integral_sub hi (integrable_const _), mul_right_comm]
  apply norm_integral_le_of_norm_le_const
  filter_upwards with y
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact he y _ ht

theorem avg_rapid (ha : Varies A) (r : ℝ) :
    (fun u ↦ avgTheta μ A u - (μ.real univ : ℂ)) =O[atTop] (fun u : ℝ ↦ u ^ r) := by
  obtain ⟨b, C, hb, hc, he⟩ := avg_theta_bound μ ha
  let d := (Fintype.card ι : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hh : (fun x : ℝ ↦ Real.exp (-x)) =o[atTop] fun x ↦ x ^ (d * r) := by
    simpa only [neg_one_mul] using isLittleO_exp_neg_mul_rpow_atTop zero_lt_one (d * r)
  have H := ((exp_neg_mul_sq_isLittleO_exp_neg hb).trans hh).bound zero_lt_one
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (inv_pos.mpr hd)).eventually H] with u hu h
  have hu' := zero_lt_one.trans_le hu
  refine (he u hu).trans (mul_le_mul_of_nonneg_left ?_ hc)
  change ‖Real.exp (-b * (u ^ d⁻¹) ^ 2)‖ ≤ 1 * ‖(u ^ d⁻¹) ^ (d * r)‖ at h
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, ← Real.rpow_mul hu'.le,
    inv_mul_cancel_left₀ hd.ne'] at h
  exact h

end PrimeBoxes
end
end

section
open Set Metric MeasureTheory Module Filter Topology Asymptotics NumberField
open scoped Classical Real nonZeroDivisors
noncomputable section
namespace PrimeBoxes

variable {ι Y : Type} [Fintype ι] [Nonempty ι] [TopologicalSpace Y]
  [CompactSpace Y] [Nonempty Y] {A : Y → BasisMap ι}
  [MeasurableSpace Y] [OpensMeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]

omit [Nonempty ι] in
theorem root_inv {u : ℝ} (hu : 0 < u) :
    rootScale ι (1 / u) = (rootScale ι u)⁻¹ := by
  rw [rootScale, rootScale, one_div, Real.inv_rpow hu.le]

theorem root_pow {u : ℝ} (hu : 0 < u) : rootScale ι u ^ Fintype.card ι = u :=
  Real.rpow_inv_natCast_pow hu.le Fintype.card_pos.ne'

omit [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y] [OpensMeasurableSpace Y] [IsFiniteMeasure μ] in
theorem avg_transform {D : ℝ} (hd : ∀ y, jacInv (A y) = D) {u : ℝ} (hu : 0 < u) :
    avgTheta μ A (1 / u) = ((D : ℂ) * u) * avgTheta μ (fun y ↦ dualMap (A y)) u := by
  have ht : 0 < rootScale ι u := Real.rpow_pos_of_pos hu _
  rw [avgTheta, avgTheta, ← integral_const_mul, root_inv hu]
  apply integral_congr_ae
  filter_upwards with y
  rw [lattice_transform _ ht, root_pow hu, hd, mul_comm u D]
  push_cast
  rfl

def thetaPair (ha : Varies A) (hi : Varies fun y ↦ (A y).symm)
    {D : ℝ} (hd : ∀ y, jacInv (A y) = D) : WeakFEPair ℂ where
  f := avgTheta μ A
  g := avgTheta μ (fun y ↦ dualMap (A y))
  k := 1
  ε := D
  f₀ := μ.real univ
  g₀ := μ.real univ
  hf_int := (avg_continuous μ ha).locallyIntegrableOn measurableSet_Ioi
  hg_int := (avg_continuous μ (varies_dual hi)).locallyIntegrableOn measurableSet_Ioi
  hk := zero_lt_one
  hε := by
    obtain ⟨y⟩ := ‹Nonempty Y›
    exact Complex.ofReal_ne_zero.mpr ((hd y) ▸ (jacInv_pos (A y)).ne')
  h_feq := fun u hu ↦ by rw [Real.rpow_one, smul_eq_mul]; exact avg_transform μ hd hu
  hf_top := avg_rapid μ ha
  hg_top := avg_rapid μ (varies_dual hi)

theorem avg_sub_constant (ha : Varies A) {u : ℝ} (hu : 0 < u) :
    avgTheta μ A u - (μ.real univ : ℂ) =
    ∫ y, ∑' n : {n : ι → ℤ // n ≠ 0},
      (gauss (rootScale ι u • A y (intPoint n.val)) : ℂ) ∂μ := by
  have ht : 0 < rootScale ι u := Real.rpow_pos_of_pos hu _
  have hi := theta_integrable μ ha hu
  rw [avgTheta, show (μ.real univ : ℂ) = ∫ _ : Y, (1 : ℂ) ∂μ by simp [integral_const],
    ← integral_sub hi (integrable_const _)]
  apply integral_congr_ae
  filter_upwards with y
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, lattice_without_zero _ ht,
    Complex.ofReal_tsum]

end PrimeBoxes
end
end
end

section
section
open NumberField NumberField.Units NumberField.InfinitePlace Module Ideal
open scoped Classical nonZeroDivisors

noncomputable section
namespace PrimeBoxes

variable {K : Type} [Field K] [NumberField K]

abbrev Factors (J : NI K) := IdealsIn (ClassGroup.mk0 J)⁻¹

def repGen {J : NI K} (P : Factors J) : 𝓞 K :=
  (ClassGroup.mk0_eq_mk0_inv_iff.mp P.property).choose

theorem repGen_ne {J : NI K} (P : Factors J) : repGen P ≠ 0 :=
  (ClassGroup.mk0_eq_mk0_inv_iff.mp P.property).choose_spec.1

theorem repGen_span {J : NI K} (P : Factors J) :
    Ideal.span {repGen P} = J.val * P.val.val := by
  rw [mul_comm]
  exact (ClassGroup.mk0_eq_mk0_inv_iff.mp P.property).choose_spec.2.symm

theorem repGen_norm {J : NI K} (P : Factors J) :
    ∏ w : InfinitePlace K, w (repGen P : K) ^ w.mult = N J * N P.val := by
  rw [prod_eq_abs_norm, ← mixedEmbedding.norm_eq_norm]
  change mixedEmbedding.norm (emb (repGen P)) = _
  rw [emb_norm, repGen_span, map_mul, Nat.cast_mul]
  rfl

def unitMultiple {J : NI K} (P : Factors J) (u : (𝓞 K)ˣ) : J.val :=
  ⟨repGen P * u.val, by
    rw [← Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_mul_right_unit u.isUnit,
      repGen_span]
    exact Ideal.mul_le_left⟩

theorem unitMultiple_ne {J : NI K} (P : Factors J) (u : (𝓞 K)ˣ) :
    unitMultiple P u ≠ 0 :=
  fun he ↦ mul_ne_zero (repGen_ne P) u.ne_zero (congrArg Subtype.val he)

def generatorEquiv (J : NI K) :
    Factors J × (𝓞 K)ˣ ≃ {a : J.val // a ≠ 0} :=
  Equiv.ofBijective (fun p ↦ ⟨unitMultiple p.1 p.2, unitMultiple_ne _ _⟩) (by
    constructor
    · rintro ⟨P, u⟩ ⟨Q, v⟩ h
      have he : repGen P * u.val = repGen Q * v.val :=
        congrArg (fun a : {a : J.val // a ≠ 0} ↦ a.val.val) h
      have hs := congrArg (fun x ↦ Ideal.span ({x} : Set (𝓞 K))) he
      rw [Ideal.span_singleton_mul_right_unit u.isUnit,
        Ideal.span_singleton_mul_right_unit v.isUnit, repGen_span, repGen_span] at hs
      have hp : P = Q := Subtype.ext (mul_left_cancel (show J * P.val = J * Q.val from
        Subtype.ext hs))
      subst Q
      exact Prod.ext rfl (Units.ext (mul_left_cancel₀ (repGen_ne P) he))
    · rintro ⟨a, ha⟩
      have hn : a.val ≠ 0 := fun h ↦ ha (Subtype.ext h)
      let B : NI K := ⟨Ideal.span {a.val}, mem_nonZeroDivisors_of_ne_zero
        (mt Ideal.span_singleton_eq_bot.mp hn)⟩
      have hd : J ∣ B := nonZeroDivisors_dvd_iff_dvd_coe.mpr
        (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr a.property))
      obtain ⟨P, hp⟩ := hd
      have hP : ClassGroup.mk0 P = (ClassGroup.mk0 J)⁻¹ :=
        ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨a.val, hn, (mul_comm _ _).trans
          (congrArg Subtype.val hp.symm)⟩
      let Q : Factors J := ⟨P, hP⟩
      have he : Ideal.span {repGen Q} = Ideal.span {a.val} :=
        (repGen_span Q).trans (congrArg Subtype.val hp.symm)
      obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp he
      exact ⟨(Q, u), Subtype.ext (Subtype.ext hu)⟩)

abbrev Exponents (K : Type) [Field K] [NumberField K] := Fin (NumberField.Units.rank K) → ℤ

def unitFactors (K : Type) [Field K] [NumberField K] :
    torsion K × Exponents K ≃ (𝓞 K)ˣ :=
  Equiv.ofBijective (fun p ↦ p.1.val * ∏ i, fundSystem K i ^ p.2 i) (by
    constructor
    · intro p q h
      exact (exist_unique_eq_mul_prod K _).unique (y₁ := p) (y₂ := q) rfl h
    intro u
    obtain ⟨p, hp, _⟩ := exist_unique_eq_mul_prod K u
    exact ⟨p, hp.symm⟩)

def orbitEquiv (J : NI K) :
    Factors J × torsion K × Exponents K ≃ {a : J.val // a ≠ 0} :=
  (Equiv.prodCongr (Equiv.refl _) (unitFactors K)).trans (generatorEquiv J)

omit [NumberField K] in
theorem unit_power (w : InfinitePlace K) (u : (𝓞 K)ˣ) (n : ℤ) :
    w ((u ^ n : (𝓞 K)ˣ) : K) = w (u : K) ^ n := by
  let f : (𝓞 K)ˣ →* K := (algebraMap (𝓞 K) K).toMonoidHom.comp (Units.coeHom _)
  change w (f (u ^ n)) = w (f u) ^ n
  cases n with
  | ofNat n => simp
  | negSucc n =>
    have h : f u⁻¹ = (f u)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← map_mul]; simp)
    rw [zpow_negSucc, ← inv_pow, map_pow, h, map_pow, map_inv₀, zpow_negSucc, inv_pow]

theorem orbit_radius (J : NI K) (P : Factors J) (z : torsion K) (k : Exponents K)
    (w : InfinitePlace K) :
    w (((orbitEquiv J (P, z, k)).val.val : 𝓞 K) : K) =
      w (repGen P : K) * ∏ i, w (fundSystem K i : K) ^ k i := by
  change w ((algebraMap (𝓞 K) K) (repGen P * (z.val * ∏ i, fundSystem K i ^ k i :
    (𝓞 K)ˣ).val)) = _
  rw [map_mul, map_mul, Units.val_mul, map_mul, map_mul, (mem_torsion K).mp z.property, one_mul,
    Units.coe_prod, map_prod, map_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ unit_power w _ _

end PrimeBoxes
end
end

section
open NumberField NumberField.Units NumberField.InfinitePlace
  NumberField.mixedEmbedding Module Ideal
open scoped Classical nonZeroDivisors

noncomputable section
namespace PrimeBoxes

variable (K : Type) [Field K] [NumberField K]

abbrev ArchIndex := {w : InfinitePlace K // IsReal w} ⊕
  {w : InfinitePlace K // IsComplex w} ⊕ {w : InfinitePlace K // IsComplex w}

theorem arch_card : Fintype.card (ArchIndex K) = Module.finrank ℚ K := by
  rw [Fintype.card_sum, Fintype.card_sum, ← card_add_two_mul_card_eq_rank, two_mul]

theorem arch_nonempty : Nonempty (ArchIndex K) :=
  Fintype.card_pos_iff.mp ((arch_card K).symm ▸ Module.finrank_pos (R := ℚ) (M := K))

def flatten : mixedSpace K →ₗ[ℝ] (ArchIndex K → ℝ) where
  toFun x := Sum.elim x.1 (Sum.elim (fun w ↦ (x.2 w).re) (fun w ↦ (x.2 w).im))
  map_add' x y := by funext i; rcases i with i | (i | i) <;> rfl
  map_smul' t x := by funext i; rcases i with i | (i | i) <;> simp

omit [NumberField K] in
theorem flatten_injective : Function.Injective (flatten K) := by
  intro x y h
  apply Prod.ext
  · exact funext fun w ↦ congrFun h (.inl w)
  exact funext fun w ↦ Complex.ext (congrFun h (.inr (.inl w))) (congrFun h (.inr (.inr w)))

def flatEquiv : mixedSpace K ≃ₗ[ℝ] (ArchIndex K → ℝ) :=
  (flatten K).linearEquivOfInjective (flatten_injective K) (by
    rw [mixedEmbedding.finrank, finrank_fintype_fun_eq_card, arch_card])

variable {K}

def stretch (r : realSpace K) : ArchIndex K → ℝ :=
  Sum.elim (fun w ↦ r w) (Sum.elim (fun w ↦ r w) (fun w ↦ r w))

theorem stretch_prod (r : realSpace K) :
    ∏ i, stretch r i = ∏ w, r w ^ w.mult := by
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, prod_eq_prod_mul_prod]
  simp only [stretch, Sum.elim_inl, Sum.elim_inr, mult_isReal, mult_isComplex,
    pow_one, sq, Finset.prod_mul_distrib]

theorem stretch_energy (r : realSpace K) (x : K) :
    ∑ i, (stretch r i * flatEquiv K (mixedEmbedding K x) i) ^ 2 =
      ∑ w, (r w * w x) ^ 2 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, sum_eq_sum_add_sum, ← Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro w _
    change (r w * embedding_of_isReal w.property x) ^ 2 = _
    rw [← norm_embedding_of_isReal w.property, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
  · apply Finset.sum_congr rfl
    intro w _
    change (r w * (w.val.embedding x).re) ^ 2 + (r w * (w.val.embedding x).im) ^ 2 = _
    rw [← norm_embedding_eq, mul_pow, mul_pow, mul_pow, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    ring

omit [NumberField K] in
theorem stretch_pos {r : realSpace K} (hr : ∀ w, 0 < r w) (i : ArchIndex K) :
    0 < stretch r i := by
  rcases i with w | (w | w) <;> exact hr _

def archBasis (J : NI K) : Basis (ArchIndex K) ℤ J.val :=
  Free.chooseBasis ℤ J.val |>.reindex (Fintype.equivOfCardEq (by
    have h : finrank ℤ J.val = finrank ℤ (𝓞 K) :=
      Ideal.finrank_eq_finrank (Free.chooseBasis ℤ (𝓞 K)) J.val (nonZeroDivisors.coe_ne_zero J)
    rw [← finrank_eq_card_basis (Free.chooseBasis ℤ J.val), arch_card, h, RingOfIntegers.rank]))

def idealMap (J : NI K) : BasisMap (ArchIndex K) :=
  (((archBasis J).map (latticeEquiv J)).ofZLatticeBasis ℝ
    (idealLattice K (FractionalIdeal.mk0 K J))).equivFun.symm.trans (flatEquiv K)

theorem idealMap_int (J : NI K) (n : ArchIndex K → ℤ) :
    idealMap J (intPoint n) =
      flatEquiv K (mixedEmbedding K (((archBasis J).equivFun.symm n).val : K)) := by
  let b := (archBasis J).map (latticeEquiv J)
  let e := (b.ofZLatticeBasis ℝ (idealLattice K (FractionalIdeal.mk0 K J))).equivFun
  let a := (archBasis J).equivFun.symm n
  change flatEquiv K (e.symm (intPoint n)) = flatEquiv K (latticeEquiv J a).val
  apply congrArg
  apply e.symm_apply_eq.mpr
  funext i
  rw [Basis.equivFun_apply, Basis.ofZLatticeBasis_repr_apply]
  change (n i : ℝ) = (((archBasis J).equivFun ((latticeEquiv J).symm (latticeEquiv J a)) i : ℤ) : ℝ)
  rw [LinearEquiv.symm_apply_apply, show (archBasis J).equivFun a = n from
    (archBasis J).equivFun.apply_symm_apply n]

def diagMap {ι : Type} (r : ι → ℝ) (hr : ∀ i, 0 < r i) : BasisMap ι where
  toFun x i := r i * x i
  invFun y i := (r i)⁻¹ * y i
  left_inv x := funext fun i ↦ inv_mul_cancel_left₀ (hr i).ne' (x i)
  right_inv y := funext fun i ↦ mul_inv_cancel_left₀ (hr i).ne' (y i)
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ mul_left_comm _ _ _

theorem diag_det {ι : Type} [Fintype ι] (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    LinearMap.det (diagMap r hr).toLinearMap = ∏ i, r i := by
  have h : LinearMap.toMatrix' (diagMap r hr).toLinearMap = Matrix.diagonal r := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    change r i * (Pi.single j 1 : ι → ℝ) i = _
    by_cases he : i = j <;> simp [he]
  rw [← LinearMap.det_toMatrix', h, Matrix.det_diagonal]

end PrimeBoxes
end
end
end

section
section
open NumberField NumberField.Units NumberField.InfinitePlace NumberField.mixedEmbedding
  NumberField.mixedEmbedding.fundamentalCone NumberField.Units.dirichletUnitTheorem
  Module MeasureTheory Set
open scoped Classical Real nonZeroDivisors

noncomputable section
namespace PrimeBoxes

variable (K : Type) [Field K] [NumberField K]

abbrev UIndex := Fin (NumberField.Units.rank K)
abbrev UCoord := UIndex K → ℝ
abbrev UBox := ↥(Icc (0 : UCoord K) 1)

variable {K}

def shape (y : UCoord K) (w : InfinitePlace K) :=
  ∏ i, w (fundSystem K i : K) ^ y i

theorem shape_pos (y : UCoord K) (w : InfinitePlace K) : 0 < shape y w :=
  Finset.prod_pos fun _ _ ↦ Real.rpow_pos_of_pos (pos_at_place _ _) _

theorem shape_continuous (w : InfinitePlace K) :
    Continuous fun y : UCoord K ↦ shape y w := by
  unfold shape
  exact continuous_finsetProd _ fun i _ ↦ continuous_const.rpow (continuous_apply i)
    (fun _ ↦ Or.inl (pos_at_place _ _).ne')

theorem shape_prod (y : UCoord K) : ∏ w, shape y w ^ w.mult = 1 := by
  simp only [shape, ← Finset.prod_pow]
  rw [Finset.prod_comm]
  simp_rw [Real.rpow_pow_comm (apply_nonneg _ _), Real.finsetProd_rpow _ _
    (fun _ _ ↦ pow_nonneg (apply_nonneg _ _) _), prod_eq_abs_norm, Units.norm,
    Rat.cast_one, Real.one_rpow, Finset.prod_const_one]

theorem shape_shift (y : UCoord K) (k : Exponents K) (w : InfinitePlace K) :
    shape (intPoint k + y) w = (∏ i, w (fundSystem K i : K) ^ k i) * shape y w := by
  simp only [shape, intPoint, Pi.add_apply, Real.rpow_add (pos_at_place _ _),
    Real.rpow_intCast, Finset.prod_mul_distrib]

def archMap (J : NI K) (y : UBox K) : BasisMap (ArchIndex K) :=
  (idealMap J).trans (diagMap (stretch (shape y.val)) (stretch_pos (shape_pos _)))

theorem varies_shape (i : ArchIndex K) :
    Continuous fun y : UBox K ↦ stretch (shape y.val) i := by
  rcases i with w | (w | w) <;> exact (shape_continuous w.val).comp continuous_subtype_val

theorem varies_archMap (J : NI K) : Varies (archMap J) := by
  rw [Varies, continuous_pi_iff]
  intro i
  have hc : Continuous (fun x ↦ idealMap J x i) :=
    (continuous_apply i).comp (idealMap J).toContinuousLinearEquiv.continuous
  exact ((varies_shape i).comp continuous_fst).mul (hc.comp continuous_snd)

theorem varies_inverse (J : NI K) : Varies fun y ↦ (archMap J y).symm := by
  have hc : Continuous fun p : UBox K × (ArchIndex K → ℝ) ↦
      fun i ↦ (stretch (shape p.1.val) i)⁻¹ * p.2 i := by
    rw [continuous_pi_iff]
    intro i
    exact (((varies_shape i).comp continuous_fst).inv₀
      (fun _ ↦ (stretch_pos (shape_pos _) i).ne')).mul (by fun_prop)
  exact (idealMap J).symm.toContinuousLinearEquiv.continuous.comp hc

theorem arch_jac (J : NI K) (y : UBox K) : jacInv (archMap J y) = jacInv (idealMap J) := by
  have he : (archMap J y).toLinearMap =
      (diagMap (stretch (shape y.val)) (stretch_pos (shape_pos _))).toLinearMap.comp
        (idealMap J).toLinearMap := rfl
  rw [jacInv, he, LinearMap.det_comp, diag_det, stretch_prod, shape_prod, one_mul, jacInv]

def orbitIndex (J : NI K) :
    Factors J × torsion K × Exponents K ≃ {n : ArchIndex K → ℤ // n ≠ 0} :=
  (orbitEquiv J).trans ((archBasis J).equivFun.toEquiv.subtypeEquiv
    (fun _ ↦ (map_ne_zero_iff _ (archBasis J).equivFun.injective).symm))

def archKernel {J : NI K} (P : Factors J) (u : ℝ) (y : UCoord K) :=
  Real.exp (-π * ∑ w : InfinitePlace K,
    (rootScale (ArchIndex K) u * shape y w * w (repGen P : K)) ^ 2)

theorem orbit_gauss {J : NI K} (P : Factors J) (z : torsion K) (k : Exponents K)
    (y : UBox K) (u : ℝ) :
    gauss (rootScale (ArchIndex K) u • archMap J y (intPoint (orbitIndex J (P,z,k)).val)) =
      archKernel P u (intPoint k + y.val) := by
  let a := (orbitEquiv J (P,z,k)).val
  let t := rootScale (ArchIndex K) u
  let r : realSpace K := t • shape y.val
  have he : t • archMap J y (intPoint (orbitIndex J (P,z,k)).val) =
      fun i ↦ stretch r i * flatEquiv K (mixedEmbedding K (a.val : K)) i := by
    funext i
    change t * (stretch (shape y.val) i *
      idealMap J (intPoint ((archBasis J).equivFun a)) i) = _
    rw [idealMap_int, LinearEquiv.symm_apply_apply, ← mul_assoc]
    rcases i with w | (w | w) <;> rfl
  rw [gauss, he, stretch_energy, archKernel]
  congr 2
  apply Finset.sum_congr rfl
  intro w _
  change (t * shape y.val w * w ((orbitEquiv J (P,z,k)).val.val : K)) ^ 2 = _
  rw [orbit_radius, shape_shift]
  unfold t
  ring

end PrimeBoxes
end
end

section
open Set MeasureTheory NumberField NumberField.Units
open scoped Classical Real

noncomputable section
namespace PrimeBoxes

variable (K : Type) [Field K] [NumberField K]

def boxMeasure : Measure (UBox K) :=
  (volume.restrict (unitBox (UIndex K))).comap Subtype.val

theorem unitBox_subset : unitBox (UIndex K) ⊆ Icc (0 : UCoord K) 1 := by
  intro x hx
  exact ⟨fun i ↦ (hx i).1.le, fun i ↦ by simpa using (hx i).2⟩

theorem finite_boxMeasure : IsFiniteMeasure (boxMeasure K) := by
  have h : IsFiniteMeasure (volume.restrict (unitBox (UIndex K))) :=
    isFiniteMeasure_restrict.mpr
      (lt_of_le_of_lt (measure_mono (unitBox_subset K)) isCompact_Icc.measure_lt_top).ne
  unfold boxMeasure
  infer_instance

theorem integral_box (f : UCoord K → ℂ) :
    ∫ y, f y.val ∂boxMeasure K = ∫ y in unitBox (UIndex K), f y := by
  rw [boxMeasure, integral_subtype_comap measurableSet_Icc, Measure.restrict_restrict
    measurableSet_Icc, inter_eq_self_of_subset_right (unitBox_subset K)]

theorem compact_box : CompactSpace (UBox K) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

theorem nonempty_box : Nonempty (UBox K) :=
  ⟨⟨0, le_rfl, fun _ ↦ zero_le_one⟩⟩

variable {K}

def heckePair (J : NI K) : WeakFEPair ℂ := by
  letI := compact_box K
  letI := nonempty_box K
  letI := arch_nonempty K
  letI := finite_boxMeasure K
  exact thetaPair (boxMeasure K) (varies_archMap J) (varies_inverse J) (arch_jac J)

abbrev Generators (J : NI K) := Factors J × torsion K

def orbitOrder (J : NI K) : Exponents K × Generators J ≃ {n : ArchIndex K → ℤ // n ≠ 0} :=
  (Equiv.prodComm _ _).trans ((Equiv.prodAssoc _ _ _).trans (orbitIndex J))

theorem orbit_sum (J : NI K) {u : ℝ} (hu : 0 < u) (y : UBox K) :
    ∑' n : {n : ArchIndex K → ℤ // n ≠ 0},
        (gauss (rootScale (ArchIndex K) u • archMap J y (intPoint n.val)) : ℂ) =
      ∑' k : Exponents K, ∑' p : Generators J, (archKernel p.1 u (intPoint k + y.val) : ℂ) := by
  let t := rootScale (ArchIndex K) u
  have ht : 0 < t := Real.rpow_pos_of_pos hu _
  let f := fun n : {n : ArchIndex K → ℤ // n ≠ 0} ↦
    (gauss (t • archMap J y (intPoint n.val)) : ℂ)
  have hf : Summable f :=
    Complex.summable_ofReal.mpr ((summable_gauss (scaleMap (archMap J y) ht)).subtype _)
  change ∑' n, f n = _
  rw [← (orbitOrder J).tsum_eq f]
  have hs : Summable (f ∘ orbitOrder J) := (orbitOrder J).summable_iff.mpr hf
  refine hs.tsum_prod.trans ?_
  exact tsum_congr fun k ↦ tsum_congr fun p ↦ congrArg Complex.ofReal (orbit_gauss p.1 p.2 k y u)

theorem hecke_zero_removed (J : NI K) {u : ℝ} (hu : 0 < u) :
    (heckePair J).f u - (heckePair J).f₀ =
      ∫ y in unitBox (UIndex K), ∑' k : Exponents K,
        ∑' p : Generators J, (archKernel p.1 u (intPoint k + y) : ℂ) := by
  let := compact_box K
  let := nonempty_box K
  let := arch_nonempty K
  let := finite_boxMeasure K
  change avgTheta (boxMeasure K) (archMap J) u - ((boxMeasure K).real univ : ℂ) = _
  rw [avg_sub_constant _ (varies_archMap J) hu, ← integral_box]
  exact integral_congr_ae (Filter.Eventually.of_forall (orbit_sum J hu))

theorem hecke_unfold (J : NI K) {u : ℝ} (hu : 0 < u) (c : ℂ)
    (hi : Integrable (fun y ↦ ∑' p : Generators J,
      c * (archKernel p.1 u y : ℂ))) :
    c * ((heckePair J).f u - (heckePair J).f₀) =
      ∫ y, ∑' p : Generators J, c * (archKernel p.1 u y : ℂ) := by
  rw [hecke_zero_removed J hu, ← integral_const_mul, ← integral_periodize hi]
  simp_rw [tsum_mul_left]

end PrimeBoxes
end
end
end

section
section
open Set MeasureTheory NumberField NumberField.InfinitePlace
open scoped Classical Real

noncomputable section
namespace PrimeBoxes

theorem mellin_log (f : ℝ → ℂ) (s : ℂ) :
    mellin f s = ∫ t : ℝ, Complex.exp (t * s) * f (Real.exp t) := by
  rw [mellin, ← Real.range_exp, ← image_univ, integral_image_eq_integral_abs_deriv_smul
    (f' := Real.exp) MeasurableSet.univ (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn, setIntegral_univ]
  apply integral_congr_ae
  filter_upwards with x
  rw [abs_of_pos (Real.exp_pos _), Complex.real_smul, smul_eq_mul, ← mul_assoc,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)),
    ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, Complex.ofReal_exp,
    ← Complex.exp_add, show (x : ℂ) + x * (s - 1) = x * s by ring]

def gammaLog (r : ℝ) (a : ℂ) (t : ℝ) :=
  Complex.exp (t * a) * Complex.exp (-((r : ℂ) * Real.exp t))

theorem gamma_log_integral {r : ℝ} (hr : 0 < r) {a : ℂ} (ha : 0 < a.re) :
    ∫ t, gammaLog r a t = Complex.exp (-(Real.log r : ℂ) * a) * Complex.Gamma a := by
  have he := mellin_log (fun v ↦ Complex.exp (-((r : ℂ) * (v : ℂ)))) a
  rw [mellin] at he
  simp only [smul_eq_mul, Complex.integral_cpow_mul_exp_neg_mul_Ioi ha hr] at he
  have h : (1 / (r : ℂ)) ^ a = Complex.exp (-(Real.log r : ℂ) * a) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_div,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)),
      ← Complex.ofReal_log (by positivity), one_div, Real.log_inv, Complex.ofReal_neg]
  rw [h] at he
  exact he.symm

def localLog (m v : ℝ) (s : ℂ) (x : ℝ) :=
  Complex.exp (x * s) * (Real.exp (-π * (Real.exp (m⁻¹ * x) * v) ^ 2) : ℂ)

def localValue (m v : ℝ) (s : ℂ) :=
  ((m : ℂ) / 2 * Complex.Gamma (m * s / 2)) *
    Complex.exp (-((m : ℂ) * (Real.log π / 2 + (Real.log v : ℂ))) * s)

theorem local_gamma {m v : ℝ} (hm : 0 < m) (hv : 0 < v) {s : ℂ} (hs : 0 < s.re) :
    ∫ x, localLog m v s x = localValue m v s := by
  have ha : 0 < ((m : ℂ) * s / 2).re := by simp; positivity
  have hr : 0 < π * v ^ 2 := by positivity
  have he : localLog m v s = fun x ↦ gammaLog (π * v ^ 2) (m * s / 2) (2 / m * x) := by
    funext x
    rw [localLog, gammaLog, Complex.ofReal_exp, mul_pow, ← Real.exp_nat_mul,
      show (↑(2 : ℕ) : ℝ) * (m⁻¹ * x) = 2 / m * x by push_cast; ring]
    push_cast
    congr 2
    · field_simp [Complex.ofReal_ne_zero.mpr hm.ne']
    · ring
  rw [he, Measure.integral_comp_mul_left, gamma_log_integral hr ha, Complex.real_smul,
    abs_of_pos (by positivity), inv_div, Real.log_mul Real.pi_pos.ne' (by positivity),
    Real.log_pow, localValue]
  push_cast
  rw [show -((Real.log π : ℂ) + 2 * (Real.log v : ℂ)) * (m * s / 2) =
    -((m : ℂ) * (Real.log π / 2 + (Real.log v : ℂ))) * s by ring]
  ring

variable {K : Type} [Field K] [NumberField K]

def gammaShape (K : Type) [Field K] [NumberField K] (s : ℂ) :=
  ((1 : ℂ) / 2 * Complex.Gamma (s / 2)) ^ nrRealPlaces K *
    Complex.Gamma s ^ nrComplexPlaces K

theorem gammaShape_ne {s : ℂ} (hs : 0 < s.re) : gammaShape K s ≠ 0 := by
  unfold gammaShape
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num)
    (Complex.Gamma_ne_zero_of_re_pos (by simpa using hs))))
    (pow_ne_zero _ (Complex.Gamma_ne_zero_of_re_pos hs))

theorem gammaShape_prod (K : Type) [Field K] [NumberField K] (s : ℂ) :
    ∏ w : InfinitePlace K, ((w.mult : ℂ) / 2 * Complex.Gamma (w.mult * s / 2)) =
      gammaShape K s := by
  rw [prod_eq_prod_mul_prod]
  simp only [mult_isReal, mult_isComplex, Nat.cast_one, Nat.cast_ofNat, one_mul,
    show (2 : ℂ) / 2 = 1 by norm_num, show 2 * s / 2 = s by ring,
    Finset.prod_const, Finset.card_univ, gammaShape, nrRealPlaces, nrComplexPlaces]

theorem repGen_pos {J : NI K} (P : Factors J) (w : InfinitePlace K) :
    0 < w (repGen P : K) :=
  InfinitePlace.pos_iff.mpr ((Subalgebra.coe_eq_zero _).not.mpr (repGen_ne P))

theorem log_gen_sum {J : NI K} (P : Factors J) :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (repGen P : K)) =
      Real.log (N J) + Real.log (N P.val) := by
  rw [← Real.log_mul (N_pos J).ne' (N_pos P.val).ne', ← repGen_norm,
    Real.log_prod (fun w _ ↦ pow_ne_zero _ (repGen_pos P w).ne')]
  simp only [Real.log_pow]

def archValue {J : NI K} (P : Factors J) (s : ℂ) :=
  gammaShape K s * Complex.exp (-(((Module.finrank ℚ K : ℂ) * Real.log π / 2 +
    (Real.log (N J) : ℂ)) + (Real.log (N P.val) : ℂ)) * s)

theorem arch_prod {J : NI K} (P : Factors J) (s : ℂ) :
    ∏ w : InfinitePlace K, localValue w.mult (w (repGen P : K)) s = archValue P s := by
  simp only [localValue, Complex.ofReal_natCast]
  rw [Finset.prod_mul_distrib, gammaShape_prod, ← Complex.exp_sum, archValue]
  congr 2
  have h := congrArg Complex.ofReal (log_gen_sum P)
  push_cast at h
  simp only [← Finset.sum_mul, Finset.sum_neg_distrib, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Nat.cast_sum, sum_mult_eq]
  rw [h]
  ring

end PrimeBoxes
end
end

section
open NumberField NumberField.Units NumberField.InfinitePlace NumberField.mixedEmbedding
  NumberField.mixedEmbedding.fundamentalCone NumberField.Units.dirichletUnitTheorem
  Module MeasureTheory Set
open scoped Classical Real nonZeroDivisors NNReal
noncomputable section
namespace PrimeBoxes

variable (K : Type) [Field K] [NumberField K]

abbrev LogVars := ℝ × UCoord K

def logCoords : LogVars K ≃ₗ[ℝ] realSpace K where
  toFun q w := if h : w = w₀ then q.1 / Module.finrank ℚ K
    else q.2 (fundamentalCone.equivFinRank.symm ⟨w, h⟩)
  invFun z := (z w₀ * Module.finrank ℚ K, fun i ↦ z (fundamentalCone.equivFinRank i))
  map_add' x y := by
    funext w
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
    split <;> simp [add_div]
  map_smul' t x := by
    funext w
    simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]
    split <;> simp [mul_div_assoc]
  left_inv q := by
    have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    apply Prod.ext
    · simp [hd]
    funext i
    simp only [dif_neg (fundamentalCone.equivFinRank i).property, Subtype.coe_eta, Equiv.symm_apply_apply]
  right_inv z := by
    have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    funext w
    dsimp only
    split_ifs with h
    · rw [h, mul_div_cancel_right₀ _ hd]
    rw [Equiv.apply_symm_apply]

def logLinear : LogVars K ≃ₗ[ℝ] realSpace K :=
  (logCoords K).trans (completeBasis K).equivFun.symm

variable {K}

theorem log_scale (q : LogVars K) :
    rootScale (ArchIndex K) (Real.exp q.1) = Real.exp (logCoords K q w₀) := by
  have h : logCoords K q w₀ = q.1 / Module.finrank ℚ K := dif_pos rfl
  rw [h, rootScale, arch_card, Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp, div_eq_mul_inv]

theorem log_stretch (q : LogVars K) (w : InfinitePlace K) :
    Real.exp ((w.mult : ℝ)⁻¹ * logLinear K q w) =
      rootScale (ArchIndex K) (Real.exp q.1) * shape q.2 w := by
  change expMapBasis (logCoords K q) w = _
  rw [expMapBasis_apply', Pi.smul_apply, smul_eq_mul, log_scale]
  congr 1
  rw [← Equiv.prod_comp (fundamentalCone.equivFinRank (K := K))]
  apply Finset.prod_congr rfl
  intro i _
  rw [Equiv.symm_apply_apply]
  have h : logCoords K q (fundamentalCone.equivFinRank i) = q.2 i := by
    simp only [logCoords, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      dif_neg (fundamentalCone.equivFinRank i).property, Subtype.coe_eta, Equiv.symm_apply_apply]
  rw [h]

theorem log_sum (q : LogVars K) : ∑ w, logLinear K q w = q.1 := by
  let := arch_nonempty K
  apply Real.exp_injective
  have h := prod_expMapBasis_pow (logCoords K q)
  rw [← log_scale, ← arch_card K, root_pow (Real.exp_pos _)] at h
  rw [Real.exp_sum, ← h]
  apply Finset.prod_congr rfl
  intro w _
  change _ = Real.exp ((w.mult : ℝ)⁻¹ * logLinear K q w) ^ w.mult
  rw [← Real.exp_nat_mul, mul_inv_cancel_left₀ mult_coe_ne_zero]

def logTerm {J : NI K} (P : Factors J) (s : ℂ) (q : LogVars K) :=
  Complex.exp (q.1 * s) * (archKernel P (Real.exp q.1) q.2 : ℂ)

theorem log_factor {J : NI K} (P : Factors J) (s : ℂ) (q : LogVars K) :
    logTerm P s q =
      ∏ w : InfinitePlace K, localLog w.mult (w (repGen P : K)) s (logLinear K q w) := by
  simp only [logTerm, archKernel, localLog, log_stretch, Finset.prod_mul_distrib,
    ← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, log_sum, ← Complex.ofReal_prod,
    ← Real.exp_sum, ← Finset.mul_sum]

def logVolume (K : Type) [Field K] [NumberField K] : ℝ := by
  letI : Measure.IsAddHaarMeasure (volume : Measure (LogVars K)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  letI : Measure.IsAddHaarMeasure (volume.map (logLinear K)) :=
    (logLinear K).toContinuousLinearEquiv.isAddHaarMeasure_map volume
  exact ((Measure.addHaarScalarFactor (volume.map (logLinear K)) volume : ℝ≥0) : ℝ)

theorem logVolume_pos (K : Type) [Field K] [NumberField K] : 0 < logVolume K := by
  let : Measure.IsAddHaarMeasure (volume : Measure (LogVars K)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure (volume.map (logLinear K)) :=
    (logLinear K).toContinuousLinearEquiv.isAddHaarMeasure_map volume
  exact NNReal.coe_pos.mpr (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
    (volume.map (logLinear K)) volume)

theorem log_integral {J : NI K} (P : Factors J) {s : ℂ} (hs : 0 < s.re) :
    ∫ q, logTerm P s q = (logVolume K : ℂ) * archValue P s := by
  let : Measure.IsAddHaarMeasure (volume : Measure (LogVars K)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure (volume.map (logLinear K)) :=
    (logLinear K).toContinuousLinearEquiv.isAddHaarMeasure_map volume
  let f := fun (w : InfinitePlace K) ↦ localLog w.mult (w (repGen P : K)) s
  let g := fun x : realSpace K ↦ ∏ w, f w (x w)
  have h : MeasurableEmbedding (logLinear K) :=
    (logLinear K).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  rw [show logTerm P s = fun q ↦ g (logLinear K q) from funext (log_factor P s),
    ← h.integral_map, Measure.isAddLeftInvariant_eq_smul (volume.map (logLinear K)) volume,
    integral_smul_nnreal_measure]
  change (logVolume K : ℝ) • (∫ x : realSpace K, ∏ w, f w (x w)) = _
  rw [Complex.real_smul, integral_fintype_prod_volume_eq_prod f, ← arch_prod]
  congr 1
  exact Finset.prod_congr rfl fun w _ ↦ local_gamma
    (Nat.cast_pos.mpr mult_pos) (repGen_pos P w) hs

end PrimeBoxes
end
end
end

section
section
open MeasureTheory NumberField NumberField.Units Module
open scoped Classical Real ENNReal

noncomputable section
namespace PrimeBoxes

theorem sum_integrable {X ι : Type} [MeasurableSpace X] [Countable ι] {μ : Measure X}
    {f : ι → X → ℂ} (hm : ∀ i, Measurable (f i)) (hi : ∀ i, Integrable (f i) μ)
    (hs : Summable fun i ↦ ∫ x, ‖f i x‖ ∂μ) :
    Integrable (fun x ↦ ∑' i, f i x) μ := by
  refine ⟨(Measurable.tsum hm).aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun x ↦ @enorm_tsum_le_tsum_enorm ι ℂ _ _ (fun i ↦ f i x)) ?_
  rw [lintegral_tsum (fun i ↦ (hm i).enorm.aemeasurable)]
  simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (hi _)]
  exact hs.tsum_ofReal_lt_top

variable {K : Type} [Field K] [NumberField K]

def archConstant (J : NI K) : ℂ :=
  (Module.finrank ℚ K : ℂ) * Real.log π / 2 + (Real.log (N J) : ℂ)

def logFactor (J : NI K) (s : ℂ) :=
  (logVolume K : ℂ) * gammaShape K s * Complex.exp (-(archConstant J * s))

theorem logFactor_ne (J : NI K) {s : ℂ} (hs : 0 < s.re) : logFactor J s ≠ 0 :=
  mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (logVolume_pos K).ne')
    (gammaShape_ne hs)) (Complex.exp_ne_zero _)

theorem log_eval {J : NI K} (P : Factors J) {s : ℂ} (hs : 0 < s.re) :
    ∫ q, logTerm P s q = logFactor J s * idealTerm s P.val := by
  have hn := N_pos P.val
  have he : idealTerm s P.val = Complex.exp (-((Real.log (N P.val) : ℂ) * s)) := by
    have hv : (N P.val : ℂ) = (Ideal.absNorm P.val.val : ℂ) := by simp [N]
    rw [idealTerm, ← hv, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn.ne'),
      ← Complex.ofReal_log hn.le, one_div, Complex.exp_neg]
  rw [log_integral P hs, he, logFactor, archValue, mul_assoc _ (Complex.exp _),
    ← Complex.exp_add, archConstant]
  rw [show ∀ a b : ℂ, -(a + b) * s = -(a * s) + -(b * s) by intros; ring, mul_assoc]

theorem log_integrable {J : NI K} (P : Factors J) {s : ℂ} (hs : 0 < s.re) :
    Integrable (logTerm P s) := by
  apply Integrable.of_integral_ne_zero
  rw [log_integral P hs, archValue]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (logVolume_pos K).ne')
    (mul_ne_zero (gammaShape_ne hs) (Complex.exp_ne_zero _))

theorem log_norm {J : NI K} (P : Factors J) (s : ℂ) (q : LogVars K) :
    (‖logTerm P s q‖ : ℂ) = logTerm P (s.re : ℂ) q := by
  have hp : 0 ≤ archKernel P (Real.exp q.1) q.2 := Real.exp_nonneg _
  rw [logTerm, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hp,
    Complex.re_ofReal_mul, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_mul]
  rfl

theorem log_summable (J : NI K) {s : ℂ} (hs : 1 < s.re) :
    Summable fun p : Generators J ↦ ∫ q, ‖logTerm p.1 s q‖ := by
  have ht : 1 < (s.re : ℂ).re := hs
  rw [← Complex.summable_ofReal]
  simp_rw [← integral_complex_ofReal, log_norm, log_eval _ (zero_lt_one.trans ht)]
  have h := (zeta_ideal_summable (ClassGroup.mk0 J)⁻¹ ht).mul_left (logFactor J (s.re : ℂ))
  apply summable_norm_iff.mp
  rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
  refine ⟨fun _ ↦ .of_finite, ?_⟩
  simpa only [tsum_const, nsmul_eq_mul] using h.norm.mul_left (Nat.card (torsion K) : ℝ)

theorem generators_countable (J : NI K) : Countable (Generators J) := by
  exact Function.Injective.countable (f := fun p ↦ orbitOrder J (0, p))
    (fun _ _ h ↦ congrArg Prod.snd ((orbitOrder J).injective h))

def totalLog (J : NI K) (s : ℂ) (q : LogVars K) := ∑' p : Generators J, logTerm p.1 s q

theorem total_integrable (J : NI K) {s : ℂ} (hs : 1 < s.re) :
    Integrable (totalLog J s) := by
  let := generators_countable J
  refine sum_integrable (f := fun p : Generators J ↦ logTerm p.1 s) ?_
    (fun _ ↦ log_integrable _ (zero_lt_one.trans hs)) (log_summable J hs)
  intro p
  have h : Continuous (logTerm p.1 s) := by
    unfold logTerm archKernel rootScale
    have hc (w : InfinitePlace K) : Continuous (fun q : LogVars K ↦ shape q.2 w) :=
      (shape_continuous w).comp continuous_snd
    fun_prop (disch := positivity)
  exact h.measurable

theorem total_integral (J : NI K) {s : ℂ} (hs : 1 < s.re) :
    ∫ q, totalLog J s q = torsionOrder K * logFactor J s *
      LSeries (zetaCoeff (ClassGroup.mk0 J)⁻¹) s := by
  let := generators_countable J
  have h := hasSum_integral_of_summable_integral_norm
    (F := fun p : Generators J ↦ logTerm p.1 s) (fun _ ↦ log_integrable _ (zero_lt_one.trans hs))
    (log_summable J hs)
  refine h.tsum_eq.symm.trans ?_
  rw [h.summable.tsum_prod, zeta_ideals _ hs, ← tsum_mul_left]
  apply tsum_congr
  intro P
  simp only [tsum_const, nsmul_eq_mul, log_eval _ (zero_lt_one.trans hs), torsionOrder, mul_assoc]

theorem mellin_hecke (J : NI K) {s : ℂ} (hs : 1 < s.re) :
    mellin (fun x ↦ (heckePair J).f x - (heckePair J).f₀) s =
      torsionOrder K * logFactor J s * LSeries (zetaCoeff (ClassGroup.mk0 J)⁻¹) s := by
  have h : Integrable (totalLog J s) (volume.prod volume) := total_integrable J hs
  rw [mellin_log, ← total_integral J hs]
  refine Eq.trans ?_ (integral_prod _ h).symm
  apply integral_congr_ae
  filter_upwards [h.prod_right_ae] with t ht
  exact hecke_unfold J (Real.exp_pos t) (Complex.exp (t * s)) ht

end PrimeBoxes
end
end

section
open NumberField NumberField.InfinitePlace NumberField.Units
open scoped Classical
noncomputable section
namespace PrimeBoxes

variable {K : Type} [Field K] [NumberField K]

theorem gamma_cancel (K : Type) [Field K] [NumberField K] {s : ℂ} (hs : 0 < s.re) :
    invArch K s * gammaShape K s = (1 / 2 : ℂ) ^ nrRealPlaces K := by
  have h := Complex.Gamma_ne_zero_of_re_pos hs
  have h' := Complex.Gamma_ne_zero_of_re_pos (show 0 < (s / 2).re by simpa using hs)
  rw [invArch, gammaShape, mul_mul_mul_comm, ← mul_pow, ← mul_pow, inv_mul_cancel₀ h,
    one_pow, mul_one, mul_left_comm, inv_mul_cancel₀ h', mul_one]

def archCorrection (J : NI K) (s : ℂ) :=
  ((2 : ℂ) ^ nrRealPlaces K / ((torsionOrder K : ℂ) * (logVolume K : ℂ))) *
    Complex.exp (archConstant J * s)

theorem correction_entire (J : NI K) : Differentiable ℂ (archCorrection J) := by
  unfold archCorrection
  fun_prop

theorem correction_cancel (J : NI K) {s : ℂ} (hs : 0 < s.re) :
    archCorrection J s * invArch K s * (torsionOrder K * logFactor J s) = 1 := by
  have hw : (torsionOrder K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (torsionOrder_ne_zero K)
  have hv := Complex.ofReal_ne_zero.mpr (logVolume_pos K).ne'
  rw [archCorrection, logFactor, Complex.exp_neg]
  calc
    _ = (invArch K s * gammaShape K s) * (2 : ℂ) ^ nrRealPlaces K := by
      field_simp [Complex.exp_ne_zero]
    _ = 1 := by
      rw [gamma_cancel K hs, ← mul_pow, one_div, inv_mul_cancel₀ (by norm_num), one_pow]

theorem theta_mellin (K : Type) [Field K] [NumberField K] : ThetaMellin K := by
  intro C
  obtain ⟨J, hJ⟩ := ClassGroup.mk0_surjective C⁻¹
  refine ⟨heckePair J, archCorrection J, rfl, correction_entire J, fun s hs ↦ ?_⟩
  rw [mellin_hecke J hs, ← mul_assoc, correction_cancel J (zero_lt_one.trans hs),
    one_mul, hJ, inv_inv]

end PrimeBoxes
end

theorem OMA.solution : type_of% @OMA.S_mo_486551.main :=
  PrimeBoxes.from_theta PrimeBoxes.cone_rate PrimeBoxes.theta_mellin
end
end
