import OMAReductions.R_arxiv_2504_16678_R1_H3_R1_H3_R1
import Mathlib

/-!
# The vertex formula for products of generators

The scalar product is a sum of volumes of cells of a coherent mixed subdivision. A generic
functional gives each cell of full type exactly one tuple of facet conormals, and the cells over
one tuple fill the image of a product of facets.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2504_16678_R1_H3_R1_H3_R1_H1
open MeasureTheory Set Filter Topology OMA.S_arxiv_2504_16678
open scoped Pointwise

section Lexi

variable {I : Type*} [Fintype I]

/-- negative in the lexicographic order given by a list of functionals -/
def Neg : List ((I → ℝ) →ₗ[ℝ] ℝ) → (I → ℝ) → Prop
  | [], _ => False
  | f :: fs, d => f d < 0 ∨ (f d = 0 ∧ Neg fs d)

lemma Neg.smul {fs : List ((I → ℝ) →ₗ[ℝ] ℝ)} {d : I → ℝ} (h : Neg fs d) {e : ℝ} (he : 0 < e) :
    Neg fs (e • d) := by
  induction fs with
  | nil => exact h
  | cons f fs ih =>
    rcases h with h | ⟨h, h'⟩
    · left; rw [map_smul, smul_eq_mul]; exact mul_neg_of_pos_of_neg he h
    · right; exact ⟨by rw [map_smul, h, smul_zero], ih h'⟩

lemma exists_min (fs : List ((I → ℝ) →ₗ[ℝ] ℝ)) : ∀ K : Set (I → ℝ), IsCompact K → K.Nonempty →
    ∃ l ∈ K, ∀ m ∈ K, ¬ Neg fs (m - l) := by
  induction fs with
  | nil => rintro K _ ⟨l, hl⟩; exact ⟨l, hl, fun m _ h => h⟩
  | cons f fs ih =>
    intro K hK hKn
    have hf : Continuous f := f.continuous_of_finiteDimensional
    obtain ⟨l0, hl0, hmin⟩ := hK.exists_isMinOn hKn hf.continuousOn
    obtain ⟨l, ⟨hl, hl1⟩, h⟩ := ih (K ∩ {m | f m = f l0})
      (hK.inter_right (isClosed_eq hf continuous_const)) ⟨l0, hl0, rfl⟩
    have hl1 : f l = f l0 := hl1
    refine ⟨l, hl, fun m hm hn => ?_⟩
    have h0 : f l0 ≤ f m := hmin hm
    rcases hn with hn | ⟨hn, hn'⟩
    · rw [map_sub] at hn; linarith
    · rw [map_sub] at hn
      exact h m ⟨hm, show f m = f l0 by linarith⟩ hn'

lemma zero_of_not_neg (fs : List ((I → ℝ) →ₗ[ℝ] ℝ)) (d : I → ℝ) (h1 : ¬ Neg fs d)
    (h2 : ¬ Neg fs (-d)) : ∀ f ∈ fs, f d = 0 := by
  induction fs with
  | nil => intro f hf; simp at hf
  | cons g fs ih =>
    have a1 : ¬ g d < 0 := fun h => h1 (Or.inl h)
    have a2 : ¬ g (-d) < 0 := fun h => h2 (Or.inl h)
    rw [map_neg] at a2
    have a3 : g d = 0 := by linarith
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact a3
    · exact ih (fun h => h1 (Or.inr ⟨a3, h⟩))
        (fun h => h2 (Or.inr ⟨by rw [map_neg, a3, neg_zero], h⟩)) f hf

end Lexi

section Cells

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} (κ : I → Fin k)
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
  [FiniteDimensional ℝ Z] (μ : Measure Z) [μ.IsAddHaarMeasure] (w : I → Z)

/-- evaluation of a combination -/
noncomputable def B : (I → ℝ) →ₗ[ℝ] Z := Fintype.linearCombination ℝ w

lemma B_apply (l : I → ℝ) : B w l = ∑ j, l j • w j := Fintype.linearCombination_apply _ _ _

/-- colour sums -/
noncomputable def col : (I → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
  LinearMap.pi fun i => ∑ j ∈ Finset.univ.filter (fun j => κ j = i), LinearMap.proj j

lemma col_apply (l : I → ℝ) (i : Fin k) :
    col κ l i = ∑ j ∈ Finset.univ.filter (fun j => κ j = i), l j := by
  simp [col]

/-- the order: first a given cost, then the coordinates -/
noncomputable def ord (c : I → ℝ) : List ((I → ℝ) →ₗ[ℝ] ℝ) :=
  Fintype.linearCombination ℝ c :: (Finset.univ : Finset I).toList.map (fun j => LinearMap.proj j)

lemma zero_of_ord {c d : I → ℝ} (h1 : ¬ Neg (ord c) d) (h2 : ¬ Neg (ord c) (-d)) : d = 0 := by
  have h := zero_of_not_neg _ d h1 h2
  funext j
  refine h (LinearMap.proj j) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, by simp, rfl⟩))

/-- lexicographically minimal representation -/
def Opt (c l : I → ℝ) : Prop :=
  ∀ m : I → ℝ, (∀ j, 0 ≤ m j) → col κ m = col κ l → B w m = B w l → ¬ Neg (ord c) (m - l)

/-- support exactly `τ` -/
def Sup (τ : Finset I) (l : I → ℝ) : Prop := (∀ j ∈ τ, 0 < l j) ∧ ∀ j, j ∉ τ → l j = 0

lemma Sup.nonneg {τ : Finset I} {l : I → ℝ} (h : Sup τ l) (j : I) : 0 ≤ l j := by
  by_cases hj : j ∈ τ
  · exact (h.1 j hj).le
  · exact (h.2 j hj).ge

omit [DecidableEq I] in
lemma small {τ : Finset I} {l d : I → ℝ} (h : ∀ j ∈ τ, 0 < l j) :
    ∃ e : ℝ, 0 < e ∧ ∀ j ∈ τ, 0 < l j + e * d j := by
  have h1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ j ∈ τ, 0 < l j + e * d j := by
    rw [Filter.eventually_all_finset]
    intro j hj
    have hc : Continuous fun e : ℝ => l j + e * d j := by fun_prop
    have : Tendsto (fun e : ℝ => l j + e * d j) (𝓝 0) (𝓝 (l j)) := by simpa using hc.tendsto 0
    exact nhdsWithin_le_nhds (this.eventually (lt_mem_nhds (h j hj)))
  obtain ⟨e, h1, h2⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨e, h2, h1⟩

lemma opt_unique {c l m : I → ℝ} (hl : ∀ j, 0 ≤ l j) (hm : ∀ j, 0 ≤ m j) (h1 : Opt κ w c l)
    (h2 : Opt κ w c m) (hc : col κ m = col κ l) (hB : B w m = B w l) : m = l := by
  have a1 := h1 m hm hc hB
  have a2 := h2 l hl hc.symm hB.symm
  rw [← neg_sub] at a2
  exact sub_eq_zero.mp (zero_of_ord a1 a2)

lemma opt_transfer {τ : Finset I} {c l m : I → ℝ} (hl : Sup τ l) (hm : Sup τ m)
    (h : Opt κ w c l) : Opt κ w c m := by
  intro m' hm' hc hB hn
  obtain ⟨e, he, h1⟩ := small (d := m' - m) hl.1
  refine h (l + e • (m' - m)) (fun j => ?_) ?_ ?_ ?_
  · by_cases hj : j ∈ τ
    · exact (h1 j hj).le
    · have a1 := hl.2 j hj
      have a2 := hm.2 j hj
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, a1, a2, sub_zero, zero_add]
      exact mul_nonneg he.le (hm' j)
  · rw [map_add, map_smul, map_sub, hc, sub_self, smul_zero, add_zero]
  · rw [map_add, map_smul, map_sub, hB, sub_self, smul_zero, add_zero]
  · rw [add_sub_cancel_left]; exact hn.smul he

/-- the support is a cell of the decomposition -/
def Cell (c : I → ℝ) (τ : Finset I) : Prop := ∀ l, Sup τ l → Opt κ w c l

/-- the points in the cell -/
def U (τ : Finset I) (t : Fin k → ℝ) : Set Z := B w '' {l | Sup τ l ∧ col κ l = t}

/-- the sum of the dilated bodies -/
def ZZ (t : Fin k → ℝ) : Set Z := B w '' {l | (∀ j, 0 ≤ l j) ∧ col κ l = t}

omit [MeasurableSpace Z] [BorelSpace Z] in
lemma exists_opt (c : I → ℝ) (t : Fin k → ℝ) {z : Z} (hz : z ∈ ZZ κ w t) :
    ∃ l, (∀ j, 0 ≤ l j) ∧ col κ l = t ∧ B w l = z ∧ Opt κ w c l := by
  obtain ⟨l0, ⟨h0, h1⟩, h2⟩ := hz
  set K : Set (I → ℝ) := {l | (∀ j, 0 ≤ l j) ∧ col κ l = t ∧ B w l = z} with hK
  have hKc : IsCompact K := by
    refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : I → ℝ)) (b := fun j => t (κ j))) ?_ ?_
    · refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
      · have : {l : I → ℝ | ∀ j, 0 ≤ l j} = ⋂ j, {l | 0 ≤ l j} := by ext; simp
        have h : IsClosed {l : I → ℝ | ∀ j, 0 ≤ l j} := by
          rw [this]
          exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
        exact h
      · exact isClosed_eq (col κ).continuous_of_finiteDimensional continuous_const
      · exact isClosed_eq (B w).continuous_of_finiteDimensional continuous_const
    · rintro l ⟨a1, a2, _⟩
      refine ⟨a1, fun j => ?_⟩
      rw [← a2]
      change l j ≤ col κ l (κ j)
      rw [col_apply]
      exact Finset.single_le_sum (f := l) (fun i _ => a1 i) (by simp)
  obtain ⟨l, ⟨a1, a2, a3⟩, h⟩ := exists_min (ord c) K hKc ⟨l0, h0, h1, h2⟩
  exact ⟨l, a1, a2, a3, fun m m1 m2 m3 => h m ⟨m1, m2.trans a2, m3.trans a3⟩⟩

lemma sup_support {l : I → ℝ} (h : ∀ j, 0 ≤ l j) :
    Sup (Finset.univ.filter fun j => l j ≠ 0) l := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · exact lt_of_le_of_ne (h j) (Ne.symm (Finset.mem_filter.mp hj).2)
  · by_contra h0
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)

/-- directions in a cell of one colour -/
def X (τ : Finset I) (i : Fin k) : Submodule ℝ (I → ℝ) where
  carrier := {d | (∀ j, ¬ (j ∈ τ ∧ κ j = i) → d j = 0) ∧ ∑ j, d j = 0}
  zero_mem' := ⟨fun _ _ => rfl, by simp⟩
  add_mem' := by
    rintro a b ⟨a1, a2⟩ ⟨b1, b2⟩
    exact ⟨fun j hj => by simp [a1 j hj, b1 j hj], by simp [Finset.sum_add_distrib, a2, b2]⟩
  smul_mem' := by
    rintro r a ⟨a1, a2⟩
    exact ⟨fun j hj => by simp [a1 j hj], by simp [← Finset.mul_sum, a2]⟩

/-- colour components of a direction -/
def dec (τ : Finset I) (d : I → ℝ) (h1 : ∀ j, j ∉ τ → d j = 0) (h2 : col κ d = 0) :
    ∀ i, X κ τ i := fun i => ⟨fun j => if κ j = i then d j else 0, by
  refine ⟨fun j hj => ?_, ?_⟩
  · change (if κ j = i then d j else 0) = 0
    split_ifs with h
    · exact h1 j fun hj' => hj ⟨hj', h⟩
    · rfl
  · rw [← Finset.sum_filter, ← col_apply, h2]; rfl⟩

/-- total direction -/
def tot (τ : Finset I) : (∀ i, X κ τ i) →ₗ[ℝ] (I → ℝ) :=
  ∑ i, (X κ τ i).subtype.comp (LinearMap.proj i)

lemma tot_apply (τ : Finset I) (d : ∀ i, X κ τ i) (j : I) :
    tot κ τ d j = (d (κ j)).1 j := by
  have : tot κ τ d j = ∑ i, (d i).1 j := by simp [tot]
  rw [this, Finset.sum_eq_single (κ j)]
  · intro i _ hi
    exact (d i).2.1 j fun h => hi h.2.symm
  · intro h; exact absurd (Finset.mem_univ _) h

lemma tot_dec (τ : Finset I) (d : I → ℝ) (h1 : ∀ j, j ∉ τ → d j = 0) (h2 : col κ d = 0) :
    tot κ τ (dec κ τ d h1 h2) = d := by
  funext j
  rw [tot_apply]
  change (if κ j = κ j then d j else 0) = d j
  rw [if_pos rfl]

lemma tot_supp (τ : Finset I) (d : ∀ i, X κ τ i) (j : I) (hj : j ∉ τ) : tot κ τ d j = 0 := by
  rw [tot_apply]; exact (d (κ j)).2.1 j fun h => hj h.1

lemma tot_col (τ : Finset I) (d : ∀ i, X κ τ i) : col κ (tot κ τ d) = 0 := by
  funext i
  rw [col_apply]
  have h := (d i).2.2
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => κ j = i)] at h
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun j => ¬ κ j = i), add_zero] at h
  · rw [Pi.zero_apply, ← h]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [tot_apply, (Finset.mem_filter.mp hj).2]
  · intro j hj
    exact (d i).2.1 j fun h => (Finset.mem_filter.mp hj).2 h.2

/-- scaling by colours on directions -/
def scl (τ : Finset I) (t : Fin k → ℝ) : (∀ i, X κ τ i) →ₗ[ℝ] (∀ i, X κ τ i) :=
  LinearMap.pi fun i => t i • LinearMap.proj i

lemma det_scl (τ : Finset I) (t : Fin k → ℝ) :
    LinearMap.det (scl κ τ t) = ∏ i, t i ^ Module.finrank ℝ (X κ τ i) := by
  set b := Pi.basis fun i => Module.finBasis ℝ (X κ τ i) with hb
  have h1 : ∀ j, scl κ τ t (b j) = t j.1 • b j := by
    rintro ⟨i, a⟩
    funext i'
    change t i' • (b ⟨i, a⟩ i') = t i • (b ⟨i, a⟩ i')
    by_cases h : i' = i
    · rw [h]
    · have : b ⟨i, a⟩ i' = 0 := by rw [hb, Pi.basis_apply]; exact Pi.single_eq_of_ne h _
      rw [this, smul_zero, smul_zero]
  have h2 : LinearMap.toMatrix b b (scl κ τ t) = Matrix.diagonal fun j => t j.1 := by
    ext i j
    rw [LinearMap.toMatrix_apply, h1, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Matrix.diagonal_apply, Finsupp.single_apply]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h), smul_zero]
  rw [← LinearMap.det_toMatrix b, h2, Matrix.det_diagonal, Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun i _ => by simp

lemma tot_scl (τ : Finset I) (t : Fin k → ℝ) (d : ∀ i, X κ τ i) (j : I) :
    tot κ τ (scl κ τ t d) j = t (κ j) * tot κ τ d j := by
  rw [tot_apply, tot_apply]; rfl

lemma U_scale {c : I → ℝ} {τ : Finset I} (hτ : Cell κ w c τ) {t : Fin k → ℝ} (ht : ∀ i, 0 < t i) :
    (μ (U κ w τ t)).toReal = (μ (U κ w τ 1)).toReal * ∏ i, t i ^ Module.finrank ℝ (X κ τ i) ∧
    (μ (U κ w τ 1) ≠ 0 → Module.finrank ℝ Z = ∑ i, Module.finrank ℝ (X κ τ i) ∧
      ∀ i, ∀ d ∈ X κ τ i, B w d = 0 → d = 0) := by
  have hsc : ∀ {s t : Fin k → ℝ}, (∀ i, 0 < s i) → ∀ {l : I → ℝ}, Sup τ l → col κ l = t →
      Sup τ (fun j => s (κ j) * l j) ∧ col κ (fun j => s (κ j) * l j) = s * t := by
    intro s t hs l hl hc
    refine ⟨⟨fun j hj => mul_pos (hs _) (hl.1 j hj), fun j hj => by
      change s (κ j) * l j = 0
      rw [hl.2 j hj, mul_zero]⟩, ?_⟩
    funext i
    rw [col_apply, Pi.mul_apply, ← hc, col_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
  by_cases hne : ∃ l, Sup τ l ∧ col κ l = 1
  swap
  · have e1 : U κ w τ 1 = ∅ := by
      rw [U, image_eq_empty, eq_empty_iff_forall_notMem]; exact fun l hl => hne ⟨l, hl⟩
    have e2 : U κ w τ t = ∅ := by
      rw [U, image_eq_empty, eq_empty_iff_forall_notMem]
      rintro l ⟨h1, h2⟩
      have h3 := hsc (s := t⁻¹) (fun i => inv_pos.mpr (ht i)) h1 h2
      refine hne ⟨_, h3.1, h3.2.trans ?_⟩
      funext i; exact inv_mul_cancel₀ (ht i).ne'
    rw [e1, e2]; simp
  obtain ⟨l0, hl0, hc0⟩ := hne
  set B' : (∀ i, X κ τ i) →ₗ[ℝ] Z := (B w).comp (tot κ τ) with hB'
  have hker : ∀ D : I → ℝ, (∀ j, j ∉ τ → D j = 0) → col κ D = 0 → B w D = 0 → D = 0 := by
    intro D h1 h2 h3
    obtain ⟨e, he, h4⟩ := small (d := D) hl0.1
    have hs : Sup τ (l0 + e • D) := ⟨h4, fun j hj => by simp [hl0.2 j hj, h1 j hj]⟩
    have := opt_unique κ w hl0.nonneg hs.nonneg (hτ _ hl0) (hτ _ hs)
      (by rw [map_add, map_smul, h2, smul_zero, add_zero])
      (by rw [map_add, map_smul, h3, smul_zero, add_zero])
    have h5 : e • D = 0 := by simpa using this
    exact (smul_eq_zero.mp h5).resolve_left he.ne'
  have hinj : Function.Injective B' := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro d hd
    have h1 := hker (tot κ τ d) (tot_supp κ τ d) (tot_col κ τ d) hd
    funext i
    apply Subtype.ext
    funext j
    by_cases hj : κ j = i
    · subst hj; rw [← tot_apply, h1]; rfl
    · exact (d i).2.1 j fun h => hj h.2
  have hdiff : ∀ {s : Fin k → ℝ} {l m : I → ℝ}, Sup τ l → col κ l = s → Sup τ m → col κ m = s →
      ∃ d, tot κ τ d = m - l := by
    intro s l m h1 h2 h3 h4
    exact ⟨_, tot_dec κ τ (m - l) (fun j hj => by simp [h1.2 j hj, h3.2 j hj])
      (by rw [map_sub, h2, h4, sub_self])⟩
  have hsingle : ∀ i, ∀ d ∈ X κ τ i, B w d = 0 → d = 0 := by
    rintro i d ⟨h1, h2⟩ h3
    refine hker d (fun j hj => h1 j fun h => hj h.1) ?_ h3
    funext i'
    rw [col_apply, Pi.zero_apply]
    by_cases hi : i' = i
    · subst hi
      rw [← h2, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · rfl
      · exact (h1 j fun h' => h h'.2).symm
    · refine Finset.sum_eq_zero fun j hj => h1 j fun h => hi ?_
      rw [← (Finset.mem_filter.mp hj).2, h.2]
  by_cases hsurj : Function.Surjective B'
  · set e := LinearEquiv.ofBijective B' ⟨hinj, hsurj⟩ with he
    refine ⟨?_, fun _ => ⟨?_, hsingle⟩⟩
    · set A : Z →ₗ[ℝ] Z := (e : _ →ₗ[ℝ] Z) ∘ₗ (scl κ τ t ∘ₗ (e.symm : Z →ₗ[ℝ] _)) with hA
      have hdet : LinearMap.det A = ∏ i, t i ^ Module.finrank ℝ (X κ τ i) := by
        rw [hA, LinearMap.det_conj, det_scl]
      set tl : (I → ℝ) → (I → ℝ) := fun l j => t (κ j) * l j with htl
      have hU : U κ w τ t = (fun z => (B w (tl l0) - A (B w l0)) + z) '' (A '' U κ w τ 1) := by
        have key : ∀ l, Sup τ l → col κ l = 1 →
            (B w (tl l0) - A (B w l0)) + A (B w l) = B w (tl l) := by
          intro l h1 h2
          obtain ⟨d, hd⟩ := hdiff hl0 hc0 h1 h2
          have h3 : B w l = B w l0 + e d := by
            change _ = _ + B w (tot κ τ d)
            rw [hd, map_sub]; abel
          have h4 : tl l = tl l0 + tot κ τ (scl κ τ t d) := by
            funext j
            rw [Pi.add_apply, tot_scl, hd]
            simp only [htl, Pi.sub_apply]; ring
          have h5 : A (e d) = B w (tot κ τ (scl κ τ t d)) := by
            change e (scl κ τ t (e.symm (e d))) = _
            rw [e.symm_apply_apply]; rfl
          rw [h3, h4, map_add, map_add, h5]; abel
        ext z
        constructor
        · rintro ⟨l, ⟨h1, h2⟩, rfl⟩
          have h3 := hsc (s := t⁻¹) (fun i => inv_pos.mpr (ht i)) h1 h2
          have h4 : t⁻¹ * t = 1 := by funext i; exact inv_mul_cancel₀ (ht i).ne'
          refine ⟨_, ⟨_, ⟨_, ⟨h3.1, h3.2.trans h4⟩, rfl⟩, rfl⟩, ?_⟩
          refine (key _ h3.1 (h3.2.trans h4)).trans ?_
          congr 1
          funext j
          simp only [htl, Pi.inv_apply]
          rw [← mul_assoc, mul_inv_cancel₀ (ht _).ne', one_mul]
        · rintro ⟨_, ⟨_, ⟨l, ⟨h1, h2⟩, rfl⟩, rfl⟩, rfl⟩
          have h3 := hsc ht h1 h2
          exact ⟨_, ⟨h3.1, h3.2.trans (mul_one _)⟩, (key l h1 h2).symm⟩
      rw [hU, image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap, hdet,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
        abs_of_pos (Finset.prod_pos fun i _ => pow_pos (ht i) _), mul_comm]
    · rw [← e.finrank_eq, Module.finrank_pi_fintype]
  · have hz : ∀ s : Fin k → ℝ, μ (U κ w τ s) = 0 := by
      intro s
      by_cases hs : ∃ l, Sup τ l ∧ col κ l = s
      · obtain ⟨l, h1, h2⟩ := hs
        have hsub : U κ w τ s ⊆ (fun z => B w l + z) '' (LinearMap.range B' : Set Z) := by
          rintro _ ⟨m, ⟨h3, h4⟩, rfl⟩
          obtain ⟨d, hd⟩ := hdiff h1 h2 h3 h4
          refine ⟨B' d, ⟨d, rfl⟩, ?_⟩
          change B w l + B w (tot κ τ d) = _
          rw [hd, map_sub]; abel
        refine measure_mono_null hsub ?_
        rw [image_add_left, measure_preimage_add]
        exact Measure.addHaar_submodule μ _ fun h => hsurj (LinearMap.range_eq_top.mp h)
      · have : U κ w τ s = ∅ := by
          rw [U, image_eq_empty, eq_empty_iff_forall_notMem]; exact fun l hl => hs ⟨l, hl⟩
        rw [this, measure_empty]
    rw [hz, hz]
    exact ⟨by simp, fun h => absurd rfl h⟩

lemma U_convex (τ : Finset I) (t : Fin k → ℝ) : Convex ℝ (U κ w τ t) := by
  refine Convex.linear_image ?_ (B w)
  rintro x ⟨⟨x1, x2⟩, x3⟩ y ⟨⟨y1, y2⟩, y3⟩ a b ha hb hab
  refine ⟨⟨fun j hj => ?_, fun j hj => ?_⟩, ?_⟩
  · have := x1 j hj
    have := y1 j hj
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha
    · have : b = 1 := by linarith
      subst this; simpa
    · have := mul_pos ha (x1 j hj)
      have := mul_nonneg hb (y1 j hj).le
      linarith
  · simp [x2 j hj, y2 j hj]
  · rw [map_add, map_smul, map_smul, x3, y3, ← add_smul, hab, one_smul]

open Classical in
/-- the volume is a sum of monomials with nonnegative coefficients -/
lemma vol_cells (c : I → ℝ) (t : Fin k → ℝ) (ht : ∀ i, 0 < t i) :
    (μ (ZZ κ w t)).toReal = ∑ τ ∈ Finset.univ.filter (fun τ => Cell κ w c τ),
      (μ (U κ w τ 1)).toReal * ∏ i, t i ^ Module.finrank ℝ (X κ τ i) := by
  have hU : ZZ κ w t = ⋃ τ ∈ Finset.univ.filter (fun τ => Cell κ w c τ), U κ w τ t := by
    ext z
    simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    constructor
    · intro hz
      obtain ⟨l, h1, h2, h3, h4⟩ := exists_opt κ w c t hz
      exact ⟨_, fun m hm => opt_transfer κ w (sup_support h1) hm h4, l, ⟨sup_support h1, h2⟩, h3⟩
    · rintro ⟨τ, _, l, ⟨h1, h2⟩, h3⟩
      exact ⟨l, ⟨h1.nonneg, h2⟩, h3⟩
  have hd : Set.Pairwise (↑(Finset.univ.filter (fun τ => Cell κ w c τ)) : Set (Finset I))
      (Function.onFun (AEDisjoint μ) fun τ => U κ w τ t) := by
    intro τ hτ σ hσ hne
    apply Disjoint.aedisjoint
    rw [Set.disjoint_left]
    rintro z ⟨l, ⟨h1, h2⟩, h3⟩ ⟨m, ⟨h4, h5⟩, h6⟩
    have hτ := (Finset.mem_filter.mp (Finset.mem_coe.mp hτ)).2
    have hσ := (Finset.mem_filter.mp (Finset.mem_coe.mp hσ)).2
    have := opt_unique κ w h1.nonneg h4.nonneg (hτ _ h1) (hσ _ h4) (h5.trans h2.symm)
      (h6.trans h3.symm)
    subst this
    apply hne
    ext j
    constructor
    · intro hj; by_contra hj'; exact (h1.1 j hj).ne' (h4.2 j hj')
    · intro hj; by_contra hj'; exact (h4.1 j hj).ne' (h1.2 j hj')
  have hfin : ∀ τ, μ (U κ w τ t) ≠ ⊤ := by
    intro τ
    have hb : Bornology.IsBounded {l : I → ℝ | Sup τ l ∧ col κ l = t} := by
      refine (isCompact_Icc (a := (0 : I → ℝ)) (b := fun j => t (κ j))).isBounded.subset ?_
      rintro l ⟨a1, a2⟩
      refine ⟨a1.nonneg, fun j => ?_⟩
      rw [← a2]
      change l j ≤ col κ l (κ j)
      rw [col_apply]
      exact Finset.single_le_sum (f := l) (fun i _ => a1.nonneg i) (by simp)
    have hK := hb.isCompact_closure.image (B w).continuous_of_finiteDimensional
    exact ((measure_mono (image_mono subset_closure)).trans_lt hK.measure_lt_top).ne
  rw [hU, measure_biUnion_finset₀ hd fun τ _ => (U_convex κ w τ t).nullMeasurableSet μ,
    ENNReal.toReal_sum fun τ _ => hfin τ]
  exact Finset.sum_congr rfl fun τ hτ => (U_scale κ μ w (Finset.mem_filter.mp hτ).2 ht).1

end Cells

section Bodies

variable {m n : ℕ}

section Poly
open Polynomial

lemma pw_eq (n d s : ℕ) : projectionWeight n d s =
    (Lagrange.basis (Finset.Icc 1 (n+1)) (fun j : ℕ => (j : ℝ)) s).coeff d := by
  unfold projectionWeight Lagrange.basis Lagrange.basisDivisor
  simp only [mul_comm]

/-- the weights extract a coefficient -/
lemma pw_coeff (n d : ℕ) (q : ℝ[X]) (hq : q.natDegree ≤ n) :
    ∑ s : Fin (n+1), projectionWeight n d (s.val+1) * q.eval (((s.val+1 : ℕ) : ℝ)) = q.coeff d := by
  have hdeg : q.degree < (Finset.Icc 1 (n+1)).card := by
    rw [Nat.card_Icc]
    refine lt_of_le_of_lt degree_le_natDegree ?_
    exact_mod_cast (by omega : q.natDegree < n + 1 + 1 - 1)
  have h := Lagrange.eq_interpolate (s := Finset.Icc 1 (n+1)) (v := fun j : ℕ => (j : ℝ))
    (fun a _ b _ hab => Nat.cast_injective hab) hdeg
  conv_rhs => rw [h, Lagrange.interpolate_apply, finset_sum_coeff]
  rw [Fin.sum_univ_eq_sum_range (fun s => projectionWeight n d (s+1) * q.eval (((s+1 : ℕ) : ℝ)))]
  rw [← Finset.sum_image (s := Finset.range (n+1)) (g := fun s => s + 1)
    (f := fun s => projectionWeight n d s * q.eval ((s : ℕ) : ℝ))
    (fun a _ b _ hab => by simpa using hab)]
  have : (Finset.range (n+1)).image (fun s => s + 1) = Finset.Icc 1 (n+1) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨a, ha, rfl⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨j - 1, by omega, by omega⟩
  rw [this]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [coeff_C_mul, pw_eq, mul_comm]

end Poly

/-- the translation set -/
def TS (A : Set (Space n)) (l : List (Set (Space n))) : Set (Fin l.length → Space n) :=
  {z | ∃ x ∈ A, ∀ i, x - z i ∈ l.get i}

lemma rtv_cons (A : Set (Space n)) (l : List (Set (Space n))) :
    relativeTranslationVolume (A :: l) = (volume (TS A l)).toReal := rfl

/-- the scalar product as an iterated sum -/
noncomputable def S : List (Factor n) → (List (Set (Space n)) → ℝ) → ℝ
  | [], φ => φ []
  | p :: L, φ => ∑ s : Fin (n+1), projectionWeight n p.1 (s.val+1) *
      S L (fun l => φ ((((s.val+1 : ℕ) : ℝ) • p.2) :: l))

lemma sum_S (L : List (Factor n)) : ∀ φ : List (Set (Space n)) → ℝ,
    ∑ t : Fin L.length → Fin (n+1),
      (∏ i : Fin L.length, projectionWeight n (L.get i).1 ((t i).val+1)) *
        φ (List.ofFn fun i : Fin L.length => (((t i).val+1 : ℕ) : ℝ) • (L.get i).2) = S L φ := by
  induction L with
  | nil =>
    intro φ
    change ∑ t : Fin 0 → Fin (n+1), (∏ i : Fin 0, _) * φ [] = φ []
    simp
  | cons p L ih =>
    intro φ
    change ∑ t : Fin (L.length + 1) → Fin (n+1), _ = _
    rw [← (Fin.consEquiv (fun _ : Fin (L.length + 1) => Fin (n+1))).sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← mul_assoc]
    congr 1
    · exact Fin.prod_univ_succ _
    · exact congrArg φ (List.ofFn_succ)

lemma sp_eq (L : List (Factor n)) : scalarProduct L = S L relativeTranslationVolume :=
  sum_S L _

section Hull
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
lemma mem_smul_hull {S : Finset Z} (hS : S.Nonempty) {c : ℝ} (hc : 0 ≤ c) (x : Z) :
    x ∈ c • convexHull ℝ (S : Set Z) ↔
      ∃ w : Z → ℝ, (∀ y ∈ S, 0 ≤ w y) ∧ ∑ y ∈ S, w y = c ∧ ∑ y ∈ S, w y • y = x := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨w, h1, h2, h3⟩ := Finset.mem_convexHull'.mp hy
    refine ⟨fun y => c * w y, fun y hy => mul_nonneg hc (h1 y hy), ?_, ?_⟩
    · rw [← Finset.mul_sum, h2, mul_one]
    · simp_rw [mul_smul]
      rw [← Finset.smul_sum, h3]
  · rintro ⟨w, h1, h2, rfl⟩
    rcases hc.eq_or_lt with rfl | hc
    · have h0 : ∀ y ∈ S, w y = 0 := (Finset.sum_eq_zero_iff_of_nonneg h1).mp h2
      rw [Finset.sum_eq_zero fun y hy => by rw [h0 y hy, zero_smul]]
      obtain ⟨y, hy⟩ := hS
      exact ⟨y, subset_convexHull ℝ _ hy, zero_smul _ _⟩
    · refine ⟨∑ y ∈ S, (w y / c) • y, Finset.mem_convexHull'.mpr ⟨fun y => w y / c,
        fun y hy => div_nonneg (h1 y hy) hc.le, ?_, rfl⟩, ?_⟩
      · rw [← Finset.sum_div, h2, div_self hc.ne']
      · change c • _ = _
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [smul_smul, mul_div_cancel₀ _ hc.ne']

end Hull


lemma pw_mono (n d e : ℕ) (he : e ≤ n) :
    ∑ s : Fin (n+1), projectionWeight n d (s.val+1) * (((s.val+1 : ℕ) : ℝ)) ^ e =
      if d = e then 1 else 0 := by
  have h := pw_coeff n d (Polynomial.X ^ e) (by rw [Polynomial.natDegree_X_pow]; exact he)
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_X_pow] at h
  exact h

lemma S_ofFn : ∀ (m : ℕ) (f : Fin m → Factor n) (φ : List (Set (Space n)) → ℝ),
    S (List.ofFn f) φ = ∑ t : Fin m → Fin (n+1),
      (∏ i, projectionWeight n (f i).1 ((t i).val+1)) *
        φ (List.ofFn fun i => (((t i).val+1 : ℕ) : ℝ) • (f i).2) := by
  intro m
  induction m with
  | zero => intro f φ; simp [S]
  | succ m ih =>
    intro f φ
    rw [List.ofFn_succ, ← (Fin.consEquiv (fun _ : Fin (m + 1) => Fin (n+1))).sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← mul_assoc]
    congr 1
    · rw [Fin.prod_univ_succ]; rfl
    · refine congrArg φ ?_
      rw [List.ofFn_succ]; rfl

/-- differences with the first point -/
def Phi (m n : ℕ) : (Fin (m+1) → Space n) →ₗ[ℝ] (Fin m → Space n) :=
  LinearMap.pi fun i => LinearMap.proj (R := ℝ) (φ := fun _ : Fin (m+1) => Space n) 0 -
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin (m+1) => Space n) i.succ

lemma Phi_apply (y : Fin (m+1) → Space n) (i : Fin m) : Phi m n y i = y 0 - y i.succ := rfl

lemma rtv_ofFn (C : Fin (m+1) → Set (Space n)) :
    relativeTranslationVolume (List.ofFn C) = (volume (Phi m n '' univ.pi C)).toReal := by
  rw [List.ofFn_succ, rtv_cons]
  set g : Fin m → Set (Space n) := fun i => C i.succ with hg
  set e : Fin (List.ofFn g).length ≃ Fin m := finCongr List.length_ofFn with he
  have hget : ∀ i, (List.ofFn g).get i = g (e i) := fun i => List.get_ofFn g i
  have h : (MeasurableEquiv.arrowCongr' e (MeasurableEquiv.refl (Space n))) ⁻¹'
      (Phi m n '' univ.pi C) = TS (C 0) (List.ofFn g) := by
    ext z
    constructor
    · rintro ⟨y, hy, h⟩
      refine ⟨y 0, hy 0 (mem_univ _), fun i => ?_⟩
      have h1 : y 0 - y (e i).succ = z (e.symm (e i)) := congrFun h (e i)
      rw [e.symm_apply_apply] at h1
      rw [hget, ← h1, sub_sub_cancel]
      exact hy _ (mem_univ _)
    · rintro ⟨x, hx, h⟩
      refine ⟨Fin.cons x fun i => x - z (e.symm i), ?_, ?_⟩
      · intro i _
        refine Fin.cases ?_ (fun j => ?_) i
        · exact hx
        · have := h (e.symm j)
          rw [hget, e.apply_symm_apply] at this
          exact this
      · funext i
        change x - (x - z (e.symm i)) = z (e.symm i)
        exact sub_sub_cancel _ _
  rw [← h]
  exact congrArg ENNReal.toReal ((volume_preserving_arrowCongr' e (MeasurableEquiv.refl (Space n))
    (MeasurePreserving.id _)).measure_preimage_equiv _)

lemma Phi_single (y : Fin (m+1) → Space n) :
    Phi m n y = ∑ i, Phi m n (Pi.single i (y i)) := by
  rw [← map_sum, Finset.univ_sum_single]

/-- the functional of a conormal -/
def dl (u : Space n) : Space n →ₗ[ℝ] ℝ where
  toFun := dot u
  map_add' x y := by simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

lemma ker_finrank {u : Space n} (hu : u ≠ 0) : Module.finrank ℝ (LinearMap.ker (dl u)) = n - 1 := by
  have hs : Function.Surjective (dl u) := by
    apply LinearMap.surjective
    intro h
    apply hu
    have h1 : dot u u = 0 := congrArg (fun f => f u) h
    simp only [dot] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (u i)).mp h1
    funext i
    exact mul_self_eq_zero.mp (h2 i (Finset.mem_univ _))
  have h := LinearMap.finrank_range_add_finrank_ker (dl u)
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
  omega

/-- the exposed face -/
def Fa (K : Set (Space n)) (u : Space n) (a : ℝ) : Set (Space n) := {x ∈ K | dot u x = a}

lemma face_span {K : Set (Space n)} {u : Space n} {a : ℝ} (hu : u ≠ 0)
    (h : Module.finrank ℝ (affineSpan ℝ (Fa K u a)).direction = n - 1) :
    vectorSpan ℝ (Fa K u a) = LinearMap.ker (dl u) := by
  rw [direction_affineSpan] at h
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have h1 : dl u x = a := hx.2
    have h2 : dl u y = a := hy.2
    simp only [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub, map_sub, h1, h2, sub_self]
  · rw [h, ker_finrank hu]

/-- the facet cell has positive volume -/
lemma facet_vol {C : Fin (m+1) → Set (Space (m+1))} (hC : ∀ i, IsCompact (C i))
    (hCc : ∀ i, Convex ℝ (C i)) {u : Fin (m+1) → Space (m+1)} {a : Fin (m+1) → ℝ}
    (hu : LinearIndependent ℝ u) (hne : ∀ i, (Fa (C i) (u i) (a i)).Nonempty)
    (hr : ∀ i, Module.finrank ℝ (affineSpan ℝ (Fa (C i) (u i) (a i))).direction = m + 1 - 1) :
    volume (Phi m (m+1) '' univ.pi fun i => Fa (C i) (u i) (a i)) ≠ 0 := by
  classical
  set W := Phi m (m+1) '' univ.pi fun i => Fa (C i) (u i) (a i) with hW
  choose y0 hy0 using hne
  have hWc : Convex ℝ W := by
    refine Convex.linear_image (convex_pi fun i _ => ?_) _
    intro x hx y hy p q hp hq hpq
    refine ⟨hCc i hx.1 hy.1 hp hq hpq, ?_⟩
    have h1 : dl (u i) x = a i := hx.2
    have h2 : dl (u i) y = a i := hy.2
    change dl (u i) (p • x + q • y) = a i
    rw [map_add, map_smul, map_smul, h1, h2, ← add_smul, hpq, one_smul]
  have hWn : W.Nonempty := ⟨_, y0, fun i _ => hy0 i, rfl⟩
  have hsing : ∀ i, ∀ v ∈ LinearMap.ker (dl (u i)),
      Phi m (m+1) (Pi.single i v) ∈ vectorSpan ℝ W := by
    intro i v hv
    rw [← face_span (hu.ne_zero i) (hr i), vectorSpan_def] at hv
    have hle : Submodule.span ℝ (Fa (C i) (u i) (a i) -ᵥ Fa (C i) (u i) (a i)) ≤
        (vectorSpan ℝ W).comap ((Phi m (m+1)).comp
          (LinearMap.single ℝ (fun _ : Fin (m+1) => Space (m+1)) i)) := by
      rw [Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      have hup : ∀ x ∈ Fa (C i) (u i) (a i), Phi m (m+1) (Function.update y0 i x) ∈ W := by
        intro x hx
        refine ⟨_, fun j _ => ?_, rfl⟩
        by_cases hj : j = i
        · subst hj; rw [Function.update_self]; exact hx
        · rw [Function.update_of_ne hj]; exact hy0 j
      have h1 := vsub_mem_vectorSpan ℝ (hup x hx) (hup y hy)
      rw [vsub_eq_sub, ← map_sub] at h1
      have h2 : Function.update y0 i x - Function.update y0 i y = Pi.single i (x - y) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
      rw [h2] at h1
      exact h1
    exact hle hv
  have htop : vectorSpan ℝ W = ⊤ := by
    rw [eq_top_iff]
    intro z _
    set A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := Matrix.of u with hA
    have hAu : IsUnit A := Matrix.linearIndependent_rows_iff_isUnit.mp hu
    set r : Fin (m+1) → ℝ := Fin.cons 0 fun i => dot (u i.succ) (z i) with hrr
    set x : Space (m+1) := A⁻¹.mulVec r with hx
    have hAx : A.mulVec x = r := by
      rw [hx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hAu),
        Matrix.one_mulVec]
    have hd : ∀ i, dot (u i) x = r i := fun i => congrFun hAx i
    set y : Fin (m+1) → Space (m+1) := Fin.cons x fun i => x - z i with hy
    have hz : z = Phi m (m+1) y := by
      funext i
      change z i = x - (x - z i)
      rw [sub_sub_cancel]
    rw [hz, Phi_single]
    refine Submodule.sum_mem _ fun i _ => hsing i _ ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hd 0
    · change dl (u j.succ) (x - z j) = 0
      rw [map_sub]
      have h1 : dl (u j.succ) x = dl (u j.succ) (z j) := hd j.succ
      rw [h1, sub_self]
  have hint : (interior W).Nonempty := by
    rw [hWc.interior_nonempty_iff_affineSpan_eq_top]
    rw [← AffineSubspace.direction_eq_top_iff_of_nonempty ((affineSpan_nonempty ℝ).mpr hWn),
      direction_affineSpan, htop]
  exact ((isOpen_interior.measure_pos volume hint).trans_le (measure_mono interior_subset)).ne'

lemma hull_mem {T : Finset (Space n)} (hT : T.Nonempty) {c : ℝ} (hc : 0 < c) (x : Space n) :
    x ∈ c • convexHull ℝ (T : Set (Space n)) ↔
      ∃ g : T → ℝ, (∀ s, 0 ≤ g s) ∧ ∑ s, g s = c ∧ ∑ s, g s • (s : Space n) = x := by
  classical
  rw [mem_smul_hull hT hc.le]
  constructor
  · rintro ⟨w, h1, h2, h3⟩
    refine ⟨fun s => w s, fun s => h1 s s.2, ?_, ?_⟩
    · rw [← h2]; exact Finset.sum_coe_sort T w
    · rw [← h3]; exact Finset.sum_coe_sort T fun s => w s • s
  · rintro ⟨g, h1, h2, h3⟩
    refine ⟨fun y => if h : y ∈ T then g ⟨y, h⟩ else 0, fun y hy => ?_, ?_, ?_⟩
    · change 0 ≤ dite _ _ _
      rw [dif_pos hy]; exact h1 _
    · rw [← h2, ← Finset.sum_coe_sort T]
      exact Finset.sum_congr rfl fun s _ => by simp
    · rw [← h3, ← Finset.sum_coe_sort T fun y => (if h : y ∈ T then g ⟨y, h⟩ else 0) • y]
      exact Finset.sum_congr rfl fun s _ => by simp

variable (T : Fin (m+1) → Finset (Space n))

/-- all vertices of all bodies -/
abbrev Ix := Σ i : Fin (m+1), T i

/-- colour of a vertex -/
def ka (j : Ix T) : Fin (m+1) := j.1

/-- vector of a vertex -/
noncomputable def ww (j : Ix T) : Fin m → Space n := Phi m n (Pi.single j.1 (j.2 : Space n))

open Classical in
lemma col_ka (l : Ix T → ℝ) (i : Fin (m+1)) : col (ka T) l i = ∑ s : T i, l ⟨i, s⟩ := by
  rw [col_apply, Finset.sum_filter, Fintype.sum_sigma, Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun s _ => if_pos rfl
  · intro i' _ h
    exact Finset.sum_eq_zero fun s _ => if_neg h
  · intro h; exact absurd (Finset.mem_univ _) h

open Classical in
lemma B_ww (l : Ix T → ℝ) :
    B (ww T) l = Phi m n (fun i => ∑ s : T i, l ⟨i, s⟩ • (s : Space n)) := by
  rw [B_apply, Phi_single, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : Pi.single i (∑ s : T i, l ⟨i, s⟩ • (s : Space n)) =
      ∑ s : T i, l ⟨i, s⟩ • (Pi.single i (s : Space n) : Fin (m+1) → Space n) := by
    rw [← LinearMap.single_apply (R := ℝ) (φ := fun _ : Fin (m+1) => Space n), map_sum]
    exact Finset.sum_congr rfl fun s _ => map_smul _ _ _
  rw [this, map_sum]
  exact Finset.sum_congr rfl fun s _ => (map_smul _ _ _).symm

open Classical in
lemma ZZ_eq (hT : ∀ i, (T i).Nonempty) {t : Fin (m+1) → ℝ} (ht : ∀ i, 0 < t i) :
    ZZ (ka T) (ww T) t =
      Phi m n '' univ.pi fun i => t i • convexHull ℝ (T i : Set (Space n)) := by
  ext z
  constructor
  · rintro ⟨l, ⟨h1, h2⟩, rfl⟩
    refine ⟨_, fun i _ => ?_, (B_ww T l).symm⟩
    exact (hull_mem (hT i) (ht i) _).mpr ⟨fun s => l ⟨i, s⟩, fun s => h1 _, by
      rw [← col_ka, h2], rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have h := fun i => (hull_mem (hT i) (ht i) _).mp (hy i (mem_univ i))
    choose g h1 h2 h3 using h
    refine ⟨fun j => g j.1 j.2, ⟨fun j => h1 _ _, ?_⟩, ?_⟩
    · funext i; rw [col_ka]; exact h2 i
    · rw [B_ww]
      congr 1
      funext i; exact h3 i

end Bodies



/-! ### Volume of a product of facets -/

section FaceVol
variable {m : ℕ}

def prism {n : ℕ} (F : Set (Space n)) (a : Space n) : Set (Space n) :=
  {y | ∃ x ∈ F, ∃ t ∈ Icc (0 : ℝ) 1, y = x + t • a}

lemma face_vol (F : Fin (m+1) → Set (Space (m+1))) (hF : ∀ i, IsCompact (F i))
    (a : Fin (m+1) → Space (m+1)) (lv : Fin (m+1) → ℝ) (hlv : ∀ i, ∀ x ∈ F i, dl (a i) x = lv i)
    (ha : ∀ i, dl (a i) (a i) = 1) (hdet : (Matrix.of a).det ≠ 0) :
    (volume (Phi m (m+1) '' univ.pi F)).toReal =
      |(Matrix.of a).det| * ∏ i, (volume (prism (F i) (a i))).toReal := by
  set K := Phi m (m+1) '' univ.pi F with hK
  have hKc : IsCompact K := (isCompact_univ_pi hF).image (Phi m (m+1)).continuous_of_finiteDimensional
  set N : Space (m+1) →ₗ[ℝ] Space (m+1) := Matrix.toLin' (Matrix.of a) with hN
  have hNi : ∀ x i, N x i = dl (a i) x := fun x i => by
    rw [hN, Matrix.toLin'_apply]; rfl
  have hNdet : LinearMap.det N ≠ 0 := by rw [hN, LinearMap.det_toLin']; exact hdet
  have hN0 : ∀ x, (∀ i, dl (a i) x = 0) → x = 0 := by
    intro x hx
    have h1 : N x = 0 := by funext i; rw [hNi]; exact hx i
    exact (LinearMap.equivOfDetNeZero N hNdet).injective (by simpa using h1)
  let sh : (Fin m → Space (m+1)) → Space (m+1) := fun z =>
    Fin.cons (lv 0) fun i => dl (a i.succ) (z i) + lv i.succ
  let psi : Space (m+1) → (Fin m → Space (m+1)) := fun t => Phi m (m+1) fun i => t i • a i
  set C : Set (Space (m+1) × (Fin m → Space (m+1))) :=
    {p | p.1 ∈ Icc (0 : Space (m+1)) 1 ∧ p.2 - psi p.1 ∈ K} with hC
  have hpsi : Continuous psi :=
    (Phi m (m+1)).continuous_of_finiteDimensional.comp (by fun_prop)
  have hCm : MeasurableSet C := by
    refine IsClosed.measurableSet ?_
    exact (isClosed_Icc.preimage continuous_fst).inter
      (hKc.isClosed.preimage (continuous_snd.sub (hpsi.comp continuous_fst)))
  set R' : Set (Space (m+1) × (Fin m → Space (m+1))) :=
    prism (F 0) (a 0) ×ˢ univ.pi fun i => prism (F i.succ) (a i.succ) with hR'
  set R : Set (Space (m+1) × (Fin m → Space (m+1))) :=
    {p | p.1 ∈ prism (F 0) (a 0) ∧ ∀ i, p.1 - p.2 i ∈ prism (F i.succ) (a i.succ)} with hR
  have hprc : ∀ i, IsCompact (prism (F i) (a i)) := by
    intro i
    have : prism (F i) (a i) = (fun p : Space (m+1) × ℝ => p.1 + p.2 • a i) '' (F i ×ˢ Icc (0 : ℝ) 1) := by
      ext y
      constructor
      · rintro ⟨x, hx, t, ht, rfl⟩; exact ⟨(x, t), ⟨hx, ht⟩, rfl⟩
      · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩; exact ⟨x, hx, t, ht, rfl⟩
    rw [this]
    exact ((hF i).prod isCompact_Icc).image (by fun_prop)
  have hR'm : MeasurableSet R' :=
    (hprc 0).measurableSet.prod (MeasurableSet.univ_pi fun i => (hprc i.succ).measurableSet)
  have hlin : ∀ i x t, dl (a i) (x + t • a i) = dl (a i) x + t := fun i x t => by
    rw [map_add, map_smul, ha, smul_eq_mul, mul_one]
  have hRC : ∀ x z, (x, z) ∈ R ↔ (N x - sh z, z) ∈ C := by
    intro x z
    have ht0 : (N x - sh z) 0 = dl (a 0) x - lv 0 := by
      rw [Pi.sub_apply, hNi]; rfl
    have hts : ∀ i : Fin m, (N x - sh z) i.succ = dl (a i.succ) (x - z i) - lv i.succ := fun i => by
      rw [Pi.sub_apply, hNi, map_sub]
      show _ - (dl (a i.succ) (z i) + lv i.succ) = _
      ring
    constructor
    · rintro ⟨⟨x0, hx0, t0, ht0', hx⟩, h⟩
      choose y hy t ht hyt using h
      have hx : x = x0 + t0 • a 0 := hx
      have hyt : ∀ i, x - z i = y i + t i • a i.succ := hyt
      have e0 : (N x - sh z) 0 = t0 := by rw [ht0, hx, hlin, hlv 0 x0 hx0]; ring
      have es : ∀ i : Fin m, (N x - sh z) i.succ = t i := fun i => by
        rw [hts, hyt, hlin, hlv _ _ (hy i)]; ring
      refine ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩
      · refine Fin.cases ?_ (fun i => ?_) i
        · show 0 ≤ (N x - sh z) 0; rw [e0]; exact ht0'.1
        · show 0 ≤ (N x - sh z) i.succ; rw [es]; exact (ht i).1
      · refine Fin.cases ?_ (fun i => ?_) i
        · show (N x - sh z) 0 ≤ 1; rw [e0]; exact ht0'.2
        · show (N x - sh z) i.succ ≤ 1; rw [es]; exact (ht i).2
      · refine ⟨Fin.cons x0 y, fun i _ => ?_, ?_⟩
        · refine Fin.cases ?_ (fun i => ?_) i
          · exact hx0
          · exact hy i
        · funext i
          rw [Phi_apply]
          show x0 - y i = z i - ((N x - sh z) 0 • a 0 - (N x - sh z) i.succ • a i.succ)
          rw [e0, es]
          have h1 : z i = x - (y i + t i • a i.succ) := by rw [← hyt i]; abel
          rw [h1, hx]; abel
    · rintro ⟨⟨h0, h1⟩, y, hy, hyz⟩
      set t := N x - sh z with ht
      have hyz' : ∀ i : Fin m, y 0 - y i.succ = z i - (t 0 • a 0 - t i.succ • a i.succ) :=
        fun i => congrFun hyz i
      have hδ : x - t 0 • a 0 - y 0 = 0 := by
        apply hN0
        intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · rw [map_sub, map_sub, map_smul, ha, hlv 0 _ (hy 0 (mem_univ _)), smul_eq_mul, ht0]; ring
        · have e1 : x - t 0 • a 0 - y 0 = x - z i - t i.succ • a i.succ - y i.succ := by
            have : z i = y 0 - y i.succ + (t 0 • a 0 - t i.succ • a i.succ) := by rw [hyz' i]; abel
            rw [this]; abel
          rw [e1, map_sub, map_sub, map_smul, ha, hlv _ _ (hy i.succ (mem_univ _)), smul_eq_mul, hts]
          ring
      have hx0 : x = y 0 + t 0 • a 0 := by
        have := sub_eq_zero.1 hδ; rw [← this]; abel
      refine ⟨⟨y 0, hy 0 (mem_univ _), t 0, ⟨h0 0, h1 0⟩, hx0⟩, fun i => ?_⟩
      refine ⟨y i.succ, hy _ (mem_univ _), t i.succ, ⟨h0 i.succ, h1 i.succ⟩, ?_⟩
      show x - z i = _
      have : z i = y 0 - y i.succ + (t 0 • a 0 - t i.succ • a i.succ) := by rw [hyz' i]; abel
      rw [this]
      nth_rewrite 1 [hx0]
      abel
  have hRm : MeasurableSet R := by
    have : R = (fun p : Space (m+1) × (Fin m → Space (m+1)) => (p.1, fun i => p.1 - p.2 i)) ⁻¹' R' := by
      ext p
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun i _ => h2 i⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun i => h2 i (mem_univ i)⟩
    rw [this]
    exact (by fun_prop : Measurable fun p : Space (m+1) × (Fin m → Space (m+1)) =>
      (p.1, fun i => p.1 - p.2 i)) hR'm
  have hv1 : volume R = volume R' := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hRm, Measure.prod_apply hR'm]
    refine lintegral_congr fun x => ?_
    have h := MeasurePreserving.measure_preimage_equiv
      (f := MeasurableEquiv.subLeft (fun _ : Fin m => x))
      (Measure.measurePreserving_sub_left (volume : Measure (Fin m → Space (m+1))) (fun _ => x))
      (Prod.mk x ⁻¹' R')
    rw [← h]
    congr 1
    ext z
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun i _ => h2 i⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun i => h2 i (mem_univ i)⟩
  have hv2 : volume R = ENNReal.ofReal |(LinearMap.det N)⁻¹| * volume C := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hRm, Measure.prod_apply_symm hCm,
      ← lintegral_const_mul _ (measurable_measure_prodMk_right hCm)]
    refine lintegral_congr fun z => ?_
    have : (fun x => (x, z)) ⁻¹' R = N ⁻¹' ((fun t => t - sh z) ⁻¹' ((fun x => (x, z)) ⁻¹' C)) := by
      ext x; exact hRC x z
    have hs : ∀ (v : Space (m+1)) (A : Set (Space (m+1))),
        volume ((fun t => t - v) ⁻¹' A) = volume A := fun v A => by
      simp only [sub_eq_add_neg]; exact measure_preimage_add_right _ _ _
    rw [this, Measure.addHaar_preimage_linearMap _ hNdet, hs]
  have hv3 : volume C = volume K := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hCm]
    have : ∀ t : Space (m+1), volume (Prod.mk t ⁻¹' C) =
        (Icc (0 : Space (m+1)) 1).indicator (fun _ => volume K) t := by
      intro t
      by_cases ht : t ∈ Icc (0 : Space (m+1)) 1
      · rw [indicator_of_mem ht]
        have : Prod.mk t ⁻¹' C = (fun z => z - psi t) ⁻¹' K := by
          ext z; exact ⟨fun h => h.2, fun h => ⟨ht, h⟩⟩
        rw [this]
        simp only [sub_eq_add_neg]
        exact measure_preimage_add_right _ _ _
      · rw [indicator_of_notMem ht]
        have : Prod.mk t ⁻¹' C = ∅ := by
          ext z; exact ⟨fun h => (ht h.1).elim, fun h => h.elim⟩
        rw [this, measure_empty]
    rw [lintegral_congr this, lintegral_indicator measurableSet_Icc, setLIntegral_const,
      Real.volume_Icc_pi]
    simp
  have hv4 : volume R' = ∏ i, volume (prism (F i) (a i)) := by
    rw [Measure.volume_eq_prod, hR', Measure.prod_prod, volume_pi_pi, Fin.prod_univ_succ]
  have hfin : ∏ i, (volume (prism (F i) (a i))).toReal =
      |((Matrix.of a).det)⁻¹| * (volume K).toReal := by
    rw [← ENNReal.toReal_prod, ← hv4, ← hv1, hv2, hv3, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), hN, LinearMap.det_toLin']
  rw [hfin, ← mul_assoc, ← abs_mul, mul_inv_cancel₀ hdet, abs_one, one_mul]

end FaceVol
/-! ### Cells and facets -/

section Main
variable {m : ℕ} (T : Fin (m+1) → Finset (Space (m+1)))

/-- the face of `K` exposed by `b` -/
def Ex {n : ℕ} (K : Set (Space n)) (b : Space n) : Set (Space n) :=
  {x | x ∈ K ∧ ∀ z ∈ K, dl b z ≤ dl b x}

/-- cost of a vertex: `-ξ` on the first body -/
noncomputable def cst (ξ : Space (m+1)) (j : Ix T) : ℝ := if j.1 = 0 then -dl ξ j.2 else 0

noncomputable def YY (l : Ix T → ℝ) (i : Fin (m+1)) : Space (m+1) :=
  ∑ s : T i, l ⟨i, s⟩ • (s : Space (m+1))

lemma dl_YY (b : Space (m+1)) (l : Ix T → ℝ) (i : Fin (m+1)) :
    dl b (YY T l i) = ∑ s : T i, l ⟨i, s⟩ * dl b (s : Space (m+1)) := by
  unfold YY
  rw [map_sum]; exact Finset.sum_congr rfl fun s _ => by rw [map_smul, smul_eq_mul]

lemma cost_YY (ξ : Space (m+1)) (l : Ix T → ℝ) :
    Fintype.linearCombination ℝ (cst T ξ) l = -dl ξ (YY T l 0) := by
  rw [Fintype.linearCombination_apply, Fintype.sum_sigma, Finset.sum_eq_single 0]
  · rw [dl_YY, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [cst]
  · intro i _ hi
    refine Finset.sum_eq_zero fun s _ => ?_
    simp [cst, hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- all vertices of the cell lie in the faces exposed by `b` -/
def In (b : Fin (m+1) → Space (m+1)) (τ : Finset (Ix T)) : Prop :=
  ∀ j ∈ τ, (j.2 : Space (m+1)) ∈ Ex (convexHull ℝ (T j.1 : Set (Space (m+1)))) (b j.1)

lemma mem_hullT (i : Fin (m+1)) (s : T i) :
    (s : Space (m+1)) ∈ convexHull ℝ (T i : Set (Space (m+1))) :=
  subset_convexHull ℝ _ (Finset.mem_coe.mpr s.2)

open Classical in
lemma face_cells (hT : ∀ i, (T i).Nonempty) (ξ : Space (m+1)) (b : Fin (m+1) → Space (m+1))
    (r : Fin (m+1) → ℝ) (hr : ∀ i, 0 < r i) (hξ : ∀ x, dl ξ x = ∑ i, r i * dl (b i) x) :
    Phi m (m+1) '' univ.pi (fun i => Ex (convexHull ℝ (T i : Set (Space (m+1)))) (b i)) =
      ⋃ τ ∈ (Finset.univ.filter fun τ => Cell (ka T) (ww T) (cst T ξ) τ ∧ In T b τ),
        U (ka T) (ww T) τ 1 := by
  ext z
  simp only [mem_iUnion, exists_prop, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : ∀ i, y i ∈ (1:ℝ) • convexHull ℝ (T i : Set (Space (m+1))) := fun i => by
      rw [one_smul]; exact (hy i (mem_univ i)).1
    have h := fun i => (hull_mem (hT i) one_pos _).mp (hy' i)
    choose g g1 g2 g3 using h
    set l : Ix T → ℝ := fun j => g j.1 j.2 with hl
    have l1 : ∀ j, 0 ≤ l j := fun j => g1 _ _
    have l2 : col (ka T) l = 1 := by funext i; rw [col_ka]; exact g2 i
    have lY : ∀ i, YY T l i = y i := fun i => g3 i
    have l3 : B (ww T) l = Phi m (m+1) y := by
      rw [B_ww]; congr 1; funext i; exact g3 i
    obtain ⟨l', p1, p2, p3, p4⟩ := exists_opt (ka T) (ww T) (cst T ξ) 1 (z := Phi m (m+1) y)
      ⟨l, ⟨l1, l2⟩, l3⟩
    have q2 : ∀ i, ∑ s : T i, l' ⟨i, s⟩ = 1 := fun i => by rw [← col_ka, p2]; rfl
    have p5 : dl ξ (y 0) ≤ dl ξ (YY T l' 0) := by
      by_contra h
      push Not at h
      refine p4 l l1 (l2.trans p2.symm) (l3.trans p3.symm) (Or.inl ?_)
      rw [map_sub, cost_YY, cost_YY, lY]; linarith
    have hYK : ∀ i, YY T l' i ∈ convexHull ℝ (T i : Set (Space (m+1))) := fun i => by
      have := (hull_mem (hT i) one_pos (YY T l' i)).mpr ⟨fun s => l' ⟨i, s⟩, fun s => p1 _, q2 i, rfl⟩
      rwa [one_smul] at this
    -- the two representations differ by a common translation
    have hδ : ∀ i, YY T l' i - y i = YY T l' 0 - y 0 := by
      intro i
      refine Fin.cases rfl (fun i => ?_) i
      have h1 : Phi m (m+1) (YY T l') = Phi m (m+1) y := by rw [← p3, B_ww]; rfl
      have h2 := congrFun h1 i
      rw [Phi_apply, Phi_apply] at h2
      have h3 : YY T l' i.succ = YY T l' 0 - (y 0 - y i.succ) := by rw [← h2]; abel
      rw [h3]; abel
    set δ := YY T l' 0 - y 0 with hδd
    have hle : ∀ i, dl (b i) δ ≤ 0 := fun i => by
      rw [← hδ i, map_sub]
      linarith [(hy i (mem_univ i)).2 _ (hYK i)]
    have hge : 0 ≤ ∑ i, r i * dl (b i) δ := by
      rw [← hξ, hδd, map_sub]; linarith
    have hz : ∀ i, dl (b i) δ = 0 := by
      have h1 : ∀ i ∈ Finset.univ, r i * dl (b i) δ ≤ 0 := fun i _ =>
        mul_nonpos_of_nonneg_of_nonpos (hr i).le (hle i)
      have h2 := (Finset.sum_eq_zero_iff_of_nonpos h1).1 (le_antisymm (Finset.sum_nonpos h1) hge)
      exact fun i => (mul_eq_zero.1 (h2 i (Finset.mem_univ i))).resolve_left (hr i).ne'
    refine ⟨Finset.univ.filter fun j => l' j ≠ 0, ⟨fun k hk =>
      opt_transfer (ka T) (ww T) (sup_support p1) hk p4, ?_⟩, l', ⟨sup_support p1, p2⟩, p3⟩
    rintro ⟨i, s⟩ hj
    have hj : l' ⟨i, s⟩ ≠ 0 := (Finset.mem_filter.1 hj).2
    have hM : dl (b i) (YY T l' i) = dl (b i) (y i) := by
      have := hz i
      rw [← hδ i, map_sub] at this; linarith
    have hsum : ∑ s : T i, l' ⟨i, s⟩ * (dl (b i) (y i) - dl (b i) (s : Space (m+1))) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, q2, ← dl_YY, hM]; ring
    have hnn : ∀ s ∈ (Finset.univ : Finset (T i)),
        0 ≤ l' ⟨i, s⟩ * (dl (b i) (y i) - dl (b i) (s : Space (m+1))) := fun s _ =>
      mul_nonneg (p1 _) (by linarith [(hy i (mem_univ i)).2 _ (mem_hullT T i s)])
    have h4 := ((Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum) s (Finset.mem_univ s)
    have h5 : dl (b i) (y i) - dl (b i) (s : Space (m+1)) = 0 := (mul_eq_zero.1 h4).resolve_left hj
    refine ⟨mem_hullT T i s, fun z hz => ?_⟩
    have := (hy i (mem_univ i)).2 z hz
    show dl (b i) z ≤ dl (b i) (s : Space (m+1))
    linarith
  · rintro ⟨τ, ⟨-, hin⟩, l, ⟨hl, hcol⟩, rfl⟩
    have q2 : ∀ i, ∑ s : T i, l ⟨i, s⟩ = 1 := fun i => by rw [← col_ka, hcol]; rfl
    refine ⟨YY T l, fun i _ => ⟨?_, fun z hz => ?_⟩, (B_ww T l).symm⟩
    · have := (hull_mem (hT i) one_pos (YY T l i)).mpr ⟨fun s => l ⟨i, s⟩, fun s => hl.nonneg _, q2 i, rfl⟩
      rwa [one_smul] at this
    · rw [dl_YY]
      calc dl (b i) z = ∑ s : T i, l ⟨i, s⟩ * dl (b i) z := by rw [← Finset.sum_mul, q2, one_mul]
        _ ≤ _ := by
          refine Finset.sum_le_sum fun s _ => ?_
          by_cases hs : (⟨i, s⟩ : Ix T) ∈ τ
          · exact mul_le_mul_of_nonneg_left ((hin _ hs).2 z hz) (hl.nonneg _)
          · rw [hl.2 _ hs, zero_mul, zero_mul]

lemma U_sub_ZZ (τ : Finset (Ix T)) : U (ka T) (ww T) τ 1 ⊆ ZZ (ka T) (ww T) 1 := by
  rintro z ⟨l, ⟨p1, p2⟩, p3⟩
  exact ⟨l, ⟨p1.nonneg, p2⟩, p3⟩

open Classical in
lemma U_fin (hT : ∀ i, (T i).Nonempty) (τ : Finset (Ix T)) :
    volume (U (ka T) (ww T) τ 1) ≠ ⊤ := by
  have hK : IsCompact (Phi m (m+1) '' univ.pi fun i =>
      (1 : Fin (m+1) → ℝ) i • convexHull ℝ (T i : Set (Space (m+1)))) :=
    (isCompact_univ_pi fun i => ((T i).finite_toSet.isCompact_convexHull ℝ).smul _).image
      (Phi m (m+1)).continuous_of_finiteDimensional
  rw [← ZZ_eq T hT (t := 1) fun _ => one_pos] at hK
  exact ((measure_mono (U_sub_ZZ T τ)).trans_lt hK.measure_lt_top).ne

open Classical in
lemma face_vol_cells (hT : ∀ i, (T i).Nonempty) (ξ : Space (m+1)) (b : Fin (m+1) → Space (m+1))
    (r : Fin (m+1) → ℝ) (hr : ∀ i, 0 < r i) (hξ : ∀ x, dl ξ x = ∑ i, r i * dl (b i) x) :
    (volume (Phi m (m+1) '' univ.pi
      (fun i => Ex (convexHull ℝ (T i : Set (Space (m+1)))) (b i)))).toReal =
      ∑ τ ∈ Finset.univ.filter (fun τ => Cell (ka T) (ww T) (cst T ξ) τ ∧ In T b τ),
        (volume (U (ka T) (ww T) τ 1)).toReal := by
  rw [face_cells T hT ξ b r hr hξ, measure_biUnion_finset₀, ENNReal.toReal_sum]
  · exact fun τ _ => U_fin T hT τ
  · intro τ hτ τ' hτ' hne
    refine Disjoint.aedisjoint ?_
    rw [Set.disjoint_left]
    rintro z ⟨l, ⟨h1, h2⟩, h3⟩ ⟨l', ⟨h1', h2'⟩, h3'⟩
    apply hne
    have hc := (Finset.mem_filter.1 hτ).2.1 l h1
    have hc' := (Finset.mem_filter.1 hτ').2.1 l' h1'
    have := opt_unique (ka T) (ww T) h1.nonneg h1'.nonneg hc hc' (h2'.trans h2.symm) (h3'.trans h3.symm)
    subst this
    ext j
    constructor
    · intro hj; by_contra h; exact (h1.1 j hj).ne' (h1'.2 j h)
    · intro hj; by_contra h; exact (h1'.1 j hj).ne' (h1.2 j h)
  · exact fun τ _ => (U_convex (ka T) (ww T) τ 1).nullMeasurableSet volume

/-- the direction space of a colour of a cell, in the ambient space -/
noncomputable def Dr (τ : Finset (Ix T)) (i : Fin (m+1)) : X (ka T) τ i →ₗ[ℝ] Space (m+1) :=
  (Fintype.linearCombination ℝ fun j : Ix T => (j.2 : Space (m+1))).comp (X (ka T) τ i).subtype

open Classical in
lemma YY_X (τ : Finset (Ix T)) (i : Fin (m+1)) (d : X (ka T) τ i) (k : Fin (m+1)) :
    YY T d.1 k = if k = i then Dr T τ i d else 0 := by
  have hz : ∀ i'', i'' ≠ i → ∑ s : T i'', d.1 ⟨i'', s⟩ • (s : Space (m+1)) = 0 := fun i'' h =>
    Finset.sum_eq_zero fun s _ => by rw [d.2.1 ⟨i'', s⟩ fun h' => h h'.2, zero_smul]
  split_ifs with h
  · subst h
    show _ = Fintype.linearCombination ℝ (fun j : Ix T => (j.2 : Space (m+1))) d.1
    rw [Fintype.linearCombination_apply, Fintype.sum_sigma,
      Finset.sum_eq_single k (fun i'' _ h => hz i'' h) (fun h => absurd (Finset.mem_univ _) h)]
    rfl
  · exact hz k h

/-- the scalar product is the sum of the volumes of the cells of type `(m, ..., m)` -/
lemma sp_cells (hT : ∀ i, (T i).Nonempty) (c : Ix T → ℝ) : by
    classical exact scalarProduct (List.ofFn fun i =>
      ((m + 1 - 1, convexHull ℝ (T i : Set (Space (m+1)))) : Factor (m+1))) =
      ∑ τ ∈ Finset.univ.filter (fun τ => Cell (ka T) (ww T) c τ),
        (volume (U (ka T) (ww T) τ 1)).toReal *
          (if ∀ i, Module.finrank ℝ (X (ka T) τ i) = m then 1 else 0) := by
  classical
  set G := Finset.univ.filter (fun τ => Cell (ka T) (ww T) c τ) with hG
  set v : Finset (Ix T) → ℝ := fun τ =>
    (volume (U (ka T) (ww T) τ 1)).toReal with hv
  set e : Finset (Ix T) → Fin (m+1) → ℕ := fun τ i => Module.finrank ℝ (X (ka T) τ i) with he
  have hbd : ∀ τ ∈ G, volume (U (ka T) (ww T) τ 1) ≠ 0 → ∀ i, e τ i ≤ m + 1 := by
    intro τ hτ hne i
    obtain ⟨-, g2⟩ := (U_scale (ka T) volume (ww T) (Finset.mem_filter.mp hτ).2
      (t := 1) fun _ => one_pos).2 hne
    have hPi : Function.Injective (Dr T τ i) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro d hd
      apply Subtype.ext
      refine g2 i d.1 d.2 ?_
      rw [B_ww]
      have : (fun k => ∑ s : T k, d.1 ⟨k, s⟩ • (s : Space (m+1))) = 0 := by
        funext k
        have := YY_X T τ i d k
        rw [hd, ite_self] at this
        exact this
      rw [this, map_zero]
    exact (LinearMap.finrank_le_finrank_of_injective hPi).trans (Module.finrank_fin_fun ℝ).le
  rw [sp_eq, S_ofFn]
  have h4 : ∀ t : Fin (m+1) → Fin (m+1+1), relativeTranslationVolume (List.ofFn fun i =>
      (((t i).val+1 : ℕ) : ℝ) • convexHull ℝ (T i : Set (Space (m+1)))) =
      ∑ τ ∈ G, v τ * ∏ i, ((((t i).val+1 : ℕ) : ℝ)) ^ e τ i := fun t => by
    have ht : ∀ i, (0:ℝ) < (((t i).val+1 : ℕ) : ℝ) := fun i => by positivity
    rw [rtv_ofFn, ← ZZ_eq T hT ht]
    exact vol_cells (ka T) volume (ww T) c _ ht
  simp only [h4]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  by_cases hv0 : volume (U (ka T) (ww T) τ 1) = 0
  · have : v τ = 0 := by simp only [hv]; rw [hv0]; rfl
    rw [show (volume (U (ka T) (ww T) τ 1)).toReal = 0 from this]
    simp [this]
  have h5 : ∏ i, ∑ s : Fin (m+1+1),
      projectionWeight (m+1) (m+1-1) (s.val+1) * (((s.val+1 : ℕ) : ℝ)) ^ e τ i =
      if ∀ i, Module.finrank ℝ (X (ka T) τ i) = m then (1:ℝ) else 0 := by
    rw [Finset.prod_congr rfl fun i _ => pw_mono (m+1) (m+1-1) (e τ i) (hbd τ hτ hv0 i)]
    split_ifs with h
    · exact Finset.prod_eq_one fun i _ => if_pos (h i).symm
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg fun h => hi h.symm)
  rw [← h5, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib]; ring

lemma dl_add (a b x : Space (m+1)) : dl (a + b) x = dl a x + dl b x := by
  show dot _ _ = dot _ _ + dot _ _
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma dl_smul (c : ℝ) (a x : Space (m+1)) : dl (c • a) x = c * dl a x := by
  show dot _ _ = _ * dot _ _
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma dl_sum {ι : Type*} (S : Finset ι) (a : ι → Space (m+1)) (x : Space (m+1)) :
    dl (∑ i ∈ S, a i) x = ∑ i ∈ S, dl (a i) x := by
  classical
  induction S using Finset.induction_on with
  | empty => show dot _ _ = _; simp [dot]
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, dl_add, ih]

lemma dl_self_zero {a : Space (m+1)} (h : dl a a = 0) : a = 0 := by
  have h1 : ∑ i, a i * a i = 0 := h
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (a i)).mp h1
  funext i
  exact mul_self_eq_zero.mp (h2 i (Finset.mem_univ _))

lemma det_of_inj (a : Fin (m+1) → Space (m+1)) (h : ∀ x, (∀ i, dl (a i) x = 0) → x = 0) :
    (Matrix.of a).det ≠ 0 := by
  rw [← LinearMap.det_toLin']
  intro h0
  have hlt := LinearMap.bot_lt_ker_of_det_eq_zero h0
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hlt.ne'
  apply hne
  apply h
  intro i
  have := congrFun (LinearMap.mem_ker.1 hx) i
  rw [Matrix.toLin'_apply] at this
  exact this

lemma inj_of_det (a : Fin (m+1) → Space (m+1)) (h : (Matrix.of a).det ≠ 0) :
    ∀ x, (∀ i, dl (a i) x = 0) → x = 0 := by
  intro x hx
  rw [← LinearMap.det_toLin'] at h
  have h1 : Matrix.toLin' (Matrix.of a) x = 0 := by
    funext i; rw [Matrix.toLin'_apply]; exact hx i
  exact (LinearMap.equivOfDetNeZero _ h).injective (by simpa using h1)

lemma solve (a : Fin (m+1) → Space (m+1)) (h : (Matrix.of a).det ≠ 0) (t : Space (m+1)) :
    ∃ x, ∀ i, dl (a i) x = t i := by
  rw [← LinearMap.det_toLin'] at h
  obtain ⟨x, hx⟩ := (LinearMap.equivOfDetNeZero _ h).surjective t
  refine ⟨x, fun i => ?_⟩
  have := congrFun hx i
  rw [← this]
  show _ = Matrix.toLin' (Matrix.of a) x i
  rw [Matrix.toLin'_apply]; rfl

lemma expand (a : Fin (m+1) → Space (m+1)) (h : (Matrix.of a).det ≠ 0) (ξ : Space (m+1)) :
    ∃ r : Fin (m+1) → ℝ, ξ = ∑ i, r i • a i := by
  have hli : LinearIndependent ℝ (Matrix.of a).row :=
    Matrix.linearIndependent_rows_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h))
  have htop := hli.span_eq_top_of_card_eq_finrank' (by simp)
  have hv : ξ ∈ Submodule.span ℝ (Set.range (Matrix.of a).row) := by rw [htop]; trivial
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
  exact ⟨r, hr.symm⟩

lemma det_row (a : Fin (m+1) → Space (m+1)) (r : Fin (m+1) → ℝ) (i : Fin (m+1)) :
    ((Matrix.of a).updateRow i (∑ k, r k • a k)).det = r i * (Matrix.of a).det := by
  let φ : Space (m+1) →ₗ[ℝ] ℝ :=
    { toFun := fun v => ((Matrix.of a).updateRow i v).det
      map_add' := fun v w => Matrix.det_updateRow_add _ i v w
      map_smul' := fun r v => by simpa using Matrix.det_updateRow_smul (Matrix.of a) i r v }
  show φ (∑ k, r k • a k) = _
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_smul, smul_eq_mul]
    show r i * ((Matrix.of a).updateRow i ((Matrix.of a) i)).det = _
    rw [Matrix.updateRow_eq_self]
  · intro k _ hk
    rw [map_smul]
    have : φ (a k) = 0 := by
      refine Matrix.det_zero_of_row_eq hk ?_
      rw [Matrix.updateRow_self, Matrix.updateRow_ne hk]; rfl
    rw [this, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- a nonnegative perturbation does not improve a cell -/
lemma perturb (c : Ix T → ℝ) (τ : Finset (Ix T)) (hcell : by
      classical exact Cell (ka T) (ww T) c τ) (d : Ix T → ℝ)
    (h1 : ∀ j, j ∉ τ → 0 ≤ d j) (h2 : ∀ k, ∑ s : T k, d ⟨k, s⟩ = 0) (δ : Space (m+1))
    (h3 : ∀ k, YY T d k = δ) : ¬ Neg (ord c) d := by
  classical
  intro hneg
  set l : Ix T → ℝ := fun j => if j ∈ τ then 1 else 0 with hl
  have hsup : Sup τ l := ⟨fun j hj => by simp [hl, hj], fun j hj => by simp [hl, hj]⟩
  obtain ⟨ε, hε, hs⟩ := small (τ := τ) (l := l) (d := d) hsup.1
  refine hcell l hsup (l + ε • d) (fun j => ?_) ?_ ?_ ?_
  · by_cases hj : j ∈ τ
    · exact (hs j hj).le
    · show 0 ≤ l j + ε * d j
      rw [hsup.2 j hj, zero_add]; exact mul_nonneg hε.le (h1 j hj)
  · rw [map_add, map_smul]
    have : col (ka T) d = 0 := by funext k; rw [col_ka]; exact h2 k
    rw [this, smul_zero, add_zero]
  · rw [map_add, map_smul]
    have : B (ww T) d = 0 := by
      rw [B_ww]
      funext i
      rw [Phi_apply]
      show YY T d 0 - YY T d i.succ = 0
      rw [h3, h3, sub_self]
    rw [this, smul_zero, add_zero]
  · rw [add_sub_cancel_left]; exact hneg.smul hε

lemma YY_add (l l' : Ix T → ℝ) (k : Fin (m+1)) : YY T (l + l') k = YY T l k + YY T l' k := by
  unfold YY
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => add_smul _ _ _

lemma YY_fsum {ι : Type*} (S : Finset ι) (l : ι → Ix T → ℝ) (k : Fin (m+1)) :
    YY T (∑ i ∈ S, l i) k = ∑ i ∈ S, YY T (l i) k := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [YY]
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, YY_add, ih]

/-- combine directions of all colours -/
lemma combine (τ : Finset (Ix T)) (v : Fin (m+1) → Space (m+1))
    (hv : ∀ i, v i ∈ LinearMap.range (Dr T τ i)) :
    ∃ d : Ix T → ℝ, (∀ j, j ∉ τ → d j = 0) ∧ (∀ k, ∑ s : T k, d ⟨k, s⟩ = 0) ∧
      ∀ k, YY T d k = v k := by
  classical
  choose d hd using hv
  refine ⟨∑ i, (d i).1, fun j hj => ?_, fun k => ?_, fun k => ?_⟩
  · rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => (d i).2.1 j fun h => hj h.1
  · simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hk : k = i
    · subst hk
      have h := (d k).2.2
      rw [Fintype.sum_sigma, Finset.sum_eq_single k] at h
      · exact h
      · intro k' _ hk'
        exact Finset.sum_eq_zero fun s _ => (d k).2.1 _ fun h => hk' h.2
      · intro h; exact absurd (Finset.mem_univ _) h
    · exact Finset.sum_eq_zero fun s _ => (d i).2.1 _ fun h => hk h.2
  · rw [YY_fsum, Finset.sum_eq_single k]
    · rw [YY_X, if_pos rfl, hd]
    · intro i _ hi; rw [YY_X, if_neg (Ne.symm hi)]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- normals of a cell of type `(m, ..., m)` -/
lemma cell_normals (ξ : Space (m+1)) (τ : Finset (Ix T)) (hcell : by
      classical exact Cell (ka T) (ww T) (cst T ξ) τ)
    (hm : ∀ i, Module.finrank ℝ (LinearMap.range (Dr T τ i)) = m) :
    ∃ w : Fin (m+1) → Space (m+1), ∃ σ : Fin (m+1) → ℝ,
      (∀ i, LinearMap.range (Dr T τ i) = LinearMap.ker (dl (w i))) ∧ (Matrix.of w).det ≠ 0 ∧
      ξ = ∑ i, σ i • w i ∧ ∀ i, ∀ j : T i, (⟨i, j⟩ : Ix T) ∈ τ → ∀ s : T i,
        σ i * dl (w i) (s : Space (m+1)) ≤ σ i * dl (w i) (j : Space (m+1)) := by
  classical
  have hw : ∀ i, ∃ w : Space (m+1), LinearMap.range (Dr T τ i) = LinearMap.ker (dl w) := by
    intro i
    have hlt : LinearMap.range (Dr T τ i) < ⊤ := by
      refine lt_top_iff_ne_top.2 fun h => ?_
      have := hm i
      rw [h, finrank_top, Module.finrank_fin_fun] at this
      omega
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
    have hfw : f = dl (fun k => f (Pi.single k 1)) := by
      ext k
      show f (Pi.single k 1) = dot _ _
      simp [dot, Pi.single_apply]
    refine ⟨fun k => f (Pi.single k 1), ?_⟩
    have hne : (fun k => f (Pi.single k 1)) ≠ (0 : Space (m+1)) := by
      intro h
      apply hf0
      rw [hfw, h]
      ext k
      show dot _ _ = _
      simp [dot]
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [← hfw]; exact hf
    · rw [hm i, ker_finrank hne]; rfl
  choose w hw using hw
  have hinj : ∀ δ, (∀ i, dl (w i) δ = 0) → δ = 0 := by
    intro δ hδ
    obtain ⟨d, d1, d2, d3⟩ := combine T τ (fun _ => δ) fun i => by
      rw [hw]; exact hδ i
    have e1 := perturb T _ τ hcell d (fun j hj => (d1 j hj).ge) d2 δ d3
    have e2 := perturb T _ τ hcell (-d) (fun j hj => by simp [d1 j hj])
      (fun k => by
        show ∑ s : T k, -(d ⟨k, s⟩) = 0
        rw [Finset.sum_neg_distrib, d2, neg_zero]) (-δ) (fun k => by
        rw [← d3 k]; simp [YY])
    have := zero_of_ord e1 e2
    rw [← d3 0, this]; simp [YY]
  have hdet := det_of_inj w hinj
  obtain ⟨σ, hσ⟩ := expand w hdet ξ
  refine ⟨w, σ, hw, hdet, hσ, fun i j hj s => ?_⟩
  obtain ⟨δ, hδ⟩ := solve w hdet
    (Pi.single i (dl (w i) (s : Space (m+1)) - dl (w i) (j : Space (m+1))))
  have hξδ : dl ξ δ = σ i * (dl (w i) (s : Space (m+1)) - dl (w i) (j : Space (m+1))) := by
    rw [hσ, dl_sum, Finset.sum_eq_single i]
    · rw [dl_smul, hδ, Pi.single_eq_same]
    · intro k _ hk; rw [dl_smul, hδ, Pi.single_eq_of_ne hk, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨d, d1, d2, d3⟩ := combine T τ
    (fun k => δ - if k = i then (s : Space (m+1)) - (j : Space (m+1)) else 0) fun k => by
      rw [hw, LinearMap.mem_ker, map_sub, hδ]
      by_cases hk : k = i
      · subst hk; rw [if_pos rfl, Pi.single_eq_same, map_sub, sub_self]
      · rw [if_neg hk, Pi.single_eq_of_ne hk, map_zero, sub_zero]
  have hsingY : ∀ (q : T i) k, YY T (Pi.single (⟨i, q⟩ : Ix T) (1:ℝ)) k =
      if k = i then (q : Space (m+1)) else 0 := by
    intro q k
    unfold YY
    by_cases hk : k = i
    · subst hk
      rw [if_pos rfl, Finset.sum_eq_single q]
      · rw [Pi.single_eq_same, one_smul]
      · intro q' _ hq'
        rw [Pi.single_eq_of_ne, zero_smul]
        intro h; exact hq' (by simpa using h)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hk]
      refine Finset.sum_eq_zero fun q' _ => ?_
      rw [Pi.single_eq_of_ne, zero_smul]
      intro h; exact hk (congrArg Sigma.fst h)
  have hsingS : ∀ (q : T i) k, ∑ s : T k, (Pi.single (⟨i, q⟩ : Ix T) (1:ℝ) : Ix T → ℝ) ⟨k, s⟩ =
      if k = i then 1 else 0 := by
    intro q k
    by_cases hk : k = i
    · subst hk
      rw [if_pos rfl, Finset.sum_eq_single q]
      · rw [Pi.single_eq_same]
      · intro q' _ hq'
        rw [Pi.single_eq_of_ne]
        intro h; exact hq' (by simpa using h)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hk]
      refine Finset.sum_eq_zero fun q' _ => ?_
      rw [Pi.single_eq_of_ne]
      intro h; exact hk (congrArg Sigma.fst h)
  have hneg1 : ∀ (l : Ix T → ℝ) k, YY T (-l) k = -YY T l k := fun l k => by simp [YY]
  have hN := perturb T _ τ hcell (d + (Pi.single (⟨i, s⟩ : Ix T) (1:ℝ) + -Pi.single (⟨i, j⟩ : Ix T) (1:ℝ)))
    (fun q hq => by
      have h1 : (Pi.single (⟨i, j⟩ : Ix T) (1:ℝ) : Ix T → ℝ) q = 0 :=
        Pi.single_eq_of_ne (fun h => hq (by rw [h]; exact hj)) _
      have h2 : 0 ≤ (Pi.single (⟨i, s⟩ : Ix T) (1:ℝ) : Ix T → ℝ) q := by
        rw [Pi.single_apply]; split_ifs <;> norm_num
      rw [Pi.add_apply, Pi.add_apply, Pi.neg_apply, h1, d1 q hq]; linarith)
    (fun k => by
      simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      rw [d2, hsingS, hsingS]; ring) δ (fun k => by
      rw [YY_add, YY_add, hneg1, d3, hsingY, hsingY]
      split_ifs <;> abel)
  have hc : ¬ Fintype.linearCombination ℝ (cst T ξ)
      (d + (Pi.single (⟨i, s⟩ : Ix T) (1:ℝ) + -Pi.single (⟨i, j⟩ : Ix T) (1:ℝ))) < 0 :=
    fun h => hN (Or.inl h)
  rw [cost_YY, YY_add, YY_add, hneg1, d3, hsingY, hsingY] at hc
  have e : δ - (if (0 : Fin (m+1)) = i then (s : Space (m+1)) - (j : Space (m+1)) else 0) +
      ((if (0 : Fin (m+1)) = i then (s : Space (m+1)) else 0) +
        -(if (0 : Fin (m+1)) = i then (j : Space (m+1)) else 0)) = δ := by
    split_ifs <;> abel
  rw [e, hξδ] at hc
  linarith

/-! ### Assembly -/

noncomputable def facetMass {n : ℕ} (P : Set (Space n)) (u : Space n) : ℝ :=
  (volume {y : Space n | ∃ x ∈ P, (∀ z ∈ P, dot u z ≤ dot u x) ∧
    ∃ t ∈ Set.Icc (0 : ℝ) 1, y = x + t • u}).toReal

def rows {n : ℕ} {ι : Type} (u : ι → Space n) (f : Fin n → ι) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i => u (f i)

noncomputable def vsign {n : ℕ} {ι : Type} (u : ι → Space n) (ξ : Space n) (f : Fin n → ι)
    (i : Fin n) : ℝ :=
  Real.sign (((rows u f).updateRow i ξ).det * (rows u f).det)

def generic {n : ℕ} {ι : Type} (u : ι → Space n) (ξ : Space n) : Prop :=
  ∀ (f : Fin n → ι) (i : Fin n), (rows u f).det ≠ 0 → ((rows u f).updateRow i ξ).det ≠ 0

def unitConormals {n : ℕ} (E : Lines n) (u : E → Space n) : Prop :=
  ∀ L : E, u L ∈ L.1 ∧ dot (u L) (u L) = 1

lemma facetMass_eq {n : ℕ} (P : Set (Space n)) (u : Space n) :
    facetMass P u = (volume (prism (Ex P u) u)).toReal := by
  unfold facetMass
  congr 2
  ext y
  constructor
  · rintro ⟨x, h1, h2, h3⟩; exact ⟨x, ⟨h1, h2⟩, h3⟩
  · rintro ⟨x, ⟨h1, h2⟩, h3⟩; exact ⟨x, h1, h2, h3⟩

lemma Ex_compact {n : ℕ} {K : Set (Space n)} (hK : IsCompact K) (b : Space n) :
    IsCompact (Ex K b) := by
  have : Ex K b = K ∩ ⋂ z ∈ K, {x | dl b z ≤ dl b x} := by
    ext x; simp [Ex]
  rw [this]
  exact hK.inter_right (isClosed_biInter fun z _ =>
    isClosed_le continuous_const (dl b).continuous_of_finiteDimensional)

lemma Ex_level {n : ℕ} (K : Set (Space n)) (b : Space n) : ∃ a, ∀ x ∈ Ex K b, dl b x = a := by
  by_cases h : (Ex K b).Nonempty
  · obtain ⟨e, he⟩ := h
    exact ⟨dl b e, fun x hx => le_antisymm (he.2 x hx.1) (hx.2 e he.1)⟩
  · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ h⟩

lemma vsign_eq {ι : Type} (u : ι → Space (m+1)) (ξ : Space (m+1)) (f : Fin (m+1) → ι)
    (h : (rows u f).det ≠ 0) (r : Fin (m+1) → ℝ) (hr : ξ = ∑ i, r i • u (f i)) (i : Fin (m+1)) :
    ((rows u f).updateRow i ξ).det = r i * (rows u f).det ∧ vsign u ξ f i = Real.sign (r i) := by
  have h1 : ((rows u f).updateRow i ξ).det = r i * (rows u f).det := by
    rw [hr]; exact det_row (fun i => u (f i)) r i
  refine ⟨h1, ?_⟩
  unfold vsign
  rw [h1, mul_assoc]
  have h2 : 0 < (rows u f).det * (rows u f).det := mul_self_pos.2 h
  rcases lt_trichotomy (r i) 0 with h3 | h3 | h3
  · rw [Real.sign_of_neg h3, Real.sign_of_neg (mul_neg_of_neg_of_pos h3 h2)]
  · rw [h3, zero_mul]
  · rw [Real.sign_of_pos h3, Real.sign_of_pos (mul_pos h3 h2)]

lemma sign_facts {r : ℝ} (h : r ≠ 0) :
    |Real.sign r| = 1 ∧ Real.sign r * Real.sign r = 1 ∧ |r| * Real.sign r = r := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; norm_num
  · rw [Real.sign_of_pos h, abs_of_pos h]; norm_num

open Classical in
/-- one vertex of the arrangement -/
lemma vertex_term (hT : ∀ i, (T i).Nonempty) {ι : Type} (u : ι → Space (m+1))
    (hu : ∀ j, dl (u j) (u j) = 1) (ξ : Space (m+1)) (hξ : generic u ξ) (f : Fin (m+1) → ι)
    (h : (rows u f).det ≠ 0) :
    |(rows u f).det| * ∏ i, facetMass (convexHull ℝ (T i : Set (Space (m+1))))
      (vsign u ξ f i • u (f i)) =
      ∑ τ ∈ Finset.univ.filter (fun τ => Cell (ka T) (ww T) (cst T ξ) τ ∧
        In T (fun i => vsign u ξ f i • u (f i)) τ), (volume (U (ka T) (ww T) τ 1)).toReal := by
  obtain ⟨r, hr⟩ := expand (fun i => u (f i)) h ξ
  have hv := fun i => vsign_eq u ξ f h r hr i
  have hr0 : ∀ i, r i ≠ 0 := fun i h0 => hξ f i h (by rw [(hv i).1, h0, zero_mul])
  set b : Fin (m+1) → Space (m+1) := fun i => vsign u ξ f i • u (f i) with hb
  have hbs : ∀ i, b i = Real.sign (r i) • u (f i) := fun i => by rw [hb]; simp only [(hv i).2]
  have hdet : (Matrix.of b).det = (∏ i, Real.sign (r i)) * (rows u f).det := by
    have : Matrix.of b = Matrix.of fun i j => Real.sign (r i) * (rows u f) i j := by
      ext i j
      show b i j = _
      rw [hbs]; rfl
    rw [this, Matrix.det_mul_column]
  have habs : |(Matrix.of b).det| = |(rows u f).det| := by
    rw [hdet, abs_mul, Finset.abs_prod, Finset.prod_eq_one fun i _ => (sign_facts (hr0 i)).1, one_mul]
  choose lv hlv using fun i => Ex_level (convexHull ℝ (T i : Set (Space (m+1)))) (b i)
  rw [← face_vol_cells T hT ξ b (fun i => |r i|) (fun i => abs_pos.2 (hr0 i)) (fun x => by
      rw [hr, dl_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hbs, dl_smul, dl_smul, ← mul_assoc, (sign_facts (hr0 i)).2.2]),
    face_vol (fun i => Ex (convexHull ℝ (T i : Set (Space (m+1)))) (b i))
      (fun i => Ex_compact ((T i).finite_toSet.isCompact_convexHull ℝ) _) b lv hlv
      (fun i => by
        rw [hbs, dl_smul, map_smul, hu, smul_eq_mul, mul_one, (sign_facts (hr0 i)).2.1])
      (by rw [← abs_ne_zero, habs]; exact abs_ne_zero.2 h), habs]
  congr 1
  exact Finset.prod_congr rfl fun i _ => facetMass_eq _ _

lemma par_of_ker {a a' : Space (m+1)} (ha : dl a a = 1)
    (h : LinearMap.ker (dl a) = LinearMap.ker (dl a')) : ∃ c : ℝ, c • a = a' := by
  refine ⟨dl a a', ?_⟩
  have h1 : a' - dl a a' • a ∈ LinearMap.ker (dl a) := by
    rw [LinearMap.mem_ker, map_sub, map_smul, ha, smul_eq_mul, mul_one, sub_self]
  have h2 := h1
  rw [h, LinearMap.mem_ker] at h2
  rw [LinearMap.mem_ker] at h1
  have h3 : dl (a' - dl a a' • a) (a' - dl a a' • a) = 0 := by
    have e : ∀ x, dl (a' - dl a a' • a) x = dl a' x - dl a a' * dl a x := fun x => by
      rw [sub_eq_add_neg, ← neg_smul, dl_add, dl_smul]; ring
    rw [e, h1, h2, mul_zero, sub_zero]
  exact (sub_eq_zero.1 (dl_self_zero h3)).symm

lemma Dr_YY (τ : Finset (Ix T)) (i : Fin (m+1)) (d : X (ka T) τ i) : Dr T τ i d = YY T d.1 i := by
  classical
  rw [YY_X, if_pos rfl]

lemma X_sum (τ : Finset (Ix T)) (i : Fin (m+1)) (d : X (ka T) τ i) :
    ∑ s : T i, d.1 ⟨i, s⟩ = 0 := by
  have h := d.2.2
  rw [Fintype.sum_sigma, Finset.sum_eq_single i] at h
  · exact h
  · intro k' _ hk'
    exact Finset.sum_eq_zero fun s _ => d.2.1 _ fun h => hk' h.2
  · intro h; exact absurd (Finset.mem_univ _) h

lemma range_le (τ : Finset (Ix T)) (i : Fin (m+1)) (b : Space (m+1)) (a : ℝ)
    (h : ∀ s : T i, (⟨i, s⟩ : Ix T) ∈ τ → dl b (s : Space (m+1)) = a) :
    LinearMap.range (Dr T τ i) ≤ LinearMap.ker (dl b) := by
  rintro _ ⟨d, rfl⟩
  rw [LinearMap.mem_ker, Dr_YY, dl_YY]
  calc _ = ∑ s : T i, d.1 ⟨i, s⟩ * a := by
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hs : (⟨i, s⟩ : Ix T) ∈ τ
        · rw [h s hs]
        · rw [d.2.1 _ fun h => hs h.1, zero_mul, zero_mul]
    _ = 0 := by rw [← Finset.sum_mul, X_sum, zero_mul]

lemma range_le_span (τ : Finset (Ix T)) (i : Fin (m+1)) (F : Set (Space (m+1)))
    (h : ∀ s : T i, (⟨i, s⟩ : Ix T) ∈ τ → (s : Space (m+1)) ∈ F) (e : Space (m+1)) (he : e ∈ F) :
    LinearMap.range (Dr T τ i) ≤ vectorSpan ℝ F := by
  rintro _ ⟨d, rfl⟩
  have : Dr T τ i d = ∑ s : T i, d.1 ⟨i, s⟩ • ((s : Space (m+1)) - e) := by
    rw [Dr_YY]
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, X_sum, zero_smul, sub_zero]; rfl
  rw [this]
  refine Submodule.sum_mem _ fun s _ => ?_
  by_cases hs : (⟨i, s⟩ : Ix T) ∈ τ
  · exact Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (h s hs) he)
  · rw [d.2.1 _ fun h => hs h.1, zero_smul]; exact Submodule.zero_mem _

/-- replace the normals with coefficient zero by members of the family -/
lemma exchange {ι : Type} (u : ι → Space (m+1)) (hsp : Submodule.span ℝ (range u) = ⊤)
    (ξ : Space (m+1)) (w : Fin (m+1) → Space (m+1)) (σ : Fin (m+1) → ℝ)
    (hdet : (Matrix.of w).det ≠ 0) (hξ : ξ = ∑ i, σ i • w i)
    (hw : ∀ i, σ i ≠ 0 → ∃ L, ∃ k : ℝ, w i = k • u L) (S : Finset (Fin (m+1))) :
    ∃ w' : Fin (m+1) → Space (m+1), (Matrix.of w').det ≠ 0 ∧ ξ = ∑ i, σ i • w' i ∧
      (∀ i, σ i ≠ 0 → w' i = w i) ∧ ∀ i ∈ S, ∃ L, ∃ k : ℝ, w' i = k • u L := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨w, hdet, hξ, fun _ _ => rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert i S hi ih =>
    obtain ⟨w', h1, h2, h3, h4⟩ := ih
    by_cases hσ : σ i = 0
    · let φ : Space (m+1) →ₗ[ℝ] ℝ :=
        { toFun := fun v => ((Matrix.of w').updateRow i v).det
          map_add' := fun v w => Matrix.det_updateRow_add _ i v w
          map_smul' := fun r v => by simpa using Matrix.det_updateRow_smul (Matrix.of w') i r v }
      have hL : ∃ L, φ (u L) ≠ 0 := by
        by_contra hcon
        push Not at hcon
        have hle : Submodule.span ℝ (range u) ≤ LinearMap.ker φ := by
          rw [Submodule.span_le]; rintro _ ⟨L, rfl⟩; exact hcon L
        rw [hsp] at hle
        have : φ (w' i) = 0 := hle (Submodule.mem_top (x := w' i))
        apply h1
        have e : ((Matrix.of w').updateRow i ((Matrix.of w') i)).det = 0 := this
        rwa [Matrix.updateRow_eq_self] at e
      obtain ⟨L, hL⟩ := hL
      refine ⟨Function.update w' i (u L), hL, ?_, fun j hj => ?_, fun j hj => ?_⟩
      · rw [h2]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hji : j = i
        · subst hji; rw [hσ, zero_smul, zero_smul]
        · rw [Function.update_of_ne hji]
      · have hji : j ≠ i := fun h => hj (h ▸ hσ)
        rw [Function.update_of_ne hji]; exact h3 j hj
      · by_cases hji : j = i
        · subst hji; exact ⟨L, 1, by rw [Function.update_self, one_smul]⟩
        · rw [Function.update_of_ne hji]
          exact h4 j ((Finset.mem_insert.1 hj).resolve_left hji)
    · refine ⟨w', h1, h2, h3, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · rw [h3 j hσ]; exact hw j hσ
      · exact h4 j hj

open Classical in
/-- each cell of positive volume lies over exactly one vertex, or over none -/
lemma count (hT : ∀ i, (T i).Nonempty) (E : Lines (m+1))
    (hP : ∀ i, ∀ v : Space (m+1), v ≠ 0 → (∃ a : ℝ,
      (∀ x ∈ convexHull ℝ (T i : Set (Space (m+1))), dot v x ≤ a) ∧
      {x ∈ convexHull ℝ (T i : Set (Space (m+1))) | dot v x = a}.Nonempty ∧
      Module.finrank ℝ (affineSpan ℝ {x ∈ convexHull ℝ (T i : Set (Space (m+1))) |
        dot v x = a}).direction = m + 1 - 1) → ∃ L ∈ E, v ∈ L)
    (u : E → Space (m+1)) (hu : ∀ j, dl (u j) (u j) = 1)
    (hpar : ∀ L : E, ∀ v ∈ L.1, ∃ k : ℝ, v = k • u L)
    (hne : ∀ L M : E, (∃ c : ℝ, c • u L = u M) → L = M)
    (hsp : Submodule.span ℝ (range u) = ⊤)
    (ξ : Space (m+1)) (hξ : generic u ξ) (τ : Finset (Ix T))
    (hcell : Cell (ka T) (ww T) (cst T ξ) τ) (hv : volume (U (ka T) (ww T) τ 1) ≠ 0) :
    (∑ f : Fin (m+1) → E, if (rows u f).det ≠ 0 ∧ In T (fun i => vsign u ξ f i • u (f i)) τ
      then (1:ℝ) else 0) = if ∀ i, Module.finrank ℝ (X (ka T) τ i) = m then 1 else 0 := by
  obtain ⟨g1, g2⟩ := (U_scale (ka T) volume (ww T) hcell (t := 1) fun _ => one_pos).2 hv
  have hPi : ∀ i, Function.Injective (Dr T τ i) := fun i => by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro d hd
    apply Subtype.ext
    refine g2 i d.1 d.2 ?_
    rw [B_ww]
    have : (fun k => ∑ s : T k, d.1 ⟨k, s⟩ • (s : Space (m+1))) = 0 := by
      funext k
      have := YY_X T τ i d k
      rw [hd, ite_self] at this
      exact this
    rw [this, map_zero]
  have hrk : ∀ i, Module.finrank ℝ (LinearMap.range (Dr T τ i)) =
      Module.finrank ℝ (X (ka T) τ i) := fun i => LinearMap.finrank_range_of_inj (hPi i)
  have hne' : ∀ i, ∃ s : T i, (⟨i, s⟩ : Ix T) ∈ τ := by
    intro i
    have : (U (ka T) (ww T) τ 1).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]; intro h; rw [h] at hv; exact hv measure_empty
    obtain ⟨_, l, ⟨hl, hcol⟩, -⟩ := this
    by_contra hcon
    push Not at hcon
    have h1 : ∑ s : T i, l ⟨i, s⟩ = 1 := by rw [← col_ka, hcol]; rfl
    rw [Finset.sum_eq_zero fun s _ => hl.2 _ (hcon s)] at h1
    exact zero_ne_one h1
  have hsig : ∀ f : Fin (m+1) → E, (rows u f).det ≠ 0 → ∀ i, |vsign u ξ f i| = 1 := by
    intro f hf i
    obtain ⟨r, hr⟩ := expand (fun i => u (f i)) hf ξ
    have hv := vsign_eq u ξ f hf r hr i
    rw [hv.2]
    exact (sign_facts fun h0 => hξ f i hf (by rw [hv.1, h0, zero_mul])).1
  have hu0 : ∀ L, u L ≠ 0 := fun L h => by
    have := hu L; rw [h, map_zero] at this; exact zero_ne_one this
  -- a vertex over the cell fixes the direction spaces
  have key : ∀ f : Fin (m+1) → E, (rows u f).det ≠ 0 →
      In T (fun i => vsign u ξ f i • u (f i)) τ →
      (∀ i, Module.finrank ℝ (X (ka T) τ i) = m) ∧
      ∀ i, LinearMap.range (Dr T τ i) = LinearMap.ker (dl (u (f i))) := by
    intro f hf hin
    have hle : ∀ i, LinearMap.range (Dr T τ i) ≤ LinearMap.ker (dl (u (f i))) := by
      intro i
      obtain ⟨a, ha⟩ := Ex_level (convexHull ℝ (T i : Set (Space (m+1)))) (vsign u ξ f i • u (f i))
      have h1 := range_le T τ i (vsign u ξ f i • u (f i)) a fun s hs => ha _ (hin _ hs)
      intro x hx
      have h2 := h1 hx
      rw [LinearMap.mem_ker, dl_smul] at h2
      refine LinearMap.mem_ker.2 ((mul_eq_zero.1 h2).resolve_left fun h0 => ?_)
      have := hsig f hf i
      rw [h0, abs_zero] at this; exact zero_ne_one this
    have hker : ∀ i, Module.finrank ℝ (LinearMap.ker (dl (u (f i)))) = m := fun i =>
      ker_finrank (hu0 _)
    have hle' : ∀ i ∈ (Finset.univ : Finset (Fin (m+1))), Module.finrank ℝ (X (ka T) τ i) ≤ m :=
      fun i _ => (hrk i).symm.le.trans ((Submodule.finrank_mono (hle i)).trans (hker i).le)
    have hall : ∀ i, Module.finrank ℝ (X (ka T) τ i) = m := by
      have h1 : ∑ i, Module.finrank ℝ (X (ka T) τ i) = ∑ _i : Fin (m+1), m := by
        rw [← g1, Module.finrank_pi_fintype]
        simp [mul_comm]
      exact fun i => (Finset.sum_eq_sum_iff_of_le hle').1 h1 i (Finset.mem_univ i)
    exact ⟨hall, fun i => Submodule.eq_of_le_of_finrank_eq (hle i) (by rw [hrk, hall, hker])⟩
  by_cases hall : ∀ i, Module.finrank ℝ (X (ka T) τ i) = m
  swap
  · rw [if_neg hall]
    exact Finset.sum_eq_zero fun f _ => if_neg fun h => hall (key f h.1 h.2).1
  rw [if_pos hall]
  obtain ⟨w, σ, w1, w2, w3, w4⟩ := cell_normals T ξ τ (by convert hcell) fun i =>
    (hrk i).trans (hall i)
  have hw0 : ∀ i, w i ≠ 0 := fun i h => w2 (Matrix.det_eq_zero_of_row_eq_zero i fun j => by
    show w i j = 0; rw [h]; rfl)
  have hmax : ∀ i, ∀ s : T i, (⟨i, s⟩ : Ix T) ∈ τ →
      ∀ z ∈ convexHull ℝ (T i : Set (Space (m+1))),
        dl (σ i • w i) z ≤ dl (σ i • w i) (s : Space (m+1)) := by
    intro i s hs z hz
    have hsub : (T i : Set (Space (m+1))) ⊆
        {z | dl (σ i • w i) z ≤ dl (σ i • w i) (s : Space (m+1))} := by
      intro z hz
      show dl (σ i • w i) z ≤ dl (σ i • w i) (s : Space (m+1))
      rw [dl_smul, dl_smul]
      exact w4 i s hs ⟨z, Finset.mem_coe.1 hz⟩
    exact convexHull_min hsub (convex_halfSpace_le (dl (σ i • w i)).isLinear _) hz
  have hfac : ∀ i, σ i ≠ 0 → ∃ L, ∃ k : ℝ, w i = k • u L := by
    intro i hσ
    obtain ⟨s, hs⟩ := hne' i
    have hkk : LinearMap.ker (dl (σ i • w i)) = LinearMap.ker (dl (w i)) := by
      ext x; rw [LinearMap.mem_ker, LinearMap.mem_ker, dl_smul, mul_eq_zero, or_iff_right hσ]
    obtain ⟨L, hL, hmem⟩ := hP i (σ i • w i) (smul_ne_zero hσ (hw0 i))
      ⟨dl (σ i • w i) (s : Space (m+1)), hmax i s hs, ⟨s, mem_hullT T i s, rfl⟩, by
        rw [direction_affineSpan]
        have e : vectorSpan ℝ {x ∈ convexHull ℝ (T i : Set (Space (m+1))) |
            dot (σ i • w i) x = dl (σ i • w i) (s : Space (m+1))} = LinearMap.ker (dl (w i)) := by
          apply le_antisymm
          · rw [← hkk, vectorSpan_def, Submodule.span_le]
            rintro _ ⟨x, hx, y, hy, rfl⟩
            show dl (σ i • w i) (x - y) = 0
            rw [map_sub, sub_eq_zero]
            exact hx.2.trans hy.2.symm
          · rw [← w1 i]
            exact range_le_span T τ i _ (fun s' hs' => ⟨mem_hullT T i s',
              le_antisymm (hmax i s hs _ (mem_hullT T i s')) (hmax i s' hs' _ (mem_hullT T i s))⟩)
              s ⟨mem_hullT T i s, rfl⟩
        rw [e, ker_finrank (hw0 i)]⟩
    obtain ⟨k, hk⟩ := hpar ⟨L, hL⟩ _ hmem
    exact ⟨⟨L, hL⟩, (σ i)⁻¹ * k, by rw [mul_smul, ← hk, smul_smul, inv_mul_cancel₀ hσ, one_smul]⟩
  obtain ⟨w', p1, p2, p3, p4⟩ := exchange u hsp ξ w σ w2 w3 hfac Finset.univ
  choose f k hfk using fun i => p4 i (Finset.mem_univ i)
  have hdf : (Matrix.of w').det = (∏ i, k i) * (rows u f).det := by
    have : Matrix.of w' = Matrix.of fun i j => k i * (rows u f) i j := by
      ext i j
      show w' i j = _
      rw [hfk]; rfl
    rw [this, Matrix.det_mul_column]
  have hf : (rows u f).det ≠ 0 := fun h => p1 (by rw [hdf, h, mul_zero])
  have hexp : ξ = ∑ i, (σ i * k i) • u (f i) := by
    rw [p2]; exact Finset.sum_congr rfl fun i _ => by rw [hfk, smul_smul]
  have hvs := fun i => vsign_eq u ξ f hf (fun i => σ i * k i) hexp i
  have hsk : ∀ i, σ i * k i ≠ 0 := fun i h0 => hξ f i hf (by rw [(hvs i).1, h0, zero_mul])
  have hin : In T (fun i => vsign u ξ f i • u (f i)) τ := by
    rintro ⟨i, s⟩ hs
    refine ⟨mem_hullT T i s, fun z hz => ?_⟩
    have h1 := hmax i s hs z hz
    have h2 : σ i • w i = |σ i * k i| • (vsign u ξ f i • u (f i)) := by
      rw [(hvs i).2, smul_smul, (sign_facts (hsk i)).2.2, mul_smul, ← hfk,
        p3 i (left_ne_zero_of_mul (hsk i))]
    rw [h2, dl_smul (|σ i * k i|), dl_smul (|σ i * k i|)] at h1
    exact le_of_mul_le_mul_left h1 (abs_pos.2 (hsk i))
  rw [Finset.sum_eq_single f]
  · exact if_pos ⟨hf, hin⟩
  · intro f' _ hne2
    refine if_neg fun h => hne2 ?_
    funext i
    refine (hne (f i) (f' i) (par_of_ker (hu _) ?_)).symm
    rw [← (key f hf hin).2 i, ← (key f' h.1 h.2).2 i]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma vertex_formula (E : Lines (m+1)) (hE : spanningLines E) (u : E → Space (m+1))
    (hu : unitConormals E u) (ξ : Space (m+1)) (hξ : generic u ξ)
    (P : Fin (m+1) → Polytope (m+1)) (hP : ∀ i, supportedBy E (P i)) :
    scalarProduct (generatorFactors (List.ofFn P)) =
      ∑ f : Fin (m+1) → E, |(rows u f).det| *
        ∏ i, facetMass (P i).val (vsign u ξ f i • u (f i)) := by
  classical
  choose T hT using fun i => (P i).2
  have hgen : generatorFactors (List.ofFn P) = List.ofFn fun i =>
      ((m + 1 - 1, convexHull ℝ (T i : Set (Space (m+1)))) : Factor (m+1)) := by
    unfold generatorFactors
    rw [List.map_ofFn]
    congr 1
    funext i
    show (_, (P i).val) = _
    rw [← hT i]
  have hPv : ∀ i, (P i).val = convexHull ℝ (T i : Set (Space (m+1))) := fun i => (hT i).symm
  rw [hgen]
  simp only [hPv]
  by_cases hne : ∀ i, (T i).Nonempty
  swap
  · push Not at hne
    obtain ⟨i, hi⟩ := hne
    have h1 : convexHull ℝ (T i : Set (Space (m+1))) = ∅ := by rw [hi]; simp
    rw [Finset.sum_eq_zero fun f _ => by
      rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
      unfold facetMass; rw [h1]; simp]
    rw [sp_eq, S_ofFn]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [rtv_ofFn, Set.univ_pi_eq_empty (i := i) (by simp only [h1, smul_set_empty])]
    simp
  have hu1 : ∀ L, dl (u L) (u L) = 1 := fun L => (hu L).2
  have hu0 : ∀ L, u L ≠ 0 := fun L h => by
    have := hu1 L; rw [h, map_zero] at this; exact zero_ne_one this
  have hpar : ∀ L : E, ∀ v ∈ L.1, ∃ k : ℝ, v = k • u L := by
    intro L v hv
    have h0 : (⟨u L, (hu L).1⟩ : L.1) ≠ 0 := fun h => hu0 L (congrArg Subtype.val h)
    obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' _ h0).1 (hE.1 L.1 L.2) ⟨v, hv⟩
    exact ⟨r, (congrArg Subtype.val hr).symm⟩
  have hinj : ∀ L M : E, (∃ c : ℝ, c • u L = u M) → L = M := by
    rintro L M ⟨c, hc⟩
    apply Subtype.ext
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · intro v hv
      obtain ⟨k, rfl⟩ := hpar M v hv
      rw [← hc]
      exact L.1.smul_mem _ (L.1.smul_mem _ (hu L).1)
    · rw [hE.1 L.1 L.2, hE.1 M.1 M.2]
  have hsp : Submodule.span ℝ (range u) = ⊤ := by
    rw [← top_le_iff, ← hE.2, Submodule.span_le]
    rintro v ⟨L, hL, hv⟩
    obtain ⟨k, rfl⟩ := hpar ⟨L, hL⟩ v hv
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  rw [sp_cells T hne (cst T ξ)]
  have hR : ∀ f : Fin (m+1) → E, |(rows u f).det| *
      ∏ i, facetMass (convexHull ℝ (T i : Set (Space (m+1)))) (vsign u ξ f i • u (f i)) =
      ∑ τ ∈ Finset.univ.filter (fun τ => Cell (ka T) (ww T) (cst T ξ) τ),
        (volume (U (ka T) (ww T) τ 1)).toReal *
        if (rows u f).det ≠ 0 ∧ In T (fun i => vsign u ξ f i • u (f i)) τ then (1:ℝ) else 0 := by
    intro f
    by_cases hf : (rows u f).det = 0
    · rw [hf, abs_zero, zero_mul]
      exact (Finset.sum_eq_zero fun τ _ => by rw [if_neg fun h => h.1 rfl, mul_zero]).symm
    · rw [vertex_term T hne u hu1 ξ hξ f hf, ← Finset.filter_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun τ _ => ?_
      by_cases h : In T (fun i => vsign u ξ f i • u (f i)) τ
      · rw [if_pos h, if_pos ⟨hf, h⟩, mul_one]
      · rw [if_neg h, if_neg fun h' => h h'.2, mul_zero]
  rw [Finset.sum_congr rfl fun f _ => hR f, Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  rw [← Finset.mul_sum]
  by_cases hv : volume (U (ka T) (ww T) τ 1) = 0
  · rw [hv]; simp
  congr 1
  symm
  refine count T hne E (fun i v hv0 hv1 => ?_) u hu1 hpar hinj hsp ξ hξ τ (Finset.mem_filter.1 hτ).2 hv
  refine hP i v ⟨hv0, ?_⟩
  rw [hPv]; exact hv1
end Main
end OMA.P_arxiv_2504_16678_R1_H3_R1_H3_R1_H1
theorem OMA.solution : OMA.R_arxiv_2504_16678_R1_H3_R1_H3_R1.H1 := by
  intro n hn E hE u hu ξ hξ P hP
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact OMA.P_arxiv_2504_16678_R1_H3_R1_H3_R1_H1.vertex_formula E hE u hu ξ hξ P hP
