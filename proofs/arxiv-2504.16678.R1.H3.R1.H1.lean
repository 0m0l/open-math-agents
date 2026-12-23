import OMAReductions.R_arxiv_2504_16678_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Positivity of the Euler evaluation of `n` cone representatives.

The volume of `t 0 • C 0 + ... ` is cut into mixed cells. A point `z` of the sum has a unique
lexicographically minimal representation as a combination of the vertices. The support of this
representation is the cell of `z`. Optimality only depends on the support, so the volume of a cell
is a constant times a monomial in `t`. Hence all coefficients of the volume polynomial are
nonnegative. A first cost that vanishes exactly on the chosen facets makes the facet cell occur.
-/

namespace OMA.P_arxiv_2504_16678_R1_H3_R1_H1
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

open Classical in
lemma positive {m : ℕ} (T : Fin (m+1) → Finset (Space (m+1))) (u : Fin (m+1) → Space (m+1))
    (hu : LinearIndependent ℝ u) (a : Fin (m+1) → ℝ)
    (h1 : ∀ i, ∀ x ∈ convexHull ℝ (T i : Set (Space (m+1))), dot (u i) x ≤ a i)
    (h2 : ∀ i, (Fa (convexHull ℝ (T i : Set (Space (m+1)))) (u i) (a i)).Nonempty)
    (h3 : ∀ i, Module.finrank ℝ (affineSpan ℝ
      (Fa (convexHull ℝ (T i : Set (Space (m+1)))) (u i) (a i))).direction = m + 1 - 1) :
    0 < scalarProduct (List.ofFn fun i =>
      ((m + 1 - 1, convexHull ℝ (T i : Set (Space (m+1)))) : Factor (m+1))) := by
  have hT : ∀ i, (T i).Nonempty := fun i => by
    obtain ⟨x, hx, _⟩ := h2 i
    exact Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hx⟩)
  set c : Ix T → ℝ := fun j => a j.1 - dot (u j.1) j.2 with hc
  have hc0 : ∀ j, 0 ≤ c j := fun j => sub_nonneg.mpr
    (h1 j.1 _ (subset_convexHull ℝ _ (Finset.mem_coe.mpr j.2.2)))
  set G := Finset.univ.filter (fun τ => Cell (ka T) (ww T) c τ) with hG
  set v : Finset (Ix T) → ℝ := fun τ =>
    (volume (U (ka T) (ww T) τ 1)).toReal with hv
  set e : Finset (Ix T) → Fin (m+1) → ℕ := fun τ i => Module.finrank ℝ (X (ka T) τ i) with he
  -- directions map injectively into the space
  have hdir : ∀ τ i, ∀ d ∈ X (ka T) τ i, B (ww T) d =
      Phi m (m+1) (Pi.single i (∑ j, d j • (j.2 : Space (m+1)))) := by
    rintro τ i d ⟨d1, _⟩
    rw [B_ww]
    congr 1
    funext i'
    rw [Fintype.sum_sigma]
    have hz : ∀ i'', i'' ≠ i → ∑ s : T i'', d ⟨i'', s⟩ • (s : Space (m+1)) = 0 := fun i'' h =>
      Finset.sum_eq_zero fun s _ => by rw [d1 ⟨i'', s⟩ fun h' => h h'.2, zero_smul]
    by_cases h : i' = i
    · subst h
      rw [Pi.single_eq_same, Finset.sum_eq_single i' (fun i'' _ h => hz i'' h)
        (fun h => absurd (Finset.mem_univ _) h)]
    · rw [Pi.single_eq_of_ne h, hz i' h]
  have hbd : ∀ τ ∈ G, volume (U (ka T) (ww T) τ 1) ≠ 0 →
      m * (m+1) = ∑ i, e τ i ∧ (∀ i, e τ i ≤ m + 1) ∧
        ((∀ j ∈ τ, c j = 0) → ∀ i, e τ i ≤ m) := by
    intro τ hτ hne
    obtain ⟨g1, g2⟩ := (U_scale (ka T) volume (ww T) (Finset.mem_filter.mp hτ).2
      (t := 1) fun _ => one_pos).2 hne
    let P : ∀ i, X (ka T) τ i →ₗ[ℝ] Space (m+1) := fun i =>
      (Fintype.linearCombination ℝ fun j : Ix T => (j.2 : Space (m+1))).comp (X (ka T) τ i).subtype
    have hP : ∀ i d, P i d = ∑ j, d.1 j • (j.2 : Space (m+1)) := fun i d =>
      Fintype.linearCombination_apply _ _ _
    have hPi : ∀ i, Function.Injective (P i) := fun i => by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro d hd
      apply Subtype.ext
      refine g2 i d.1 d.2 ?_
      rw [hdir τ i d.1 d.2, ← hP, hd, Pi.single_zero, map_zero]
    refine ⟨?_, fun i => ?_, fun hτc i => ?_⟩
    · rw [← g1]
      simp [Module.finrank_pi_fintype]
    · exact (LinearMap.finrank_le_finrank_of_injective (hPi i)).trans
        (Module.finrank_fin_fun ℝ).le
    · have hk : ∀ d, P i d ∈ LinearMap.ker (dl (u i)) := by
        intro d
        rw [LinearMap.mem_ker, hP, map_sum]
        have : ∀ j, dl (u i) (d.1 j • (j.2 : Space (m+1))) = d.1 j * a i := by
          intro j
          rw [map_smul, smul_eq_mul]
          by_cases hj : j ∈ τ ∧ ka T j = i
          · have h4 := hτc j hj.1
            have h6 : ∀ j : Ix T, j.1 = i → c j = 0 → dl (u i) (j.2 : Space (m+1)) = a i := by
              rintro ⟨i', s⟩ h7 h8
              have h7 : i' = i := h7
              subst h7
              exact (sub_eq_zero.mp h8).symm
            rw [h6 j hj.2 h4]
          · rw [d.2.1 j hj, zero_mul, zero_mul]
        simp_rw [this]
        rw [← Finset.sum_mul, d.2.2, zero_mul]
      have h4 := LinearMap.finrank_le_finrank_of_injective
        (f := (P i).codRestrict (LinearMap.ker (dl (u i))) hk)
        (fun x y hxy => hPi i (congrArg Subtype.val hxy))
      rw [ker_finrank (hu.ne_zero i)] at h4
      exact h4
  -- a facet cell with positive volume
  have hex : ∃ τ ∈ G, (∀ j ∈ τ, c j = 0) ∧ volume (U (ka T) (ww T) τ 1) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine facet_vol (C := fun i => convexHull ℝ (T i : Set (Space (m+1))))
      (fun i => (T i).finite_toSet.isCompact_convexHull ℝ) (fun i => convex_convexHull ℝ _) hu h2 h3 ?_
    refine measure_mono_null (t := ⋃ τ ∈ G.filter (fun τ => ∀ j ∈ τ, c j = 0),
      U (ka T) (ww T) τ 1) ?_ ?_
    · rintro z ⟨y, hy, rfl⟩
      have hy' : ∀ i, y i ∈ (1:ℝ) • convexHull ℝ (T i : Set (Space (m+1))) := fun i => by
        rw [one_smul]; exact (hy i (mem_univ i)).1
      have h := fun i => (hull_mem (hT i) one_pos _).mp (hy' i)
      choose g g1 g2 g3 using h
      set l : Ix T → ℝ := fun j => g j.1 j.2 with hl
      have l1 : ∀ j, 0 ≤ l j := fun j => g1 _ _
      have l2 : col (ka T) l = 1 := by funext i; rw [col_ka]; exact g2 i
      have l3 : B (ww T) l = Phi m (m+1) y := by
        rw [B_ww]; congr 1; funext i; exact g3 i
      have l4 : Fintype.linearCombination ℝ c l = 0 := by
        rw [Fintype.linearCombination_apply, Fintype.sum_sigma]
        refine Finset.sum_eq_zero fun i _ => ?_
        have h5 : dl (u i) (y i) = a i := (hy i (mem_univ i)).2
        rw [← g3 i, map_sum] at h5
        have h6 : ∀ s : T i, l ⟨i, s⟩ • c ⟨i, s⟩ =
            g i s * a i - dl (u i) (g i s • (s : Space (m+1))) := fun s => by
          rw [map_smul]
          change g i s * (a i - dl (u i) s) = g i s * a i - g i s * dl (u i) s
          ring
        simp_rw [h6]
        rw [Finset.sum_sub_distrib, h5, ← Finset.sum_mul, g2, one_mul, sub_self]
      obtain ⟨l', p1, p2, p3, p4⟩ := exists_opt (ka T) (ww T) c 1 (z := Phi m (m+1) y)
        ⟨l, ⟨l1, l2⟩, l3⟩
      have p5 : Fintype.linearCombination ℝ c l' ≤ 0 := by
        by_contra h
        push Not at h
        refine p4 l l1 (l2.trans p2.symm) (l3.trans p3.symm) (Or.inl ?_)
        rw [map_sub, l4]; linarith
      have p6 : ∀ j, l' j ≠ 0 → c j = 0 := by
        intro j hj
        rw [Fintype.linearCombination_apply] at p5
        have p7 : ∀ j ∈ Finset.univ, 0 ≤ l' j • c j := fun j _ => mul_nonneg (p1 j) (hc0 j)
        have p8 := (Finset.sum_eq_zero_iff_of_nonneg p7).mp
          (le_antisymm p5 (Finset.sum_nonneg p7)) j (Finset.mem_univ _)
        exact (mul_eq_zero.mp p8).resolve_left hj
      simp only [mem_iUnion, exists_prop]
      refine ⟨Finset.univ.filter fun j => l' j ≠ 0, ?_, l', ⟨sup_support p1, p2⟩, p3⟩
      rw [hG, Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, fun k hk => opt_transfer (ka T) (ww T) (sup_support p1) hk p4⟩,
        fun j hj => p6 j (Finset.mem_filter.mp hj).2⟩
    · refine measure_iUnion_null fun τ => measure_iUnion_null fun hτ => ?_
      have := Finset.mem_filter.mp hτ
      exact hcon τ this.1 this.2
  -- the scalar product as a sum over cells
  have hsum : scalarProduct (List.ofFn fun i =>
      ((m + 1 - 1, convexHull ℝ (T i : Set (Space (m+1)))) : Factor (m+1))) =
      ∑ τ ∈ G, v τ * ∏ i, ∑ s : Fin (m+1+1),
        projectionWeight (m+1) (m+1-1) (s.val+1) * (((s.val+1 : ℕ) : ℝ)) ^ e τ i := by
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
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.prod_mul_distrib]; ring
  rw [hsum]
  have hv0 : ∀ τ, 0 ≤ v τ := fun τ => ENNReal.toReal_nonneg
  have hterm : ∀ τ ∈ G, v τ ≠ 0 → ∏ i, ∑ s : Fin (m+1+1),
        projectionWeight (m+1) (m+1-1) (s.val+1) * (((s.val+1 : ℕ) : ℝ)) ^ e τ i =
        ∏ i, if m + 1 - 1 = e τ i then (1:ℝ) else 0 := fun τ hτ h => by
    refine Finset.prod_congr rfl fun i _ => pw_mono _ _ _ ?_
    exact (hbd τ hτ fun h0 => h (by simp only [hv]; rw [h0]; rfl)).2.1 i
  refine Finset.sum_pos' (fun τ hτ => ?_) ?_
  · by_cases h : v τ = 0
    · rw [h, zero_mul]
    · rw [hterm τ hτ h]
      exact mul_nonneg (hv0 τ) (Finset.prod_nonneg fun i _ => by split_ifs <;> norm_num)
  · obtain ⟨τ, hτ, hτc, hne⟩ := hex
    obtain ⟨q1, _, q2⟩ := hbd τ hτ hne
    have q2 := q2 hτc
    have q3 : ∀ i, e τ i = m := by
      by_contra hcon
      push Not at hcon
      obtain ⟨i, hi⟩ := hcon
      have := Finset.sum_lt_sum (s := Finset.univ) (f := e τ) (g := fun _ => m) (fun i _ => q2 i)
        ⟨i, Finset.mem_univ _, lt_of_le_of_ne (q2 i) hi⟩
      rw [← q1] at this
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
      nlinarith
    have hfin : volume (U (ka T) (ww T) τ 1) ≠ ⊤ := by
      have hK : IsCompact (Phi m (m+1) '' univ.pi fun i =>
          (1 : Fin (m+1) → ℝ) i • convexHull ℝ (T i : Set (Space (m+1)))) :=
        (isCompact_univ_pi fun i => ((T i).finite_toSet.isCompact_convexHull ℝ).smul _).image
          (Phi m (m+1)).continuous_of_finiteDimensional
      rw [← ZZ_eq T hT (t := 1) fun _ => one_pos] at hK
      refine ((measure_mono ?_).trans_lt hK.measure_lt_top).ne
      rintro z ⟨l, ⟨p1, p2⟩, p3⟩
      exact ⟨l, ⟨p1.nonneg, p2⟩, p3⟩
    have hvpos : 0 < v τ := ENNReal.toReal_pos hne hfin
    refine ⟨τ, hτ, ?_⟩
    rw [hterm τ hτ hvpos.ne']
    simp only [q3, Nat.add_sub_cancel, if_true, Finset.prod_const_one, mul_one]
    exact hvpos

lemma line_eq {n : ℕ} {L : Submodule ℝ (Space n)} (hL : Module.finrank ℝ L = 1) {u : Space n}
    (hu : u ∈ L) (h0 : u ≠ 0) : Submodule.span ℝ {u} = L := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_singleton_le_iff_mem]; exact hu
  · rw [hL, finrank_span_singleton h0]

theorem final : OMA.R_arxiv_2504_16678_R1_H3_R1.H1 := by
  intro n hn E hE C hC
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨b, hbQ, hbs, hbi⟩ := exists_linearIndependent ℝ {u : Space (m+1) | ∃ L ∈ E, u ∈ L}
  rw [hE.2] at hbs
  let bb : Module.Basis b ℝ (Space (m+1)) := Module.Basis.mk hbi (by rw [Subtype.range_coe, hbs])
  let e : Fin (m+1) ≃ b := (Pi.basisFun ℝ (Fin (m+1))).indexEquiv bb
  have hfi : LinearIndependent ℝ fun i => (e i : Space (m+1)) := hbi.comp e e.injective
  have hL : ∀ i, ∃ L ∈ E, (e i : Space (m+1)) ∈ L := fun i => hbQ (e i).2
  choose L hLE hLe using hL
  have hu : ∀ i, ∃ u ∈ L i, facetConormal (C i) u := fun i => (hC i).2.2 (L i) (hLE i)
  choose u huL huF using hu
  have hr : ∀ i, ∃ r : ℝ, r • (e i : Space (m+1)) = u i := fun i => by
    have h := huL i
    rw [← line_eq (hE.1 _ (hLE i)) (hLe i) (hfi.ne_zero i)] at h
    exact Submodule.mem_span_singleton.mp h
  choose r hr using hr
  have hr0 : ∀ i, r i ≠ 0 := fun i h => (huF i).1 (by rw [← hr i, h, zero_smul])
  have hui : LinearIndependent ℝ u := by
    have h := hfi.units_smul fun i => Units.mk0 (r i) (hr0 i)
    convert h using 1
    funext i
    exact (hr i).symm
  have hT : ∀ i, ∃ s : Finset (Space (m+1)), convexHull ℝ (s : Set (Space (m+1))) = (C i).val :=
    fun i => (C i).2
  choose T hT using hT
  have ha : ∀ i, ∃ a : ℝ, (∀ x ∈ (C i).val, dot (u i) x ≤ a) ∧
      {x ∈ (C i).val | dot (u i) x = a}.Nonempty ∧
      Module.finrank ℝ (affineSpan ℝ {x ∈ (C i).val | dot (u i) x = a}).direction = m + 1 - 1 :=
    fun i => (huF i).2
  choose a ha1 ha2 ha3 using ha
  have h := positive T u hui a (fun i => by rw [hT i]; exact ha1 i)
    (fun i => by rw [hT i]; exact ha2 i) (fun i => by rw [hT i]; exact ha3 i)
  have he : generatorFactors (List.ofFn C) = List.ofFn fun i =>
      ((m + 1 - 1, convexHull ℝ (T i : Set (Space (m+1)))) : Factor (m+1)) := by
    unfold generatorFactors
    rw [List.map_ofFn]
    congr 1
    funext i
    simp only [Function.comp, hT i]
  rw [he]
  exact h

end OMA.P_arxiv_2504_16678_R1_H3_R1_H1

theorem OMA.solution : OMA.R_arxiv_2504_16678_R1_H3_R1.H1 :=
  OMA.P_arxiv_2504_16678_R1_H3_R1_H1.final
