import OMAReductions.R_arxiv_2504_16678_R1_H3_R1_H3_R1
import Mathlib

/-!
# Minkowski balance and the pairing with a degree-one class

A coherent mixed subdivision of `P` and `Q` with cost zero at one vertex `y` of `Q`: its cells of
type `(n-1, 1)` lie over the facets of `P` joined to a segment from `y` to an extremal vertex.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2504_16678_R1_H3_R1_H3_R1_H3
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



section Gen
variable {m n : ℕ} (T : Fin (m+1) → Finset (Space n))

def prism {n : ℕ} (F : Set (Space n)) (a : Space n) : Set (Space n) :=
  {y | ∃ x ∈ F, ∃ t ∈ Icc (0 : ℝ) 1, y = x + t • a}

/-- the face of `K` exposed by `b` -/
def Ex {n : ℕ} (K : Set (Space n)) (b : Space n) : Set (Space n) :=
  {x | x ∈ K ∧ ∀ z ∈ K, dl b z ≤ dl b x}

noncomputable def YY (l : Ix T → ℝ) (i : Fin (m+1)) : Space n :=
  ∑ s : T i, l ⟨i, s⟩ • (s : Space n)

lemma dl_YY (b : Space n) (l : Ix T → ℝ) (i : Fin (m+1)) :
    dl b (YY T l i) = ∑ s : T i, l ⟨i, s⟩ * dl b (s : Space n) := by
  unfold YY
  rw [map_sum]; exact Finset.sum_congr rfl fun s _ => by rw [map_smul, smul_eq_mul]

lemma mem_hullT (i : Fin (m+1)) (s : T i) :
    (s : Space n) ∈ convexHull ℝ (T i : Set (Space n)) :=
  subset_convexHull ℝ _ (Finset.mem_coe.mpr s.2)

lemma U_sub_ZZ (τ : Finset (Ix T)) : U (ka T) (ww T) τ 1 ⊆ ZZ (ka T) (ww T) 1 := by
  rintro z ⟨l, ⟨p1, p2⟩, p3⟩
  exact ⟨l, ⟨p1.nonneg, p2⟩, p3⟩

open Classical in
lemma U_fin (hT : ∀ i, (T i).Nonempty) (τ : Finset (Ix T)) :
    volume (U (ka T) (ww T) τ 1) ≠ ⊤ := by
  have hK : IsCompact (Phi m n '' univ.pi fun i =>
      (1 : Fin (m+1) → ℝ) i • convexHull ℝ (T i : Set (Space n))) :=
    (isCompact_univ_pi fun i => ((T i).finite_toSet.isCompact_convexHull ℝ).smul _).image
      (Phi m n).continuous_of_finiteDimensional
  rw [← ZZ_eq T hT (t := 1) fun _ => one_pos] at hK
  exact ((measure_mono (U_sub_ZZ T τ)).trans_lt hK.measure_lt_top).ne

/-- the direction space of a colour of a cell, in the ambient space -/
noncomputable def Dr (τ : Finset (Ix T)) (i : Fin (m+1)) : X (ka T) τ i →ₗ[ℝ] Space n :=
  (Fintype.linearCombination ℝ fun j : Ix T => (j.2 : Space n)).comp (X (ka T) τ i).subtype

open Classical in
lemma YY_X (τ : Finset (Ix T)) (i : Fin (m+1)) (d : X (ka T) τ i) (k : Fin (m+1)) :
    YY T d.1 k = if k = i then Dr T τ i d else 0 := by
  have hz : ∀ i'', i'' ≠ i → ∑ s : T i'', d.1 ⟨i'', s⟩ • (s : Space n) = 0 := fun i'' h =>
    Finset.sum_eq_zero fun s _ => by rw [d.2.1 ⟨i'', s⟩ fun h' => h h'.2, zero_smul]
  split_ifs with h
  · subst h
    show _ = Fintype.linearCombination ℝ (fun j : Ix T => (j.2 : Space n)) d.1
    rw [Fintype.linearCombination_apply, Fintype.sum_sigma,
      Finset.sum_eq_single k (fun i'' _ h => hz i'' h) (fun h => absurd (Finset.mem_univ _) h)]
    rfl
  · exact hz k h

/-- the scalar product is the sum of the volumes of the cells of type `(m, ..., m)` -/
lemma sp_cells (hT : ∀ i, (T i).Nonempty) (q : Fin (m+1) → ℕ) (c : Ix T → ℝ) : by
    classical exact scalarProduct (List.ofFn fun i =>
      ((q i, convexHull ℝ (T i : Set (Space n))) : Factor n)) =
      ∑ τ ∈ Finset.univ.filter (fun τ => Cell (ka T) (ww T) c τ),
        (volume (U (ka T) (ww T) τ 1)).toReal *
          (if ∀ i, Module.finrank ℝ (X (ka T) τ i) = q i then 1 else 0) := by
  classical
  set G := Finset.univ.filter (fun τ => Cell (ka T) (ww T) c τ) with hG
  set v : Finset (Ix T) → ℝ := fun τ =>
    (volume (U (ka T) (ww T) τ 1)).toReal with hv
  set e : Finset (Ix T) → Fin (m+1) → ℕ := fun τ i => Module.finrank ℝ (X (ka T) τ i) with he
  have hbd : ∀ τ ∈ G, volume (U (ka T) (ww T) τ 1) ≠ 0 → ∀ i, e τ i ≤ n := by
    intro τ hτ hne i
    obtain ⟨-, g2⟩ := (U_scale (ka T) volume (ww T) (Finset.mem_filter.mp hτ).2
      (t := 1) fun _ => one_pos).2 hne
    have hPi : Function.Injective (Dr T τ i) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro d hd
      apply Subtype.ext
      refine g2 i d.1 d.2 ?_
      rw [B_ww]
      have : (fun k => ∑ s : T k, d.1 ⟨k, s⟩ • (s : Space n)) = 0 := by
        funext k
        have := YY_X T τ i d k
        rw [hd, ite_self] at this
        exact this
      rw [this, map_zero]
    exact (LinearMap.finrank_le_finrank_of_injective hPi).trans (Module.finrank_fin_fun ℝ).le
  rw [sp_eq, S_ofFn]
  have h4 : ∀ t : Fin (m+1) → Fin (n+1), relativeTranslationVolume (List.ofFn fun i =>
      (((t i).val+1 : ℕ) : ℝ) • convexHull ℝ (T i : Set (Space n))) =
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
  have h5 : ∏ i, ∑ s : Fin (n+1),
      projectionWeight n (q i) (s.val+1) * (((s.val+1 : ℕ) : ℝ)) ^ e τ i =
      if ∀ i, Module.finrank ℝ (X (ka T) τ i) = q i then (1:ℝ) else 0 := by
    rw [Finset.prod_congr rfl fun i _ => pw_mono n (q i) (e τ i) (hbd τ hτ hv0 i)]
    split_ifs with h
    · exact Finset.prod_eq_one fun i _ => if_pos (h i).symm
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg fun h => hi h.symm)
  rw [← h5, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib]; ring

lemma dl_add (a b x : Space n) : dl (a + b) x = dl a x + dl b x := by
  show dot _ _ = dot _ _ + dot _ _
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma dl_smul (c : ℝ) (a x : Space n) : dl (c • a) x = c * dl a x := by
  show dot _ _ = _ * dot _ _
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma dl_sum {ι : Type*} (S : Finset ι) (a : ι → Space n) (x : Space n) :
    dl (∑ i ∈ S, a i) x = ∑ i ∈ S, dl (a i) x := by
  classical
  induction S using Finset.induction_on with
  | empty => show dot _ _ = _; simp [dot]
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, dl_add, ih]

lemma dl_self_zero {a : Space n} (h : dl a a = 0) : a = 0 := by
  have h1 : ∑ i, a i * a i = 0 := h
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (a i)).mp h1
  funext i
  exact mul_self_eq_zero.mp (h2 i (Finset.mem_univ _))

/-- a nonnegative perturbation does not improve a cell -/
lemma perturb (c : Ix T → ℝ) (τ : Finset (Ix T)) (hcell : by
      classical exact Cell (ka T) (ww T) c τ) (d : Ix T → ℝ)
    (h1 : ∀ j, j ∉ τ → 0 ≤ d j) (h2 : ∀ k, ∑ s : T k, d ⟨k, s⟩ = 0) (δ : Space n)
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

noncomputable def facetMass {n : ℕ} (P : Set (Space n)) (u : Space n) : ℝ :=
  (volume {y : Space n | ∃ x ∈ P, (∀ z ∈ P, dot u z ≤ dot u x) ∧
    ∃ t ∈ Set.Icc (0 : ℝ) 1, y = x + t • u}).toReal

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

lemma par_of_ker {a a' : Space n} (ha : dl a a = 1)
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

lemma range_le (τ : Finset (Ix T)) (i : Fin (m+1)) (b : Space n) (a : ℝ)
    (h : ∀ s : T i, (⟨i, s⟩ : Ix T) ∈ τ → dl b (s : Space n) = a) :
    LinearMap.range (Dr T τ i) ≤ LinearMap.ker (dl b) := by
  rintro _ ⟨d, rfl⟩
  rw [LinearMap.mem_ker, Dr_YY, dl_YY]
  calc _ = ∑ s : T i, d.1 ⟨i, s⟩ * a := by
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hs : (⟨i, s⟩ : Ix T) ∈ τ
        · rw [h s hs]
        · rw [d.2.1 _ fun h => hs h.1, zero_mul, zero_mul]
    _ = 0 := by rw [← Finset.sum_mul, X_sum, zero_mul]

lemma range_le_span (τ : Finset (Ix T)) (i : Fin (m+1)) (F : Set (Space n))
    (h : ∀ s : T i, (⟨i, s⟩ : Ix T) ∈ τ → (s : Space n) ∈ F) (e : Space n) (he : e ∈ F) :
    LinearMap.range (Dr T τ i) ≤ vectorSpan ℝ F := by
  rintro _ ⟨d, rfl⟩
  have : Dr T τ i d = ∑ s : T i, d.1 ⟨i, s⟩ • ((s : Space n) - e) := by
    rw [Dr_YY]
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, X_sum, zero_smul, sub_zero]; rfl
  rw [this]
  refine Submodule.sum_mem _ fun s _ => ?_
  by_cases hs : (⟨i, s⟩ : Ix T) ∈ τ
  · exact Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (h s hs) he)
  · rw [d.2.1 _ fun h => hs h.1, zero_smul]; exact Submodule.zero_mem _

lemma sign_facts {r : ℝ} (h : r ≠ 0) :
    |Real.sign r| = 1 ∧ Real.sign r * Real.sign r = 1 ∧ |r| * Real.sign r = r := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; norm_num
  · rw [Real.sign_of_pos h, abs_of_pos h]; norm_num

end Gen

section Mink
variable {n : ℕ} (T : Fin (1+1) → Finset (Space n))

lemma YY_single (i : Fin (1+1)) (q : T i) (k : Fin (1+1)) :
    YY T (Pi.single (⟨i, q⟩ : Ix T) (1:ℝ)) k = if k = i then (q : Space n) else 0 := by
  classical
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

lemma sum_single' (i : Fin (1+1)) (q : T i) (k : Fin (1+1)) :
    ∑ s : T k, (Pi.single (⟨i, q⟩ : Ix T) (1:ℝ) : Ix T → ℝ) ⟨k, s⟩ = if k = i then 1 else 0 := by
  classical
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

lemma X_sum_all (τ : Finset (Ix T)) (i : Fin (1+1)) (d : X (ka T) τ i) (k : Fin (1+1)) :
    ∑ s : T k, d.1 ⟨k, s⟩ = 0 := by
  by_cases hk : k = i
  · subst hk; exact X_sum T τ k d
  · exact Finset.sum_eq_zero fun s _ => d.2.1 _ fun h => hk h.2

/-- first order optimality of a cell -/
lemma opt_move (c : Ix T → ℝ) (τ : Finset (Ix T)) (hcell : by
      classical exact Cell (ka T) (ww T) c τ) (a : X (ka T) τ 0) (b : X (ka T) τ 1)
    (i : Fin (1+1)) (s j : T i) (hj : (⟨i, j⟩ : Ix T) ∈ τ)
    (hbal : (if i = 0 then (s : Space n) - (j : Space n) else 0) + Dr T τ 0 a =
      (if i = 1 then (s : Space n) - (j : Space n) else 0) + Dr T τ 1 b) :
    0 ≤ c ⟨i, s⟩ - c ⟨i, j⟩ + Fintype.linearCombination ℝ c a.1 +
      Fintype.linearCombination ℝ c b.1 := by
  classical
  have hneg1 : ∀ (l : Ix T → ℝ) k, YY T (-l) k = -YY T l k := fun l k => by simp [YY]
  have hN := perturb T c τ hcell
    ((Pi.single (⟨i, s⟩ : Ix T) (1:ℝ) + -Pi.single (⟨i, j⟩ : Ix T) (1:ℝ)) + (a.1 + b.1))
    (fun q hq => by
      have h1 : (Pi.single (⟨i, j⟩ : Ix T) (1:ℝ) : Ix T → ℝ) q = 0 :=
        Pi.single_eq_of_ne (fun h => hq (by rw [h]; exact hj)) _
      have h2 : 0 ≤ (Pi.single (⟨i, s⟩ : Ix T) (1:ℝ) : Ix T → ℝ) q := by
        rw [Pi.single_apply]; split_ifs <;> norm_num
      have h3 := a.2.1 q fun h => hq h.1
      have h4 := b.2.1 q fun h => hq h.1
      rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.neg_apply, h1, h3, h4]; linarith)
    (fun k => by
      simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      rw [X_sum_all, X_sum_all, sum_single', sum_single']; ring)
    ((if i = 0 then (s : Space n) - (j : Space n) else 0) + Dr T τ 0 a) (fun k => by
      rw [YY_add, YY_add, YY_add, hneg1, YY_single, YY_single, YY_X, YY_X]
      fin_cases k
      · fin_cases i <;> simp [sub_eq_add_neg]
      · show _ = _
        rw [hbal]
        fin_cases i <;> simp [sub_eq_add_neg])
  have hc : ¬ Fintype.linearCombination ℝ c
      ((Pi.single (⟨i, s⟩ : Ix T) (1:ℝ) + -Pi.single (⟨i, j⟩ : Ix T) (1:ℝ)) + (a.1 + b.1)) < 0 :=
    fun h => hN (Or.inl h)
  rw [not_lt] at hc
  have e : ∀ q : Ix T, Fintype.linearCombination ℝ c (Pi.single q (1:ℝ)) = c q := fun q => by
    rw [Fintype.linearCombination_apply_single, one_smul]
  rw [map_add, map_add, map_neg, e, e, map_add] at hc
  linarith

noncomputable def cg (g : Space n → ℝ) (j : Ix T) : ℝ := if j.1 = 1 then g j.2 else 0

/-- cost function on the second body that sees only the pairs `(y, q)` with `q` extremal -/
structure Good (W : Set (Space n)) (y : Space n) (g : Space n → ℝ) : Prop where
  mem : y ∈ T 1
  zero : g y = 0
  pos : ∀ q ∈ T 1, q ≠ y → 0 < g q
  inj : ∀ q ∈ T 1, ∀ q' ∈ T 1, q ≠ y → q' ≠ y → g q = g q' → q = q'
  slope : ∀ w ∈ W, ∀ q ∈ T 1, ∀ q' ∈ T 1, q ≠ y → q' ≠ y → 0 < dl w (y - q') →
    dl w (y - q') < dl w (y - q) → g q * dl w (y - q') < g q' * dl w (y - q)

lemma exists_good (W : Set (Space n)) (hW : W.Finite) (y : Space n) (hy : y ∈ T 1) :
    ∃ g, Good T W y g := by
  classical
  set e : Space n → ℝ := fun q => if h : q ∈ T 1 then (((T 1).equivFin ⟨q, h⟩).val : ℝ) else 0 with he
  have he0 : ∀ q, 0 ≤ e q := fun q => by rw [he]; dsimp only; split_ifs <;> positivity
  have hei : ∀ q ∈ T 1, ∀ q' ∈ T 1, e q = e q' → q = q' := by
    intro q hq q' hq' h
    simp only [he, dif_pos hq, dif_pos hq'] at h
    have h1 := (T 1).equivFin.injective (Fin.ext (Nat.cast_injective h))
    exact congrArg Subtype.val h1
  have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ w ∈ hW.toFinset, ∀ q ∈ T 1, ∀ q' ∈ T 1,
      dl w (y - q') < dl w (y - q) →
        (1 + ε * e q) * dl w (y - q') < (1 + ε * e q') * dl w (y - q) := by
    rw [Filter.eventually_all_finset]; intro w _
    rw [Filter.eventually_all_finset]; intro q _
    rw [Filter.eventually_all_finset]; intro q' _
    by_cases h : dl w (y - q') < dl w (y - q)
    · have hc : ContinuousAt (fun ε : ℝ => (1 + ε * e q') * dl w (y - q) -
          (1 + ε * e q) * dl w (y - q')) 0 := by fun_prop
      have h0 : 0 < (fun ε : ℝ => (1 + ε * e q') * dl w (y - q) -
          (1 + ε * e q) * dl w (y - q')) 0 := by
        show 0 < (1 + 0 * e q') * dl w (y - q) - (1 + 0 * e q) * dl w (y - q')
        linarith
      filter_upwards [(hc.eventually (lt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds] with ε hε _
      linarith
    · exact Filter.Eventually.of_forall fun ε h' => absurd h' h
  obtain ⟨ε, hε, hε0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := hε0
  refine ⟨fun q => if q = y then 0 else 1 + ε * e q, hy, if_pos rfl, fun q _ hq => ?_,
    fun q hq q' hq' h1 h2 h => ?_, fun w hw q hq q' hq' h1 h2 _ h => ?_⟩
  · simp only [if_neg hq]
    have := mul_nonneg hε0.le (he0 q); linarith
  · simp only [if_neg h1, if_neg h2] at h
    exact hei q hq q' hq' (mul_left_cancel₀ hε0.ne' (by linarith))
  · simp only [if_neg h1, if_neg h2]
    exact hε w (hW.mem_toFinset.2 hw) q hq q' hq' h

variable {T}

/-- `q` is the vertex of the second body joined to `y` over the normal `w` -/
structure Best (T : Fin (1+1) → Finset (Space n)) (y : Space n) (g : Space n → ℝ) (w : Space n)
    (lam : ℝ) (q : Space n) : Prop where
  lam_pos : 0 < lam
  mem : q ∈ T 1
  ne : q ≠ y
  eq : lam * dl w (y - q) = g q
  le : ∀ q' ∈ T 1, lam * dl w (y - q') ≤ g q'

lemma Best.pos {W : Set (Space n)} {y : Space n} {g : Space n → ℝ} (hg : Good T W y g)
    {w : Space n} {lam : ℝ} {q : Space n} (h : Best T y g w lam q) : 0 < dl w (y - q) := by
  have := hg.pos q h.mem h.ne
  rw [← h.eq] at this
  exact (pos_iff_pos_of_mul_pos this).1 h.lam_pos

lemma Best.max {W : Set (Space n)} {y : Space n} {g : Space n → ℝ} (hg : Good T W y g)
    {w : Space n} (hw : w ∈ W) {lam : ℝ} {q : Space n} (h : Best T y g w lam q)
    (q' : Space n) (hq' : q' ∈ T 1) : dl w (y - q') ≤ dl w (y - q) := by
  by_contra hcon
  push Not at hcon
  have h0 := h.pos hg
  have hy : q' ≠ y := by
    rintro rfl
    rw [sub_self, map_zero] at hcon; linarith
  have h1 := hg.slope w hw q' hq' q h.mem hy h.ne h0 hcon
  have h2 := mul_le_mul_of_nonneg_right (h.le q' hq') h0.le
  rw [← h.eq] at h1
  nlinarith

lemma Best.eq_of {W : Set (Space n)} {y : Space n} {g : Space n → ℝ} (hg : Good T W y g)
    {w : Space n} (hw : w ∈ W) {lam lam' : ℝ} {q q' : Space n} (h : Best T y g w lam q)
    (h' : Best T y g w lam' q') : q = q' := by
  have h1 := le_antisymm (h.max hg hw q' h'.mem) (h'.max hg hw q h.mem)
  have a := h.le q' h'.mem
  have b := h'.le q h.mem
  rw [h1, h.eq] at a
  rw [← h1, h'.eq] at b
  exact hg.inj q h.mem q' h'.mem h.ne h'.ne (le_antisymm a b)

lemma exists_best {W : Set (Space n)} {y : Space n} {g : Space n → ℝ} (hg : Good T W y g)
    {w : Space n} (h : ∃ q ∈ T 1, 0 < dl w (y - q)) : ∃ lam q, Best T y g w lam q := by
  classical
  obtain ⟨q0, h0, h0'⟩ := h
  obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image ((T 1).filter fun q => 0 < dl w (y - q))
    (fun q => g q / dl w (y - q)) ⟨q0, Finset.mem_filter.2 ⟨h0, h0'⟩⟩
  obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
  have hne : q ≠ y := by rintro rfl; rw [sub_self, map_zero] at hq2; exact lt_irrefl _ hq2
  have hl : 0 < g q / dl w (y - q) := div_pos (hg.pos q hq1 hne) hq2
  refine ⟨g q / dl w (y - q), q, hl, hq1, hne, div_mul_cancel₀ _ hq2.ne', fun q' hq' => ?_⟩
  by_cases h : 0 < dl w (y - q')
  · have := hmin q' (Finset.mem_filter.2 ⟨hq', h⟩)
    rwa [le_div_iff₀ h] at this
  · have h1 : 0 ≤ g q' := by
      by_cases hy : q' = y
      · rw [hy, hg.zero]
      · exact (hg.pos q' hq' hy).le
    push Not at h
    exact (mul_nonpos_of_nonneg_of_nonpos hl.le h).trans h1

def In2 (T : Fin (1+1) → Finset (Space n)) (y w q : Space n) (τ : Finset (Ix T)) : Prop :=
  (∀ s : T 0, (⟨0, s⟩ : Ix T) ∈ τ → (s : Space n) ∈ Ex (convexHull ℝ (T 0 : Set (Space n))) w) ∧
  ∀ s : T 1, (⟨1, s⟩ : Ix T) ∈ τ → (s : Space n) = y ∨ (s : Space n) = q

lemma cost2 (g : Space n → ℝ) (l : Ix T → ℝ) :
    Fintype.linearCombination ℝ (cg T g) l = ∑ s : T 1, l ⟨1, s⟩ * g s := by
  rw [Fintype.linearCombination_apply, Fintype.sum_sigma, Fin.sum_univ_two]
  simp [cg]

def FS (T : Fin (1+1) → Finset (Space n)) (w y q : Space n) : Set (Fin (1+1) → Space n) :=
  {p | p 0 ∈ Ex (convexHull ℝ (T 0 : Set (Space n))) w ∧ p 1 ∈ segment ℝ y q}

open Classical in
/-- the set over a facet and the segment `[y, q]` is a union of cells -/
lemma face_cells2 (hT : ∀ i, (T i).Nonempty) {W : Set (Space n)} {y : Space n} {g : Space n → ℝ}
    (hg : Good T W y g) {w : Space n} (hw : w ∈ W) {lam : ℝ} {q : Space n}
    (h : Best T y g w lam q) :
    Phi 1 n '' FS T w y q =
      ⋃ τ ∈ (Finset.univ.filter fun τ => Cell (ka T) (ww T) (cg T g) τ ∧ In2 T y w q τ),
        U (ka T) (ww T) τ 1 := by
  classical
  ext z
  simp only [mem_iUnion, exists_prop, Finset.mem_filter, Finset.mem_univ, true_and]
  have hyq : y ≠ q := h.ne.symm
  constructor
  · rintro ⟨p, ⟨hp0, a, b, ha, hb, hab, hp1⟩, rfl⟩
    obtain ⟨u0, u1, u2, u3⟩ := (hull_mem (hT 0) one_pos (p 0)).mp (by rw [one_smul]; exact hp0.1)
    -- a representation of the point with optimal cost
    let l1 : T 1 → ℝ := a • Pi.single ⟨y, hg.mem⟩ 1 + b • Pi.single ⟨q, h.mem⟩ 1
    let l : Ix T → ℝ := fun j => Fin.cases (motive := fun i => T i → ℝ) u0
      (fun i => Fin.cases (motive := fun i : Fin 1 => T i.succ → ℝ) l1 (fun i => i.elim0) i) j.1 j.2
    have e0 : ∀ s : T 0, l ⟨0, s⟩ = u0 s := fun s => rfl
    have e1 : ∀ s : T 1, l ⟨1, s⟩ = l1 s := fun s => rfl
    have hl1 : ∀ f : T 1 → ℝ, ∑ s, l1 s * f s = a * f ⟨y, hg.mem⟩ + b * f ⟨q, h.mem⟩ := by
      intro f
      simp only [l1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        mul_assoc]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      simp [Pi.single_apply]
    have hl0 : ∀ j, 0 ≤ l j := by
      rintro ⟨i, s⟩
      fin_cases i
      · exact u1 s
      · show 0 ≤ l1 s
        simp only [l1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs <;> simp [ha, hb]
        linarith
    have hs1 : ∑ s, l1 s = 1 := by have := hl1 fun _ => 1; simpa [hab] using this
    have hcol : col (ka T) l = 1 := by
      funext i; rw [col_ka]
      fin_cases i
      · exact u2
      · exact hs1
    have hY0 : YY T l 0 = p 0 := u3
    have hY1 : YY T l 1 = p 1 := by
      rw [← hp1]
      funext k
      have := hl1 fun s => (s : Space n) k
      simpa [YY, e1, Finset.sum_apply] using this
    have hB : B (ww T) l = Phi 1 n p := by
      rw [B_ww]; congr 1; funext i
      fin_cases i
      · exact hY0
      · exact hY1
    obtain ⟨l', p1, p2, p3, p4⟩ := exists_opt (ka T) (ww T) (cg T g) 1 (z := Phi 1 n p)
      ⟨l, ⟨hl0, hcol⟩, hB⟩
    have hcost : Fintype.linearCombination ℝ (cg T g) l' ≤
        Fintype.linearCombination ℝ (cg T g) l := by
      by_contra hcon
      push Not at hcon
      refine p4 l hl0 (hcol.trans p2.symm) (hB.trans p3.symm) (Or.inl ?_)
      rw [map_sub]; linarith
    have q2 : ∀ i, ∑ s : T i, l' ⟨i, s⟩ = 1 := fun i => by rw [← col_ka, p2]; rfl
    have hcl : Fintype.linearCombination ℝ (cg T g) l = lam * dl w (y - p 1) := by
      rw [cost2]
      simp only [e1]
      rw [hl1 fun s => g s, hg.zero, ← h.eq, ← hp1]
      have : y - (a • y + b • q) = b • (y - q) := by
        rw [smul_sub]
        have : y = (a + b) • y := by rw [hab, one_smul]
        nth_rewrite 1 [this]; rw [add_smul]; abel
      rw [this, map_smul, smul_eq_mul]; ring
    have hdiff : YY T l' 0 - YY T l' 1 = p 0 - p 1 := by
      have h1 : Phi 1 n (YY T l') = Phi 1 n p := by rw [← p3, B_ww]; rfl
      exact congrFun h1 0
    have hK : YY T l' 0 ∈ convexHull ℝ (T 0 : Set (Space n)) := by
      have := (hull_mem (hT 0) one_pos (YY T l' 0)).mpr
        ⟨fun s => l' ⟨0, s⟩, fun s => p1 _, q2 0, rfl⟩
      rwa [one_smul] at this
    have hx := hp0.2 _ hK
    have hdw : dl w (YY T l' 0) - dl w (YY T l' 1) = dl w (p 0) - dl w (p 1) := by
      rw [← map_sub, hdiff, map_sub]
    have hsum1 : ∑ s : T 1, l' ⟨1, s⟩ * (g s - lam * dl w (y - s)) =
        Fintype.linearCombination ℝ (cg T g) l' - lam * dl w (y - YY T l' 1) := by
      rw [cost2, map_sub, dl_YY]
      simp only [mul_sub, Finset.sum_sub_distrib, map_sub]
      rw [← Finset.sum_mul, q2, one_mul, Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl fun s _ => by ring
    have hnn1 : ∀ s ∈ (Finset.univ : Finset (T 1)),
        0 ≤ l' ⟨1, s⟩ * (g s - lam * dl w (y - s)) := fun s _ =>
      mul_nonneg (p1 _) (sub_nonneg.2 (h.le s s.2))
    have hA := Finset.sum_nonneg hnn1
    rw [hsum1, map_sub] at hA
    rw [hcl, map_sub] at hcost
    have hxx := mul_le_mul_of_nonneg_left hx h.lam_pos.le
    have hdw' : lam * dl w (YY T l' 0) - lam * dl w (YY T l' 1) =
        lam * dl w (p 0) - lam * dl w (p 1) := by rw [← mul_sub, hdw, mul_sub]
    rw [mul_sub] at hA hcost
    have hA0 : ∑ s : T 1, l' ⟨1, s⟩ * (g s - lam * dl w (y - s)) = 0 := by
      rw [hsum1, map_sub, mul_sub]; linarith
    have hE0 : dl w (YY T l' 0) = dl w (p 0) :=
      mul_left_cancel₀ h.lam_pos.ne' (by linarith)
    refine ⟨Finset.univ.filter fun j => l' j ≠ 0, ⟨fun k hk =>
      opt_transfer (ka T) (ww T) (sup_support p1) hk p4, ?_, ?_⟩, l', ⟨sup_support p1, p2⟩, p3⟩
    · intro s hj
      have hj : l' ⟨0, s⟩ ≠ 0 := (Finset.mem_filter.1 hj).2
      have hsum : ∑ s : T 0, l' ⟨0, s⟩ * (dl w (p 0) - dl w (s : Space n)) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [← Finset.sum_mul, q2, ← dl_YY, hE0]; ring
      have hnn : ∀ s ∈ (Finset.univ : Finset (T 0)),
          0 ≤ l' ⟨0, s⟩ * (dl w (p 0) - dl w (s : Space n)) := fun s _ =>
        mul_nonneg (p1 _) (by linarith [hp0.2 _ (mem_hullT T 0 s)])
      have h4 := ((Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum) s (Finset.mem_univ s)
      have h5 := (mul_eq_zero.1 h4).resolve_left hj
      refine ⟨mem_hullT T 0 s, fun z hz => ?_⟩
      have := hp0.2 z hz
      linarith
    · intro s hj
      have hj : l' ⟨1, s⟩ ≠ 0 := (Finset.mem_filter.1 hj).2
      have h4 := ((Finset.sum_eq_zero_iff_of_nonneg hnn1).1 hA0) s (Finset.mem_univ s)
      have h5 := (mul_eq_zero.1 h4).resolve_left hj
      by_contra hcon
      push Not at hcon
      have hb : Best T y g w lam s := ⟨h.lam_pos, s.2, hcon.1, by linarith, h.le⟩
      exact hcon.2 (hb.eq_of hg hw h)
  · rintro ⟨τ, ⟨-, hin0, hin1⟩, l, ⟨hl, hcol⟩, rfl⟩
    have q2 : ∀ i, ∑ s : T i, l ⟨i, s⟩ = 1 := fun i => by rw [← col_ka, hcol]; rfl
    refine ⟨YY T l, ⟨⟨?_, fun z hz => ?_⟩, ?_⟩, (B_ww T l).symm⟩
    · have := (hull_mem (hT 0) one_pos (YY T l 0)).mpr ⟨fun s => l ⟨0, s⟩, fun s => hl.nonneg _, q2 0, rfl⟩
      rwa [one_smul] at this
    · rw [dl_YY]
      calc dl w z = ∑ s : T 0, l ⟨0, s⟩ * dl w z := by rw [← Finset.sum_mul, q2, one_mul]
        _ ≤ _ := by
          refine Finset.sum_le_sum fun s _ => ?_
          by_cases hs : (⟨0, s⟩ : Ix T) ∈ τ
          · exact mul_le_mul_of_nonneg_left ((hin0 _ hs).2 z hz) (hl.nonneg _)
          · rw [hl.2 _ hs, zero_mul, zero_mul]
    · have hsum : YY T l 1 =
          ∑ s : T 1, l ⟨1, s⟩ • (if (⟨1, s⟩ : Ix T) ∈ τ then (s : Space n) else y) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        split_ifs with hs
        · rfl
        · rw [hl.2 _ hs, zero_smul, zero_smul]
      rw [hsum]
      refine (convex_segment y q).sum_mem (fun s _ => hl.nonneg _) (q2 1) fun s _ => ?_
      split_ifs with hs
      · rcases hin1 s hs with h1 | h1
        · rw [h1]; exact left_mem_segment ℝ y q
        · rw [h1]; exact right_mem_segment ℝ y q
      · exact left_mem_segment ℝ y q

lemma shear_vol (F : Set (Space n)) (w v : Space n) (hw : dl w w = 1) (a : ℝ)
    (hF : ∀ x ∈ F, dl w x = a) :
    (volume {z : Space n | ∃ x ∈ F, ∃ t ∈ Icc (0:ℝ) 1, z = x + t • v}).toReal =
      |dl w v| * (volume (prism F w)).toReal := by
  set A : Space n →ₗ[ℝ] Space n := LinearMap.transvection (dl w) (v - w) with hA
  have hAa : ∀ x, A x = x + dl w x • (v - w) := fun x => by
    rw [hA, LinearMap.transvection.apply]
  have hdet : LinearMap.det A = dl w v := by
    rw [hA, LinearMap.transvection.det, map_sub, hw]; ring
  have hS : {z : Space n | ∃ x ∈ F, ∃ t ∈ Icc (0:ℝ) 1, z = x + t • v} =
      (fun z => z + a • (v - w)) ⁻¹' (A '' prism F w) := by
    have key : ∀ x ∈ F, ∀ t : ℝ, A (x + t • w) = x + t • v + a • (v - w) := by
      intro x hx t
      rw [hAa, map_add, map_smul, hw, hF x hx, smul_eq_mul, mul_one, add_smul, smul_sub t]
      abel
    ext z
    constructor
    · rintro ⟨x, hx, t, ht, rfl⟩
      exact ⟨x + t • w, ⟨x, hx, t, ht, rfl⟩, key x hx t⟩
    · rintro ⟨_, ⟨x, hx, t, ht, rfl⟩, h⟩
      refine ⟨x, hx, t, ht, ?_⟩
      rw [key x hx t] at h
      exact (add_right_cancel h).symm
  rw [hS, measure_preimage_add_right, Measure.addHaar_image_linearMap, hdet, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]

open Classical in
lemma normal_term (hT : ∀ i, (T i).Nonempty) {W : Set (Space n)} {y : Space n} {g : Space n → ℝ}
    (hg : Good T W y g) {w : Space n} (hw : w ∈ W) (hw1 : dl w w = 1) {lam : ℝ} {q : Space n}
    (h : Best T y g w lam q) :
    facetMass (convexHull ℝ (T 0 : Set (Space n))) w * dl w (y - q) =
      ∑ τ ∈ (Finset.univ.filter fun τ => Cell (ka T) (ww T) (cg T g) τ ∧ In2 T y w q τ),
        (volume (U (ka T) (ww T) τ 1)).toReal := by
  have hU : (volume (Phi 1 n '' FS T w y q)).toReal =
      ∑ τ ∈ (Finset.univ.filter fun τ => Cell (ka T) (ww T) (cg T g) τ ∧ In2 T y w q τ),
        (volume (U (ka T) (ww T) τ 1)).toReal := by
    rw [face_cells2 hT hg hw h, measure_biUnion_finset₀, ENNReal.toReal_sum]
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
  rw [← hU]
  obtain ⟨a, ha⟩ := Ex_level (convexHull ℝ (T 0 : Set (Space n))) w
  have h1 := shear_vol (Ex (convexHull ℝ (T 0 : Set (Space n))) w) w (y - q) hw1 a ha
  rw [abs_of_pos (h.pos hg), ← facetMass_eq] at h1
  rw [mul_comm, ← h1]
  have h2 := (volume_preserving_funUnique (Fin 1) (Space n)).measure_preimage_equiv
    ((fun z => z + y) ⁻¹' {z : Space n | ∃ x ∈ Ex (convexHull ℝ (T 0 : Set (Space n))) w,
      ∃ t ∈ Icc (0:ℝ) 1, z = x + t • (y - q)})
  rw [measure_preimage_add_right] at h2
  rw [← h2]
  congr 2
  ext z
  constructor
  · rintro ⟨x, hx, t, ht, h3⟩
    have h3 : z 0 + y = x + t • (y - q) := h3
    refine ⟨Fin.cons x fun _ => y + t • (q - y), ⟨hx, ?_⟩, ?_⟩
    · rw [segment_eq_image']; exact ⟨t, ht, rfl⟩
    · funext i
      fin_cases i
      show x - (y + t • (q - y)) = z 0
      rw [eq_sub_of_add_eq h3, smul_sub, smul_sub]; abel
  · rintro ⟨p, ⟨hx, hp⟩, rfl⟩
    rw [segment_eq_image'] at hp
    obtain ⟨t, ht, hp⟩ := hp
    refine ⟨p 0, hx, t, ht, ?_⟩
    have hp : y + t • (q - y) = p 1 := hp
    show p 0 - p 1 + y = _
    rw [← hp, smul_sub, smul_sub]; abel

/-- a cell of type `(n-1, 1)` lies over a facet normal -/
lemma type_cell (hT : ∀ i, (T i).Nonempty) {W : Set (Space n)} {y : Space n} {g : Space n → ℝ}
    (hg : Good T W y g) (τ : Finset (Ix T)) (hcell : by
      classical exact Cell (ka T) (ww T) (cg T g) τ) (hn : 0 < n)
    (hinj : ∀ (a : X (ka T) τ 0) (b : X (ka T) τ 1), Dr T τ 0 a = Dr T τ 1 b → a = 0 ∧ b = 0)
    (h0 : Module.finrank ℝ (X (ka T) τ 0) = n - 1) (h1 : Module.finrank ℝ (X (ka T) τ 1) = 1)
    (hne : ∃ s : T 0, (⟨0, s⟩ : Ix T) ∈ τ) :
    ∃ θ : Space n, θ ≠ 0 ∧ LinearMap.range (Dr T τ 0) = LinearMap.ker (dl θ) ∧
      (∀ j : T 0, (⟨0, j⟩ : Ix T) ∈ τ → ∀ s : T 0, dl θ (s : Space n) ≤ dl θ (j : Space n)) ∧
      (∀ j : T 1, (⟨1, j⟩ : Ix T) ∈ τ → ∀ s : T 1,
        g j + dl θ (j : Space n) ≤ g s + dl θ (s : Space n)) ∧
      ∃ j : T 1, (⟨1, j⟩ : Ix T) ∈ τ ∧ (j : Space n) ≠ y := by
  classical
  have hrk : Module.finrank ℝ (LinearMap.range (Dr T τ 0)) = n - 1 := by
    rw [LinearMap.finrank_range_of_inj, h0]
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun a ha => (hinj a 0 (by rw [ha, map_zero])).1
  obtain ⟨w, hw0, hw⟩ : ∃ w : Space n, w ≠ 0 ∧ LinearMap.range (Dr T τ 0) = LinearMap.ker (dl w) := by
    have hlt : LinearMap.range (Dr T τ 0) < ⊤ := by
      refine lt_top_iff_ne_top.2 fun h => ?_
      rw [h, finrank_top, Module.finrank_fin_fun] at hrk
      omega
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
    have hfw : f = dl (fun k => f (Pi.single k 1)) := by
      ext k
      show f (Pi.single k 1) = dot _ _
      simp [dot, Pi.single_apply]
    have hne : (fun k => f (Pi.single k 1)) ≠ (0 : Space n) := by
      intro h
      apply hf0
      rw [hfw, h]
      ext k
      show dot _ _ = _
      simp [dot]
    refine ⟨fun k => f (Pi.single k 1), hne, ?_⟩
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [← hfw]; exact hf
    · rw [hrk, ker_finrank hne]
  obtain ⟨d, hd0, -⟩ := finrank_eq_one_iff'.1 h1
  have hv : dl w (Dr T τ 1 d) ≠ 0 := by
    intro h
    have : Dr T τ 1 d ∈ LinearMap.range (Dr T τ 0) := by rw [hw]; exact h
    obtain ⟨a, ha⟩ := this
    exact hd0 (hinj a d ha).2
  set v := Dr T τ 1 d with hvd
  set C := Fintype.linearCombination ℝ (cg T g) d.1 with hC
  have hc0 : ∀ a : X (ka T) τ 0, Fintype.linearCombination ℝ (cg T g) a.1 = 0 := fun a => by
    rw [cost2]
    exact Finset.sum_eq_zero fun s _ => by
      rw [a.2.1 ⟨1, s⟩ fun h => absurd h.2 (by show ¬ ((1 : Fin (1+1)) = 0); decide), zero_mul]
  set θ : Space n := (-(C / dl w v)) • w with hθ
  have hθv : dl θ v = -C := by rw [hθ, dl_smul]; field_simp
  have hsolve : ∀ x : Space n, ∃ a : X (ka T) τ 0, ∃ β : ℝ, x + Dr T τ 0 a = β • v ∧
      β * C = -dl θ x := by
    intro x
    set β := dl w x / dl w v with hβ
    have : β • v - x ∈ LinearMap.range (Dr T τ 0) := by
      rw [hw, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hβ, div_mul_cancel₀ _ hv, sub_self]
    obtain ⟨a, ha⟩ := this
    refine ⟨a, β, by rw [ha]; abel, ?_⟩
    rw [hθ, dl_smul, hβ]; field_simp
  have hq : ∀ j : T 1, (⟨1, j⟩ : Ix T) ∈ τ → ∀ s : T 1,
        g j + dl θ (j : Space n) ≤ g s + dl θ (s : Space n) := by
    intro j hj s
    obtain ⟨a, β, e1, e2⟩ := hsolve ((s : Space n) - j)
    have := opt_move T (cg T g) τ hcell (-a) (-(β • d)) 1 s j hj (by
      rw [if_neg (by decide), if_pos rfl, map_neg, map_neg, map_smul, ← hvd, ← e1]; abel)
    rw [hc0] at this
    have e3 : Fintype.linearCombination ℝ (cg T g) (-(β • d)).1 = -(β * C) := by
      show Fintype.linearCombination ℝ (cg T g) (-(β • d.1)) = _
      rw [map_neg, map_smul, smul_eq_mul]
    rw [e3, e2, map_sub] at this
    simp only [cg, if_pos] at this
    linarith
  have hp : ∀ j : T 0, (⟨0, j⟩ : Ix T) ∈ τ → ∀ s : T 0,
      dl θ (s : Space n) ≤ dl θ (j : Space n) := by
    intro j hj s
    obtain ⟨a, β, e1, e2⟩ := hsolve ((s : Space n) - j)
    have := opt_move T (cg T g) τ hcell a (β • d) 0 s j hj (by
      rw [if_pos rfl, if_neg (by decide), map_smul, ← hvd, ← e1]; abel)
    rw [hc0] at this
    have e3 : Fintype.linearCombination ℝ (cg T g) (β • d).1 = β * C := by
      show Fintype.linearCombination ℝ (cg T g) (β • d.1) = _
      rw [map_smul, smul_eq_mul]
    rw [e3, e2, map_sub] at this
    simp only [cg] at this
    norm_num at this
    linarith
  have hex : ∃ j : T 1, (⟨1, j⟩ : Ix T) ∈ τ ∧ (j : Space n) ≠ y := by
    by_contra hcon
    push Not at hcon
    apply hd0
    apply Subtype.ext
    funext ⟨i, s⟩
    by_cases hs : (⟨i, s⟩ : Ix T) ∈ τ ∧ i = 1
    · obtain ⟨hs, rfl⟩ := hs
      have hsum := X_sum T τ 1 d
      rw [Finset.sum_eq_single s (fun s' _ hs' => d.2.1 _ fun h => hs' (Subtype.ext
        ((hcon s' h.1).trans (hcon s hs).symm))) (fun h => absurd (Finset.mem_univ _) h)] at hsum
      exact hsum
    · exact d.2.1 _ hs
  have hθ0 : θ ≠ 0 := by
    intro h
    obtain ⟨j, hj, hjy⟩ := hex
    have h2 := hq j hj ⟨y, hg.mem⟩
    have h3 := hg.pos j j.2 hjy
    have h4 : ∀ x, dl θ x = 0 := fun x => by rw [h, ← zero_smul ℝ (0 : Space n), dl_smul, zero_mul]
    rw [h4, h4, hg.zero] at h2
    linarith
  refine ⟨θ, hθ0, ?_, hp, hq, hex⟩
  rw [hw]
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker, hθ, dl_smul, mul_eq_zero, or_iff_right]
  intro h; apply hθ0; rw [hθ, h, zero_smul]

lemma smul_pos_unit {E : Lines n} {u : E → Space n} (hu : ∀ j, dl (u j) (u j) = 1) (L : E) (k : ℝ)
    (hk : k ≠ 0) : ∃ b : Bool, ∃ lam : ℝ, 0 < lam ∧ k • u L = lam • (if b then u L else -u L) := by
  rcases lt_or_gt_of_ne hk with h | h
  · exact ⟨false, -k, by linarith, by simp⟩
  · exact ⟨true, k, h, by simp⟩

open Classical in
lemma count2 (hT : ∀ i, (T i).Nonempty) (E : Lines n) (hn : 0 < n)
    (hP : ∀ v : Space n, v ≠ 0 → (∃ a : ℝ,
      (∀ x ∈ convexHull ℝ (T 0 : Set (Space n)), dot v x ≤ a) ∧
      {x ∈ convexHull ℝ (T 0 : Set (Space n)) | dot v x = a}.Nonempty ∧
      Module.finrank ℝ (affineSpan ℝ {x ∈ convexHull ℝ (T 0 : Set (Space n)) |
        dot v x = a}).direction = n - 1) → ∃ L ∈ E, v ∈ L)
    (u : E → Space n) (hu : ∀ j, dl (u j) (u j) = 1)
    (hpar : ∀ L : E, ∀ v ∈ L.1, ∃ k : ℝ, v = k • u L)
    (hne : ∀ L M : E, (∃ c : ℝ, c • u L = u M) → L = M)
    (y : Space n) (g : Space n → ℝ)
    (hg : Good T (range fun p : E × Bool => if p.2 then u p.1 else -u p.1) y g) (τ : Finset (Ix T))
    (hcell : Cell (ka T) (ww T) (cg T g) τ) (hv : volume (U (ka T) (ww T) τ 1) ≠ 0) :
    (∑ p : E × Bool, if ∃ lam q, Best T y g (if p.2 then u p.1 else -u p.1) lam q ∧
        In2 T y (if p.2 then u p.1 else -u p.1) q τ then (1:ℝ) else 0) =
      if ∀ i, Module.finrank ℝ (X (ka T) τ i) = (![n-1, 1] : Fin (1+1) → ℕ) i then 1 else 0 := by
  set W : E × Bool → Space n := fun p => if p.2 then u p.1 else -u p.1 with hW
  have hW1 : ∀ p, dl (W p) (W p) = 1 := by
    rintro ⟨L, b⟩
    cases b
    · show dl (-u L) (-u L) = 1
      rw [← neg_one_smul ℝ (u L), dl_smul, map_smul, hu]; norm_num
    · exact hu L
  have hW0 : ∀ p, W p ≠ 0 := fun p h => by
    have := hW1 p; rw [h, map_zero] at this; exact zero_ne_one this
  obtain ⟨g1, g2⟩ := (U_scale (ka T) volume (ww T) hcell (t := 1) fun _ => one_pos).2 hv
  have hinj : ∀ (a : X (ka T) τ 0) (b : X (ka T) τ 1), Dr T τ 0 a = Dr T τ 1 b → a = 0 ∧ b = 0 := by
    intro a b hab
    have hY : ∀ k, YY T (a.1 + b.1) k = Dr T τ 0 a := fun k => by
      rw [YY_add, YY_X, YY_X]
      fin_cases k
      · simp
      · show (if (1 : Fin (1+1)) = 0 then _ else _) + (if (1 : Fin (1+1)) = 1 then _ else _) = _
        rw [if_neg (by decide), if_pos rfl, zero_add, hab]
    have e1 := perturb T _ τ (by convert hcell) (a.1 + b.1) (fun j hj => by
        rw [Pi.add_apply, a.2.1 j fun h => hj h.1, b.2.1 j fun h => hj h.1, add_zero]) (fun k => by
        simp only [Pi.add_apply, Finset.sum_add_distrib]
        rw [X_sum_all, X_sum_all, add_zero]) (Dr T τ 0 a) hY
    have e2 := perturb T _ τ (by convert hcell) (-(a.1 + b.1)) (fun j hj => by
        rw [Pi.neg_apply, Pi.add_apply, a.2.1 j fun h => hj h.1, b.2.1 j fun h => hj h.1, add_zero,
          neg_zero]) (fun k => by
        simp only [Pi.neg_apply, Pi.add_apply, Finset.sum_neg_distrib, Finset.sum_add_distrib]
        rw [X_sum_all, X_sum_all, add_zero, neg_zero]) (-Dr T τ 0 a) (fun k => by
        refine Eq.trans ?_ (congrArg Neg.neg (hY k))
        unfold YY
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun s _ => neg_smul _ _)
    have h := zero_of_ord e1 e2
    constructor
    · apply Subtype.ext
      funext j
      by_cases hj : j.1 = 0
      · have h1 := congrFun h j
        rw [Pi.add_apply, b.2.1 j fun h' => by
          have : j.1 = 1 := h'.2
          rw [hj] at this; exact absurd this (by decide), add_zero] at h1
        exact h1
      · exact a.2.1 j fun h' => hj h'.2
    · apply Subtype.ext
      funext j
      by_cases hj : j.1 = 1
      · have h1 := congrFun h j
        rw [Pi.add_apply, a.2.1 j fun h' => by
          have : j.1 = 0 := h'.2
          rw [hj] at this; exact absurd this (by decide), zero_add] at h1
        exact h1
      · exact b.2.1 j fun h' => hj h'.2
  have hrk0 : Module.finrank ℝ (LinearMap.range (Dr T τ 0)) = Module.finrank ℝ (X (ka T) τ 0) := by
    apply LinearMap.finrank_range_of_inj
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun a ha => (hinj a 0 (by rw [ha, map_zero])).1
  have hrk1 : Module.finrank ℝ (LinearMap.range (Dr T τ 1)) = Module.finrank ℝ (X (ka T) τ 1) := by
    apply LinearMap.finrank_range_of_inj
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun a ha => (hinj 0 a (by rw [ha, map_zero])).2
  have htot : n = Module.finrank ℝ (X (ka T) τ 0) + Module.finrank ℝ (X (ka T) τ 1) := by
    rw [Module.finrank_pi_fintype, Fin.sum_univ_two] at g1
    simpa using g1
  have hne0 : ∃ s : T 0, (⟨0, s⟩ : Ix T) ∈ τ := by
    have : (U (ka T) (ww T) τ 1).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]; intro h; rw [h] at hv; exact hv measure_empty
    obtain ⟨_, l, ⟨hl, hcol⟩, -⟩ := this
    by_contra hcon
    push Not at hcon
    have h1 : ∑ s : T 0, l ⟨0, s⟩ = 1 := by rw [← col_ka, hcol]; rfl
    rw [Finset.sum_eq_zero fun s _ => hl.2 _ (hcon s)] at h1
    exact zero_ne_one h1
  have key : ∀ p, (∃ lam q, Best T y g (W p) lam q ∧ In2 T y (W p) q τ) →
      (Module.finrank ℝ (X (ka T) τ 0) = n - 1 ∧ Module.finrank ℝ (X (ka T) τ 1) = 1) ∧
      LinearMap.range (Dr T τ 0) = LinearMap.ker (dl (W p)) := by
    rintro p ⟨lam, q, hb, hi0, hi1⟩
    obtain ⟨a, ha⟩ := Ex_level (convexHull ℝ (T 0 : Set (Space n))) (W p)
    have hle := range_le T τ 0 (W p) a fun s hs => ha _ (hi0 s hs)
    have h0 : Module.finrank ℝ (X (ka T) τ 0) ≤ n - 1 := by
      rw [← hrk0, ← ker_finrank (hW0 p)]; exact Submodule.finrank_mono hle
    have hle1 := range_le_span T τ 1 ({y, q} : Set (Space n)) (fun s hs => hi1 s hs) y (Or.inl rfl)
    have h1 : Module.finrank ℝ (X (ka T) τ 1) ≤ 1 := by
      rw [← hrk1]
      refine (Submodule.finrank_mono hle1).trans ?_
      rw [vectorSpan_pair_rev]
      simpa using finrank_span_le_card (R := ℝ) ({q - y} : Set (Space n))
    have h0' : Module.finrank ℝ (X (ka T) τ 0) = n - 1 := by omega
    refine ⟨⟨h0', by omega⟩, Submodule.eq_of_le_of_finrank_eq hle ?_⟩
    rw [hrk0, h0', ker_finrank (hW0 p)]
  by_cases hall : Module.finrank ℝ (X (ka T) τ 0) = n - 1 ∧ Module.finrank ℝ (X (ka T) τ 1) = 1
  swap
  · rw [if_neg fun h => hall ⟨h 0, h 1⟩]
    exact Finset.sum_eq_zero fun p _ => if_neg fun h => hall (key p h).1
  rw [if_pos (by intro i; fin_cases i; exacts [hall.1, hall.2])]
  obtain ⟨θ, t0, t1, t2, t3, j, hj, hjy⟩ :=
    type_cell hT hg τ (by convert hcell) hn hinj hall.1 hall.2 hne0
  have hmax : ∀ s : T 0, (⟨0, s⟩ : Ix T) ∈ τ → ∀ z ∈ convexHull ℝ (T 0 : Set (Space n)),
      dl θ z ≤ dl θ (s : Space n) := by
    intro s hs z hz
    have hsub : (T 0 : Set (Space n)) ⊆ {z | dl θ z ≤ dl θ (s : Space n)} := fun z hz =>
      t2 s hs ⟨z, Finset.mem_coe.1 hz⟩
    exact convexHull_min hsub (convex_halfSpace_le (dl θ).isLinear _) hz
  obtain ⟨s, hs⟩ := hne0
  obtain ⟨L, hL, hmem⟩ := hP θ t0 ⟨dl θ (s : Space n), hmax s hs, ⟨s, mem_hullT T 0 s, rfl⟩, by
    rw [direction_affineSpan]
    have e : vectorSpan ℝ {x ∈ convexHull ℝ (T 0 : Set (Space n)) |
        dot θ x = dl θ (s : Space n)} = LinearMap.ker (dl θ) := by
      apply le_antisymm
      · rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨x, hx, y, hy, rfl⟩
        show dl θ (x - y) = 0
        rw [map_sub, sub_eq_zero]
        exact hx.2.trans hy.2.symm
      · rw [← t1]
        exact range_le_span T τ 0 _ (fun s' hs' => ⟨mem_hullT T 0 s',
          le_antisymm (hmax s hs _ (mem_hullT T 0 s')) (hmax s' hs' _ (mem_hullT T 0 s))⟩)
          s ⟨mem_hullT T 0 s, rfl⟩
    rw [e, ker_finrank t0]⟩
  obtain ⟨k, hk⟩ := hpar ⟨L, hL⟩ θ hmem
  obtain ⟨b, lam, hlam, hb⟩ := smul_pos_unit hu ⟨L, hL⟩ k (by rintro rfl; exact t0 (by rw [hk, zero_smul]))
  have hθ : θ = lam • W (⟨L, hL⟩, b) := hk.trans hb
  set p : E × Bool := (⟨L, hL⟩, b) with hp
  have hθd : ∀ x, dl θ x = lam * dl (W p) x := fun x => by rw [hθ, dl_smul]
  have hle : ∀ i : T 1, (⟨1, i⟩ : Ix T) ∈ τ → g i ≤ dl θ (y - i) := fun i hi => by
    have := t3 i hi ⟨y, hg.mem⟩
    rw [hg.zero] at this
    rw [map_sub]; linarith
  have aux : ∀ i i' : T 1, (⟨1, i⟩ : Ix T) ∈ τ → (⟨1, i'⟩ : Ix T) ∈ τ → (i : Space n) ≠ y →
      (i' : Space n) ≠ y → ¬ dl θ (y - i') < dl θ (y - i) := by
    intro i i' hi hi' hy hy' hlt
    have h1 := le_antisymm (t3 i hi i') (t3 i' hi' i)
    have h2 := hle i' hi'
    have h3 := hg.pos i' i'.2 hy'
    have h4 := hg.slope (W p) ⟨p, rfl⟩ i i.2 i' i'.2 hy hy'
      ((mul_pos_iff_of_pos_left hlam).1 (by rw [← hθd]; linarith))
      (lt_of_mul_lt_mul_left (by rw [← hθd, ← hθd]; exact hlt) hlam.le)
    have h5 := mul_lt_mul_of_pos_left h4 hlam
    have h6 : g i * dl θ (y - i') < g i' * dl θ (y - i) := by rw [hθd, hθd]; linarith
    have h7 : g i = g i' + (dl θ (y - i) - dl θ (y - i')) := by
      rw [map_sub, map_sub]; linarith
    rw [h7] at h6
    nlinarith
  have hyτ : (⟨1, ⟨y, hg.mem⟩⟩ : Ix T) ∈ τ := by
    by_contra hcon
    have hall1 : ∀ i : T 1, (⟨1, i⟩ : Ix T) ∈ τ → i = j := by
      intro i hi
      have hiy : (i : Space n) ≠ y := by
        intro h; apply hcon
        have : i = ⟨y, hg.mem⟩ := Subtype.ext h
        rw [← this]; exact hi
      have h1 := le_antisymm (not_lt.1 (aux i j hi hj hiy hjy)) (not_lt.1 (aux j i hj hi hjy hiy))
      have h2 := le_antisymm (t3 i hi j) (t3 j hj i)
      rw [map_sub, map_sub] at h1
      exact Subtype.ext (hg.inj i i.2 j j.2 hiy hjy (by linarith))
    obtain ⟨d, hd0, -⟩ := finrank_eq_one_iff'.1 hall.2
    apply hd0
    apply Subtype.ext
    funext ⟨i, s⟩
    by_cases hs : (⟨i, s⟩ : Ix T) ∈ τ ∧ i = 1
    · obtain ⟨hs, rfl⟩ := hs
      have hsum := X_sum T τ 1 d
      rw [Finset.sum_eq_single s (fun s' _ hs' => d.2.1 _ fun h => hs'
        ((hall1 s' h.1).trans (hall1 s hs).symm)) (fun h => absurd (Finset.mem_univ _) h)] at hsum
      exact hsum
    · exact d.2.1 _ hs
  have hbest : ∀ i : T 1, (⟨1, i⟩ : Ix T) ∈ τ → (i : Space n) ≠ y → Best T y g (W p) lam i := by
    intro i hi hiy
    have h1 := t3 _ hyτ i
    rw [hg.zero] at h1
    refine ⟨hlam, i.2, hiy, ?_, fun q' hq' => ?_⟩
    · rw [← hθd]; refine le_antisymm ?_ (hle i hi)
      rw [map_sub]; linarith
    · have h2 := t3 _ hyτ ⟨q', hq'⟩
      rw [hg.zero] at h2
      rw [← hθd, map_sub]; linarith
  have hgood : ∃ lam q, Best T y g (W p) lam q ∧ In2 T y (W p) q τ := by
    refine ⟨lam, j, hbest j hj hjy, fun s hs => ⟨mem_hullT T 0 s, fun z hz => ?_⟩, fun s hs => ?_⟩
    · have := hmax s hs z hz
      rw [hθd, hθd] at this
      exact le_of_mul_le_mul_left this hlam
    · by_cases h : (s : Space n) = y
      · exact Or.inl h
      · exact Or.inr ((hbest s hs h).eq_of hg ⟨p, rfl⟩ (hbest j hj hjy))
  rw [Finset.sum_eq_single p]
  · exact if_pos hgood
  · rintro ⟨L', b'⟩ _ hne2
    refine if_neg fun h => hne2 ?_
    have hk1 := (key p hgood).2.symm.trans (key (L', b') h).2
    obtain ⟨c, hc⟩ := par_of_ker (hW1 p) hk1
    have hLL : (⟨L, hL⟩ : E) = L' := by
      apply hne
      cases b <;> cases b'
      · exact ⟨c, by have : c • -u _ = -u L' := hc; rw [smul_neg] at this; exact neg_injective this⟩
      · exact ⟨-c, by have : c • -u _ = u L' := hc; rw [smul_neg] at this; rw [neg_smul]; exact this⟩
      · exact ⟨-c, by have : c • u _ = -u L' := hc; rw [neg_smul, this, neg_neg]⟩
      · exact ⟨c, hc⟩
    subst hLL
    have hbb : b' = b := by
      by_contra hbb
      obtain ⟨lam', q', hb', -, hi'⟩ := h
      have e1 : (j : Space n) = q' := (hi' j hj).resolve_left hjy
      have h1 := hb'.pos hg
      rw [← e1] at h1
      have h2 := (hbest j hj hjy).pos hg
      have h3 : ∀ x : Space n, dl (-u ⟨L, hL⟩) x = -dl (u ⟨L, hL⟩) x := fun x => by
        rw [← neg_one_smul ℝ (u _), dl_smul]; ring
      cases b <;> cases b'
      · exact hbb rfl
      · have h1 : 0 < dl (u ⟨L, hL⟩) (y - j) := h1
        have h2 : 0 < dl (-u ⟨L, hL⟩) (y - j) := h2
        rw [h3] at h2; linarith
      · have h1 : 0 < dl (-u ⟨L, hL⟩) (y - j) := h1
        have h2 : 0 < dl (u ⟨L, hL⟩) (y - j) := h2
        rw [h3] at h1; linarith
      · exact hbb rfl
    rw [hbb]
  · intro h; exact absurd (Finset.mem_univ _) h

noncomputable def HH (S : Finset (Space n)) (hS : S.Nonempty) (y w : Space n) : ℝ :=
  S.sup' hS fun q => dl w (y - q)

lemma HH_shift (S : Finset (Space n)) (hS : S.Nonempty) (y w : Space n) :
    HH S hS y w = dl w y + HH S hS 0 w := by
  have e : ∀ q, dl w (y - q) = dl w y + dl w (0 - q) := fun q => by
    rw [map_sub, map_sub, map_zero]; ring
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun q hq => ?_
    rw [e]
    exact add_le_add le_rfl (Finset.le_sup' (fun q => dl w (0 - q)) hq)
  · rw [← le_sub_iff_add_le']
    refine Finset.sup'_le _ _ fun q hq => ?_
    rw [le_sub_iff_add_le', ← e]
    exact Finset.le_sup' (fun q => dl w (y - q)) hq

lemma pairing (hT : ∀ i, (T i).Nonempty) (E : Lines n) (hE : spanningLines E) (hn : 0 < n)
    (P : Polytope n) (hP : supportedBy E P) (hPT : convexHull ℝ (T 0 : Set (Space n)) = P.val)
    (u : E → Space n) (hu : unitConormals E u) (y : Space n) (hy : y ∈ T 1) :
    scalarProduct [(n - 1, P.val), (1, convexHull ℝ (T 1 : Set (Space n)))] =
      ∑ L : E, (facetMass P.val (u L) * HH (T 1) (hT 1) y (u L) +
        facetMass P.val (-u L) * HH (T 1) (hT 1) y (-u L)) := by
  classical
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
  set W : E × Bool → Space n := fun p => if p.2 then u p.1 else -u p.1 with hW
  have hW1 : ∀ p, dl (W p) (W p) = 1 := by
    rintro ⟨L, b⟩
    cases b
    · show dl (-u L) (-u L) = 1
      rw [← neg_one_smul ℝ (u L), dl_smul, map_smul, hu1]; norm_num
    · exact hu1 L
  obtain ⟨g, hg⟩ := exists_good T (range W) (finite_range W) y hy
  have hl : [((n - 1, P.val) : Factor n), (1, convexHull ℝ (T 1 : Set (Space n)))] =
      List.ofFn fun i : Fin (1+1) => (((![n-1, 1] : Fin (1+1) → ℕ) i,
        convexHull ℝ (T i : Set (Space n))) : Factor n) := by
    rw [← hPT]; rfl
  have hR : ∑ L : E, (facetMass P.val (u L) * HH (T 1) (hT 1) y (u L) +
        facetMass P.val (-u L) * HH (T 1) (hT 1) y (-u L)) =
      ∑ p : E × Bool, facetMass P.val (W p) * HH (T 1) (hT 1) y (W p) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [Fintype.sum_bool]; rfl
  have hp : ∀ p : E × Bool, facetMass P.val (W p) * HH (T 1) (hT 1) y (W p) =
      ∑ τ ∈ Finset.univ.filter (fun τ => Cell (ka T) (ww T) (cg T g) τ),
        (volume (U (ka T) (ww T) τ 1)).toReal *
        if ∃ lam q, Best T y g (W p) lam q ∧ In2 T y (W p) q τ then (1:ℝ) else 0 := by
    intro p
    by_cases h : ∃ q ∈ T 1, 0 < dl (W p) (y - q)
    · obtain ⟨lam, q, hb⟩ := exists_best hg h
      have hH : HH (T 1) (hT 1) y (W p) = dl (W p) (y - q) :=
        le_antisymm (Finset.sup'_le _ _ fun q' hq' => hb.max hg ⟨p, rfl⟩ q' hq')
          (Finset.le_sup' (fun q => dl (W p) (y - q)) hb.mem)
      rw [hH, ← hPT, normal_term hT hg ⟨p, rfl⟩ (hW1 p) hb, ← Finset.filter_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun τ _ => ?_
      by_cases h : In2 T y (W p) q τ
      · rw [if_pos h, if_pos ⟨lam, q, hb, h⟩, mul_one]
      · rw [if_neg h, if_neg, mul_zero]
        rintro ⟨lam', q', hb', h'⟩
        rw [hb'.eq_of hg ⟨p, rfl⟩ hb] at h'
        exact h h'
    · have hH : HH (T 1) (hT 1) y (W p) = 0 := by
        push Not at h
        refine le_antisymm (Finset.sup'_le _ _ h) ?_
        have : dl (W p) (y - y) ≤ HH (T 1) (hT 1) y (W p) :=
          Finset.le_sup' (fun q => dl (W p) (y - q)) hy
        rwa [sub_self, map_zero] at this
      rw [hH, mul_zero]
      refine (Finset.sum_eq_zero fun τ _ => ?_).symm
      rw [if_neg, mul_zero]
      rintro ⟨lam', q', hb', -⟩
      exact h ⟨q', hb'.mem, hb'.pos hg⟩
  rw [hl, sp_cells T hT (![n-1, 1]) (cg T g), hR, Finset.sum_congr rfl fun p _ => hp p,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  rw [← Finset.mul_sum]
  by_cases hv : volume (U (ka T) (ww T) τ 1) = 0
  · rw [hv]; simp
  congr 1
  symm
  refine count2 hT E hn (fun v hv0 hv1 => ?_) u hu1 hpar hinj y g hg τ (Finset.mem_filter.1 hτ).2 hv
  refine hP v ⟨hv0, ?_⟩
  rw [← hPT]; exact hv1

end Mink

lemma mass_empty {n : ℕ} (w : Space n) : facetMass (∅ : Set (Space n)) w = 0 := by
  simp [facetMass]

lemma balance {n : ℕ} (hn : 3 ≤ n) (E : Lines n) (hE : spanningLines E) (u : E → Space n)
    (hu : unitConormals E u) (P : Polytope n) (hP : supportedBy E P) :
    ∑ L : E, (facetMass P.val (u L) - facetMass P.val (-u L)) • u L = 0 := by
  classical
  obtain ⟨S, hS⟩ := P.2
  by_cases hSe : S.Nonempty
  swap
  · have : P.val = ∅ := by rw [← hS, Finset.not_nonempty_iff_eq_empty.1 hSe]; simp
    simp [this, mass_empty]
  set v := ∑ L : E, (facetMass P.val (u L) - facetMass P.val (-u L)) • u L with hv
  apply dl_self_zero
  let T : Fin (1+1) → Finset (Space n) := Fin.cons S fun _ => {v, 0}
  have hT : ∀ i, (T i).Nonempty := by
    intro i; fin_cases i
    · exact hSe
    · exact ⟨v, Finset.mem_insert_self _ _⟩
  have a := pairing (T := T) hT E hE (by omega) P hP hS u hu v (Finset.mem_insert_self _ _)
  have b := pairing (T := T) hT E hE (by omega) P hP hS u hu 0
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [a, ← sub_eq_zero, ← Finset.sum_sub_distrib] at b
  rw [← b]
  nth_rewrite 1 [hv]
  rw [dl_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [HH_shift _ _ v (u L), HH_shift _ _ v (-u L), dl_smul, ← neg_one_smul ℝ (u L), dl_smul]
  ring

lemma mink {n : ℕ} (hn : 3 ≤ n) (E : Lines n) (hE : spanningLines E) (u : E → Space n)
    (hu : unitConormals E u) (Q : Polytope n) : ∃ h h' : E → ℝ, ∀ P : Polytope n, supportedBy E P →
      scalarProduct [(n - 1, P.val), (1, Q.val)] =
        ∑ L : E, (facetMass P.val (u L) * h L + facetMass P.val (-u L) * h' L) := by
  classical
  obtain ⟨R, hR⟩ := Q.2
  have hz : ∀ A B : Finset (Space n), (A = ∅ ∨ B = ∅) →
      scalarProduct [(n - 1, convexHull ℝ (A : Set (Space n))),
        (1, convexHull ℝ (B : Set (Space n)))] = 0 := by
    intro A B hAB
    have hl : [((n - 1, convexHull ℝ (A : Set (Space n))) : Factor n),
        (1, convexHull ℝ (B : Set (Space n)))] =
      List.ofFn fun i : Fin (1+1) => (((![n-1, 1] : Fin (1+1) → ℕ) i,
        convexHull ℝ (((![A, B] : Fin (1+1) → Finset (Space n)) i : Finset (Space n)) :
          Set (Space n))) : Factor n) := rfl
    rw [hl, sp_eq, S_ofFn]
    refine Finset.sum_eq_zero fun t _ => ?_
    rcases hAB with rfl | rfl
    · rw [rtv_ofFn, Set.univ_pi_eq_empty (i := 0) (by simp)]; simp
    · rw [rtv_ofFn, Set.univ_pi_eq_empty (i := 1) (by simp)]; simp
  by_cases hRe : R.Nonempty
  swap
  · refine ⟨0, 0, fun P _ => ?_⟩
    obtain ⟨S, hS⟩ := P.2
    rw [← hR, ← hS, hz S R (Or.inr (Finset.not_nonempty_iff_eq_empty.1 hRe))]; simp
  obtain ⟨y, hy⟩ := hRe
  refine ⟨fun L => HH R ⟨y, hy⟩ y (u L), fun L => HH R ⟨y, hy⟩ y (-u L), fun P hP => ?_⟩
  obtain ⟨S, hS⟩ := P.2
  by_cases hSe : S.Nonempty
  swap
  · have h1 : S = ∅ := Finset.not_nonempty_iff_eq_empty.1 hSe
    have : P.val = ∅ := by rw [← hS, h1]; simp
    have h2 := hz S R (Or.inl h1)
    rw [hS, hR] at h2
    rw [h2, this]; simp [mass_empty]
  let T : Fin (1+1) → Finset (Space n) := Fin.cons S fun _ => R
  have hT : ∀ i, (T i).Nonempty := by
    intro i; fin_cases i
    · exact hSe
    · exact ⟨y, hy⟩
  have a := pairing (T := T) hT E hE (by omega) P hP hS u hu y hy
  rw [← hR]
  exact a
end OMA.P_arxiv_2504_16678_R1_H3_R1_H3_R1_H3

theorem OMA.solution : OMA.R_arxiv_2504_16678_R1_H3_R1_H3_R1.H3 := by
  intro n hn E hE u hu
  exact ⟨fun P hP => OMA.P_arxiv_2504_16678_R1_H3_R1_H3_R1_H3.balance hn E hE u hu P hP,
    fun Q => OMA.P_arxiv_2504_16678_R1_H3_R1_H3_R1_H3.mink hn E hE u hu Q⟩
