import OMAStatements.S_mo_495426

open OMA.S_mo_495426

namespace OMA495426

abbrev CX {n : ℕ} (a : Fin n) : (Fin n → ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.proj a)

abbrev CY {n : ℕ} (a : Fin n) : (Fin n → ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.proj a)

noncomputable def Lmap {n : ℕ} (S : Finset (Fin n × Fin n)) (p : Fin n → ℝ × ℝ) :
    (Fin n → ℝ × ℝ) →L[ℝ] (S → ℝ) :=
  ContinuousLinearMap.pi (fun s : S =>
    (2 * ((p s.1.1).1 - (p s.1.2).1)) • (CX s.1.1 - CX s.1.2) +
      (2 * ((p s.1.1).2 - (p s.1.2).2)) • (CY s.1.1 - CY s.1.2))

lemma Lmap_apply {n : ℕ} (S : Finset (Fin n × Fin n)) (p u : Fin n → ℝ × ℝ) (s : S) :
    Lmap S p u s = 2 * ((p s.1.1).1 - (p s.1.2).1) * ((u s.1.1).1 - (u s.1.2).1) +
      2 * ((p s.1.1).2 - (p s.1.2).2) * ((u s.1.1).2 - (u s.1.2).2) := by
  simp [Lmap]

lemma hasDeriv {n : ℕ} (S : Finset (Fin n × Fin n)) (p : Fin n → ℝ × ℝ) :
    HasFDerivAt (sqDist S) (Lmap S p) p := by
  rw [hasFDerivAt_pi']
  intro s
  have hx : HasFDerivAt (fun q : Fin n → ℝ × ℝ => (q s.1.1).1 - (q s.1.2).1)
      (CX s.1.1 - CX s.1.2) p :=
    (CX s.1.1).hasFDerivAt.sub (CX s.1.2).hasFDerivAt
  have hy : HasFDerivAt (fun q : Fin n → ℝ × ℝ => (q s.1.1).2 - (q s.1.2).2)
      (CY s.1.1 - CY s.1.2) p :=
    (CY s.1.1).hasFDerivAt.sub (CY s.1.2).hasFDerivAt
  have h := (hx.pow 2).add (hy.pow 2)
  refine h.congr_fderiv ?_
  ext u
  simp [Lmap_apply]

lemma fderiv_sqDist {n : ℕ} (S : Finset (Fin n × Fin n)) (p : Fin n → ℝ × ℝ) :
    fderiv ℝ (sqDist S) p = Lmap S p := (hasDeriv S p).fderiv

lemma upper {n : ℕ} (hn : 2 ≤ n) (S : Finset (Fin n × Fin n)) (p : Fin n → ℝ × ℝ)
    (hS : 2 * n - 3 < S.card) : ¬ Function.Surjective (Lmap S p) := by
  intro hsurj
  by_cases hall : ∀ i j, p i = p j
  · have h0 : ∀ u s, Lmap S p u s = 0 := by
      intro u s
      rw [Lmap_apply, hall s.1.1 s.1.2]
      simp
    have hne : S.Nonempty := by
      rw [← Finset.card_pos]
      omega
    obtain ⟨s, hs⟩ := hne
    obtain ⟨u, hu⟩ := hsurj (fun _ => 1)
    have := congrFun hu ⟨s, hs⟩
    rw [h0] at this
    norm_num at this
  · push Not at hall
    obtain ⟨i0, j0, hij⟩ := hall
    let T : (Fin n → ℝ × ℝ) →ₗ[ℝ] (S → ℝ) := (Lmap S p).toLinearMap
    let v : Fin 3 → (Fin n → ℝ × ℝ) :=
      ![fun _ => ((1 : ℝ), (0 : ℝ)), fun _ => ((0 : ℝ), (1 : ℝ)),
        fun i => (-(p i).2, (p i).1)]
    have hv : ∀ k, v k ∈ LinearMap.ker T := by
      intro k
      rw [LinearMap.mem_ker]
      ext s
      change Lmap S p (v k) s = 0
      rw [Lmap_apply]
      fin_cases k <;> simp [v]
      ring
    have hli : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have e1 := congrFun hg i0
      have e2 := congrFun hg j0
      simp [Fin.sum_univ_three, v] at e1 e2
      have hy2 : g 2 * (p i0).2 = g 2 * (p j0).2 := by linarith [e1.1, e2.1]
      have hx2 : g 2 * (p i0).1 = g 2 * (p j0).1 := by linarith [e1.2, e2.2]
      have hg2 : g 2 = 0 := by
        by_contra hne
        exact hij (Prod.ext (mul_left_cancel₀ hne hx2) (mul_left_cancel₀ hne hy2))
      intro k
      fin_cases k
      · simp only [Fin.zero_eta]
        rw [hg2] at e1
        linarith [e1.1]
      · simp only [Fin.mk_one]
        rw [hg2] at e1
        linarith [e1.2]
      · exact hg2
    have h3 : 3 ≤ Module.finrank ℝ (LinearMap.ker T) := by
      let v' : Fin 3 → LinearMap.ker T := fun k => ⟨v k, hv k⟩
      have hli' : LinearIndependent ℝ v' :=
        LinearIndependent.of_comp (LinearMap.ker T).subtype hli
      simpa using hli'.fintype_card_le_finrank
    have hrank := LinearMap.finrank_range_add_finrank_ker T
    have hrange : LinearMap.range T = ⊤ := LinearMap.range_eq_top.2 hsurj
    rw [hrange, finrank_top] at hrank
    have hdom : Module.finrank ℝ (Fin n → ℝ × ℝ) = 2 * n := by
      simp [Module.finrank_pi_fintype]
      ring
    have hcod : Module.finrank ℝ (S → ℝ) = S.card := by simp
    omega

noncomputable def p0 {n : ℕ} : Fin n → ℝ × ℝ :=
  fun i => if i.val = 0 then (0, 0) else if i.val = 1 then (1, 0) else (0, 1)

def S0 {n : ℕ} (hn : 2 ≤ n) : Finset (Fin n × Fin n) :=
  ((Finset.univ.filter (fun j : Fin n => 1 ≤ j.val)).image (fun j => (⟨0, by omega⟩, j))) ∪
    ((Finset.univ.filter (fun j : Fin n => 2 ≤ j.val)).image (fun j => (⟨1, by omega⟩, j)))

lemma mem_S0 {n : ℕ} (hn : 2 ≤ n) (a b : Fin n) :
    (a, b) ∈ S0 hn ↔ (a.val = 0 ∧ 1 ≤ b.val) ∨ (a.val = 1 ∧ 2 ≤ b.val) := by
  simp only [S0, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Prod.mk.injEq]
  constructor
  · rintro (⟨j, hj, h1, h2⟩ | ⟨j, hj, h1, h2⟩)
    · subst h1
      subst h2
      exact Or.inl ⟨rfl, hj⟩
    · subst h1
      subst h2
      exact Or.inr ⟨rfl, hj⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨b, h2, Fin.ext h1.symm, rfl⟩
    · exact Or.inr ⟨b, h2, Fin.ext h1.symm, rfl⟩

lemma card_S0 {n : ℕ} (hn : 2 ≤ n) : (S0 hn).card = 2 * n - 3 := by
  unfold S0
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (Prod.mk_right_injective _),
    Finset.card_image_of_injective _ (Prod.mk_right_injective _)]
  · have h1 : (Finset.univ.filter (fun j : Fin n => 1 ≤ j.val)).card = n - 1 := by
      have := Fin.card_filter_val_lt (n := n) (m := 1)
      have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (fun j : Fin n => 1 ≤ j.val)
      simp only [not_le, Finset.card_univ, Fintype.card_fin] at h2
      omega
    have h2 : (Finset.univ.filter (fun j : Fin n => 2 ≤ j.val)).card = n - 2 := by
      have := Fin.card_filter_val_lt (n := n) (m := 2)
      have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (fun j : Fin n => 2 ≤ j.val)
      simp only [not_le, Finset.card_univ, Fintype.card_fin] at h2
      omega
    omega
  · rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_image] at hs1 hs2
    obtain ⟨j, _, rfl⟩ := hs1
    obtain ⟨k, _, hk⟩ := hs2
    have := congrArg (fun x => x.1.val) hk
    simp at this

lemma lt_S0 {n : ℕ} (hn : 2 ≤ n) : ∀ s ∈ S0 hn, s.1 < s.2 := by
  rintro ⟨a, b⟩ hs
  rw [mem_S0] at hs
  change a.val < b.val
  omega

lemma surj_S0 {n : ℕ} (hn : 2 ≤ n) : Function.Surjective (Lmap (S0 hn) p0) := by
  intro t
  let t' : Fin n × Fin n → ℝ := fun s => if h : s ∈ S0 hn then t ⟨s, h⟩ else 0
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let u : Fin n → ℝ × ℝ := fun j =>
    if j.val = 0 then (0, 0) else if j.val = 1 then (t' (i0, i1) / 2, 0) else
      (t' (i0, i1) / 2 + t' (i0, j) / 2 - t' (i1, j) / 2, t' (i0, j) / 2)
  refine ⟨u, ?_⟩
  ext ⟨⟨a, b⟩, hs⟩
  have hs' := (mem_S0 hn a b).1 hs
  rw [Lmap_apply]
  have ht : t ⟨(a, b), hs⟩ = t' (a, b) := by simp [t', hs]
  rw [ht]
  rcases hs' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ha : a = i0 := Fin.ext h1
    subst ha
    by_cases hb : b.val = 1
    · have hb' : b = i1 := Fin.ext hb
      subst hb'
      simp [p0, u, h1, hb]
      ring
    · have hb0 : ¬ b.val = 0 := by omega
      simp [p0, u, h1, hb, hb0]
      ring
  · have ha : a = i1 := Fin.ext h1
    subst ha
    have hb0 : ¬ b.val = 0 := by omega
    have hb1 : ¬ b.val = 1 := by omega
    have hi1 : i1.val = 1 := rfl
    simp [p0, u, hb0, hb1, hi1]
    ring

theorem exists_part {n : ℕ} (hn : 2 ≤ n) :
    ∃ (S : Finset (Fin n × Fin n)) (p : Fin n → ℝ × ℝ),
        (∀ s ∈ S, s.1 < s.2) ∧ S.card = 2 * n - 3 ∧
          Function.Surjective (fderiv ℝ (sqDist S) p) := by
  refine ⟨S0 hn, p0, lt_S0 hn, card_S0 hn, ?_⟩
  rw [fderiv_sqDist]
  exact surj_S0 hn

end OMA495426

theorem OMA.solution : type_of% @OMA.S_mo_495426.main := by
  intro n hn
  refine ⟨OMA495426.exists_part hn, ?_⟩
  intro S p hlt hcard
  rw [OMA495426.fderiv_sqDist]
  exact OMA495426.upper hn S p hcard
