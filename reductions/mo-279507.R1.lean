import OMAStatements.S_mo_279507

/-!
Credit: @bigdegenenergy

The resolved special case is that of parallelotopes (invertible affine images of the
unit cube). The remaining hypothesis concerns polytopes not of this form.
-/

namespace OMA.R_mo_279507_R1

open Set
open OMA.S_mo_279507 (IsPolytope IsCentrallySymmetric IsFace)

/-- Every affine parallelotope has exactly `3 ^ d` nonempty faces. -/
def H1 : Prop :=
  ∀ (d : ℕ) (e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)),
    Nat.card {F : Set (EuclideanSpace ℝ (Fin d)) //
      IsFace (e '' {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Icc (0 : ℝ) 1}) F} = 3 ^ d

/-- The conjectured bound for centrally symmetric full-dimensional polytopes other
than affine parallelotopes. -/
def H2 : Prop :=
  ∀ (d : ℕ) (P : Set (EuclideanSpace ℝ (Fin d))), IsPolytope P → P.Nonempty →
    IsCentrallySymmetric P →
    (¬ ∃ e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
      P = e '' {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Icc (0 : ℝ) 1}) →
    3 ^ d ≤ Nat.card {F : Set (EuclideanSpace ℝ (Fin d)) // IsFace P F}

lemma cube_count (d : ℕ) :
    Nat.card {F : Set (EuclideanSpace ℝ (Fin d)) //
      IsFace {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Icc (0 : ℝ) 1} F} = 3 ^ d := by
  classical
  let V := EuclideanSpace ℝ (Fin d)
  let C : Set V := {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}
  -- 0 leaves a coordinate free; 1 fixes it at the lower endpoint; 2 at the upper.
  let S (s : Fin d → Fin 3) : Set V :=
    {x ∈ C | (∀ i, s i = 1 → x i = 0) ∧ (∀ i, s i = 2 → x i = 1)}
  change Nat.card {F : Set V // IsFace C F} = 3 ^ d
  let p (s : Fin d → Fin 3) (t : ℝ) : V :=
    WithLp.toLp 2 (fun i => if s i = 1 then 0 else if s i = 2 then 1 else t)
  have hp (s : Fin d → Fin 3) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : p s t ∈ S s := by
    change (∀ i, p s t i ∈ Icc (0 : ℝ) 1) ∧ _ ∧ _
    refine ⟨fun i => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · change (if s i = 1 then 0 else if s i = 2 then 1 else t) ∈ Icc (0 : ℝ) 1
      split_ifs <;> simp [ht]
    · simp [p, hi]
    · simp [p, hi]
  have hfree : S (fun _ => 0) = C := by
    ext x
    simp [S]
  let B := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let a (l : V →ₗ[ℝ] ℝ) (i : Fin d) : ℝ := l (B i)
  let M (l : V →ₗ[ℝ] ℝ) : ℝ := ∑ i, max (a l i) 0
  have hl (l : V →ₗ[ℝ] ℝ) (x : V) : l x = ∑ i, a l i * x i := by
    calc
      l x = l (∑ i, B.repr x i • B i) := congrArg l (B.sum_repr x).symm
      _ = ∑ i, a l i * x i := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul]
        change x i * a l i = a l i * x i
        exact mul_comm _ _
  have hmax (l : V →ₗ[ℝ] ℝ) (x : V) (hx : x ∈ C) :
      l x ≤ M l ∧ (l x = M l ↔
        (∀ i, a l i < 0 → x i = 0) ∧ (∀ i, 0 < a l i → x i = 1)) := by
    have hcoord (i : Fin d) : a l i * x i ≤ max (a l i) 0 ∧
        (a l i * x i = max (a l i) 0 ↔
          (a l i < 0 → x i = 0) ∧ (0 < a l i → x i = 1)) := by
      rcases lt_trichotomy (a l i) 0 with hn | hz | hpos
      · rw [max_eq_right hn.le]
        refine ⟨mul_nonpos_of_nonpos_of_nonneg hn.le (hx i).1, ?_⟩
        simp [hn, hn.not_gt, hn.ne]
      · simp [hz]
      · rw [max_eq_left hpos.le]
        refine ⟨mul_le_of_le_one_right hpos.le (hx i).2, ?_⟩
        simp only [hpos.not_gt, false_implies, hpos, true_implies, true_and]
        constructor
        · intro h
          apply mul_left_cancel₀ hpos.ne'
          simpa only [mul_one] using h
        · intro h
          simp [h]
    rw [hl]
    change (∑ i, a l i * x i) ≤ (∑ i, max (a l i) 0) ∧ _
    have hle (i : Fin d) (_ : i ∈ (Finset.univ : Finset (Fin d))) := (hcoord i).1
    refine ⟨Finset.sum_le_sum hle, ?_⟩
    rw [Finset.sum_eq_sum_iff_of_le hle]
    simp only [Finset.mem_univ, true_implies]
    exact ⟨fun h => ⟨fun i => ((hcoord i).2.mp (h i)).1,
      fun i => ((hcoord i).2.mp (h i)).2⟩,
      fun h i => (hcoord i).2.mpr ⟨h.1 i, h.2 i⟩⟩
  have hmatch (s : Fin d → Fin 3) (l : V →ₗ[ℝ] ℝ)
      (hlo : ∀ i, s i = 1 ↔ a l i < 0) (hhi : ∀ i, s i = 2 ↔ 0 < a l i)
      (x : V) (hx : x ∈ C) : x ∈ S s ↔ l x = M l := by
    rw [(hmax l x hx).2]
    change (x ∈ C ∧ (∀ i, s i = 1 → x i = 0) ∧ (∀ i, s i = 2 → x i = 1)) ↔ _
    simp only [hx, true_and, hlo, hhi]
  have hp₀ (s : Fin d → Fin 3) : p s 0 ∈ S s := hp s 0 (by simp)
  have hp₁ (s : Fin d → Fin 3) : p s 1 ∈ S s := hp s 1 (by simp)
  have hface (s : Fin d → Fin 3) : IsFace C (S s) := by
    let l : V →ₗ[ℝ] ℝ := B.constr ℝ (fun i => if s i = 1 then -1 else if s i = 2 then 1 else 0)
    have ha (i : Fin d) : a l i = (if s i = 1 then -1 else if s i = 2 then 1 else 0) :=
      B.constr_basis ℝ _ i
    have hlo (i : Fin d) : s i = 1 ↔ a l i < 0 := by
      rw [ha]
      split_ifs <;> norm_num [*] <;> decide
    have hhi (i : Fin d) : s i = 2 ↔ 0 < a l i := by
      rw [ha]
      split_ifs with h₁ h₂
      · have : s i ≠ 2 := by omega
        norm_num [this]
      · simp [h₂]
      · simp [h₂]
    have hS : S s = {x ∈ C | l x = M l} := by
      ext x
      constructor
      · intro hx
        exact ⟨hx.1, (hmatch s l hlo hhi x hx.1).mp hx⟩
      · intro hx
        exact (hmatch s l hlo hhi x hx.1).mpr hx.2
    by_cases hz : l = 0
    · left
      exact ⟨by rw [hS]; simp [hz, M, a], ⟨_, hp₀ s⟩⟩
    · right
      exact ⟨l, hz, M l, fun x hx => (hmax l x hx).1, hS, ⟨_, hp₀ s⟩⟩
  let f (s : Fin d → Fin 3) : {F : Set V // IsFace C F} := ⟨S s, hface s⟩
  have hinj : Function.Injective f := by
    intro s t heq
    have hst : S s = S t := congrArg Subtype.val heq
    have test₀ (u : Fin d → Fin 3) (i : Fin d) :
        (∀ x ∈ S u, x i = 0) ↔ u i = 1 := by
      refine ⟨fun h => ?_, fun hi x hx => hx.2.1 i hi⟩
      have hh := h (p u 1) (hp₁ u)
      by_contra hi
      simp [p, hi] at hh
    have test₁ (u : Fin d → Fin 3) (i : Fin d) :
        (∀ x ∈ S u, x i = 1) ↔ u i = 2 := by
      refine ⟨fun h => ?_, fun hi x hx => hx.2.2 i hi⟩
      have hh := h (p u 0) (hp₀ u)
      by_contra hi
      simp [p, hi] at hh
    funext i
    have h₁ : s i = 1 ↔ t i = 1 := by rw [← test₀ s, ← test₀ t, hst]
    have h₂ : s i = 2 ↔ t i = 2 := by rw [← test₁ s, ← test₁ t, hst]
    omega
  have hsurj : Function.Surjective f := by
    rintro ⟨F, hF⟩
    rcases hF with ⟨rfl, _⟩ | ⟨l, _, b, hb, hF, hnon⟩
    · exact ⟨fun _ => 0, Subtype.ext hfree⟩
    · let s (i : Fin d) : Fin 3 := if a l i < 0 then 1 else if 0 < a l i then 2 else 0
      have hlo (i : Fin d) : s i = 1 ↔ a l i < 0 := by
        by_cases h : a l i < 0 <;> simp [s, h]
        split_ifs <;> decide
      have hhi (i : Fin d) : s i = 2 ↔ 0 < a l i := by
        by_cases h : a l i < 0
        · simp [s, h, h.not_gt]
        · by_cases h' : 0 < a l i <;> simp [s, h, h']
      have hM : M l = b := by
        apply le_antisymm
        · have hx : p s 0 ∈ S s := hp₀ s
          exact ((hmatch s l hlo hhi _ hx.1).mp hx).symm.trans_le (hb _ hx.1)
        · obtain ⟨x, hx⟩ := hnon
          rw [hF] at hx
          exact hx.2.symm.trans_le (hmax l x hx.1).1
      refine ⟨s, Subtype.ext ?_⟩
      change S s = F
      rw [hF, ← hM]
      ext x
      constructor
      · intro hx
        exact ⟨hx.1, (hmatch s l hlo hhi x hx.1).mp hx⟩
      · intro hx
        exact (hmatch s l hlo hhi x hx.1).mpr hx.2
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩), Nat.card_eq_fintype_card]
  simp

private lemma image_face {d : ℕ} {P F : Set (EuclideanSpace ℝ (Fin d))}
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (hF : IsFace P F) : IsFace (e '' P) (e '' F) := by
  rcases hF with ⟨rfl, hnon⟩ | ⟨l, hl, b, hb, hF, hnon⟩
  · exact Or.inl ⟨rfl, hnon.image e⟩
  · let g := l.comp e.symm.linear.toLinearMap
    have hge (x : EuclideanSpace ℝ (Fin d)) : g (e x) = l x + g (e 0) := by
      have he : e x = e.linear x + e 0 := by simpa using e.map_vadd 0 x
      rw [he, map_add]
      simp [g, AffineEquiv.linear_symm]
    have hg : g ≠ 0 := by
      intro hz
      apply hl
      ext x
      have h := hge x
      simpa [hz] using h.symm
    refine Or.inr ⟨g, hg, b + g (e 0), ?_, ?_, hnon.image e⟩
    · rintro y ⟨x, hx, rfl⟩
      rw [hge]
      exact add_le_add_left (hb x hx) _
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [hF] at hx
        exact ⟨⟨x, hx.1, rfl⟩, by rw [hge, hx.2]⟩
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩
        refine ⟨x, ?_, rfl⟩
        rw [hF]
        exact ⟨hx, add_right_cancel ((hge x).symm.trans hy)⟩

private lemma card_image_faces {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d)))
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Nat.card {F : Set (EuclideanSpace ℝ (Fin d)) // IsFace (e '' P) F} =
    Nat.card {F : Set (EuclideanSpace ℝ (Fin d)) // IsFace P F} := by
  apply Nat.card_congr
  exact {
    toFun := fun F => ⟨e.symm '' F.val, by
      have h := image_face e.symm F.property
      simpa [Set.image_image, Function.comp_def] using h⟩
    invFun := fun F => ⟨e '' F.val, image_face e F.property⟩
    left_inv := fun F => Subtype.ext (by
      simp only [Set.image_image, Function.comp_def, AffineEquiv.apply_symm_apply, Set.image_id'])
    right_inv := fun F => Subtype.ext (by simp [Set.image_image]) }

/-- The affine parallelotope case of the reduction holds in every dimension. -/
lemma parallelotope_case : H1 := by
  intro d e
  rw [card_image_faces, cube_count]

theorem main : H1 → H2 → type_of% @OMA.S_mo_279507.main := by
  classical
  intro h₁ h₂ d P hP hnon hsymm
  by_cases h : ∃ e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
    P = e '' {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Icc (0 : ℝ) 1}
  · obtain ⟨e, rfl⟩ := h
    exact (h₁ d e).ge
  · exact h₂ d P hP hnon hsymm h

end OMA.R_mo_279507_R1
