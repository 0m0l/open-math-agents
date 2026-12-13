import OMAReductions.R_wp_fujita_conjecture_R2_H1_R1_H1_R1

-- Step wp-fujita-conjecture.R2.H1.R1.H1.R1.H2: hypothesis H2 of reduction wp-fujita-conjecture.R2.H1.R1.H1.R1
-- Credit: @derek1403

open OMA.S_wp_fujita_conjecture OMA.R_wp_fujita_conjecture_R2_H1_R1_H1_R1
open scoped BigOperators

private lemma annih {J : Type} [Fintype J] (S : Submodule ℂ (J → ℂ)) :
    (¬ ∀ w, w ∈ S) ↔ ∃ c : J → ℂ, c ≠ 0 ∧ ∀ w ∈ S, ∑ i, c i * w i = 0 := by
  classical
  constructor
  · intro h
    have hlt : S < ⊤ :=
      lt_top_iff_ne_top.mpr (fun hS => h (fun w => hS ▸ Submodule.mem_top))
    obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top S hlt
    refine ⟨fun i => φ (fun j => if i = j then 1 else 0), ?_, ?_⟩
    · intro hc
      apply hφ
      refine LinearMap.ext fun w => ?_
      have hc' : ∀ i, φ (fun j => if i = j then (1 : ℂ) else 0) = 0 := fun i => congrFun hc i
      rw [LinearMap.pi_apply_eq_sum_univ φ w]
      simp [hc']
    · intro w hw
      have h0 : φ w = 0 := LinearMap.mem_ker.mp (hle hw)
      calc ∑ i, φ (fun j => if i = j then 1 else 0) * w i
          = ∑ i, w i • φ (fun j => if i = j then 1 else 0) :=
            Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
        _ = φ w := (LinearMap.pi_apply_eq_sum_univ φ w).symm
        _ = 0 := h0
  · rintro ⟨c, hc, h⟩ hall
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc
    have h0 := h (Pi.single i₀ 1) (hall _)
    apply hi₀
    simpa [Pi.single_apply] using h0

private abbrev JJ {M : Type} (D : M →₀ ℕ) : Type :=
  Σ x : D.support, Fin (min (D x) 2)

private noncomputable def jet {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates 1) M]
    (L : HolomorphicLineBundle 1 M) (g : M → M → M → ℂ) (D : M →₀ ℕ)
    (s : GlobalSection L g) (i : JJ D) : ℂ :=
  if i.2.val = 0 then s.val i.1 (L.chart i.1 i.1)
  else fderiv ℂ (s.val i.1) (L.chart i.1 i.1) (fun _ => 1)

private noncomputable def zeroSection {M : Type} [TopologicalSpace M]
    [ChartedSpace (Coordinates 1) M] (L : HolomorphicLineBundle 1 M) (g : M → M → M → ℂ) :
    GlobalSection L g :=
  Subtype.mk (fun _ _ => 0)
    ⟨fun _ => analyticOnNhd_const, fun _ _ _ _ _ => by simp⟩

private noncomputable def addSection {M : Type} [TopologicalSpace M]
    [ChartedSpace (Coordinates 1) M] (L : HolomorphicLineBundle 1 M) (g : M → M → M → ℂ)
    (s t : GlobalSection L g) : GlobalSection L g :=
  Subtype.mk (fun i z => s.val i z + t.val i z)
    ⟨fun i => (s.property.1 i).add (t.property.1 i),
     fun i j x hi hj => by
       dsimp only
       rw [s.property.2 i j x hi hj, t.property.2 i j x hi hj, mul_add]⟩

private noncomputable def smulSection {M : Type} [TopologicalSpace M]
    [ChartedSpace (Coordinates 1) M] (L : HolomorphicLineBundle 1 M) (g : M → M → M → ℂ)
    (a : ℂ) (s : GlobalSection L g) : GlobalSection L g :=
  Subtype.mk (fun i z => a * s.val i z)
    ⟨fun i => analyticOnNhd_const.mul (s.property.1 i),
     fun i j x hi hj => by
       dsimp only
       rw [s.property.2 i j x hi hj, mul_left_comm]⟩

private lemma fderiv_add_eval {f g : Coordinates 1 → ℂ} {z : Coordinates 1}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    fderiv ℂ (fun w => f w + g w) z (fun _ => 1) =
      fderiv ℂ f z (fun _ => 1) + fderiv ℂ g z (fun _ => 1) := by
  have h := (hf.differentiableAt.hasFDerivAt.add hg.differentiableAt.hasFDerivAt).fderiv
  exact congrArg (fun L : Coordinates 1 →L[ℂ] ℂ => L (fun _ => 1)) h

private lemma fderiv_const_mul_eval (a : ℂ) {f : Coordinates 1 → ℂ} {z : Coordinates 1}
    (hf : AnalyticAt ℂ f z) :
    fderiv ℂ (fun w => a * f w) z (fun _ => 1) =
      a * fderiv ℂ f z (fun _ => 1) := by
  have h := (hf.differentiableAt.hasFDerivAt.const_smul a).fderiv
  exact congrArg (fun L : Coordinates 1 →L[ℂ] ℂ => L (fun _ => 1)) h

private noncomputable def jetRange {M : Type} [TopologicalSpace M]
    [ChartedSpace (Coordinates 1) M] (L : HolomorphicLineBundle 1 M) (g : M → M → M → ℂ)
    (D : M →₀ ℕ) : Submodule ℂ (JJ D → ℂ) where
  carrier := {w | ∃ s : GlobalSection L g, jet L g D s = w}
  zero_mem' := by
    refine ⟨zeroSection L g, funext fun i => ?_⟩
    unfold jet zeroSection
    split_ifs
    · rfl
    · simp
  add_mem' := by
    rintro w₁ w₂ ⟨s, rfl⟩ ⟨t, rfl⟩
    refine ⟨addSection L g s t, funext fun i => ?_⟩
    dsimp only [Pi.add_apply]
    unfold jet
    split_ifs
    · rfl
    · have hs : AnalyticAt ℂ (s.val i.1) (L.chart i.1 i.1) :=
        s.property.1 i.1 _ ((L.chart i.1).map_source (L.mem_source i.1))
      have ht : AnalyticAt ℂ (t.val i.1) (L.chart i.1 i.1) :=
        t.property.1 i.1 _ ((L.chart i.1).map_source (L.mem_source i.1))
      exact fderiv_add_eval hs ht
  smul_mem' := by
    rintro a w ⟨s, rfl⟩
    refine ⟨smulSection L g a s, funext fun i => ?_⟩
    dsimp only [Pi.smul_apply, smul_eq_mul]
    unfold jet
    split_ifs
    · rfl
    · have hs : AnalyticAt ℂ (s.val i.1) (L.chart i.1 i.1) :=
        s.property.1 i.1 _ ((L.chart i.1).map_source (L.mem_source i.1))
      exact fderiv_const_mul_eval a hs

private lemma surj_iff_ab {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates 1) M]
    (L : HolomorphicLineBundle 1 M) (g : M → M → M → ℂ) (D : M →₀ ℕ) :
    (∀ a b : M → ℂ, ∃ s : GlobalSection L g,
      (∀ x, D x ≠ 0 → s.val x (L.chart x x) = a x) ∧
      (∀ x, 2 ≤ D x → fderiv ℂ (s.val x) (L.chart x x) (fun _ => 1) = b x)) ↔
      ∀ w : JJ D → ℂ, w ∈ jetRange L g D := by
  classical
  constructor
  · intro hall w
    let a : M → ℂ := fun x =>
      if hx : x ∈ D.support then
        w ⟨⟨x, hx⟩, ⟨0, by dsimp; have := Finsupp.mem_support_iff.mp hx; omega⟩⟩
      else 0
    let b : M → ℂ := fun x =>
      if hx : 2 ≤ D x then
        w ⟨⟨x, Finsupp.mem_support_iff.mpr (by omega)⟩, ⟨1, by dsimp; omega⟩⟩
      else 0
    obtain ⟨s, hsa, hsb⟩ := hall a b
    refine ⟨s, ?_⟩
    funext ⟨⟨x, hx⟩, ⟨k, hk⟩⟩
    have hx0 : D x ≠ 0 := Finsupp.mem_support_iff.mp hx
    have hmin : k < min (D x) 2 := hk
    have hk2 : k = 0 ∨ k = 1 := by omega
    rcases hk2 with rfl | rfl
    · simp only [jet, ite_true]
      rw [hsa x hx0]
      dsimp only [a]
      rw [dif_pos hx]
    · have hx2 : 2 ≤ D x := by omega
      simp only [jet, one_ne_zero, ite_false]
      rw [hsb x hx2]
      dsimp only [b]
      rw [dif_pos hx2]
  · intro hmem a b
    let w : JJ D → ℂ := fun i => if i.2.val = 0 then a i.1 else b i.1
    obtain ⟨s, hs⟩ := hmem w
    refine ⟨s, ?_, ?_⟩
    · intro x hx0
      have hx : x ∈ D.support := Finsupp.mem_support_iff.mpr hx0
      have h0 : 0 < min (D x) 2 := by omega
      have eq := congrFun hs ⟨⟨x, hx⟩, ⟨0, h0⟩⟩
      simpa [jet, w] using eq
    · intro x hx2
      have hx : x ∈ D.support := Finsupp.mem_support_iff.mpr (by omega)
      have h1 : 1 < min (D x) 2 := by omega
      have eq := congrFun hs ⟨⟨x, hx⟩, ⟨1, h1⟩⟩
      simpa [jet, w] using eq

theorem OMA.solution : OMA.R_wp_fujita_conjecture_R2_H1_R1_H1_R1.H2 := by
  intro M _ _ L g D
  classical
  refine (surj_iff_ab L g D).not.trans ?_
  refine (annih (jetRange L g D)).trans ?_
  constructor
  · rintro ⟨c, hc, hw⟩
    exact ⟨c, hc, fun s => hw (jet L g D s) ⟨s, rfl⟩⟩
  · rintro ⟨c, hc, hs⟩
    exact ⟨c, hc, by rintro w ⟨s, rfl⟩; exact hs s⟩
