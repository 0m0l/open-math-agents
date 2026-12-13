import OMAStatements.S_mo_208316
import Mathlib

theorem OMA.S_mo_208316.core : ∀ (m : ℕ) (U K : Type) [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] [AddCommGroup K] [Module ℂ K] [FiniteDimensional ℂ K],
    Module.finrank ℂ U = m → ¬ (Module.finrank ℂ K ∣ m) →
    ∀ (F : U →ₗ[ℂ] U) (G : U →ₗ[ℂ] K), ∃ (a1 : U →ₗ[ℂ] U) (a2 : K →ₗ[ℂ] U),
      (a1 ≠ 0 ∨ a2 ≠ 0) ∧ G ∘ₗ a1 = 0 ∧ F ∘ₗ a1 - a1 ∘ₗ F = a2 ∘ₗ G := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro U K _ _ _ _ _ _ hU hk F G
  have hm0 : m ≠ 0 := by rintro rfl; exact hk (dvd_zero _)
  have hUnt : Nontrivial U := by
    apply Module.nontrivial_of_finrank_pos (R := ℂ); omega
  by_cases hk0 : Module.finrank ℂ K = 0
  · have hKs : Subsingleton K := Module.finrank_zero_iff.mp hk0
    refine ⟨LinearMap.id, 0, Or.inl ?_, ?_, ?_⟩
    · intro h
      obtain ⟨v, hv⟩ := exists_ne (0 : U)
      exact hv (by simpa using LinearMap.congr_fun h v)
    · ext u; exact Subsingleton.elim _ _
    · ext u; simp
  by_cases hsurj : LinearMap.range G = ⊤
  · -- reduction to the kernel
    set W := LinearMap.ker G with hW
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl W
    let π : U →ₗ[ℂ] W := Submodule.linearProjOfIsCompl W C hC
    let ι : W →ₗ[ℂ] U := W.subtype
    have hπι : ∀ w : W, π (ι w) = w := fun w => Submodule.linearProjOfIsCompl_apply_left hC w
    have hrank := LinearMap.finrank_range_add_finrank_ker G
    rw [hsurj, finrank_top] at hrank
    have hWr : Module.finrank ℂ W = m - Module.finrank ℂ K := by rw [hW]; omega
    have hlt : m - Module.finrank ℂ K < m := by omega
    have hk' : ¬ (Module.finrank ℂ K ∣ m - Module.finrank ℂ K) := by
      intro hd
      apply hk
      have := Nat.dvd_add hd (dvd_refl (Module.finrank ℂ K))
      rwa [Nat.sub_add_cancel (by omega)] at this
    obtain ⟨c2, c1, hne, h1, h2⟩ := ih _ hlt W K hWr hk' (π ∘ₗ F ∘ₗ ι) (G ∘ₗ F ∘ₗ ι)
    obtain ⟨s, hs⟩ := G.exists_rightInverse_of_surjective hsurj
    let a1 : U →ₗ[ℂ] U := ι ∘ₗ (c1 ∘ₗ G + c2 ∘ₗ π)
    let D : U →ₗ[ℂ] U := F ∘ₗ a1 - a1 ∘ₗ F
    have hGι : ∀ w : W, G (ι w) = 0 := fun w => w.2
    have ha1ι : ∀ w : W, a1 (ι w) = ι (c2 w) := by
      intro w
      simp only [a1, LinearMap.comp_apply, LinearMap.add_apply, hGι, map_zero, hπι, zero_add]
    have hker : ∀ v : U, G v = 0 → ι (π v) = v := by
      intro v hv
      have : π v = ⟨v, hv⟩ := hπι ⟨v, hv⟩
      rw [this]; rfl
    have hDι : ∀ w : W, D (ι w) = 0 := by
      intro w
      have e1 : F (a1 (ι w)) = ι ((π ∘ₗ F ∘ₗ ι) (c2 w)) := by
        rw [ha1ι]
        have : G (F (ι (c2 w))) = 0 := by
          have := LinearMap.congr_fun h1 w
          simpa using this
        simp only [LinearMap.comp_apply]
        rw [hker _ this]
      have e2 : a1 (F (ι w)) = ι (c1 ((G ∘ₗ F ∘ₗ ι) w) + c2 ((π ∘ₗ F ∘ₗ ι) w)) := by
        simp [a1]
      have e3 := LinearMap.congr_fun h2 w
      simp only [LinearMap.sub_apply, LinearMap.comp_apply] at e3
      simp only [D, LinearMap.sub_apply, LinearMap.comp_apply] at e1 e2 ⊢
      rw [e1, e2, ← e3]
      simp
    refine ⟨a1, D ∘ₗ s, Or.inl ?_, ?_, ?_⟩
    · intro h0
      have hc2 : c2 = 0 := by
        ext w
        have := ha1ι w
        rw [h0, LinearMap.zero_apply] at this
        have := this.symm
        simpa [ι] using this
      have hc1 : c1 = 0 := by
        ext κ
        have := LinearMap.congr_fun h0 (s κ)
        have hGs : G (s κ) = κ := LinearMap.congr_fun hs κ
        simp only [a1, hc2, LinearMap.comp_apply, LinearMap.add_apply, hGs,
          LinearMap.zero_apply, add_zero] at this
        simpa [ι] using this
      rcases hne with h | h
      · exact h hc2
      · exact h hc1
    · ext u
      simp only [a1, LinearMap.comp_apply, LinearMap.zero_apply]
      exact hGι _
    · ext u
      have hmem : G (u - s (G u)) = 0 := by
        rw [map_sub]
        have : G (s (G u)) = G u := LinearMap.congr_fun hs (G u)
        rw [this, sub_self]
      have := hDι ⟨u - s (G u), hmem⟩
      have hι : ι ⟨u - s (G u), hmem⟩ = u - s (G u) := rfl
      rw [hι, map_sub, sub_eq_zero] at this
      show D u = D (s (G u))
      exact this
  · -- G not surjective
    obtain ⟨w, hw0, hwle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hsurj)
    obtain ⟨v, hv⟩ := exists_ne (0 : U)
    refine ⟨0, w.smulRight v, Or.inr ?_, by simp, ?_⟩
    · intro h
      apply hw0
      ext κ
      have := LinearMap.congr_fun h κ
      simp only [LinearMap.smulRight_apply, LinearMap.zero_apply] at this
      simpa [hv] using this
    · ext u
      have : w (G u) = 0 := hwle (LinearMap.mem_range_self G u)
      simp [this]

theorem OMA.S_mo_208316.rep {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (f : Matrix p q ℂ →ₗ[ℂ] ℂ) (X : Matrix p q ℂ) :
    f X = Matrix.trace ((Matrix.of fun i j => f (Matrix.single j i 1)) * X) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  have : ∀ i j, Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : ℂ) := by
    intro i j; rw [Matrix.smul_single, smul_eq_mul, mul_one]
  simp only [this, map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.of_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

theorem OMA.solution : type_of% @OMA.S_mo_208316.main := by
  intro n k hkn hk
  intro A l
  set m := n - k with hm
  have hk' : ¬ k ∣ m := by
    intro h; apply hk
    have := Nat.dvd_add h (dvd_refl k)
    rwa [hm, Nat.sub_add_cancel hkn] at this
  let lX : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] ℂ := l ∘ₗ LinearMap.inl ℂ _ _
  let lY : Matrix (Fin m) (Fin k) ℂ →ₗ[ℂ] ℂ := l ∘ₗ LinearMap.inr ℂ _ _
  let F : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => lX (Matrix.single j i 1)
  let G : Matrix (Fin k) (Fin m) ℂ := Matrix.of fun i j => lY (Matrix.single j i 1)
  have hl : ∀ X Y, l (X, Y) = Matrix.trace (F * X) + Matrix.trace (G * Y) := by
    intro X Y
    have : ((X, Y) : A) = LinearMap.inl ℂ _ _ X + LinearMap.inr ℂ _ _ Y := by simp
    rw [this, map_add]
    exact congrArg₂ (· + ·) (OMA.S_mo_208316.rep lX X) (OMA.S_mo_208316.rep lY Y)
  obtain ⟨a1', a2', hne, h1, h2⟩ := OMA.S_mo_208316.core m (Fin m → ℂ) (Fin k → ℂ)
    (Module.finrank_fin_fun ℂ) (by rwa [Module.finrank_fin_fun]) (Matrix.toLin' F) (Matrix.toLin' G)
  set a1 := LinearMap.toMatrix' a1' with ha1
  set a2 := LinearMap.toMatrix' a2' with ha2
  have e1 : a1' = Matrix.toLin' a1 := by simp [ha1]
  have e2 : a2' = Matrix.toLin' a2 := by simp [ha2]
  rw [e1] at h1 h2 hne
  rw [e2] at h2 hne
  rw [← Matrix.toLin'_mul] at h1
  rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← map_sub] at h2
  have hG : G * a1 = 0 := Matrix.toLin'.injective (by rw [h1, map_zero])
  have hF : F * a1 - a1 * F = a2 * G := Matrix.toLin'.injective h2
  refine ⟨(a1, a2), ?_, ?_⟩
  · intro h
    have h1' : a1 = 0 := congrArg Prod.fst h
    have h2' : a2 = 0 := congrArg Prod.snd h
    rw [h1', h2'] at hne
    simp at hne
  · intro b
    rw [hl]
    have hF' : F * a1 = a1 * F + a2 * G := by rw [← hF]; abel
    simp only
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hG, hF', Matrix.add_mul,
      Matrix.trace_add, Matrix.zero_mul, Matrix.trace_zero,
      Matrix.trace_mul_cycle F b.1 a1, Matrix.trace_mul_cycle G b.1 a2]
    ring
