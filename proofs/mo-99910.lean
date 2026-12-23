import OMAStatements.S_mo_99910

open OMA.S_mo_99910

lemma comm_all {G : Type} [Group G] {n : ℕ} (rho : G →* Matrix (Fin n) (Fin n) ℂ) (S : Set G)
    (hS : Subgroup.closure S = ⊤) (M : Matrix (Fin n) (Fin n) ℂ) (hM : M ∈ commutantOf rho S) :
    ∀ g : G, M * rho g = rho g * M := by
  intro g
  have hg : g ∈ Subgroup.closure S := by rw [hS]; exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hM x hx
  | one => simp
  | mul x y _ _ hx hy =>
    rw [map_mul, ← Matrix.mul_assoc, hx, Matrix.mul_assoc, hy, Matrix.mul_assoc]
  | inv x _ hx =>
    have h1 : rho x⁻¹ * rho x = 1 := by rw [← map_mul]; simp
    have h2 : rho x * rho x⁻¹ = 1 := by rw [← map_mul]; simp
    calc M * rho x⁻¹ = rho x⁻¹ * rho x * M * rho x⁻¹ := by rw [h1, Matrix.one_mul]
      _ = rho x⁻¹ * (rho x * M) * rho x⁻¹ := by rw [Matrix.mul_assoc (rho x⁻¹)]
      _ = rho x⁻¹ * (M * rho x) * rho x⁻¹ := by rw [hx]
      _ = rho x⁻¹ * M := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]

lemma one_mem_comm {G : Type} [Group G] {n : ℕ} (rho : G →* Matrix (Fin n) (Fin n) ℂ)
    (S : Set G) : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ commutantOf rho S := by
  intro s _
  simp

lemma scalar_of_irred {G : Type} [Group G] {n : ℕ} (rho : G →* Matrix (Fin n) (Fin n) ℂ)
    (S : Set G) (hS : Subgroup.closure S = ⊤) (hn : 0 < n)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ), (∀ g : G, ∀ v ∈ W, Matrix.mulVec (rho g) v ∈ W) →
        W = ⊥ ∨ W = ⊤)
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : M ∈ commutantOf rho S) :
    ∃ c : ℂ, c • (1 : Matrix (Fin n) (Fin n) ℂ) = M := by
  have : Nontrivial (Fin n → ℂ) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
  have hcomm := comm_all rho S hS M hM
  have hinv : ∀ g : G, ∀ v ∈ Module.End.eigenspace (Matrix.toLin' M) c,
      Matrix.mulVec (rho g) v ∈ Module.End.eigenspace (Matrix.toLin' M) c := by
    intro g v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    rw [Matrix.toLin'_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, hcomm g, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  rcases hirr _ hinv with h | h
  · exact absurd h hc
  · refine ⟨c, ?_⟩
    ext i j
    have hj : Matrix.toLin' M (Pi.single j 1) = c • Pi.single j 1 := by
      rw [← Module.End.mem_eigenspace_iff, h]; trivial
    have := congrFun hj i
    rw [Matrix.toLin'_apply, Matrix.mulVec_single_one] at this
    simp [Matrix.one_apply, Pi.single_apply, eq_comm] at this ⊢
    rw [← this]

lemma exists_proj {G : Type} [Group G] [Fintype G] {n : ℕ}
    (rho : G →* Matrix (Fin n) (Fin n) ℂ)
    (W : Submodule ℂ (Fin n → ℂ)) (hW : ∀ g : G, ∀ v ∈ W, Matrix.mulVec (rho g) v ∈ W) :
    ∃ P : Matrix (Fin n) (Fin n) ℂ, (∀ g : G, P * rho g = rho g * P) ∧
      (∀ w ∈ W, Matrix.mulVec P w = w) ∧ (∀ v, Matrix.mulVec P v ∈ W) := by
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl W
  let p : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := W.subtype ∘ₗ Submodule.projectionOnto W Q hQ
  have hp1 : ∀ v, p v ∈ W := fun v => (Submodule.projectionOnto W Q hQ v).2
  have hp2 : ∀ w ∈ W, p w = w := by
    intro w hw
    simp [p, hw]
  have hPm : ∀ v, Matrix.mulVec (LinearMap.toMatrix' p) v = p v := by
    intro v
    simp
  set Pm := LinearMap.toMatrix' p with hPmdef
  let f : G → Matrix (Fin n) (Fin n) ℂ := fun g => rho g * Pm * rho g⁻¹
  let P : Matrix (Fin n) (Fin n) ℂ := (Fintype.card G : ℂ)⁻¹ • ∑ g, f g
  have hconj : ∀ h : G, rho h⁻¹ * P * rho h = P := by
    intro h
    have hf : ∀ g, rho h⁻¹ * f g * rho h = f (h⁻¹ * g) := by
      intro g
      simp [f, map_mul, Matrix.mul_assoc]
    simp only [P, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    rw [Finset.sum_congr rfl (fun g _ => hf g)]
    exact Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ (fun _ => rfl)
  have hvec : ∀ v, Matrix.mulVec P v =
      (Fintype.card G : ℂ)⁻¹ • ∑ g, Matrix.mulVec (rho g) (p (Matrix.mulVec (rho g⁻¹) v)) := by
    intro v
    simp only [P, f, Matrix.smul_mulVec, Matrix.sum_mulVec, ← hPm, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hcard : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  refine ⟨P, ?_, ?_, ?_⟩
  · intro h
    have := hconj h
    calc P * rho h = rho h * (rho h⁻¹ * P * rho h) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← map_mul]; simp
      _ = rho h * P := by rw [this]
  · intro w hw
    rw [hvec]
    have : ∀ g : G, Matrix.mulVec (rho g) (p (Matrix.mulVec (rho g⁻¹) w)) = w := by
      intro g
      rw [hp2 _ (hW g⁻¹ w hw), Matrix.mulVec_mulVec, ← map_mul]
      simp
    rw [Finset.sum_congr rfl (fun g _ => this g), Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  · intro v
    rw [hvec]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ => hW g _ (hp1 _))

lemma irred_of_finrank {G : Type} [Group G] [Fintype G] {n : ℕ}
    (rho : G →* Matrix (Fin n) (Fin n) ℂ) (S : Set G)
    (h1 : Module.finrank ℂ (commutantOf rho S) = 1) :
    0 < n ∧ ∀ W : Submodule ℂ (Fin n → ℂ), (∀ g : G, ∀ v ∈ W, Matrix.mulVec (rho g) v ∈ W) →
        W = ⊥ ∨ W = ⊤ := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      have h0 : Module.finrank ℂ (commutantOf rho S) ≤ 0 := by
        simpa [Module.finrank_matrix] using Submodule.finrank_le (commutantOf rho S)
      omega
    · exact h
  refine ⟨hn, ?_⟩
  intro W hW
  by_contra hcon
  push Not at hcon
  obtain ⟨hbot, htop⟩ := hcon
  obtain ⟨P, hPc, hPW, hPr⟩ := exists_proj rho W hW
  have hPmem : P ∈ commutantOf rho S := fun s _ => hPc s
  have hfin := (finrank_eq_one_iff_of_nonzero'
    (⟨1, one_mem_comm rho S⟩ : commutantOf rho S) (by
      intro h
      have h0 : (1 : Matrix (Fin n) (Fin n) ℂ) = 0 := congrArg Subtype.val h
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      exact one_ne_zero h0)).1 h1 ⟨P, hPmem⟩
  obtain ⟨c, hc⟩ := hfin
  have hc' : c • (1 : Matrix (Fin n) (Fin n) ℂ) = P := congrArg Subtype.val hc
  have hvec : ∀ v, Matrix.mulVec P v = c • v := by
    intro v
    rw [← hc', Matrix.smul_mulVec, Matrix.one_mulVec]
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hcone : c = 1 := by
    have h2 := hPW w hw
    rw [hvec] at h2
    by_contra hne
    apply hw0
    have : (c - 1) • w = 0 := by rw [sub_smul, h2, one_smul, sub_self]
    rcases smul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hne
    · exact h
  obtain ⟨x, hxW⟩ : ∃ x, x ∉ W := by
    by_contra h
    push Not at h
    exact htop (eq_top_iff.2 fun x _ => h x)
  apply hxW
  have := hPr x
  rwa [hvec, hcone, one_smul] at this

theorem OMA.solution : type_of% @OMA.S_mo_99910.main := by
  intro G _ _ n rho S hS
  constructor
  · rintro ⟨hn, hirr⟩
    have hne : (⟨1, one_mem_comm rho S⟩ : commutantOf rho S) ≠ 0 := by
      intro h
      have h0 : (1 : Matrix (Fin n) (Fin n) ℂ) = 0 := congrArg Subtype.val h
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      exact one_ne_zero h0
    refine (finrank_eq_one_iff_of_nonzero' _ hne).2 ?_
    intro w
    obtain ⟨c, hc⟩ := scalar_of_irred rho S hS hn hirr w.1 w.2
    exact ⟨c, Subtype.ext hc⟩
  · exact irred_of_finrank rho S
