import OMAStatements.S_mo_126195
import Mathlib.Algebra.Group.Basic
import Mathlib.Analysis.Subadditive

open OMA.S_mo_126195

private lemma isProdComm_one {G : Type} [Group G] : IsProdComm 0 (1 : G) :=
  ⟨[], rfl, rfl⟩

private lemma isProdComm_mul {G : Type} [Group G] {k₁ k₂ : ℕ} {g h : G}
    (hg : IsProdComm k₁ g) (hh : IsProdComm k₂ h) : IsProdComm (k₁ + k₂) (g * h) := by
  rcases hg with ⟨l₁, rfl, h₁⟩
  rcases hh with ⟨l₂, rfl, h₂⟩
  refine ⟨l₁ ++ l₂, List.length_append, ?_⟩
  rw [List.map_append, List.prod_append, h₁, h₂]

private lemma isProdComm_pow {G : Type} [Group G] {g : G} (hg : ∃ k, IsProdComm k g) (n : ℕ) :
    ∃ k, IsProdComm k (g ^ n) := by
  induction n with
  | zero => exact ⟨0, by simpa using isProdComm_one (G := G)⟩
  | succ m ih =>
    rcases ih with ⟨k₁, hk₁⟩
    rcases hg with ⟨k₂, hk₂⟩
    refine ⟨k₁ + k₂, ?_⟩
    rw [pow_succ]
    exact isProdComm_mul hk₁ hk₂

private lemma isProdComm_inv {G : Type} [Group G] {k : ℕ} {g : G} (hg : IsProdComm k g) :
    IsProdComm k g⁻¹ := by
  rcases hg with ⟨l, rfl, hl⟩
  refine ⟨l.reverse.map Prod.swap, by simp, ?_⟩
  rw [← hl]
  clear hl
  induction l with
  | nil => simp
  | cons p t ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev] at ih ⊢
    rw [ih]
    congr 1
    simp [mul_assoc]

private lemma isProdComm_conj {G : Type} [Group G] {k : ℕ} {g : G} (x : G)
    (hg : IsProdComm k g) : IsProdComm k (x * g * x⁻¹) := by
  rcases hg with ⟨l, rfl, hl⟩
  refine ⟨l.map (fun p => (x * p.1 * x⁻¹, x * p.2 * x⁻¹)), by simp, ?_⟩
  rw [← hl]
  clear hl
  induction l with
  | nil => simp
  | cons p t ih =>
    simp only [List.map_cons, List.prod_cons] at ih ⊢
    have hstep : (x * p.1 * x⁻¹) * (x * p.2 * x⁻¹) * (x * p.1 * x⁻¹)⁻¹ * (x * p.2 * x⁻¹)⁻¹ =
        x * (p.1 * p.2 * p.1⁻¹ * p.2⁻¹) * x⁻¹ := by
      simp [mul_assoc]
    rw [hstep, ih]
    simp [mul_assoc]

private lemma commLen_mul_le {G : Type} [Group G] {g h : G}
    (hg : ∃ k, IsProdComm k g) (hh : ∃ k, IsProdComm k h) :
    commLen (g * h) ≤ commLen g + commLen h := by
  have hg' : IsProdComm (commLen g) g := Nat.sInf_mem hg
  have hh' : IsProdComm (commLen h) h := Nat.sInf_mem hh
  exact Nat.sInf_le (isProdComm_mul hg' hh')

theorem OMA.solution : type_of% @OMA.S_mo_126195.main := by
  intro G _ g h hg hh
  have hsub : commLen (g * h) ≤ commLen g + commLen h := commLen_mul_le hg hh
  have hinv : commLen g⁻¹ = commLen g := by
    apply le_antisymm
    · exact Nat.sInf_le (isProdComm_inv (Nat.sInf_mem hg))
    · have hginv : ∃ k, IsProdComm k g⁻¹ :=
        let ⟨k, hk⟩ := hg; ⟨k, isProdComm_inv hk⟩
      have h1 := isProdComm_inv (Nat.sInf_mem hginv)
      rw [inv_inv] at h1
      exact Nat.sInf_le h1
  have hconj : ∀ x : G, commLen (x * g * x⁻¹) = commLen g := by
    intro x
    apply le_antisymm
    · exact Nat.sInf_le (isProdComm_conj x (Nat.sInf_mem hg))
    · have hxg : ∃ k, IsProdComm k (x * g * x⁻¹) :=
        let ⟨k, hk⟩ := hg; ⟨k, isProdComm_conj x hk⟩
      have h1 := isProdComm_conj x⁻¹ (Nat.sInf_mem hxg)
      have heq : x⁻¹ * (x * g * x⁻¹) * (x⁻¹)⁻¹ = g := by simp [mul_assoc]
      rw [heq] at h1
      exact Nat.sInf_le h1
  have hu : Subadditive (fun n : ℕ => (commLen (g ^ n) : ℝ)) := by
    intro m n
    dsimp only
    rw [pow_add]
    exact_mod_cast commLen_mul_le (isProdComm_pow hg m) (isProdComm_pow hg n)
  have hbdd : BddBelow (Set.range fun n : ℕ => (commLen (g ^ n) : ℝ) / n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    positivity
  have htend := hu.tendsto_lim hbdd
  rw [Subadditive.lim] at htend
  exact ⟨hsub, hinv, hconj, htend⟩
