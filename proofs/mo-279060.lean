import OMAStatements.S_mo_279060

open OMA.S_mo_279060

namespace OMA.P_mo_279060

lemma mapCons {D F : Type} (f : D → F) (z : D) (env : Nat → D) :
    (fun i => f (consEnv z env i)) = consEnv (f z) (fun i => f (env i)) := by
  funext i
  cases i <;> rfl

lemma deltaAbsolute {M N : SetModel} (E : EndExtension M N)
    (φ : Delta0Formula) (env : Nat → M.Dom) :
    evalDelta0 M env φ ↔ evalDelta0 N (fun i => E.emb (env i)) φ := by
  induction φ generalizing env with
  | eq i j =>
    exact ⟨congrArg E.emb, E.inj _ _⟩
  | mem i j =>
    exact E.pres_mem _ _
  | not φ ih =>
    exact not_congr (ih env)
  | and φ ψ ihφ ihψ =>
    exact and_congr (ihφ env) (ihψ env)
  | or φ ψ ihφ ihψ =>
    exact or_congr (ihφ env) (ihψ env)
  | bExists b φ ih =>
    simp only [evalDelta0]
    constructor
    · rintro ⟨z, hz, he⟩
      exact ⟨E.emb z, (E.pres_mem _ _).mp hz,
        by simpa only [mapCons] using (ih (consEnv z env)).mp he⟩
    · rintro ⟨z, hz, he⟩
      obtain ⟨w, rfl, hw⟩ := E.end_ext (env b) z hz
      exact ⟨w, hw, (ih (consEnv w env)).mpr (by simpa only [mapCons] using he)⟩
  | bForall b φ ih =>
    simp only [evalDelta0]
    constructor
    · intro h z hz
      obtain ⟨w, rfl, hw⟩ := E.end_ext (env b) z hz
      simpa only [mapCons] using (ih (consEnv w env)).mp (h w hw)
    · intro h w hw
      apply (ih (consEnv w env)).mpr
      simpa only [mapCons] using h (E.emb w) ((E.pres_mem _ _).mp hw)

lemma sigmaUp {M N : SetModel} (E : EndExtension M N)
    (φ : Sigma1Formula) (env : Nat → M.Dom) :
    evalSigma1 M env φ → evalSigma1 N (fun i => E.emb (env i)) φ := by
  induction φ generalizing env with
  | ofDelta0 φ =>
    exact (deltaAbsolute E φ env).mp
  | and φ ψ ihφ ihψ =>
    exact fun h => ⟨ihφ env h.1, ihψ env h.2⟩
  | or φ ψ ihφ ihψ =>
    exact fun h => h.elim (fun hφ => Or.inl (ihφ env hφ)) (fun hψ => Or.inr (ihψ env hψ))
  | bExists b φ ih =>
    rintro ⟨z, hz, he⟩
    exact ⟨E.emb z, (E.pres_mem _ _).mp hz, by simpa only [mapCons] using ih _ he⟩
  | bForall b φ ih =>
    intro h z hz
    obtain ⟨w, rfl, hw⟩ := E.end_ext (env b) z hz
    simpa only [mapCons] using ih _ (h w hw)
  | uExists φ ih =>
    rintro ⟨z, hz⟩
    exact ⟨E.emb z, by simpa only [mapCons] using ih _ hz⟩

lemma renameCons {D : Type} (z : D) (env : Nat → D) (σ : Nat → Nat) :
    (fun i => consEnv z env (upRen σ i)) = consEnv z (fun i => env (σ i)) := by
  funext i
  cases i <;> rfl

lemma deltaRename (M : SetModel) (φ : Delta0Formula) (env : Nat → M.Dom)
    (σ : Nat → Nat) :
    evalDelta0 M env (substDelta0 σ φ) ↔ evalDelta0 M (fun i => env (σ i)) φ := by
  induction φ generalizing env σ <;> simp only [substDelta0, evalDelta0, *, renameCons]

lemma sigmaRename (M : SetModel) (φ : Sigma1Formula) (env : Nat → M.Dom)
    (σ : Nat → Nat) :
    evalSigma1 M env (substSigma1 σ φ) ↔ evalSigma1 M (fun i => env (σ i)) φ := by
  induction φ generalizing env σ <;>
    simp only [substSigma1, evalSigma1, deltaRename, *, renameCons]

lemma graphComp (M : SetModel) (φ ψ : Sigma1Formula) (x y : M.Dom) :
    Graph M (compSigma1 φ ψ) x y ↔ ∃ z, Graph M φ x z ∧ Graph M ψ z y := by
  simp only [Graph, compSigma1, evalSigma1, sigmaRename]
  have hf (z : M.Dom) :
      (fun i => consEnv z (env2 x y) (if i = 0 then 1 else 0)) = env2 x z := by
    funext i
    cases i <;> rfl
  have hg (z : M.Dom) :
      (fun i => consEnv z (env2 x y) (if i = 0 then 0 else 2)) = env2 z y := by
    funext i
    cases i <;> rfl
  simp only [hf, hg]

end OMA.P_mo_279060

open OMA.P_mo_279060

theorem OMA.solution : type_of% @OMA.S_mo_279060.main := by
  constructor
  · intro M N E φ h x y hy z
    have he : (fun i => E.emb (env2 x y i)) = env2 (E.emb x) (E.emb y) := by
      funext i
      cases i <;> rfl
    have hyN : Graph N φ (E.emb x) (E.emb y) := by
      have hp := sigmaUp E φ (env2 x y) hy
      rw [he] at hp
      exact hp
    exact ⟨fun hz => h _ _ _ hz hyN, fun hz => hz ▸ hyN⟩
  · intro φ ψ
    refine ⟨compSigma1 φ ψ, fun M => ⟨graphComp M φ ψ, ?_⟩⟩
    intro hf hg x y₁ y₂ h₁ h₂
    obtain ⟨z₁, h₁f, h₁g⟩ := (graphComp M φ ψ x y₁).mp h₁
    obtain ⟨z₂, h₂f, h₂g⟩ := (graphComp M φ ψ x y₂).mp h₂
    have h : z₁ = z₂ := hf _ _ _ h₁f h₂f
    subst z₂
    exact hg _ _ _ h₁g h₂g
