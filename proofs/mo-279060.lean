import OMAStatements.S_mo_279060

open OMA.S_mo_279060

namespace OMA_Helpers

variable {M N : SetModel} (E : EndExtension M N)

lemma mapCons (z : M.Dom) (e : Nat → M.Dom) :
    E.emb ∘ consEnv z e = consEnv (E.emb z) (E.emb ∘ e) := by
  funext i
  cases i <;> rfl

lemma absolute (e : Nat → M.Dom) (p : Delta0Formula) :
    evalDelta0 M e p ↔ evalDelta0 N (E.emb ∘ e) p := by
  induction p generalizing e with
  | eq i j => exact Iff.intro (congrArg E.emb) (E.inj _ _)
  | mem i j => exact E.pres_mem _ _
  | not p ih => exact not_congr (ih e)
  | and p q hp hq => exact and_congr (hp e) (hq e)
  | or p q hp hq => exact or_congr (hp e) (hq e)
  | bExists b p ih =>
    simp only [evalDelta0, Function.comp_apply, ih, mapCons]
    constructor
    · rintro ⟨z, hz, h⟩
      exact ⟨E.emb z, (E.pres_mem _ _).mp hz, h⟩
    · rintro ⟨w, hw, h⟩
      obtain ⟨z, rfl, hz⟩ := E.end_ext _ _ hw
      exact ⟨z, hz, h⟩
  | bForall b p ih =>
    simp only [evalDelta0, Function.comp_apply, ih, mapCons]
    constructor
    · intro h w hw
      obtain ⟨z, rfl, hz⟩ := E.end_ext _ _ hw
      exact h z hz
    · intro h z hz
      exact h _ ((E.pres_mem _ _).mp hz)

lemma persist (e : Nat → M.Dom) (p : Sigma1Formula) :
    evalSigma1 M e p → evalSigma1 N (E.emb ∘ e) p := by
  induction p generalizing e with
  | ofDelta0 p => exact (absolute E e p).mp
  | and p q hp hq => exact fun h => ⟨hp e h.1, hq e h.2⟩
  | or p q hp hq => exact Or.imp (hp e) (hq e)
  | bExists b p ih =>
    simp only [evalSigma1]
    rintro ⟨z, hz, h⟩
    exact ⟨E.emb z, (E.pres_mem _ _).mp hz, by rw [← mapCons]; exact ih _ h⟩
  | bForall b p ih =>
    simp only [evalSigma1, Function.comp_apply]
    intro h w hw
    obtain ⟨z, rfl, hz⟩ := E.end_ext _ _ hw
    rw [← mapCons]
    exact ih _ (h z hz)
  | uExists p ih =>
    simp only [evalSigma1]
    rintro ⟨z, h⟩
    exact ⟨E.emb z, by rw [← mapCons]; exact ih _ h⟩

lemma liftEnv (e : Nat → M.Dom) (σ : Nat → Nat) (z : M.Dom) :
    consEnv z e ∘ upRen σ = consEnv z (e ∘ σ) := by
  funext i
  cases i <;> rfl

lemma renameD (e : Nat → M.Dom) (σ : Nat → Nat) (p : Delta0Formula) :
    evalDelta0 M e (substDelta0 σ p) ↔ evalDelta0 M (e ∘ σ) p := by
  induction p generalizing e σ <;>
    simp_all only [substDelta0, evalDelta0, Function.comp_apply, liftEnv]

lemma renameS (e : Nat → M.Dom) (σ : Nat → Nat) (p : Sigma1Formula) :
    evalSigma1 M e (substSigma1 σ p) ↔ evalSigma1 M (e ∘ σ) p := by
  induction p generalizing e σ <;>
    simp_all only [substSigma1, evalSigma1, renameD, Function.comp_apply, liftEnv]

lemma composition (p q : Sigma1Formula) (x y : M.Dom) :
    Graph M (compSigma1 p q) x y ↔ ∃ z, Graph M p x z ∧ Graph M q z y := by
  simp only [Graph, compSigma1, evalSigma1, renameS]
  apply exists_congr
  intro z
  have h₁ : consEnv z (env2 x y) ∘ (fun i => if i = 0 then 1 else 0) = env2 x z := by
    funext i
    cases i <;> rfl
  have h₂ : consEnv z (env2 x y) ∘ (fun i => if i = 0 then 0 else 2) = env2 z y := by
    funext i
    cases i <;> rfl
  rw [h₁, h₂]

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_279060.main := by
  constructor
  · intro M N E p hf x y h z
    have he : E.emb ∘ env2 x y = env2 (E.emb x) (E.emb y) := by
      funext i
      cases i <;> rfl
    have hy : Graph N p (E.emb x) (E.emb y) := by
      unfold Graph
      rw [← he]
      exact persist E _ p h
    exact ⟨fun hz => hf _ _ _ hz hy, fun hz => hz.symm ▸ hy⟩
  · intro p q
    refine ⟨compSigma1 p q, fun M => ⟨composition p q, ?_⟩⟩
    intro hp hq x y z hy hz
    obtain ⟨a, ha, hay⟩ := (composition p q x y).mp hy
    obtain ⟨b, hb, hbz⟩ := (composition p q x z).mp hz
    obtain rfl := hp x a b ha hb
    exact hq _ _ _ hay hbz
