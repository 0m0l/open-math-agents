import OMAStatements.S_mo_349152
import Mathlib

/-! Transport by `σ`. The relations for `f` give, by induction on the word `P`,
`f b i (P · v q) = (vertex b (deg b q i) P) · v (dest b q)`, since `deg b q` turns the shift
`shifted b i k` into `+ k + 1`. Composing the two vertex maps returns to the base `v q`, so
`E i j = σ ∘ f false i ∘ f true j ∘ σ⁻¹` has the required action, which determines it on a dense
span (uniqueness). Then `H = σ ∘ G ∘ σ⁻¹` and its exponential series are the images under `σ` of
those of `G`. -/

namespace OMA.P349152

open OMA.S_mo_349152

theorem transport {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    [NormedSpace ℂ V] [NormedSpace ℂ W] (σ : V ≃L[ℂ] W)
    (p : ℕ → Module.End ℂ V) (a : ℕ → Module.End ℂ W)
    (hσ : ∀ k x, σ (p k x) = a k (σ x)) (x : V) (P : Poly) :
    σ (evalP p x P) = evalP a (σ x) P := by
  induction P with
  | vac => rfl
  | zero => simp [evalP]
  | plus P Q ihP ihQ => simp [evalP, ihP, ihQ]
  | scale c P ih => simp [evalP, ih]
  | mulP k P ih => simp only [evalP]; rw [hσ, ih]

theorem deg_shift (b : Bool) (q i : ℤ) (k : ℕ) :
    deg b q (shifted b i k) = deg b q i + (k : ℤ) + 1 := by
  cases b <;> simp [deg, shifted] <;> ring

theorem vertex_lemma {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (v : ℤ → V) (p : ℕ → Module.End ℂ V) (f : Bool → ℤ → V →L[ℂ] V)
    (hv : ∀ b q i, f b i (v q) = evalP p (v (dest b q)) (initial b (deg b q i)))
    (hp : ∀ b i k x, f b i (p k x) = p k (f b i x) + (- sign b) • f b (shifted b i k) x)
    (b : Bool) (q : ℤ) (P : Poly) :
    ∀ i, f b i (evalP p (v q) P) = evalP p (v (dest b q)) (vertex b (deg b q i) P) := by
  induction P with
  | vac => intro i; simp only [evalP, vertex]; exact hv b q i
  | zero => intro i; simp [evalP, vertex]
  | plus P Q ihP ihQ => intro i; simp [evalP, vertex, ihP, ihQ]
  | scale c P ih => intro i; simp [evalP, vertex, ih]
  | mulP k P ih =>
    intro i
    simp only [evalP, vertex]
    rw [hp, ih i, ih (shifted b i k), deg_shift]

end OMA.P349152

open OMA.S_mo_349152 OMA.P349152 in
theorem OMA.solution : type_of% @OMA.S_mo_349152.main := by
  intro V W _ _ _ _ σ v p a f hσ hdense hv hp A G U hG hU
  let σL : V →L[ℂ] W := σ.toContinuousLinearMap
  let σi : W →L[ℂ] V := σ.symm.toContinuousLinearMap
  let E : ℤ → ℤ → W →L[ℂ] W := fun i j => σL.comp ((f false i).comp ((f true j).comp σi))
  have hpair : ∀ i j q P, f false i (f true j (evalP p (v q) P)) =
      evalP p (v q) (pairVertex q i j P) := by
    intro i j q P
    rw [vertex_lemma v p f hv hp true q P j]
    rw [vertex_lemma v p f hv hp false (dest true q) _ i]
    have h1 : dest false (dest true q) = q := by simp [dest]
    have h2 : dest true q = q - 1 := by simp [dest]
    rw [h1, h2]
    rfl
  have hE : ∀ i j q P, E i j (evalP a (σ (v q)) P) = evalP a (σ (v q)) (pairVertex q i j P) := by
    intro i j q P
    simp only [E, σL, σi, ContinuousLinearMap.coe_comp', ContinuousLinearEquiv.coe_coe,
      Function.comp_apply]
    rw [← transport σ p a hσ, ContinuousLinearEquiv.symm_apply_apply, hpair,
      transport σ p a hσ]
  refine ⟨E, fun i j => ⟨E i j, hE i j, fun T hT => ?_⟩, hE, ?_⟩
  · apply ContinuousLinearMap.ext_on hdense
    rintro _ ⟨⟨q, P⟩, rfl⟩
    simp only
    rw [hT q P, hE i j q P]
  · let H : W →L[ℂ] W := σL.comp (G.comp σi)
    refine ⟨H, fun y => ?_, fun y => ?_⟩
    · have := (hG (σ.symm y)).mapL σL
      convert this using 1
      · funext t
        simp [E, σL, σi, map_smul]
      · rfl
    · have hpow : ∀ n : ℕ, (H ^ n) y = σ ((G ^ n) (σ.symm y)) := by
        intro n
        induction n generalizing y with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, pow_succ, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
            ih]
          simp [H, σL, σi]
      have := (hU (σ.symm y)).mapL σL
      convert this using 1
      · funext n
        simp [hpow, σL, map_smul]
      · rfl
