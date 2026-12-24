import OMAStatements.S_mo_288450

-- Credit: @mjkang-estrella

namespace OMA.P_mo_288450

/-- colour → nonzero Klein-group element -/
def dec : Fin 3 → ZMod 2 × ZMod 2 := ![(1, 0), (0, 1), (1, 1)]

/-- Klein-group element → colour -/
def enc (a : ZMod 2 × ZMod 2) : Fin 3 :=
  if a = (1, 0) then 0 else if a = (0, 1) then 1 else 2

lemma enc_inj : ∀ a b : ZMod 2 × ZMod 2, a ≠ 0 → b ≠ 0 → enc a = enc b → a = b := by
  unfold enc; decide

lemma dec_ne : ∀ i : Fin 3, dec i ≠ 0 := by unfold dec; decide

lemma dec_sum : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → dec i + dec j + dec k = 0 := by
  unfold dec; decide

lemma klein : ∀ a b d : ZMod 2 × ZMod 2, a ≠ 0 → b ≠ 0 → d ≠ 0 → a + b + d = 0 →
    a ≠ b ∧ a ≠ d ∧ b ≠ d := by decide

lemma three {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : ∀ v, G.degree v = 3) (v : V) :
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ G.incidenceFinset v = {x, y, z} := by
  have h := G.card_incidenceFinset_eq_degree v
  rw [hcubic v] at h
  exact Finset.card_eq_three.mp h

lemma sum3 {V : Type} [DecidableEq V] {M : Type} [AddCommMonoid M] (g : Sym2 V → M)
    (x y z : Sym2 V) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∑ e ∈ ({x, y, z} : Finset (Sym2 V)), g e = g x + g y + g z := by
  rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
    Finset.sum_singleton, add_assoc]

end OMA.P_mo_288450

open OMA.P_mo_288450 in
theorem OMA.solution : type_of% @OMA.S_mo_288450.main := by
  intro V _ _ G _ hcubic
  constructor
  · rintro ⟨f, hnz, hsum⟩
    refine ⟨fun e => enc (f e), ?_⟩
    intro v e₁ he₁ e₂ he₂ hne heq
    obtain ⟨x, y, z, hxy, hxz, hyz, hinc⟩ := three G hcubic v
    have hmem : ∀ e ∈ G.incidenceFinset v, f e ≠ 0 := fun e he =>
      hnz e ((G.mem_incidenceFinset v e).mp he).1
    have hx := hmem x (by rw [hinc]; simp)
    have hy := hmem y (by rw [hinc]; simp)
    have hz := hmem z (by rw [hinc]; simp)
    have hs := hsum v
    rw [hinc, sum3 f x y z hxy hxz hyz] at hs
    obtain ⟨d1, d2, d3⟩ := klein _ _ _ hx hy hz hs
    have h12 : f e₁ = f e₂ := enc_inj _ _ (hmem e₁ he₁) (hmem e₂ he₂) heq
    rw [hinc] at he₁ he₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
    rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl <;>
      first | exact hne rfl | exact d1 h12 | exact d1 h12.symm | exact d2 h12 | exact d2 h12.symm | exact d3 h12 | exact d3 h12.symm
  · rintro ⟨c, hc⟩
    refine ⟨fun e => dec (c e), fun e _ => dec_ne _, ?_⟩
    intro v
    obtain ⟨x, y, z, hxy, hxz, hyz, hinc⟩ := three G hcubic v
    have hx : x ∈ G.incidenceFinset v := by rw [hinc]; simp
    have hy : y ∈ G.incidenceFinset v := by rw [hinc]; simp
    have hz : z ∈ G.incidenceFinset v := by rw [hinc]; simp
    rw [hinc, sum3 (fun e => dec (c e)) x y z hxy hxz hyz]
    exact dec_sum _ _ _ (hc v x hx y hy hxy) (hc v x hx z hz hxz) (hc v y hy z hz hyz)
