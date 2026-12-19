import FormalConjectures.ErdosProblems.«559»

/- A 3-regular graph is called cubic. Ramseyness passes to every subgraph of
the target. This reduction uses that fact to restrict the sparse host problem
to cubic targets, absorbing an eightfold increase in vertices in the exponent. -/

namespace OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R3

open SimpleGraph Filter
open scoped Classical

/-- Sparse two-colour Ramsey hosts for cubic targets. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop,
    ∀ (V : Type) [Fintype V] (H : SimpleGraph V), Fintype.card V = k →
      H.IsRegularOfDegree 3 →
      ∃ (m : ℕ) (F : SimpleGraph (Fin m)),
        (F.edgeSet.ncard : ℝ) ≤ (k : ℝ) ^ (3 / 2 + δ : ℝ) ∧
        ∀ R : SimpleGraph (Fin m), R ≤ F → H.IsContained R ∨ H.IsContained (F \ R)

/-- The cubic completion obtained by taking eight copies of the vertex set. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.maxDegree ≤ 3 →
    ∃ H : SimpleGraph (Bool × Bool × Bool × Fin n),
      H.IsRegularOfDegree 3 ∧ G.IsContained H

theorem sizeRamsey_le_of_host {V W : Type*} [Fintype V] {G : SimpleGraph V}
    {H : SimpleGraph W} {k : ℕ} {F : SimpleGraph (Fin k)} (hGH : G.IsContained H)
    (hF : ∀ R : SimpleGraph (Fin k), R ≤ F →
      H.IsContained R ∨ H.IsContained (F \ R)) :
    sizeRamsey G G ≤ F.edgeSet.ncard := by
  unfold SimpleGraph.sizeRamsey
  exact Nat.sInf_le ⟨k, F, rfl, fun R hr => (hF R hr).imp hGH.trans hGH.trans⟩

theorem absorb_eight (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((8 : ℝ) * n) ^ (3 / 2 + ε / 2 : ℝ) ≤ (n : ℝ) ^ (3 / 2 + ε : ℝ) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < ε / 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop ((8 : ℝ) ^ (3 / 2 + ε / 2 : ℝ)),
    eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_succ_le hn1
  rw [Real.mul_rpow (by norm_num) hnpos.le]
  calc
    _ ≤ (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (3 / 2 + ε / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hnpos.le _)
    _ = _ := by rw [← Real.rpow_add hnpos]; congr 1; ring

theorem main : H1 → H2 → type_of% @Erdos559.erdos_559.variants.draganic_petrova := by
  intro hosts complete ε hε
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hosts (ε / 2) (by linarith))
  filter_upwards [Filter.eventually_ge_atTop K, absorb_eight ε hε] with n hn hpow
  intro G hG
  obtain ⟨C, hC, hGC⟩ := complete n G hG
  have hcard : Fintype.card (Bool × Bool × Bool × Fin n) = 8 * n := by
    simp [Fintype.card_prod]
    omega
  obtain ⟨m, F, he, hF⟩ := hK (8 * n) (by omega) _ C hcard hC
  have hsmall := sizeRamsey_le_of_host hGC hF
  have hreal : (sizeRamsey G G : ℝ) ≤ F.edgeSet.ncard := by exact_mod_cast hsmall
  exact hreal.trans ((by simpa only [Nat.cast_mul, Nat.cast_ofNat] using he :
    (F.edgeSet.ncard : ℝ) ≤ (8 * (n : ℝ)) ^ (3 / 2 + ε / 2 : ℝ)).trans hpow)

end OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R3
