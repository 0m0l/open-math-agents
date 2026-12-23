import OMAReductions.R_Erdos104_erdos_104_R2

-- Reduction Erdos104.erdos_104.R2.H3.R3 of Erdos104.erdos_104.R2.H3
-- Credit: @steves83, with OpenAI Codex.
-- Each system has two layers. The six cells are (i,i) and (i,i+1) modulo 3.
-- Each cell has three distinct mixed circles. Role zero shares its witness across layers.
-- A pair of different systems shares at most two of its six designated witnesses.
-- The written extraction uses Oliver Janzer's conflict-free even-cycle theorem.

namespace OMA.R_Erdos104_erdos_104_R2_H3_R3

open EuclideanGeometry
open scoped Classical

def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ P C : Finset ℝ²,
    N ≤ P.card → (∀ a ∈ P, ∀ b ∈ P, a ≠ b → (C.filter (fun c => dist a c = 1 ∧ dist b c = 1)).card ≤ 2) →
    (∀ c ∈ C, 3 ≤ (P.filter (fun p => dist p c = 1)).card) →
    (∀ p ∈ P, η * (P.card : ℝ) ≤ (C.filter (fun c => dist p c = 1)).card) →
    η * (P.card : ℝ)^2 < C.card → ∃ k : ℕ, δ * (P.card : ℝ)^2 < k ∧
      let L := Fin k × Fin 2
      let E := Fin 3 × Fin 2
      let col (e : E) := if e.2 = 0 then e.1 else e.1 + 1
      let on3 (c : ↥C) (a b w : ↥P) := ∀ x ∈ [a,b,w], dist (x : ℝ²) (c : ℝ²) = 1
      ∃ (pin : Fin 2 → ↥P) (r : L → Fin 2 → Fin 3 → Fin 2 → ↥P)
        (side : L → Fin 2 → Fin 3 → ↥P) (w : L → E → Fin 3 → ↥P)
        (base : L → Fin 2 → Fin 3 → Fin 2 → ↥C) (mix : L × E × Fin 3 → ↥C),
        Function.Injective pin ∧
        (∀ u : Fin k, Function.Injective (fun v : Fin 2 × Fin 2 × Fin 3 × Fin 2 =>
          r (u,v.1) v.2.1 v.2.2.1 v.2.2.2)) ∧
        (∀ l g i, on3 (base l g i 0) (pin g) (r l g i 0) (r l g i 1) ∧
          on3 (base l g i 1) (pin (g+1)) (r l g i 1) (side l g i)) ∧
        (∀ u : Fin k, Function.Injective (fun v : Fin 2 × Fin 2 × Fin 3 × Fin 2 =>
          base (u,v.1) v.2.1 v.2.2.1 v.2.2.2)) ∧
        (∀ u l g i m h j t, side (u,l) g i ≠ r (u,m) h j t) ∧
        (∀ l e, let a := r l 0 e.1; let b := r l 1 (col e)
          [pin 0,pin 1,a 0,a 1,b 0,b 1,side l 0 e.1,side l 1 (col e),
            w l e 0,w l e 1,w l e 2].Nodup ∧
          ∀ q, on3 (mix (l,e,q)) (a (if q = 2 then 1 else 0))
            (b (if q = 1 then 1 else 0)) (w l e q)) ∧
        (∀ u e, w (u,0) e 0 = w (u,1) e 0) ∧
        (∀ u l m e f q z, e ≠ f → w (u,l) e q ≠ w (u,m) f z) ∧
        (∀ u l e q m g i, w (u,l) e q ≠ side (u,m) g i ∧
          ∀ h, w (u,l) e q ≠ r (u,m) g i h ∧ mix ((u,l),e,q) ≠ base (u,m) g i h) ∧
        (∀ u v : Fin k, u ≠ v → ∀ f : Fin 3 → E, Function.Injective f →
          ¬ ∀ i, ∃ e, w (u,0) (f i) 0 = w (v,0) e 0) ∧
        Function.Injective mix

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ (P C : Finset ℝ²) (k : ℕ), N ≤ P.card →
    (let L := Fin k × Fin 2
     let E := Fin 3 × Fin 2
     let col (e : E) := if e.2 = 0 then e.1 else e.1 + 1
     let on3 (c : ↥C) (a b w : ↥P) := ∀ x ∈ [a,b,w], dist (x : ℝ²) (c : ℝ²) = 1
     ∃ (pin : Fin 2 → ↥P) (r : L → Fin 2 → Fin 3 → Fin 2 → ↥P)
       (side : L → Fin 2 → Fin 3 → ↥P) (w : L → E → Fin 3 → ↥P)
       (base : L → Fin 2 → Fin 3 → Fin 2 → ↥C) (mix : L × E × Fin 3 → ↥C),
       Function.Injective pin ∧
       (∀ u : Fin k, Function.Injective (fun v : Fin 2 × Fin 2 × Fin 3 × Fin 2 =>
         r (u,v.1) v.2.1 v.2.2.1 v.2.2.2)) ∧
       (∀ l g i, on3 (base l g i 0) (pin g) (r l g i 0) (r l g i 1) ∧
         on3 (base l g i 1) (pin (g+1)) (r l g i 1) (side l g i)) ∧
       (∀ u : Fin k, Function.Injective (fun v : Fin 2 × Fin 2 × Fin 3 × Fin 2 =>
         base (u,v.1) v.2.1 v.2.2.1 v.2.2.2)) ∧
       (∀ u l g i m h j t, side (u,l) g i ≠ r (u,m) h j t) ∧
       (∀ l e, let a := r l 0 e.1; let b := r l 1 (col e)
         [pin 0,pin 1,a 0,a 1,b 0,b 1,side l 0 e.1,side l 1 (col e),
           w l e 0,w l e 1,w l e 2].Nodup ∧
         ∀ q, on3 (mix (l,e,q)) (a (if q = 2 then 1 else 0))
           (b (if q = 1 then 1 else 0)) (w l e q)) ∧
       (∀ u e, w (u,0) e 0 = w (u,1) e 0) ∧
       (∀ u l m e f q z, e ≠ f → w (u,l) e q ≠ w (u,m) f z) ∧
       (∀ u l e q m g i, w (u,l) e q ≠ side (u,m) g i ∧
         ∀ h, w (u,l) e q ≠ r (u,m) g i h ∧ mix ((u,l),e,q) ≠ base (u,m) g i h) ∧
       (∀ u v : Fin k, u ≠ v → ∀ f : Fin 3 → E, Function.Injective f →
         ¬ ∀ i, ∃ e, w (u,0) (f i) 0 = w (v,0) e 0) ∧
       Function.Injective mix) →
    (k : ℝ) ≤ δ * (P.card : ℝ)^2

theorem main : H1 → H2 → OMA.R_Erdos104_erdos_104_R2.H3 := by
  intro extract bound η hη
  obtain ⟨δ, hδ, A, hA⟩ := extract η hη
  obtain ⟨B, hB⟩ := bound δ hδ
  refine ⟨max A B, ?_⟩
  intro P C hN hPair hRich hDegree
  by_contra! hDense
  obtain ⟨k, hLarge, hPack⟩ := hA P C ((le_max_left A B).trans hN) hPair hRich hDegree hDense
  exact (not_lt_of_ge (hB P C k ((le_max_right A B).trans hN) hPack)) hLarge

end OMA.R_Erdos104_erdos_104_R2_H3_R3
