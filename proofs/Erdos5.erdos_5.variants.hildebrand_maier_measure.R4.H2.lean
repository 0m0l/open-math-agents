import OMAReductions.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R4

-- Step Erdos5.erdos_5.variants.hildebrand_maier_measure.R4.H2: four-point left-greedy packing.

open Filter MeasureTheory Real Set

namespace OMA.Erdos5R4H2

lemma selectPoint {T ε : ℝ} {S A : Set ℝ} (he : 0 < ε)
    (ha : A ⊆ Icc 0 T) (hp : 0 < volume.real A) :
    ∃ x ∈ A, ∃ B ⊆ A, (∀ y ∈ B, x < y ∧ y-x ∉ S) ∧
      volume.real A - ε - volume.real (S ∩ Icc 0 T) ≤ volume.real B := by
  have hn : A.Nonempty := by
    by_contra! h
    simp [h] at hp
  have hb : BddBelow A := ⟨0, fun y hy => (ha hy).1⟩
  obtain ⟨x,hx,hsmall⟩ := exists_lt_of_csInf_lt hn (show sInf A < sInf A + ε by linarith)
  let I := Icc (sInf A) x
  let D := (fun y : ℝ => y + -x) ⁻¹' (S ∩ Icc 0 T)
  let B := (A \ I) \ D
  have hμ : volume D = volume (S ∩ Icc 0 T) := measure_preimage_add_right _ _ _
  have hD : volume D ≠ ⊤ := hμ ▸ measure_ne_top_of_subset inter_subset_right
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hI : volume I ≠ ⊤ := by dsimp [I]; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hi : volume.real I ≤ ε := by
    rw [Real.volume_real_Icc_of_le (csInf_le hb hx)]
    linarith
  refine ⟨x,hx,B,fun _ hy => hy.1.1,?_,?_⟩
  · intro y hy
    obtain ⟨⟨hya,hyi⟩,hyd⟩ := hy
    have hxy : x < y := lt_of_not_ge fun h => hyi ⟨csInf_le hb hya,h⟩
    refine ⟨hxy,fun hs => hyd ?_⟩
    change y + -x ∈ S ∩ Icc 0 T
    rw [← sub_eq_add_neg]
    exact ⟨hs,sub_nonneg.mpr hxy.le,by linarith [(ha hx).1,(ha hya).2]⟩
  · have h₁ := le_measureReal_sdiff (s₁ := A) hI
    have h₂ := le_measureReal_sdiff (s₁ := A \ I) hD
    have hr : volume.real D = volume.real (S ∩ Icc 0 T) := congrArg ENNReal.toReal hμ
    dsimp [B]
    linarith

lemma pack {S : Set ℝ} {T ε : ℝ} (he : 0 < ε) (n : ℕ) {A : Set ℝ}
    (ha : A ⊆ Icc 0 T)
    (hp : n * (ε + volume.real (S ∩ Icc 0 T)) < volume.real A) :
    ∃ β : Fin (n+1) → ℝ, (∀ i, β i ∈ A) ∧
      ∀ i j, i < j → β i < β j ∧ β j - β i ∉ S := by
  induction n generalizing A with
  | zero =>
    obtain ⟨x,hx⟩ : A.Nonempty := by
      by_contra! h
      simp [h] at hp
    exact ⟨fun _ => x,fun _ => hx,fun i j hij => by omega⟩
  | succ n ih =>
    have hμ := measureReal_nonneg (μ := volume) (s := S ∩ Icc 0 T)
    have hpos : 0 < volume.real A := (mul_nonneg (Nat.cast_nonneg _) (by linarith)).trans_lt hp
    obtain ⟨x,hx,B,hBA,avoid,hB⟩ := selectPoint (S := S) he ha hpos
    obtain ⟨β,hβ,havoid⟩ := ih (hBA.trans ha) (by push_cast at hp; nlinarith)
    refine ⟨Fin.cons x β,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun t => ?_) i
      · exact hx
      · exact hBA (hβ t)
    · intro i j
      refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
      · intro h; exact (lt_irrefl _ h).elim
      · intro _; exact avoid _ (hβ b)
      · intro h; exact (Fin.not_lt_zero _ h).elim
      · intro h; exact havoid a b (Fin.succ_lt_succ_iff.mp h)

end OMA.Erdos5R4H2

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R4.H2 := by
  intro S T hT h3
  set v := volume.real (S ∩ Icc 0 T) with hv
  have hvol : volume.real (Icc 0 T) = T := by rw [Real.volume_real_Icc_of_le hT.le, sub_zero]
  have he : 0 < (T - 3 * v) / 6 := by linarith
  obtain ⟨β, hβ, avoid⟩ := OMA.Erdos5R4H2.pack (S := S) he 3
    (Set.Subset.rfl : Icc 0 T ⊆ Icc 0 T) (by rw [hvol]; push_cast; linarith)
  exact ⟨β, hβ, fun i j h => (avoid i j h).1, fun i j h => (avoid i j h).2⟩
