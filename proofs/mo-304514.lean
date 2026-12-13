import OMAStatements.S_mo_304514
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_304514.main := by
  intro I J _ _ _ q hq
  have p1 : ∀ v : I → ℂ, OMA.S_mo_304514.invariantCartan q v → ∀ i : I,
      OMA.S_mo_304514.orbitCartan q v (q i) = (∑ k : I, if q k = q i then (1 : ℂ) else 0) * v i := by
    intro v hv i
    unfold OMA.S_mo_304514.orbitCartan
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs with h
    · rw [one_mul, hv k i h]
    · rw [zero_mul]
  have hc : ∀ j : J, (∑ k : I, if q k = j then (1 : ℂ) else 0) ≠ 0 := by
    intro j
    rw [Finset.sum_boole]
    obtain ⟨i, hi⟩ := hq j
    exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨i, by simp [hi]⟩)
  have hev : ∀ (b : J → ℂ) (v : I → ℂ), OMA.S_mo_304514.evalWeight b (OMA.S_mo_304514.orbitCartan q v) =
      OMA.S_mo_304514.evalWeight (b ∘ q) v := by
    intro b v
    unfold OMA.S_mo_304514.evalWeight OMA.S_mo_304514.orbitCartan
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp
  refine ⟨p1, ?_, ?_, ?_, ?_⟩
  · intro w
    refine ⟨fun i => w (q i) / (∑ k : I, if q k = q i then (1 : ℂ) else 0), ⟨?_, ?_⟩, ?_⟩
    · intro i k h; simp only [h]
    · funext j
      obtain ⟨i, rfl⟩ := hq j
      rw [p1 _ (fun i k h => by simp only [h]) i]
      field_simp [hc (q i)]
    · rintro v ⟨hv, hw⟩
      funext i
      rw [← hw, p1 v hv i]
      field_simp [hc (q i)]
  · intro b d
    refine ⟨b ∘ q, ⟨fun i k h => by simp [h], fun v _ t => by rw [hev]⟩, ?_⟩
    rintro a ⟨ha, hprop⟩
    funext i
    let v : I → ℂ := fun k => if q k = q i then 1 else 0
    have hvinv : OMA.S_mo_304514.invariantCartan q v := by
      intro k l h; simp only [v, h]
    have h1 := hprop v hvinv 0
    rw [hev] at h1
    simp only [mul_zero, add_zero] at h1
    have e1 : OMA.S_mo_304514.evalWeight a v = (∑ k : I, if q k = q i then (1 : ℂ) else 0) * a i := by
      unfold OMA.S_mo_304514.evalWeight
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      simp only [v]
      split_ifs with h
      · rw [ha k i h]; ring
      · ring
    have e2 : OMA.S_mo_304514.evalWeight (b ∘ q) v = (∑ k : I, if q k = q i then (1 : ℂ) else 0) * b (q i) := by
      unfold OMA.S_mo_304514.evalWeight
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      simp only [v, Function.comp]
      split_ifs with h
      · rw [h]; ring
      · ring
    rw [e1, e2] at h1
    exact mul_left_cancel₀ (hc (q i)) h1
  · intro b
    constructor
    · intro h j
      obtain ⟨i, rfl⟩ := hq j
      exact h i
    · intro h i
      exact h (q i)
  · intro a ha
    constructor
    · intro hinv
      refine ⟨a ∘ Function.surjInv hq, ⟨fun j => ha _, ?_⟩, ?_⟩
      · funext i
        simp only [Function.comp]
        exact (hinv _ _ (Function.surjInv_eq hq (q i))).symm
      · rintro b' ⟨-, hb'⟩
        funext j
        simp only [Function.comp, hb', Function.surjInv_eq hq j]
    · rintro ⟨b, ⟨-, hb⟩, -⟩ i k h
      rw [hb]; simp [Function.comp, h]
