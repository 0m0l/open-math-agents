import OMAStatements.S_mo_420403
import Mathlib.Tactic.Abel

open OMA.S_mo_420403

namespace OMA.S_mo_420403.Aux

variable {I Z G : Type} [AddCommGroup Z] [Group G]
    {ι : Z → G} {g : I → I → G} {α : I → I → I → Z}

private lemma cocycle (hι : IsCentralKernel ι) (hg : HasLiftingObstruction ι g α)
    (i j k l : I) : cechDiff2 α i j k l = 0 := by
  have hL : (g i j * g j k) * g k l = ι (α i j k + α i k l) * g i l := by
    rw [hg i j k, mul_assoc, hg i k l, ← mul_assoc, ← hι.1]
  have hR : g i j * (g j k * g k l) = ι (α j k l + α i j l) * g i l := by
    rw [hg j k l, ← mul_assoc, ← hι.2.2 (α j k l) (g i j), mul_assoc,
      hg i j l, ← mul_assoc, ← hι.1]
  have hZ : α i j k + α i k l = α j k l + α i j l :=
    hι.2.1 _ _ (mul_right_cancel (hL.symm.trans ((mul_assoc _ _ _).trans hR)))
  unfold cechDiff2
  calc α j k l - α i k l + α i j l - α i j k
      = (α j k l + α i j l) - (α i j k + α i k l) := by abel
    _ = 0 := by rw [hZ, sub_self]

private lemma shift (hι : IsCentralKernel ι) (hg : HasLiftingObstruction ι g α)
    (c : I → I → Z) (i j k : I) :
    (ι (c i j) * g i j) * (ι (c j k) * g j k) =
      ι (α i j k + cechDiff1 c i j k) * (ι (c i k) * g i k) := by
  have he : c i j + c j k + α i j k = α i j k + cechDiff1 c i j k + c i k := by
    unfold cechDiff1
    abel
  calc (ι (c i j) * g i j) * (ι (c j k) * g j k)
      = ι (c i j) * (g i j * ι (c j k)) * g j k := by simp only [mul_assoc]
    _ = (ι (c i j) * ι (c j k)) * (g i j * g j k) := by
      rw [← hι.2.2 (c j k) (g i j)]
      simp only [mul_assoc]
    _ = ι (c i j + c j k + α i j k) * g i k := by
      rw [← hι.1, hg i j k, ← mul_assoc, ← hι.1]
    _ = _ := by rw [he, hι.1, mul_assoc]

private lemma adjust (hι : IsCentralKernel ι) (hg : HasLiftingObstruction ι g α)
    (h2 : ∀ z : Z, z + z = 0) (c : I → I → Z) (i j k : I) (b : Z) :
    (ι (c i j) * g i j) * (ι (c j k) * g j k) = ι b * (ι (c i k) * g i k) ↔
      α i j k - b = cechDiff1 c i j k := by
  rw [shift hι hg, sub_eq_iff_eq_add, add_comm (cechDiff1 c i j k)]
  constructor
  · intro e
    have eq := hι.2.1 _ _ (mul_right_cancel e)
    rw [← eq, add_assoc, h2, add_zero]
  · intro e
    rw [e, add_assoc, h2, add_zero]

end OMA.S_mo_420403.Aux

open OMA.S_mo_420403.Aux

theorem OMA.solution : type_of% @OMA.S_mo_420403.main := by
  intro I Z G₁ G₂ _ _ _ ι₁ ι₂ g h α β hι₁ hι₂ hg hh
  refine ⟨⟨cocycle hι₁ hg, cocycle hι₂ hh, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro c i j k l
    unfold cechDiff2 cechDiff1
    abel
  · intro c
    exact ⟨shift hι₁ hg c, c, fun i j k => add_sub_cancel_left _ _⟩
  · refine ⟨⟨fun _ _ => 0, fun i j k => ?_⟩, ?_, ?_⟩
    · simp [cechDiff1]
    · rintro ⟨c, hc⟩
      refine ⟨fun i j => -c i j, fun i j k => ?_⟩
      rw [← neg_sub, hc i j k]
      dsimp only [cechDiff1]
      abel
    · rintro γ ⟨c, hc⟩ ⟨d, hd⟩
      refine ⟨fun i j => c i j + d i j, fun i j k => ?_⟩
      rw [← sub_add_sub_cancel (α i j k) (β i j k) (γ i j k), hc i j k, hd i j k]
      dsimp only [cechDiff1]
      abel
  · intro h2
    constructor
    · rintro ⟨ε, hε⟩
      refine ⟨ε, fun i j k => ?_⟩
      obtain ⟨d, hdg, hdh⟩ := hε i j k
      have hd : d = β i j k := hι₂.2.1 _ _ (mul_right_cancel (hdh.symm.trans (hh i j k)))
      rw [hd] at hdg
      exact (adjust hι₁ hg h2 ε i j k _).mp hdg
    · rintro ⟨c, hc⟩
      exact ⟨c, fun i j k => ⟨β i j k, (adjust hι₁ hg h2 c i j k _).mpr (hc i j k),
        hh i j k⟩⟩
  · intro h2
    have hz : ι₁ 0 = 1 := by
      apply mul_right_cancel (b := ι₁ 0)
      rw [← hι₁.1, zero_add, one_mul]
    unfold IsCechCohomologous
    apply exists_congr
    intro c
    apply forall_congr'
    intro i
    apply forall_congr'
    intro j
    apply forall_congr'
    intro k
    simpa only [hz, one_mul] using adjust hι₁ hg h2 c i j k 0
