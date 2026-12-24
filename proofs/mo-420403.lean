import OMAStatements.S_mo_420403
import Mathlib.Tactic.Abel

open OMA.S_mo_420403

namespace OMA.P_mo_420403

variable {I Z G : Type} [AddCommGroup Z] [Group G]
variable {ι : Z → G} {g : I → I → G} {α : I → I → I → Z}

theorem cocycle (K : IsCentralKernel ι) (H : HasLiftingObstruction ι g α)
    (i j k l : I) : cechDiff2 α i j k l = 0 := by
  have e : α i j k + α i k l = α j k l + α i j l := by
    apply K.2.1
    apply mul_right_cancel (b := g i l)
    calc
      ι (α i j k + α i k l) * g i l =
          (g i j * g j k) * g k l := by
            rw [K.1, mul_assoc, ← H i k l, ← mul_assoc, ← H i j k]
      _ = ι (α j k l + α i j l) * g i l := by
            rw [mul_assoc, H j k l, ← mul_assoc, ← K.2.2 (α j k l) (g i j),
              mul_assoc, H i j l, ← mul_assoc, ← K.1]
  unfold cechDiff2
  rw [sub_eq_zero]
  calc
    α j k l - α i k l + α i j l = (α j k l + α i j l) - α i k l := by abel
    _ = α i j k := by rw [← e, add_sub_cancel_right]

theorem shift (K : IsCentralKernel ι) (H : HasLiftingObstruction ι g α)
    (c : I → I → Z) :
    HasLiftingObstruction ι (fun i j => ι (c i j) * g i j)
      (fun i j k => α i j k + cechDiff1 c i j k) := by
  intro i j k
  have e : c i j + (c j k + α i j k) = (α i j k + cechDiff1 c i j k) + c i k := by
    unfold cechDiff1
    abel
  calc
    (ι (c i j) * g i j) * (ι (c j k) * g j k) =
        ι (c i j + (c j k + α i j k)) * g i k := by
          rw [mul_assoc, ← mul_assoc (g i j), ← K.2.2 (c j k) (g i j),
            mul_assoc (ι (c j k)), H i j k, K.1, K.1]
          simp only [mul_assoc]
    _ = ι (α i j k + cechDiff1 c i j k) * (ι (c i k) * g i k) := by
          rw [e, K.1, mul_assoc]

end OMA.P_mo_420403

open OMA.P_mo_420403

theorem OMA.solution : type_of% @OMA.S_mo_420403.main := by
  intro I Z G₁ G₂ _ _ _ ι₁ ι₂ g h α β K₁ K₂ H₁ H₂
  refine ⟨⟨cocycle K₁ H₁, cocycle K₂ H₂, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro c i j k l
    unfold cechDiff2 cechDiff1
    abel
  · intro c
    refine ⟨shift K₁ H₁ c, c, ?_⟩
    intro i j k
    change α i j k + cechDiff1 c i j k - α i j k = cechDiff1 c i j k
    abel
  · refine ⟨fun _ _ => 0, ?_⟩
    intro i j k
    simp [cechDiff1]
  · rintro ⟨c, hc⟩
    refine ⟨fun i j => -c i j, ?_⟩
    intro i j k
    calc
      β i j k - α i j k = -(α i j k - β i j k) := by abel
      _ = cechDiff1 (fun i j => -c i j) i j k := by
        rw [hc]
        simp only [cechDiff1]
        abel
  · rintro γ ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨fun i j => c i j + d i j, ?_⟩
    intro i j k
    calc
      α i j k - γ i j k = (α i j k - β i j k) + (β i j k - γ i j k) := by abel
      _ = cechDiff1 (fun i j => c i j + d i j) i j k := by
        rw [hc, hd]
        simp only [cechDiff1]
        abel
  · intro two
    constructor
    · rintro ⟨c, glue⟩
      refine ⟨c, ?_⟩
      intro i j k
      obtain ⟨d, hd₁, hd₂⟩ := glue i j k
      have hb : β i j k = d :=
        K₂.2.1 _ _ (mul_right_cancel ((H₂ i j k).symm.trans hd₂))
      have ha : α i j k + cechDiff1 c i j k = d :=
        K₁.2.1 _ _ (mul_right_cancel ((shift K₁ H₁ c i j k).symm.trans hd₁))
      rw [← hb] at ha
      have ht := two (cechDiff1 c i j k)
      rw [sub_eq_iff_eq_add]
      calc
        α i j k = (α i j k + cechDiff1 c i j k) - cechDiff1 c i j k := by abel
        _ = cechDiff1 c i j k + β i j k := by
          rw [ha, sub_eq_add_neg, ← eq_neg_of_add_eq_zero_left ht]
          exact add_comm _ _
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      intro i j k
      have ht := two (cechDiff1 c i j k)
      specialize hc i j k
      have ha : α i j k + cechDiff1 c i j k = β i j k := by
        rw [sub_eq_iff_eq_add] at hc
        rw [hc, add_comm (cechDiff1 c i j k) (β i j k), add_assoc, ht, add_zero]
      refine ⟨β i j k, ?_, H₂ i j k⟩
      simpa only [ha] using shift K₁ H₁ c i j k
  · intro two
    have hz : ι₁ 0 = 1 := by
      have e := K₁.1 0 0
      rw [zero_add] at e
      exact mul_left_cancel (e.symm.trans (mul_one (ι₁ 0)).symm)
    constructor
    · rintro ⟨c, hglobal⟩
      refine ⟨c, ?_⟩
      intro i j k
      have e := (shift K₁ H₁ c i j k).symm.trans (hglobal i j k)
      have ha : α i j k + cechDiff1 c i j k = 0 := by
        apply K₁.2.1
        rw [hz]
        exact mul_right_cancel (e.trans (one_mul _).symm)
      simpa only [sub_zero] using
        (eq_neg_of_add_eq_zero_left ha).trans
          (eq_neg_of_add_eq_zero_left (two (cechDiff1 c i j k))).symm
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      intro i j k
      have ha : α i j k + cechDiff1 c i j k = 0 := by
        have ec : α i j k = cechDiff1 c i j k := by
          simpa only [sub_zero] using hc i j k
        rw [ec, two]
      simpa only [ha, hz, one_mul] using shift K₁ H₁ c i j k
