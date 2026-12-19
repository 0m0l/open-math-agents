import OMAStatements.S_mo_324388

open OMA.S_mo_324388

namespace OMA.P_mo_324388

lemma bij_four (f : Point ℝ → Point ℝ)
    (hm : Set.MapsTo f sphere sphere)
    (hf : ∀ p, f (f (f (f p))) = p) : Set.BijOn f sphere sphere := by
  refine ⟨hm, ?_, ?_⟩
  · intro a ha b hb h
    have hh := congrArg (fun p => f (f (f p))) h
    change f (f (f (f a))) = f (f (f (f b))) at hh
    simpa only [hf] using hh
  · intro b hb
    exact ⟨f (f (f b)), hm (hm (hm hb)), hf b⟩

lemma period_mul (f : Point ℝ → Point ℝ) (p : Point ℝ) (n m : ℕ)
    (hp : (f^[n]) p = p) : (f^[n*m]) p = p := by
  rw [Function.iterate_mul]
  exact Function.iterate_fixed hp m

lemma period15 (p : Point ℝ) (h : (step^[15]) p = p) :
    (step^[105]) p = p := period_mul step p 15 7 h

lemma period7 (p : Point ℝ) (h : (step^[7]) p = p) :
    (step^[105]) p = p := period_mul step p 7 15 h

lemma period3 (p : Point ℝ) (h : (step^[3]) p = p) :
    (step^[15]) p = p := period_mul step p 3 5 h

set_option maxHeartbeats 4000000 in
lemma periods (x y z : ℝ) :
    (step^[105]) (x,y,z) = (x,y,z) ∧
    (x ≠ 0 → y ≠ 0 → z ≠ 0 → (step^[15]) (x,y,z) = (x,y,z)) := by
  rcases lt_trichotomy x 0 with hx | hx | hx <;>
    rcases lt_trichotomy y 0 with hy | hy | hy <;>
    rcases lt_trichotomy z 0 with hz | hz | hz
  ·
    have hxp : ¬ 0 < x := by linarith
    have hxn : 0 < -x := by linarith
    have hyp : ¬ 0 < y := by linarith
    have hyn : 0 < -y := by linarith
    have hzp : ¬ 0 < z := by linarith
    have hzn : 0 < -z := by linarith
    have h : step (x,y,z) = (x,y,z) := by simp [step, turnX, turnZ, *]
    exact ⟨Function.iterate_fixed h 105, fun _ _ _ => Function.iterate_fixed h 15⟩
  ·
    have hxp : ¬ 0 < x := by linarith
    have hxn : 0 < -x := by linarith
    have hyp : ¬ 0 < y := by linarith
    have hyn : 0 < -y := by linarith
    have hzp : ¬ 0 < z := by linarith
    have hzn : ¬ 0 < -z := by linarith
    have h : step (x,y,z) = (x,y,z) := by simp [step, turnX, turnZ, *]
    exact ⟨Function.iterate_fixed h 105, fun _ _ _ => Function.iterate_fixed h 15⟩
  ·
    have hxp : ¬ 0 < x := by linarith
    have hxn : 0 < -x := by linarith
    have hyp : ¬ 0 < y := by linarith
    have hyn : 0 < -y := by linarith
    have hzp : 0 < z := by linarith
    have hzn : ¬ 0 < -z := by linarith
    have h : (step^[15]) (x,y,z) = (x,y,z) := by
      change step (step (step (step (step (step (step (step (step (step (step (step (step (step (step ((x,y,z)))))))))))))))) = (x,y,z)
      simp [step, turnX, turnZ, *]
    exact ⟨period15 _ h, fun _ _ _ => h⟩
  ·
    have hxp : ¬ 0 < x := by linarith
    have hxn : 0 < -x := by linarith
    have hyp : ¬ 0 < y := by linarith
    have hyn : ¬ 0 < -y := by linarith
    have hzp : ¬ 0 < z := by linarith
    have hzn : 0 < -z := by linarith
    have h : step (x,y,z) = (x,y,z) := by simp [step, turnX, turnZ, *]
    exact ⟨Function.iterate_fixed h 105, fun _ _ _ => Function.iterate_fixed h 15⟩
  ·
    have hxp : ¬ 0 < x := by linarith
    have hxn : 0 < -x := by linarith
    have hyp : ¬ 0 < y := by linarith
    have hyn : ¬ 0 < -y := by linarith
    have hzp : ¬ 0 < z := by linarith
    have hzn : ¬ 0 < -z := by linarith
    have h : step (x,y,z) = (x,y,z) := by simp [step, turnX, turnZ, *]
    exact ⟨Function.iterate_fixed h 105, fun _ _ _ => Function.iterate_fixed h 15⟩
  ·
    have hxp : ¬ 0 < x := by linarith
    have hxn : 0 < -x := by linarith
    have hyp : ¬ 0 < y := by linarith
    have hyn : ¬ 0 < -y := by linarith
    have hzp : 0 < z := by linarith
    have hzn : ¬ 0 < -z := by linarith
    have h : (step^[7]) (x,y,z) = (x,y,z) := by
      change step (step (step (step (step (step (step ((x,y,z)))))))) = (x,y,z)
      simp [step, turnX, turnZ, *]
    refine ⟨period7 _ h, ?_⟩
    intro a b c
    contradiction
  ·
    have hxp : ¬ 0 < x := by linarith
    have hxn : 0 < -x := by linarith
    have hyp : 0 < y := by linarith
    have hyn : ¬ 0 < -y := by linarith
    have hzp : ¬ 0 < z := by linarith
    have hzn : 0 < -z := by linarith
    have h : step (x,y,z) = (x,y,z) := by simp [step, turnX, turnZ, *]
    exact ⟨Function.iterate_fixed h 105, fun _ _ _ => Function.iterate_fixed h 15⟩
  ·
    have hxp : ¬ 0 < x := by linarith
    have hxn : 0 < -x := by linarith
    have hyp : 0 < y := by linarith
    have hyn : ¬ 0 < -y := by linarith
    have hzp : ¬ 0 < z := by linarith
    have hzn : ¬ 0 < -z := by linarith
    have h : step (x,y,z) = (x,y,z) := by simp [step, turnX, turnZ, *]
    exact ⟨Function.iterate_fixed h 105, fun _ _ _ => Function.iterate_fixed h 15⟩
  ·
    have hxp : ¬ 0 < x := by linarith
    have hxn : 0 < -x := by linarith
    have hyp : 0 < y := by linarith
    have hyn : ¬ 0 < -y := by linarith
    have hzp : 0 < z := by linarith
    have hzn : ¬ 0 < -z := by linarith
    have h : (step^[15]) (x,y,z) = (x,y,z) := by
      change step (step (step (step (step (step (step (step (step (step (step (step (step (step (step ((x,y,z)))))))))))))))) = (x,y,z)
      simp [step, turnX, turnZ, *]
    exact ⟨period15 _ h, fun _ _ _ => h⟩
  ·
    have hxp : ¬ 0 < x := by linarith
    have hxn : ¬ 0 < -x := by linarith
    have hyp : ¬ 0 < y := by linarith
    have hyn : 0 < -y := by linarith
    have hzp : ¬ 0 < z := by linarith
    have hzn : 0 < -z := by linarith
    have h : step (x,y,z) = (x,y,z) := by simp [step, turnX, turnZ, *]
    exact ⟨Function.iterate_fixed h 105, fun _ _ _ => Function.iterate_fixed h 15⟩
  ·
    have hxp : ¬ 0 < x := by linarith
    have hxn : ¬ 0 < -x := by linarith
    have hyp : ¬ 0 < y := by linarith
    have hyn : 0 < -y := by linarith
    have hzp : ¬ 0 < z := by linarith
    have hzn : ¬ 0 < -z := by linarith
    have h : step (x,y,z) = (x,y,z) := by simp [step, turnX, turnZ, *]
    exact ⟨Function.iterate_fixed h 105, fun _ _ _ => Function.iterate_fixed h 15⟩
  ·
    have hxp : ¬ 0 < x := by linarith
    have hxn : ¬ 0 < -x := by linarith
    have hyp : ¬ 0 < y := by linarith
    have hyn : 0 < -y := by linarith
    have hzp : 0 < z := by linarith
    have hzn : ¬ 0 < -z := by linarith
    have h : (step^[7]) (x,y,z) = (x,y,z) := by
      change step (step (step (step (step (step (step ((x,y,z)))))))) = (x,y,z)
      simp [step, turnX, turnZ, *]
    refine ⟨period7 _ h, ?_⟩
    intro a b c
    contradiction
  ·
    have hxp : ¬ 0 < x := by linarith
    have hxn : ¬ 0 < -x := by linarith
    have hyp : ¬ 0 < y := by linarith
    have hyn : ¬ 0 < -y := by linarith
    have hzp : ¬ 0 < z := by linarith
    have hzn : 0 < -z := by linarith
    have h : step (x,y,z) = (x,y,z) := by simp [step, turnX, turnZ, *]
    exact ⟨Function.iterate_fixed h 105, fun _ _ _ => Function.iterate_fixed h 15⟩
  ·
    have hxp : ¬ 0 < x := by linarith
    have hxn : ¬ 0 < -x := by linarith
    have hyp : ¬ 0 < y := by linarith
    have hyn : ¬ 0 < -y := by linarith
    have hzp : ¬ 0 < z := by linarith
    have hzn : ¬ 0 < -z := by linarith
    have h : step (x,y,z) = (x,y,z) := by simp [step, turnX, turnZ, *]
    exact ⟨Function.iterate_fixed h 105, fun _ _ _ => Function.iterate_fixed h 15⟩
  ·
    have hxp : ¬ 0 < x := by linarith
    have hxn : ¬ 0 < -x := by linarith
    have hyp : ¬ 0 < y := by linarith
    have hyn : ¬ 0 < -y := by linarith
    have hzp : 0 < z := by linarith
    have hzn : ¬ 0 < -z := by linarith
    have h : step (x,y,z) = (x,y,z) := by simp [step, turnX, turnZ, *]
    exact ⟨Function.iterate_fixed h 105, fun _ _ _ => Function.iterate_fixed h 15⟩
  ·
    have hxp : ¬ 0 < x := by linarith
    have hxn : ¬ 0 < -x := by linarith
    have hyp : 0 < y := by linarith
    have hyn : ¬ 0 < -y := by linarith
    have hzp : ¬ 0 < z := by linarith
    have hzn : 0 < -z := by linarith
    have h : step (x,y,z) = (x,y,z) := by simp [step, turnX, turnZ, *]
    exact ⟨Function.iterate_fixed h 105, fun _ _ _ => Function.iterate_fixed h 15⟩
  ·
    have hxp : ¬ 0 < x := by linarith
    have hxn : ¬ 0 < -x := by linarith
    have hyp : 0 < y := by linarith
    have hyn : ¬ 0 < -y := by linarith
    have hzp : ¬ 0 < z := by linarith
    have hzn : ¬ 0 < -z := by linarith
    have h : step (x,y,z) = (x,y,z) := by simp [step, turnX, turnZ, *]
    exact ⟨Function.iterate_fixed h 105, fun _ _ _ => Function.iterate_fixed h 15⟩
  ·
    have hxp : ¬ 0 < x := by linarith
    have hxn : ¬ 0 < -x := by linarith
    have hyp : 0 < y := by linarith
    have hyn : ¬ 0 < -y := by linarith
    have hzp : 0 < z := by linarith
    have hzn : ¬ 0 < -z := by linarith
    have h : (step^[7]) (x,y,z) = (x,y,z) := by
      change step (step (step (step (step (step (step ((x,y,z)))))))) = (x,y,z)
      simp [step, turnX, turnZ, *]
    refine ⟨period7 _ h, ?_⟩
    intro a b c
    contradiction
  ·
    have hxp : 0 < x := by linarith
    have hxn : ¬ 0 < -x := by linarith
    have hyp : ¬ 0 < y := by linarith
    have hyn : 0 < -y := by linarith
    have hzp : ¬ 0 < z := by linarith
    have hzn : 0 < -z := by linarith
    have h : (step^[15]) (x,y,z) = (x,y,z) := by
      change step (step (step (step (step (step (step (step (step (step (step (step (step (step (step ((x,y,z)))))))))))))))) = (x,y,z)
      simp [step, turnX, turnZ, *]
    exact ⟨period15 _ h, fun _ _ _ => h⟩
  ·
    have hxp : 0 < x := by linarith
    have hxn : ¬ 0 < -x := by linarith
    have hyp : ¬ 0 < y := by linarith
    have hyn : 0 < -y := by linarith
    have hzp : ¬ 0 < z := by linarith
    have hzn : ¬ 0 < -z := by linarith
    have h : (step^[7]) (x,y,z) = (x,y,z) := by
      change step (step (step (step (step (step (step ((x,y,z)))))))) = (x,y,z)
      simp [step, turnX, turnZ, *]
    refine ⟨period7 _ h, ?_⟩
    intro a b c
    contradiction
  ·
    have hxp : 0 < x := by linarith
    have hxn : ¬ 0 < -x := by linarith
    have hyp : ¬ 0 < y := by linarith
    have hyn : 0 < -y := by linarith
    have hzp : 0 < z := by linarith
    have hzn : ¬ 0 < -z := by linarith
    have h : (step^[15]) (x,y,z) = (x,y,z) := by
      change step (step (step (step (step (step (step (step (step (step (step (step (step (step (step ((x,y,z)))))))))))))))) = (x,y,z)
      simp [step, turnX, turnZ, *]
    exact ⟨period15 _ h, fun _ _ _ => h⟩
  ·
    have hxp : 0 < x := by linarith
    have hxn : ¬ 0 < -x := by linarith
    have hyp : ¬ 0 < y := by linarith
    have hyn : ¬ 0 < -y := by linarith
    have hzp : ¬ 0 < z := by linarith
    have hzn : 0 < -z := by linarith
    have h : (step^[7]) (x,y,z) = (x,y,z) := by
      change step (step (step (step (step (step (step ((x,y,z)))))))) = (x,y,z)
      simp [step, turnX, turnZ, *]
    refine ⟨period7 _ h, ?_⟩
    intro a b c
    contradiction
  ·
    have hxp : 0 < x := by linarith
    have hxn : ¬ 0 < -x := by linarith
    have hyp : ¬ 0 < y := by linarith
    have hyn : ¬ 0 < -y := by linarith
    have hzp : ¬ 0 < z := by linarith
    have hzn : ¬ 0 < -z := by linarith
    have h : step (x,y,z) = (x,y,z) := by simp [step, turnX, turnZ, *]
    exact ⟨Function.iterate_fixed h 105, fun _ _ _ => Function.iterate_fixed h 15⟩
  ·
    have hxp : 0 < x := by linarith
    have hxn : ¬ 0 < -x := by linarith
    have hyp : ¬ 0 < y := by linarith
    have hyn : ¬ 0 < -y := by linarith
    have hzp : 0 < z := by linarith
    have hzn : ¬ 0 < -z := by linarith
    have h : (step^[7]) (x,y,z) = (x,y,z) := by
      change step (step (step (step (step (step (step ((x,y,z)))))))) = (x,y,z)
      simp [step, turnX, turnZ, *]
    refine ⟨period7 _ h, ?_⟩
    intro a b c
    contradiction
  ·
    have hxp : 0 < x := by linarith
    have hxn : ¬ 0 < -x := by linarith
    have hyp : 0 < y := by linarith
    have hyn : ¬ 0 < -y := by linarith
    have hzp : ¬ 0 < z := by linarith
    have hzn : 0 < -z := by linarith
    have h : (step^[15]) (x,y,z) = (x,y,z) := by
      change step (step (step (step (step (step (step (step (step (step (step (step (step (step (step ((x,y,z)))))))))))))))) = (x,y,z)
      simp [step, turnX, turnZ, *]
    exact ⟨period15 _ h, fun _ _ _ => h⟩
  ·
    have hxp : 0 < x := by linarith
    have hxn : ¬ 0 < -x := by linarith
    have hyp : 0 < y := by linarith
    have hyn : ¬ 0 < -y := by linarith
    have hzp : ¬ 0 < z := by linarith
    have hzn : ¬ 0 < -z := by linarith
    have h : (step^[7]) (x,y,z) = (x,y,z) := by
      change step (step (step (step (step (step (step ((x,y,z)))))))) = (x,y,z)
      simp [step, turnX, turnZ, *]
    refine ⟨period7 _ h, ?_⟩
    intro a b c
    contradiction
  ·
    have hxp : 0 < x := by linarith
    have hxn : ¬ 0 < -x := by linarith
    have hyp : 0 < y := by linarith
    have hyn : ¬ 0 < -y := by linarith
    have hzp : 0 < z := by linarith
    have hzn : ¬ 0 < -z := by linarith
    have h : (step^[3]) (x,y,z) = (x,y,z) := by
      change step (step (step ((x,y,z)))) = (x,y,z)
      simp [step, turnX, turnZ, *]
    exact ⟨period15 _ (period3 _ h), fun _ _ _ => period3 _ h⟩

end OMA.P_mo_324388

open OMA.P_mo_324388

theorem OMA.solution : type_of% @OMA.S_mo_324388.main := by
  refine ⟨bij_four turnX ?_ ?_, bij_four turnZ ?_ ?_, ?_, ?_, ?_⟩
  · rintro ⟨x,y,z⟩ hp
    by_cases hx : 0 < x
    · simpa [sphere, turnX, hx, add_comm, add_left_comm, add_assoc] using hp
    · simpa [turnX, hx] using hp
  · rintro ⟨x,y,z⟩
    by_cases hx : 0 < x <;> simp [turnX, hx]
  · rintro ⟨x,y,z⟩ hp
    by_cases hz : 0 < z
    · simpa [sphere, turnZ, hz, add_comm, add_left_comm, add_assoc] using hp
    · simpa [turnZ, hz] using hp
  · rintro ⟨x,y,z⟩
    by_cases hz : 0 < z <;> simp [turnZ, hz]
  · rintro ⟨x,y,z⟩ hp hx hy hz he
    have hn : ¬ 0 < -y := by linarith
    have hh := congrArg Prod.fst he
    simp [turnX, turnZ, hx, hy, hz, hn] at hh
    linarith
  · rintro ⟨x,y,z⟩ hp
    exact (periods x y z).1
  · rintro ⟨x,y,z⟩ hp hx hy hz
    exact (periods x y z).2 hx hy hz
