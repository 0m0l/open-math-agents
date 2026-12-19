import OMAStatements.S_mo_294974
open OMA.S_mo_294974

-- uniqueness gives l⁻¹ w in P, so cell P w = P * cell B l * P (pointwise), open by IsOpen.mul_left and mul_right.
open Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_294974.main := by
  intro G _ _ _ _ B P N _ _ _ _ _ l v w hB hT hk hv ho h1 h2 h3 h4 u
  have ht : ((l⁻¹ * w : N) : G) ∈ P := by simpa [mul_assoc] using P.mul_mem hv (hk ((l*v)⁻¹ * w) (by simp [← u (l*v) (fun a ha => by obtain ⟨b,hb,e⟩ := h3 a ha; simpa [e] using h1 b (hT hb)) fun a ha => by simpa using h2 _ (h4 a ha)]))
  rw [show cell P w = P * cell B l * P from Set.ext fun x => ⟨fun ⟨p, q, e⟩ => ⟨_, ⟨p, p.2, l, ⟨1, 1, by simp⟩, rfl⟩, _, P.mul_mem ht q.2, by simp [e, mul_assoc]⟩, fun ⟨_, ⟨p, hp, _, ⟨b, c, e⟩, f⟩, q, hq, g⟩ => ⟨⟨p, hp⟩ * ⟨b, hB b.2⟩, ⟨_, P.inv_mem ht⟩ * ⟨c, hB c.2⟩ * ⟨q, hq⟩, by simp [← g, ← f, e, mul_assoc]⟩⟩]
  exact ho.mul_left.mul_right
