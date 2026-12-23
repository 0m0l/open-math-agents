import OMAStatements.S_mo_186186

-- One group identity a, simp/simpa closing each step, and ExistsUnique.unique for p b = z.
theorem OMA.solution : type_of% @OMA.S_mo_186186.main := by
  intro X _ G Z p n F r l I U c P z
  have a {V} (a b c d : G.S V) : b⁻¹ * a = d * c⁻¹ ↔ a*c = b*d := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]
  refine ⟨?_, fun f h s => ⟨?_, fun ⟨k, hk, e⟩ => ?_⟩⟩
  · rintro ⟨g, rfl⟩
    choose f h k hk e using fun i => P i (G.res le_top g)
    exact ⟨f, fun i => ⟨h i, by simpa [n, e i] using hk i⟩⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨fun i => (f i)⁻¹ * G.res le_top g, fun i => ⟨by simp [(h i).2, n], fun t => (F _).mul_mem ((F _).inv_mem (h i).1) (r le_top (hg t))⟩, fun i j => by simp [a, ← G.res_mul, G.comp]⟩
  · obtain ⟨b, hb, -⟩ := G.glue U (fun _ => le_top) c (fun i => f i * k i) fun i j => by simpa [G.res_mul, a] using e i j
    exact ⟨b, fun t => l U _ c b fun i => hb i ▸ (F _).mul_mem (h i).1 ((hk i).2 t), (Z.glue U (fun _ => le_top) c _ fun i j => by simp [Z.comp]).unique (fun i => by simpa [n, hb, (h i).2] using (hk i).1) fun _ => rfl⟩
