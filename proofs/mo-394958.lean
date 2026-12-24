import OMAStatements.S_mo_394958

open OMA.S_mo_394958

namespace OMA.P_mo_394958

theorem key {X : Type*} [Group X] (Bg Bh Bgh k vg vh vgh ug uh ugh tg th tgh : X)
    (cBh : ∀ x, Bh * x = x * Bh) (cBgh : ∀ x, Bgh * x = x * Bgh) (ck : ∀ x, k * x = x * k)
    (hk : ug * uh * ugh⁻¹ = k) (htg : tg = Bg * vg * ug) (hth : th = Bh * vh * uh)
    (htgh : tgh = Bgh * vgh * ugh) :
    tg * th * tgh⁻¹ * (ug * uh * ugh⁻¹)⁻¹ = Bg * Bh * Bgh⁻¹ * (vg * (ug * vh * ug⁻¹) * vgh⁻¹) := by
  subst htg hth htgh
  rw [hk]
  have e : ugh = k⁻¹ * ug * uh := by rw [← hk]; group
  subst e
  have cBgh' : ∀ x, Bgh⁻¹ * x = x * Bgh⁻¹ := fun x => by
    have hx := cBgh x
    calc Bgh⁻¹ * x = Bgh⁻¹ * (x * Bgh) * Bgh⁻¹ := by group
      _ = Bgh⁻¹ * (Bgh * x) * Bgh⁻¹ := by rw [hx]
      _ = x * Bgh⁻¹ := by group
  calc _ = Bg * ((vg * ug) * Bh) * (vh * ug⁻¹) * (k * (vgh⁻¹ * Bgh⁻¹)) * k⁻¹ := by group
    _ = Bg * (Bh * (vg * ug)) * (vh * ug⁻¹) * ((vgh⁻¹ * Bgh⁻¹) * k) * k⁻¹ := by
        rw [← cBh (vg * ug), ck (vgh⁻¹ * Bgh⁻¹)]
    _ = Bg * Bh * ((vg * ug) * (vh * ug⁻¹) * vgh⁻¹) * Bgh⁻¹ := by group
    _ = Bg * Bh * (Bgh⁻¹ * ((vg * ug) * (vh * ug⁻¹) * vgh⁻¹)) := by
        rw [mul_assoc (Bg * Bh), ← cBgh' ((vg * ug) * (vh * ug⁻¹) * vgh⁻¹)]
    _ = _ := by group

end OMA.P_mo_394958

theorem OMA.solution : type_of% @OMA.S_mo_394958.main := by
  intro G E X _ _ _ q s hs hcomm a ha p hp hK u v t hu hv ht
  have hb : ∀ g, t g * (u g)⁻¹ * (v g)⁻¹ ∈ p.ker := fun g => by
    simp only [MonoidHom.mem_ker, map_mul, map_inv, ht, hu, hv] <;> group
  refine ⟨fun g => ⟨t g * (u g)⁻¹ * (v g)⁻¹, hb g⟩, fun g h => ?_⟩
  have hk : u g * u h * (u (g * h))⁻¹ ∈ p.ker := by
    simp only [MonoidHom.mem_ker, map_mul, map_inv, hu] <;> group
  exact OMA.P_mo_394958.key (t g * (u g)⁻¹ * (v g)⁻¹) (t h * (u h)⁻¹ * (v h)⁻¹)
    (t (g * h) * (u (g * h))⁻¹ * (v (g * h))⁻¹) (u g * u h * (u (g * h))⁻¹)
    (v g) (v h) (v (g * h)) (u g) (u h) (u (g * h)) (t g) (t h) (t (g * h))
    (fun x => hK ⟨_, hb h⟩ x) (fun x => hK ⟨_, hb (g * h)⟩ x) (fun x => hK ⟨_, hk⟩ x)
    rfl (by group) (by group) (by group)
