import OMAStatements.S_mo_159638
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_159638.main := by
  open CategoryTheory Limits OMA.S_mo_159638 in
  exact fun C _ _ => ⟨fun F _ =>
    let c (s : Cofork (𝟙 _ - colimShift F) 0) : Cocone F := ⟨s.pt, NatTrans.ofSequence (Sigma.ι _ · ≫ s.π)
      fun n => Eq.symm (by simpa [colimShift, sub_eq_zero] using Sigma.ι _ n ≫= s.condition)⟩
    let d {s} (h : IsColimit s) : IsColimit (c s) := ⟨fun t => h.desc (Cofork.ofπ (Sigma.desc t.ι.app)
      (by ext; simp [colimShift])), by simp [c],
      fun t m hm => Cofork.IsColimit.hom_ext h (by ext n; simpa [c] using hm n)⟩
    ⟨fun cf => ⟨c cf, rfl, by simp [c], (·.map d),
      fun ⟨h⟩ => ⟨Cofork.IsColimit.mk' _ fun s => ⟨h.desc (c s), by ext n; simpa [c] using h.fac (c s) n,
        fun hm => h.uniq (c s) _ fun n => by simpa [c] using Sigma.ι _ n ≫= hm⟩⟩⟩,
    have e := d (colimit.isColimit _)
    have := HasColimit.mk ⟨_, e⟩
    ⟨_, ⟨colimit.isoColimitCocone ⟨_, e⟩⟩⟩⟩,
  fun G _ =>
    let c (s : Fork (𝟙 _ - limShift G) 0) : Cone G := ⟨s.pt, NatTrans.ofOpSequence (s.ι ≫ Pi.π _ ·)
      fun n => by simpa [limShift, sub_eq_zero] using s.condition =≫ Pi.π _ n⟩
    let d {s} (h : IsLimit s) : IsLimit (c s) := ⟨fun t => h.lift (Fork.ofι (Pi.lift (t.π.app ⟨·⟩))
      (by ext; simp [limShift])), by simp [c],
      fun t m hm => Fork.IsLimit.hom_ext h (by ext n; simpa [c] using hm ⟨n⟩)⟩
    ⟨fun kf => ⟨c kf, rfl, by simp [c], (·.map d),
      fun ⟨h⟩ => ⟨Fork.IsLimit.mk' _ fun s => ⟨h.lift (c s), by ext n; simpa [c] using h.fac (c s) ⟨n⟩,
        fun hm => h.uniq (c s) _ fun ⟨n⟩ => by simpa [c] using hm =≫ Pi.π _ n⟩⟩⟩,
    have e := d (limit.isLimit _)
    have := HasLimit.mk ⟨_, e⟩
    ⟨_, ⟨limit.isoLimitCone ⟨_, e⟩⟩⟩⟩⟩
