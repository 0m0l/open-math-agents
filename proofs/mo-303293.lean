import OMAStatements.S_mo_303293
import Mathlib
-- Credit: @pankajarm

namespace OMA.X210w6_303293

open OMA.S_mo_303293

section General

variable (C : CatData)

theorem iso_ortho {A B X Y : C.Obj} (e : C.Hom A B) (f : C.Hom X Y) (hf : IsIso C f) :
    Ortho C e f := by
  obtain ⟨g, hgf, hfg⟩ := hf
  intro u v huv
  refine ⟨C.comp g v, ⟨?_, ?_⟩, ?_⟩
  · rw [C.comp_assoc, ← huv, ← C.comp_assoc, hgf, C.id_comp]
  · rw [← C.comp_assoc, hfg, C.id_comp]
  · intro h' _ h2
    rw [← h2, ← C.comp_assoc, hgf, C.id_comp]

theorem iso_any_ortho {A B X Y : C.Obj} (e : C.Hom A B) (f : C.Hom X Y) (he : IsIso C e) :
    Ortho C e f := by
  obtain ⟨g, hge, heg⟩ := he
  intro u v huv
  refine ⟨C.comp u g, ⟨?_, ?_⟩, ?_⟩
  · rw [C.comp_assoc, hge, C.comp_id]
  · rw [← C.comp_assoc, huv, C.comp_assoc, heg, C.comp_id]
  · intro h' h1 _
    rw [← h1, C.comp_assoc, heg, C.comp_id]

theorem comp_ortho {A B X Y Z : C.Obj} (e : C.Hom A B) (f : C.Hom X Y) (g : C.Hom Y Z)
    (hf : Ortho C e f) (hg : Ortho C e g) : Ortho C e (C.comp g f) := by
  intro u v huv
  obtain ⟨k, ⟨hk1, hk2⟩, hku⟩ := hg (C.comp f u) v (by rw [← C.comp_assoc, huv])
  obtain ⟨h, ⟨hh1, hh2⟩, hhu⟩ := hf u k hk1.symm
  refine ⟨h, ⟨hh1, ?_⟩, ?_⟩
  · rw [C.comp_assoc, hh2, hk2]
  · intro h' h1 h2
    have : C.comp f h' = k := hku _ (by rw [C.comp_assoc, h1]) (by rw [← C.comp_assoc, h2])
    exact hhu h' h1 this

theorem pullback_ortho {E F P A B Y : C.Obj} (e : C.Hom E F)
    (p₁ : C.Hom P A) (p₂ : C.Hom P B) (f : C.Hom A Y) (g : C.Hom B Y)
    (hpb : IsPullback C p₁ p₂ f g) (hg : Ortho C e g) : Ortho C e p₁ := by
  obtain ⟨hcomm, huniv⟩ := hpb
  intro u v huv
  obtain ⟨k, ⟨hk1, hk2⟩, hku⟩ := hg (C.comp p₂ u) (C.comp f v)
    (by rw [← C.comp_assoc, ← hcomm, C.comp_assoc, huv, C.comp_assoc])
  obtain ⟨w, ⟨hw1, hw2⟩, hwu⟩ := huniv v k hk2.symm
  refine ⟨w, ⟨?_, hw1⟩, ?_⟩
  · obtain ⟨w0, _, hw0u⟩ := huniv (C.comp p₁ u) (C.comp p₂ u)
      (by rw [← C.comp_assoc, hcomm, C.comp_assoc])
    have a1 := hw0u (C.comp w e) (by rw [← C.comp_assoc, hw1, huv])
      (by rw [← C.comp_assoc, hw2, hk1])
    have a2 := hw0u u rfl rfl
    rw [a1, a2]
  · intro h' h1 h2
    apply hwu h' h2
    apply hku
    · rw [C.comp_assoc, h1]
    · rw [← C.comp_assoc, ← hcomm, C.comp_assoc, h2]

theorem retract_ortho {E F A B X Y : C.Obj} (e : C.Hom E F) (f : C.Hom A B) (g : C.Hom X Y)
    (hr : IsRetract C f g) (hg : Ortho C e g) : Ortho C e f := by
  obtain ⟨i₁, r₁, i₂, r₂, h1, h2, h3, h4⟩ := hr
  intro u v huv
  obtain ⟨k, ⟨hk1, hk2⟩, hku⟩ := hg (C.comp i₁ u) (C.comp i₂ v)
    (by rw [← C.comp_assoc, h3, C.comp_assoc, huv, C.comp_assoc])
  refine ⟨C.comp r₁ k, ⟨?_, ?_⟩, ?_⟩
  · rw [C.comp_assoc, hk1, ← C.comp_assoc, h1, C.id_comp]
  · rw [← C.comp_assoc, h4, C.comp_assoc, hk2, ← C.comp_assoc, h2, C.id_comp]
  · intro h' e1 e2
    have : C.comp i₁ h' = k := hku _ (by rw [C.comp_assoc, e1])
      (by rw [← C.comp_assoc, h3, C.comp_assoc, e2])
    rw [← this, ← C.comp_assoc, h1, C.id_comp]

theorem cancel_ortho {A B X Y Z : C.Obj} (e : C.Hom A B) (f : C.Hom X Y) (g : C.Hom Y Z)
    (hgf : Ortho C e (C.comp g f)) (hm : IsMono C g) : Ortho C e f := by
  intro u v huv
  obtain ⟨k, ⟨hk1, hk2⟩, hku⟩ := hgf u (C.comp g v)
    (by rw [C.comp_assoc, huv, C.comp_assoc])
  refine ⟨k, ⟨hk1, hm _ _ (by rw [← C.comp_assoc, hk2])⟩, ?_⟩
  intro h' e1 e2
  exact hku h' e1 (by rw [C.comp_assoc, e2])

theorem effepi_epi {A B : C.Obj} (e : C.Hom A B) (he : IsEffectiveEpi C e) : IsEpi C e := by
  obtain ⟨K, p₁, p₂, _, hc, hu⟩ := he
  intro Z a b hab
  obtain ⟨h, _, hhu⟩ := hu (C.comp a e) (by rw [C.comp_assoc, hc, ← C.comp_assoc])
  rw [hhu a rfl, hhu b hab.symm]

theorem mono_ortho_eff {X Y A B : C.Obj} (m : C.Hom X Y) (hm : IsMono C m)
    (e : C.Hom A B) (he : IsEffectiveEpi C e) : Ortho C e m := by
  have hepi : IsEpi C e := effepi_epi C e he
  obtain ⟨K, p₁, p₂, _, hc, hu⟩ := he
  intro u v huv
  obtain ⟨h, hh, hhu⟩ := hu u (hm _ _ (by
    rw [← C.comp_assoc, huv, C.comp_assoc, hc, ← C.comp_assoc, ← huv, C.comp_assoc]))
  refine ⟨h, ⟨hh, hepi _ _ (by rw [C.comp_assoc, hh, huv])⟩, ?_⟩
  intro h' e1 _
  exact hhu h' e1

theorem split_eff {A B K : C.Obj} (e : C.Hom A B) (p₁ p₂ : C.Hom K A)
    (hs : IsSplitEpi C e) (hpb : IsPullback C p₁ p₂ e e) : IsEffectiveEpi C e := by
  obtain ⟨s, hs⟩ := hs
  refine ⟨K, p₁, p₂, hpb, hpb.1, ?_⟩
  intro T q hq
  obtain ⟨w, ⟨hw1, hw2⟩, _⟩ := hpb.2 (C.comp s e) (C.id A)
    (by rw [← C.comp_assoc, hs, C.id_comp, C.comp_id])
  refine ⟨C.comp q s, ?_, ?_⟩
  · calc C.comp (C.comp q s) e = C.comp q (C.comp s e) := C.comp_assoc _ _ _
      _ = C.comp q (C.comp p₁ w) := by rw [hw1]
      _ = C.comp (C.comp q p₁) w := (C.comp_assoc _ _ _).symm
      _ = C.comp (C.comp q p₂) w := by rw [hq]
      _ = q := by rw [C.comp_assoc, hw2, C.comp_id]
  · intro h' e1
    rw [← e1, C.comp_assoc, hs, C.comp_id]

theorem split_perp_mono (hcp : HasBinCoprod C) {X Y : C.Obj} (m : C.Hom X Y)
    (hm : RightOrtho C (IsSplitEpi C) m) : IsMono C m := by
  intro Z a b hab
  obtain ⟨S, inl, inr, hu⟩ := hcp Z Z
  obtain ⟨nab, ⟨hn1, hn2⟩, _⟩ := hu (C.id Z) (C.id Z)
  obtain ⟨u, ⟨hu1, hu2⟩, _⟩ := hu a b
  obtain ⟨t, _, htu⟩ := hu (C.comp m a) (C.comp m b)
  have sq : C.comp m u = C.comp (C.comp m a) nab := by
    rw [htu (C.comp m u) (by rw [C.comp_assoc, hu1]) (by rw [C.comp_assoc, hu2]),
      htu (C.comp (C.comp m a) nab) (by rw [C.comp_assoc, hn1, C.comp_id])
        (by rw [C.comp_assoc, hn2, C.comp_id, hab])]
  obtain ⟨h, ⟨h1, _⟩, _⟩ := hm nab ⟨inl, hn1⟩ u (C.comp m a) sq
  have ea : a = h := by rw [← hu1, ← h1, C.comp_assoc, hn1, C.comp_id]
  have eb : b = h := by rw [← hu2, ← h1, C.comp_assoc, hn2, C.comp_id]
  rw [ea, eb]

theorem ortho_self_iso {X Y : C.Obj} (f : C.Hom X Y) (h : Ortho C f f) : IsIso C f := by
  obtain ⟨g, ⟨h1, h2⟩, _⟩ := h (C.id X) (C.id Y) (by rw [C.comp_id, C.id_comp])
  exact ⟨g, h1, h2⟩

theorem mono_of_comp {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z)
    (h : IsMono C (C.comp g f)) : IsMono C f := by
  intro W a b hab
  apply h
  rw [C.comp_assoc, hab, C.comp_assoc]

end General

theorem ph_ext {A B : FinPoset} {f g : PosetHom A B} (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

end OMA.X210w6_303293

open OMA.X210w6_303293 OMA.S_mo_303293 in
theorem OMA.solution : type_of% @OMA.S_mo_303293.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C L
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro X Y f hf A B e _
      exact iso_ortho C e f hf
    · intro X Y Z f g hf hg A B e he
      exact comp_ortho C e f g (hf e he) (hg e he)
    · intro P A B Y p₁ p₂ f g hpb hg E F e he
      exact pullback_ortho C e p₁ p₂ f g hpb (hg e he)
    · intro A B X Y f g hr hg E F e he
      exact retract_ortho C e f g hr (hg e he)
    · intro X Y Z f g hgf hm A B e he
      exact cancel_ortho C e f g (hgf e he) hm
  · intro C
    refine ⟨fun e p₁ p₂ hs hpb => split_eff C e p₁ p₂ hs hpb, fun e he => effepi_epi C e he,
      ?_, ?_, fun hcp => split_perp_mono C hcp, ?_⟩
    · intro X Y m hreg A B e he
      obtain ⟨Z, f, g, hfg, hu⟩ := hreg
      intro u v huv
      have hv : C.comp f v = C.comp g v := he _ _ (by
        rw [C.comp_assoc, ← huv, ← C.comp_assoc, hfg, C.comp_assoc, huv, ← C.comp_assoc])
      obtain ⟨h, hh, hhu⟩ := hu v hv
      have hmono : IsMono C m := by
        intro W a b hab
        obtain ⟨k, _, hku⟩ := hu (C.comp m a) (by rw [← C.comp_assoc, hfg, C.comp_assoc])
        rw [hku a rfl, hku b hab.symm]
      refine ⟨h, ⟨hmono _ _ (by rw [← C.comp_assoc, hh, huv]), hh⟩, ?_⟩
      intro h' _ e2
      exact hhu h' e2
    · intro X Y m hm A B e he
      exact mono_ortho_eff C m hm e he
    · intro hkp hcp X Y m
      constructor
      · intro h
        apply split_perp_mono C hcp m
        intro A B e hs
        obtain ⟨K, p₁, p₂, hpb⟩ := hkp e
        exact h e (split_eff C e p₁ p₂ hs hpb)
      · intro hm A B e he
        exact mono_ortho_eff C m hm e he
  · intro C L R hofs
    obtain ⟨hR, hL, hfac⟩ := hofs
    have isoR : ∀ {X Y : C.Obj} (f : C.Hom X Y), IsIso C f → R f := fun f hf =>
      (hR f).2 (fun e _ => iso_ortho C e f hf)
    have isoL : ∀ {X Y : C.Obj} (f : C.Hom X Y), IsIso C f → L f := fun f hf =>
      (hL f).2 (fun m _ => iso_any_ortho C f m hf)
    have LR : ∀ {X Y : C.Obj} (f : C.Hom X Y), (L f ∧ R f) ↔ IsIso C f := by
      intro X Y f
      constructor
      · rintro ⟨hl, hr⟩
        exact ortho_self_iso C f ((hR f).1 hr f hl)
      · intro hf
        exact ⟨isoL f hf, isoR f hf⟩
    refine ⟨LR, ?_⟩
    intro hcp hsplit
    have Rmono : ∀ {X Y : C.Obj} (m : C.Hom X Y), R m → IsMono C m := by
      intro X Y m hm
      apply split_perp_mono C hcp m
      intro A B e hs
      exact (hR m).1 hm e (hsplit e hs)
    refine ⟨Rmono, ?_⟩
    constructor
    · intro h A B l hl hm
      exact (LR l).1 ⟨hl, (h l).2 hm⟩
    · intro h X Y m
      refine ⟨Rmono m, ?_⟩
      intro hm
      obtain ⟨M, l, r, hl, hr, hrl⟩ := hfac m
      have hlm : IsMono C l := mono_of_comp C l r (by rw [hrl]; exact hm)
      have hli := h l hl hlm
      rw [← hrl]
      apply (hR _).2
      intro A B e he
      exact comp_ortho C e l r ((hR l).1 (isoR l hli) e he) ((hR r).1 hr e he)
  · have hmono : IsMono finPosetCat discToChain := by
      intro Z a b hab
      have := congrArg PosetHom.toFun hab
      exact ph_ext this
    have hepi : IsEpi finPosetCat discToChain := by
      intro Z a b hab
      have := congrArg PosetHom.toFun hab
      exact ph_ext this
    have hniso : ¬ IsIso finPosetCat discToChain := by
      rintro ⟨g, hg, _⟩
      have h0 : g.toFun (0 : Fin 2) = (0 : Fin 2) :=
        congrFun (congrArg PosetHom.toFun hg) (0 : Fin 2)
      have h1 : g.toFun (1 : Fin 2) = (1 : Fin 2) :=
        congrFun (congrArg PosetHom.toFun hg) (1 : Fin 2)
      have hm : g.toFun (0 : Fin 2) = g.toFun (1 : Fin 2) :=
        g.monotone (x := (0 : Fin 2)) (y := (1 : Fin 2)) (show (0 : Nat) ≤ 1 by decide)
      rw [h0, h1] at hm
      exact absurd (congrArg Fin.val hm) (by decide)
    refine ⟨hmono, hepi, hniso, ?_, ?_, ?_⟩
    · intro h
      exact hniso (ortho_self_iso _ _ (h _ hepi))
    · intro A B e he
      exact mono_ortho_eff _ _ hmono e he
    · intro he
      exact hniso (ortho_self_iso _ _ (mono_ortho_eff _ _ hmono _ he))
