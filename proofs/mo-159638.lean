import OMAStatements.S_mo_159638
import Mathlib

open CategoryTheory CategoryTheory.Limits Opposite

theorem OMA.solution : type_of% @OMA.S_mo_159638.main := by
  intro C _ _
  constructor
  · intro F _
    have key : ∀ (cf : CokernelCofork (𝟙 (∐ fun n : ℕ => F.obj n) - OMA.S_mo_159638.colimShift F)),
          ∃ (cc : Cocone F) (hpt : cc.pt = cf.pt),
            (∀ n : ℕ, cc.ι.app n = Sigma.ι (fun k : ℕ => F.obj k) n ≫ cf.π ≫ eqToHom hpt.symm) ∧
            (Nonempty (IsColimit cf) ↔ Nonempty (IsColimit cc)) := by
      intro cf
      have hs : OMA.S_mo_159638.colimShift F ≫ cf.π = cf.π := by
        have h := cf.condition
        rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero] at h
        exact h.symm
      have hn : ∀ n : ℕ, F.map (homOfLE (Nat.le_succ n)) ≫ Sigma.ι (fun k : ℕ => F.obj k) (n+1) ≫ cf.π
          = Sigma.ι (fun k : ℕ => F.obj k) n ≫ cf.π := by
        intro n
        conv_rhs => rw [← hs]
        simp [OMA.S_mo_159638.colimShift]
      let cc : Cocone F := Cocone.mk cf.pt (NatTrans.ofSequence (F := F) (G := (Functor.const ℕ).obj cf.pt)
        (fun n => Sigma.ι (fun k : ℕ => F.obj k) n ≫ cf.π) (fun n => by
          refine (hn n).trans ?_
          exact (Category.comp_id _).symm))
      refine ⟨cc, rfl, fun n => ?_, ?_⟩
      · simp [cc]
      have mk : ∀ s : Cocone F, (𝟙 (∐ fun n : ℕ => F.obj n) - OMA.S_mo_159638.colimShift F) ≫ Sigma.desc (fun n => s.ι.app n) = 0 := by
        intro s
        rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero]
        apply Sigma.hom_ext
        intro n
        simp [OMA.S_mo_159638.colimShift]
      constructor
      · rintro ⟨h⟩
        have fac : ∀ s : Cocone F, cf.π ≫ h.desc (CokernelCofork.ofπ _ (mk s)) = Sigma.desc (fun n => s.ι.app n) :=
          fun s => h.fac (CokernelCofork.ofπ _ (mk s)) WalkingParallelPair.one
        refine ⟨{ desc := fun s => h.desc (CokernelCofork.ofπ _ (mk s)), fac := ?_, uniq := ?_ }⟩
        · intro s n
          have := congrArg (fun q => Sigma.ι (fun k : ℕ => F.obj k) n ≫ q) (fac s)
          simpa [cc] using this
        · intro s m hm
          apply Cofork.IsColimit.hom_ext h
          refine Eq.trans ?_ (fac s).symm
          apply Sigma.hom_ext
          intro n
          have := hm n
          simpa [cc] using this
      · rintro ⟨h⟩
        refine ⟨Cofork.IsColimit.mk _ (fun s => h.desc (Cocone.mk s.pt (NatTrans.ofSequence (F := F) (G := (Functor.const ℕ).obj s.pt)
          (fun n => Sigma.ι (fun k : ℕ => F.obj k) n ≫ s.π) (fun n => by
            have hc := CokernelCofork.condition s
            rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero] at hc
            refine Eq.trans ?_ (Category.comp_id _).symm
            conv_rhs => rw [hc]
            simp [OMA.S_mo_159638.colimShift])))) ?_ ?_⟩
        · intro s
          apply Sigma.hom_ext
          intro n
          have := h.fac (Cocone.mk s.pt (NatTrans.ofSequence (F := F) (G := (Functor.const ℕ).obj s.pt)
            (fun n => Sigma.ι (fun k : ℕ => F.obj k) n ≫ s.π) (fun n => by
              have hc := CokernelCofork.condition s
              rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero] at hc
              refine Eq.trans ?_ (Category.comp_id _).symm
              conv_rhs => rw [hc]
              simp [OMA.S_mo_159638.colimShift]))) n
          simpa [cc] using this
        · intro s m hm
          apply h.hom_ext
          intro n
          rw [h.fac]
          have := congrArg (fun q => Sigma.ι (fun k : ℕ => F.obj k) n ≫ q) hm
          simpa [cc] using this
    refine ⟨key, ?_⟩
    intro _
    obtain ⟨cc, hpt, _, hiff⟩ := key (CokernelCofork.ofπ _ (cokernel.condition (𝟙 (∐ fun n : ℕ => F.obj n) - OMA.S_mo_159638.colimShift F)))
    obtain ⟨hc⟩ := hiff.1 ⟨cokernelIsCokernel _⟩
    haveI : HasColimit F := ⟨⟨⟨cc, hc⟩⟩⟩
    exact ⟨this, ⟨colimit.isoColimitCocone ⟨cc, hc⟩ ≪≫ eqToIso hpt⟩⟩
  · intro G _
    have key : ∀ (kf : KernelFork (𝟙 (∏ᶜ fun n : ℕ => G.obj (op n)) - OMA.S_mo_159638.limShift G)),
          ∃ (cn : Cone G) (hpt : cn.pt = kf.pt),
            (∀ n : ℕ, cn.π.app (op n) = eqToHom hpt ≫ kf.ι ≫ Pi.π (fun k : ℕ => G.obj (op k)) n) ∧
            (Nonempty (IsLimit kf) ↔ Nonempty (IsLimit cn)) := by
      intro kf
      have hs : kf.ι ≫ OMA.S_mo_159638.limShift G = kf.ι := by
        have h := kf.condition
        rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at h
        exact h.symm
      have hn : ∀ n : ℕ, (kf.ι ≫ Pi.π (fun k : ℕ => G.obj (op k)) (n+1)) ≫ G.map (homOfLE (Nat.le_succ n)).op
          = kf.ι ≫ Pi.π (fun k : ℕ => G.obj (op k)) n := by
        intro n
        conv_rhs => rw [← hs]
        simp [OMA.S_mo_159638.limShift]
      let cn : Cone G := Cone.mk kf.pt (NatTrans.ofOpSequence (F := (Functor.const ℕᵒᵖ).obj kf.pt) (G := G)
        (fun n => kf.ι ≫ Pi.π (fun k : ℕ => G.obj (op k)) n) (fun n => by
          refine (Category.id_comp _).trans ?_
          exact (hn n).symm))
      refine ⟨cn, rfl, fun n => ?_, ?_⟩
      · exact (Category.id_comp _).symm
      have mk : ∀ s : Cone G, Pi.lift (fun n => s.π.app (op n)) ≫ (𝟙 (∏ᶜ fun n : ℕ => G.obj (op n)) - OMA.S_mo_159638.limShift G) = 0 := by
        intro s
        rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero]
        apply Pi.hom_ext
        intro n
        simp [OMA.S_mo_159638.limShift]
      constructor
      · rintro ⟨h⟩
        have fac : ∀ s : Cone G, h.lift (KernelFork.ofι _ (mk s)) ≫ kf.ι = Pi.lift (fun n => s.π.app (op n)) :=
          fun s => h.fac (KernelFork.ofι _ (mk s)) WalkingParallelPair.zero
        refine ⟨{ lift := fun s => h.lift (KernelFork.ofι _ (mk s)), fac := ?_, uniq := ?_ }⟩
        · intro s ⟨n⟩
          have := congrArg (fun q => q ≫ Pi.π (fun k : ℕ => G.obj (op k)) n) (fac s)
          simpa [cn] using this
        · intro s m hm
          apply Fork.IsLimit.hom_ext h
          refine Eq.trans ?_ (fac s).symm
          apply Pi.hom_ext
          intro n
          have := hm (op n)
          simpa [cn] using this
      · rintro ⟨h⟩
        have nat : ∀ (s : KernelFork (𝟙 (∏ᶜ fun n : ℕ => G.obj (op n)) - OMA.S_mo_159638.limShift G)) (n : ℕ),
            s.ι ≫ Pi.π (fun k : ℕ => G.obj (op k)) n = (s.ι ≫ Pi.π (fun k : ℕ => G.obj (op k)) (n+1)) ≫ G.map (homOfLE (Nat.le_succ n)).op := by
          intro s n
          have hc := KernelFork.condition s
          rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at hc
          conv_lhs => rw [hc]
          simp [OMA.S_mo_159638.limShift]
        let c' (s : KernelFork (𝟙 (∏ᶜ fun n : ℕ => G.obj (op n)) - OMA.S_mo_159638.limShift G)) : Cone G :=
          Cone.mk s.pt (NatTrans.ofOpSequence (F := (Functor.const ℕᵒᵖ).obj s.pt) (G := G)
              (fun n => s.ι ≫ Pi.π (fun k : ℕ => G.obj (op k)) n) (fun n =>
                (Category.id_comp _).trans (nat s n)))
        refine ⟨Fork.IsLimit.mk _ (fun s => h.lift (c' s)) ?_ ?_⟩
        · intro s
          apply Pi.hom_ext
          intro n
          have := h.fac (c' s) (op n)
          simpa [cn, c'] using this
        · intro s m hm
          apply h.hom_ext
          intro ⟨n⟩
          rw [h.fac]
          have := congrArg (fun q => q ≫ Pi.π (fun k : ℕ => G.obj (op k)) n) hm
          simpa [cn, c'] using this
    refine ⟨key, ?_⟩
    intro _
    obtain ⟨cn, hpt, _, hiff⟩ := key (KernelFork.ofι _ (kernel.condition (𝟙 (∏ᶜ fun n : ℕ => G.obj (op n)) - OMA.S_mo_159638.limShift G)))
    obtain ⟨hc⟩ := hiff.1 ⟨kernelIsKernel _⟩
    haveI : HasLimit G := ⟨⟨⟨cn, hc⟩⟩⟩
    exact ⟨this, ⟨limit.isoLimitCone ⟨cn, hc⟩ ≪≫ eqToIso hpt⟩⟩
