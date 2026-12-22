import OMAStatements.S_mo_172670
import Mathlib

-- Problem: The ideal frame of a Boolean algebra and reconstruction
-- Upstream: formal-conjectures statements/mo-172670.lean:0 (declaration OMA.S_mo_172670.main)
-- Credit: @YevhenDiachenko0 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-! Proof sketch

Frame law.  The inequality ⨆_{J∈S} (I ⊓ J) ≤ I ⊓ sSup S is clear.  For the
other one let D be the left side and Q = {x | x ⊓ i ∈ D for all i ∈ I}.
Q is an ideal: it is a lower set, contains ⊥, and is closed under ⊔ since
(a ⊔ b) ⊓ i = (a ⊓ i) ⊔ (b ⊓ i) (distributivity).  Every J ∈ S lies in Q
(for j ∈ J, i ∈ I, j ⊓ i ∈ I ⊓ J ≤ D), hence sSup S ≤ Q.  If x ∈ I ⊓ sSup S
then x ∈ Q and x ∈ I, so x = x ⊓ x ∈ D.
Reconstruction.  Send b to the principal ideal ↓b, with complement ↓bᶜ:
↓b ⊓ ↓bᶜ = ↓(b ⊓ bᶜ) = ⊥ and ⊤ ≤ b ⊔ bᶜ gives ↓b ⊔ ↓bᶜ = ⊤.  The map is an
order embedding since ↓a ≤ ↓b ↔ a ≤ b.  It is onto the complemented ideals:
if I, J are complements then ⊤ ∈ I ⊔ J gives i ∈ I, j ∈ J with ⊤ ≤ i ⊔ j;
for x ∈ I, x ⊓ j ∈ I ⊓ J = ⊥, so x = (x ⊓ i) ⊔ (x ⊓ j) = x ⊓ i ≤ i.  Hence
I = ↓i.  An order embedding that is onto is an order isomorphism.
-/

theorem OMA.solution : type_of% @OMA.S_mo_172670.main := by
  intro B _
  refine ⟨fun I S => ?_, ?_⟩
  · apply le_antisymm
    · -- the ideal of elements whose meets with I lie in the right-hand side
      set D : Order.Ideal B := ⨆ J ∈ S, I ⊓ J with hD
      let Q : Order.Ideal B :=
        { toLowerSet := ⟨{x | ∀ i ∈ I, x ⊓ i ∈ D},
            fun a b hba ha i hi => D.lower (inf_le_inf_right i hba) (ha i hi)⟩
          nonempty' := ⟨⊥, fun i _ => by simpa using D.bot_mem⟩
          directed' := fun a ha b hb => ⟨a ⊔ b, fun i hi => by
              rw [inf_sup_right]
              exact Order.Ideal.sup_mem (ha i hi) (hb i hi), le_sup_left, le_sup_right⟩ }
      have hQ : sSup S ≤ Q := by
        refine sSup_le fun J hJ => ?_
        intro j hj i hi
        have hmem : j ⊓ i ∈ I ⊓ J :=
          Order.Ideal.mem_inf.mpr ⟨I.lower inf_le_right hi, J.lower inf_le_left hj⟩
        exact (le_iSup₂ (f := fun J (_ : J ∈ S) => I ⊓ J) J hJ) hmem
      intro x hx
      rw [Order.Ideal.mem_inf] at hx
      have := (hQ hx.2) x hx.1
      rwa [inf_idem] at this
    · exact iSup₂_le fun J hJ => inf_le_inf_left I (le_sSup hJ)
  · have hcompl : ∀ b : B, IsCompl (Order.Ideal.principal b) (Order.Ideal.principal bᶜ) := by
      intro b
      refine IsCompl.of_eq ?_ ?_
      · refine eq_bot_iff.mpr fun x hx => ?_
        rw [Order.Ideal.mem_inf, Order.Ideal.mem_principal, Order.Ideal.mem_principal] at hx
        rw [← Order.Ideal.principal_bot, Order.Ideal.mem_principal]
        calc x ≤ b ⊓ bᶜ := le_inf hx.1 hx.2
          _ = ⊥ := inf_compl_eq_bot
      · refine eq_top_iff.mpr fun x _ => ?_
        rw [Order.Ideal.mem_sup]
        refine ⟨b, Order.Ideal.mem_principal.mpr le_rfl, bᶜ,
          Order.Ideal.mem_principal.mpr le_rfl, ?_⟩
        rw [sup_compl_eq_top]
        exact le_top
    let φ : B ↪o {I : Order.Ideal B // ∃ J : Order.Ideal B, IsCompl I J} :=
      OrderEmbedding.ofMapLEIff
        (fun b => ⟨Order.Ideal.principal b, Order.Ideal.principal bᶜ, hcompl b⟩)
        (fun a b => by
          rw [Subtype.mk_le_mk, Order.Ideal.principal_le_iff, Order.Ideal.mem_principal])
    have hsurj : Function.Surjective φ := by
      rintro ⟨I, J, hIJ⟩
      have htop : (⊤ : B) ∈ I ⊔ J := by
        rw [hIJ.sup_eq_top]
        show (⊤ : B) ∈ ((⊤ : Order.Ideal B) : Set B)
        rw [Order.Ideal.coe_top]
        trivial
      obtain ⟨i, hi, j, hj, hle⟩ := Order.Ideal.mem_sup.mp htop
      have hbot : ∀ y, y ∈ I → y ∈ J → y = ⊥ := by
        intro y hyI hyJ
        have : y ∈ I ⊓ J := Order.Ideal.mem_inf.mpr ⟨hyI, hyJ⟩
        rw [hIJ.inf_eq_bot, ← Order.Ideal.principal_bot, Order.Ideal.mem_principal] at this
        exact le_bot_iff.mp this
      refine ⟨i, Subtype.ext ?_⟩
      show Order.Ideal.principal i = I
      apply le_antisymm
      · exact Order.Ideal.principal_le_iff.mpr hi
      · intro x hx
        rw [Order.Ideal.mem_principal]
        have h1 : x ⊓ j = ⊥ := hbot _ (I.lower inf_le_left hx) (J.lower inf_le_right hj)
        calc x = x ⊓ (i ⊔ j) := by rw [top_le_iff.mp hle, inf_top_eq]
          _ = x ⊓ i ⊔ x ⊓ j := inf_sup_left _ _ _
          _ = x ⊓ i := by rw [h1, sup_bot_eq]
          _ ≤ i := inf_le_right
    exact ⟨OrderIso.ofSurjective φ hsurj⟩
