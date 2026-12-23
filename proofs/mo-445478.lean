import OMAStatements.S_mo_445478

/-!
# Proof of Regular Nuclei Characterization (`mo-445478`)

We prove that for any frame `L` and nucleus `j : Nucleus L`, `Heyting.IsRegular j`
iff `j = sInf {k : Nucleus L | j ≤ k ∧ ∃ l, IsCompl k l}`.
- For `←`, every complemented element in a Heyting algebra is regular, and arbitrary `sInf`
  of regular elements is regular.
- For `→`, define closed (`x ↦ a ⊔ x`) and open (`x ↦ a ⇨ x`) nuclei on `L`, which form
  complementary pairs in `Nucleus L`. Letting `u = sInf C ⊓ jᶜ` where `C` is the set of
  complemented nuclei above `j`, for each `x : L` the complemented nucleus
  `c = closed (u x) ⊓ open_ x` satisfies `c ≤ u`. Its complement `d = open_ (u x) ⊔ closed x`
  lies in `C`, forcing `c ≤ d` and hence `c = ⊥`, so `u x = c x = x`. Thus `u = ⊥` and
  `sInf C ≤ jᶜᶜ = j`.
-/

namespace OMA.Proof_mo_445478

private theorem nucleus_le_of_forall {L : Type*} [Order.Frame L] {m n : Nucleus L}
    (h : ∀ x : L, m x ≤ n x) : m ≤ n := by
  rw [← inf_eq_left]
  ext x
  rw [Nucleus.inf_apply, inf_eq_left.mpr (h x)]

private theorem nucleus_le_apply {L : Type*} [Order.Frame L] {m n : Nucleus L}
    (h : m ≤ n) (x : L) : m x ≤ n x := by
  have h1 := congr_arg (fun k : Nucleus L => k x) (inf_eq_left.mpr h)
  rw [Nucleus.inf_apply] at h1
  exact h1 ▸ inf_le_right

private theorem nucleus_monotone {L : Type*} [Order.Frame L] (n : Nucleus L) :
    Monotone (n : L → L) := by
  intro a b hab
  calc n a = n (a ⊓ b) := by rw [inf_eq_left.mpr hab]
    _ = n a ⊓ n b := Nucleus.map_inf
    _ ≤ n b := inf_le_right

private noncomputable def closedNucleus {L : Type*} [Order.Frame L] (a : L) : Nucleus L where
  toInfHom :=
    { toFun := fun x => a ⊔ x
      map_inf' := fun x y => sup_inf_left a x y }
  idempotent' := fun x => by simp
  le_apply' := fun _ => le_sup_right

private noncomputable def openNucleus {L : Type*} [Order.Frame L] (a : L) : Nucleus L where
  toInfHom :=
    { toFun := fun x => a ⇨ x
      map_inf' := fun x y => himp_inf_distrib a x y }
  idempotent' := fun x => by
    rw [le_himp_iff]
    calc (a ⇨ (a ⇨ x)) ⊓ a = ((a ⇨ (a ⇨ x)) ⊓ a) ⊓ a := by rw [inf_assoc, inf_idem]
      _ ≤ (a ⇨ x) ⊓ a := inf_le_inf_right a himp_inf_le
      _ ≤ x := himp_inf_le
  le_apply' := fun _ => le_himp

private theorem isCompl_closed_open {L : Type*} [Order.Frame L] (a : L) :
    IsCompl (closedNucleus a) (openNucleus a) := by
  refine ⟨?_, ?_⟩
  · refine disjoint_iff.mpr (le_bot_iff.mp (nucleus_le_of_forall fun x => ?_))
    rw [Nucleus.inf_apply, Nucleus.bot_apply]
    change (a ⊔ x) ⊓ (a ⇨ x) ≤ x
    rw [inf_sup_right]
    exact sup_le (inf_himp_le) inf_le_left
  · rw [codisjoint_iff, ← top_le_iff]
    refine nucleus_le_of_forall fun x => ?_
    set m : Nucleus L := closedNucleus a ⊔ openNucleus a
    have hm1 : closedNucleus a ≤ m := le_sup_left
    have hm2 : openNucleus a ≤ m := le_sup_right
    have ha : a ≤ m x := by
      have h1 : closedNucleus a (m x) ≤ m (m x) := nucleus_le_apply hm1 (m x)
      rw [Nucleus.idempotent] at h1
      exact le_sup_left.trans h1
    have htop : a ⇨ m x = ⊤ := himp_eq_top_iff.mpr ha
    have h2 : openNucleus a (m x) ≤ m (m x) := nucleus_le_apply hm2 (m x)
    rw [Nucleus.idempotent] at h2
    change a ⇨ m x ≤ m x at h2
    rw [htop] at h2
    rw [Nucleus.top_apply]
    exact h2

private theorem isRegular_of_isCompl {α : Type*} [HeytingAlgebra α] {k l : α}
    (h : IsCompl k l) : Heyting.IsRegular k := by
  change kᶜᶜ = k
  refine le_antisymm ?_ ?_
  · have hl : l ≤ kᶜ := by
      rw [← himp_bot, le_himp_iff, inf_comm]
      exact h.inf_eq_bot.le
    have hkcl : kᶜᶜ ⊓ l = ⊥ := by
      refine le_bot_iff.mp ?_
      calc kᶜᶜ ⊓ l ≤ kᶜᶜ ⊓ kᶜ := inf_le_inf_left _ hl
        _ = (kᶜ ⇨ ⊥) ⊓ kᶜ := by rw [← himp_bot]
        _ ≤ ⊥ := himp_inf_le
    calc kᶜᶜ = kᶜᶜ ⊓ ⊤ := (inf_top_eq _).symm
      _ = kᶜᶜ ⊓ (k ⊔ l) := by rw [h.sup_eq_top]
      _ = (kᶜᶜ ⊓ k) ⊔ (kᶜᶜ ⊓ l) := inf_sup_left _ _ _
      _ ≤ k ⊔ ⊥ := sup_le_sup inf_le_right hkcl.le
      _ = k := sup_bot_eq _
  · rw [← himp_bot, le_himp_iff]
    calc k ⊓ kᶜ = k ⊓ (k ⇨ ⊥) := by rw [← himp_bot]
      _ ≤ ⊥ := inf_himp_le

end OMA.Proof_mo_445478

open OMA.Proof_mo_445478 in
/-- Every regular nucleus on a frame `L` is the meet of all complemented nuclei above it,
and conversely any meet of complemented nuclei is regular. -/
theorem OMA.solution : type_of% @OMA.S_mo_445478.main := by
  intro L _ j
  let C : Set (Nucleus L) := {k : Nucleus L | j ≤ k ∧ ∃ l, IsCompl k l}
  constructor
  · intro hj
    refine le_antisymm (le_sInf fun k hk => hk.1) ?_
    have hreg : jᶜᶜ = j := hj
    have hs : sInf C ≤ jᶜᶜ := by
      rw [← himp_bot, le_himp_iff]
      set u : Nucleus L := sInf C ⊓ jᶜ
      have hux : ∀ x : L, u x ≤ x := by
        intro x
        let c : Nucleus L := closedNucleus (u x) ⊓ openNucleus x
        let d : Nucleus L := openNucleus (u x) ⊔ closedNucleus x
        have hcd : IsCompl c d :=
          (isCompl_closed_open (u x)).inf_sup (isCompl_closed_open x).symm
        have hcu : c ≤ u := by
          refine nucleus_le_of_forall fun z => ?_
          rw [Nucleus.inf_apply]
          change (u x ⊔ z) ⊓ (x ⇨ z) ≤ u z
          rw [inf_sup_right]
          refine sup_le ?_ (inf_le_left.trans Nucleus.le_apply)
          calc u x ⊓ (x ⇨ z) ≤ u x ⊓ u (x ⇨ z) := inf_le_inf_left _ Nucleus.le_apply
            _ = u (x ⊓ (x ⇨ z)) := (Nucleus.map_inf).symm
            _ ≤ u z := nucleus_monotone u inf_himp_le
        have hjd : j ≤ d := by
          have hcj : c ⊓ j = ⊥ := by
            refine le_bot_iff.mp ?_
            calc c ⊓ j ≤ u ⊓ j := inf_le_inf_right _ hcu
              _ = sInf C ⊓ (jᶜ ⊓ j) := by rw [inf_assoc]
              _ = sInf C ⊓ ((j ⇨ ⊥) ⊓ j) := by rw [← himp_bot]
              _ ≤ sInf C ⊓ ⊥ := inf_le_inf_left _ himp_inf_le
              _ = ⊥ := inf_bot_eq _
          calc j = j ⊓ ⊤ := (inf_top_eq _).symm
            _ = j ⊓ (c ⊔ d) := by rw [hcd.sup_eq_top]
            _ = (j ⊓ c) ⊔ (j ⊓ d) := inf_sup_left _ _ _
            _ ≤ ⊥ ⊔ d := sup_le_sup (by rw [inf_comm]; exact hcj.le) inf_le_right
            _ = d := bot_sup_eq _
        have hd_mem : d ∈ C := ⟨hjd, c, hcd.symm⟩
        have hsd : sInf C ≤ d := sInf_le hd_mem
        have hcd_le : c ≤ d := hcu.trans (inf_le_left.trans hsd)
        have hc_bot : c = ⊥ := le_bot_iff.mp (hcd.inf_eq_bot ▸ le_inf le_rfl hcd_le)
        have hcx : c x = x := by
          rw [hc_bot, Nucleus.bot_apply]
        have hcx2 : c x = u x := by
          rw [Nucleus.inf_apply]
          change (u x ⊔ x) ⊓ (x ⇨ x) = u x
          rw [himp_self, inf_top_eq, sup_eq_left.mpr Nucleus.le_apply]
        rw [← hcx2, hcx]
      exact nucleus_le_of_forall fun x => by
        rw [Nucleus.bot_apply]
        exact hux x
    exact hs.trans hreg.le
  · intro hj
    change jᶜᶜ = j
    refine le_antisymm ?_ ?_
    · have hs : (sInf C)ᶜᶜ ≤ sInf C := by
        refine le_sInf fun k hk => ?_
        rcases hk with ⟨hjk, l, hkl⟩
        have hkreg : kᶜᶜ = k := isRegular_of_isCompl hkl
        have hkj : sInf C ≤ k := sInf_le ⟨hjk, l, hkl⟩
        have h2 : (sInf C)ᶜᶜ ≤ kᶜᶜ := compl_anti (compl_anti hkj)
        rwa [hkreg] at h2
      calc jᶜᶜ = (sInf C)ᶜᶜ := congrArg (fun t : Nucleus L => tᶜᶜ) hj
        _ ≤ sInf C := hs
        _ = j := hj.symm
    · rw [← himp_bot, le_himp_iff]
      calc j ⊓ jᶜ = j ⊓ (j ⇨ ⊥) := by rw [← himp_bot]
        _ ≤ ⊥ := inf_himp_le
