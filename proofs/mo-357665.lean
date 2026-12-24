import OMAStatements.S_mo_357665
import Mathlib

/-!
Part 1: the slice `{i} × H` is open in `ι × H` and homeomorphic to `H`.
Part 2: if `ι × H` were homeomorphic to an open `U ⊆ H`, the images of the slices would be
pairwise disjoint nonempty open subsets of `H`, each meeting the dense set `D`; this gives an
injection `ι → D`, contradicting `#D = κ < #ι`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_357665.main := by
  intro H _ _ κ ⟨D, hD, hDk⟩ ι _ _ hκ
  refine ⟨fun x => ?_, ?_⟩
  · refine ⟨Prod.fst ⁻¹' {x.1}, (isOpen_discrete _).preimage continuous_fst, rfl, ⟨?_⟩⟩
    exact
      { toFun := fun p => p.1.2
        invFun := fun h => ⟨(x.1, h), rfl⟩
        left_inv := fun p => Subtype.ext (Prod.ext p.2.symm rfl)
        right_inv := fun _ => rfl
        continuous_toFun := continuous_snd.comp continuous_subtype_val
        continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _ }
  · rintro ⟨U, hU, ⟨e⟩⟩
    obtain ⟨h0⟩ := ‹Nonempty H›
    have hV : ∀ i : ι, ((Subtype.val '' (e '' (Prod.fst ⁻¹' {i}))) ∩ D).Nonempty := by
      intro i
      exact hD.inter_open_nonempty _
        (hU.isOpenMap_subtype_val _ (e.isOpenMap _ ((isOpen_discrete _).preimage continuous_fst)))
        ⟨_, ⟨_, ⟨(i, h0), rfl, rfl⟩, rfl⟩⟩
    choose f hf using hV
    have hinj : Function.Injective (fun i => (⟨f i, (hf i).2⟩ : D)) := by
      intro i j hij
      have h1 : f i = f j := congrArg Subtype.val hij
      obtain ⟨_, ⟨p, hp, rfl⟩, hpi⟩ := (hf i).1
      obtain ⟨_, ⟨q, hq, rfl⟩, hqj⟩ := (hf j).1
      have hpq : p = q := e.injective (Subtype.ext (hpi.trans (h1.trans hqj.symm)))
      exact (hp : p.1 = i).symm.trans ((congrArg Prod.fst hpq).trans hq)
    have hle := Cardinal.mk_le_of_injective hinj
    rw [hDk] at hle
    exact absurd hκ (not_lt.mpr hle)
