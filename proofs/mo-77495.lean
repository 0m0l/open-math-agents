import OMAStatements.S_mo_77495
import Mathlib

namespace OMA.S_mo_77495

open FirstOrder Language

private theorem stopped {q a b : ℕ} (M : Machine q) (hab : a ≤ b)
    (h : (run M a).isNone = true) : (run M b).isNone = true := by
  induction b, hab using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    have hn : run M n = none := Option.isNone_iff_eq_none.mp ih
    simp [run, hn]

private theorem exists_good (q : ℕ) : ∃ b, good q b := by
  classical
  let t (M : Machine q) := if h : Halts M then Nat.find h else 0
  let B := max 1 (Finset.univ.sup t)
  refine ⟨B, le_max_left .., fun M h => ?_⟩
  have ht : t M ≤ B := (Finset.le_sup (f := t) (Finset.mem_univ M)).trans (le_max_right ..)
  have he : t M = Nat.find h := dif_pos h
  exact stopped M ht (he ▸ Nat.find_spec h)

private theorem models_iff (q : ℕ) (X : Type*) :
    Models q X ↔ ∀ b, good q b → Cardinal.mk X ≤ b := by
  letI : Language.empty.Structure X := Language.emptyStructure
  change (X ⊨ theory q) ↔ _
  have hcut (b : ℕ) : (X ⊨ cutoff b) ↔ Cardinal.mk X ≤ b := by
    simp [cutoff, Cardinal.natCast_add_one_le_iff]
  constructor
  · intro h b hb
    exact (hcut b).mp ((Theory.model_iff _).mp h _ ⟨b, hb, rfl⟩)
  · intro h
    apply (Theory.model_iff _).mpr
    rintro _ ⟨b, hb, rfl⟩
    exact (hcut b).mpr (h b hb)

private theorem spectrum (q : ℕ) :
    ∃ B : ℕ, good q B ∧ (∀ X : Type, Models q X ↔ Cardinal.mk X ≤ B) := by
  classical
  let B := Nat.find (exists_good q)
  have hB : good q B := Nat.find_spec (exists_good q)
  refine ⟨B, hB, fun X => ⟨fun h => (models_iff q X).mp h B hB, fun h => ?_⟩⟩
  refine (models_iff q X).mpr (fun b hb => h.trans ?_)
  exact_mod_cast (Nat.find_min' (exists_good q) hb)

private theorem bound_iff (q b : ℕ) :
    (∀ X : Type, Models q X → Cardinal.mk X ≤ b) ↔ good q b := by
  obtain ⟨B, hB, hX⟩ := spectrum q
  constructor
  · intro h
    have hm : Models q (Fin B) := (hX _).mpr (by simp)
    have hle : B ≤ b := by simpa using h (Fin B) hm
    exact ⟨hB.1.trans hle, fun M hM => stopped M hle (hB.2 M hM)⟩
  · exact fun hb X hX => (models_iff q X).mp hX b hb

end OMA.S_mo_77495

open OMA.S_mo_77495 in
theorem OMA.solution : type_of% @OMA.S_mo_77495.main := by
  constructor
  · intro q
    obtain ⟨B, hB, hX⟩ := spectrum q
    refine ⟨(hX _).mpr ?_, ⟨B, hB.1, (hX _).mpr (by simp), hX⟩, ?_, bound_iff q⟩
    · simpa using hB.1
    · intro X h
      exact Cardinal.mk_lt_aleph0_iff.mp (((hX _).mp h).trans_lt (Cardinal.natCast_lt_aleph0 (n := B)))
  · intro b h M
    exact ⟨((bound_iff 7909 b).mp h).2 M, fun hb => ⟨b, hb⟩⟩
