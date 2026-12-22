import OMAStatements.S_mo_429624
import Mathlib.Data.Int.Basic

open OMA.S_mo_429624

theorem OMA.solution : type_of% @OMA.S_mo_429624.main := by
  intro C P D a b hab d₁ d₂ m hpos lies cl hcl regular hext
  have hba : (b, a) ≠ (a, b) := by
    intro h
    exact hab (congrArg Prod.snd h)
  have hpred :
      (fun x => ∃ d, incident a b lies d x ∧ degree d₁ d₂ m d ≤ 0) =
        exc a b := by
    funext x
    apply propext
    constructor
    · rintro ⟨d, hx, hd⟩
      cases d with
      | none => exact hx
      | some d =>
        have hp := hpos d
        change 2 * (d₁ d : Int) + 2 * (d₂ d : Int) + (m d : Int) ≤ 0 at hd
        omega
    · intro hx
      exact ⟨none, hx, by change (-1 : Int) ≤ 0; decide⟩
  have hF : cl (fun x => ∃ d, incident a b lies d x ∧ degree d₁ d₂ m d ≤ 0) =
      exc a b := hpred ▸ hcl
  dsimp only
  rw [hF]
  refine ⟨rfl, ⟨Sum.inl ⟨(b, a), hba⟩, id⟩, ?_, ?_⟩
  · rintro ⟨u, v⟩ huv hvu
    exact ⟨fun h => hvu (congrArg Prod.swap h),
      fun h => huv (congrArg Prod.swap h), rfl⟩
  · rintro ⟨f, hf, hmaps, hagree⟩
    exact hmaps (b, a) hba (hext f hf hagree (b, a) hba)
