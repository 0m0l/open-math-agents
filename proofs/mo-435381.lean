import OMAStatements.S_mo_435381
import Mathlib.Logic.Equiv.List
import Mathlib.Data.Countable.Basic

open OMA.S_mo_435381

namespace OMA.P_mo_435381

theorem common (c₁ c₂ : Cond) (hs : c₁.stem = c₂.stem) :
    ∃ c : Cond, c.stem = c₁.stem ∧ le c c₁ ∧ le c c₂ := by
  classical
  let ext : NonemptyStr → NonemptyStr := fun σ =>
    if ∃ b, (σ, b) ∈ c₁.stem then c₁.ext σ
    else
      ⟨(c₁.ext σ).1 ++ (c₂.ext ⟨σ.1 ++ (c₁.ext σ).1, by simp [σ.2]⟩).1,
        by simp [(c₁.ext σ).2]⟩
  let c : Cond := ⟨c₁.stem, ext, fun σ b hb => by
    have h : ∃ b, (σ, b) ∈ c₁.stem := ⟨b, hb⟩
    simpa only [ext, if_pos h] using c₁.extends_stem σ b hb⟩
  refine ⟨c, rfl, ⟨fun _ h => h, ?_⟩, ⟨?_, ?_⟩⟩
  · intro σ
    change ∃ η θ : List ℕ, (ext σ).1 =
      η ++ (c₁.ext ⟨σ.1 ++ η, by simp [σ.2]⟩).1 ++ θ
    by_cases h : ∃ b, (σ, b) ∈ c₁.stem
    · exact ⟨[], [], by simp only [ext, if_pos h, List.nil_append, List.append_nil]⟩
    · exact ⟨[], (c₂.ext ⟨σ.1 ++ (c₁.ext σ).1, by simp [σ.2]⟩).1,
        by simp only [ext, if_neg h, List.nil_append, List.append_nil]⟩
  · rw [← hs]
  · intro σ
    change ∃ η θ : List ℕ, (ext σ).1 =
      η ++ (c₂.ext ⟨σ.1 ++ η, by simp [σ.2]⟩).1 ++ θ
    by_cases h : ∃ b, (σ, b) ∈ c₁.stem
    · obtain ⟨b, hb⟩ := show ∃ b, (σ, b) ∈ c₁.stem from h
      have he : c₁.ext σ = c₂.ext σ :=
        (c₁.extends_stem σ b hb).trans (c₂.extends_stem σ b (hs ▸ hb)).symm
      exact ⟨[], [], by simp only [ext, if_pos h, List.nil_append, List.append_nil, he]⟩
    · exact ⟨(c₁.ext σ).1, [], by simp only [ext, if_neg h, List.append_nil]⟩

end OMA.P_mo_435381

open OMA.P_mo_435381

theorem OMA.solution : type_of% @OMA.S_mo_435381.main := by
  refine ⟨?_, ?_, common, ?_⟩
  · intro c
    exact ⟨fun _ h => h, fun σ => ⟨[], [], by simp⟩⟩
  · intro c₁ c₂ c₃ h₁₂ h₂₃
    refine ⟨fun _ h => h₁₂.1 (h₂₃.1 h), ?_⟩
    intro σ
    obtain ⟨η₁, θ₁, h₁⟩ := h₁₂.2 σ
    obtain ⟨η₂, θ₂, h₂⟩ := h₂₃.2 ⟨σ.1 ++ η₁, by simp [σ.2]⟩
    refine ⟨η₁ ++ η₂, θ₂ ++ θ₁, ?_⟩
    simpa only [List.append_assoc] using
      h₁.trans (congrArg (fun x : List ℕ => η₁ ++ x ++ θ₁) h₂)
  · obtain ⟨encode, hinj⟩ :=
      Countable.exists_injective_nat (Finset (NonemptyStr × NonemptyStr))
    refine ⟨fun c => encode c.stem, ?_⟩
    intro c₁ c₂ h
    obtain ⟨c, _, hc₁, hc₂⟩ := common c₁ c₂ (hinj h)
    exact ⟨c, hc₁, hc₂⟩
