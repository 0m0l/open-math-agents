import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

namespace OMA.S_mo_484201

inductive IsElementaryAt : (ℂ → ℂ) → ℂ → Prop
  | const (c : ℂ) (z₀ : ℂ) : IsElementaryAt (fun _ => c) z₀
  | id (z₀ : ℂ) : IsElementaryAt (fun z => z) z₀
  | exp (z₀ : ℂ) : IsElementaryAt Complex.exp z₀
  | log {z₀ : ℂ} (hz₀ : z₀ ∈ Complex.slitPlane) : IsElementaryAt Complex.log z₀
  | add {g h : ℂ → ℂ} {z₀ : ℂ} :
      IsElementaryAt g z₀ → IsElementaryAt h z₀ → IsElementaryAt (fun z => g z + h z) z₀
  | sub {g h : ℂ → ℂ} {z₀ : ℂ} :
      IsElementaryAt g z₀ → IsElementaryAt h z₀ → IsElementaryAt (fun z => g z - h z) z₀
  | mul {g h : ℂ → ℂ} {z₀ : ℂ} :
      IsElementaryAt g z₀ → IsElementaryAt h z₀ → IsElementaryAt (fun z => g z * h z) z₀
  | div {g h : ℂ → ℂ} {z₀ : ℂ} :
      IsElementaryAt g z₀ → IsElementaryAt h z₀ → h z₀ ≠ 0 →
        IsElementaryAt (fun z => g z / h z) z₀
  | comp {f g : ℂ → ℂ} {z₀ : ℂ} :
      IsElementaryAt f (g z₀) → IsElementaryAt g z₀ → IsElementaryAt (fun z => f (g z)) z₀
  | congr {g h : ℂ → ℂ} {z₀ : ℂ} :
      IsElementaryAt g z₀ → g =ᶠ[nhds z₀] h → IsElementaryAt h z₀

inductive IsElementary2At : (ℂ × ℂ → ℂ) → ℂ × ℂ → Prop
  | const (c : ℂ) (p₀ : ℂ × ℂ) : IsElementary2At (fun _ => c) p₀
  | fst (p₀ : ℂ × ℂ) : IsElementary2At Prod.fst p₀
  | snd (p₀ : ℂ × ℂ) : IsElementary2At Prod.snd p₀
  | add {f g : ℂ × ℂ → ℂ} {p₀ : ℂ × ℂ} :
      IsElementary2At f p₀ → IsElementary2At g p₀ → IsElementary2At (fun p => f p + g p) p₀
  | sub {f g : ℂ × ℂ → ℂ} {p₀ : ℂ × ℂ} :
      IsElementary2At f p₀ → IsElementary2At g p₀ → IsElementary2At (fun p => f p - g p) p₀
  | mul {f g : ℂ × ℂ → ℂ} {p₀ : ℂ × ℂ} :
      IsElementary2At f p₀ → IsElementary2At g p₀ → IsElementary2At (fun p => f p * g p) p₀
  | div {f g : ℂ × ℂ → ℂ} {p₀ : ℂ × ℂ} :
      IsElementary2At f p₀ → IsElementary2At g p₀ → g p₀ ≠ 0 →
        IsElementary2At (fun p => f p / g p) p₀
  | comp₁ {φ : ℂ → ℂ} {f : ℂ × ℂ → ℂ} {p₀ : ℂ × ℂ} :
      IsElementaryAt φ (f p₀) → IsElementary2At f p₀ → IsElementary2At (fun p => φ (f p)) p₀
  | congr {f g : ℂ × ℂ → ℂ} {p₀ : ℂ × ℂ} :
      IsElementary2At f p₀ → f =ᶠ[nhds p₀] g → IsElementary2At g p₀

def IsElementaryAnalytic (g : ℂ → ℂ) : Prop :=
  ∃ h : ℂ → ℂ, h =ᶠ[nhds 0] g ∧
    ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧ (0 : ℂ) ∈ U ∧
      AnalyticOnNhd ℂ h U ∧ ∃ z₁ ∈ U, IsElementaryAt h z₁

def IsElementary2Analytic (f : ℂ × ℂ → ℂ) : Prop :=
  ∃ h : ℂ × ℂ → ℂ, h =ᶠ[nhds (0, 0)] f ∧
    ∃ U : Set (ℂ × ℂ), IsOpen U ∧ IsPreconnected U ∧ ((0 : ℂ), (0 : ℂ)) ∈ U ∧
      AnalyticOnNhd ℂ h U ∧ ∃ p₁ ∈ U, IsElementary2At h p₁

def IsPicardSeq (f : ℂ × ℂ → ℂ) (φ : ℕ → ℂ → ℂ) : Prop :=
  (φ 0 =ᶠ[nhds 0] fun _ => (0 : ℂ)) ∧
    ∀ k : ℕ, φ (k + 1) 0 = 0 ∧ ∀ᶠ t in nhds 0, HasDerivAt (φ (k + 1)) (f (t, φ k t)) t

theorem main :
    ∀ n : ℕ, (∃ (f : ℂ × ℂ → ℂ) (φ : ℕ → ℂ → ℂ), IsElementary2Analytic f ∧ IsPicardSeq f φ ∧
      (∀ k < n, IsElementaryAnalytic (φ k)) ∧
      ¬ IsElementaryAnalytic (φ n)) ↔ 1 ≤ n := by
  sorry

end OMA.S_mo_484201
