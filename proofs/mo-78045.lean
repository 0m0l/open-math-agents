import OMAStatements.S_mo_78045
import Mathlib
namespace OMA_H_O
open OMA.S_mo_78045
variable {P H : Type} [Group P] [NormedAddCommGroup H] [NormedSpace ℂ H]

lemma selfneg {x : H} (h : x = -x) : x = 0 := by
  have h2 : (2:ℂ) • x = 0 := by
    rw [two_smul]; nth_rewrite 2 [h]; simp
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

lemma struct (ρ : P →* (H →L[ℂ] H)) (T : (H × H) →L[ℂ] (H × H)) : IndComm ρ T ↔ ∃ A B, Inter ρ A ∧ Inter ρ B ∧
        ∀ x y, T (x,y) = (A x,B y) := by
  constructor
  · rintro ⟨h1, h2⟩
    have e1 : ∀ x, (T (x,0)).2 = 0 := by
      intro x
      have h := congrArg Prod.snd (h2 x 0)
      rw [neg_zero] at h
      exact selfneg h
    have e2 : ∀ y, (T (0,y)).1 = 0 := by
      intro y
      have h := congrArg Prod.fst (h2 0 y)
      have h3 : ((0:H), -y) = -((0:H), y) := by simp
      rw [h3, map_neg] at h
      exact selfneg h.symm
    refine ⟨(ContinuousLinearMap.fst ℂ H H).comp (T.comp (ContinuousLinearMap.inl ℂ H H)),
      (ContinuousLinearMap.snd ℂ H H).comp (T.comp (ContinuousLinearMap.inr ℂ H H)), ?_, ?_, ?_⟩
    · intro p x
      have h := congrArg Prod.fst (h1 p x 0)
      rw [map_zero] at h
      exact h
    · intro p x
      have h := congrArg Prod.snd (h1 p 0 x)
      rw [map_zero] at h
      exact h
    · intro x y
      have h3 : (x, y) = (x, (0:H)) + ((0:H), y) := by simp
      rw [h3, map_add]
      apply Prod.ext
      · show (T (x,0)).1 + (T (0,y)).1 = (T (x,0)).1
        rw [e2, add_zero]
      · show (T (x,0)).2 + (T (0,y)).2 = (T (0,y)).2
        rw [e1, zero_add]
  · rintro ⟨A, B, hA, hB, h⟩
    refine ⟨?_, ?_⟩
    · intro p x y
      rw [h, h, hA, hB]
    · intro x y
      rw [h, h, map_neg]

lemma cen (ρ : P →* (H →L[ℂ] H)) (hf : ∀ T, Central (Inter ρ) T → ∃ c : ℂ, ∀ x, T x = c • x)
    (T : (H × H) →L[ℂ] (H × H)) : Central (IndComm ρ) T ↔ ∃ a b : ℂ, ∀ x y, T (x,y) = (a • x,b • y) := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨A, B, hA, hB, h⟩ := (struct ρ T).1 h1
    have key : ∀ S : H →L[ℂ] H, Inter ρ S → ∀ x y, (A (S x), B (S y)) = (S (A x), S (B y)) := by
      intro S hS x y
      have h3 := h2 (S.prodMap S) ((struct ρ _).2 ⟨S, S, hS, hS, fun _ _ => rfl⟩) (x, y)
      have h4 : (S.prodMap S) (x, y) = (S x, S y) := rfl
      rw [h4, h, h] at h3
      exact h3
    obtain ⟨a, ha⟩ := hf A ⟨hA, fun S hS x => congrArg Prod.fst (key S hS x x)⟩
    obtain ⟨b, hb⟩ := hf B ⟨hB, fun S hS x => congrArg Prod.snd (key S hS x x)⟩
    exact ⟨a, b, fun x y => by rw [h, ha, hb]⟩
  · rintro ⟨a, b, h⟩
    refine ⟨(struct ρ T).2 ⟨a • ContinuousLinearMap.id ℂ H, b • ContinuousLinearMap.id ℂ H, ?_, ?_, ?_⟩, ?_⟩
    · intro p x; simp
    · intro p x; simp
    · intro x y; rw [h]; rfl
    · rintro S hS ⟨x, y⟩
      obtain ⟨A, B, -, -, h'⟩ := (struct ρ S).1 hS
      rw [h', h, h, h', map_smul, map_smul]
end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_78045.main := by
  intro P H _ _ _ _ ρ hf
  refine ⟨⟨?_, ?_⟩, OMA_H_O.struct ρ, OMA_H_O.cen ρ hf, ?_⟩
  · rintro ⟨x, y⟩ ⟨u, v⟩ h
    have h1 : x + y = u + v := congrArg Prod.fst h
    have h2 : x - y = u - v := congrArg Prod.snd h
    apply Prod.ext
    · show x = u
      linear_combination (norm := module) (1/2:ℂ) • h1 + (1/2:ℂ) • h2
    · show y = v
      linear_combination (norm := module) (1/2:ℂ) • h1 - (1/2:ℂ) • h2
  · rintro ⟨u, v⟩
    refine ⟨((1/2:ℂ) • (u + v), (1/2:ℂ) • (u - v)), ?_⟩
    apply Prod.ext
    · show (1/2:ℂ) • (u + v) + (1/2:ℂ) • (u - v) = u
      module
    · show (1/2:ℂ) • (u + v) - (1/2:ℂ) • (u - v) = v
      module
  · refine ⟨(ContinuousLinearMap.id ℂ H).prodMap 0, (OMA_H_O.cen ρ hf _).2 ⟨1, 0, ?_⟩, ?_⟩
    · intro x y; simp
    · rintro ⟨c, hc⟩
      obtain ⟨x, hx⟩ := exists_ne (0:H)
      have h1 : x = c • x := congrArg Prod.fst (hc (x, 0))
      have h2 : (0:H) = c • x := congrArg Prod.snd (hc (0, x))
      exact hx (h1.trans h2.symm)
