import OMAStatements.S_mo_93626
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open OMA.S_mo_93626

theorem OMA.solution : type_of% @OMA.S_mo_93626.main := by
  intro F _ D hD
  have h1 : D 1 = 0 := by
    have h := hD 1 1
    rw [one_mul, mul_one, one_mul] at h
    linear_combination -h
  have ric (a b f : F) (hf : f ≠ 0) :
      miura D a b = miura D (a + f) (b - f) ↔
        D f⁻¹ = (b - a) * f⁻¹ - 1 := by
    have h := hD f f⁻¹
    rw [mul_inv_cancel₀ hf, h1] at h
    have hp : D f + f^2 * D f⁻¹ = 0 := by
      have hi := mul_inv_cancel₀ hf
      linear_combination -f * h - D f * hi
    simp only [miura, Prod.mk.injEq, neg_inj, map_sub]
    constructor
    · rintro ⟨_, he⟩
      apply mul_left_cancel₀ (pow_ne_zero 2 hf)
      have hi := mul_inv_cancel₀ hf
      linear_combination hp + he - (b - a) * f * hi
    · intro he
      constructor
      · ring
      · have hi := mul_inv_cancel₀ hf
        linear_combination f^2 * he - hp + (b - a) * f * hi
  constructor
  · intro a b c d
    constructor
    · intro h
      have hs := congrArg Prod.fst h
      simp only [miura, neg_inj] at hs
      by_cases hc : c = a
      · exact Or.inl ⟨hc, by linear_combination -hs - hc⟩
      have hf := sub_ne_zero.mpr hc
      have hd : d = b - (c - a) := by linear_combination -hs
      refine Or.inr ⟨(c - a)⁻¹, inv_ne_zero hf, (ric a b _ hf).mp ?_, ?_, ?_⟩
      · rw [show a + (c - a) = c by ring, ← hd]
        exact h
      · rw [inv_inv]; ring
      · rwa [inv_inv]
    · rintro (⟨rfl, rfl⟩ | ⟨u, hu, he, rfl, rfl⟩)
      · rfl
      · apply (ric a b _ (inv_ne_zero hu)).mpr
        rwa [inv_inv]
  · intro t ht hdt a b c d _ hb _ hd
    simp only [miura, Prod.mk.injEq, neg_inj, hD b t, hD d t, hb, hd, hdt]
    constructor
    · rintro ⟨hs, hp⟩
      have s : a + b = c + d := by
        apply mul_right_cancel₀ ht
        simpa only [add_mul] using hs
      have p : a*b + b = c*d + d := by
        apply mul_right_cancel₀ (pow_ne_zero 2 ht)
        linear_combination hp
      have h : (d - b) * (d - (a + 1)) = 0 := by
        linear_combination p - d * s
      rcases mul_eq_zero.mp h with h | h
      · left
        exact ⟨by linear_combination -s - h, sub_eq_zero.mp h⟩
      · right
        exact ⟨by linear_combination -s - h, sub_eq_zero.mp h⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> constructor <;> ring
