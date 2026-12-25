import OMAStatements.S_mo_93626
import Mathlib

open OMA.S_mo_93626

theorem OMA.solution : type_of% @OMA.S_mo_93626.main := by
  intro F _ D hD
  have one : D 1 = 0 := by
    have h := hD 1 1
    simp at h
    exact h
  have shift (a b u : F) (hu : u ≠ 0) :
      miura D a b = miura D (a + u⁻¹) (b - u⁻¹) ↔
        D u = (b - a) * u - 1 := by
    have hi := mul_inv_cancel₀ hu
    have h := hD u u⁻¹
    rw [hi, one] at h
    have hd : D u⁻¹ = -(D u * (u⁻¹)^2) := by
      linear_combination -u⁻¹ * h - D u⁻¹ * hi
    simp only [miura, Prod.mk.injEq, neg_inj, map_sub, hd]
    constructor
    · rintro ⟨_, e⟩
      apply mul_right_cancel₀ (pow_ne_zero 2 (inv_ne_zero hu))
      linear_combination e - (b - a) * u⁻¹ * hi
    · intro e
      refine ⟨by ring, ?_⟩
      linear_combination (u⁻¹)^2 * e + (b - a) * u⁻¹ * hi
  constructor
  · intro a b c d
    constructor
    · intro h
      have s : a + b = c + d := neg_injective (congrArg Prod.fst h)
      by_cases hc : c = a
      · exact Or.inl ⟨hc, by rw [hc] at s; exact (add_left_cancel s).symm⟩
      have hu := inv_ne_zero (sub_ne_zero.mpr hc)
      have ec : c = a + ((c - a)⁻¹)⁻¹ := by rw [inv_inv]; ring
      have ed : d = b - ((c - a)⁻¹)⁻¹ := by rw [inv_inv]; linear_combination -s
      refine Or.inr ⟨_, hu, (shift a b _ hu).mp ?_, ec, ed⟩
      rw [← ec, ← ed]
      exact h
    · rintro (⟨rfl, rfl⟩ | ⟨u, hu, e, rfl, rfl⟩)
      · rfl
      · exact (shift a b u hu).mpr e
  · intro t ht dt a b c d _ hb _ hd
    simp only [miura, Prod.mk.injEq, neg_inj, hD b t, hD d t, hb, hd, dt]
    constructor
    · rintro ⟨e, f⟩
      have s : a + b = c + d := by
        apply mul_right_cancel₀ ht
        simpa only [add_mul] using e
      have p : (c - a) * (c - b + 1) = 0 := by
        apply mul_right_cancel₀ (pow_ne_zero 2 ht)
        linear_combination f - (c + 1) * t^2 * s
      rcases mul_eq_zero.mp p with h | h
      · left
        constructor
        · exact sub_eq_zero.mp h
        · linear_combination -s - h
      · right
        constructor
        · linear_combination h
        · linear_combination -s - h
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> constructor <;> ring
