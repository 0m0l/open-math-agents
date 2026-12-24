import OMAStatements.S_mo_218083
import Mathlib
/-- `f` is injective (a divisor whose pullback is principal is principal), and every torsion class
of `A` lies in the image of `f`: if `lʲ D` is principal then `D - pull (push D)` is killed by `lʲ`,
hence zero. So `f` restricts to bijections on the torsion levels and the tower map is bijective. -/
theorem OMA.solution : type_of% @OMA.S_mo_218083.main := by
  intro X Y K A B _ _ l hl dx dy px py s push pull f hpx hpy hkx hky hpush hpull hd hpd hf
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    obtain ⟨D, rfl⟩ := hpy b
    rw [hf] at hb
    obtain ⟨r, hr⟩ := (hkx _).mp hb
    apply (hky D).mpr
    refine ⟨r, ?_⟩
    ext y
    rw [← hpull D y, hr, hd]
  have hsurj : ∀ (a : A) (j : ℕ), (l ^ j) • a = 0 → ∃ b, f b = a := by
    intro a j ha
    obtain ⟨D, rfl⟩ := hpx a
    rw [← map_nsmul] at ha
    obtain ⟨r, hr⟩ := (hkx _).mp ha
    have hpd' : push (dx r) = dy r := by
      ext y; rw [hpush, hd]
    have hE : (l ^ j) • (D - pull (push D)) = 0 := by
      rw [smul_sub, ← map_nsmul, ← map_nsmul, hr, hpd', hpd, sub_self]
    have hE0 : D - pull (push D) = 0 := by
      ext x
      have := congrArg (fun F : X →₀ ℤ => F x) hE
      simp only [Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply, nsmul_eq_mul] at this
      simp only [Finsupp.coe_sub, Pi.sub_apply, Nat.cast_pow, mul_eq_zero, pow_eq_zero_iff', Nat.cast_eq_zero] at this
      rcases this with ⟨h0, _⟩ | h
      · omega
      · simpa using h
    refine ⟨py (push D), ?_⟩
    rw [hf, ← sub_eq_zero.mp hE0]
  constructor
  · intro u w huw
    apply Subtype.ext
    funext j
    apply hinj
    exact congrArg (fun z : OMA.S_mo_218083.Tower l A => z.val j) huw
  · intro u
    choose b hb using fun j => hsurj (u.val j) j (u.property.1 j)
    refine ⟨⟨b, fun j => ?_, fun j => ?_⟩, ?_⟩
    · apply hinj; rw [map_nsmul, hb, u.property.1 j, map_zero]
    · apply hinj; rw [map_nsmul, hb, hb, u.property.2 j]
    · apply Subtype.ext
      funext j
      exact hb j
