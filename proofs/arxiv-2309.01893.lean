import OMAStatements.S_arxiv_2309_01893
import Mathlib

namespace P230901893
open Set

theorem inc_case (f : ℝ × ℝ → ℝ) (g₁ g₂ : ℝ → ℝ) (x₁ x₂ y₁ y₂ : ℝ)
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (hf : Continuous f)
    (hc1 : ContinuousOn g₁ (Icc y₁ y₂)) (hc2 : ContinuousOn g₂ (Icc x₁ x₂))
    (hm1 : StrictMonoOn g₁ (Icc y₁ y₂)) (hm2 : StrictMonoOn g₂ (Icc x₁ x₂))
    (e1 : g₁ y₁ = g₂ x₁) (e2 : g₁ y₂ = g₂ x₂) (hs : f (x₁, y₁) * f (x₂, y₂) < 0) :
    ∃ x ∈ Ioo x₁ x₂, ∃ y ∈ Ioo y₁ y₂, f (x, y) = 0 ∧ g₂ x - g₁ y = 0 := by
  have hyl : y₁ ∈ Icc y₁ y₂ := left_mem_Icc.2 hy
  have hyr : y₂ ∈ Icc y₁ y₂ := right_mem_Icc.2 hy
  have hxl : x₁ ∈ Icc x₁ x₂ := left_mem_Icc.2 hx
  have hxr : x₂ ∈ Icc x₁ x₂ := right_mem_Icc.2 hx
  have mem1 : ∀ y : Icc y₁ y₂, g₁ y ∈ Icc (g₁ y₁) (g₁ y₂) := fun y =>
    ⟨hm1.monotoneOn hyl y.2 y.2.1, hm1.monotoneOn y.2 hyr y.2.2⟩
  have mem2 : ∀ x : Icc x₁ x₂, g₂ x ∈ Icc (g₁ y₁) (g₁ y₂) := fun x => by
    rw [e1, e2]
    exact ⟨hm2.monotoneOn hxl x.2 x.2.1, hm2.monotoneOn x.2 hxr x.2.2⟩
  let F1 : Icc y₁ y₂ → Icc (g₁ y₁) (g₁ y₂) := fun y => ⟨g₁ y, mem1 y⟩
  let F2 : Icc x₁ x₂ → Icc (g₁ y₁) (g₁ y₂) := fun x => ⟨g₂ x, mem2 x⟩
  have sm1 : StrictMono F1 := fun a b hab => hm1 a.2 b.2 hab
  have sm2 : StrictMono F2 := fun a b hab => hm2 a.2 b.2 hab
  have su1 : Function.Surjective F1 := by
    rintro ⟨c, hc'⟩
    obtain ⟨y, hy', hyc⟩ := intermediate_value_Icc hy hc1 hc'
    exact ⟨⟨y, hy'⟩, Subtype.ext hyc⟩
  have su2 : Function.Surjective F2 := by
    rintro ⟨c, hc'⟩
    rw [e1, e2] at hc'
    obtain ⟨x, hx', hxc⟩ := intermediate_value_Icc hx hc2 hc'
    exact ⟨⟨x, hx'⟩, Subtype.ext hxc⟩
  let G1 := StrictMono.orderIsoOfSurjective F1 sm1 su1
  let G2 := StrictMono.orderIsoOfSurjective F2 sm2 su2
  let H : Icc x₁ x₂ → Icc y₁ y₂ := fun t => G1.symm (G2 t)
  have Hc : Continuous H := G1.symm.continuous.comp G2.continuous
  have Hinj : Function.Injective H := G1.symm.injective.comp G2.injective
  have HG : ∀ t, g₁ (H t) = g₂ t := by
    intro t
    have := G1.apply_symm_apply (G2 t)
    exact congrArg Subtype.val this
  let a : Icc x₁ x₂ := ⟨x₁, hxl⟩
  let b : Icc x₁ x₂ := ⟨x₂, hxr⟩
  have Ha : H a = ⟨y₁, hyl⟩ := by
    have : G2 a = G1 ⟨y₁, hyl⟩ := Subtype.ext e1.symm
    show G1.symm (G2 a) = _
    rw [this, OrderIso.symm_apply_apply]
  have Hb : H b = ⟨y₂, hyr⟩ := by
    have : G2 b = G1 ⟨y₂, hyr⟩ := Subtype.ext e2.symm
    show G1.symm (G2 b) = _
    rw [this, OrderIso.symm_apply_apply]
  let φ : Icc x₁ x₂ → ℝ := fun t => f ((t : ℝ), ((H t) : ℝ))
  have φc : Continuous φ :=
    hf.comp (continuous_subtype_val.prodMk (continuous_subtype_val.comp Hc))
  have φa : φ a = f (x₁, y₁) := by
    show f (x₁, ((H a : Icc y₁ y₂) : ℝ)) = _
    rw [Ha]
  have φb : φ b = f (x₂, y₂) := by
    show f (x₂, ((H b : Icc y₁ y₂) : ℝ)) = _
    rw [Hb]
  rw [← φa, ← φb] at hs
  have : PreconnectedSpace (Icc x₁ x₂) := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨t, ht⟩ : ∃ t, φ t = 0 := by
    by_cases hpos : φ a ≤ 0
    · have hb : 0 ≤ φ b := by nlinarith
      exact intermediate_value_univ a b φc ⟨hpos, hb⟩
    · have hb : φ b ≤ 0 := by nlinarith
      exact intermediate_value_univ b a φc ⟨hb, le_of_lt (not_le.1 hpos)⟩
  have hta : t ≠ a := fun h => by
    rw [h] at ht
    rw [ht, zero_mul] at hs
    exact lt_irrefl _ hs
  have htb : t ≠ b := fun h => by
    rw [h] at ht
    rw [ht, mul_zero] at hs
    exact lt_irrefl _ hs
  refine ⟨t, ⟨lt_of_le_of_ne t.2.1 (fun h => hta (Subtype.ext h.symm)),
    lt_of_le_of_ne t.2.2 (fun h => htb (Subtype.ext h))⟩, H t,
    ⟨lt_of_le_of_ne (H t).2.1 (fun h => hta (Hinj ((Subtype.ext h.symm).trans Ha.symm))),
      lt_of_le_of_ne (H t).2.2 (fun h => htb (Hinj ((Subtype.ext h).trans Hb.symm)))⟩,
    ht, by rw [HG t, sub_self]⟩

end P230901893

open Set P230901893 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01893.main := by
  intro f g₁ g₂ x₁ x₂ y₁ y₂ hx hy hf hc1 hc2 hm1 hm2 e1 e2 hs
  have hyl : y₁ ∈ Icc y₁ y₂ := left_mem_Icc.2 hy
  have hyr : y₂ ∈ Icc y₁ y₂ := right_mem_Icc.2 hy
  have hxl : x₁ ∈ Icc x₁ x₂ := left_mem_Icc.2 hx
  have hxr : x₂ ∈ Icc x₁ x₂ := right_mem_Icc.2 hx
  rcases hm1 with hm1 | hm1 <;> rcases hm2 with hm2 | hm2
  · exact inc_case f g₁ g₂ x₁ x₂ y₁ y₂ hx hy hf hc1 hc2 hm1 hm2 e1 e2 hs
  · exfalso
    rcases eq_or_lt_of_le hx with hxe | hxlt
    · subst hxe
      rcases eq_or_lt_of_le hy with hye | hylt
      · subst hye
        nlinarith [mul_self_nonneg (f (x₁, y₁))]
      · have := hm1 hyl hyr hylt
        linarith
    · have h2 := hm2 hxl hxr hxlt
      rcases eq_or_lt_of_le hy with hye | hylt
      · subst hye
        linarith
      · have := hm1 hyl hyr hylt
        linarith
  · exfalso
    rcases eq_or_lt_of_le hx with hxe | hxlt
    · subst hxe
      rcases eq_or_lt_of_le hy with hye | hylt
      · subst hye
        nlinarith [mul_self_nonneg (f (x₁, y₁))]
      · have := hm1 hyl hyr hylt
        linarith
    · have h2 := hm2 hxl hxr hxlt
      rcases eq_or_lt_of_le hy with hye | hylt
      · subst hye
        linarith
      · have := hm1 hyl hyr hylt
        linarith
  · obtain ⟨x, hx', y, hy', h1, h2⟩ := inc_case f (fun y => -g₁ y) (fun x => -g₂ x)
      x₁ x₂ y₁ y₂ hx hy hf hc1.neg hc2.neg hm1.neg hm2.neg (by simp [e1]) (by simp [e2]) hs
    exact ⟨x, hx', y, hy', h1, by linarith⟩
