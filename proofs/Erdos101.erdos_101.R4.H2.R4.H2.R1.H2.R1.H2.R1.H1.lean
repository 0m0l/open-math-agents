-- Credit: @longvvy
import OMAReductions.R_Erdos101_erdos_101_R4_H2_R4_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

/-!
Random-coloring (finite averaging) over whole vertical fibers of `W`:
every qualifying line meets four distinct abscissas including at least two full fibers,
so at least 1/16 of all 2-colorings of `W.image Prod.fst` put two points (including a full
fiber) into each color class.
-/

namespace Erdos101FiberColoring

open Finset

private theorem solve_H1 :
    OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro W T hT
  let X : Finset ℝ := W.image Prod.fst
  let col (c : ↥X → Bool) (x : ℝ) : Bool :=
    if hx : x ∈ X then c ⟨x, hx⟩ else false
  let A (c : ↥X → Bool) : Finset (ℝ × ℝ) := W.filter (fun z => col c z.1 = false)
  let B (c : ↥X → Bool) : Finset (ℝ × ℝ) := W.filter (fun z => col c z.1 = true)
  let Good (c : ↥X → Bool) (t : ℝ × ℝ) : Prop :=
    ∀ C ∈ [A c, B c],
      ∃ p ∈ C, ∃ q ∈ C, p.1 ≠ q.1 ∧
        (C.filter (fun u => u.1 = p.1)).card = 3 ∧
        p.2 = t.1 * p.1 + t.2 ∧ q.2 = t.1 * q.1 + t.2
  let S (c : ↥X → Bool) : Finset (ℝ × ℝ) := T.filter (fun t => Good c t)
  have hfiber_A : ∀ (c : ↥X → Bool) (p : ℝ × ℝ), p ∈ A c →
      (A c).filter (fun u => u.1 = p.1) = W.filter (fun u => u.1 = p.1) := by
    intro c p hp
    have hpc : col c p.1 = false := (Finset.mem_filter.mp hp).2
    ext u
    simp only [A, Finset.mem_filter]
    constructor
    · rintro ⟨⟨huW, _⟩, hup⟩; exact ⟨huW, hup⟩
    · rintro ⟨huW, hup⟩; exact ⟨⟨huW, hup ▸ hpc⟩, hup⟩
  have hfiber_B : ∀ (c : ↥X → Bool) (p : ℝ × ℝ), p ∈ B c →
      (B c).filter (fun u => u.1 = p.1) = W.filter (fun u => u.1 = p.1) := by
    intro c p hp
    have hpc : col c p.1 = true := (Finset.mem_filter.mp hp).2
    ext u
    simp only [B, Finset.mem_filter]
    constructor
    · rintro ⟨⟨huW, _⟩, hup⟩; exact ⟨huW, hup⟩
    · rintro ⟨huW, hup⟩; exact ⟨⟨huW, hup ▸ hpc⟩, hup⟩
  have hper_t : ∀ t ∈ T,
      Fintype.card (↥X → Bool) ≤ 16 * (Finset.univ.filter (fun c : ↥X → Bool => Good c t)).card := by
    intro t ht
    obtain ⟨hL4, hF2⟩ := hT t ht
    let L := W.filter (fun z => z.2 = t.1 * z.1 + t.2)
    let F := W.filter (fun z => z.2 = t.1 * z.1 + t.2 ∧ (W.filter (fun u => u.1 = z.1)).card = 3)
    have hFL : F ⊆ L := by
      intro z hz
      simp only [F, L, Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.1⟩
    change 2 ≤ F.card at hF2
    obtain ⟨p₁, hp₁F, p₂, hp₂F, hp₁₂⟩ := Finset.one_lt_card.mp (show 1 < F.card by omega)
    have hp₁L : p₁ ∈ L := hFL hp₁F
    have hp₂L : p₂ ∈ L := hFL hp₂F
    have hrem2 : 1 < ((L.erase p₁).erase p₂).card := by
      have hp₂_in : p₂ ∈ L.erase p₁ := Finset.mem_erase.mpr ⟨hp₁₂.symm, hp₂L⟩
      have h1 := Finset.card_erase_add_one hp₂_in
      have h2 := Finset.card_erase_add_one hp₁L
      change L.card = 4 at hL4
      omega
    obtain ⟨q₁, hq₁, q₂, hq₂, hq₁₂⟩ := Finset.one_lt_card.mp hrem2
    have hq₁L : q₁ ∈ L := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq₁)
    have hq₂L : q₂ ∈ L := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq₂)
    have hq₁_p₁ : q₁ ≠ p₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hq₁)
    have hq₁_p₂ : q₁ ≠ p₂ := Finset.ne_of_mem_erase hq₁
    have hq₂_p₁ : q₂ ≠ p₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hq₂)
    have hq₂_p₂ : q₂ ≠ p₂ := Finset.ne_of_mem_erase hq₂
    have hfst_ne : ∀ {u v : ℝ × ℝ}, u ∈ L → v ∈ L → u ≠ v → u.1 ≠ v.1 := by
      intro u v hu hv huv h1
      apply huv
      have hu2 : u.2 = t.1 * u.1 + t.2 := (Finset.mem_filter.mp hu).2
      have hv2 : v.2 = t.1 * v.1 + t.2 := (Finset.mem_filter.mp hv).2
      exact Prod.ext h1 (by rw [hu2, hv2, h1])
    have hp₁W : p₁ ∈ W := (Finset.mem_filter.mp hp₁L).1
    have hp₂W : p₂ ∈ W := (Finset.mem_filter.mp hp₂L).1
    have hq₁W : q₁ ∈ W := (Finset.mem_filter.mp hq₁L).1
    have hq₂W : q₂ ∈ W := (Finset.mem_filter.mp hq₂L).1
    let x₁ : ↥X := ⟨p₁.1, Finset.mem_image_of_mem Prod.fst hp₁W⟩
    let y₁ : ↥X := ⟨q₁.1, Finset.mem_image_of_mem Prod.fst hq₁W⟩
    let x₂ : ↥X := ⟨p₂.1, Finset.mem_image_of_mem Prod.fst hp₂W⟩
    let y₂ : ↥X := ⟨q₂.1, Finset.mem_image_of_mem Prod.fst hq₂W⟩
    have hx₁y₁ : x₁ ≠ y₁ := fun h => hfst_ne hp₁L hq₁L hq₁_p₁.symm (congrArg Subtype.val h)
    have hx₁x₂ : x₁ ≠ x₂ := fun h => hfst_ne hp₁L hp₂L hp₁₂ (congrArg Subtype.val h)
    have hx₁y₂ : x₁ ≠ y₂ := fun h => hfst_ne hp₁L hq₂L hq₂_p₁.symm (congrArg Subtype.val h)
    have hy₁x₂ : y₁ ≠ x₂ := fun h => hfst_ne hq₁L hp₂L hq₁_p₂ (congrArg Subtype.val h)
    have hy₁y₂ : y₁ ≠ y₂ := fun h => hfst_ne hq₁L hq₂L hq₁₂ (congrArg Subtype.val h)
    have hx₂y₂ : x₂ ≠ y₂ := fun h => hfst_ne hp₂L hq₂L hq₂_p₂.symm (congrArg Subtype.val h)
    let GoodC : Finset (↥X → Bool) :=
      Finset.univ.filter (fun c : ↥X → Bool =>
        c x₁ = false ∧ c y₁ = false ∧ c x₂ = true ∧ c y₂ = true)
    have hGoodC_sub : GoodC ⊆ Finset.univ.filter (fun c : ↥X → Bool => Good c t) := by
      intro c hc
      obtain ⟨hx₁c, hy₁c, hx₂c, hy₂c⟩ := (Finset.mem_filter.mp hc).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, ?_⟩
      intro C hC
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl
      · have hp₁A : p₁ ∈ A c := Finset.mem_filter.mpr ⟨hp₁W, by dsimp only [col]; rw [dif_pos x₁.2]; exact hx₁c⟩
        have hq₁A : q₁ ∈ A c := Finset.mem_filter.mpr ⟨hq₁W, by dsimp only [col]; rw [dif_pos y₁.2]; exact hy₁c⟩
        refine ⟨p₁, hp₁A, q₁, hq₁A, hfst_ne hp₁L hq₁L hq₁_p₁.symm, ?_,
          (Finset.mem_filter.mp hp₁L).2, (Finset.mem_filter.mp hq₁L).2⟩
        rw [hfiber_A c p₁ hp₁A]
        exact (Finset.mem_filter.mp hp₁F).2.2
      · have hp₂B : p₂ ∈ B c := Finset.mem_filter.mpr ⟨hp₂W, by dsimp only [col]; rw [dif_pos x₂.2]; exact hx₂c⟩
        have hq₂B : q₂ ∈ B c := Finset.mem_filter.mpr ⟨hq₂W, by dsimp only [col]; rw [dif_pos y₂.2]; exact hy₂c⟩
        refine ⟨p₂, hp₂B, q₂, hq₂B, hfst_ne hp₂L hq₂L hq₂_p₂.symm, ?_,
          (Finset.mem_filter.mp hp₂L).2, (Finset.mem_filter.mp hq₂L).2⟩
        rw [hfiber_B c p₂ hp₂B]
        exact (Finset.mem_filter.mp hp₂F).2.2
    let Q : Finset (↥X) := {x₁, y₁, x₂, y₂}
    have hQ_card : Q.card = 4 := by
      simp [Q, hx₁y₁, hx₁x₂, hx₁y₂, hy₁x₂, hy₁y₂, hx₂y₂]
    let Ψ : (↥X → Bool) × (↥Q → Bool) → (↥X → Bool) :=
      fun cg z => if hz : z ∈ Q then cg.2 ⟨z, hz⟩ else cg.1 z
    have hsurj : (Finset.univ : Finset (↥X → Bool)) ⊆ (GoodC ×ˢ (Finset.univ : Finset (↥Q → Bool))).image Ψ := by
      intro f _
      let c₀ : ↥X → Bool := fun z =>
        if z = x₁ ∨ z = y₁ then false else if z = x₂ ∨ z = y₂ then true else f z
      have hc₀ : c₀ ∈ GoodC := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ c₀, ?_⟩
        simp [c₀, hx₁y₁, hx₁x₂, hx₁y₂, hy₁x₂, hy₁y₂, hx₂y₂, hx₁x₂.symm, hy₁x₂.symm, hx₁y₂.symm, hy₁y₂.symm]
      let g₀ : ↥Q → Bool := fun z => f z.1
      refine Finset.mem_image.mpr ⟨(c₀, g₀), Finset.mem_product.mpr ⟨hc₀, Finset.mem_univ g₀⟩, ?_⟩
      funext z
      by_cases hz : z ∈ Q
      · simp [Ψ, hz, g₀]
      · have hz1 : z ≠ x₁ := fun h => hz (h ▸ by simp [Q])
        have hz2 : z ≠ y₁ := fun h => hz (h ▸ by simp [Q])
        have hz3 : z ≠ x₂ := fun h => hz (h ▸ by simp [Q])
        have hz4 : z ≠ y₂ := fun h => hz (h ▸ by simp [Q])
        simp [Ψ, hz, c₀, hz1, hz2, hz3, hz4]
    have hcard_le : Fintype.card (↥X → Bool) ≤ 16 * GoodC.card := by
      calc Fintype.card (↥X → Bool)
          = (Finset.univ : Finset (↥X → Bool)).card := (Finset.card_univ).symm
        _ ≤ ((GoodC ×ˢ (Finset.univ : Finset (↥Q → Bool))).image Ψ).card := Finset.card_le_card hsurj
        _ ≤ (GoodC ×ˢ (Finset.univ : Finset (↥Q → Bool))).card := Finset.card_image_le
        _ = GoodC.card * Fintype.card (↥Q → Bool) := by rw [Finset.card_product, Finset.card_univ]
        _ = 16 * GoodC.card := by
            rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hQ_card]
            ring
    exact le_trans hcard_le (Nat.mul_le_mul_left 16 (Finset.card_le_card hGoodC_sub))
  -- Double count over c and t
  have hdouble :
      T.card * Fintype.card (↥X → Bool) ≤ 16 * ∑ c : ↥X → Bool, (S c).card := by
    have h1 : T.card * Fintype.card (↥X → Bool) = ∑ _t ∈ T, Fintype.card (↥X → Bool) := by
      simp
    have h2 : ∑ t ∈ T, (Finset.univ.filter (fun c : ↥X → Bool => Good c t)).card =
        ∑ c : ↥X → Bool, (S c).card := by
      simp only [S, Finset.card_filter]
      exact Finset.sum_comm
    calc T.card * Fintype.card (↥X → Bool)
        = ∑ _t ∈ T, Fintype.card (↥X → Bool) := h1
      _ ≤ ∑ t ∈ T, 16 * (Finset.univ.filter (fun c : ↥X → Bool => Good c t)).card :=
          Finset.sum_le_sum hper_t
      _ = 16 * ∑ t ∈ T, (Finset.univ.filter (fun c : ↥X → Bool => Good c t)).card := by
          rw [← Finset.mul_sum]
      _ = 16 * ∑ c : ↥X → Bool, (S c).card := by rw [h2]
  have hex : ∃ c : ↥X → Bool, T.card ≤ 16 * (S c).card := by
    by_contra h
    push Not at h
    have hlt : ∑ c : ↥X → Bool, 16 * (S c).card < ∑ _c : ↥X → Bool, T.card := by
      refine Finset.sum_lt_sum_of_nonempty ⟨fun _ => false, Finset.mem_univ _⟩ (fun c _ => h c)
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_comm (Fintype.card (↥X → Bool)) T.card] at hlt
    omega
  obtain ⟨c, hc⟩ := hex
  refine ⟨A c, B c, S c, ?_, ?_, hc, fun t ht => (Finset.mem_filter.mp ht).2⟩
  · ext z
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    cases hcz : col c z.1 <;> simp
  · rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_image.mp hxA with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hxB with ⟨q, hq, hqp⟩
    have hp_c : col c p.1 = false := (Finset.mem_filter.mp hp).2
    have hq_c : col c q.1 = true := (Finset.mem_filter.mp hq).2
    rw [hqp, hp_c] at hq_c
    cases hq_c

end Erdos101FiberColoring

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R1_H2_R1_H2_R1.H1 :=
  Erdos101FiberColoring.solve_H1
