import OMAStatements.S_mo_504530
import Mathlib

/-!
Each row gives 27 possible views. For a fixed view the hidden card is one
of the 26 unseen cards, and determines the row. Double counting gives Hall’s
condition, so a matching assigns a distinct decodable view to each row.
-/

theorem OMA.solution : type_of% @OMA.S_mo_504530.main := by
  classical
  let Row := Fin 27 ↪ Fin 52
  let View := Fin 27 × (Fin 26 → Fin 52)
  let view (a : Row) (i : Fin 27) : View := (i, fun j => a (i.succAbove j))
  let options (a : Row) := Finset.univ.image (view a)
  have visible {a : Row} {b : View} (hb : b ∈ options a) :
      ∀ j, a (b.1.succAbove j) = b.2 j := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    exact fun _ => rfl
  have hall : ∀ s : Finset Row, s.card ≤ (s.biUnion options).card := by
    intro s
    let t := s.biUnion options
    let rel (a : Row) (b : View) := b ∈ options a
    have left : ∀ a ∈ s, 27 ≤ (t.bipartiteAbove rel a).card := by
      intro a ha
      have eqn : t.bipartiteAbove rel a = options a := by
        ext b
        exact (Finset.mem_bipartiteAbove rel).trans
          ⟨And.right, fun hb => ⟨Finset.mem_biUnion.mpr ⟨a, ha, hb⟩, hb⟩⟩
      rw [eqn, Finset.card_image_of_injective _ (show Function.Injective (view a) from
        fun _ _ h => congrArg Prod.fst h)]
      simp
    have right : ∀ b ∈ t, (s.bipartiteBelow rel b).card ≤ 26 := by
      intro b hb
      obtain ⟨a₀, _, h₀⟩ := Finset.mem_biUnion.mp hb
      have hi : Function.Injective b.2 := by
        intro j k h
        rw [← visible h₀ j, ← visible h₀ k] at h
        exact Fin.succAbove_right_injective (a₀.injective h)
      have bound : (s.bipartiteBelow rel b).card ≤ (Finset.univ.image b.2)ᶜ.card := by
        apply Finset.card_le_card_of_injOn (fun a : Row => a b.1)
        · intro a ha
          have hv := visible ((Finset.mem_bipartiteBelow rel).mp ha).2
          apply Finset.mem_compl.mpr
          rintro h
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
          exact b.1.succAbove_ne j (a.injective ((hv j).trans hj))
        · intro a ha c hc he
          apply DFunLike.ext
          intro i
          by_cases h : i = b.1
          · simpa only [h] using he
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq h
            exact (visible ((Finset.mem_bipartiteBelow rel).mp ha).2 j).trans
              (visible ((Finset.mem_bipartiteBelow rel).mp hc).2 j).symm
      simpa only [Finset.card_compl, Finset.card_image_of_injective _ hi,
        Finset.card_univ, Fintype.card_fin] using bound
    have count := Finset.card_mul_le_card_mul rel left right
    change s.card * 27 ≤ (s.biUnion options).card * 26 at count
    omega
  obtain ⟨f, hf, hopt⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' options).mp hall
  have extract (a : Row) : ∃ i, view a i = f a := by
    obtain ⟨i, _, h⟩ := Finset.mem_image.mp (hopt a)
    exact ⟨i, h⟩
  choose assistant h using extract
  let magician (i : Fin 27) (v : Fin 26 → Fin 52) :=
    if e : ∃ a, f a = (i, v) then e.choose i else 0
  refine ⟨assistant, magician, ?_⟩
  intro a
  have ex : ∃ c, f c = view a (assistant a) := ⟨a, (h a).symm⟩
  change (if e : ∃ c, f c = view a (assistant a) then e.choose (assistant a) else 0) = _
  rw [dif_pos ex, hf (ex.choose_spec.trans (h a))]
