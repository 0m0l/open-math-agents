import OMAStatements.S_mo_256772
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_256772.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro H Vf Vi base Hv b loc hfin
    have hiff : ∀ x : H, (∀ v : Vf ⊕ Vi, loc v x = b v) ↔ (∀ v : Vi, loc (Sum.inr v) x = b (Sum.inr v)) := by
      intro x
      constructor
      · intro h v; exact h (Sum.inr v)
      · rintro h (v | v)
        · exact hfin v x
        · exact h v
    exact ⟨hiff, fun hinf x hx ↦ hinf x ((hiff x).mp hx)⟩
  · intro x y z h
    have hx : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hy : y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hz : z ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    exact ⟨sq_eq_zero_iff.mp hx, sq_eq_zero_iff.mp hy, sq_eq_zero_iff.mp hz⟩
  · intro p hp
    haveI : NeZero p := ⟨hp.out.ne_zero⟩
    by_cases hp2 : p = 2
    · subst hp2; exact ⟨1, 0, by norm_num; exact CharP.cast_eq_zero (ZMod 2) 2⟩
    · let S : Finset (ZMod p) := Finset.univ.image (fun x : ZMod p ↦ x ^ 2)
      let T : Finset (ZMod p) := Finset.univ.image (fun y : ZMod p ↦ -1 - y ^ 2)
      have hcardS : 2 * S.card = p + 1 := by
        have hpos : ∀ x : ZMod p, x ≠ 0 → (Finset.univ.filter (fun z : ZMod p ↦ z ^ 2 = x ^ 2)).card = 2 := by
          intro x hx
          have heq : Finset.univ.filter (fun z : ZMod p ↦ z ^ 2 = x ^ 2) = {x, -x} := by
            ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, sq_eq_sq_iff_eq_or_eq_neg]
          rw [heq, Finset.card_pair]
          intro hxx
          have h2x : (2 : ZMod p) * x = 0 := by linear_combination hxx
          have h2ne : (2 : ZMod p) ≠ 0 := by
            intro h0
            have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
            exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp hd)
          exact hx ((mul_eq_zero.mp h2x).resolve_left h2ne)
        have h0 : (Finset.univ.filter (fun z : ZMod p ↦ z ^ 2 = 0)).card = 1 := by
          have heq : Finset.univ.filter (fun z : ZMod p ↦ z ^ 2 = 0) = {0} := by
            ext z; simp [sq_eq_zero_iff]
          rw [heq, Finset.card_singleton]
        have hsum := Finset.card_eq_sum_card_fiberwise
          (f := fun z : ZMod p ↦ z ^ 2) (s := Finset.univ) (t := S)
          (fun z _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ z))
        have h0mem : (0 : ZMod p) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
        rw [← Finset.add_sum_erase S _ h0mem, h0] at hsum
        have hrest : ∑ s ∈ S.erase 0, (Finset.univ.filter (fun z : ZMod p ↦ z ^ 2 = s)).card =
            2 * (S.card - 1) := by
          have hcongr : ∀ s ∈ S.erase 0, (Finset.univ.filter (fun z : ZMod p ↦ z ^ 2 = s)).card = 2 := by
            intro s hs
            obtain ⟨hs0, hsm⟩ := Finset.mem_erase.mp hs
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hsm
            exact hpos x (fun hx0 ↦ hs0 (by simp [hx0]))
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_erase_of_mem h0mem,
            smul_eq_mul, mul_comm]
        rw [hrest, Finset.card_univ, ZMod.card] at hsum
        have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0mem⟩
        omega
      have hcardT : T.card = S.card := by
        have hbij : T = S.image (fun s : ZMod p ↦ -1 - s) := by
          ext t; simp [S, T]
        rw [hbij, Finset.card_image_of_injective]
        intro a b hab; linear_combination -hab
      have hnonempty : (S ∩ T).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hunion : (S ∪ T).card = S.card + T.card := by
          have := Finset.card_union_add_card_inter S T
          rw [hemp, Finset.card_empty, add_zero] at this; exact this
        have hle : (S ∪ T).card ≤ p := by
          calc (S ∪ T).card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ _
            _ = p := by rw [Finset.card_univ, ZMod.card]
        omega
      obtain ⟨s, hs⟩ := hnonempty
      obtain ⟨hsS, hsT⟩ := Finset.mem_inter.mp hs
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hsS
      obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hsT
      refine ⟨x, y, ?_⟩
      linear_combination hx - hy
