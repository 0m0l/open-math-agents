import OMAStatements.S_mo_499156

open OMA.S_mo_499156
open Set

private theorem weight_injective : Function.Injective weight := by
  intro a b h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change (a.2 : ℤ) - a.1 = (b.2 : ℤ) - b.1 at h₁
  change -(a.1 : ℤ) - a.2 = -(b.1 : ℤ) - b.2 at h₂
  exact Prod.ext (by omega) (by omega)

private theorem meets_up {S ι : Type*} [AddAction Exponent S]
    (g : ι → S) (i j : ι) {a b : Exponent} (hab : a ≤ b) (h : meets g i j a) :
    meets g i j b := by
  obtain ⟨c, hc⟩ := h
  let u : Exponent := (b.1 - a.1, b.2 - a.2)
  have hab1 := hab.1
  have hab2 := hab.2
  have heq : u + a = b :=
    Prod.ext (by change b.1 - a.1 + a.1 = b.1; omega)
      (by change b.2 - a.2 + a.2 = b.2; omega)
  exact ⟨u + c, by rw [← heq, add_vadd, add_vadd, hc]⟩

private theorem min_antichain {S ι : Type*} [AddAction Exponent S]
    (g : ι → S) (i j : ι) : IsAntichain (· ≤ ·) (minimalMeet g i j) := by
  intro a ha b hb hab hle
  exact hab (le_antisymm hle (hb.2 ha.1 hle))

theorem OMA.solution : type_of% @OMA.S_mo_499156.main := by
  intro S ι _ _ degree g hgrade hsurj
  refine ⟨fun i j => ⟨WellQuasiOrderedLE.finite_of_isAntichain (min_antichain g i j),
    min_antichain g i j⟩, ?_, ?_⟩
  · intro w z
    have wd (u : ι × Exponent) : degree (value g u) = wordDegree degree g u :=
      hgrade _ _
    constructor
    · intro h
      have he := Quotient.exact h
      change value g w = value g z at he
      refine ⟨by rw [← wd, ← wd, he], ?_⟩
      obtain ⟨a, haw, ha⟩ := exists_minimal_le_of_wellFoundedLT (meets g w.1 z.1) w.2
        ⟨z.2, he⟩
      exact ⟨a, ha, haw⟩
    · rintro ⟨hdeg, a, ha, haw⟩
      obtain ⟨b, hb⟩ := meets_up g w.1 z.1 haw ha.1
      have hbdeg : weight b + degree (g z.1) = weight z.2 + degree (g z.1) := by
        rw [← hgrade, ← hb]
        exact (wd w).trans hdeg
      have hbe : b = z.2 := weight_injective (add_right_cancel hbdeg)
      rw [hbe] at hb
      exact Quotient.sound (show value g w = value g z from hb)
  · intro K _
    let e := Setoid.quotientKerEquivOfSurjective (value g) hsurj
    have he (w : ι × Exponent) : e ⟦w⟧ = value g w := rfl
    refine ⟨Finsupp.domLCongr e, ?_, ?_⟩
    · intro w c
      rw [Finsupp.domLCongr_single, he]
      exact ⟨rfl, hgrade _ _⟩
    · intro a f
      have hf (x : Presented g) : e (translate g a x) = a +ᵥ e x := by
        induction x using Quotient.inductionOn with
        | _ w =>
          change (a + w.2) +ᵥ g w.1 = a +ᵥ (w.2 +ᵥ g w.1)
          exact add_vadd _ _ _
      simp only [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain]
      rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
      congr 1
      funext x
      exact hf x
