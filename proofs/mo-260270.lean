import OMAStatements.S_mo_260270
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_260270.main := by
  intro G _ _ g
  constructor
  · rintro ⟨P, hP1, hP2, hg⟩
    -- E = elements of order dividing 2 in the center of P
    let E : Subgroup G :=
      { carrier := {x | x ∈ P ∧ (∀ y ∈ P, x * y = y * x) ∧ x ^ 2 = 1}
        one_mem' := ⟨P.one_mem, fun y _ => by simp, by simp⟩
        mul_mem' := by
          rintro a b ⟨ha, hac, ha2⟩ ⟨hb, hbc, hb2⟩
          refine ⟨P.mul_mem ha hb, fun y hy => ?_, ?_⟩
          · rw [mul_assoc, hbc y hy, ← mul_assoc, hac y hy, mul_assoc]
          · have hab : a * b = b * a := hac b hb
            rw [pow_two] at ha2 hb2 ⊢
            calc a * b * (a * b) = a * (b * a) * b := by group
              _ = a * (a * b) * b := by rw [hab]
              _ = (a * a) * (b * b) := by group
              _ = 1 := by rw [ha2, hb2, one_mul]
        inv_mem' := by
          rintro a ⟨ha, hac, ha2⟩
          refine ⟨P.inv_mem ha, fun y hy => ?_, by rw [inv_pow, ha2, inv_one]⟩
          have := hac y hy
          calc a⁻¹ * y = a⁻¹ * (y * a) * a⁻¹ := by group
            _ = a⁻¹ * (a * y) * a⁻¹ := by rw [this]
            _ = y * a⁻¹ := by group }
    have hmemE : ∀ x, x ∈ E ↔ (x ∈ P ∧ (∀ y ∈ P, x * y = y * x) ∧ x ^ 2 = 1) := fun x => Iff.rfl
    -- a central element of order 2 in P
    have hP2' : IsPGroup 2 P := hP2
    have : Nontrivial P := (Subgroup.nontrivial_iff_ne_bot P).2 hP1
    have : Nontrivial (Subgroup.center P) := IsPGroup.center_nontrivial hP2'
    obtain ⟨n, hn, hcard⟩ :=
      (IsPGroup.nontrivial_iff_card (IsPGroup.to_subgroup hP2' (Subgroup.center P))).1 inferInstance
    have h2 : 2 ∣ Nat.card (Subgroup.center P) := by
      rw [hcard]; exact dvd_pow_self 2 hn.ne'
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' 2 h2
    have hzG : orderOf (((z : P) : G)) = 2 := by
      rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe]; exact hz
    refine ⟨E, ?_, fun x hx => ((hmemE x).1 hx).2.2, ?_⟩
    · intro hE
      have hzE : ((z : P) : G) ∈ E := by
        refine (hmemE _).2 ⟨(z : P).2, fun y hy => ?_, ?_⟩
        · have := Subgroup.mem_center_iff.1 z.2 ⟨y, hy⟩
          exact (congrArg Subtype.val this).symm
        · rw [← hzG]; exact pow_orderOf_eq_one _
      rw [hE, Subgroup.mem_bot] at hzE
      rw [hzE, orderOf_one] at hzG
      exact absurd hzG (by norm_num)
    · rw [Subgroup.mem_normalizer_iff] at hg ⊢
      intro h
      rw [hmemE, hmemE]
      constructor
      · rintro ⟨hP, hc, h2⟩
        refine ⟨(hg h).1 hP, fun y hy => ?_, ?_⟩
        · have hy' : g⁻¹ * y * g ∈ P := by
            rw [hg]; convert hy using 1; group
          have := hc _ hy'
          calc g * h * g⁻¹ * y = g * (h * (g⁻¹ * y * g)) * g⁻¹ := by group
            _ = g * ((g⁻¹ * y * g) * h) * g⁻¹ := by rw [this]
            _ = y * (g * h * g⁻¹) := by group
        · calc (g * h * g⁻¹) ^ 2 = g * h ^ 2 * g⁻¹ := by rw [pow_two, pow_two]; group
            _ = 1 := by rw [h2]; group
      · rintro ⟨hP, hc, h2⟩
        refine ⟨(hg h).2 hP, fun y hy => ?_, ?_⟩
        · have hy' : g * y * g⁻¹ ∈ P := (hg y).1 hy
          have := hc _ hy'
          have e : g * (h * y) * g⁻¹ = g * (y * h) * g⁻¹ := by
            calc g * (h * y) * g⁻¹ = g * h * g⁻¹ * (g * y * g⁻¹) := by group
              _ = g * y * g⁻¹ * (g * h * g⁻¹) := this
              _ = g * (y * h) * g⁻¹ := by group
          simpa using e
        · have e : g * h ^ 2 * g⁻¹ = 1 := by
            rw [← h2, pow_two, pow_two]; group
          have e2 := congrArg (fun x => g⁻¹ * x * g) e
          simpa [mul_assoc] using e2
  · rintro ⟨E, hE1, hE2, hg⟩
    refine ⟨E, hE1, fun x => ⟨1, ?_⟩, hg⟩
    exact Subtype.ext (by simpa using hE2 x x.2)
