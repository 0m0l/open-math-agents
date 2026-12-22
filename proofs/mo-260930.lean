import OMAStatements.S_mo_260930
import Mathlib

-- Problem: mo-260930
-- Upstream: https://mathoverflow.net/questions/260930
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_260930 in
theorem OMA.solution : type_of% @OMA.S_mo_260930.main := by
  have key : ∀ (CH2 EndA : Type) [AddCommGroup CH2] [Ring EndA] (g : CH2 →+ EndA) (a b : ℕ),
      (∃ Z, g Z = (a : EndA)) → (∃ Z, g Z = (b : EndA)) →
      ∃ Z, g Z = ((Nat.gcd a b : ℕ) : EndA) := by
    intro CH2 EndA _ _ g a b ⟨Z1, h1⟩ ⟨Z2, h2⟩
    refine ⟨Nat.gcdA a b • Z1 + Nat.gcdB a b • Z2, ?_⟩
    have e : ∀ n : ℕ, (n : EndA) = (n : ℤ) • (1 : EndA) := by
      intro n
      rw [natCast_zsmul, nsmul_one]
    rw [map_add, map_zsmul, map_zsmul, h1, h2, e a, e b, e (Nat.gcd a b),
      Nat.gcd_eq_gcd_ab a b, add_zsmul, mul_zsmul, mul_zsmul]
    try rw [zsmul_comm _ (a : ℤ), zsmul_comm _ (b : ℤ)]
  have obs : ∀ (CH2 EndA : Type) [AddCommGroup CH2] [Ring EndA]
        (U : UniversalCycleSystem CH2 EndA) (deg : EndA →+ ℤ),
      deg 1 = 1 → ∀ d : ℕ, 1 < d →
      (∀ Z : CH2, (d : ℤ) ∣ deg (U.albaneseAction Z)) →
        ¬ HasIntegralUniversalZeroCycle U ∧
        (∀ N : ℕ, HasMultipleUniversalZeroCycle U N → d ∣ N) := by
    intro CH2 EndA _ _ U deg h1 d hd h
    have h2 : ∀ N : ℕ, HasMultipleUniversalZeroCycle U N → d ∣ N := by
      rintro N ⟨_, Z, hZ⟩
      have h3 := h Z
      rw [hZ, ← nsmul_one N, map_nsmul, h1, nsmul_one] at h3
      exact Int.natCast_dvd_natCast.mp h3
    refine ⟨?_, h2⟩
    rintro ⟨Z, hZ⟩
    have h4 := Nat.le_of_dvd Nat.one_pos (h2 1 ⟨Nat.one_pos, Z, by rw [Nat.cast_one]; exact hZ⟩)
    omega
  refine ⟨?_, ?_, ?_, obs, ?_, ?_⟩
  · intro CH2_C CH2_S EndJC EndA _ _ _ _ P ⟨Z, hZ⟩
    have h : P.uS.albaneseAction (P.pullPush Z) = (P.indexN : EndA) := by
      rw [P.compat, show P.uC.albaneseAction Z = 1 from hZ, P.endMap_one]
    refine ⟨⟨P.indexN_pos, _, h⟩, fun h1 => ⟨P.pullPush Z, ?_⟩⟩
    rw [h1, Nat.cast_one] at h
    exact h
  · intro CH2 EndA _ _ U
    constructor
    · rintro N1 N2 ⟨p1, h1⟩ ⟨_, h2⟩
      have h := key _ _ U.albaneseAction N1 N2 h1 h2
      refine ⟨⟨Nat.gcd_pos_of_pos_left _ p1, h⟩, fun hc => ?_⟩
      rw [show Nat.gcd N1 N2 = 1 from hc, Nat.cast_one] at h
      exact h
    · intro Ns hN h1
      have h : ∀ L : List ℕ, (∀ n ∈ L, HasMultipleUniversalZeroCycle U n) →
          ∃ Z, U.albaneseAction Z = ((listGcd L : ℕ) : EndA) := by
        intro L
        induction L with
        | nil => intro _; exact ⟨0, by simp [listGcd]⟩
        | cons n ns ih =>
          intro hL
          exact key _ _ U.albaneseAction n (listGcd ns) (hL n (by simp)).2
            (ih fun m hm => hL m (by simp [hm]))
      have h := h Ns hN
      rw [h1, Nat.cast_one] at h
      exact h
  · intro CH2_1 CH2_2 EndA_1 EndA_2 _ _ _ _ U1 U2 f φ h
    constructor
    · rintro ⟨Z, hZ⟩
      refine ⟨f Z, ?_⟩
      show U2.albaneseAction (f Z) = 1
      rw [h, show U1.albaneseAction Z = 1 from hZ, map_one]
    · rintro N ⟨p, Z, hZ⟩
      exact ⟨p, f Z, by rw [h, hZ, ← nsmul_one N, map_nsmul, map_one, nsmul_one]⟩
  · refine ⟨⟨⟨⟨fun p => 2 * p.1 + 3 * p.2, by simp⟩, ?_⟩, by decide⟩, ?_, ?_, ?_⟩
    · intro x y
      simp only [Prod.fst_add, Prod.snd_add]
      omega
    · exact ⟨by decide, (1, 0), by decide⟩
    · exact ⟨by decide, (0, 1), by decide⟩
    · exact ⟨(-1, 1), by unfold IsUniversalZeroCycle; decide⟩
  · refine ⟨⟨⟨⟨fun k => 2 * k, by simp⟩, ?_⟩, by decide⟩, ?_, ?_⟩
    · intro x y
      show 2 * (x + y) = 2 * x + 2 * y
      omega
    · exact ⟨by decide, 1, by decide⟩
    · exact obs _ _ _ (AddMonoidHom.id ℤ) rfl 2 (by decide) (fun Z => ⟨Z, rfl⟩)
