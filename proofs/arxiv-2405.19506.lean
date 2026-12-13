import OMAStatements.S_arxiv_2405_19506
import Mathlib

namespace OMA.P_arxiv_2405_19506

theorem sylow_trans {p n : ℕ} [Fact p.Prime] {G X : Type*} [Group G] [Finite G]
    [MulAction G X] [Finite X] [Nonempty X] [hT : MulAction.IsPretransitive G X]
    (hX : Nat.card X = p ^ n) (P : Sylow p G) :
    MulAction.IsPretransitive (P : Subgroup G) X := by
  obtain ⟨x⟩ := ‹Nonempty X›
  set K := MulAction.stabilizer G x with hKdef
  set S := MulAction.stabilizer (P : Subgroup G) x with hSdef
  have hG : Nat.card K * Nat.card X = Nat.card G := by
    rw [← MulAction.index_stabilizer_of_transitive G x]
    exact Subgroup.card_mul_index K
  have hP : Nat.card S * (MulAction.orbit (P : Subgroup G) x).ncard = Nat.card P := by
    rw [← MulAction.index_stabilizer]
    exact Subgroup.card_mul_index S
  have hle : S.map (P : Subgroup G).subtype ≤ K := by
    rintro _ ⟨s, hs, rfl⟩
    exact hs
  have hSK : Nat.card S ∣ Nat.card K := by
    have := Subgroup.card_dvd_of_le hle
    rwa [Subgroup.card_map_of_injective (Subgroup.subtype_injective _)] at this
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp (P.isPGroup'.to_subgroup S)
  have hdvd : p ^ (n + b) ∣ Nat.card G := by
    rw [← hG, pow_add, ← hX, ← hb, mul_comm (Nat.card X)]
    exact Nat.mul_dvd_mul_right hSK _
  have h2 := P.pow_dvd_card_of_pow_dvd_card hdvd
  rw [← hP, hb, pow_add, mul_comm (p ^ b)] at h2
  have hpb : 0 < p ^ b := pow_pos (Fact.out : p.Prime).pos _
  have h3 : p ^ n ∣ (MulAction.orbit (P : Subgroup G) x).ncard :=
    Nat.dvd_of_mul_dvd_mul_right hpb h2
  have hpos : 0 < (MulAction.orbit (P : Subgroup G) x).ncard :=
    Set.ncard_pos (Set.toFinite _) |>.mpr ⟨x, MulAction.mem_orbit_self x⟩
  have h4 : Nat.card X ≤ (MulAction.orbit (P : Subgroup G) x).ncard := by
    rw [hX]; exact Nat.le_of_dvd hpos h3
  rw [MulAction.isPretransitive_iff_orbit_eq_univ x]
  apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _) _ Set.finite_univ
  rwa [Set.ncard_univ]

theorem solution_main : type_of% @OMA.S_arxiv_2405_19506.main := by
  intro p _ W _ _ G
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨H, hH, hT⟩
    obtain ⟨w⟩ := ‹Nonempty W›
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hH
    have h1 : Nat.card W ∣ p ^ k := by
      rw [← MulAction.index_stabilizer_of_transitive H w, ← hk]
      exact Subgroup.index_dvd_card _
    obtain ⟨n, -, hn⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp h1
    refine ⟨⟨n, hn⟩, ⟨fun x y => ?_⟩⟩
    obtain ⟨h, hh⟩ := MulAction.exists_smul_eq H x y
    exact ⟨(h : G), hh⟩
  · rintro ⟨⟨n, hn⟩, hT⟩
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
    exact ⟨P, P.isPGroup', sylow_trans hn P⟩
  · rintro ⟨n, hn⟩ hT P
    exact sylow_trans hn P

end OMA.P_arxiv_2405_19506

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_19506.main :=
  OMA.P_arxiv_2405_19506.solution_main
