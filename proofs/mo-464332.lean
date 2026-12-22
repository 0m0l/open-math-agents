import OMAStatements.S_mo_464332
import Mathlib

/-!
Automorphisms preserve orders, so all non-identity elements share the order of an element of
prime order p given by Cauchy. Hence G is a p-group, so its center has a non-identity element z;
since every non-identity element is an automorphic image of z, every element is central.
-/

theorem OMA.solution : type_of% @OMA.S_mo_464332.main := by
  intro G _ _ _ hφ
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (Fintype.one_lt_card (α := G)).ne'
  have hpf : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card p hdvd
  have hx1 : x ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hx
    exact hp.one_lt.ne hx
  have hpow : ∀ g : G, g ^ p = 1 := by
    intro g
    by_cases hg : g = 1
    · rw [hg, one_pow]
    · obtain ⟨φ, hφg⟩ := hφ x g hx1 hg
      have : orderOf g = p := by
        rw [← hφg, ← hx]
        exact orderOf_injective φ.toMonoidHom φ.injective x
      rw [← this]
      exact pow_orderOf_eq_one g
  refine ⟨p, hp, hpow, ?_⟩
  have hpg : IsPGroup p G := fun g => ⟨1, by rw [pow_one]; exact hpow g⟩
  have hnt := hpg.center_nontrivial
  obtain ⟨⟨z, hz⟩, hz1⟩ := exists_ne (1 : Subgroup.center G)
  have hz1' : z ≠ 1 := fun h => hz1 (Subtype.ext h)
  rw [Subgroup.mem_center_iff] at hz
  intro a b
  by_cases ha : a = 1
  · rw [ha, one_mul, mul_one]
  · obtain ⟨φ, hφa⟩ := hφ z a hz1' ha
    obtain ⟨w, rfl⟩ := φ.surjective b
    rw [← hφa, ← map_mul, ← map_mul, hz w]
