import OMAStatements.S_mo_402361

namespace OMA.S_mo_402361.Sol4

theorem part1 (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (b : R)
    [IsLocalization.Away b S] (x : R) :
    algebraMap R S x = 0 ↔ ∃ n : ℕ, b ^ n * x = 0 := by
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers b) S]
  constructor
  · rintro ⟨⟨m, hm⟩, h⟩
    obtain ⟨n, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp hm
    exact ⟨n, h⟩
  · rintro ⟨n, h⟩
    exact ⟨⟨b ^ n, ⟨n, rfl⟩⟩, h⟩

end OMA.S_mo_402361.Sol4

open OMA.S_mo_402361.Sol4 in
theorem OMA.solution : type_of% @OMA.S_mo_402361.main := by
  intro R S _ _ _ b _
  refine ⟨fun x => part1 R S b x, ?_⟩
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h x hx
    apply h x
    rw [part1 R S b x]
    exact ⟨1, by simpa using hx⟩
  · intro h x hx
    rw [part1 R S b x] at hx
    obtain ⟨n, hn⟩ := hx
    induction n generalizing x with
    | zero => simpa using hn
    | succ n ih =>
      apply ih x
      apply h
      rw [← mul_assoc, ← pow_succ']
      exact hn
