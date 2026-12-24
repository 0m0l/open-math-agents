import OMAStatements.S_mo_72951
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_72951.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n B
    have e : {v : Fin n → ℤ | ∀ i : Fin n, |v i| ≤ (B : ℤ)} =
        ↑(Fintype.piFinset (fun _ : Fin n => Finset.Icc (-(B:ℤ)) B)) := by
      ext v
      simp [abs_le, Fintype.mem_piFinset, Pi.le_def, forall_and]
    refine ⟨e ▸ Finset.finite_toSet _, ?_⟩
    change Nat.card ↥{v : Fin n → ℤ | ∀ i : Fin n, |v i| ≤ (B : ℤ)} = _
    rw [e, Nat.card_coe_set_eq, Set.ncard_coe_finset, Fintype.card_piFinset]
    simp
    congr 1
    omega
  · intro C H Hbar c B hc h hf
    refine (hf (c * B)).subset (fun x hx => ?_)
    exact le_of_lt (lt_of_lt_of_le (h x) (mul_le_mul_of_nonneg_left hx hc.le))
  · intro K _ lam J2 J6 J10 hl hj
    constructor
    · field_simp
    · field_simp
  · intro g hg
    have big : 4 ≤ g → 3 * g - 3 < g * (g + 1) / 2 := by
      intro h
      have : (3 * g - 3 + 1) * 2 ≤ g * (g+1) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
        have e : 3 * (4 + k) - 3 + 1 = 3 * k + 10 := by omega
        rw [e]
        nlinarith [Nat.le_mul_self k]
      exact (Nat.le_div_iff_mul_le two_pos).2 this
    refine ⟨⟨fun h => ?_, ?_⟩, big⟩
    · by_contra hc
      have := big (by omega)
      omega
    · rintro (rfl | rfl) <;> rfl
