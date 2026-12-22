import OMAStatements.S_mo_293816


open OMA.S_mo_293816 MvPolynomial

theorem crossedLarge (C) [Fact (Nat.Prime 2)] :
    ∃ k, 0 < k ∧ C < (solutions 2 k crossed (fun _ => 1)).ncard := by
  classical
  refine ⟨C + 1, by omega, ?_⟩
  let k := C + 1
  let R := ZMod (2 ^ k)
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  let s := solutions 2 k crossed 1
  let f (a : Rˣ) : Fin 2 → Rˣ := ![a, a⁻¹]
  have hmem (a) : f a ∈ s := by
    intro j
    fin_cases j <;> simp [crossed, f]
  have hinj : Function.Injective f := by
    intro a b h
    simpa [f] using congrFun h 0
  have hle : Nat.card Rˣ ≤ s.ncard := by
    rw [← Set.ncard_range_of_injective hinj]
    exact Set.ncard_le_ncard (Set.range_subset_iff.mpr hmem)
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at hle
  have h2 : (2 ^ k).totient = 2 ^ C := by simpa [k] using Nat.totient_prime_pow_succ Nat.prime_two C
  exact C.lt_two_pow_self.trans_le (h2 ▸ hle)

theorem OMA.solution : type_of% @OMA.S_mo_293816.main := by
  refine ⟨fun C => crossedLarge C, ?_⟩
  intro n p k hp G u hvars hunit
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  apply Set.ncard_le_one_iff_subsingleton.mpr
  intro x hx y hy
  funext j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have heval :
        eval₂ (Int.castRingHom (ZMod (p ^ k))) (fun i => ↑(x i)) (G j) =
        eval₂ (Int.castRingHom (ZMod (p ^ k))) (fun i => ↑(y i)) (G j) :=
      eval₂Hom_congr' rfl (fun i hi _ => congrArg Units.val (ih i (hvars i j hi))) rfl
    have hy' := hy j
    rw [← heval] at hy'
    exact Units.ext ((hunit x j).mul_left_cancel ((hx j).trans hy'.symm))
