import OMAStatements.S_mo_498324
import Mathlib

set_option maxHeartbeats 8000000 in
theorem OMA.solution : type_of% @OMA.S_mo_498324.main := by
  intro mulQ8 invQ8 addQi mulQi zeroGA addGA smulGA mulGA eQ8 pQ8 pbarQ8 fQ8
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · refine ⟨?_, ?_, ?_, ?_⟩
    · decide +kernel
    · funext g
      revert g
      decide +kernel
    · intro x
      funext g
      fin_cases g <;> apply Prod.ext <;>
        simp [mulGA, addQi, mulQi, eQ8, mulQ8, invQ8] <;> ring
    · intro x hr hx hn
      let v (a b c d : ℚ) (g : Fin 8) : ℚ × ℚ :=
        (match g.val with
         | 0 => a | 1 => -a | 2 => b | 3 => -b
         | 4 => c | 5 => -c | 6 => d | _ => -d, 0)
      let a := ((x 0).1 - (x 1).1) / 2
      let b := ((x 2).1 - (x 3).1) / 2
      let c := ((x 4).1 - (x 5).1) / 2
      let d := ((x 6).1 - (x 7).1) / 2
      have hv : x = v a b c d := by
        refine hx.symm.trans ?_
        funext g
        fin_cases g <;> apply Prod.ext <;>
          simp [v, a, b, c, d, mulGA, addQi, mulQi, eQ8, mulQ8, invQ8, hr] <;> ring
      have hN : 4 * (a^2 + b^2 + c^2 + d^2) ≠ 0 := by
        intro h
        have ha : a = 0 := by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
        have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg d]
        have hc : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d]
        have hd : d = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
        apply hn
        rw [hv, ha, hb, hc, hd]
        funext g
        fin_cases g <;> simp [v, zeroGA]
      let t := (4 * (a^2 + b^2 + c^2 + d^2))⁻¹
      have ht : 4 * (a^2 + b^2 + c^2 + d^2) * t = 1 := mul_inv_cancel₀ hN
      refine ⟨v (a*t) (-b*t) (-c*t) (-d*t), fun _ => rfl, ?_, ?_⟩
      · funext g
        fin_cases g <;> apply Prod.ext <;>
          simp [v, mulGA, addQi, mulQi, eQ8, mulQ8, invQ8] <;> ring
      · rw [hv]
        funext g
        fin_cases g <;> apply Prod.ext <;>
          simp [v, mulGA, addQi, mulQi, eQ8, mulQ8, invQ8] <;>
          first | ring1 | linear_combination ht / 2 | linear_combination -ht / 2
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · funext g; revert g; decide +kernel
    · funext g; revert g; decide +kernel
    · intro h
      have := congrFun h 0
      revert this
      decide +kernel
    · intro x
      refine ⟨((x 0).1 - (x 1).1 - (x 2).2 + (x 3).2,
        (x 0).2 - (x 1).2 + (x 2).1 - (x 3).1), ?_⟩
      funext g
      fin_cases g <;> apply Prod.ext <;>
        simp [smulGA, mulGA, addQi, mulQi, pQ8, mulQ8, invQ8] <;> ring
    · intro h
      have := congrFun h 0
      revert this
      decide +kernel
    · intro h
      have := h 2
      revert this
      decide +kernel
    · funext g; revert g; decide +kernel
    · funext g; revert g; decide +kernel
    · funext g; revert g; decide +kernel
    · funext g; revert g; decide +kernel
    · funext g; revert g; decide +kernel
  · intro R z add mul ns assoc az cancel zm mz distL distR tors p s hp hne hs
    have za (a : R) : add z a = a := by
      apply cancel a
      rw [← assoc, az]
    have right (n : ℕ) : mul (ns n p) p = ns n p := by
      induction n with
      | zero => exact zm p
      | succ n ih =>
        change mul (add (ns n p) p) p = add (ns n p) p
        rw [distL, ih, hp]
    let q := ns s p
    have left (n : ℕ) : mul q (ns (n+1) p) = add q (ns n q) := by
      induction n with
      | zero =>
        change mul q (add z p) = add q z
        rw [za, az]
        exact right s
      | succ n ih =>
        change mul q (add (ns (n+1) p) p) = add q (add (ns n q) q)
        rw [distR, ih, assoc, show mul q p = q from right s]
    intro h
    apply hne
    apply tors s p (by omega)
    apply tors (s-1) q (by omega)
    apply cancel q
    rw [← left, Nat.sub_add_cancel (by omega : 1 ≤ s), az]
    exact h
  · intro mulQ2 addQ2 mulM2 smulM2 pM2
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
    intro X
    refine ⟨(mulM2 pM2 X).1, ?_⟩
    simp [mulM2, smulM2, pM2, addQ2, mulQ2]
  · intro R z add mul m act sf assoc comm za zm mz dl dr a0 aa am perm p hp orth f
    let _ : AddCommMonoid R :=
      { add := add
        zero := z
        add_assoc := assoc
        add_comm := comm
        zero_add := za
        add_zero := fun x => (comm x z).trans (za x)
        nsmul := fun n x => Nat.rec z (fun _ a => add a x) n }
    let v := fun i => act i p
    have hf : f = ∑ i, v i := by
      have h := List.sum_toFinset v (List.nodup_finRange m)
      rw [List.toFinset_finRange, List.sum_eq_foldl, List.foldl_map] at h
      exact h.symm
    rw [hf]
    constructor
    · intro t
      obtain ⟨σ, τ, l, r, h⟩ := perm t
      let e : Fin m ≃ Fin m := ⟨σ, τ, l, r⟩
      let A : R →+ R := ⟨⟨act t, a0 t⟩, aa t⟩
      change A (∑ i, v i) = _
      rw [map_sum, ← Equiv.sum_comp e v]
      exact Finset.sum_congr rfl fun i _ => h i p
    · let B : R →+ R := ⟨⟨fun x => mul x (∑ i, v i), zm _⟩, fun x y => dl x y _⟩
      change B (∑ i, v i) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      let C : R →+ R := ⟨⟨mul (v i), mz _⟩, dr _⟩
      change C (∑ j, v j) = v i
      rw [map_sum, Fintype.sum_eq_single (f := fun j => C (v j)) i (fun j hj => orth i j (Ne.symm hj))]
      exact (am i p p).symm.trans (congrArg (act i) hp)
  · intro addZ3 mulZ3 mulC3 pC3 pC3Conj fC3
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · funext g; revert g; decide +kernel
    · funext g; revert g; decide +kernel
    · funext g; revert g; decide +kernel
    · funext g; revert g; decide +kernel
    · decide +kernel
    · funext g; revert g; decide +kernel
    · intro h
      have := congrFun h 0
      revert this
      decide +kernel
