import OMAStatements.S_oeis_a057961

-- Index each quadrant lattice point by the unique shell containing it.
open OMA.S_oeis_a057961

theorem OMA.solution : type_of% @OMA.S_oeis_a057961.main := by
  intro n _
  let k := n - 1
  let r := Nat.nth IsSumTwoSq
  have hinf : (Set.ofPred IsSumTwoSq).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro b
    exact ⟨(b+1)^2, ⟨b+1, 0, by simp⟩, by nlinarith⟩
  have hr : StrictMono r := Nat.nth_strictMono hinf
  let shell (j : ℕ) := {p : ℕ × ℕ // p.1^2 + p.2^2 = r j}
  let quadrant := {p : ℤ × ℤ // 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1^2 + p.2^2 ≤ (r k : ℤ)}
  let f (s : Σ j : Fin (k+1), shell j) : quadrant :=
    ⟨(s.2.val.1, s.2.val.2), by
      refine ⟨by positivity, by positivity, ?_⟩
      change (s.2.val.1 : ℤ)^2 + (s.2.val.2 : ℤ)^2 ≤ (r k : ℤ)
      exact_mod_cast s.2.property.le.trans (hr.monotone (Nat.le_of_lt_succ s.1.isLt))⟩
  have e : (Σ j : Fin (k+1), shell j) ≃ quadrant := Equiv.ofBijective f ⟨by
    rintro ⟨i, ⟨⟨x,y⟩, h⟩⟩ ⟨j, ⟨⟨u,v⟩, h'⟩⟩ he
    have hp : ((x : ℤ), (y : ℤ)) = ((u : ℤ), (v : ℤ)) := congrArg Subtype.val he
    have hx : x = u := by exact_mod_cast (show (x : ℤ) = (u : ℤ) from congrArg Prod.fst hp)
    have hy : y = v := by exact_mod_cast (show (y : ℤ) = (v : ℤ) from congrArg Prod.snd hp)
    subst u
    subst v
    have hij : i = j := Fin.ext (hr.injective (h.symm.trans h'))
    subst j
    rfl, by
    rintro ⟨⟨x,y⟩, hx, hy, h⟩
    have hh : x.toNat^2 + y.toNat^2 ≤ r k := by
      exact_mod_cast (show (x.toNat : ℤ)^2 + (y.toNat : ℤ)^2 ≤ (r k : ℤ) by
        simpa [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy] using h)
    obtain ⟨j, hj⟩ := Nat.subset_range_nth (p := IsSumTwoSq) ⟨x.toNat, y.toNat, rfl⟩
    have hjk : j ≤ k := hr.le_iff_le.mp (hj.le.trans hh)
    refine ⟨⟨⟨j, Nat.lt_succ_of_le hjk⟩, ⟨(x.toNat, y.toNat), hj.symm⟩⟩, ?_⟩
    apply Subtype.ext
    exact Prod.ext (Int.toNat_of_nonneg hx) (Int.toNat_of_nonneg hy)⟩
  let (j : Fin (k+1)) : Finite (shell j) :=
    Finite.of_injective (fun (p : shell j) => (
      (⟨p.val.1, by
      have := Nat.le_self_pow (by decide : 2 ≠ 0) p.val.1
      have := p.property
      omega⟩ : Fin (r j+1)), (⟨p.val.2, by
      have := Nat.le_self_pow (by decide : 2 ≠ 0) p.val.2
      have := p.property
      omega⟩ : Fin (r j+1)))) (by
      intro p q h
      exact Subtype.ext (Prod.ext
        (congrArg (fun t => t.1.val) h) (congrArg (fun t => t.2.val) h)))
  change Nat.card quadrant = ∑ j ∈ Finset.range (k+1), Nat.card (shell j)
  rw [Nat.card_congr e.symm, Nat.card_sigma]
  exact Fin.sum_univ_eq_sum_range (fun j : ℕ => Nat.card (shell j)) (k + 1)
