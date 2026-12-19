import OMAReductions.R_oeis_a399358_R1

-- Credit: @sturdy4days. The target is from @SantaDemolisher’s reduction.

namespace CurveCountProof

open Finset OMA.S_oeis_a399358

/-- The residue representatives used by the OEIS definition enumerate the affine field points. -/
theorem pointCount_field (p : ℕ) [NeZero p] : pointCount p =
    ((Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + 7)).card + 1 := by
  -- The residue equivalence is from @Rolandjg, Left to Solve board note 555639.
  have cast_iff (x y : ℕ) : y ^ 2 % p = (x ^ 3 + 7) % p ↔
      (y : ZMod p) ^ 2 = (x : ZMod p) ^ 3 + 7 := by
    rw [← ZMod.natCast_eq_natCast_iff']
    norm_cast
  unfold pointCount
  congr 1
  apply Finset.card_nbij' (fun xy => ((xy.1 : ZMod p), (xy.2 : ZMod p)))
    (fun xy => (xy.1.val, xy.2.val))
  · intro xy hxy
    exact mem_filter.mpr ⟨mem_univ _, (cast_iff _ _).mp (mem_filter.mp hxy).2⟩
  · intro xy hxy
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr xy.1.val_lt, mem_range.mpr xy.2.val_lt⟩,
      (cast_iff _ _).mpr ?_⟩
    simpa only [ZMod.natCast_zmod_val] using (mem_filter.mp hxy).2
  · intro xy hxy
    obtain ⟨hx, hy⟩ := mem_product.mp (mem_filter.mp hxy).1
    exact Prod.ext (ZMod.val_natCast_of_lt (mem_range.mp hx))
      (ZMod.val_natCast_of_lt (mem_range.mp hy))
  · intro xy _
    exact Prod.ext (ZMod.natCast_zmod_val _) (ZMod.natCast_zmod_val _)

end CurveCountProof

namespace CurveCountProof

/-- Quadratic reciprocity changes the sign at the two primes congruent to
three modulo four, while the class of p modulo seven is the square one. -/
theorem seven_nonsquare (p : ℕ) [Fact p.Prime] (h : p % 84 = 43) :
    ∀ y : ZMod p, y^2 ≠ 7 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hp4 : p % 4 = 3 := by omega
  have hp7 : p % 7 = 1 := by omega
  have flip := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three
    (p := p) (q := 7) hp4 (by decide) (by omega)
  intro y hy
  have hsq : IsSquare ((7 : ℕ) : ZMod p) := ⟨y, by simpa [pow_two] using hy.symm⟩
  apply flip.mp hsq
  rw [← ZMod.natCast_mod p 7, hp7, Nat.cast_one]
  exact ⟨1, by simp⟩

end CurveCountProof

namespace CurveCountProof

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f29c9f5d6c9a47b6d440eb78150d0b1fcf526ecd/reductions/mo-474015.R1.lean#L54-L88 (via LTS Wiki)
lemma exists_primitive_cube_root {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    ∃ ω : ZMod p, ω ≠ 1 ∧ ω ^ 3 = 1 ∧ ω ^ 2 + ω + 1 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_gt3 : 3 < p := by
    have h2 : 2 ≤ p := hp.two_le
    omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
  have hdvd : 3 ∣ p - 1 := by omega
  obtain ⟨k, hk⟩ := hdvd
  have hk_pos : 0 < k := by omega
  have hk_lt : k < orderOf g := by omega
  let u : (ZMod p)ˣ := g ^ k
  have hu3 : u ^ 3 = 1 := by
    show (g ^ k) ^ 3 = 1
    rw [← pow_mul, mul_comm, ← hk, ← hord, pow_orderOf_eq_one]
  have hu_ne : u ≠ 1 := by
    intro h1
    have hle : orderOf g ≤ k := orderOf_le_of_pow_eq_one hk_pos h1
    omega
  have hu3_val : (u : ZMod p) ^ 3 = 1 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg (fun x : (ZMod p)ˣ => (x : ZMod p)) hu3
  refine ⟨(u : ZMod p), ?_, hu3_val, ?_⟩
  · intro h
    exact hu_ne (Units.ext h)
  · have hfac : ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + (u : ZMod p) + 1) = 0 := by
      calc
        ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + (u : ZMod p) + 1)
            = (u : ZMod p) ^ 3 - 1 := by ring
        _ = 0 := by rw [hu3_val, sub_self]
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exact absurd (sub_eq_zero.mp h0) (fun h => hu_ne (Units.ext h))
    · exact h0

theorem cube_fiber_dvd (p : ℕ) [Fact p.Prime] (h : p % 84 = 43) (b : ZMod p)
    (hb : b ≠ 0) : 3 ∣ ((Finset.univ : Finset (ZMod p)).filter fun x => x ^ 3 = b).card := by
  classical
  obtain ⟨ω, hne, hpow, _⟩ := exists_primitive_cube_root (Fact.out : p.Prime) (by omega)
  have hroot : IsPrimitiveRoot ω 3 := IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime hpow hne)
  have hset : (Finset.univ.filter fun x : ZMod p => x ^ 3 = b) = Polynomial.nthRootsFinset 3 b := by
    ext x
    simp [Polynomial.mem_nthRootsFinset (by decide : 0 < (3 : ℕ))]
  rw [hset, Polynomial.nthRootsFinset_def, Multiset.toFinset_card_of_nodup (hroot.nthRoots_nodup hb), hroot.card_nthRoots]
  split <;> simp

private theorem square_fiber_le_two (p : ℕ) [Fact p.Prime] (b : ZMod p) :
    ((Finset.univ : Finset (ZMod p)).filter (fun y => y ^ 2 = b)).card ≤ 2 := by
  classical
  have eqRoots : ((Finset.univ : Finset (ZMod p)).filter (fun y => y ^ 2 = b)) =
      (Polynomial.nthRoots 2 b).toFinset := by
    ext y
    simp [Polynomial.mem_nthRoots (by decide : 0 < 2)]
  rw [eqRoots]
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 2 b)

theorem affine_bounds (p : ℕ) [Fact p.Prime] (h : p % 84 = 43) (hn : ∀ y : ZMod p, y ^ 2 ≠ 7) :
    let A := (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + 7)
    A.card ≤ 2 * p ∧ 3 ∣ A.card := by
  classical
  dsimp only
  constructor
  -- Fiber summation adapted from https://github.com/lefttosolve2/open-math-agents/blob/f29c9f5d6c9a47b6d440eb78150d0b1fcf526ecd/reductions/opg-coloring-the-union-of-degenerate-graphs.R1.lean#L238-L244 (via LTS Wiki).
  · rw [Finset.card_filter, Fintype.sum_prod_type]
    calc (∑ x : ZMod p, ∑ y : ZMod p, if y ^ 2 = x ^ 3 + 7 then 1 else 0)
        ≤ ∑ _ : ZMod p, 2 := by
          apply Finset.sum_le_sum
          intro x _
          simpa only [Finset.card_filter] using square_fiber_le_two p (x ^ 3 + 7)
      _ = 2 * p := by simp [Nat.mul_comm]
  · rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.dvd_sum
    intro y _
    have hy : y ^ 2 - 7 ≠ 0 := sub_ne_zero.mpr (hn y)
    have hd := cube_fiber_dvd p h (y ^ 2 - 7) hy
    rw [Finset.card_filter] at hd
    simpa only [eq_sub_iff_add_eq, eq_comm (a := y ^ 2)] using hd

end CurveCountProof

open CurveCountProof in
theorem OMA.solution : OMA.R_oeis_a399358_R1.H4 := by
  intro p hp hmod
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨small, three⟩ := affine_bounds p hmod (seven_nonsquare p hmod)
  rw [pointCount_field]
  constructor <;> omega
