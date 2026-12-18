import OMAStatements.S_mse_453864

-- Credit: @bigdegenenergy

namespace OMA.R_mse_453864_R2

open OMA.S_mse_453864 (lucas)

-- A linear-time computation of successive Lucas values.
private theorem lucasFold (n : ℕ) :
    (List.range n).foldl (fun (s : ℤ × ℤ) _ => (s.2, s.2 + s.1)) (2, 1) =
      (lucas n, lucas (n + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    change (lucas (n + 1), lucas (n + 1) + lucas n) = (lucas (n + 1), lucas (n + 2))
    simp only [lucas]

-- Enumerate p and y, testing whether the residual is among the bounded
-- squares, before checking the corresponding Lucas congruence.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem boundedTable :
    ∀ (a : Fin 400) (b : Fin 25),
      let p := a.val
      let y : ℤ := (b.val : ℤ) - 12
      let d := 2 * (p : ℤ) - 5 * y ^ 2
      if p % 20 = 3 ∨ p % 20 = 7 then
        if p.Prime then
          if d ∈ (List.range 29).map (fun m : ℕ => (m : ℤ) ^ 2) then
            let k := (p + 1) / 4
            let l := ((List.range k).foldl (fun (s : ℤ × ℤ) _ => (s.2, s.2 + s.1)) (2, 1)).1
            if (y ≡ ((p : ℤ) - 1) / 2 [ZMOD 8] ∨ y ≡ -(((p : ℤ) - 1) / 2) [ZMOD 8]) then
              l ≡ (-2 : ℤ) ^ k [ZMOD (p : ℤ)]
            else
              l ≡ -((-2 : ℤ) ^ k) [ZMOD (p : ℤ)]
          else True
        else True
      else True := by
  decide

/-- The Lucas congruence for the twenty eligible primes below 400. -/
def H1 : Prop :=
  ∀ (p : ℕ), p < 400 → p.Prime → (p % 20 = 3 ∨ p % 20 = 7) →
    ∀ (x y : ℤ), 2 * (p : ℤ) = x ^ 2 + 5 * y ^ 2 →
      let k := (p + 1) / 4
      if (y ≡ ((p : ℤ) - 1) / 2 [ZMOD 8] ∨ y ≡ -(((p : ℤ) - 1) / 2) [ZMOD 8]) then
        lucas k ≡ (-2 : ℤ) ^ k [ZMOD (p : ℤ)]
      else
        lucas k ≡ -((-2 : ℤ) ^ k) [ZMOD (p : ℤ)]

/-- The complementary range, left open. -/
def H2 : Prop :=
  ∀ (p : ℕ), 400 ≤ p → p.Prime → (p % 20 = 3 ∨ p % 20 = 7) →
    ∀ (x y : ℤ), 2 * (p : ℤ) = x ^ 2 + 5 * y ^ 2 →
      let k := (p + 1) / 4
      if (y ≡ ((p : ℤ) - 1) / 2 [ZMOD 8] ∨ y ≡ -(((p : ℤ) - 1) / 2) [ZMOD 8]) then
        lucas k ≡ (-2 : ℤ) ^ k [ZMOD (p : ℤ)]
      else
        lucas k ≡ -((-2 : ℤ) ^ k) [ZMOD (p : ℤ)]

theorem bounded : H1 := by
  intro p hlt hp hm x y hxy
  have hplt : (p : ℤ) < 400 := by exact_mod_cast hlt
  have hylo : -12 ≤ y := by
    by_contra hn
    have hh := mul_nonneg (show 0 ≤ -13 - y by omega) (show 0 ≤ 13 - y by omega)
    nlinarith [sq_nonneg x]
  have hyhi : y ≤ 12 := by
    by_contra hn
    have hh := mul_nonneg (show 0 ≤ y - 13 by omega) (show 0 ≤ y + 13 by omega)
    nlinarith [sq_nonneg x]
  let b : Fin 25 := ⟨(y + 12).toNat, by omega⟩
  have hyb : (b.val : ℤ) - 12 = y := by
    dsimp [b]
    omega
  have heq : 2 * (p : ℤ) - 5 * y ^ 2 = x ^ 2 := by linarith
  have hx : x.natAbs < 29 := by
    apply (Int.natAbs_lt_iff_sq_lt (b := (29 : ℤ))).mpr
    nlinarith [sq_nonneg y]
  have hd : 2 * (p : ℤ) - 5 * y ^ 2 ∈ (List.range 29).map (fun m : ℕ => (m : ℤ) ^ 2) := by
    rw [heq, ← Int.natAbs_pow_two x]
    exact List.mem_map.mpr ⟨x.natAbs, List.mem_range.mpr hx, rfl⟩
  have h := boundedTable ⟨p, hlt⟩ b
  simpa only [Fin.val_mk, hyb, if_pos hm, if_pos hp, if_pos hd, lucasFold] using h

theorem main : H1 → H2 → type_of% @OMA.S_mse_453864.main := by
  intro hsmall hlarge p hp hm x y hxy
  by_cases h : p < 400
  · exact hsmall p h hp hm x y hxy
  · exact hlarge p (Nat.le_of_not_gt h) hp hm x y hxy

end OMA.R_mse_453864_R2
