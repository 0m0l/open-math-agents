import OMAStatements.S_oeis_a264354

/- Wolfdieter Lang's class bound (OEIS A264354). First proof: PR #95665.
For a primitive solution modulo 8, the slope r = xy satisfies x = ry and
r² = D. Equal slopes imply both of Nagell's congruences. -/

open OMA.S_oeis_a264354

private theorem pellSlope : ∀ d x y : ZMod 8, x ^ 2 - (d + d) * y ^ 2 = 0 →
    (∃ u v, u * x + v * y = 1) → (x * y) ^ 2 = d + d ∧ x = (x * y) * y := by
  decide

private theorem pair : ∀ d a b c : ZMod 8,
    a ^ 2 = d + d → b ^ 2 = d + d → c ^ 2 = d + d → a = b ∨ a = c ∨ b = c := by
  decide

theorem OMA.solution : type_of% @OMA.S_oeis_a264354.main := by
  rintro D _ ⟨d, rfl⟩ _ s hs
  let x (i : Fin 3) : ZMod 8 := (s i).1
  let y (i : Fin 3) : ZMod 8 := (s i).2
  let r i := x i * y i
  have facts (i) : (r i) ^ 2 = (d : ZMod 8) + d ∧ x i = r i * y i := by
    obtain ⟨eqn, prim⟩ := hs i
    obtain ⟨u, v, bez⟩ := Int.isCoprime_iff_gcd_eq_one.mpr prim
    apply pellSlope
    · have h := congrArg (fun z : ℤ => (z : ZMod 8)) eqn
      push_cast at h
      exact h
    · refine ⟨(u : ZMod 8), (v : ZMod 8), ?_⟩
      simpa [x, y] using congrArg (fun z : ℤ => (z : ZMod 8)) bez
  have related (i j : Fin 3) (h : r i = r j) : SameClass (d + d) (s i) (s j) := by
    apply And.intro <;> apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
    · grind
    · grind
  rcases pair d _ _ _ (facts 0).1 (facts 1).1 (facts 2).1 with h | h | h
  · grind
  · grind
  · grind
