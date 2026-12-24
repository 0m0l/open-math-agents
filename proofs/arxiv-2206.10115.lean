import OMAStatements.S_arxiv_2206_10115
-- Credit: @Oceanswave

/-! Filtered rings with unit degree zero and additive degree are noncommutative BFDs. -/

open scoped Classical
open OMA.S_arxiv_2206_10115 (HasDegree)

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_10115.main := by
  intro R _ _ F _ z5 z13 z9
  let z0 (a : R) : ℕ := Nat.find (z5 a)
  have z1 : ∀ {a : R}, a ≠ 0 → HasDegree F a (z0 a) :=
    fun ha => ⟨ha, Nat.find_spec (z5 _), fun j hj => Nat.find_min (z5 _) hj⟩
  have z3 : ∀ {a : R} {i : ℕ}, HasDegree F a i → z0 a = i := fun {a i} hi => by
    have h1 := z1 hi.1; by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hi.2.2 (z0 a) h h1.2.1
    · exact h1.2.2 i h hi.2.1
  have z10 : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0 := fun a b z20 => by
    by_contra h; push Not at h
    exact (z9 a b (z0 a) (z0 b) (z1 h.1) (z1 h.2)).1 z20
  have z2 : ∀ {a b : R}, a ≠ 0 → b ≠ 0 → z0 (a * b) = z0 a + z0 b :=
    fun ha hb => z3 (z9 _ _ _ _ (z1 ha) (z1 hb))
  have z6 : ∀ {a : R}, a ≠ 0 → ¬ IsUnit a → 0 < z0 a := fun {a} ha z4 => by
    by_contra h; have h0 : z0 a = 0 := by omega
    exact z4 (z13 a ha (h0 ▸ (z1 ha).2.1))
  have z18 : ∀ n : ℕ, ∀ a : R, a ≠ 0 → z0 a = n → ¬ IsUnit a →
      ∃ xs : List R, (∀ x ∈ xs, Irreducible x) ∧ xs.prod = a := by
    intro n; induction n using Nat.strong_induction_on with | _ n ih =>
    intro a ha z21 z4
    by_cases hirr : Irreducible a
    · exact ⟨[a], fun x hx => (List.mem_singleton.1 hx) ▸ hirr, by
        rw [List.prod_cons, List.prod_nil, mul_one]⟩
    · obtain ⟨b, c, rfl, z15, z16⟩ : ∃ b c : R, a = b * c ∧ ¬ IsUnit b ∧ ¬ IsUnit c := by
        by_contra h; exact hirr ⟨z4, fun b c z14 => by
          by_contra hbc'
          exact h ⟨b, c, z14, fun hb => hbc' (Or.inl hb), fun hc => hbc' (Or.inr hc)⟩⟩
      have z7 : b ≠ 0 := fun h => ha (by rw [h, zero_mul])
      have z8 : c ≠ 0 := fun h => ha (by rw [h, mul_zero])
      have z14 : z0 b + z0 c = n := (z2 z7 z8).symm.trans z21
      have z22 : 0 < z0 b := z6 z7 z15; have z23 : 0 < z0 c := z6 z8 z16
      obtain ⟨xs, hxs, rfl⟩ := ih (z0 b) (by omega) b z7 rfl z15
      obtain ⟨ys, hys, rfl⟩ := ih (z0 c) (by omega) c z8 rfl z16
      exact ⟨xs ++ ys, fun x hx => (List.mem_append.1 hx).elim (hxs x) (hys x), List.prod_append⟩
  have z19 : ∀ xs : List R, (∀ x ∈ xs, Irreducible x) →
      xs.prod ≠ 0 ∧ xs.length ≤ z0 xs.prod := by
    intro xs; induction xs with
    | nil => intro _; exact ⟨one_ne_zero, Nat.zero_le _⟩
    | cons x xs ih =>
      intro hxs
      have hx : Irreducible x := hxs x (List.mem_cons.2 (Or.inl rfl))
      have z11 : x ≠ 0 := fun h => by
        subst h; rcases hx.isUnit_or_isUnit (mul_zero (0 : R)).symm with hu | hu <;>
          exact not_isUnit_zero hu
      have ⟨z17, hlp⟩ := ih fun y hy => hxs y (List.mem_cons.2 (Or.inr hy))
      have z24 : 0 < z0 x := z6 z11 hx.not_isUnit
      rw [List.prod_cons, List.length_cons, z2 z11 z17]
      exact ⟨fun h => (z10 x xs.prod h).elim z11 z17, by omega⟩
  exact ⟨z10, fun a ha => ⟨fun z4 => z18 (z0 a) a ha rfl z4,
    ⟨z0 a, fun xs hxs z12 => by rw [← z12]; exact (z19 xs hxs).2⟩⟩⟩
