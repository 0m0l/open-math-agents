import OMAReductions.R_mo_66311_R2
-- Credit: @evstki

open OMA.S_mo_66311 (schurCharacter symmetricPowerCharacter)

private def a : Nat.Partition 2 := ⟨{2}, by simp, by simp⟩
private def b : Nat.Partition 2 := ⟨{1,1}, by simp, by simp⟩

private def z : Nat.Partition 0 := ⟨0, by simp, by simp⟩
private def u : Nat.Partition 1 := ⟨{1}, by simp, by simp⟩

variable {n : ℕ} (σ : Equiv.Perm (Fin n))

private def jt (r : List ℕ) : ℤ :=
  (Matrix.of fun i j : Fin r.length =>
    symmetricPowerCharacter σ ((r.get i : ℤ) - i.val + j.val)).det

private theorem cz : schurCharacter z σ = 1 := by
  change jt σ (z.parts.sort (· ≥ ·)) = _
  simp only [z, Multiset.sort_zero]
  have : IsEmpty (Fin ([] : List ℕ).length) := inferInstanceAs (IsEmpty (Fin 0))
  exact Matrix.det_isEmpty

private theorem cu : schurCharacter u σ = symmetricPowerCharacter σ 1 := by
  change jt σ (u.parts.sort (· ≥ ·)) = _
  simp only [u, Multiset.sort_singleton]
  unfold jt
  rw [Matrix.det_fin_one]
  rfl

private theorem ca : schurCharacter a σ = symmetricPowerCharacter σ 2 := by
  change jt σ (a.parts.sort (· ≥ ·)) = _
  simp only [a, Multiset.sort_singleton]
  unfold jt
  rw [Matrix.det_fin_one]
  rfl

private theorem cb : schurCharacter b σ = symmetricPowerCharacter σ 1 *
    symmetricPowerCharacter σ 1 - symmetricPowerCharacter σ 2 := by
  have h : symmetricPowerCharacter σ 0 = 1 := by
    have e (x : Sym (Fin n) 0) : Sym.map σ x = x := Subsingleton.elim _ _
    simp [symmetricPowerCharacter, e]
  change jt σ (b.parts.sort (· ≥ ·)) = _
  rw [show b.parts.sort (· ≥ ·) = [1,1] by simp [b, Multiset.sort_cons]]
  unfold jt
  rw [Matrix.det_fin_two]
  change symmetricPowerCharacter σ 1 * symmetricPowerCharacter σ 1 -
    symmetricPowerCharacter σ 2 * symmetricPowerCharacter σ 0 = _
  rw [h, mul_one]

private theorem casesTwo (p : Nat.Partition 2) : p = a ∨ p = b := by
  obtain ⟨s, hp, hs⟩ := p
  induction s using Multiset.induction_on
  · simp at hs
  rename_i x t ih
  clear ih
  have hx := hp (Multiset.mem_cons_self x t)
  induction t using Multiset.induction_on
  · simp at hs
    subst x
    exact .inl rfl
  rename_i y v ih
  clear ih
  have hy : 0 < y := hp (by simp)
  induction v using Multiset.induction_on
  · simp at hs
    obtain rfl : x = 1 := by omega
    obtain rfl : y = 1 := by omega
    exact .inr rfl
  rename_i w r ih
  clear ih
  have hw : 0 < w := hp (by simp)
  simp only [Multiset.sum_cons] at hs
  omega

private abbrev I := Σ d : Fin 3, Nat.Partition d.val
private def Z : I := ⟨0,z⟩
private def U : I := ⟨1,u⟩
private def A : I := ⟨2,a⟩
private def B : I := ⟨2,b⟩

private theorem ab : a ≠ b := by decide +kernel

private theorem casesI (i : I) : i = Z ∨ i = U ∨ i = A ∨ i = B := by
  obtain ⟨d,p⟩ := i
  fin_cases d
  · change Nat.Partition 0 at p
    obtain rfl := Subsingleton.elim p z
    exact .inl rfl
  · change Nat.Partition 1 at p
    obtain rfl := Subsingleton.elim p u
    exact .inr (.inl rfl)
  · change Nat.Partition 2 at p
    rcases casesTwo p with rfl | rfl
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))

private theorem sumI {M : Type} [AddCommMonoid M] (f : I → M) :
    ∑ i, f i = f Z + (f U + (f A + f B)) := by
  have e : (Finset.univ : Finset I) = {Z,U,A,B} := by
    ext i
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    exact casesI i
  rw [e, Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel), Finset.sum_singleton]

private theorem small (hn : n < 2) : schurCharacter b σ = 0 := by
  rw [cb]
  revert σ
  interval_cases n <;> decide +kernel

theorem OMA.solution : OMA.R_mo_66311_R2.H1 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · apply Fintype.linearIndependent_iff.mpr
    intro g h i
    have e : (Finset.univ : Finset (Nat.Partition 2)) = {a,b} := by
      ext p
      simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
      exact casesTwo p
    rw [e, Finset.sum_insert (by simp [ab]), Finset.sum_singleton] at h
    have ev (τ : Equiv.Perm (Fin 2)) (x y : ℤ)
        (v : symmetricPowerCharacter τ 1 = x ∧ symmetricPowerCharacter τ 2 = y) : g a * y + g b * ((x : ℂ) * x - y) = 0 := by
      simpa [ca, cb, v.1, v.2] using congrFun h τ
    have r := ev 1 2 3 (by decide +kernel)
    have t := ev (Equiv.swap 0 1) 0 1 (by decide +kernel)
    norm_num at r t
    rcases casesTwo i with rfl | rfl
    · linear_combination (r + t) / 4
    · linear_combination (r - 3 * t) / 4
  · intro m hm
    by_contra! h
    apply LinearIndependent.ne_zero b hm
    funext τ
    simp [small τ h]
  · apply Fintype.linearIndependent_iff.mpr
    intro g h i
    rw [sumI] at h
    have ev (τ : Equiv.Perm (Fin 4)) (x y : ℤ)
        (v : symmetricPowerCharacter τ 1 = x ∧ symmetricPowerCharacter τ 2 = y) : g Z + (g U * x + (g A * y + g B * ((x : ℂ) * x - y))) = 0 := by
      simpa [Z, U, A, B, cz, cu, ca, cb, v.1, v.2] using congrFun h τ
    have r := ev (finRotate 4) 0 0 (by decide +kernel)
    have t := ev (Equiv.swap 0 1 * Equiv.swap 2 3) 0 2 (by decide +kernel)
    have q := ev (Equiv.swap 0 1) 2 4 (by decide +kernel)
    have w := ev 1 4 10 (by decide +kernel)
    norm_num at r t q w
    have ha : g A = 0 := by linear_combination (w - 2 * q + 3 * t - 2 * r) / 8
    rcases casesI i with rfl | rfl | rfl | rfl
    · exact r
    · linear_combination (q - r) / 2 - 2 * ha
    · exact ha
    · linear_combination ha - (t - r) / 2
  · intro m hm
    by_contra! h
    by_cases k : m < 2
    · apply LinearIndependent.ne_zero B hm
      funext τ
      simp [B, small τ k]
    let g : I → ℂ := fun i => if i = A then 1 else if i = B then 0 else
      if i = U then if m = 2 then -1 else -2 else if m = 2 then -1 else 0
    have bad := Fintype.linearIndependent_iff.mp hm g
    suffices g A = 0 by simp [g] at this
    apply bad _ A
    rw [sumI]
    funext τ
    have ga : g A = 1 := by simp [g]
    have gb : g B = 0 := by simp [g, A, B, Ne.symm ab]
    have gu : g U = (if m = 2 then -1 else -2) := by simp [g, U, A, B]
    have gz : g Z = (if m = 2 then -1 else 0) := by simp [g, Z, U, A, B]
    interval_cases m
    · have rel : ∀ ρ : Equiv.Perm (Fin 2), symmetricPowerCharacter ρ 2 =
          1 + symmetricPowerCharacter ρ 1 := by decide +kernel
      simp only [ga, gb, gu, gz, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      rw [show schurCharacter Z.2 τ = 1 from cz τ,
        show schurCharacter U.2 τ = symmetricPowerCharacter τ 1 from cu τ,
        show schurCharacter A.2 τ = symmetricPowerCharacter τ 2 from ca τ, rel]
      norm_num
    · have rel : ∀ ρ : Equiv.Perm (Fin 3), symmetricPowerCharacter ρ 2 =
          2 * symmetricPowerCharacter ρ 1 := by decide +kernel
      simp only [ga, gb, gu, gz, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      rw [show schurCharacter Z.2 τ = 1 from cz τ,
        show schurCharacter U.2 τ = symmetricPowerCharacter τ 1 from cu τ,
        show schurCharacter A.2 τ = symmetricPowerCharacter τ 2 from ca τ, rel]
      norm_num
