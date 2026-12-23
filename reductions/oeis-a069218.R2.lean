import OMAStatements.S_oeis_a069218

-- Reduction oeis-a069218.R2 of A069218: a(1)=1, a(2)=8; for n >= 1, a(n+2)=(a(n+1)+a(n))/3 if (a(n+1)+a(n)==0 (mod 3)); a(n+2)=(a(n+1)+a(n))/2 if (a(n+1)+a(n)==0 (mod 2))
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a069218_R2

open OMA.S_oeis_a069218 Filter

/-- Recurrence of division by three. -/
def H1 : Prop := ∀ N : ℕ, ∃ i, N ≤ i ∧ 3 ∣ a (i+1) + a (i+2)

/-- Distinguish marked positions using a finite block of divisors. -/
def H2 : Prop :=
  let d := fun i : ℕ => if 3 ∣ a (i+1) + a (i+2) then 3 else
    if 2 ∣ a (i+1) + a (i+2) then 2 else 1
  ∀ i j : ℕ, i < j → 3 ∣ a (i+1) + a (i+2) → 3 ∣ a (j+1) + a (j+2) →
    ∃ k < 3*(i+j+7), d (i+k) ≠ d (j+k)

/-- A pair is recovered from its divisor word. The absolute determinant
of two pairs is multiplied by the reciprocal of each common divisor.
At least one in each three steps divides by two or three. -/
lemma coding :
    ((type_of% @OMA.S_oeis_a069218.main) → H2) ∧
    (H1 → H2 → type_of% @OMA.S_oeis_a069218.main) := by
  let X (i : ℕ) := a (i+1)
  let D (i : ℕ) := if 3 ∣ X i + X (i+1) then 3 else if 2 ∣ X i + X (i+1) then 2 else 1

  have recX (i : ℕ) : D i * X (i+2) = X i + X (i+1) := by
    change D i * step (X (i+1) + X i) = _
    rw [add_comm]
    unfold step D
    split
    · exact Nat.mul_div_cancel' (by assumption)
    split
    · exact Nat.mul_div_cancel' (by assumption)
    · exact one_mul _

  have bounds (i : ℕ) : 0 < D i ∧ D i ≤ 3 := by
    unfold D
    split_ifs <;> decide

  have inv (i : ℕ) : 0 < X i ∧ 0 < X (i+1) ∧ X i < 3*X (i+1) ∧
      (X i).Coprime (X (i+1)) ∧ X i ≤ 2^(i+3) ∧ X (i+1) ≤ 2^(i+3) := by
    induction i with
    | zero => decide
    | succ i ih =>
      obtain ⟨hx,hy,_,hc,hu,hv⟩ := ih
      have h := recX i
      have he := Nat.mul_le_mul_right (X (i+2)) (bounds i).2
      have hl := Nat.mul_le_mul_right (X (i+2)) (show 1 ≤ D i from (bounds i).1)
      rw [one_mul] at hl
      have cp : (X (i+1)).Coprime (X (i+2)) := by
        apply Nat.Coprime.of_dvd_right (dvd_mul_left (X (i+2)) (D i))
        rw [h]
        simpa using hc.symm
      rw [show i.succ+3=i+3+1 by omega,pow_succ]
      change 0 < X (i+1) ∧ 0 < X (i+2) ∧ X (i+1) < 3*X (i+2) ∧ _ ∧ X (i+1) ≤ 2^(i+3)*2 ∧ X (i+2) ≤ 2^(i+3)*2
      exact ⟨hy,by omega,by omega,cp,by omega,by omega⟩

  have three (i : ℕ) : 2 ≤ D i*D (i+1)*D (i+2) := by
    have h : ∀ j, D j = 1 → ¬2 ∣ X j + X (j+1) := by
      intro j
      unfold D
      split_ifs <;> simp_all
    have h0 := bounds i
    have h1 := bounds (i+1)
    have h2 := bounds (i+2)
    have m : D i ≠ 1 ∨ D (i+1) ≠ 1 ∨ D (i+2) ≠ 1 := by
      by_contra! hn
      obtain ⟨u,v,w⟩ := hn
      have a := h _ u
      have b := h _ v
      have c := h _ w
      have p := recX i
      have q := recX (i+1)
      rw [u,one_mul] at p
      rw [v,one_mul] at q
      simp only [Nat.add_assoc] at a b c p q
      norm_num at a b c p q
      omega
    have aux : 2 ≤ D i * D (i+1) ∨ 2 ≤ D (i+2) := by
      rcases m with m|m|m
      · exact Or.inl (Nat.mul_le_mul (show 2 ≤ D i by omega) h1.1)
      · exact Or.inl (Nat.mul_le_mul h0.1 (show 2 ≤ D (i+1) by omega))
      · right; omega
    rcases aux with u|u
    · exact Nat.mul_le_mul u (show 1 ≤ D (i+2) from h2.1)
    · exact Nat.mul_le_mul (Nat.mul_le_mul h0.1 h1.1) u

  let W (i j : ℕ) := Nat.dist (X i * X (j+1)) (X j * X (i+1))

  have turn (i j : ℕ) (h : D i = D j) :
      W i j = D i * W (i+1) (j+1) := by
    unfold W
    rw [← Nat.dist_mul_left]
    have e : D i * (X (i+1) * X (j+2)) = X j * X (i+1) + X (i+1)*X (j+1) := by
      rw [h,mul_left_comm,recX]
      ring
    have f : D i * (X (j+1) * X (i+2)) = X i * X (j+1) + X (i+1)*X (j+1) := by
      rw [mul_left_comm,recX]
      ring
    change _ = Nat.dist (D i * (X (i+1) * X (j+2))) (D i * (X (j+1) * X (i+2)))
    rw [e,f,Nat.dist_add_add_right,Nat.dist_comm]

  have shrink (m i j : ℕ) (h : ∀ k < 3*m, D (i+k) = D (j+k)) (hne : W i j ≠ 0) :
      2^m ≤ W i j := by
    induction m generalizing i j with
    | zero => exact Nat.one_le_iff_ne_zero.mpr hne
    | succ m ih =>
      have e : W i j = (D i * D (i+1) * D (i+2)) * W (i+3) (j+3) := by
        rw [turn i j (h 0 (by omega)),turn (i+1) (j+1) (h 1 (by omega)),
          turn (i+2) (j+2) (h 2 (by omega))]
        simp only [mul_assoc]
      rw [e] at hne ⊢
      rw [pow_succ']
      apply Nat.mul_le_mul (three i)
      apply ih (i+3) (j+3) _ (right_ne_zero_of_mul hne)
      intro k hk
      have hk2 := h (3+k) (by omega)
      rw [← Nat.add_assoc i 3 k,← Nat.add_assoc j 3 k] at hk2
      exact hk2

  have recover (i j : ℕ)
      (h : ∀ k < 3*(i+j+7), D (i+k) = D (j+k)) :
      X i = X j ∧ X (i+1) = X (j+1) := by
    obtain ⟨hi,_,_,hci,hi0,hi1⟩ := inv i
    obtain ⟨hj,_,_,hcj,hj0,hj1⟩ := inv j
    have hu : W i j ≤ 2^(i+3)*2^(j+3) := by
      have h1 := Nat.mul_le_mul hi0 hj1
      have h2 := Nat.mul_le_mul hj0 hi1
      rw [mul_comm (2^(j+3))] at h2
      unfold W Nat.dist
      omega
    have z : W i j = 0 := by
      by_contra he
      have hl := shrink _ i j h he
      rw [← pow_add,show i+3+(j+3)=i+j+6 by omega] at hu
      rw [show i+j+7=i+j+6+1 by omega,pow_succ] at hl
      have : 0 < (2:ℕ)^(i+j+6) := by positivity
      omega
    have e : X i * X (j+1) = X j * X (i+1) := by
      unfold W Nat.dist at z
      omega
    have l := hci.dvd_of_dvd_mul_right (show X i ∣ X j * X (i+1) by rw [← e]; exact dvd_mul_right ..)
    have r := hcj.dvd_of_dvd_mul_right (show X j ∣ X i * X (j+1) by rw [e]; exact dvd_mul_right ..)
    have he := Nat.dvd_antisymm l r
    rw [he] at e
    exact ⟨he,(Nat.mul_left_cancel hj e).symm⟩

  have advance {i j : ℕ} (h : X i = X j ∧ X (i+1) = X (j+1)) (k : ℕ) :
      X (i+k) = X (j+k) ∧ X (i+k+1) = X (j+k+1) := by
    induction k with
    | zero => exact h
    | succ k ih =>
      refine ⟨ih.2,?_⟩
      change step (X (i+k+1)+X (i+k)) = step (X (j+k+1)+X (j+k))
      rw [ih.1,ih.2]

  have escape (hinj : Function.Injective (fun i : ℕ => (X i,X (i+1)))) :
      Tendsto a atTop atTop := by
    rw [tendsto_atTop]
    intro b
    have hf := ((Set.finite_Iic (3*b)).prod (Set.finite_Iic b)).preimage
      (f := fun i : ℕ => (X i,X (i+1))) hinj.injOn
    obtain ⟨N,hN⟩ := hf.bddAbove
    filter_upwards [eventually_ge_atTop (N+3)] with n hn
    by_contra! he
    have e : X (n-2+1) = a n := by unfold X; rw [show n-2+1+1=n by omega]
    have h := (inv (n-2)).2.2.1
    have hu : n-2 ≤ N := hN (show X (n-2) ≤ 3*b ∧ X (n-2+1) ≤ b from ⟨by omega,by omega⟩)
    omega

  have repeat_impossible (ha : Tendsto a atTop atTop) (i j : ℕ) (hij : i < j)
      (h : X i = X j ∧ X (i+1) = X (j+1)) : False := by
    have e : ∀ t : ℕ, X (i+(j-i)*t) = X i := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [mul_add,mul_one,show i+((j-i)*t+(j-i))=j+(j-i)*t by omega,
          ← (advance h ((j-i)*t)).1,ih]
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_atTop.mp ha) (X i+1))
    have hl : N ≤ (j-i)*N := by simpa using Nat.mul_le_mul_right N (show 1 ≤ j-i by omega)
    have hh : X i+1 ≤ X (i+(j-i)*N) := hN _ (by omega)
    rw [e] at hh
    omega



  constructor
  · intro h i j hij _ _
    by_contra! he
    exact repeat_impossible h i j hij (recover i j he)
  · intro freq sep
    have no : ∀ i j, i < j → (X i,X (i+1)) ≠ (X j,X (j+1)) := by
      intro i j hij h
      have he := Prod.mk.inj h
      obtain ⟨r,hr,hdiv⟩ := freq i
      change 3 ∣ X r + X (r+1) at hdiv
      have ht := advance he (r-i)
      rw [show i+(r-i)=r by omega] at ht
      have hj : 3 ∣ X (j+(r-i)) + X (j+(r-i)+1) := by rwa [← ht.1,← ht.2]
      obtain ⟨k,_,hk⟩ := sep r (j+(r-i)) (by omega) hdiv hj
      apply hk
      change D (r+k) = D (j+(r-i)+k)
      unfold D
      have f := advance ht k
      rw [f.1,f.2]
    apply escape
    intro i j h
    rcases lt_trichotomy i j with l|e|g
    · exact (no i j l h).elim
    · exact e
    · exact (no j i g h.symm).elim

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069218.main := coding.2

end OMA.R_oeis_a069218_R2
