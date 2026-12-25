import OMAStatements.S_mo_426222

open OMA.S_mo_426222

private theorem sum_lower (d : List ℕ) (hd : ∀ x ∈ d, 2 ≤ x) :
    2 * d.length ≤ d.sum := by
  induction d with
  | nil => simp
  | cons a t ih =>
    have ha := hd a (by simp)
    have ht := ih (fun x hx => hd x (by simp [hx]))
    simp only [List.length_cons, List.sum_cons]
    omega

private theorem degrees (d : List ℕ) (hn : d ≠ []) (hd : ∀ x ∈ d, 2 ≤ x)
    (hs : d.sum = d.length + 3) : d.prod ∈ ({4, 6, 8} : Finset ℕ) := by
  have hl := sum_lower d hd
  rcases d with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, t⟩⟩⟩⟩
  · contradiction
  · simp at hs
    simp [hs]
  · have ha := hd a (by simp)
    have hb := hd b (by simp)
    simp at hs
    have hab : (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) := by omega
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · have ha := hd a (by simp)
    have hb := hd b (by simp)
    have hc := hd c (by simp)
    simp at hs
    have habc : a = 2 ∧ b = 2 ∧ c = 2 := by omega
    rcases habc with ⟨rfl, rfl, rfl⟩
    decide
  · simp only [List.length_cons] at hl hs
    omega

private theorem primitive_squarefree (P : Type u) [AddCommGroup P]
    (B : P →+ P →+ ℤ) (h : P) (k : ℤ)
    (he : ∀ x, 2 ∣ B x x) (hh : B h h = 2 * k)
    (hk : Squarefree k) : IsPrimitive h := by
  intro n D hD
  subst h
  obtain ⟨z, hz⟩ := he D
  have hl : B (n • D) (n • D) = n • B D (n • D) :=
    (B.flip (n • D)).map_zsmul n D
  rw [hl, (B D).map_zsmul, zsmul_eq_mul, zsmul_eq_mul] at hh
  have hd : n * n ∣ k := by
    refine ⟨z, ?_⟩
    rw [hz] at hh
    have heq : 2 * ((n * n) * z) = 2 * k := by
      calc
        2 * ((n * n) * z) = n * (n * (2 * z)) := by ring
        _ = 2 * k := hh
    omega
  exact Int.isUnit_iff.mp (hk n hd)

private theorem primitive_pairing (P : Type u) [AddCommGroup P]
    (B : P →+ P →+ ℤ) (h C : P) (hh : B h C = 1) : IsPrimitive h := by
  intro n D hD
  subst h
  have hl : B (n • D) C = n • B D C := (B.flip C).map_zsmul n D
  rw [hl, zsmul_eq_mul] at hh
  exact Int.isUnit_iff.mp (isUnit_iff_exists.mpr ⟨B D C, hh, by rwa [mul_comm]⟩)

private theorem small_squarefree (k : ℕ) (hp : 0 < k) (hb : k ≤ 11)
    (h4 : ¬ 4 ∣ k) (h9 : ¬ 9 ∣ k) : Squarefree k := by
  intro d hd
  have hsq := Nat.le_of_dvd hp hd
  have hbound : d ≤ 3 := by
    by_contra! h
    have hm := Nat.mul_le_mul h h
    omega
  interval_cases d
  · simp at hd
    omega
  · exact isUnit_one
  · exact (h4 hd).elim
  · exact (h9 hd).elim

theorem OMA.solution : type_of% @OMA.S_mo_426222.main := by
  refine ⟨by decide, degrees, primitive_squarefree, primitive_pairing, ?_, ?_⟩
  · simp only [← Int.squarefree_natAbs]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide⟩ <;>
      exact small_squarefree _ (by decide) (by decide) (by decide) (by decide)
  · norm_num [weightedHypDeg, List.prod_cons]
