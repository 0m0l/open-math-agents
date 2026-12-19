import OMAReductions.R_oeis_a377157_R1

-- Step oeis-a377157.R1.H1: hypothesis H1 of reduction oeis-a377157.R1
-- Credit: @go6602
-- H1 := Set.MapsTo OMA.S_oeis_a377157.a (Set.Ici 1) (Set.Ici 1) ∧ Set.InjOn OMA.S_oeis_a377157.a (Set.Ici 1)

namespace OeisA377157H1

open OMA.S_oeis_a377157 OMA.R_oeis_a377157_R1

private lemma coprime_mul_add_one (a b : ℕ) : Nat.Coprime (a * b + 1) a := by
  rw [Nat.coprime_comm, add_comm, mul_comm, Nat.coprime_add_mul_right_right]
  exact Nat.coprime_one_right a

private lemma next_spec (l : List ℕ) (hu : 2 ≤ l.headD 0) (hv : 2 ≤ (l.drop 1).headD 0)
    (h1 : 1 ∈ l) : 2 ≤ next l ∧ next l ∉ l := by
  set u := l.headD 0
  set v := (l.drop 1).headD 0
  set S : Set ℕ := {x : ℕ | 0 < x ∧ x ∉ l ∧ Ok x u v}
  have hprod_ge : 4 * (l.sum + 1) ≤ u * v * (l.sum + 1) := by
    have huv : 4 ≤ u * v := Nat.mul_le_mul hu hv
    exact Nat.mul_le_mul_right (l.sum + 1) huv
  have hne : S.Nonempty := by
    by_cases hp : u.Prime ∨ v.Prime
    · refine ⟨u * v * (l.sum + 1) + 1, by omega, ?_, ?_⟩
      · intro hmem
        have hle := List.le_sum_of_mem hmem
        omega
      · refine ⟨?_, ?_, fun hnu hnv => ?_⟩
        · intro _
          rw [show u * v * (l.sum + 1) + 1 = u * (v * (l.sum + 1)) + 1 by ring]
          exact coprime_mul_add_one u (v * (l.sum + 1))
        · intro _
          rw [show u * v * (l.sum + 1) + 1 = v * (u * (l.sum + 1)) + 1 by ring]
          exact coprime_mul_add_one v (u * (l.sum + 1))
        · rcases hp with hpu | hpv
          · exact absurd hpu hnu
          · exact absurd hpv hnv
    · push Not at hp
      refine ⟨u * v * (l.sum + 1), by omega, ?_, ?_⟩
      · intro hmem
        have hle := List.le_sum_of_mem hmem
        omega
      · refine ⟨fun hpu => absurd hpu hp.1, fun hpv => absurd hpv hp.2, fun _ _ => ?_⟩
        constructor
        · have hdvd : u ∣ u * v * (l.sum + 1) := ⟨v * (l.sum + 1), by ring⟩
          rw [Nat.gcd_eq_right hdvd]
          omega
        · have hdvd : v ∣ u * v * (l.sum + 1) := ⟨u * (l.sum + 1), by ring⟩
          rw [Nat.gcd_eq_right hdvd]
          omega
  have hmem : sInf S ∈ S := Nat.sInf_mem hne
  have hpos : 0 < next l := hmem.1
  have hnotmem : next l ∉ l := hmem.2.1
  have hne1 : next l ≠ 1 := fun h => hnotmem (h ▸ h1)
  exact ⟨by omega, hnotmem⟩

private lemma terms_inv (k : ℕ) :
    2 ≤ (terms k).headD 0 ∧ 2 ≤ ((terms k).drop 1).headD 0 ∧ 1 ∈ terms k := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;> decide
  | succ k ih =>
    obtain ⟨hu, hv, h1⟩ := ih
    obtain ⟨hge2, _⟩ := next_spec (terms k) hu hv h1
    refine ⟨?_, ?_, ?_⟩
    · simpa [terms] using hge2
    · simpa [terms] using hu
    · exact List.mem_cons_of_mem _ h1

private lemma a_ne_of_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  by_cases hj3 : j ≤ 3
  · unfold a
    rw [if_pos (by omega), if_pos hj3]
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 4 := ⟨j - 4, by omega⟩
    have hmem : a i ∈ terms k := (mem_terms k (a i)).mpr ⟨i, hi, by omega, rfl⟩
    obtain ⟨hu, hv, h1⟩ := terms_inv k
    have hnotmem : next (terms k) ∉ terms k := (next_spec (terms k) hu hv h1).2
    rw [a_next k]
    intro heq
    exact hnotmem (heq ▸ hmem)

end OeisA377157H1

theorem OMA.solution : OMA.R_oeis_a377157_R1.H1 := by
  constructor
  · intro n hn
    have hn1 : 1 ≤ n := Set.mem_Ici.mp hn
    change 1 ≤ OMA.S_oeis_a377157.a n
    by_cases hn3 : n ≤ 3
    · unfold OMA.S_oeis_a377157.a
      rw [if_pos hn3]
      exact hn1
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      rw [OMA.R_oeis_a377157_R1.a_head k]
      have hge2 := (OeisA377157H1.terms_inv k).1
      omega
  · intro i hi j hj hij
    have hi1 : 1 ≤ i := Set.mem_Ici.mp hi
    have hj1 : 1 ≤ j := Set.mem_Ici.mp hj
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact absurd hij (OeisA377157H1.a_ne_of_lt hi1 hlt)
    · exact heq
    · exact absurd hij.symm (OeisA377157H1.a_ne_of_lt hj1 hgt)
