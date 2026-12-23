import OMAReductions.R_Erdos883_erdos_883_parts_i_R2

open Finset

namespace OMA.S1E883

/-- Three distinct pairwise coprime elements. -/
def Tri (A : Finset ℕ) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A,
    x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ x.Coprime y ∧ y.Coprime z ∧ z.Coprime x

lemma tri_mono {A B : Finset ℕ} (h : A ⊆ B) (t : Tri A) : Tri B := by
  obtain ⟨x, hx, y, hy, z, hz, h1⟩ := t
  exact ⟨x, h hx, y, h hy, z, h hz, h1⟩

/-- Coprimality of `s + a` and `s + a + d` only depends on `s % 60` when `d ∣ 60`. -/
lemma cop_of (s a d : ℕ) (hd : d ∣ 60) (h : Nat.gcd ((s % 60 + a) % d) d = 1) :
    Nat.Coprime (s + a) (s + a + d) := by
  rw [Nat.coprime_self_add_right, Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
  obtain ⟨c, hc⟩ := hd
  have e : s + a = (s % 60 + a) + d * (c * (s / 60)) := by
    have := Nat.mod_add_div s 60
    rw [hc] at this ⊢
    rw [← Nat.mul_assoc]
    omega
  rw [e, Nat.add_mul_mod_self_left]
  exact h

lemma table : ∀ r < 60, ∀ m < 6, ∃ a < 6, ∃ b < 6, ∃ c < 6, a < b ∧ b < c ∧
    a ≠ m ∧ b ≠ m ∧ c ≠ m ∧
    Nat.gcd ((r + a) % (b - a)) (b - a) = 1 ∧
    Nat.gcd ((r + b) % (c - b)) (c - b) = 1 ∧
    Nat.gcd ((r + a) % (c - a)) (c - a) = 1 := by
  decide

lemma dvd60 (d : ℕ) (h1 : 0 < d) (h2 : d ≤ 5) : d ∣ 60 := by
  interval_cases d <;> decide

lemma cop_off (s a b : ℕ) (hab : a < b) (hb : b < 6)
    (h : Nat.gcd ((s % 60 + a) % (b - a)) (b - a) = 1) : Nat.Coprime (s + a) (s + b) := by
  have e : s + b = s + a + (b - a) := by omega
  rw [e]
  exact cop_of s a (b - a) (dvd60 _ (by omega) (by omega)) h

/-- Five of six consecutive integers always contain a pairwise coprime triple. -/
lemma window (s : ℕ) (B : Finset ℕ) (hB : B ⊆ Icc s (s + 5)) (h5 : 5 ≤ B.card) : Tri B := by
  have two : ∀ i j : ℕ, i < 6 → j < 6 → i ≠ j → s + i ∈ B ∨ s + j ∈ B := by
    intro i j hi hj hij
    by_contra hn
    push Not at hn
    have hsub : B ⊆ ((Icc s (s + 5)).erase (s + i)).erase (s + j) := by
      intro x hx
      refine mem_erase.2 ⟨fun e => hn.2 (e ▸ hx), mem_erase.2 ⟨fun e => hn.1 (e ▸ hx), hB hx⟩⟩
    have hc := card_le_card hsub
    rw [card_erase_of_mem (mem_erase.2 ⟨by omega, mem_Icc.2 ⟨by omega, by omega⟩⟩),
      card_erase_of_mem (mem_Icc.2 ⟨by omega, by omega⟩), Nat.card_Icc] at hc
    omega
  obtain ⟨m, hm6, hm⟩ : ∃ m < 6, ∀ i < 6, i ≠ m → s + i ∈ B := by
    by_cases hex : ∃ m < 6, s + m ∉ B
    · obtain ⟨m, hm6, hmB⟩ := hex
      refine ⟨m, hm6, fun i hi him => ?_⟩
      rcases two i m hi hm6 him with h | h
      · exact h
      · exact absurd h hmB
    · push Not at hex
      exact ⟨0, by omega, fun i hi _ => hex i hi⟩
  obtain ⟨a, ha, b, hb, c, hc, hab, hbc, ham, hbm, hcm, g1, g2, g3⟩ :=
    table (s % 60) (Nat.mod_lt _ (by omega)) m hm6
  refine ⟨s + a, hm a ha ham, s + b, hm b hb hbm, s + c, hm c hc hcm,
    by omega, by omega, by omega, cop_off s a b hab hb g1, cop_off s b c hbc hc g2,
    (cop_off s a c (by omega) hc g3).symm⟩

/-- Without a coprime triple, a subset of `[2, m]` has at most as many elements as the
multiples of two or three up to `m`. -/
lemma bound : ∀ m : ℕ, ∀ A : Finset ℕ, A ⊆ Icc 2 m → ¬ Tri A →
    A.card ≤ m / 2 + m / 3 - m / 6 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro A hA hT
    by_cases hm : m ≤ 6
    · have hc := card_le_card hA
      rw [Nat.card_Icc] at hc
      by_cases hm4 : m ≤ 4
      · interval_cases m <;> omega
      · by_contra hlt
        have heq : A = Icc 2 m := eq_of_subset_of_card_le hA (by rw [Nat.card_Icc]; omega)
        apply hT
        refine ⟨3, ?_, 4, ?_, 5, ?_, by decide, by decide, by decide, by decide, by decide,
          by decide⟩ <;> rw [heq] <;> exact mem_Icc.2 ⟨by omega, by omega⟩
    · have hlow := ih (m - 6) (by omega) (A.filter (fun x => x ≤ m - 6))
        (fun x hx => by
          obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
          have := mem_Icc.1 (hA hx1)
          exact mem_Icc.2 ⟨this.1, hx2⟩)
        (fun t => hT (tri_mono (filter_subset _ _) t))
      have hhigh : (A.filter (fun x => ¬ x ≤ m - 6)).card ≤ 4 := by
        by_contra h
        apply hT
        refine tri_mono (filter_subset (fun x => ¬ x ≤ m - 6) A)
          (window (m - 5) (A.filter (fun x => ¬ x ≤ m - 6)) ?_ (by omega))
        intro x hx
        obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
        have := mem_Icc.1 (hA hx1)
        exact mem_Icc.2 ⟨by omega, by omega⟩
      have hsplit := card_filter_add_card_filter_not (s := A) (fun x => x ≤ m - 6)
      omega

/-- Without two consecutive elements, a subset of `[2, m]` has at most `m / 2` elements. -/
lemma cons : ∀ m : ℕ, ∀ A : Finset ℕ, A ⊆ Icc 2 m → (∀ x ∈ A, x + 1 ∉ A) →
    A.card ≤ m / 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro A hA hC
    by_cases hm : m ≤ 3
    · have hc := card_le_card hA
      rw [Nat.card_Icc] at hc
      by_cases hm3 : m = 3
      · subst hm3
        by_contra hlt
        have heq : A = Icc 2 3 := eq_of_subset_of_card_le hA (by rw [Nat.card_Icc]; omega)
        exact hC 2 (by rw [heq]; decide) (by rw [heq]; decide)
      · interval_cases m <;> omega
    · have hlow := ih (m - 2) (by omega) (A.filter (fun x => x ≤ m - 2))
        (fun x hx => by
          obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
          have := mem_Icc.1 (hA hx1)
          exact mem_Icc.2 ⟨this.1, hx2⟩)
        (fun x hx h1 => hC x (filter_subset _ _ hx) (filter_subset _ _ h1))
      have hhigh : (A.filter (fun x => ¬ x ≤ m - 2)).card ≤ 1 := by
        by_contra h
        have hsub : A.filter (fun x => ¬ x ≤ m - 2) ⊆ Icc (m - 1) m := by
          intro x hx
          obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
          have := mem_Icc.1 (hA hx1)
          exact mem_Icc.2 ⟨by omega, this.2⟩
        have heq := eq_of_subset_of_card_le hsub (by rw [Nat.card_Icc]; omega)
        have h1 : m - 1 ∈ A := filter_subset _ _ (heq ▸ mem_Icc.2 ⟨le_refl _, by omega⟩)
        have h2 : m - 1 + 1 ∈ A := by
          rw [show m - 1 + 1 = m by omega]
          exact filter_subset _ _ (heq ▸ mem_Icc.2 ⟨by omega, le_refl _⟩)
        exact hC _ h1 h2
      have hsplit := card_filter_add_card_filter_not (s := A) (fun x => x ≤ m - 2)
      omega

end OMA.S1E883

open OMA.S1E883 in
theorem OMA.solution : OMA.R_Erdos883_erdos_883_parts_i_R2.H1 := by
  intro n A hn hA hcard _
  by_cases h1 : 1 ∈ A
  · have hsub : A.erase 1 ⊆ Icc 2 n := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := mem_erase.1 hx
      have := mem_Icc.1 (hA hx2)
      exact mem_Icc.2 ⟨by omega, this.2⟩
    by_contra hno
    have hC : ∀ x ∈ A.erase 1, x + 1 ∉ A.erase 1 := by
      intro x hx hx1
      apply hno
      have hx2 := mem_Icc.1 (hsub hx)
      refine ⟨1, h1, x, mem_of_mem_erase hx, x + 1, mem_of_mem_erase hx1,
        by omega, by omega, by omega, Nat.coprime_one_left _, ?_, Nat.coprime_one_right _⟩
      exact Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
    have hb := cons n _ hsub hC
    rw [card_erase_of_mem h1] at hb
    omega
  · have hsub : A ⊆ Icc 2 n := by
      intro x hx
      have := mem_Icc.1 (hA hx)
      have hx1 : x ≠ 1 := fun e => h1 (e ▸ hx)
      exact mem_Icc.2 ⟨by omega, this.2⟩
    by_contra hno
    have hb := bound n A hsub hno
    omega
