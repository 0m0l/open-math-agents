import OMAStatements.S_oeis_a262785

namespace OMA.R_oeis_a262785_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Even n →
    n ∉ ({2, 34, 72, 538} : Finset ℕ) →
    ∃ t1 t2 : ℕ × ℕ × ℕ × ℤ, t1 ≠ t2 ∧
      OMA.S_oeis_a262785.P n t1.1 t1.2.1 t1.2.2.1 t1.2.2.2 ∧
      OMA.S_oeis_a262785.P n t2.1 t2.2.1 t2.2.2.1 t2.2.2.2

def H2 : Prop :=
  ∀ n : ℕ, Odd n →
    n ∉ ({1, 9, 45, 49, 97, 241, 337} : Finset ℕ) →
    ∃ t1 t2 : ℕ × ℕ × ℕ × ℤ, t1 ≠ t2 ∧
      OMA.S_oeis_a262785.P n t1.1 t1.2.1 t1.2.2.1 t1.2.2.2 ∧
      OMA.S_oeis_a262785.P n t2.1 t2.2.1 t2.2.2.1 t2.2.2.2

section Helpers

private theorem repSet_finite (n : ℕ) :
    {t : ℕ × ℕ × ℕ × ℤ | OMA.S_oeis_a262785.P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  let B : Finset (ℕ × ℕ × ℕ × ℤ) :=
    Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 2) ×ˢ ({1, -1} : Finset ℤ)
  apply (Finset.finite_toSet B).subset
  rintro ⟨x, y, p, d⟩ ⟨_, hd, hp, heq⟩
  dsimp only at heq
  have hp2 : 2 ≤ p := hp.two_le
  have hmul_lb : 2 * ((p : ℤ) - 1) ≤ (p : ℤ) * ((p : ℤ) + d) := by
    rcases hd with rfl | rfl <;> nlinarith
  have hdiv_lb : (p : ℤ) - 1 ≤ (p : ℤ) * ((p : ℤ) + d) / 2 :=
    Int.le_ediv_of_mul_le (by norm_num) (by linarith)
  have hdiv_nonneg : (0 : ℤ) ≤ (p : ℤ) * ((p : ℤ) + d) / 2 := by
    have : (0 : ℤ) ≤ (p : ℤ) - 1 := by omega
    linarith
  have hx_le : x ≤ n := by nlinarith
  have hy_le : y ≤ n := by nlinarith
  have hp_le : p ≤ n + 1 := by
    have : (p : ℤ) ≤ (n : ℤ) + 1 := by nlinarith
    exact_mod_cast this
  have hd_mem : d ∈ ({1, -1} : Finset ℤ) := by
    rcases hd with rfl | rfl <;> simp
  simp only [B, Finset.mem_coe, Finset.mem_product, Finset.mem_range]
  exact ⟨by omega, by omega, by omega, hd_mem⟩

private theorem a_pos_of_rep {n x y p : ℕ} {d : ℤ}
    (h : OMA.S_oeis_a262785.P n x y p d) :
    0 < OMA.S_oeis_a262785.a n := by
  unfold OMA.S_oeis_a262785.a
  exact (Set.ncard_pos (repSet_finite n)).mpr ⟨(x, y, p, d), h⟩

private theorem two_le_a_of_two_reps {n : ℕ} {t1 t2 : ℕ × ℕ × ℕ × ℤ} (hne : t1 ≠ t2)
    (h1 : OMA.S_oeis_a262785.P n t1.1 t1.2.1 t1.2.2.1 t1.2.2.2)
    (h2 : OMA.S_oeis_a262785.P n t2.1 t2.2.1 t2.2.2.1 t2.2.2.2) :
    2 ≤ OMA.S_oeis_a262785.a n := by
  unfold OMA.S_oeis_a262785.a
  have hlt : 1 < {t : ℕ × ℕ × ℕ × ℤ | OMA.S_oeis_a262785.P n t.1 t.2.1 t.2.2.1 t.2.2.2}.ncard :=
    (Set.one_lt_ncard (repSet_finite n)).mpr ⟨t1, h1, t2, h2, hne⟩
  omega

private theorem exc_pos {n : ℕ}
    (hn : n ∈ ({1, 2, 9, 34, 45, 49, 72, 97, 241, 337, 538} : Finset ℕ)) :
    0 < OMA.S_oeis_a262785.a n := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact a_pos_of_rep (x := 0) (y := 0) (p := 2) (d := -1)
      ⟨by omega, Or.inr rfl, by norm_num, by norm_num⟩
  · exact a_pos_of_rep (x := 0) (y := 1) (p := 2) (d := -1)
      ⟨by omega, Or.inr rfl, by norm_num, by norm_num⟩
  · exact a_pos_of_rep (x := 2) (y := 2) (p := 2) (d := -1)
      ⟨by omega, Or.inr rfl, by norm_num, by norm_num⟩
  · exact a_pos_of_rep (x := 2) (y := 3) (p := 7) (d := -1)
      ⟨by omega, Or.inr rfl, by norm_num, by norm_num⟩
  · exact a_pos_of_rep (x := 1) (y := 4) (p := 7) (d := 1)
      ⟨by omega, Or.inl rfl, by norm_num, by norm_num⟩
  · exact a_pos_of_rep (x := 3) (y := 5) (p := 5) (d := 1)
      ⟨by omega, Or.inl rfl, by norm_num, by norm_num⟩
  · exact a_pos_of_rep (x := 1) (y := 4) (p := 11) (d := -1)
      ⟨by omega, Or.inr rfl, by norm_num, by norm_num⟩
  · exact a_pos_of_rep (x := 1) (y := 9) (p := 5) (d := 1)
      ⟨by omega, Or.inl rfl, by norm_num, by norm_num⟩
  · exact a_pos_of_rep (x := 1) (y := 15) (p := 5) (d := 1)
      ⟨by omega, Or.inl rfl, by norm_num, by norm_num⟩
  · exact a_pos_of_rep (x := 5) (y := 6) (p := 23) (d := 1)
      ⟨by omega, Or.inl rfl, by norm_num, by norm_num⟩
  · exact a_pos_of_rep (x := 3) (y := 8) (p := 31) (d := -1)
      ⟨by omega, Or.inr rfl, by norm_num, by norm_num⟩

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262785.main := by
  intro h1 h2 n hn
  by_cases hmem : n ∈ ({1, 2, 9, 34, 45, 49, 72, 97, 241, 337, 538} : Finset ℕ)
  · exact ⟨exc_pos hmem, fun _ => hmem⟩
  · have h2le : 2 ≤ OMA.S_oeis_a262785.a n := by
      rcases Nat.even_or_odd n with hev | hodd
      · have hnot : n ∉ ({2, 34, 72, 538} : Finset ℕ) := fun hm =>
          hmem (by simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto)
        rcases h1 n hn hev hnot with ⟨t1, t2, hne, ht1, ht2⟩
        exact two_le_a_of_two_reps hne ht1 ht2
      · have hnot : n ∉ ({1, 9, 45, 49, 97, 241, 337} : Finset ℕ) := fun hm =>
          hmem (by simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto)
        rcases h2 n hodd hnot with ⟨t1, t2, hne, ht1, ht2⟩
        exact two_le_a_of_two_reps hne ht1 ht2
    exact ⟨by omega, fun h => by omega⟩

end OMA.R_oeis_a262785_R1
