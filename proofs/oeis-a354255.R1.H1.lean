import OMAReductions.R_oeis_a354255_R1

-- Step oeis-a354255.R1.H1: an even term forces odd terms through the next doubling window.
-- Credit: Haruzame0

open OMA.S_oeis_a354255

namespace A354255

lemma terms_length (k : ℕ) : (terms k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

lemma le_fold_max (L : List ℕ) {x : ℕ} (hx : x ∈ L) : x ≤ L.foldr max 0 := by
  induction L with
  | nil => cases hx
  | cons a t ih =>
    simp at hx
    rcases hx with rfl | hx
    · simp
    · exact le_trans (ih hx) (le_max_right _ _)

lemma next_spec (L : List ℕ) (hL : ∀ x ∈ L, 0 < x) :
    0 < next L ∧ next L ∉ L ∧
      ∀ x ∈ L.drop (L.length - (L.length + 1) / 2), Nat.Coprime (next L) x := by
  classical
  let S : Set ℕ :=
    {m : ℕ | 0 < m ∧ m ∉ L ∧
      ∀ x ∈ L.drop (L.length - (L.length + 1) / 2), Nat.Coprime m x}
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (L.foldr max 0 + 1)
  have hnin : p ∉ L := by
    intro hx
    have := le_fold_max L hx
    omega
  have hcop :
      ∀ x ∈ L.drop (L.length - (L.length + 1) / 2), Nat.Coprime p x := by
    intro x hx
    have hxL : x ∈ L := List.mem_of_mem_drop hx
    have hxpos : 0 < x := hL x hxL
    have hlt : x < p := by
      have := le_fold_max L hxL
      omega
    have hnd : ¬ p ∣ x := by
      intro hdv
      have := Nat.le_of_dvd hxpos hdv
      omega
    exact (hp.coprime_iff_not_dvd).2 hnd
  have hS : p ∈ S := ⟨hp.pos, hnin, hcop⟩
  have : sInf S ∈ S := Nat.sInf_mem ⟨p, hS⟩
  simpa [next, S] using this

lemma terms_pos (k : ℕ) : ∀ x ∈ terms k, 0 < x := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    intro x hx
    rw [terms] at hx
    simp at hx
    rcases hx with hx | rfl
    · exact ih x hx
    · exact (next_spec (terms k) ih).1

lemma terms_next (k : ℕ) :
    0 < next (terms k) ∧ next (terms k) ∉ terms k ∧
      ∀ x ∈ (terms k).drop ((terms k).length - ((terms k).length + 1) / 2),
        Nat.Coprime (next (terms k)) x :=
  next_spec (terms k) (terms_pos k)

lemma b_eq_next (m : ℕ) (hm : 1 ≤ m) : b m = next (terms (m - 1)) := by
  cases m with
  | zero => omega
  | succ m =>
    show (terms m ++ [next (terms m)]).getD m 0 = next (terms m)
    rw [List.getD_append_right _ _ _ _ (by simp [terms_length])]
    simp [terms_length]

lemma get_terms (k i : ℕ) (hi : i < k) : (terms k).getD i 0 = b (i + 1) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [terms]
    by_cases hik : i < k
    · rw [List.getD_append _ _ _ _ (by rw [terms_length]; exact hik)]
      exact ih i hik
    · have hik' : i = k := by omega
      rw [hik', List.getD_append_right _ _ _ _ (by simp [terms_length])]
      simp [terms_length, b_eq_next (k + 1) (by omega)]

end A354255

open A354255

theorem OMA.solution : OMA.R_oeis_a354255_R1.H1 := by
  intro n m hn heven hlt hle hevenm
  have hm : 1 ≤ m := by omega
  let L := terms (m - 1)
  have hlen : L.length = m - 1 := by simpa [L] using terms_length (m - 1)
  let d := L.length - (L.length + 1) / 2
  have hdle : d ≤ n - 1 := by
    dsimp [d]
    rw [hlen]
    omega
  have hin : n - 1 < L.length := by
    rw [hlen]
    omega
  have hn1 : n - 1 + 1 = n := by omega
  have hget : L.getD (n - 1) 0 = b n := by
    have h := get_terms (m - 1) (n - 1) (by simpa [L, hlen] using hin)
    simpa [L, hn1] using h
  have hidx : n - 1 - d < (L.drop d).length := by
    rw [List.length_drop]
    omega
  have helem : (L.drop d)[n - 1 - d] = b n := by
    rw [List.getElem_drop]
    have hsum : d + (n - 1 - d) = n - 1 := by omega
    simp only [hsum]
    rw [← List.getD_eq_getElem (l := L) (d := 0) hin]
    exact hget
  have hmem : b n ∈ L.drop d := List.mem_of_getElem helem
  have hcop : Nat.Coprime (b m) (b n) := by
    rw [b_eq_next m hm]
    simpa [L, d] using (terms_next (m - 1)).2.2 (b n) hmem
  rw [Nat.coprime_iff_gcd_eq_one] at hcop
  have hgd : 2 ∣ (b m).gcd (b n) :=
    Nat.dvd_gcd (Even.two_dvd hevenm) (Even.two_dvd heven)
  rw [hcop] at hgd
  have : (2 : ℕ) = 1 := Nat.dvd_one.mp hgd
  omega
