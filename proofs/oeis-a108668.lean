-- Credit: @zhibuzhibu
import OMAStatements.S_oeis_a108668

namespace OMA.Work

open OMA.S_oeis_a108668

lemma filter_untouched (deleted : Finset ℕ) (l : List ℕ) :
    (∀ j ∈ l, j ∉ deleted) →
      l.filter (fun j => j ∉ deleted) = l := by
  induction l with
  | nil =>
      intro _
      rfl
  | cons a l ih =>
      intro h
      have ha : a ∉ deleted := h a (by simp)
      have hl : ∀ j ∈ l, j ∉ deleted := by
        intro j hj
        exact h j (by simp [hj])
      simpa [ha] using hl

lemma no_eleven_untouched (s : ℕ)
    (h : ∀ j, s ≤ j → j < s + 11 → ¬ eventuallyErased j) :
    False := by
  have hd : digit s < 10 := by
    unfold digit
    exact Nat.mod_lt _ (by decide)
  have hD : ∀ j, s ≤ j → j < s + 11 → j ∉ erasures s := by
    intro j hlo hhi hj
    exact h j hlo hhi ⟨s, hj⟩
  have hfilter :
      (List.range' (s + 1) (digit s + 1)).filter
          (fun j => j ∉ erasures s) =
        List.range' (s + 1) (digit s + 1) := by
    apply filter_untouched
    intro j hj
    simp only [List.mem_range'] at hj
    exact hD j (by omega) (by omega)
  have hAt :
      eraseAt (erasures s) s = s + 1 + digit s := by
    simp only [eraseAt, List.filter_append, hfilter]
    simp [List.getElem?_append]
  have hs : s ∉ erasures s :=
    hD s (by omega) (by omega)
  have he : eventuallyErased (s + 1 + digit s) := by
    refine ⟨s + 1, ?_⟩
    simp [erasures, hs, hAt]
  exact h (s + 1 + digit s) (by omega) (by omega) he

lemma survivor_length_le_ten (n : ℕ) (hn : survivor n) :
    (decimal n).length ≤ 10 := by
  by_contra hlen
  apply no_eleven_untouched (begins n)
  intro j hlo hhi
  exact hn.1 j hlo (by omega)

lemma survivor_lt_bound (n : ℕ) (hn : survivor n) :
    n < 10 ^ 10 := by
  have hlen := survivor_length_le_ten n hn
  by_cases hzero : n = 0
  · subst n
    norm_num
  · have hdigits : (Nat.digits 10 n).length ≤ 10 := by
      simpa [decimal, hzero] using hlen
    have hbound : n < 10 ^ (Nat.digits 10 n).length := by
      apply Nat.lt_base_pow_length_digits <;> omega
    exact lt_of_lt_of_le hbound (by gcongr <;> omega)

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_oeis_a108668.main := by
  apply (Set.finite_Iio (10 ^ 10 : ℕ)).subset
  intro n hn
  exact OMA.Work.survivor_lt_bound n hn
