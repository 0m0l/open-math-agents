import OMAStatements.S_oeis_a383730

-- Reduction oeis-a383730.R2 of the bidirectional Recamán conjectures
-- Credit: @Qwert-ly

namespace OMA.R_oeis_a383730_R2

open OMA.S_oeis_a383730

/-- Strict changes of sign occur arbitrarily late. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, (a n < 0 ∧ 0 < a (n+1)) ∨ (0 < a n ∧ a (n+1) < 0)

/-- The single central level has only finitely many returns. -/
def H2 : Prop := {n : ℕ | a n = 0}.Finite

/- At a visit to z at time n+2, the two-step drift on old landings
   is s = (-1)^n. Look backwards when z and s have the same sign,
   forwards otherwise. Only that pair can be needed for descent. -/

/-- For each fixed nonzero level, eventually the selected pair
    does not straddle a reset of the triangular step sizes. -/
def H3 : Prop :=
  ∀ z : ℤ, z ≠ 0 → ∃ N : ℕ, ∀ n ≥ N, a (n+2) = z →
    (0 < z * (-1)^n → t (n+2) = t (n+1) + 1) ∧
    (z * (-1)^n < 0 → t (n+4) = t (n+3) + 1)

/-- For each fixed nonzero level, eventually there are no first visits
    at the other landings of the selected pair. The visit to z itself
    need not be assumed old. -/
def H4 : Prop :=
  ∀ z : ℤ, z ≠ 0 → ∃ N : ℕ, ∀ n ≥ N, a (n+2) = z →
    (0 < z * (-1)^n → a (n+1) ∈ pre n) ∧
    (z * (-1)^n < 0 → a (n+3) ∈ pre (n+2) ∧ a (n+4) ∈ pre (n+3))

lemma step (n : ℕ) :
    a (n+1) = if a n + (t (n+1) : ℤ) * (-1)^n ∉ pre n
      then a n + (t (n+1) : ℤ) * (-1)^n
      else a n - (t (n+1) : ℤ) * (-1)^n := by
  simp [a, pre]

lemma fallback (n : ℕ) (h : a (n+1) ∈ pre n) :
    a (n+1) = a n - (t (n+1) : ℤ) * (-1)^n := by
  rw [step] at h ⊢
  split
  · rename_i hf
    rw [if_pos hf] at h
    exact (hf h).elim
  · rfl

lemma drift (n : ℕ) (h : t (n+2) = t (n+1)+1)
    (u : a (n+1) ∈ pre n) (v : a (n+2) ∈ pre (n+1)) :
    a (n+2) = a n + (-1 : ℤ)^n := by
  rw [fallback (n+1) v, fallback n u, h, pow_succ]
  push_cast
  ring

lemma old (z : ℤ) : ∃ N : ℕ, ∀ n ≥ N, a (n+2) = z → z ∈ pre (n+1) := by
  by_cases h : ∃ i, a i = z
  · obtain ⟨i, rfl⟩ := h
    have hi : a i ∈ pre i := by
      cases i with
      | zero => simp [a, pre]
      | succ k => simp [a, pre]
    have hm : ∀ j ≥ i, a i ∈ pre j := by
      intro j hj
      induction hj with
      | refl => exact hi
      | step _ ih => rw [pre]; exact List.mem_append_left _ ih
    exact ⟨i, fun n hn _ => hm (n+1) (by omega)⟩
  · exact ⟨0, fun n _ hn => (h ⟨n+2, hn⟩).elim⟩

lemma inward (h3 : H3) (h4 : H4) (z : ℤ) (hz : z ≠ 0) :
    ∃ N : ℕ, ∀ n ≥ N, a (n+2) = z →
      (a n).natAbs < z.natAbs ∨ (a (n+4)).natAbs < z.natAbs := by
  obtain ⟨i, hi⟩ := h3 z hz
  obtain ⟨j, hj⟩ := h4 z hz
  obtain ⟨k, hk⟩ := old z
  refine ⟨i+j+k, ?_⟩
  intro n hn he
  obtain ⟨rb, rf⟩ := hi n (by omega) he
  obtain ⟨vb, vf⟩ := hj n (by omega) he
  have ho : a (n+2) ∈ pre (n+1) := by rw [he]; exact hk n (by omega) he
  have hs : (-1 : ℤ)^n = 1 ∨ (-1 : ℤ)^n = -1 := by
    rcases Nat.even_or_odd n with h | h
    · exact Or.inl h.neg_one_pow
    · exact Or.inr h.neg_one_pow
  by_cases hp : 0 < z * (-1)^n
  · left
    have hd := drift n (rb hp) (vb hp) ho
    rcases hs with hs | hs <;> rw [hs] at hp hd <;> simp at hp <;> omega
  · right
    have hm : z * (-1)^n < 0 := by
      rcases hs with hs | hs <;> rw [hs] at hp ⊢ <;> simp at hp ⊢ <;> omega
    have hd := drift (n+2) (rf hm) (vf hm).1 (vf hm).2
    change a (n+4) = a (n+2) + (-1 : ℤ)^(n+2) at hd
    rw [pow_add, he] at hd
    rcases hs with hs | hs <;> rw [hs] at hm hd <;> norm_num at hm hd <;> omega

lemma escape (h2 : H2) (h3 : H3) (h4 : H4) (r : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, r < (a n).natAbs := by
  induction r with
  | zero =>
    obtain ⟨b, hb⟩ := Set.Finite.bddAbove h2
    refine ⟨b+1, fun n hn => ?_⟩
    have hne : a n ≠ 0 := fun h => (show ¬ n ≤ b by omega) (hb h)
    omega
  | succ r ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨p, hp⟩ := inward h3 h4 ((r : ℤ)+1) (by omega)
    obtain ⟨q, hq⟩ := inward h3 h4 (-((r : ℤ)+1)) (by omega)
    refine ⟨b+p+q+2, ?_⟩
    intro m hm
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n+2 := ⟨m-2, by omega⟩
    have h0 := hb n (by omega)
    have h1 := hb (n+2) (by omega)
    have h2' := hb (n+4) (by omega)
    by_contra h
    have hd : a (n+2) = (r : ℤ)+1 ∨ a (n+2) = -((r : ℤ)+1) := by omega
    rcases hd with he | he
    · have := hp n (by omega) he
      omega
    · have := hq n (by omega) he
      omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a383730.main := by
  intro h1 h2 h3 h4
  have esc := escape h2 h3 h4
  constructor
  · constructor
    · rintro ⟨b, hb⟩
      obtain ⟨N, hN⟩ := esc b.natAbs
      obtain ⟨n, hn, hc⟩ := h1 N
      have u : a n ≤ b := hb ⟨n, rfl⟩
      have v : a (n+1) ≤ b := hb ⟨n+1, rfl⟩
      have := hN n hn
      have := hN (n+1) (by omega)
      omega
    · rintro ⟨b, hb⟩
      obtain ⟨N, hN⟩ := esc b.natAbs
      obtain ⟨n, hn, hc⟩ := h1 N
      have u : b ≤ a n := hb ⟨n, rfl⟩
      have v : b ≤ a (n+1) := hb ⟨n+1, rfl⟩
      have := hN n hn
      have := hN (n+1) (by omega)
      omega
  · intro z
    obtain ⟨N, hN⟩ := esc z.natAbs
    apply (Set.finite_Iio N).subset
    intro n hn
    change a n = z at hn
    exact lt_of_not_ge fun h => (lt_irrefl _) (hn ▸ hN n h : z.natAbs < z.natAbs)

end OMA.R_oeis_a383730_R2
