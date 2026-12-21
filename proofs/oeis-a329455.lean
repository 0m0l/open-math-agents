import OMAStatements.S_oeis_a329455

open OMA.S_oeis_a329455

namespace OMA.P_oeis_a329455

def res (n : ℕ) : ℕ :=
  if n % 4 = 0 then 0 else if n % 4 = 1 then 4 else if n % 4 = 2 then 5 else 3

lemma res_shift (n d : ℕ) : res (n + d) = res (n % 4 + d) := by
  have h : (n + d) % 4 = (n % 4 + d) % 4 := by omega
  simp only [res, h]

lemma res_good (n : ℕ) : (res n + res (n+2)).Coprime 6 := by
  rw [res_shift n 2]
  have h : res n = res (n % 4) := by simp [res, Nat.mod_mod]
  rw [h]
  exact (show ∀ i : Fin 4, (res i.val + res (i.val+2)).Coprime 6 from by decide)
    ⟨n % 4, by omega⟩

lemma res_bad (n d : ℕ) (hd : 0 < d) (hd' : d ≤ 4) (hn : d ≠ 2) :
    2 ∣ res n + res (n+d) ∨ 3 ∣ res n + res (n+d) := by
  rw [res_shift n d]
  have h : res n = res (n % 4) := by simp [res, Nat.mod_mod]
  rw [h]
  exact (show ∀ (i : Fin 4) (j : Fin 5), 0 < j.val → j.val ≠ 2 →
    2 ∣ res i.val + res (i.val+j.val) ∨ 3 ∣ res i.val + res (i.val+j.val) from by decide)
    ⟨n % 4, by omega⟩ ⟨d, by omega⟩ hd hn

lemma extend (n x y : ℕ) (hx : x ≡ res n [MOD 6]) :
    ∃ z > y, z ≡ res (n+2) [MOD 6] ∧ (x+z).Prime := by
  obtain ⟨p,hp,hprime,hm⟩ := Nat.forall_exists_prime_gt_and_modEq (x+y)
    (by decide : 6 ≠ 0) (res_good n)
  have hsum : x + (p-x) = p := by omega
  refine ⟨p-x, by omega, hx.add_left_cancel (by rw [hsum]; exact hm), ?_⟩
  rwa [hsum]

noncomputable def next (n x y : ℕ) : ℕ := by
  classical
  exact if h : ∃ z > y, z ≡ res (n+2) [MOD 6] ∧ (x+z).Prime then Classical.choose h else 0

lemma next_spec (n x y : ℕ) (h : x ≡ res n [MOD 6]) :
    next n x y > y ∧ next n x y ≡ res (n+2) [MOD 6] ∧ (x+next n x y).Prime := by
  classical
  unfold next
  rw [dif_pos (extend n x y h)]
  exact Classical.choose_spec (extend n x y h)

noncomputable def pairs : ℕ → ℕ × ℕ
  | 0 => (6,10)
  | n+1 => ((pairs n).2, next n (pairs n).1 (pairs n).2)

noncomputable def seq (n : ℕ) : ℕ := (pairs n).1

lemma seq_succ (n : ℕ) : seq (n+1) = (pairs n).2 := rfl

lemma pair_inv (n : ℕ) : (pairs n).1 ≡ res n [MOD 6] ∧
    (pairs n).2 ≡ res (n+1) [MOD 6] ∧ 3 < (pairs n).1 ∧ (pairs n).1 < (pairs n).2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hn := next_spec n (pairs n).1 (pairs n).2 ih.1
    exact ⟨ih.2.1, hn.2.1, lt_trans ih.2.2.1 ih.2.2.2, hn.1⟩

lemma seq_prime (n : ℕ) : (seq n + seq (n+2)).Prime :=
  (next_spec n _ _ (pair_inv n).1).2.2

lemma seq_nonprime (n d : ℕ) (hd : 0 < d) (hd' : d ≤ 4) (hn : d ≠ 2) :
    ¬ (seq n + seq (n+d)).Prime := by
  have h := (pair_inv n).1.add (pair_inv (n+d)).1
  have hlt := (pair_inv n).2.2.1
  change 3 < seq n at hlt
  change seq n + seq (n+d) ≡ res n + res (n+d) [MOD 6] at h
  rcases res_bad n d hd hd' hn with h2 | h3
  · exact Nat.not_prime_of_dvd_of_lt ((h.dvd_iff (by decide : 2 ∣ 6)).mpr h2) (by decide) (by omega)
  · exact Nat.not_prime_of_dvd_of_lt ((h.dvd_iff (by decide : 3 ∣ 6)).mpr h3) (by decide) (by omega)

lemma seq_valid : valid seq := by
  refine ⟨(strictMono_nat_of_lt_succ fun n => (pair_inv n).2.2.2).injective, ?_⟩
  intro n
  have h : primePairs seq n = Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1.val + 2 = p.2.val) := by
    ext ⟨i,j⟩
    simp only [primePairs, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    constructor
    · rintro ⟨hlt,hp⟩
      by_contra hn
      have he : n + i.val + (j.val-i.val) = n+j.val := by omega
      exact seq_nonprime (n+i.val) (j.val-i.val) (by omega) (by omega) (by omega) (by rwa [he])
    · intro h
      exact ⟨by omega, by simpa only [Nat.add_assoc, h] using seq_prime (n+i.val)⟩
  rw [h]
  decide

abbrev Candidate := { b : ℕ → ℕ // valid b }

lemma min_extend (b : Candidate) (n : ℕ) : ∃ c : Candidate,
    (∀ j < n, c.val j = b.val j) ∧
    ∀ d : Candidate, (∀ j < n, d.val j = b.val j) → c.val n ≤ d.val n := by
  classical
  let P (k : ℕ) := ∃ c : Candidate, (∀ j < n, c.val j = b.val j) ∧ c.val n = k
  have hex : ∃ k, P k := ⟨b.val n, b, fun _ _ => rfl, rfl⟩
  obtain ⟨c, hc, he⟩ := Nat.find_spec hex
  refine ⟨c, hc, fun d hd => ?_⟩
  rw [he]
  exact Nat.find_min' hex (show P (d.val n) from ⟨d, hd, rfl⟩)

noncomputable def pref : ℕ → Candidate
  | 0 => ⟨seq,seq_valid⟩
  | n+1 => Classical.choose (min_extend (pref n) n)

lemma pref_spec (n : ℕ) : (∀ j < n, (pref (n+1)).val j = (pref n).val j) ∧
    ∀ d : Candidate, (∀ j < n, d.val j = (pref n).val j) → (pref (n+1)).val n ≤ d.val n :=
  Classical.choose_spec (min_extend (pref n) n)

noncomputable def least (n : ℕ) : ℕ := (pref (n+1)).val n

lemma agree (m j : ℕ) (h : j < m) : (pref m).val j = least j := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hj : j = m
    · subst j; rfl
    · exact ((pref_spec m).1 j (by omega)).trans (ih (by omega))

lemma least_valid : valid least := by
  constructor
  · intro i j he
    let m := max i j + 1
    have hi := agree m i (by dsimp [m]; omega)
    have hj := agree m j (by dsimp [m]; omega)
    exact (pref m).property.1 (hi.trans (he.trans hj.symm))
  · intro n
    have h : primePairs least n = primePairs (pref (n+5)).val n := by
      ext ⟨i,j⟩
      simp only [primePairs, Finset.mem_filter, Finset.mem_univ, true_and,
        agree (n+5) (n+i.val) (by omega), agree (n+5) (n+j.val) (by omega)]
    rw [h]
    exact (pref (n+5)).property.2 n

end OMA.P_oeis_a329455

open OMA.P_oeis_a329455

theorem OMA.solution : type_of% @OMA.S_oeis_a329455.main := by
  classical
  refine ⟨least, least_valid, fun b hb => ?_⟩
  by_cases he : least = b
  · exact Or.inl he
  · have hex : ∃ i, least i ≠ b i := by
      by_contra hh
      push_neg at hh
      exact he (funext hh)
    let i := Nat.find hex
    have hi : ∀ j < i, least j = b j := fun j hj => by
      by_contra h
      exact Nat.find_min hex hj h
    refine Or.inr ⟨i, hi, ?_⟩
    have hle := (pref_spec i).2 ⟨b,hb⟩ (fun j hj => (hi j hj).symm.trans (agree i j hj).symm)
    exact lt_of_le_of_ne hle (Nat.find_spec hex)
