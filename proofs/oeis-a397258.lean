import OMAStatements.S_oeis_a397258

open OMA.S_oeis_a397258

namespace OMA.P_oeis_a397258

lemma inf_spec (r : ℕ) :
    (sInf {p : ℕ | p.Prime ∧ r + 1 < p}).Prime ∧
      r + 1 < sInf {p : ℕ | p.Prime ∧ r + 1 < p} := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (r + 2)
  have hn : ({p : ℕ | p.Prime ∧ r + 1 < p} : Set ℕ).Nonempty :=
    ⟨p, hprime, by omega⟩
  exact Nat.sInf_mem hn

lemma next_pos (r : ℕ) : 0 < next r := by
  have h := (inf_spec r).2
  unfold next
  omega

lemma history_pos (j : ℕ) : 0 < (history j).prod := by
  induction j with
  | zero => simp [history]
  | succ j ih =>
    simp only [history, List.prod_cons]
    exact Nat.mul_pos (next_pos _) ih

lemma head_mem (j : ℕ) : B (j + 1) ∈ history j := by
  cases j <;> simp [B, history]

lemma earlier_mem (i j : ℕ) (h : i ≤ j) : B (i + 1) ∈ history j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact head_mem 0
  | succ j ih =>
    by_cases he : i = j + 1
    · subst i
      exact head_mem _
    · have hle : i ≤ j := by omega
      exact List.mem_cons_of_mem _ (ih hle)

lemma not_repeat (hall : ∀ k : ℕ, 0 < k → (B k).Prime)
    (m k : ℕ) (hm : 0 < m) (h : m < k) : B m ≠ B k := by
  intro he
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, m = i + 1 := ⟨m - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 + 1 := ⟨k - 2, by omega⟩
  have hd : B (i + 1) ∣ (history j).prod :=
    List.dvd_prod (earlier_mem i j (by omega))
  let r := (history j).prod
  let q := sInf {p : ℕ | p.Prime ∧ r + 1 < p}
  have hp : q.Prime := (inf_spec r).1
  have hq : r + 1 < q := (inf_spec r).2
  have hr : 0 < r := history_pos j
  have hb : B (j + 1 + 1) = q - r := by
    simp [B, history, next, q, r]
  have hsum : q = r + B (i + 1) := by omega
  have hdiv : B (i + 1) ∣ q := by
    rw [hsum]
    exact Nat.dvd_add hd (dvd_refl _)
  have heq := (Nat.prime_dvd_prime_iff_eq (hall _ (by omega)) hp).mp hdiv
  omega

end OMA.P_oeis_a397258

open OMA.P_oeis_a397258

theorem OMA.solution : type_of% @OMA.S_oeis_a397258.main := by
  intro h m hm
  have hall (k : ℕ) (hk : 0 < k) : (B k).Prime :=
    (h (B k)).mpr ⟨k, hk, rfl⟩
  constructor
  · intro hlate k hk
    by_contra hn
    have hlt : B k < B m := by omega
    obtain ⟨i, hi, him, hib⟩ := hlate (B k) (hall k (by omega)) hlt
    exact not_repeat hall i k hi (by omega) hib
  · intro hmin p hp hlt
    obtain ⟨k, hk, he⟩ := (h p).mp hp
    refine ⟨k, hk, ?_, he⟩
    by_contra hn
    rcases eq_or_lt_of_le (show m ≤ k by omega) with heq | hgt
    · subst k
      omega
    · have hle := hmin k hgt
      omega
