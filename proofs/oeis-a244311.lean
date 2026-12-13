import OMAStatements.S_oeis_a244311
import Mathlib

open OMA.S_oeis_a244311

/-- `aux n f k`: some `d` with `f ≤ d < f + k`, `d ∣ n` and `d < n`. -/
private def aux (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | f, k + 1 => (n % f == 0 && decide (f < n)) || aux n (f + 1) k

private lemma aux_sound (n : ℕ) : ∀ k f, 2 ≤ f → aux n f k = true → ¬ n.Prime := by
  intro k
  induction k with
  | zero => intro f _ h; simp [aux] at h
  | succ k ih =>
    intro f hf h
    simp only [aux, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨hd, hlt⟩ | h
    · intro hp
      rcases hp.eq_one_or_self_of_dvd f (Nat.dvd_of_mod_eq_zero hd) with h1 | h1 <;> omega
    · exact ih (f + 1) (by omega) h

private def listed : List ℕ := [13, 19, 31, 37, 79, 109, 113, 139, 193, 317, 331, 911, 991]

private def chk : Bool :=
  (List.range 1000).all fun p =>
    decide (p < 10) || listed.contains p || aux p 2 1000 || aux (transform p) 2 2000

set_option maxRecDepth 100000 in
private lemma chk_true : chk = true := by decide +kernel

private lemma fwd (p : ℕ) (h2 : p < 1000) (h1 : 10 ≤ p) (hp : p.Prime) (ht : (transform p).Prime) :
    p ∈ ({13, 19, 31, 37, 79, 109, 113, 139, 193, 317, 331, 911, 991} : Finset ℕ) := by
  have := chk_true
  simp only [chk, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this p h2 with ((h | h) | h) | h
  · omega
  · simp only [listed, List.contains_iff_mem, List.mem_cons, List.mem_nil_iff,
      or_false] at h
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact h
  · exact absurd hp (aux_sound p 1000 2 le_rfl h)
  · exact absurd ht (aux_sound _ 2000 2 le_rfl h)

private lemma pt (q : ℕ) (N : ℕ) (hN : transform q = N) (hq : q.Prime) (hN' : N.Prime) :
    q.Prime ∧ (transform q).Prime := ⟨hq, hN ▸ hN'⟩

set_option maxRecDepth 100000 in
private lemma bwd (p : ℕ)
    (h : p ∈ ({13, 19, 31, 37, 79, 109, 113, 139, 193, 317, 331, 911, 991} : Finset ℕ)) :
    p.Prime ∧ (transform p).Prime := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pt 13 131 (by norm_num [transform]) (by norm_num) (by norm_num)
  · exact pt 19 191 (by norm_num [transform]) (by norm_num) (by norm_num)
  · exact pt 31 313 (by norm_num [transform]) (by norm_num) (by norm_num)
  · exact pt 37 373 (by norm_num [transform]) (by norm_num) (by norm_num)
  · exact pt 79 797 (by norm_num [transform]) (by norm_num) (by norm_num)
  · exact pt 109 109101901 (by norm_num [transform]) (by norm_num) (by norm_num)
  · exact pt 113 113111311 (by norm_num [transform]) (by norm_num) (by norm_num)
  · exact pt 139 139131931 (by norm_num [transform]) (by norm_num) (by norm_num)
  · exact pt 193 193191391 (by norm_num [transform]) (by norm_num) (by norm_num)
  · exact pt 317 317313713 (by norm_num [transform]) (by norm_num) (by norm_num)
  · exact pt 331 331333133 (by norm_num [transform]) (by norm_num) (by norm_num)
  · exact pt 911 911919119 (by norm_num [transform]) (by norm_num) (by norm_num)
  · exact pt 991 991999199 (by norm_num [transform]) (by norm_num) (by norm_num)

theorem OMA.solution : type_of% @OMA.S_oeis_a244311.main :=
  fun p h1 h2 => ⟨fun h => fwd p h2 h1 h.1 h.2, bwd p⟩
