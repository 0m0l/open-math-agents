import OMAStatements.S_oeis_a372287

open OMA.S_oeis_a372287

namespace CollatzColumns

def Reaches (x y : ℕ) : Prop := ∃ t, (collatzStep^[t]) x = y

lemma chain {x y z : ℕ} (h : Reaches x y) (g : Reaches y z) : Reaches x z := by
  obtain ⟨t, rfl⟩ := h
  obtain ⟨s, hg⟩ := g
  exact ⟨s + t, by simpa [Function.iterate_add_apply] using hg⟩

lemma strip (x : ℕ) (hx : 0 < x) :
    Reaches x (oddPart x) ∧ 0 < oddPart x ∧ oddPart x % 2 = 1 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases he : x % 2 = 0
    · have eq : oddPart x = oddPart (x / 2) := by
        rw [oddPart, dif_pos ⟨hx, he⟩]
      rw [eq]
      obtain ⟨hreach, hp, ho⟩ := ih (x / 2) (by omega) (by omega)
      exact ⟨chain ⟨1, by simp [collatzStep, he]⟩ hreach, hp, ho⟩
    · have eq : oddPart x = x := by rw [oddPart, dif_neg (by simp [he])]
      rw [eq]
      exact ⟨⟨0, rfl⟩, hx, by omega⟩

lemma simulate (x t : ℕ) (hx : 0 < x) :
    ∃ m, (reduced^[m]) (oddPart x) = oddPart ((collatzStep^[t]) x) := by
  induction t generalizing x with
  | zero => exact ⟨0, rfl⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    have hpos : 0 < collatzStep x := by unfold collatzStep; split <;> omega
    obtain ⟨m, hm⟩ := ih (collatzStep x) hpos
    by_cases he : x % 2 = 0
    · refine ⟨m, ?_⟩
      have eq : oddPart x = oddPart (collatzStep x) := by
        conv_lhs => rw [oddPart, dif_pos ⟨hx, he⟩]
        rw [collatzStep, if_pos he]
      rwa [eq]
    · refine ⟨m + 1, ?_⟩
      have eq : oddPart x = x := by rw [oddPart, dif_neg (by simp [he])]
      simpa [Function.iterate_succ_apply, eq, reduced, collatzStep, he] using hm

lemma lift_reduced (x t : ℕ) (hx : x % 2 = 1) :
    Reaches x ((reduced^[t]) x) ∧ ((reduced^[t]) x) % 2 = 1 := by
  induction t with
  | zero => exact ⟨⟨0, rfl⟩, hx⟩
  | succ t ih =>
    obtain ⟨hr, ho⟩ := ih
    let y := (reduced^[t]) x
    have he : y % 2 ≠ 0 := by exact ne_of_eq_of_ne ho (by decide)
    obtain ⟨hs, _, hodd⟩ := strip (3 * y + 1) (by omega)
    have hstep : Reaches y (3 * y + 1) := ⟨1, by simp [collatzStep, he]⟩
    rw [Function.iterate_succ_apply']
    exact ⟨chain hr (chain hstep hs), hodd⟩

lemma strip_one : oddPart 1 = 1 := by rw [oddPart]; decide

lemma reduced_one : reduced 1 = 1 := by
  change oddPart 4 = 1
  rw [oddPart, dif_pos (by decide)]
  change oddPart 2 = 1
  rw [oddPart, dif_pos (by decide)]
  exact strip_one

end CollatzColumns

open CollatzColumns

theorem OMA.solution : type_of% @OMA.S_oeis_a372287.main := by
  constructor
  · intro collatz k hk
    let x := 2 * k - 1
    have hx : 0 < x := by dsimp [x]; omega
    have he : x % 2 ≠ 0 := by dsimp [x]; omega
    obtain ⟨t, ht⟩ := collatz x hx
    obtain ⟨m, hm⟩ := simulate x t hx
    have eq : oddPart x = x := by rw [oddPart, dif_neg (by simp [he])]
    rw [ht, strip_one, eq] at hm
    refine ⟨m + 1, by omega, ?_⟩
    unfold entry
    rw [Nat.add_sub_cancel]
    change (reduced ((reduced^[m]) x) + 5) / 6 = 1
    rw [hm, reduced_one]
  · intro columns x hx
    obtain ⟨hr, hp, ho⟩ := strip x hx
    let k := (oddPart x + 1) / 2
    have hk : 0 < k := by dsimp [k]; omega
    have hi : 2 * k - 1 = oddPart x := by dsimp [k]; omega
    obtain ⟨n, hn, hc⟩ := columns k hk
    unfold entry at hc
    rw [hi] at hc
    let y := (reduced^[n-1+1]) (oddPart x)
    have hnext : y = reduced ((reduced^[n-1]) (oddPart x)) := Function.iterate_succ_apply' _ _ _
    rw [← hnext] at hc
    obtain ⟨hy, hyodd⟩ := lift_reduced (oddPart x) (n-1+1) ho
    change y % 2 = 1 at hyodd
    apply chain hr (chain hy ?_)
    change Reaches y 1
    have hycases : y = 1 ∨ y = 3 ∨ y = 5 := by omega
    rcases hycases with h | h | h
    · rw [h]; exact ⟨0, rfl⟩
    · rw [h]; exact ⟨7, rfl⟩
    · rw [h]; exact ⟨5, rfl⟩
