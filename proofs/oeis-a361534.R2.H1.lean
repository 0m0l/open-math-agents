import OMAReductions.R_oeis_a361534_R2
import Mathlib

-- Reused by lts-wiki: OMA.R_oeis_a361534_R2.H1 states the same proposition as OMA.R_oeis_a361534_R1.H1,
-- solved in proofs/oeis-a361534.R1.H1.lean (LTS ce786d3). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ce786d3d73e2f20428188798c27a3e85df8d53b6/proofs/oeis-a361534.R1.H1.lean (via LTS Wiki)

-- Step oeis-a361534.R1.H1: hypothesis H1 of reduction oeis-a361534.R1
-- Credit: @PhantasticUniverse

namespace OeisA361534H1

open OMA.S_oeis_a361534

private lemma dvd_or_of_divisibilityCount_pos {x y z q : ℕ}
    (h : 0 < divisibilityCount x y z q) : q ∣ x ∨ q ∣ y ∨ q ∣ z := by
  unfold divisibilityCount at h
  by_contra hnone
  push_neg at hnone
  simp [hnone.1, hnone.2.1, hnone.2.2] at h

private lemma exists_chosen_prime {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hz2 : 2 ≤ z) : ∃ p : ℕ, IsChosenPrime x y z p := by
  classical
  let S : Finset ℕ := (Finset.Icc 2 (x + y + z)).filter (fun q => q.Prime ∧ 0 < divisibilityCount x y z q)
  obtain ⟨p₀, hp₀, hp₀z⟩ := Nat.exists_prime_and_dvd (by omega : z ≠ 1)
  have hp₀_le : p₀ ≤ z := Nat.le_of_dvd hz hp₀z
  have hp₀_cnt : 0 < divisibilityCount x y z p₀ := by
    unfold divisibilityCount
    simp [hp₀z]
  have hS_ne : S.Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp₀.two_le, by omega⟩, hp₀, hp₀_cnt⟩⟩
  obtain ⟨q_min, hq_minS, hmin⟩ := Finset.exists_min_image S (divisibilityCount x y z) hS_ne
  let c := divisibilityCount x y z q_min
  let S_min : Finset ℕ := S.filter (fun q => divisibilityCount x y z q = c)
  have hSmin_ne : S_min.Nonempty := ⟨q_min, Finset.mem_filter.mpr ⟨hq_minS, rfl⟩⟩
  let p := S_min.max' hSmin_ne
  have hp_mem : p ∈ S_min := Finset.max'_mem S_min hSmin_ne
  have hp_S : p ∈ S := (Finset.mem_filter.mp hp_mem).1
  have hp_c : divisibilityCount x y z p = c := (Finset.mem_filter.mp hp_mem).2
  have hp_prop : p.Prime ∧ 0 < divisibilityCount x y z p := (Finset.mem_filter.mp hp_S).2
  refine ⟨p, hp_prop.1, hp_prop.2, ?_⟩
  intro q hq hq_cnt
  have hq_le : q ≤ x + y + z := by
    rcases dvd_or_of_divisibilityCount_pos hq_cnt with h | h | h
    · have := Nat.le_of_dvd hx h; omega
    · have := Nat.le_of_dvd hy h; omega
    · have := Nat.le_of_dvd hz h; omega
  have hq_S : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.two_le, hq_le⟩, hq, hq_cnt⟩
  have hle : divisibilityCount x y z p ≤ divisibilityCount x y z q := by
    rw [hp_c]; exact hmin q hq_S
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl hlt
  · right
    refine ⟨heq, ?_⟩
    have hq_Smin : q ∈ S_min := Finset.mem_filter.mpr ⟨hq_S, heq.symm.trans hp_c⟩
    exact Finset.le_max' S_min q hq_Smin

private lemma exists_least_unused_mult (p : ℕ) (hp : p.Prime) (l : List ℕ) :
    ∃ v : ℕ, IsLeast {v : ℕ | 0 < v ∧ p ∣ v ∧ ∀ j < l.length, l[j]! ≠ v} v := by
  let M : ℕ := (Finset.range l.length).sup (fun j => l[j]!) + 1
  have hne : ({v : ℕ | 0 < v ∧ p ∣ v ∧ ∀ j < l.length, l[j]! ≠ v} : Set ℕ).Nonempty := by
    refine ⟨p * M, Nat.mul_pos hp.pos (by omega), dvd_mul_right p M, ?_⟩
    intro j hj
    have hle : l[j]! ≤ (Finset.range l.length).sup (fun j => l[j]!) :=
      Finset.le_sup (f := fun j => l[j]!) (Finset.mem_range.mpr hj)
    have hlt : M ≤ p * M := Nat.le_mul_of_pos_left M hp.pos
    omega
  exact ⟨sInf {v : ℕ | 0 < v ∧ p ∣ v ∧ ∀ j < l.length, l[j]! ≠ v},
    Nat.sInf_mem hne, fun v hv => Nat.sInf_le hv⟩

private noncomputable def nextTerm (l : List ℕ) : ℕ := by
  classical
  exact
    if h : ∃ p : ℕ, IsChosenPrime l[l.length - 3]! l[l.length - 2]! l[l.length - 1]! p then
      sInf {v : ℕ | 0 < v ∧ h.choose ∣ v ∧ ∀ j < l.length, l[j]! ≠ v}
    else 2

private noncomputable def prefixList : ℕ → List ℕ
  | 0 => [1, 2, 3]
  | n + 1 => prefixList n ++ [nextTerm (prefixList n)]

private lemma prefixList_length (n : ℕ) : (prefixList n).length = n + 3 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prefixList, ih]

private lemma prefixList_get_succ {n j : ℕ} (hj : j < n + 3) :
    (prefixList (n + 1))[j]! = (prefixList n)[j]! := by
  have hj' : j < (prefixList n).length := by rw [prefixList_length]; exact hj
  simp only [prefixList, List.getElem!_eq_getElem?_getD, List.getElem?_append_left hj']

private lemma prefixList_get_le {n m j : ℕ} (hnm : n ≤ m) (hj : j < n + 3) :
    (prefixList m)[j]! = (prefixList n)[j]! := by
  induction m with
  | zero =>
    have : n = 0 := by omega
    subst this; rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hnm with rfl | hlt
    · rfl
    · rw [prefixList_get_succ (by omega), ih (by omega)]

private lemma prefixList_get_last (n : ℕ) :
    (prefixList (n + 1))[n + 3]! = nextTerm (prefixList n) := by
  have hlen : (prefixList n).length = n + 3 := prefixList_length n
  simp only [prefixList, List.getElem!_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  rfl

private lemma prefixList_pos_and_last_ge_two (n : ℕ) :
    (∀ j < n + 3, 0 < (prefixList n)[j]!) ∧ 2 ≤ (prefixList n)[n + 2]! := by
  induction n with
  | zero =>
    refine ⟨fun j hj => ?_, by decide⟩
    interval_cases j <;> decide
  | succ n ih =>
    have hx : 0 < (prefixList n)[n]! := ih.1 n (by omega)
    have hy : 0 < (prefixList n)[n + 1]! := ih.1 (n + 1) (by omega)
    have hz : 0 < (prefixList n)[n + 2]! := ih.1 (n + 2) (by omega)
    have hz2 : 2 ≤ (prefixList n)[n + 2]! := ih.2
    have hlen : (prefixList n).length = n + 3 := prefixList_length n
    have hch : ∃ p : ℕ, IsChosenPrime (prefixList n)[(prefixList n).length - 3]!
        (prefixList n)[(prefixList n).length - 2]! (prefixList n)[(prefixList n).length - 1]! p := by
      rw [hlen]
      exact exists_chosen_prime hx hy hz hz2
    have hnext_ge2 : 2 ≤ nextTerm (prefixList n) := by
      classical
      unfold nextTerm
      rw [dif_pos hch]
      obtain ⟨v, hv⟩ := exists_least_unused_mult hch.choose hch.choose_spec.1 (prefixList n)
      have hmem : sInf {v : ℕ | 0 < v ∧ hch.choose ∣ v ∧ ∀ j < (prefixList n).length, (prefixList n)[j]! ≠ v} ∈
          {v : ℕ | 0 < v ∧ hch.choose ∣ v ∧ ∀ j < (prefixList n).length, (prefixList n)[j]! ≠ v} :=
        Nat.sInf_mem ⟨v, hv.1⟩
      have hp2 : 2 ≤ hch.choose := hch.choose_spec.1.two_le
      have hle : hch.choose ≤ _ := Nat.le_of_dvd hmem.1 hmem.2.1
      omega
    refine ⟨fun j hj => ?_, ?_⟩
    · by_cases hlt : j < n + 3
      · rw [prefixList_get_succ hlt]; exact ih.1 j hlt
      · have heq : j = n + 3 := by omega
        subst heq
        rw [prefixList_get_last]
        omega
    · rw [prefixList_get_last]
      exact hnext_ge2

theorem exists_sequence : OMA.R_oeis_a361534_R2.H1 := by
  classical
  let a : ℕ → ℕ := fun n => (prefixList n)[n]!
  have ha_eq : ∀ n j, j < n + 3 → a j = (prefixList n)[j]! := by
    intro n j hj
    dsimp [a]
    by_cases hjn : j ≤ n
    · exact (prefixList_get_le hjn (by omega)).symm
    · exact prefixList_get_le (by omega) hj
  refine ⟨a, rfl, by decide, by decide, ?_⟩
  intro n
  have hpos := prefixList_pos_and_last_ge_two n
  have hlen : (prefixList n).length = n + 3 := prefixList_length n
  have hch : ∃ p : ℕ, IsChosenPrime (prefixList n)[(prefixList n).length - 3]!
      (prefixList n)[(prefixList n).length - 2]! (prefixList n)[(prefixList n).length - 1]! p := by
    rw [hlen]
    exact exists_chosen_prime (hpos.1 n (by omega)) (hpos.1 (n + 1) (by omega))
      (hpos.1 (n + 2) (by omega)) hpos.2
  set p := hch.choose
  refine ⟨p, ?_, ?_⟩
  · have hspec : IsChosenPrime (prefixList n)[(prefixList n).length - 3]!
        (prefixList n)[(prefixList n).length - 2]! (prefixList n)[(prefixList n).length - 1]! p :=
      hch.choose_spec
    rw [hlen] at hspec
    simpa [ha_eq n n (by omega), ha_eq n (n + 1) (by omega), ha_eq n (n + 2) (by omega)] using hspec
  · have ha3 : a (n + 3) = nextTerm (prefixList n) := by
      have h1 : a (n + 3) = (prefixList (n + 1))[n + 3]! := ha_eq (n + 1) (n + 3) (by omega)
      rw [h1, prefixList_get_last]
    rw [ha3]
    unfold nextTerm
    rw [dif_pos hch]
    obtain ⟨v, hv⟩ := exists_least_unused_mult hch.choose hch.choose_spec.1 (prefixList n)
    have hset_eq : {v : ℕ | 0 < v ∧ hch.choose ∣ v ∧ ∀ j < n + 3, a j ≠ v} =
        {v : ℕ | 0 < v ∧ hch.choose ∣ v ∧ ∀ j < (prefixList n).length, (prefixList n)[j]! ≠ v} := by
      ext u
      simp only [Set.mem_setOf_eq, hlen]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2, fun j hj => by rw [← ha_eq n j hj]; exact h3 j hj⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2, fun j hj => by rw [ha_eq n j hj]; exact h3 j hj⟩
    rw [hset_eq]
    exact ⟨Nat.sInf_mem ⟨v, hv.1⟩, fun u hu => Nat.sInf_le hu⟩

end OeisA361534H1

theorem OMA.solution : OMA.R_oeis_a361534_R2.H1 :=
  OeisA361534H1.exists_sequence
