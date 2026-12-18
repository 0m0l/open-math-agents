import OMAReductions.R_oeis_a392155_R1
import Mathlib

/-!
# oeis-a392155.R1.H1: the first 100 terms are a permutation of 1..100

A Boolean admissibility test (trial-division primality proved equal to Nat.Prime) is shown to
decide membership in the set whose infimum defines `next`; the kernel checks that each of the first
100 listed terms is admissible and that every smaller number is not, which identifies `pref n`
with the prefixes of the list.
-/

namespace A392155F

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d+f)*(d+f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [Nat.add_zero] at h
    simp only [go, true_iff]
    intro m hm hmm
    have : d*d ≤ m*m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hd h
    simp only [go]
    by_cases h1 : n < d*d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      have : d*d ≤ m*m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d+1) (by omega) (by rw [show d+1+f = d+(f+1) by omega]; exact h)]
        constructor
        · intro H m hm hmm
          rcases Nat.eq_or_lt_of_le hm with e | e
          · subst e; intro hd'; exact h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact H m e hmm
        · intro H m hm hmm
          exact H m (by omega) hmm

def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_iff (n : ℕ) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, ptest, Bool.and_eq_true, decide_eq_true_iff,
    go_spec n n 2 (by norm_num) (by nlinarith)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mpr hs)⟩

open OMA.S_oeis_a392155

def adm (L : List ℕ) (m : ℕ) : Bool :=
  0 < m && !(L.contains m) && (List.range (L.length + 1)).any (fun j => ptest ((L.drop j).sum + m))

lemma adm_iff (L : List ℕ) (m : ℕ) :
    adm L m = true ↔ (0 < m ∧ m ∉ L ∧ ∃ j ≤ L.length, Nat.Prime ((L.drop j).sum + m)) := by
  have hc : L.contains m = false ↔ m ∉ L := by simp
  simp only [adm, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', hc,
    List.any_eq_true, List.mem_range, ptest_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, j, hj, hp⟩
    exact ⟨h1, h2, j, by omega, hp⟩
  · rintro ⟨h1, h2, j, hj, hp⟩
    exact ⟨⟨h1, h2⟩, j, by omega, hp⟩

lemma next_eq (L : List ℕ) (m : ℕ) (h1 : adm L m = true)
    (h2 : ∀ k, k < m → adm L k = false) : next L = m := by
  have hm := (adm_iff L m).mp h1
  unfold next
  apply le_antisymm (Nat.sInf_le hm)
  apply le_csInf ⟨m, hm⟩
  intro b hb
  by_contra hlt
  have := h2 b (by omega)
  rw [(adm_iff L b).mpr hb] at this
  exact absurd this (by decide)

def A : List ℕ := [2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 18, 20, 21, 22, 23, 24, 26, 25, 28, 29, 27, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 74, 77, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 88, 90, 91, 92, 94, 93, 95, 96, 97, 98, 99, 100]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk : ∀ n, n < 100 → adm (A.take n) (A.getD n 0) = true ∧
    (∀ k, k < A.getD n 0 → adm (A.take n) k = false) ∧
    A.take (n + 1) = A.take n ++ [A.getD n 0] := by decide +kernel

lemma pref_eq : ∀ n, n ≤ 100 → pref n = A.take n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    obtain ⟨h1, h2, h3⟩ := chk n (by omega)
    rw [OMA.R_oeis_a392155_R1.pref_succ, ih (by omega), h3, next_eq _ _ h1 h2]

lemma cover : ∀ m, m < 101 → 1 ≤ m → ∃ n, n < 100 ∧ A.getD n 0 = m := by decide +kernel

end A392155F

open A392155F in
theorem OMA.solution : OMA.R_oeis_a392155_R1.H1 := by
  intro m h1 h2
  obtain ⟨n, hn, he⟩ := cover m (by omega) h1
  obtain ⟨c1, c2, -⟩ := chk n hn
  refine ⟨n + 1, by omega, ?_⟩
  rw [OMA.R_oeis_a392155_R1.a_succ, pref_eq n (by omega), next_eq _ _ c1 c2, he]
