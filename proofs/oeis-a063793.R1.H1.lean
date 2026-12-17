import OMAReductions.R_oeis_a063793_R1
import Mathlib

namespace A063793W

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


def W : List (ℕ × ℕ) := [(3, 7), (5, 23), (7, 89), (11, 199), (13, 113), (17, 523), (19, 887),
  (23, 1669), (29, 4297), (31, 5591), (37, 30593), (41, 16141), (43, 15683), (47, 28229),
  (53, 35617), (59, 43331), (61, 34061), (67, 134513), (71, 31397), (73, 404597), (79, 542603),
  (83, 461717), (89, 404851), (97, 604073)]

def wit (p : ℕ) : ℕ := ((W.find? (fun x => x.1 == p)).map (·.2)).getD 0

def ok (p : ℕ) : Bool :=
  ptest (wit p) && ptest (wit p + p + 1) && (List.range p).all (fun i => !ptest (wit p + 1 + i))

lemma all_ok : (List.range 101).all (fun p => !(ptest p && p != 2) || ok p) = true := by
  decide +kernel

end A063793W

open A063793W in
theorem OMA.solution : OMA.R_oeis_a063793_R1.H1 := by
  intro p hp hpr hp2
  have h := List.all_eq_true.mp all_ok p (List.mem_range.mpr (by omega))
  have hpt : ptest p = true := (ptest_iff p).mpr hpr
  simp only [hpt, Bool.true_and, Bool.or_eq_true, Bool.not_eq_true', bne_eq_false_iff_eq] at h
  rcases h with h | h
  · exact absurd h hp2
  simp only [ok, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨wit p, (ptest_iff _).mp h1, (ptest_iff _).mp h2, ?_⟩
  intro r hr1 hr2 hrp
  have := List.all_eq_true.mp h3 (r - (wit p + 1)) (List.mem_range.mpr (by omega))
  rw [show wit p + 1 + (r - (wit p + 1)) = r by omega, (ptest_iff r).mpr hrp] at this
  simp at this
