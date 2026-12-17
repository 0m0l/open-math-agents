import OMAReductions.R_Brocard_brocard_conjecture_R1_H2_R1
import Mathlib

namespace BrocardH1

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


def T : List ℕ := [7, 13, 23, 31, 43, 59, 73, 97, 113, 137, 157, 191, 211, 241, 277, 307, 347, 383, 421, 463, 509, 557, 601, 653, 709, 757, 821, 877, 937, 997, 1061, 1123, 1193, 1277, 1361, 1409, 1483, 1567, 1657, 1723, 1811, 1901, 1987, 2081, 2179, 2267, 2357, 2459, 2551, 2657, 2767, 2879, 2971, 3083, 3203, 3307, 3433, 3541, 3671, 3793, 3907, 4049, 4177, 4297, 4423, 4561, 4703, 4831, 4973, 5113, 5261, 5407, 5557, 5701, 5857, 6007, 6163, 6323, 6481, 6653, 6823, 6977, 7151, 7321, 7487, 7669, 7841, 8011, 8191, 8377, 8563, 8747, 8933, 9127, 9319, 9511, 9719, 9901, 10103, 10303, 10513, 10723, 10937, 11131, 11351, 11579, 11777, 12007, 12211, 12433, 12659, 12889, 13121, 13367, 13577, 13807, 14051, 14281, 14533, 14767, 15013, 15259, 15511, 15761, 16007, 16267, 16519, 16787, 17033, 17293, 17569, 17827, 18097, 18367, 18637, 18911, 19183, 19463, 19751, 20023, 20323, 20593, 20887, 21179, 21467, 21757, 22063, 22367, 22651, 22961, 23269, 23563, 23873, 24181, 24499, 24809, 25127, 25447, 25763, 26083, 26407, 26737, 27061, 27397, 27733, 28057, 28393, 28751, 29077, 29423, 29759, 30103, 30467, 30803, 31153, 31511, 31873, 32233, 32587, 32957, 33311, 33679, 34057, 34421, 34807, 35159, 35533, 35911, 36293, 36677, 37057, 37447, 37831, 38231, 38629, 39019, 39409, 39821, 40213, 40609, 41011, 41413, 41843, 42239, 42643, 43063, 43481, 43891, 44351, 44741, 45161, 45587, 46021, 46441, 46877, 47309, 47743, 48187, 48623, 49069, 49523, 49957, 50411, 50857, 51307, 51767, 52223, 52673, 53147, 53593, 54059, 54539, 55001, 55469, 55933, 56417, 56891, 57367, 57847, 58337, 58831, 59333, 59791, 60271, 60763, 61261, 61757, 62273, 62753, 63277, 63761, 64271, 64781, 65287]

def good (i : ℕ) : Bool :=
  decide ((i + 2) * (i + 2 + 1) < T.getD i 0) && decide (T.getD i 0 < (i + 2 + 1) ^ 2) &&
    ptest (T.getD i 0)

set_option maxHeartbeats 0 in
lemma all_good : (List.range 254).all good = true := by decide +kernel

end BrocardH1

open BrocardH1 in
theorem OMA.solution : OMA.R_Brocard_brocard_conjecture_R1_H2_R1.H1 := by
  intro x hx2 hx
  have h := List.all_eq_true.mp all_good (x - 2) (List.mem_range.mpr (by omega))
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [show x - 2 + 2 = x by omega] at h1 h2
  exact ⟨_, (ptest_iff _).mp h3, h1, h2⟩
