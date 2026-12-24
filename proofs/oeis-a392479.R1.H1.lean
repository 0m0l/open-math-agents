import OMAReductions.R_oeis_a392479_R1
import Mathlib

/-!
# Step `oeis-a392479.R1.H1`: primes r ≤ 500

For each prime `r ≤ 500` an explicit pair of primes `p, q` with `p ^ 3 = r + 2 q` is listed and
checked by the kernel, with a trial-division primality test proved equal to `Nat.Prime`.
-/

namespace A392479H1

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

def wit : List (ℕ × ℕ × ℕ) := [
  (2, 2, 3),
  (3, 5, 61),
  (5, 3, 11),
  (7, 5, 59),
  (11, 13, 1093),
  (13, 3, 7),
  (17, 3, 5),
  (19, 5, 53),
  (23, 3, 2),
  (29, 7, 157),
  (31, 5, 47),
  (37, 11, 647),
  (41, 7, 151),
  (43, 5, 41),
  (47, 37, 25303),
  (53, 31, 14869),
  (59, 13, 1069),
  (61, 23, 6053),
  (67, 5, 29),
  (71, 13, 1063),
  (73, 23, 6047),
  (79, 5, 23),
  (83, 421, 37309189),
  (89, 7, 127),
  (97, 11, 617),
  (101, 43, 39703),
  (103, 5, 11),
  (107, 61, 113437),
  (109, 23, 6029),
  (113, 19, 3373),
  (127, 17, 2393),
  (131, 13, 1033),
  (137, 7, 103),
  (139, 113, 721379),
  (149, 7, 97),
  (151, 17, 2381),
  (157, 11, 587),
  (163, 29, 12113),
  (167, 37, 25243),
  (173, 19, 3343),
  (179, 13, 1009),
  (181, 347, 20890871),
  (191, 73, 194413),
  (193, 11, 569),
  (197, 7, 73),
  (199, 17, 2357),
  (211, 17, 2351),
  (223, 113, 721337),
  (227, 97, 456223),
  (229, 47, 51797),
  (233, 19, 3313),
  (239, 61, 113371),
  (241, 83, 285773),
  (251, 193, 3594403),
  (257, 7, 43),
  (263, 13, 967),
  (269, 7, 37),
  (271, 89, 352349),
  (277, 59, 102551),
  (281, 7, 31),
  (283, 41, 34319),
  (293, 43, 39607),
  (307, 29, 12041),
  (311, 37, 25171),
  (313, 11, 509),
  (317, 7, 13),
  (331, 113, 721283),
  (337, 7, 3),
  (347, 37, 25153),
  (349, 11, 491),
  (353, 19, 3253),
  (359, 13, 919),
  (367, 17, 2273),
  (373, 11, 479),
  (379, 17, 2267),
  (383, 13, 907),
  (389, 367, 24715237),
  (397, 11, 467),
  (401, 19, 3229),
  (409, 11, 461),
  (419, 37, 25117),
  (421, 419, 36779819),
  (431, 13, 883),
  (433, 11, 449),
  (439, 17, 2237),
  (443, 13, 877),
  (449, 223, 5544559),
  (457, 47, 51683),
  (461, 67, 150151),
  (463, 269, 9732323),
  (467, 349, 21254041),
  (479, 13, 859),
  (487, 17, 2213),
  (491, 13, 853),
  (499, 17, 2207)]

def ok (r : ℕ) : Bool :=
  wit.any fun w => w.1 == r && ptest w.2.1 && ptest w.2.2 && w.2.1 ^ 3 == r + 2 * w.2.2

def allok : Bool := (List.range 501).all fun r => !ptest r || ok r

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma allok_true : allok = true := by decide +kernel

lemma ok_sound (r : ℕ) (h : ok r = true) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (r : ℤ) = (p : ℤ) ^ 3 - 2 * q := by
  simp only [ok, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨w, -, ⟨⟨⟨-, h1⟩, h2⟩, h3⟩⟩ := h
  refine ⟨w.2.1, w.2.2, (ptest_iff _).mp h1, (ptest_iff _).mp h2, ?_⟩
  have h4 : ((w.2.1 ^ 3 : ℕ) : ℤ) = ((r + 2 * w.2.2 : ℕ) : ℤ) := by rw [h3]
  push_cast at h4
  linarith

end A392479H1

theorem OMA.solution : OMA.R_oeis_a392479_R1.H1 := by
  intro r hr hp
  have h := A392479H1.allok_true
  simp only [A392479H1.allok, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  rcases h r (by omega) with h2 | h2
  · rw [(A392479H1.ptest_iff r).mpr hp] at h2
    exact absurd h2 (by decide)
  · exact A392479H1.ok_sound r h2
