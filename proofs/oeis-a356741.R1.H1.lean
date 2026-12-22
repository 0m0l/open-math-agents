import OMAReductions.R_oeis_a356741_R1
import Mathlib

namespace PtestCore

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

end PtestCore

namespace OMAFaddatA356741

open PtestCore

def primB (p : ℕ) : ℕ := ∏ i ∈ (Finset.range (p + 1)).filter (fun i => ptest i = true), i

theorem prim_eq (p : ℕ) : primorial p = primB p := by
  unfold primorial primB
  rw [Finset.filter_congr (fun x _ => (ptest_iff x).symm)]

def L : List (ℕ × ℕ) := [(3, 2), (5, 2), (7, 3), (11, 2), (13, 3), (17, 2), (19, 7), (23, 3), (29, 2), (31, 3), (37, 3), (41, 2), (43, 5), (47, 3), (53, 3), (59, 2), (61, 3), (67, 3), (71, 2), (73, 3), (79, 5), (83, 3), (89, 11), (97, 3), (101, 2), (103, 3), (107, 2), (109, 5), (113, 11), (127, 5), (131, 3), (137, 2), (139, 7), (149, 2), (151, 3), (157, 3), (163, 5), (167, 3), (173, 3), (179, 2), (181, 5), (191, 2), (193, 3), (197, 2), (199, 5), (211, 5), (223, 3), (227, 2), (229, 7), (233, 3), (239, 2), (241, 5), (251, 3), (257, 3), (263, 3), (269, 2), (271, 3), (277, 3), (281, 2), (283, 5), (293, 7), (307, 3), (311, 2), (313, 7), (317, 5), (331, 3), (337, 5), (347, 2), (349, 5), (353, 3), (359, 5), (367, 3), (373, 3), (379, 5), (383, 3), (389, 5), (397, 7), (401, 5), (409, 5), (419, 2), (421, 7), (431, 2), (433, 3), (439, 11), (443, 3), (449, 5), (457, 3), (461, 2), (463, 7), (467, 7), (479, 5), (487, 11), (491, 5), (499, 7), (503, 3), (509, 7), (521, 2), (523, 7), (541, 3), (547, 5), (557, 3), (563, 3), (569, 2), (571, 3), (577, 5), (587, 3), (593, 3), (599, 2), (601, 3), (607, 3), (613, 3), (617, 2), (619, 7), (631, 5), (641, 2), (643, 5), (647, 3), (653, 3), (659, 2), (661, 5), (673, 7), (677, 3), (683, 13), (691, 11), (701, 7), (709, 5), (719, 7), (727, 3), (733, 3), (739, 5), (743, 5), (751, 3), (757, 5), (761, 7), (769, 11), (773, 7), (787, 7), (797, 5), (809, 2), (811, 7), (821, 2), (823, 3), (827, 2), (829, 5), (839, 7), (853, 3), (857, 2), (859, 7), (863, 13), (877, 3), (881, 2), (883, 7), (887, 7), (907, 5), (911, 5), (919, 7), (929, 17), (937, 5), (941, 3), (947, 3), (953, 5), (967, 5), (971, 3), (977, 3), (983, 5), (991, 3), (997, 11)]

def rowB (q : ℕ) : Bool :=
  !(ptest q && q != 2) ||
    match L.lookup q with
    | some p => ptest p && ptest (q + primB p)
    | none => false

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem table : (List.range 1001).all rowB = true := by decide +kernel

end OMAFaddatA356741

open OMAFaddatA356741 PtestCore in
theorem OMA.solution : OMA.R_oeis_a356741_R1.H1 := by
  intro q hq h2 hle
  have h := List.all_eq_true.mp table q (List.mem_range.mpr (by omega))
  have e1 := (ptest_iff q).mpr hq
  have e2 : (q != 2) = true := by simpa using h2
  simp only [rowB, e1, e2, Bool.and_self, Bool.not_true, Bool.false_or] at h
  split at h
  · next p _ =>
    simp only [Bool.and_eq_true] at h
    refine ⟨p, (ptest_iff p).mp h.1, ?_⟩
    rw [prim_eq]
    exact (ptest_iff _).mp h.2
  · exact absurd h Bool.false_ne_true
