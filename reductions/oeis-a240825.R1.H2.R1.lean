import OMAReductions.R_oeis_a240825_R1

/-!
# Reduction of `oeis-a240825.R1.H2` (Hofstadter mortality conjecture, coprime pairs)

Directly proves mortality (`¬ Immortal n k`) for:
- `(1, 1)` (`T = 7`),
- `(3, 1)` (`T = 163`),
- the entire infinite coprime family `n = 2 * k - 1` for all `k ≥ 2`:
  - `(3, 2)` (`T = 30`), `(5, 3)` (`T = 35`), `(7, 4)` (`T = 45`),
  - all `k ≥ 5` uniformly (`T(2*k - 1, k) = 12*k - 3`) via an exact 23-run
    piecewise-affine closed form proved by strong induction.

Splits the remaining genuinely open coprime regimes into four pairwise-disjoint
infinite hypotheses `H1`..`H4`.
-/

namespace OMA.R_oeis_a240825_R1_H2_R1

open OMA.S_oeis_a240825

private def checkList (n k : Nat) (xs : List Nat) : Bool :=
  (List.range xs.length).all fun i =>
    if i == 0 then true
    else if i ≤ n then xs.getD i 0 == i
    else
      let a := xs.getD (i - k) 0
      let b := xs.getD (i - n) 0
      1 ≤ a && a < i && 1 ≤ b && b < i &&
        xs.getD i 0 == xs.getD (i - a) 0 + xs.getD (i - b) 0

private theorem list_agrees {n k : Nat} {f : Nat → Nat}
    (hk : 1 ≤ k) (hkn : k ≤ n)
    (hinit : ∀ i, 1 ≤ i → i ≤ n → f i = i)
    (hrec : ∀ i, n < i → 1 ≤ f (i - k) ∧ f (i - k) < i ∧ 1 ≤ f (i - n) ∧ f (i - n) < i ∧
      f i = f (i - f (i - k)) + f (i - f (i - n)))
    (xs : List Nat) (hchk : checkList n k xs = true) :
    ∀ i, 1 ≤ i → i < xs.length → f i = xs.getD i 0 := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi hlt
    have hall : ∀ x ∈ List.range xs.length,
        (if x == 0 then true
         else if x ≤ n then xs.getD x 0 == x
         else
           let a := xs.getD (x - k) 0
           let b := xs.getD (x - n) 0
           1 ≤ a && a < x && 1 ≤ b && b < x &&
             xs.getD x 0 == xs.getD (x - a) 0 + xs.getD (x - b) 0) = true := by
      simpa [checkList, List.all_eq_true] using hchk
    have hi_chk := hall i (List.mem_range.mpr hlt)
    have hi0 : (i == 0) = false := by
      cases i with
      | zero => omega
      | succ _ => rfl
    rw [hi0] at hi_chk
    simp only [Bool.false_eq_true, ↓reduceIte] at hi_chk
    by_cases hin : i ≤ n
    · simp only [hin, ↓reduceIte, beq_iff_eq] at hi_chk
      rw [hinit i hi hin, hi_chk]
    · simp only [hin, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hi_chk
      rcases hi_chk with ⟨⟨⟨⟨ha1, ha2⟩, hb1⟩, hb2⟩, heq⟩
      have hgt : n < i := by omega
      have hstep := hrec i hgt
      have hfk : f (i - k) = xs.getD (i - k) 0 := ih (i - k) (by omega) (by omega) (by omega)
      have hfn : f (i - n) = xs.getD (i - n) 0 := ih (i - n) (by omega) (by omega) (by omega)
      have h1 : f (i - f (i - k)) = xs.getD (i - xs.getD (i - k) 0) 0 := by
        rw [hfk]
        exact ih (i - xs.getD (i - k) 0) (by omega) (by omega) (by omega)
      have h2 : f (i - f (i - n)) = xs.getD (i - xs.getD (i - n) 0) 0 := by
        rw [hfn]
        exact ih (i - xs.getD (i - n) 0) (by omega) (by omega) (by omega)
      rw [hstep.2.2.2.2, h1, h2, ← heq]

private theorem mortal_from_list {n k T : Nat} (hk : 1 ≤ k) (hkn : k ≤ n) (hTn : n < T)
    (xs : List Nat) (hsize : T - k < xs.length) (hchk : checkList n k xs = true)
    (hfail : T ≤ xs.getD (T - k) 0) : ¬ Immortal n k := by
  rintro ⟨f, hinit, hrec⟩
  have h1 := list_agrees hk hkn hinit hrec xs hchk (T - k) (by omega) hsize
  have h2 := (hrec T hTn).2.1
  omega

private def tbl_1_1 : List Nat := [0, 1, 2, 2, 4, 2, 8]
private def tbl_3_2 : List Nat := [0, 1, 2, 3, 5, 5, 4, 4, 8, 10, 6, 4, 6, 14, 14, 11, 4, 7, 18, 17, 16, 8, 9, 15, 15, 10, 8, 13, 34, 12]
private def tbl_5_3 : List Nat := [0, 1, 2, 3, 4, 5, 8, 8, 8, 6, 7, 6, 12, 13, 16, 11, 10, 6, 13, 9, 22, 14, 23, 8, 18, 5, 25, 10, 30, 10, 27, 9, 46, 11, 23]
private def tbl_7_4 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 11, 11, 11, 11, 8, 9, 10, 8, 16, 17, 18, 22, 15, 15, 14, 8, 18, 18, 12, 30, 20, 19, 32, 10, 18, 25, 6, 26, 35, 13, 38, 24, 13, 46, 20, 33, 20]

private theorem not_immortal_1_1 : ¬ Immortal 1 1 :=
  mortal_from_list (n := 1) (k := 1) (T := 7) (by omega) (by omega) (by omega)
    tbl_1_1 (by decide) (by decide) (by decide)

private def checkStep (n k N : Nat) (g : Nat → Nat) (i : Nat) : Bool :=
  if N ≤ i then true
  else if i == 0 then true
  else if i ≤ n then g i == i
  else
    let a := g (i - k)
    let b := g (i - n)
    1 ≤ a && a < i && 1 ≤ b && b < i && g i == g (i - a) + g (i - b)

private def checkTree (n k N : Nat) (g : Nat → Nat) : Nat → Nat → Bool
  | 0, lo => checkStep n k N g lo
  | d + 1, lo => checkTree n k N g d lo && checkTree n k N g d (lo + 2 ^ d)

private theorem checkTree_spec {n k N : Nat} {g : Nat → Nat} :
    ∀ d lo, checkTree n k N g d lo = true →
      ∀ i, lo ≤ i → i < lo + 2 ^ d → checkStep n k N g i = true
  | 0, lo, hchk, i, hlo, hhi => by
    have heq : i = lo := by omega
    subst heq
    exact hchk
  | d + 1, lo, hchk, i, hlo, hhi => by
    simp only [checkTree, Bool.and_eq_true] at hchk
    by_cases hmid : i < lo + 2 ^ d
    · exact checkTree_spec d lo hchk.1 i hlo hmid
    · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by
        rw [Nat.pow_succ]; omega
      exact checkTree_spec d (lo + 2 ^ d) hchk.2 i (by omega) (by omega)

private theorem fn_agrees {n k N d : Nat} {f g : Nat → Nat}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hNd : N ≤ 2 ^ d)
    (hinit : ∀ i, 1 ≤ i → i ≤ n → f i = i)
    (hrec : ∀ i, n < i → 1 ≤ f (i - k) ∧ f (i - k) < i ∧ 1 ≤ f (i - n) ∧ f (i - n) < i ∧
      f i = f (i - f (i - k)) + f (i - f (i - n)))
    (hchk : checkTree n k N g d 0 = true) :
    ∀ i, 1 ≤ i → i < N → f i = g i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi hlt
    have hi_chk := checkTree_spec d 0 hchk i (by omega) (by omega)
    unfold checkStep at hi_chk
    have hnotN : ¬ N ≤ i := by omega
    rw [if_neg hnotN] at hi_chk
    have hi0 : (i == 0) = false := by
      cases i with
      | zero => omega
      | succ _ => rfl
    rw [hi0] at hi_chk
    simp only [Bool.false_eq_true, ↓reduceIte] at hi_chk
    by_cases hin : i ≤ n
    · simp only [hin, ↓reduceIte, beq_iff_eq] at hi_chk
      rw [hinit i hi hin, hi_chk]
    · simp only [hin, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hi_chk
      rcases hi_chk with ⟨⟨⟨⟨ha1, ha2⟩, hb1⟩, hb2⟩, heq⟩
      have hgt : n < i := by omega
      have hstep := hrec i hgt
      have hfk : f (i - k) = g (i - k) := ih (i - k) (by omega) (by omega) (by omega)
      have hfn : f (i - n) = g (i - n) := ih (i - n) (by omega) (by omega) (by omega)
      have h1 : f (i - f (i - k)) = g (i - g (i - k)) := by
        rw [hfk]
        exact ih (i - g (i - k)) (by omega) (by omega) (by omega)
      have h2 : f (i - f (i - n)) = g (i - g (i - n)) := by
        rw [hfn]
        exact ih (i - g (i - n)) (by omega) (by omega) (by omega)
      rw [hstep.2.2.2.2, h1, h2, ← heq]

private theorem mortal_from_tree {n k T N d : Nat} (hk : 1 ≤ k) (hkn : k ≤ n) (hTn : n < T)
    (hNd : N ≤ 2 ^ d) (g : Nat → Nat) (hsize : T - k < N) (hchk : checkTree n k N g d 0 = true)
    (hfail : T ≤ g (T - k)) : ¬ Immortal n k := by
  rintro ⟨f, hinit, hrec⟩
  have h1 := fn_agrees hk hkn hNd hinit hrec hchk (T - k) (by omega) hsize
  have h2 := (hrec T hTn).2.1
  omega

private def fn_3_1 (i : Nat) : Nat := (if i ≤ 81 then (if i ≤ 40 then (if i ≤ 20 then (if i ≤ 10 then (if i ≤ 5 then (if i ≤ 2 then (if i ≤ 1 then (if i ≤ 0 then 0 else 1) else 2) else (if i ≤ 4 then (if i ≤ 3 then 3 else 4) else 4)) else (if i ≤ 8 then (if i ≤ 7 then (if i ≤ 6 then 5 else 5) else 7) else (if i ≤ 9 then 6 else 8))) else (if i ≤ 15 then (if i ≤ 13 then (if i ≤ 12 then (if i ≤ 11 then 7 else 9) else 8) else (if i ≤ 14 then 10 else 9)) else (if i ≤ 18 then (if i ≤ 17 then (if i ≤ 16 then 12 else 9) else 12) else (if i ≤ 19 then 10 else 15)))) else (if i ≤ 30 then (if i ≤ 25 then (if i ≤ 23 then (if i ≤ 22 then (if i ≤ 21 then 11 else 16) else 12) else (if i ≤ 24 then 17 else 13)) else (if i ≤ 28 then (if i ≤ 27 then (if i ≤ 26 then 18 else 14) else 19) else (if i ≤ 29 then 15 else 21))) else (if i ≤ 35 then (if i ≤ 33 then (if i ≤ 32 then (if i ≤ 31 then 17 else 18) else 18) else (if i ≤ 34 then 21 else 19)) else (if i ≤ 38 then (if i ≤ 37 then (if i ≤ 36 then 21 else 24) else 20) else (if i ≤ 39 then 22 else 24))))) else (if i ≤ 61 then (if i ≤ 51 then (if i ≤ 46 then (if i ≤ 43 then (if i ≤ 42 then (if i ≤ 41 then 20 else 31) else 19) else (if i ≤ 45 then (if i ≤ 44 then 30 else 19) else 28)) else (if i ≤ 49 then (if i ≤ 48 then (if i ≤ 47 then 19 else 30) else 21) else (if i ≤ 50 then 32 else 21))) else (if i ≤ 56 then (if i ≤ 54 then (if i ≤ 53 then (if i ≤ 52 then 34 else 21) else 36) else (if i ≤ 55 then 21 else 38)) else (if i ≤ 59 then (if i ≤ 58 then (if i ≤ 57 then 21 else 48) else 18) else (if i ≤ 60 then 53 else 15)))) else (if i ≤ 71 then (if i ≤ 66 then (if i ≤ 64 then (if i ≤ 63 then (if i ≤ 62 then 49 else 18) else 49) else (if i ≤ 65 then 24 else 61)) else (if i ≤ 69 then (if i ≤ 68 then (if i ≤ 67 then 17 else 51) else 19) else (if i ≤ 70 then 42 else 30))) else (if i ≤ 76 then (if i ≤ 74 then (if i ≤ 73 then (if i ≤ 72 then 52 else 28) else 58) else (if i ≤ 75 then 21 else 51)) else (if i ≤ 79 then (if i ≤ 78 then (if i ≤ 77 then 28 else 53) else 37) else (if i ≤ 80 then 53 else 38)))))) else (if i ≤ 122 then (if i ≤ 102 then (if i ≤ 92 then (if i ≤ 87 then (if i ≤ 84 then (if i ≤ 83 then (if i ≤ 82 then 49 else 42) else 59) else (if i ≤ 86 then (if i ≤ 85 then 39 else 49) else 39)) else (if i ≤ 90 then (if i ≤ 89 then (if i ≤ 88 then 42 else 43) else 40) else (if i ≤ 91 then 42 else 53))) else (if i ≤ 97 then (if i ≤ 95 then (if i ≤ 94 then (if i ≤ 93 then 45 else 55) else 55) else (if i ≤ 96 then 41 else 69)) else (if i ≤ 100 then (if i ≤ 99 then (if i ≤ 98 then 34 else 72) else 36) else (if i ≤ 101 then 41 else 36)))) else (if i ≤ 112 then (if i ≤ 107 then (if i ≤ 105 then (if i ≤ 104 then (if i ≤ 103 then 34 else 60) else 38) else (if i ≤ 106 then 103 else 23)) else (if i ≤ 110 then (if i ≤ 109 then (if i ≤ 108 then 81 else 24) else 88) else (if i ≤ 111 then 33 else 79))) else (if i ≤ 117 then (if i ≤ 115 then (if i ≤ 114 then (if i ≤ 113 then 34 else 91) else 38) else (if i ≤ 116 then 102 else 27)) else (if i ≤ 120 then (if i ≤ 119 then (if i ≤ 118 then 95 else 26) else 100) else (if i ≤ 121 then 29 else 86))))) else (if i ≤ 142 then (if i ≤ 132 then (if i ≤ 127 then (if i ≤ 125 then (if i ≤ 124 then (if i ≤ 123 then 36 else 97) else 41) else (if i ≤ 126 then 79 else 51)) else (if i ≤ 130 then (if i ≤ 129 then (if i ≤ 128 then 67 else 81) else 58) else (if i ≤ 131 then 77 else 42))) else (if i ≤ 137 then (if i ≤ 135 then (if i ≤ 134 then (if i ≤ 133 then 63 else 51) else 104) else (if i ≤ 136 then 46 else 91)) else (if i ≤ 140 then (if i ≤ 139 then (if i ≤ 138 then 40 else 117) else 33) else (if i ≤ 141 then 122 else 28)))) else (if i ≤ 152 then (if i ≤ 147 then (if i ≤ 145 then (if i ≤ 144 then (if i ≤ 143 then 126 else 28) else 54) else (if i ≤ 146 then 68 else 63)) else (if i ≤ 150 then (if i ≤ 149 then (if i ≤ 148 then 94 else 59) else 81) else (if i ≤ 151 then 63 else 88))) else (if i ≤ 157 then (if i ≤ 155 then (if i ≤ 154 then (if i ≤ 153 then 76 else 95) else 70) else (if i ≤ 156 then 102 else 70)) else (if i ≤ 160 then (if i ≤ 159 then (if i ≤ 158 then 84 else 42) else 135) else (if i ≤ 161 then 46 else 202)))))))

private theorem not_immortal_3_1 : ¬ Immortal 3 1 :=
  mortal_from_tree (n := 3) (k := 1) (T := 163) (N := 163) (d := 8)
    (by omega) (by omega) (by omega) (by omega)
    fn_3_1 (by omega) (by decide) (by decide)

private theorem not_immortal_3_2 : ¬ Immortal 3 2 :=
  mortal_from_list (n := 3) (k := 2) (T := 30) (by omega) (by omega) (by omega)
    tbl_3_2 (by decide) (by decide) (by decide)

private theorem not_immortal_5_3 : ¬ Immortal 5 3 :=
  mortal_from_list (n := 5) (k := 3) (T := 35) (by omega) (by omega) (by omega)
    tbl_5_3 (by decide) (by decide) (by decide)

private theorem not_immortal_7_4 : ¬ Immortal 7 4 :=
  mortal_from_list (n := 7) (k := 4) (T := 45) (by omega) (by omega) (by omega)
    tbl_7_4 (by decide) (by decide) (by decide)

private def f2km1 (k i : Nat) : Nat :=
  if i ≤ 2 * k - 1 then i
  else if i ≤ 3 * k - 1 then 3 * k - 1
  else if i ≤ 4 * k - 2 then i - k
  else if i = 4 * k - 1 then 2 * k
  else if i = 4 * k then 4 * k
  else if i ≤ 5 * k - 2 then i
  else if i = 5 * k - 1 then 6 * k - 2
  else if i ≤ 6 * k - 3 then 4 * k - 1
  else if i = 6 * k - 2 then 4 * k - 2
  else if i = 6 * k - 1 then 2 * k
  else if i ≤ 7 * k - 3 then 5 * k - 2
  else if i = 7 * k - 2 then 3 * k
  else if i = 7 * k - 1 then 8 * k - 2
  else if i ≤ 8 * k - 4 then i - 2 * k
  else if i = 8 * k - 3 then 5 * k - 1
  else if i = 8 * k - 2 then 9 * k - 4
  else if i = 8 * k - 1 then 2 * k + 2
  else if i = 8 * k then 4 * k + 2
  else if i ≤ 9 * k - 4 then i - 4 * k + 2
  else if i = 9 * k - 3 then 7 * k - 3
  else if i = 9 * k - 2 then k + 2
  else if i ≤ 10 * k - 5 then 7 * k - 2
  else if i = 10 * k - 4 then 10 * k - 5
  else if i = 10 * k - 3 then 3 * k + 1
  else if i = 10 * k - 2 then 11 * k - 6
  else if i = 10 * k - 1 then 6 * k
  else if i ≤ 11 * k - 5 then i - 4 * k + 1
  else if i = 11 * k - 4 then 3 * k + 1
  else 13 * k - 6

private theorem f2km1_rec_step_1 (k i : Nat) (hk : 5 ≤ k) (hlo : 2 * k ≤ i) (hhi : i ≤ 6 * k - 1) :
    f2km1 k i = f2km1 k (i - f2km1 k (i - k)) + f2km1 k (i - f2km1 k (i - (2 * k - 1))) ∧
    1 ≤ f2km1 k (i - k) ∧ f2km1 k (i - k) < i ∧
    1 ≤ f2km1 k (i - (2 * k - 1)) ∧ f2km1 k (i - (2 * k - 1)) < i := by
  have hcases :
      (2*k ≤ i ∧ i ≤ 3*k - 1) ∨
      (3*k ≤ i ∧ i ≤ 4*k - 2) ∨
      (i = 4*k - 1) ∨
      (i = 4*k) ∨
      (4*k + 1 ≤ i ∧ i ≤ 5*k - 2) ∨
      (i = 5*k - 1) ∨
      (i = 5*k) ∨
      (5*k + 1 ≤ i ∧ i ≤ 6*k - 3) ∨
      (i = 6*k - 2) ∨
      (i = 6*k - 1) := by omega
  rcases hcases with hc0 | hc1 | hc2 | hc3 | hc4 | hc5 | hc6 | hc7 | hc8 | hc9
  · have ha : f2km1 k (i - k) = (i - k) := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hb : f2km1 k (i - (2 * k - 1)) = (i - (2 * k - 1)) := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hi : f2km1 k i = 3 * k - 1 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfa : f2km1 k (i - ((i - k))) = (i - ((i - k))) := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfb : f2km1 k (i - ((i - (2 * k - 1)))) = (i - ((i - (2 * k - 1)))) := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    simp only [ha, hb, hi, hfa, hfb]; omega
  · have ha : f2km1 k (i - k) = 3 * k - 1 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hb : f2km1 k (i - (2 * k - 1)) = (i - (2 * k - 1)) := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hi : f2km1 k i = i - k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfa : f2km1 k (i - (3 * k - 1)) = (i - (3 * k - 1)) := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfb : f2km1 k (i - ((i - (2 * k - 1)))) = (i - ((i - (2 * k - 1)))) := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    simp only [ha, hb, hi, hfa, hfb]; omega
  · have ha : f2km1 k (i - k) = 3 * k - 1 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hb : f2km1 k (i - (2 * k - 1)) = 3 * k - 1 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hi : f2km1 k i = 2 * k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfa : f2km1 k (i - (3 * k - 1)) = (i - (3 * k - 1)) := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    simp only [ha, hb, hi, hfa]; omega
  · have ha : f2km1 k (i - k) = (i - k) - k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hb : f2km1 k (i - (2 * k - 1)) = 3 * k - 1 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hi : f2km1 k i = 4 * k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfa : f2km1 k (i - ((i - k) - k)) = 3 * k - 1 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfb : f2km1 k (i - (3 * k - 1)) = (i - (3 * k - 1)) := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    simp only [ha, hb, hi, hfa, hfb]; omega
  · have ha : f2km1 k (i - k) = (i - k) - k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hb : f2km1 k (i - (2 * k - 1)) = 3 * k - 1 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hi : f2km1 k i = i := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfa : f2km1 k (i - ((i - k) - k)) = 3 * k - 1 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfb : f2km1 k (i - (3 * k - 1)) = (i - (3 * k - 1)) := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    simp only [ha, hb, hi, hfa, hfb]; omega
  · have ha : f2km1 k (i - k) = 2 * k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hb : f2km1 k (i - (2 * k - 1)) = (i - (2 * k - 1)) - k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hi : f2km1 k i = 6 * k - 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfa : f2km1 k (i - (2 * k)) = 3 * k - 1 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfb : f2km1 k (i - ((i - (2 * k - 1)) - k)) = 3 * k - 1 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    simp only [ha, hb, hi, hfa, hfb]; omega
  · have ha : f2km1 k (i - k) = 4 * k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hb : f2km1 k (i - (2 * k - 1)) = (i - (2 * k - 1)) - k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hi : f2km1 k i = 4 * k - 1 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfa : f2km1 k (i - (4 * k)) = (i - (4 * k)) := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfb : f2km1 k (i - ((i - (2 * k - 1)) - k)) = 3 * k - 1 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    simp only [ha, hb, hi, hfa, hfb]; omega
  · have ha : f2km1 k (i - k) = (i - k) := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hb : f2km1 k (i - (2 * k - 1)) = (i - (2 * k - 1)) - k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hi : f2km1 k i = 4 * k - 1 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfa : f2km1 k (i - ((i - k))) = (i - ((i - k))) := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfb : f2km1 k (i - ((i - (2 * k - 1)) - k)) = 3 * k - 1 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    simp only [ha, hb, hi, hfa, hfb]; omega
  · have ha : f2km1 k (i - k) = (i - k) := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hb : f2km1 k (i - (2 * k - 1)) = 2 * k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hi : f2km1 k i = 4 * k - 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfa : f2km1 k (i - ((i - k))) = (i - ((i - k))) := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfb : f2km1 k (i - (2 * k)) = (i - (2 * k)) - k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    simp only [ha, hb, hi, hfa, hfb]; omega
  · have ha : f2km1 k (i - k) = 6 * k - 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hb : f2km1 k (i - (2 * k - 1)) = 4 * k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hi : f2km1 k i = 2 * k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfa : f2km1 k (i - (6 * k - 2)) = (i - (6 * k - 2)) := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfb : f2km1 k (i - (4 * k)) = (i - (4 * k)) := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    simp only [ha, hb, hi, hfa, hfb]; omega

set_option maxHeartbeats 800000 in
private theorem f2km1_rec_step_2 (k i : Nat) (hk : 5 ≤ k) (hlo : 6 * k ≤ i) (hhi : i ≤ 9 * k) :
    f2km1 k i = f2km1 k (i - f2km1 k (i - k)) + f2km1 k (i - f2km1 k (i - (2 * k - 1))) ∧
    1 ≤ f2km1 k (i - k) ∧ f2km1 k (i - k) < i ∧
    1 ≤ f2km1 k (i - (2 * k - 1)) ∧ f2km1 k (i - (2 * k - 1)) < i := by
  have hcases :
      (6*k ≤ i ∧ i ≤ 7*k - 3) ∨
      (i = 7*k - 2) ∨
      (i = 7*k - 1) ∨
      (7*k ≤ i ∧ i ≤ 8*k - 4) ∨
      (i = 8*k - 3) ∨
      (i = 8*k - 2) ∨
      (i = 8*k - 1) ∨
      (i = 8*k) ∨
      (8*k + 1 ≤ i ∧ i ≤ 9*k - 4) ∨
      (i = 9*k - 3) ∨
      (i = 9*k - 2) ∨
      (i = 9*k - 1) ∨
      (i = 9*k) := by omega
  rcases hcases with hc0 | hc1 | hc2 | hc3 | hc4 | hc5 | hc6 | hc7 | hc8 | hc9 | hc10 | hc11 | hc12
  · have ha : f2km1 k (i - k) = 4 * k - 1 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hb : f2km1 k (i - (2 * k - 1)) = (i - (2 * k - 1)) := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hi : f2km1 k i = 5 * k - 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfa : f2km1 k (i - (4 * k - 1)) = 3 * k - 1 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfb : f2km1 k (i - ((i - (2 * k - 1)))) = (i - ((i - (2 * k - 1)))) := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    simp only [ha, hb, hi, hfa, hfb]; omega
  · have ha : f2km1 k (i - k) = 4 * k - 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hb : f2km1 k (i - (2 * k - 1)) = 6 * k - 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hi : f2km1 k i = 3 * k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfa : f2km1 k (i - (4 * k - 2)) = (i - (4 * k - 2)) - k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfb : f2km1 k (i - (6 * k - 2)) = (i - (6 * k - 2)) := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    simp only [ha, hb, hi, hfa, hfb]; omega
  · have ha : f2km1 k (i - k) = 2 * k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hb : f2km1 k (i - (2 * k - 1)) = 4 * k - 1 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hi : f2km1 k i = 8 * k - 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfa : f2km1 k (i - (2 * k)) = 6 * k - 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfb : f2km1 k (i - (4 * k - 1)) = (i - (4 * k - 1)) - k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    simp only [ha, hb, hi, hfa, hfb]; omega
  · have ha : f2km1 k (i - k) = 5 * k - 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hb : f2km1 k (i - (2 * k - 1)) = 4 * k - 1 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hi : f2km1 k i = i - 2 * k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfa : f2km1 k (i - (5 * k - 2)) = 3 * k - 1 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfb : f2km1 k (i - (4 * k - 1)) = (i - (4 * k - 1)) - k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    simp only [ha, hb, hi, hfa, hfb]; omega
  · have ha : f2km1 k (i - k) = 5 * k - 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hb : f2km1 k (i - (2 * k - 1)) = 4 * k - 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hi : f2km1 k i = 5 * k - 1 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfa : f2km1 k (i - (5 * k - 2)) = 3 * k - 1 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfb : f2km1 k (i - (4 * k - 2)) = 2 * k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    simp only [ha, hb, hi, hfa, hfb]; omega
  · have ha : f2km1 k (i - k) = 3 * k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hb : f2km1 k (i - (2 * k - 1)) = 2 * k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hi : f2km1 k i = 9 * k - 4 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfa : f2km1 k (i - (3 * k)) = (i - (3 * k)) := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfb : f2km1 k (i - (2 * k)) = 4 * k - 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    simp only [ha, hb, hi, hfa, hfb]; omega
  · have ha : f2km1 k (i - k) = 8 * k - 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hb : f2km1 k (i - (2 * k - 1)) = 5 * k - 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hi : f2km1 k i = 2 * k + 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfa : f2km1 k (i - (8 * k - 2)) = (i - (8 * k - 2)) := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfb : f2km1 k (i - (5 * k - 2)) = (i - (5 * k - 2)) - k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    simp only [ha, hb, hi, hfa, hfb]; omega
  · have ha : f2km1 k (i - k) = (i - k) - 2 * k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hb : f2km1 k (i - (2 * k - 1)) = 5 * k - 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hi : f2km1 k i = 4 * k + 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfa : f2km1 k (i - ((i - k) - 2 * k)) = (i - ((i - k) - 2 * k)) - k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfb : f2km1 k (i - (5 * k - 2)) = (i - (5 * k - 2)) - k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    simp only [ha, hb, hi, hfa, hfb]; omega
  · have ha : f2km1 k (i - k) = (i - k) - 2 * k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hb : f2km1 k (i - (2 * k - 1)) = 5 * k - 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hi : f2km1 k i = i - 4 * k + 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfa : f2km1 k (i - ((i - k) - 2 * k)) = (i - ((i - k) - 2 * k)) - k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfb : f2km1 k (i - (5 * k - 2)) = (i - (5 * k - 2)) - k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    simp only [ha, hb, hi, hfa, hfb]; omega
  · have ha : f2km1 k (i - k) = 5 * k - 1 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hb : f2km1 k (i - (2 * k - 1)) = 3 * k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hi : f2km1 k i = 7 * k - 3 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfa : f2km1 k (i - (5 * k - 1)) = (i - (5 * k - 1)) - k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfb : f2km1 k (i - (3 * k)) = 4 * k - 1 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    simp only [ha, hb, hi, hfa, hfb]; omega
  · have ha : f2km1 k (i - k) = 9 * k - 4 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hb : f2km1 k (i - (2 * k - 1)) = 8 * k - 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hi : f2km1 k i = k + 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfa : f2km1 k (i - (9 * k - 4)) = (i - (9 * k - 4)) := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfb : f2km1 k (i - (8 * k - 2)) = (i - (8 * k - 2)) := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    simp only [ha, hb, hi, hfa, hfb]; omega
  · have ha : f2km1 k (i - k) = 2 * k + 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hb : f2km1 k (i - (2 * k - 1)) = (i - (2 * k - 1)) - 2 * k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hi : f2km1 k i = 7 * k - 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfa : f2km1 k (i - (2 * k + 2)) = 5 * k - 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfb : f2km1 k (i - ((i - (2 * k - 1)) - 2 * k)) = 2 * k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    simp only [ha, hb, hi, hfa, hfb]; omega
  · have ha : f2km1 k (i - k) = 4 * k + 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hb : f2km1 k (i - (2 * k - 1)) = (i - (2 * k - 1)) - 2 * k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hi : f2km1 k i = 7 * k - 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfa : f2km1 k (i - (4 * k + 2)) = (i - (4 * k + 2)) := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfb : f2km1 k (i - ((i - (2 * k - 1)) - 2 * k)) = 2 * k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    simp only [ha, hb, hi, hfa, hfb]; omega

set_option maxHeartbeats 800000 in
private theorem f2km1_rec_step_3 (k i : Nat) (hk : 5 ≤ k) (hlo : 9 * k + 1 ≤ i) (hhi : i ≤ 11 * k - 3) :
    f2km1 k i = f2km1 k (i - f2km1 k (i - k)) + f2km1 k (i - f2km1 k (i - (2 * k - 1))) ∧
    1 ≤ f2km1 k (i - k) ∧ f2km1 k (i - k) < i ∧
    1 ≤ f2km1 k (i - (2 * k - 1)) ∧ f2km1 k (i - (2 * k - 1)) < i := by
  have hcases :
      (9*k + 1 ≤ i ∧ i ≤ 10*k - 5) ∨
      (i = 10*k - 4) ∨
      (i = 10*k - 3) ∨
      (i = 10*k - 2) ∨
      (i = 10*k - 1) ∨
      (10*k ≤ i ∧ i ≤ 11*k - 5) ∨
      (i = 11*k - 4) ∨
      (i = 11*k - 3) := by omega
  rcases hcases with hc0 | hc1 | hc2 | hc3 | hc4 | hc5 | hc6 | hc7
  · have ha : f2km1 k (i - k) = (i - k) - 4 * k + 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hb : f2km1 k (i - (2 * k - 1)) = (i - (2 * k - 1)) - 2 * k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hi : f2km1 k i = 7 * k - 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfa : f2km1 k (i - ((i - k) - 4 * k + 2)) = (i - ((i - k) - 4 * k + 2)) := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfb : f2km1 k (i - ((i - (2 * k - 1)) - 2 * k)) = 2 * k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    simp only [ha, hb, hi, hfa, hfb]; omega
  · have ha : f2km1 k (i - k) = (i - k) - 4 * k + 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hb : f2km1 k (i - (2 * k - 1)) = 5 * k - 1 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hi : f2km1 k i = 10 * k - 5 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfa : f2km1 k (i - ((i - k) - 4 * k + 2)) = (i - ((i - k) - 4 * k + 2)) := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfb : f2km1 k (i - (5 * k - 1)) = (i - (5 * k - 1)) := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    simp only [ha, hb, hi, hfa, hfb]; omega
  · have ha : f2km1 k (i - k) = 7 * k - 3 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hb : f2km1 k (i - (2 * k - 1)) = 9 * k - 4 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hi : f2km1 k i = 3 * k + 1 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfa : f2km1 k (i - (7 * k - 3)) = (i - (7 * k - 3)) - k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfb : f2km1 k (i - (9 * k - 4)) = (i - (9 * k - 4)) := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    simp only [ha, hb, hi, hfa, hfb]; omega
  · have ha : f2km1 k (i - k) = k + 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hb : f2km1 k (i - (2 * k - 1)) = 2 * k + 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hi : f2km1 k i = 11 * k - 6 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfa : f2km1 k (i - (k + 2)) = (i - (k + 2)) - 4 * k + 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfb : f2km1 k (i - (2 * k + 2)) = (i - (2 * k + 2)) - 2 * k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    simp only [ha, hb, hi, hfa, hfb]; omega
  · have ha : f2km1 k (i - k) = 7 * k - 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hb : f2km1 k (i - (2 * k - 1)) = 4 * k + 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hi : f2km1 k i = 6 * k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfa : f2km1 k (i - (7 * k - 2)) = (i - (7 * k - 2)) - k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfb : f2km1 k (i - (4 * k + 2)) = 4 * k - 1 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    simp only [ha, hb, hi, hfa, hfb]; omega
  · have ha : f2km1 k (i - k) = 7 * k - 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hb : f2km1 k (i - (2 * k - 1)) = (i - (2 * k - 1)) - 4 * k + 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hi : f2km1 k i = i - 4 * k + 1 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfa : f2km1 k (i - (7 * k - 2)) = (i - (7 * k - 2)) - k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfb : f2km1 k (i - ((i - (2 * k - 1)) - 4 * k + 2)) = 4 * k - 1 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    simp only [ha, hb, hi, hfa, hfb]; omega
  · have ha : f2km1 k (i - k) = 10 * k - 5 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hb : f2km1 k (i - (2 * k - 1)) = 7 * k - 3 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hi : f2km1 k i = 3 * k + 1 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfa : f2km1 k (i - (10 * k - 5)) = (i - (10 * k - 5)) := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfb : f2km1 k (i - (7 * k - 3)) = 2 * k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    simp only [ha, hb, hi, hfa, hfb]; omega
  · have ha : f2km1 k (i - k) = 3 * k + 1 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hb : f2km1 k (i - (2 * k - 1)) = k + 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hi : f2km1 k i = 13 * k - 6 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfa : f2km1 k (i - (3 * k + 1)) = (i - (3 * k + 1)) - 2 * k := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    have hfb : f2km1 k (i - (k + 2)) = 7 * k - 2 := by
      unfold f2km1; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    simp only [ha, hb, hi, hfa, hfb]; omega

private theorem f2km1_rec_step (k i : Nat) (hk : 5 ≤ k) (hlo : 2 * k ≤ i) (hhi : i ≤ 11 * k - 3) :
    f2km1 k i = f2km1 k (i - f2km1 k (i - k)) + f2km1 k (i - f2km1 k (i - (2 * k - 1))) ∧
    1 ≤ f2km1 k (i - k) ∧ f2km1 k (i - k) < i ∧
    1 ≤ f2km1 k (i - (2 * k - 1)) ∧ f2km1 k (i - (2 * k - 1)) < i := by
  by_cases h1 : i ≤ 6 * k - 1
  · exact f2km1_rec_step_1 k i hk hlo h1
  · by_cases h2 : i ≤ 9 * k
    · exact f2km1_rec_step_2 k i hk (by omega) h2
    · exact f2km1_rec_step_3 k i hk (by omega) hhi

private theorem not_immortal_two_mul_sub_one_ge5 (k : Nat) (hk : 5 ≤ k) :
    ¬ Immortal (2 * k - 1) k := by
  rintro ⟨f, hinit, hrec⟩
  have hval : ∀ i, 1 ≤ i → i ≤ 11 * k - 3 → f i = f2km1 k i := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi1 hi2
      by_cases hin : i ≤ 2 * k - 1
      · rw [hinit i hi1 hin]
        unfold f2km1
        rw [if_pos hin]
      · have hgt : 2 * k - 1 < i := by omega
        have hstep := hrec i hgt
        have hfk : f (i - k) = f2km1 k (i - k) := ih (i - k) (by omega) (by omega) (by omega)
        have hfn : f (i - (2 * k - 1)) = f2km1 k (i - (2 * k - 1)) :=
          ih (i - (2 * k - 1)) (by omega) (by omega) (by omega)
        have hmain := f2km1_rec_step k i hk (by omega) hi2
        have h1 : f (i - f (i - k)) = f2km1 k (i - f2km1 k (i - k)) := by
          rw [hfk]
          exact ih (i - f2km1 k (i - k)) (by omega) (by omega) (by omega)
        have h2 : f (i - f (i - (2 * k - 1))) = f2km1 k (i - f2km1 k (i - (2 * k - 1))) := by
          rw [hfn]
          exact ih (i - f2km1 k (i - (2 * k - 1))) (by omega) (by omega) (by omega)
        rw [hstep.2.2.2.2, h1, h2, ← hmain.1]
  have hdeath := (hrec (12 * k - 3) (by omega)).2.1
  have hsub : 12 * k - 3 - k = 11 * k - 3 := by omega
  rw [hsub, hval (11 * k - 3) (by omega) (by omega)] at hdeath
  unfold f2km1 at hdeath
  repeat (first | rw [if_pos (by omega)] at hdeath | rw [if_neg (by omega)] at hdeath)
  omega

private theorem not_immortal_two_mul_sub_one (k : Nat) (hk : 2 ≤ k) :
    ¬ Immortal (2 * k - 1) k := by
  by_cases h2 : k = 2
  · subst h2; exact not_immortal_3_2
  · by_cases h3 : k = 3
    · subst h3; exact not_immortal_5_3
    · by_cases h4 : k = 4
      · subst h4; exact not_immortal_7_4
      · exact not_immortal_two_mul_sub_one_ge5 k (by omega)

/-- Every base sequence `(n, 1)` with `n ≥ 5` is mortal. -/
def H1 : Prop := ∀ n : Nat, 5 ≤ n → ¬ Immortal n 1

/-- Every coprime pair `(n, k)` with `k ≥ 2` and `k < n < 2 * k - 1` is mortal. -/
def H2 : Prop := ∀ n k : Nat, 2 ≤ k → k < n → n + 1 < 2 * k → n.Coprime k → ¬ Immortal n k

/-- Every coprime pair `(n, k)` with `k ≥ 2` and `2 * k < n < 4 * k` is mortal. -/
def H3 : Prop := ∀ n k : Nat, 2 ≤ k → 2 * k < n → n < 4 * k → n.Coprime k → ¬ Immortal n k

/-- Every coprime pair `(n, k)` with `k ≥ 2` and `4 * k < n` is mortal. -/
def H4 : Prop := ∀ n k : Nat, 2 ≤ k → 4 * k < n → n.Coprime k → ¬ Immortal n k

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a240825_R1.H2 := by
  intro h1 h2 h3 h4 n k hk hkn hcop himm
  by_cases hk1 : k = 1
  · subst hk1
    by_cases hn1 : n = 1
    · subst hn1; exact False.elim (not_immortal_1_1 himm)
    · by_cases hn2 : n = 2
      · subst hn2; exact Or.inl rfl
      · by_cases hn3 : n = 3
        · subst hn3; exact False.elim (not_immortal_3_1 himm)
        · by_cases hn4 : n = 4
          · subst hn4; exact Or.inr rfl
          · exact False.elim (h1 n (by omega) himm)
  · have hk2 : 2 ≤ k := by omega
    by_cases hnk : n = k
    · subst hnk
      have hgcd : n = 1 := by
        have h1' : n.gcd n = 1 := hcop
        rw [Nat.gcd_self] at h1'
        exact h1'
      omega
    · by_cases h2k : n = 2 * k
      · exact Or.inl h2k
      · by_cases h4k : n = 4 * k
        · exact Or.inr h4k
        · by_cases h2km1 : n = 2 * k - 1
          · subst h2km1
            exact False.elim (not_immortal_two_mul_sub_one k hk2 himm)
          · by_cases hlt2 : n + 1 < 2 * k
            · exact False.elim (h2 n k hk2 (by omega) hlt2 hcop himm)
            · by_cases hlt4 : n < 4 * k
              · exact False.elim (h3 n k hk2 (by omega) hlt4 hcop himm)
              · exact False.elim (h4 n k hk2 (by omega) hcop himm)

end OMA.R_oeis_a240825_R1_H2_R1
