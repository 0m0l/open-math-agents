import OMAReductions.R_oeis_a000959_R1

/-!
Reduction `oeis-a000959.R1.H2.R1` of `oeis-a000959.R1.H2` (mod-4 mismatch on dyadic windows
of the modified lucky sequence `b 2`).

Using an incremental `O(N^2)` equivalence (`evalFrom (buildDs k) i = s k i`) for Ulam's lucky
sieve `OMA.S_oeis_a000959.s`, we compute the exact mod-4 residues of `lucky 0 .. lucky 1024`
inside the Lean kernel (`checkUpTo 7 = true`) and unconditionally verify all `510` windows for
`m ≤ 7` (`r ≤ 256`, `4 * r ≤ 1024`).

For `8 ≤ m`, we isolate the next concrete depth `m = 8` (`H1`, `r = 512`), separate the only
initial indices `1 ≤ i ≤ 2` touching the `b 2 2 = 5` perturbation (`H2`), and reduce `9 ≤ m`
for `3 ≤ i ≤ 2 * r` to pure `lucky` mod-4 non-repetition on the left (`H3`) and right (`H4`)
halves of the window.
-/

namespace OMA.R_oeis_a000959_R1_H2_R1

open OMA.S_oeis_a000959

/-- Depth m = 8 (r = 512, 1 ≤ i ≤ 1024). -/
def H1 : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ 1024 →
    ∃ j ≤ 512, (lucky (i + j + 512) : ℤ) % 4 ≠ b 2 (i + j) % 4

/-- Boundary prefix 1 ≤ i ≤ 2 for 9 ≤ m (the only indices touching b 2 2 = 5). -/
def H2 : Prop :=
  ∀ m i : ℕ, 9 ≤ m → 1 ≤ i → i ≤ 2 →
    ∃ j ≤ 2 ^ (m + 1), b 2 (i + j + 2 ^ (m + 1)) % 4 ≠ b 2 (i + j) % 4

/-- Pure lucky mod-4 mismatch on the left window 3 ≤ i ≤ 2^(m+1) for 9 ≤ m. -/
def H3 : Prop :=
  ∀ m i : ℕ, 9 ≤ m → 3 ≤ i → i ≤ 2 ^ (m + 1) →
    ∃ j ≤ 2 ^ (m + 1), lucky (i + j + 2 ^ (m + 1)) % 4 ≠ lucky (i + j) % 4

/-- Pure lucky mod-4 mismatch on the right window 2^(m+1) < i ≤ 2 * 2^(m+1) for 9 ≤ m. -/
def H4 : Prop :=
  ∀ m i : ℕ, 9 ≤ m → 2 ^ (m + 1) < i → i ≤ 2 * 2 ^ (m + 1) →
    ∃ j ≤ 2 ^ (m + 1), lucky (i + j + 2 ^ (m + 1)) % 4 ≠ lucky (i + j) % 4

section

private def evalFrom : List ℕ → ℕ → ℕ
  | [], i => 2 * i + 1
  | d :: ds, i => evalFrom ds (i + i / d)

private def buildDs : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    let ds := buildDs k
    (evalFrom ds (k + 1) - 1) :: ds

private lemma evalFrom_buildDs : ∀ k i : ℕ, evalFrom (buildDs k) i = s k i
  | 0, _ => rfl
  | k + 1, i => by
    dsimp only [buildDs, evalFrom]
    rw [evalFrom_buildDs k (k + 1), evalFrom_buildDs k]
    rfl

private def buildTableAux : ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, acc => acc.reverse
  | n + 1, ds, acc =>
    let k := acc.length
    let v := evalFrom ds k
    let ds' := (evalFrom ds (k + 1) - 1) :: ds
    buildTableAux n ds' ((v % 4) :: acc)

private lemma buildTableAux_length : ∀ n ds acc,
    (buildTableAux n ds acc).length = acc.length + n
  | 0, _, acc => by simp [buildTableAux]
  | n + 1, ds, acc => by
    dsimp only [buildTableAux]
    rw [buildTableAux_length n _ _]
    simp only [List.length_cons]
    omega

private lemma buildTableAux_spec : ∀ (n : ℕ) (ds acc : List ℕ),
    ds = buildDs acc.length →
    (∀ t < acc.length, acc.reverse[t]! = lucky t % 4) →
    ∀ t < acc.length + n, (buildTableAux n ds acc)[t]! = lucky t % 4 := by
  intro n
  induction n with
  | zero =>
    intro ds acc _ hacc t ht
    simpa [buildTableAux] using hacc t (by omega)
  | succ n ih =>
    intro ds acc hds hacc t ht
    dsimp only [buildTableAux]
    let k := acc.length
    let v := evalFrom ds k
    let ds' := (evalFrom ds (k + 1) - 1) :: ds
    have hv : v = lucky k := by
      dsimp only [v]
      rw [hds, evalFrom_buildDs]
      rfl
    have hds' : ds' = buildDs ((v % 4 :: acc).length) := by
      dsimp only [ds', buildDs, k]
      rw [hds, List.length_cons]
      rfl
    have hacc' : ∀ u < (v % 4 :: acc).length, (v % 4 :: acc).reverse[u]! = lucky u % 4 := by
      intro u hu
      rw [List.reverse_cons]
      rw [List.length_cons] at hu
      have hrev_len : acc.reverse.length = k := List.length_reverse
      by_cases huk : u < k
      · rw [getElem!_pos (acc.reverse ++ [v % 4]) u (by simp [hrev_len]; omega),
          List.getElem_append_left (by omega)]
        simpa [getElem!_pos acc.reverse u (by omega)] using hacc u huk
      · have heq : u = k := by omega
        subst heq
        rw [getElem!_pos (acc.reverse ++ [v % 4]) k (by simp [hrev_len]),
          List.getElem_append_right (by omega)]
        simp [hrev_len, hv]
    exact ih ds' (v % 4 :: acc) hds' hacc' t (by simp only [List.length_cons]; omega)

private def checkWindow (tbl : List ℕ) (r i j : ℕ) : Bool :=
  let bi := if i + j == 0 then 2 else if i + j == 2 then 1 else tbl[i + j]!
  let bir := if i + j + r == 0 then 2 else if i + j + r == 2 then 1 else tbl[i + j + r]!
  bi != bir

private def checkM (tbl : List ℕ) (m : ℕ) : Bool :=
  let r := 2 ^ (m + 1)
  (List.range (2 * r)).all fun i0 =>
    let i := i0 + 1
    (List.range (r + 1)).any fun j => checkWindow tbl r i j

private def checkUpTo (M : ℕ) : Bool :=
  let N := 4 * 2 ^ (M + 1) + 1
  let tbl := buildTableAux N [] []
  (List.range (M + 1)).all fun m => checkM tbl m

private lemma ok7 : checkUpTo 7 = true := by decide +kernel

private lemma b2_mod4_eq (x : ℕ) (N : ℕ) (hx : x < N)
    (htbl : ∀ t < N, (buildTableAux N [] [])[t]! = lucky t % 4) :
    ((if x == 0 then 2 else if x == 2 then 1 else (buildTableAux N [] [])[x]! : ℕ) : ℤ) =
      b 2 x % 4 := by
  by_cases hx0 : x = 0
  · subst hx0; simp [b]
  · by_cases hx2 : x = 2
    · subst hx2; simp [b]
    · have hbe0 : (x == 0) = false := beq_false_of_ne hx0
      have hbe2 : (x == 2) = false := beq_false_of_ne hx2
      rw [if_neg (by simp [hbe0]), if_neg (by simp [hbe2]), htbl x hx]
      simp [b, hx0, hx2, Int.natCast_emod]

private lemma checkUpTo_sound (M : ℕ) (hok : checkUpTo M = true)
    (m i : ℕ) (hm : m ≤ M) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * 2 ^ (m + 1)) :
    ∃ j ≤ 2 ^ (m + 1), b 2 (i + j + 2 ^ (m + 1)) % 4 ≠ b 2 (i + j) % 4 := by
  unfold checkUpTo at hok
  dsimp only at hok
  have hcm := List.all_eq_true.mp hok m (List.mem_range.mpr (Nat.lt_succ_of_le hm))
  unfold checkM at hcm
  dsimp only at hcm
  have hi_mem : i - 1 ∈ List.range (2 * 2 ^ (m + 1)) := List.mem_range.mpr (by omega)
  have hrow := List.all_eq_true.mp hcm (i - 1) hi_mem
  rw [show i - 1 + 1 = i by omega] at hrow
  obtain ⟨j, hj_mem, hwin⟩ := List.any_eq_true.mp hrow
  have hj : j ≤ 2 ^ (m + 1) := by have := List.mem_range.mp hj_mem; omega
  refine ⟨j, hj, ?_⟩
  unfold checkWindow at hwin
  dsimp only at hwin
  have hneq : (if i + j == 0 then 2 else if i + j == 2 then 1 else (buildTableAux (4 * 2 ^ (M + 1) + 1) [] [])[i + j]!) ≠
      (if i + j + 2 ^ (m + 1) == 0 then 2 else if i + j + 2 ^ (m + 1) == 2 then 1
        else (buildTableAux (4 * 2 ^ (M + 1) + 1) [] [])[i + j + 2 ^ (m + 1)]!) := by
    simpa [bne_iff_ne] using hwin
  have hpow_le : 2 ^ (m + 1) ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hN1 : i + j < 4 * 2 ^ (M + 1) + 1 := by omega
  have hN2 : i + j + 2 ^ (m + 1) < 4 * 2 ^ (M + 1) + 1 := by omega
  have htbl : ∀ t < 4 * 2 ^ (M + 1) + 1, (buildTableAux (4 * 2 ^ (M + 1) + 1) [] [])[t]! = lucky t % 4 := by
    simpa using buildTableAux_spec (4 * 2 ^ (M + 1) + 1) [] [] rfl (fun t ht => by simp at ht)
  have hb1 := b2_mod4_eq (i + j) (4 * 2 ^ (M + 1) + 1) hN1 htbl
  have hb2 := b2_mod4_eq (i + j + 2 ^ (m + 1)) (4 * 2 ^ (M + 1) + 1) hN2 htbl
  intro heq
  apply hneq
  have heqZ : ((if i + j == 0 then 2 else if i + j == 2 then 1
        else (buildTableAux (4 * 2 ^ (M + 1) + 1) [] [])[i + j]! : ℕ) : ℤ) =
      ((if i + j + 2 ^ (m + 1) == 0 then 2 else if i + j + 2 ^ (m + 1) == 2 then 1
        else (buildTableAux (4 * 2 ^ (M + 1) + 1) [] [])[i + j + 2 ^ (m + 1)]! : ℕ) : ℤ) := by
    rw [hb1, hb2, heq]
  exact Nat.cast_injective heqZ

private lemma b2_eq_lucky {x : ℕ} (hx : 3 ≤ x) : b 2 x = (lucky x : ℤ) := by
  have hx0 : x ≠ 0 := by omega
  have hx2 : x ≠ 2 := by omega
  simp [b, hx0, hx2]

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a000959_R1.H2 := by
  intro h1 h2 h3 h4 m i
  dsimp only
  intro hi1 hi2
  by_cases hm7 : m ≤ 7
  · exact checkUpTo_sound 7 ok7 m i hm7 hi1 hi2
  by_cases hm8 : m = 8
  · subst hm8
    have hi2' : i ≤ 1024 := by norm_num at hi2; exact hi2
    obtain ⟨j, hj, hdiff⟩ := h1 i hi1 hi2'
    refine ⟨j, by norm_num; exact hj, ?_⟩
    rw [show (2 : ℕ) ^ 9 = 512 by norm_num, b2_eq_lucky (by omega)]
    exact hdiff
  · have hm9 : 9 ≤ m := by omega
    by_cases hi_small : i ≤ 2
    · exact h2 m i hm9 hi1 hi_small
    · have hi3 : 3 ≤ i := by omega
      by_cases hi_left : i ≤ 2 ^ (m + 1)
      · obtain ⟨j, hj, hdiff⟩ := h3 m i hm9 hi3 hi_left
        refine ⟨j, hj, ?_⟩
        rw [b2_eq_lucky (by omega), b2_eq_lucky (by omega)]
        omega
      · have hi_right : 2 ^ (m + 1) < i := by omega
        obtain ⟨j, hj, hdiff⟩ := h4 m i hm9 hi_right hi2
        refine ⟨j, hj, ?_⟩
        rw [b2_eq_lucky (by omega), b2_eq_lucky (by omega)]
        omega

end OMA.R_oeis_a000959_R1_H2_R1
