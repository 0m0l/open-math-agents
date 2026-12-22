import OMAReductions.R_oeis_a246055_R1
import Mathlib

/-!
# Reduction 1 of `oeis-a246055.R1.H2` (Shultz-Shiflett Mean-Median Map on `(1/3, 1/2)`)

`OMA.R_oeis_a246055_R1.H2` asks for eventual constancy of `median (terms x k)` for every
real `x` in the upper phase interval `(1/3, 1/2)`.

At `k = 1`, `3x - 1 ∈ (0, x)` so `terms x 2 = [0, 3x - 1, x, 1, 6x - 5/2]`, whose first
interior order-collision crossing occurs at `x = 5/12` (`6x - 5/2 = 0`), followed at
`k = 3` by the next crossing at `x = 7/16`.

We build a kernel-verified symbolic affine-chamber termination engine over scaled integer
affine forms `(a, b) ↦ (a * x + b) / 64`:
1. Exact median characterization from unsorted odd and even partitions (`median_eq_of_odd_split`,
   `median_eq_of_even_split`) and the bracket fixed-point stability theorem
   (`stable_from_bracket`).
2. Soundness of endpoint-certified affine ordering (`evalAff_le_of_leOn`), incremental
   symbolic evolution (`runAff_sound`), and terminal bracket certification
   (`chamber_terminates`).
3. Unconditional termination proofs across six maximal exact affine chambers inside `(1/3, 1/2)`:
   - `(1/3, 80/237]` (`N = 59`, limit `-(225/2) x + 75/2`, covering the `1/3` corner with
     value `0` at `1/3`),
   - `[351/844, 5/12]` (`N = 47`, limit `219 x - 365/4`) and
     `[5/12, 369/884]` (`N = 47`, limit `-213 x + 355/4`, covering the `k = 2` crossing
     `x = 5/12` with common value `0`),
   - `[1679/3844, 7/16]` (`N = 57`, limit `494 x - 1729/8`) and
     `[7/16, 1751/3996]` (`N = 57`, limit `-486 x + 1701/8`, covering the `k = 3` crossing
     `x = 7/16` with common value `0`),
   - `[325/666, 1/2)` (`N = 69`, limit `(333/8) x - 325/16`, covering the `1/2` corner with
     value `1/2` at `1/2`).

This excises both boundary singularities (`1/3` and `1/2`) and both early symbolic
order-collision singularities (`5/12` and `7/16`), reducing `OMA.R_oeis_a246055_R1.H2` to
the three remaining open interior subintervals:
- `H1`: `(80/237, 351/844)`,
- `H2`: `(369/884, 1679/3844)`,
- `H3`: `(1751/3996, 325/666)`.
-/

namespace OMA.R_oeis_a246055_R1_H2_R1

/-- Termination of the mean-median map on the first open interior subinterval `(80/237, 351/844)`. -/
def H1 : Prop :=
  ∀ x : ℝ, 80 / 237 < x → x < 351 / 844 →
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms x k) =
        OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms x N)

/-- Termination of the mean-median map on the second open interior subinterval `(369/884, 1679/3844)`. -/
def H2 : Prop :=
  ∀ x : ℝ, 369 / 884 < x → x < 1679 / 3844 →
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms x k) =
        OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms x N)

/-- Termination of the mean-median map on the third open interior subinterval `(1751/3996, 325/666)`. -/
def H3 : Prop :=
  ∀ x : ℝ, 1751 / 3996 < x → x < 325 / 666 →
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms x k) =
        OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms x N)

section

/-! ### Part 1: Median Partition Lemmas and Fixed-Point Bracket Stability -/

private lemma eq_of_perm_pairwise_le {l₁ l₂ : List ℝ} (hp : l₁.Perm l₂)
    (h₁ : l₁.Pairwise (· ≤ ·)) (h₂ : l₂.Pairwise (· ≤ ·)) : l₁ = l₂ :=
  hp.eq_of_pairwise (fun _ _ _ _ h12 h21 => le_antisymm h12 h21) h₁ h₂

private lemma getD_middle_replicate (A B : List ℝ) (c : ℕ) (m : ℝ) (i : ℕ)
    (hi1 : A.length ≤ i) (hi2 : i < A.length + c) :
    (A ++ List.replicate c m ++ B).getD i 0 = m := by
  have h1 : i < (A ++ List.replicate c m).length := by
    simp only [List.length_append, List.length_replicate]; omega
  have h2 : i < (A ++ List.replicate c m ++ B).length := by
    simp only [List.length_append, List.length_replicate]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some,
    List.getElem_append_left h1, List.getElem_append_right hi1, List.getElem_replicate]

private lemma median_eq_of_bracket (l A B : List ℝ) (c : ℕ) (m : ℝ)
    (hperm : l.Perm (A ++ List.replicate c m ++ B))
    (hA_sort : A.Pairwise (· ≤ ·)) (hB_sort : B.Pairwise (· ≤ ·))
    (hA_le : ∀ u ∈ A, u ≤ m) (hB_ge : ∀ v ∈ B, m ≤ v)
    (hAB1 : A.length < B.length + c) (hAB2 : B.length < A.length + c) :
    OMA.S_oeis_a246055.median l = m := by
  have hsort : l.insertionSort (· ≤ ·) = A ++ List.replicate c m ++ B := by
    apply eq_of_perm_pairwise_le
    · exact (List.perm_insertionSort (· ≤ ·) l).trans hperm
    · exact List.pairwise_insertionSort (· ≤ ·) l
    · rw [List.pairwise_append, List.pairwise_append]
      refine ⟨⟨hA_sort, List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩, hB_sort, ?_⟩
      · intro u hu v hv
        rw [(List.mem_replicate.mp hv).2]
        exact hA_le u hu
      · intro u hu v hv
        simp only [List.mem_append, List.mem_replicate] at hu
        rcases hu with huA | ⟨_, rfl⟩
        · exact (hA_le u huA).trans (hB_ge v hv)
        · exact hB_ge v hv
  unfold OMA.S_oeis_a246055.median
  dsimp only
  rw [hsort]
  have hlen : l.length = A.length + c + B.length := by
    rw [hperm.length_eq, List.length_append, List.length_append, List.length_replicate]
  split_ifs with hodd
  · rw [getD_middle_replicate A B c m (l.length / 2) (by omega) (by omega)]
  · rw [getD_middle_replicate A B c m (l.length / 2 - 1) (by omega) (by omega),
      getD_middle_replicate A B c m (l.length / 2) (by omega) (by omega)]
    ring

private lemma median_eq_of_odd_split (l L R : List ℝ) (m : ℝ)
    (hperm : l.Perm (L ++ [m] ++ R)) (hlen : L.length = R.length)
    (hL : ∀ u ∈ L, u ≤ m) (hR : ∀ v ∈ R, m ≤ v) :
    OMA.S_oeis_a246055.median l = m := by
  let A := L.insertionSort (· ≤ ·)
  let B := R.insertionSort (· ≤ ·)
  have hAL : A.Perm L := List.perm_insertionSort (· ≤ ·) L
  have hBR : B.Perm R := List.perm_insertionSort (· ≤ ·) R
  refine median_eq_of_bracket l A B 1 m ?_
    (List.pairwise_insertionSort (· ≤ ·) L)
    (List.pairwise_insertionSort (· ≤ ·) R)
    (fun u hu => hL u (hAL.subset hu))
    (fun v hv => hR v (hBR.subset hv))
    (by rw [hAL.length_eq, hBR.length_eq]; omega)
    (by rw [hAL.length_eq, hBR.length_eq]; omega)
  exact hperm.trans ((hAL.symm.append (List.Perm.refl [m])).append hBR.symm)

private lemma median_eq_of_even_split (l L R : List ℝ) (m₁ m₂ : ℝ)
    (hperm : l.Perm (L ++ [m₁, m₂] ++ R)) (hlen : L.length = R.length)
    (hm : m₁ ≤ m₂) (hL : ∀ u ∈ L, u ≤ m₁) (hR : ∀ v ∈ R, m₂ ≤ v) :
    OMA.S_oeis_a246055.median l = (m₁ + m₂) / 2 := by
  let A := L.insertionSort (· ≤ ·)
  let B := R.insertionSort (· ≤ ·)
  have hAL : A.Perm L := List.perm_insertionSort (· ≤ ·) L
  have hBR : B.Perm R := List.perm_insertionSort (· ≤ ·) R
  have hperm' : l.Perm (A ++ [m₁, m₂] ++ B) :=
    hperm.trans ((hAL.symm.append (List.Perm.refl [m₁, m₂])).append hBR.symm)
  have hA_le : ∀ u ∈ A, u ≤ m₁ := fun u hu => hL u (hAL.subset hu)
  have hB_ge : ∀ v ∈ B, m₂ ≤ v := fun v hv => hR v (hBR.subset hv)
  have hsort : l.insertionSort (· ≤ ·) = A ++ [m₁, m₂] ++ B := by
    apply eq_of_perm_pairwise_le
    · exact (List.perm_insertionSort (· ≤ ·) l).trans hperm'
    · exact List.pairwise_insertionSort (· ≤ ·) l
    · rw [List.pairwise_append, List.pairwise_append]
      refine ⟨⟨List.pairwise_insertionSort (· ≤ ·) L, ?_, ?_⟩,
        List.pairwise_insertionSort (· ≤ ·) R, ?_⟩
      · simp [hm]
      · intro u hu v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact hA_le u hu
        · exact (hA_le u hu).trans hm
      · intro u hu v hv
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with huA | rfl | rfl
        · exact ((hA_le u huA).trans hm).trans (hB_ge v hv)
        · exact hm.trans (hB_ge v hv)
        · exact hB_ge v hv
  have hAB : A.length = B.length := by rw [hAL.length_eq, hBR.length_eq, hlen]
  have hlen_l : l.length = A.length + 2 + B.length := by
    rw [hperm'.length_eq, List.length_append, List.length_append]
    rfl
  have hnotodd : ¬ l.length % 2 = 1 := by omega
  have hi1 : l.length / 2 - 1 = A.length := by omega
  have hi2 : l.length / 2 = A.length + 1 := by omega
  have hget1 : (A ++ [m₁, m₂] ++ B).getD A.length 0 = m₁ := by
    have hlt1 : A.length < (A ++ [m₁, m₂]).length := by simp
    have hlt2 : A.length < (A ++ [m₁, m₂] ++ B).length := by simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some,
      List.getElem_append_left hlt1, List.getElem_append_right le_rfl]
    simp
  have hget2 : (A ++ [m₁, m₂] ++ B).getD (A.length + 1) 0 = m₂ := by
    have hlt1 : A.length + 1 < (A ++ [m₁, m₂]).length := by simp
    have hlt2 : A.length + 1 < (A ++ [m₁, m₂] ++ B).length := by simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some,
      List.getElem_append_left hlt1, List.getElem_append_right (by omega)]
    simp
  unfold OMA.S_oeis_a246055.median
  dsimp only
  rw [if_neg hnotodd, hsort, hi1, hi2, hget1, hget2]

private lemma stable_from_bracket (x m : ℝ) (N : ℕ) (A B : List ℝ) (c : ℕ)
    (hperm : (OMA.S_oeis_a246055.terms x N).Perm (A ++ List.replicate c m ++ B))
    (hsum : (OMA.S_oeis_a246055.terms x N).sum = ((OMA.S_oeis_a246055.terms x N).length : ℝ) * m)
    (hA_sort : A.Pairwise (· ≤ ·)) (hB_sort : B.Pairwise (· ≤ ·))
    (hA_le : ∀ u ∈ A, u ≤ m) (hB_ge : ∀ v ∈ B, m ≤ v)
    (hAB1 : A.length < B.length + c) (hAB2 : B.length < A.length + c) :
    ∀ d : ℕ,
      (OMA.S_oeis_a246055.terms x (N + d)).Perm (A ++ List.replicate (c + d) m ++ B) ∧
      (OMA.S_oeis_a246055.terms x (N + d)).sum =
        ((OMA.S_oeis_a246055.terms x (N + d)).length : ℝ) * m ∧
      OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms x (N + d)) = m := by
  intro d
  induction d with
  | zero =>
    refine ⟨by simpa using hperm, by simpa using hsum, ?_⟩
    simpa using median_eq_of_bracket _ A B c m hperm hA_sort hB_sort hA_le hB_ge hAB1 hAB2
  | succ d ih =>
    rcases ih with ⟨hp, hs, hm⟩
    have hnxt : OMA.S_oeis_a246055.next (OMA.S_oeis_a246055.terms x (N + d)) = m := by
      unfold OMA.S_oeis_a246055.next
      rw [hm, hs]
      ring
    have hstep : OMA.S_oeis_a246055.terms x (N + (d + 1)) =
        OMA.S_oeis_a246055.terms x (N + d) ++ [m] := by
      have hidx : N + (d + 1) = (N + d) + 1 := by omega
      rw [hidx, OMA.S_oeis_a246055.terms, hnxt]
    have hp' : (OMA.S_oeis_a246055.terms x (N + (d + 1))).Perm
        (A ++ List.replicate (c + (d + 1)) m ++ B) := by
      rw [hstep]
      have h1 : (OMA.S_oeis_a246055.terms x (N + d) ++ [m]).Perm
          ((A ++ List.replicate (c + d) m ++ B) ++ [m]) := hp.append (List.Perm.refl _)
      have h2 : ((A ++ List.replicate (c + d) m ++ B) ++ [m]).Perm
          (A ++ List.replicate (c + (d + 1)) m ++ B) := by
        simp only [List.append_assoc]
        refine List.Perm.append_left A ?_
        have hrep : List.replicate (c + (d + 1)) m = List.replicate (c + d) m ++ [m] := by
          have : c + (d + 1) = (c + d) + 1 := by omega
          rw [this, List.replicate_succ']
        rw [hrep, List.append_assoc]
        refine List.Perm.append_left (List.replicate (c + d) m) ?_
        exact List.perm_append_comm
      exact h1.trans h2
    have hs' : (OMA.S_oeis_a246055.terms x (N + (d + 1))).sum =
        ((OMA.S_oeis_a246055.terms x (N + (d + 1))).length : ℝ) * m := by
      rw [hstep, List.sum_append, List.sum_singleton, List.length_append, List.length_singleton, hs]
      push_cast
      ring
    have hm' : OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms x (N + (d + 1))) = m :=
      median_eq_of_bracket _ A B (c + (d + 1)) m hp' hA_sort hB_sort hA_le hB_ge
        (by omega) (by omega)
    exact ⟨hp', hs', hm'⟩

/-! ### Part 2: Scaled-Integer Symbolic Affine-Chamber Engine (`scale = 64`) -/

private noncomputable def evalAff (x : ℝ) (f : ℤ × ℤ) : ℝ :=
  ((f.1 : ℝ) * x + (f.2 : ℝ)) / 64

private def leAt (p q : ℤ) (f g : ℤ × ℤ) : Bool :=
  decide (f.1 * p + f.2 * q ≤ g.1 * p + g.2 * q)

private def leOn (p₁ q₁ p₂ q₂ : ℤ) (f g : ℤ × ℤ) : Bool :=
  leAt p₁ q₁ f g && leAt p₂ q₂ f g

private def cmpMid (p₁ q₁ p₂ q₂ : ℤ) (f g : ℤ × ℤ) : Bool :=
  leAt (p₁ * q₂ + p₂ * q₁) (2 * q₁ * q₂) f g

private def insAff (p₁ q₁ p₂ q₂ : ℤ) (a : ℤ × ℤ) : List (ℤ × ℤ) → List (ℤ × ℤ)
  | [] => [a]
  | b :: bs => if cmpMid p₁ q₁ p₂ q₂ a b then a :: b :: bs else b :: insAff p₁ q₁ p₂ q₂ a bs

private def splitAtAux : ℕ → List (ℤ × ℤ) → List (ℤ × ℤ) × List (ℤ × ℤ)
  | 0, l => ([], l)
  | _ + 1, [] => ([], [])
  | n + 1, a :: l =>
    let p := splitAtAux n l
    (a :: p.1, p.2)

private def stepAff (p₁ q₁ p₂ q₂ : ℤ) (st : List (ℤ × ℤ) × (ℤ × ℤ)) :
    Option (List (ℤ × ℤ) × (ℤ × ℤ)) :=
  let S := st.1
  let tot := st.2
  let n := S.length
  let h := n / 2
  if n % 2 == 1 then
    match splitAtAux h S with
    | (left, m :: right) =>
      if left.all (leOn p₁ q₁ p₂ q₂ · m) && right.all (leOn p₁ q₁ p₂ q₂ m ·) then
        let nxt : ℤ × ℤ := (((n : ℤ) + 1) * m.1 - tot.1, ((n : ℤ) + 1) * m.2 - tot.2)
        some (insAff p₁ q₁ p₂ q₂ nxt S, (tot.1 + nxt.1, tot.2 + nxt.2))
      else none
    | _ => none
  else if h == 0 then none
  else
    match splitAtAux (h - 1) S with
    | (left, m₁ :: m₂ :: right) =>
      if leOn p₁ q₁ p₂ q₂ m₁ m₂ &&
         left.all (leOn p₁ q₁ p₂ q₂ · m₁) &&
         right.all (leOn p₁ q₁ p₂ q₂ m₂ ·) &&
         ((m₁.1 + m₂.1) % 2 == 0) &&
         ((m₁.2 + m₂.2) % 2 == 0) then
        let m : ℤ × ℤ := ((m₁.1 + m₂.1) / 2, (m₁.2 + m₂.2) / 2)
        let nxt : ℤ × ℤ := (((n : ℤ) + 1) * m.1 - tot.1, ((n : ℤ) + 1) * m.2 - tot.2)
        some (insAff p₁ q₁ p₂ q₂ nxt S, (tot.1 + nxt.1, tot.2 + nxt.2))
      else none
    | _ => none

private def runAff (p₁ q₁ p₂ q₂ : ℤ) :
    ℕ → List (ℤ × ℤ) × (ℤ × ℤ) → Option (List (ℤ × ℤ) × (ℤ × ℤ))
  | 0, st => some st
  | k + 1, st =>
    match runAff p₁ q₁ p₂ q₂ k st with
    | none => none
    | some st' => stepAff p₁ q₁ p₂ q₂ st'

private def splitBracket (p₁ q₁ p₂ q₂ : ℤ) (m : ℤ × ℤ) :
    List (ℤ × ℤ) → List (ℤ × ℤ) × ℕ × List (ℤ × ℤ)
  | [] => ([], 0, [])
  | f :: fs =>
    let r := splitBracket p₁ q₁ p₂ q₂ m fs
    if f == m then (r.1, r.2.1 + 1, r.2.2)
    else if leOn p₁ q₁ p₂ q₂ f m then (f :: r.1, r.2.1, r.2.2)
    else (r.1, r.2.1, f :: r.2.2)

private def verifyChamber (p₁ q₁ p₂ q₂ : ℤ) (N : ℕ) : Bool :=
  match runAff p₁ q₁ p₂ q₂ N ([(0, 0), (64, 0), (0, 64)], (64, 64)) with
  | none => false
  | some (S, tot) =>
    let n := S.length
    let m := S.getD (n / 2) (0, 0)
    if tot == ((n : ℤ) * m.1, (n : ℤ) * m.2) then
      let r := splitBracket p₁ q₁ p₂ q₂ m S
      r.2.2.all (leOn p₁ q₁ p₂ q₂ m ·) &&
      decide (r.1.length < r.2.2.length + r.2.1) &&
      decide (r.2.2.length < r.1.length + r.2.1)
    else false

/-! ### Part 3: Soundness of the Symbolic Affine-Chamber Verifier -/

private lemma evalAff_le_of_leOn {p₁ q₁ p₂ q₂ : ℤ} {x : ℝ} {f g : ℤ × ℤ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hx₁ : (p₁ : ℝ) / (q₁ : ℝ) ≤ x) (hx₂ : x ≤ (p₂ : ℝ) / (q₂ : ℝ))
    (hle : leOn p₁ q₁ p₂ q₂ f g = true) :
    evalAff x f ≤ evalAff x g := by
  simp only [leOn, leAt, Bool.and_eq_true, decide_eq_true_eq] at hle
  rcases hle with ⟨h1, h2⟩
  have hq₁r : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁
  have hq₂r : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq₂
  have h1r : (f.1 : ℝ) * (p₁ : ℝ) + (f.2 : ℝ) * (q₁ : ℝ) ≤
      (g.1 : ℝ) * (p₁ : ℝ) + (g.2 : ℝ) * (q₁ : ℝ) := by exact_mod_cast h1
  have h2r : (f.1 : ℝ) * (p₂ : ℝ) + (f.2 : ℝ) * (q₂ : ℝ) ≤
      (g.1 : ℝ) * (p₂ : ℝ) + (g.2 : ℝ) * (q₂ : ℝ) := by exact_mod_cast h2
  have hpx₁ : (p₁ : ℝ) ≤ x * (q₁ : ℝ) := (div_le_iff₀ hq₁r).mp hx₁
  have hpx₂ : x * (q₂ : ℝ) ≤ (p₂ : ℝ) := (le_div_iff₀ hq₂r).mp hx₂
  unfold evalAff
  rcases le_total (f.1 : ℝ) (g.1 : ℝ) with hfg | hgf
  · have hmul : ((g.1 : ℝ) - (f.1 : ℝ)) * (p₁ : ℝ) ≤ ((g.1 : ℝ) - (f.1 : ℝ)) * (x * (q₁ : ℝ)) :=
      mul_le_mul_of_nonneg_left hpx₁ (sub_nonneg.mpr hfg)
    have hnum : ((f.1 : ℝ) * x + (f.2 : ℝ)) * (q₁ : ℝ) ≤
        ((g.1 : ℝ) * x + (g.2 : ℝ)) * (q₁ : ℝ) := by linarith
    have hcore : (f.1 : ℝ) * x + (f.2 : ℝ) ≤ (g.1 : ℝ) * x + (g.2 : ℝ) :=
      le_of_mul_le_mul_right hnum hq₁r
    linarith
  · have hmul : ((f.1 : ℝ) - (g.1 : ℝ)) * (x * (q₂ : ℝ)) ≤ ((f.1 : ℝ) - (g.1 : ℝ)) * (p₂ : ℝ) :=
      mul_le_mul_of_nonneg_left hpx₂ (sub_nonneg.mpr hgf)
    have hnum : ((f.1 : ℝ) * x + (f.2 : ℝ)) * (q₂ : ℝ) ≤
        ((g.1 : ℝ) * x + (g.2 : ℝ)) * (q₂ : ℝ) := by linarith
    have hcore : (f.1 : ℝ) * x + (f.2 : ℝ) ≤ (g.1 : ℝ) * x + (g.2 : ℝ) :=
      le_of_mul_le_mul_right hnum hq₂r
    linarith

private lemma insAff_perm (p₁ q₁ p₂ q₂ : ℤ) (a : ℤ × ℤ) (l : List (ℤ × ℤ)) :
    (insAff p₁ q₁ p₂ q₂ a l).Perm (a :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons b bs ih =>
    unfold insAff
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons b ih).trans (List.Perm.swap a b bs)

private lemma splitAtAux_append (n : ℕ) (l : List (ℤ × ℤ)) :
    (splitAtAux n l).1 ++ (splitAtAux n l).2 = l := by
  induction n generalizing l with
  | zero => simp [splitAtAux]
  | succ n ih =>
    cases l with
    | nil => simp [splitAtAux]
    | cons a l =>
      simp only [splitAtAux, List.cons_append]
      exact congrArg (a :: ·) (ih l)

private lemma splitAtAux_length_fst (n : ℕ) (l : List (ℤ × ℤ)) (hn : n ≤ l.length) :
    (splitAtAux n l).1.length = n := by
  induction n generalizing l with
  | zero => simp [splitAtAux]
  | succ n ih =>
    cases l with
    | nil => simp at hn
    | cons a l =>
      simp only [splitAtAux, List.length_cons]
      have hn' : n ≤ l.length := by simp at hn; omega
      rw [ih l hn']

private lemma splitBracket_perm (p₁ q₁ p₂ q₂ : ℤ) (m : ℤ × ℤ) (l : List (ℤ × ℤ)) :
    l.Perm ((splitBracket p₁ q₁ p₂ q₂ m l).1 ++
      List.replicate (splitBracket p₁ q₁ p₂ q₂ m l).2.1 m ++
      (splitBracket p₁ q₁ p₂ q₂ m l).2.2) := by
  induction l with
  | nil => exact List.Perm.refl []
  | cons f fs ih =>
    unfold splitBracket
    dsimp only
    split_ifs with hfm hle
    · have hEq : f = m := eq_of_beq hfm
      subst hEq
      have h1 : (f :: fs).Perm (f :: ((splitBracket p₁ q₁ p₂ q₂ f fs).1 ++
          List.replicate (splitBracket p₁ q₁ p₂ q₂ f fs).2.1 f ++
          (splitBracket p₁ q₁ p₂ q₂ f fs).2.2)) := ih.cons f
      have h2 : (f :: ((splitBracket p₁ q₁ p₂ q₂ f fs).1 ++
          List.replicate (splitBracket p₁ q₁ p₂ q₂ f fs).2.1 f ++
          (splitBracket p₁ q₁ p₂ q₂ f fs).2.2)).Perm
          ((splitBracket p₁ q₁ p₂ q₂ f fs).1 ++
            List.replicate ((splitBracket p₁ q₁ p₂ q₂ f fs).2.1 + 1) f ++
            (splitBracket p₁ q₁ p₂ q₂ f fs).2.2) := by
        simp only [List.append_assoc, List.replicate_succ]
        exact List.perm_middle.symm
      exact h1.trans h2
    · exact ih.cons f
    · have h1 : (f :: fs).Perm (f :: ((splitBracket p₁ q₁ p₂ q₂ m fs).1 ++
          List.replicate (splitBracket p₁ q₁ p₂ q₂ m fs).2.1 m ++
          (splitBracket p₁ q₁ p₂ q₂ m fs).2.2)) := ih.cons f
      exact h1.trans List.perm_middle.symm

private lemma splitBracket_fst_le (p₁ q₁ p₂ q₂ : ℤ) (m : ℤ × ℤ) (l : List (ℤ × ℤ)) :
    ∀ f ∈ (splitBracket p₁ q₁ p₂ q₂ m l).1, leOn p₁ q₁ p₂ q₂ f m = true := by
  induction l with
  | nil => simp [splitBracket]
  | cons g gs ih =>
    unfold splitBracket
    dsimp only
    split_ifs with hgm hle
    · exact ih
    · intro f hf
      simp only [List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact hle
      · exact ih f hf
    · exact ih

private lemma stepAff_sound {p₁ q₁ p₂ q₂ : ℤ} {x : ℝ} {k : ℕ}
    {S S' : List (ℤ × ℤ)} {tot tot' : ℤ × ℤ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hx₁ : (p₁ : ℝ) / (q₁ : ℝ) ≤ x) (hx₂ : x ≤ (p₂ : ℝ) / (q₂ : ℝ))
    (hperm : (S.map (evalAff x)).Perm (OMA.S_oeis_a246055.terms x k))
    (hsum : evalAff x tot = (OMA.S_oeis_a246055.terms x k).sum)
    (hstep : stepAff p₁ q₁ p₂ q₂ (S, tot) = some (S', tot')) :
    (S'.map (evalAff x)).Perm (OMA.S_oeis_a246055.terms x (k + 1)) ∧
      evalAff x tot' = (OMA.S_oeis_a246055.terms x (k + 1)).sum := by
  have hlen_t : (OMA.S_oeis_a246055.terms x k).length = S.length := by
    rw [← hperm.length_eq, List.length_map]
  unfold stepAff at hstep
  dsimp only at hstep
  split_ifs at hstep with hodd hh0
  · have hodd' : S.length % 2 = 1 := by simpa using hodd
    have hsplit_app := splitAtAux_append (S.length / 2) S
    have hsplit_len := splitAtAux_length_fst (S.length / 2) S (Nat.div_le_self _ _)
    generalize hsp : splitAtAux (S.length / 2) S = pair at hstep hsplit_app hsplit_len
    rcases pair with ⟨left, tail⟩
    cases tail with
    | nil => simp at hstep
    | cons m right =>
      dsimp only at hstep hsplit_app hsplit_len
      split_ifs at hstep with hchk
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, List.all_eq_true] at hchk
      rcases hchk with ⟨hL_ok, hR_ok⟩
      have hlen_eq : left.length = right.length := by
        have : S.length = left.length + 1 + right.length := by
          rw [← hsplit_app, List.length_append, List.length_cons]
          omega
        omega
      have hperm_split : (OMA.S_oeis_a246055.terms x k).Perm
          (left.map (evalAff x) ++ [evalAff x m] ++ right.map (evalAff x)) := by
        have hS : S = left ++ [m] ++ right := by
          simpa [List.append_assoc] using hsplit_app.symm
        have hmap : S.map (evalAff x) =
            left.map (evalAff x) ++ [evalAff x m] ++ right.map (evalAff x) := by
          rw [hS, List.map_append, List.map_append, List.map_singleton]
        exact hperm.symm.trans (by rw [hmap])
      have hmed : OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms x k) = evalAff x m := by
        refine median_eq_of_odd_split _ (left.map (evalAff x)) (right.map (evalAff x))
          (evalAff x m) hperm_split (by simp [hlen_eq]) ?_ ?_
        · intro u hu
          rcases List.mem_map.mp hu with ⟨f, hf, rfl⟩
          exact evalAff_le_of_leOn hq₁ hq₂ hx₁ hx₂ (hL_ok f hf)
        · intro v hv
          rcases List.mem_map.mp hv with ⟨f, hf, rfl⟩
          exact evalAff_le_of_leOn hq₁ hq₂ hx₁ hx₂ (hR_ok f hf)
      set nxt : ℤ × ℤ := (((S.length : ℤ) + 1) * m.1 - tot.1, ((S.length : ℤ) + 1) * m.2 - tot.2)
      have hnxt : evalAff x nxt = OMA.S_oeis_a246055.next (OMA.S_oeis_a246055.terms x k) := by
        unfold OMA.S_oeis_a246055.next
        rw [hlen_t, hmed, ← hsum]
        unfold evalAff
        simp only [nxt]
        push_cast
        ring
      constructor
      · rw [OMA.S_oeis_a246055.terms, ← hnxt]
        have hp1 : (insAff p₁ q₁ p₂ q₂ nxt S).Perm (S ++ [nxt]) :=
          (insAff_perm p₁ q₁ p₂ q₂ nxt S).trans (List.perm_append_singleton nxt S).symm
        have hp2 : ((insAff p₁ q₁ p₂ q₂ nxt S).map (evalAff x)).Perm
            (S.map (evalAff x) ++ [evalAff x nxt]) := by
          simpa [List.map_append] using hp1.map (evalAff x)
        exact hp2.trans (hperm.append (List.Perm.refl _))
      · rw [OMA.S_oeis_a246055.terms, List.sum_append, List.sum_singleton, ← hsum, ← hnxt]
        unfold evalAff
        simp only [nxt]
        push_cast
        ring
  · have hnotodd : S.length % 2 ≠ 1 := by simpa using hodd
    have hpos : S.length / 2 ≠ 0 := by simpa using hh0
    have hsplit_app := splitAtAux_append (S.length / 2 - 1) S
    have hsplit_len := splitAtAux_length_fst (S.length / 2 - 1) S (by omega)
    generalize hsp : splitAtAux (S.length / 2 - 1) S = pair at hstep hsplit_app hsplit_len
    rcases pair with ⟨left, tail⟩
    cases tail with
    | nil => simp at hstep
    | cons m₁ tail₂ =>
      cases tail₂ with
      | nil => simp at hstep
      | cons m₂ right =>
        dsimp only at hstep hsplit_app hsplit_len
        split_ifs at hstep with hchk
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hchk
        rcases hchk with ⟨⟨⟨⟨hm₁₂, hL_ok⟩, hR_ok⟩, hdiv1⟩, hdiv2⟩
        have hlen_eq : left.length = right.length := by
          have : S.length = left.length + 2 + right.length := by
            rw [← hsplit_app, List.length_append, List.length_cons, List.length_cons]
            omega
          omega
        have hperm_split : (OMA.S_oeis_a246055.terms x k).Perm
            (left.map (evalAff x) ++ [evalAff x m₁, evalAff x m₂] ++ right.map (evalAff x)) := by
          have hS : S = left ++ [m₁, m₂] ++ right := by
            simpa [List.append_assoc] using hsplit_app.symm
          have hmap : S.map (evalAff x) =
              left.map (evalAff x) ++ [evalAff x m₁, evalAff x m₂] ++ right.map (evalAff x) := by
            rw [hS, List.map_append, List.map_append, List.map_cons, List.map_singleton]
          exact hperm.symm.trans (by rw [hmap])
        set m : ℤ × ℤ := ((m₁.1 + m₂.1) / 2, (m₁.2 + m₂.2) / 2)
        have h2a : (2 : ℤ) * ((m₁.1 + m₂.1) / 2) = m₁.1 + m₂.1 := by omega
        have h2b : (2 : ℤ) * ((m₁.2 + m₂.2) / 2) = m₁.2 + m₂.2 := by omega
        have h2ar : (2 : ℝ) * (((m₁.1 + m₂.1) / 2 : ℤ) : ℝ) = (m₁.1 : ℝ) + (m₂.1 : ℝ) := by
          exact_mod_cast h2a
        have h2br : (2 : ℝ) * (((m₁.2 + m₂.2) / 2 : ℤ) : ℝ) = (m₁.2 : ℝ) + (m₂.2 : ℝ) := by
          exact_mod_cast h2b
        have hm_eval : evalAff x m = (evalAff x m₁ + evalAff x m₂) / 2 := by
          unfold evalAff
          simp only [m]
          linear_combination (h2ar * x + h2br) / 128
        have hmed : OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms x k) = evalAff x m := by
          rw [hm_eval]
          refine median_eq_of_even_split _ (left.map (evalAff x)) (right.map (evalAff x))
            (evalAff x m₁) (evalAff x m₂) hperm_split (by simp [hlen_eq])
            (evalAff_le_of_leOn hq₁ hq₂ hx₁ hx₂ hm₁₂) ?_ ?_
          · intro u hu
            rcases List.mem_map.mp hu with ⟨f, hf, rfl⟩
            exact evalAff_le_of_leOn hq₁ hq₂ hx₁ hx₂ (hL_ok f hf)
          · intro v hv
            rcases List.mem_map.mp hv with ⟨f, hf, rfl⟩
            exact evalAff_le_of_leOn hq₁ hq₂ hx₁ hx₂ (hR_ok f hf)
        set nxt : ℤ × ℤ :=
          (((S.length : ℤ) + 1) * m.1 - tot.1, ((S.length : ℤ) + 1) * m.2 - tot.2)
        have hnxt : evalAff x nxt = OMA.S_oeis_a246055.next (OMA.S_oeis_a246055.terms x k) := by
          unfold OMA.S_oeis_a246055.next
          rw [hlen_t, hmed, ← hsum]
          unfold evalAff
          simp only [nxt]
          push_cast
          ring
        constructor
        · rw [OMA.S_oeis_a246055.terms, ← hnxt]
          have hp1 : (insAff p₁ q₁ p₂ q₂ nxt S).Perm (S ++ [nxt]) :=
            (insAff_perm p₁ q₁ p₂ q₂ nxt S).trans (List.perm_append_singleton nxt S).symm
          have hp2 : ((insAff p₁ q₁ p₂ q₂ nxt S).map (evalAff x)).Perm
              (S.map (evalAff x) ++ [evalAff x nxt]) := by
            simpa [List.map_append] using hp1.map (evalAff x)
          exact hp2.trans (hperm.append (List.Perm.refl _))
        · rw [OMA.S_oeis_a246055.terms, List.sum_append, List.sum_singleton, ← hsum, ← hnxt]
          unfold evalAff
          simp only [nxt]
          push_cast
          ring

private lemma runAff_sound {p₁ q₁ p₂ q₂ : ℤ} {x : ℝ} (N : ℕ)
    {S : List (ℤ × ℤ)} {tot : ℤ × ℤ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hx₁ : (p₁ : ℝ) / (q₁ : ℝ) ≤ x) (hx₂ : x ≤ (p₂ : ℝ) / (q₂ : ℝ))
    (hrun : runAff p₁ q₁ p₂ q₂ N ([(0, 0), (64, 0), (0, 64)], (64, 64)) = some (S, tot)) :
    (S.map (evalAff x)).Perm (OMA.S_oeis_a246055.terms x N) ∧
      evalAff x tot = (OMA.S_oeis_a246055.terms x N).sum := by
  induction N generalizing S tot with
  | zero =>
    simp only [runAff, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl⟩
    constructor
    · have hlist : ([(0, 0), (64, 0), (0, 64)] : List (ℤ × ℤ)).map (evalAff x) = [0, x, 1] := by
        simp [evalAff]
      rw [OMA.S_oeis_a246055.terms, hlist]
    · simp only [OMA.S_oeis_a246055.terms, List.sum_cons, List.sum_nil, evalAff]
      push_cast
      ring
  | succ k ih =>
    unfold runAff at hrun
    generalize hprev : runAff p₁ q₁ p₂ q₂ k ([(0, 0), (64, 0), (0, 64)], (64, 64)) = res at hrun
    cases res with
    | none => simp at hrun
    | some st =>
      rcases st with ⟨S₀, tot₀⟩
      rcases ih hprev with ⟨hp₀, hs₀⟩
      exact stepAff_sound hq₁ hq₂ hx₁ hx₂ hp₀ hs₀ hrun

private lemma chamber_terminates {p₁ q₁ p₂ q₂ : ℤ} {N : ℕ} {x : ℝ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hx₁ : (p₁ : ℝ) / (q₁ : ℝ) ≤ x) (hx₂ : x ≤ (p₂ : ℝ) / (q₂ : ℝ))
    (hcert : verifyChamber p₁ q₁ p₂ q₂ N = true) :
    ∃ M : ℕ, ∀ k : ℕ, M ≤ k →
      OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms x k) =
        OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms x M) := by
  unfold verifyChamber at hcert
  generalize hrun : runAff p₁ q₁ p₂ q₂ N ([(0, 0), (64, 0), (0, 64)], (64, 64)) = res at hcert
  cases res with
  | none => simp at hcert
  | some st =>
    rcases st with ⟨S, tot⟩
    dsimp only at hcert
    set m := S.getD (S.length / 2) (0, 0)
    split_ifs at hcert with htot
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcert
    rcases hcert with ⟨⟨hB_ok, hAB1⟩, hAB2⟩
    have htot_eq : tot = ((S.length : ℤ) * m.1, (S.length : ℤ) * m.2) := eq_of_beq htot
    rcases runAff_sound N hq₁ hq₂ hx₁ hx₂ hrun with ⟨hpermS, hsumS⟩
    set r := splitBracket p₁ q₁ p₂ q₂ m S
    set A₀ := r.1.map (evalAff x)
    set B₀ := r.2.2.map (evalAff x)
    set A := A₀.insertionSort (· ≤ ·)
    set B := B₀.insertionSort (· ≤ ·)
    have hAA₀ : A.Perm A₀ := List.perm_insertionSort (· ≤ ·) A₀
    have hBB₀ : B.Perm B₀ := List.perm_insertionSort (· ≤ ·) B₀
    have hS_split : S.Perm (r.1 ++ List.replicate r.2.1 m ++ r.2.2) :=
      splitBracket_perm p₁ q₁ p₂ q₂ m S
    have hS_map : (S.map (evalAff x)).Perm (A₀ ++ List.replicate r.2.1 (evalAff x m) ++ B₀) := by
      simpa [A₀, B₀, List.map_append, List.map_replicate] using hS_split.map (evalAff x)
    have hperm_final : (OMA.S_oeis_a246055.terms x N).Perm
        (A ++ List.replicate r.2.1 (evalAff x m) ++ B) :=
      hpermS.symm.trans (hS_map.trans
        ((hAA₀.symm.append (List.Perm.refl _)).append hBB₀.symm))
    have hlen_t : (OMA.S_oeis_a246055.terms x N).length = S.length := by
      rw [← hpermS.length_eq, List.length_map]
    have hsum_final : (OMA.S_oeis_a246055.terms x N).sum =
        ((OMA.S_oeis_a246055.terms x N).length : ℝ) * evalAff x m := by
      rw [← hsumS, htot_eq, hlen_t]
      unfold evalAff
      push_cast
      ring
    have hA_le : ∀ u ∈ A, u ≤ evalAff x m := by
      intro u hu
      rcases List.mem_map.mp (hAA₀.subset hu) with ⟨f, hf, rfl⟩
      exact evalAff_le_of_leOn hq₁ hq₂ hx₁ hx₂ (splitBracket_fst_le p₁ q₁ p₂ q₂ m S f hf)
    have hB_ge : ∀ v ∈ B, evalAff x m ≤ v := by
      intro v hv
      rcases List.mem_map.mp (hBB₀.subset hv) with ⟨f, hf, rfl⟩
      exact evalAff_le_of_leOn hq₁ hq₂ hx₁ hx₂ (hB_ok f hf)
    have hA_len : A.length = r.1.length := by rw [hAA₀.length_eq, List.length_map]
    have hB_len : B.length = r.2.2.length := by rw [hBB₀.length_eq, List.length_map]
    have hstab := stable_from_bracket x (evalAff x m) N A B r.2.1
      hperm_final hsum_final
      (List.pairwise_insertionSort (· ≤ ·) A₀)
      (List.pairwise_insertionSort (· ≤ ·) B₀)
      hA_le hB_ge
      (by rw [hA_len, hB_len]; exact hAB1)
      (by rw [hA_len, hB_len]; exact hAB2)
    refine ⟨N, fun k hk => ?_⟩
    have h1 := (hstab (k - N)).2.2
    have h0 := (hstab 0).2.2
    have hidx : N + (k - N) = k := by omega
    rw [hidx] at h1
    rw [add_zero] at h0
    rw [h1, h0]

/-! ### Part 4: Kernel-Certified Exact Terminating Chambers in `(1/3, 1/2)` -/

private lemma cert_third_right_basin : verifyChamber 1 3 80 237 59 = true := by decide

private lemma cert_five_twelfths_left : verifyChamber 351 844 5 12 47 = true := by decide

private lemma cert_five_twelfths_right : verifyChamber 5 12 369 884 47 = true := by decide

private lemma cert_seven_sixteenths_left : verifyChamber 1679 3844 7 16 57 = true := by decide

private lemma cert_seven_sixteenths_right : verifyChamber 7 16 1751 3996 57 = true := by decide

private lemma cert_half_left_basin : verifyChamber 325 666 1 2 69 = true := by decide

end

theorem main : H1 → H2 → H3 → OMA.R_oeis_a246055_R1.H2 := by
  intro h1 h2 h3 x hx3 hx2
  rcases le_or_gt x (80 / 237) with hc1 | hc1
  · exact chamber_terminates (p₁ := 1) (q₁ := 3) (p₂ := 80) (q₂ := 237) (N := 59)
      (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
      cert_third_right_basin
  · rcases lt_or_ge x (351 / 844) with hc2 | hc2
    · exact h1 x hc1 hc2
    · rcases le_or_gt x (5 / 12) with hc3 | hc3
      · exact chamber_terminates (p₁ := 351) (q₁ := 844) (p₂ := 5) (q₂ := 12) (N := 47)
          (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
          cert_five_twelfths_left
      · rcases le_or_gt x (369 / 884) with hc4 | hc4
        · exact chamber_terminates (p₁ := 5) (q₁ := 12) (p₂ := 369) (q₂ := 884) (N := 47)
            (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
            cert_five_twelfths_right
        · rcases lt_or_ge x (1679 / 3844) with hc5 | hc5
          · exact h2 x hc4 hc5
          · rcases le_or_gt x (7 / 16) with hc6 | hc6
            · exact chamber_terminates (p₁ := 1679) (q₁ := 3844) (p₂ := 7) (q₂ := 16) (N := 57)
                (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
                cert_seven_sixteenths_left
            · rcases le_or_gt x (1751 / 3996) with hc7 | hc7
              · exact chamber_terminates (p₁ := 7) (q₁ := 16) (p₂ := 1751) (q₂ := 3996) (N := 57)
                  (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
                  cert_seven_sixteenths_right
              · rcases lt_or_ge x (325 / 666) with hc8 | hc8
                · exact h3 x hc7 hc8
                · exact chamber_terminates (p₁ := 325) (q₁ := 666) (p₂ := 1) (q₂ := 2) (N := 69)
                    (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
                    cert_half_left_basin

end OMA.R_oeis_a246055_R1_H2_R1
