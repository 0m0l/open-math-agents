import OMAReductions.R_ComplexityTheory_P_ne_NP_R13_H1_R1
import Mathlib

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R13.H1.R1.H1`

Every sparse language `S` (at most `n ^ c + c` accepted strings of length `n`) admits a
polynomial-size family of NAND circuits. For each input length `n`, we negate all `n` input wires,
build a `2 * n`-gate conjunction matching each accepted string `u` of length `n`, and OR the
at most `n ^ c + c` match wires together using `n + |W| * (2 * n + 3)` total NAND gates.
-/

namespace OMA.SparseInPPoly

open ComplexityTheory

private def nandEval (gs : List (ℕ × ℕ)) (init : List Bool) : List Bool :=
  gs.foldl (fun w p => w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)]) init

private lemma nandEval_nil (init : List Bool) : nandEval [] init = init := rfl

private lemma nandEval_append (g₁ g₂ : List (ℕ × ℕ)) (init : List Bool) :
    nandEval (g₁ ++ g₂) init = nandEval g₂ (nandEval g₁ init) :=
  List.foldl_append

private lemma nandEval_singleton (a b : ℕ) (w : List Bool) :
    nandEval [(a, b)] w = w ++ [!(w[a]?.getD false && w[b]?.getD false)] := rfl

private lemma nandEval_length (gs : List (ℕ × ℕ)) (init : List Bool) :
    (nandEval gs init).length = init.length + gs.length := by
  induction gs generalizing init with
  | nil => simp [nandEval]
  | cons p gs ih =>
    change (nandEval gs (init ++ [!(init[p.1]?.getD false && init[p.2]?.getD false)])).length = _
    rw [ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

private lemma nandEval_prefix (gs : List (ℕ × ℕ)) (init : List Bool) {i : ℕ} (hi : i < init.length) :
    (nandEval gs init)[i]? = init[i]? := by
  induction gs generalizing init with
  | nil => rfl
  | cons p gs ih =>
    change (nandEval gs (init ++ [!(init[p.1]?.getD false && init[p.2]?.getD false)]))[i]? = _
    rw [ih (init ++ _) (by simp; omega), List.getElem?_append_left hi]

private lemma nandEval_last (a b : ℕ) (w : List Bool) :
    (nandEval [(a, b)] w)[w.length]? = some (!(w[a]?.getD false && w[b]?.getD false)) := by
  rw [nandEval_singleton, List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

private def wireVal (gs : List (ℕ × ℕ)) (x : List Bool) (i : ℕ) : Bool :=
  (nandEval gs (false :: true :: x))[i]?.getD false

private lemma wireVal_append_left (g₁ g₂ : List (ℕ × ℕ)) (x : List Bool) {i : ℕ}
    (hi : i < x.length + 2 + g₁.length) :
    wireVal (g₁ ++ g₂) x i = wireVal g₁ x i := by
  unfold wireVal
  rw [nandEval_append, nandEval_prefix g₂]
  rw [nandEval_length]
  simp only [List.length_cons]
  omega

private def addAnd (n : ℕ) (gs : List (ℕ × ℕ)) (a b : ℕ) : List (ℕ × ℕ) × ℕ :=
  let base := n + 2 + gs.length
  (gs ++ [(a, b), (base, base)], base + 1)

private lemma addAnd_spec {n : ℕ} (gs : List (ℕ × ℕ)) (a b : ℕ)
    (ha : a < n + 2 + gs.length) (hb : b < n + 2 + gs.length) :
    let r := addAnd n gs a b
    r.1.length = gs.length + 2 ∧
    r.2 = n + 2 + gs.length + 1 ∧
    (∀ (x : List Bool), x.length = n → ∀ i < n + 2 + gs.length,
      wireVal r.1 x i = wireVal gs x i) ∧
    (∀ (x : List Bool), x.length = n →
      wireVal r.1 x r.2 = (wireVal gs x a && wireVal gs x b)) := by
  dsimp only [addAnd]
  refine ⟨by simp, rfl, fun x hx i hi => ?_, fun x hx => ?_⟩
  · exact wireVal_append_left gs _ x (by omega)
  · unfold wireVal
    have hlen : (nandEval gs (false :: true :: x)).length = n + 2 + gs.length := by
      rw [nandEval_length]; simp [hx]
    set w := nandEval gs (false :: true :: x)
    have h1 : nandEval (gs ++ [(a, b), (n + 2 + gs.length, n + 2 + gs.length)]) (false :: true :: x) =
        nandEval [(n + 2 + gs.length, n + 2 + gs.length)] (nandEval [(a, b)] w) := by
      rw [nandEval_append]
      change nandEval ([(a, b)] ++ [(n + 2 + gs.length, n + 2 + gs.length)]) w = _
      rw [nandEval_append]
    rw [h1]
    have hlen1 : (nandEval [(a, b)] w).length = n + 2 + gs.length + 1 := by
      rw [nandEval_length, hlen]; rfl
    rw [← hlen1, nandEval_last, Option.getD_some, ← hlen, nandEval_last, Option.getD_some]
    simp

private def addOr (n : ℕ) (gs : List (ℕ × ℕ)) (a b : ℕ) : List (ℕ × ℕ) × ℕ :=
  let base := n + 2 + gs.length
  (gs ++ [(a, a), (b, b), (base, base + 1)], base + 2)

private lemma addOr_spec {n : ℕ} (gs : List (ℕ × ℕ)) (a b : ℕ)
    (ha : a < n + 2 + gs.length) (hb : b < n + 2 + gs.length) :
    let r := addOr n gs a b
    r.1.length = gs.length + 3 ∧
    r.2 = n + 2 + gs.length + 2 ∧
    (∀ (x : List Bool), x.length = n → ∀ i < n + 2 + gs.length,
      wireVal r.1 x i = wireVal gs x i) ∧
    (∀ (x : List Bool), x.length = n →
      wireVal r.1 x r.2 = (wireVal gs x a || wireVal gs x b)) := by
  dsimp only [addOr]
  refine ⟨by simp, rfl, fun x hx i hi => ?_, fun x hx => ?_⟩
  · exact wireVal_append_left gs _ x (by omega)
  · unfold wireVal
    have hlen : (nandEval gs (false :: true :: x)).length = n + 2 + gs.length := by
      rw [nandEval_length]; simp [hx]
    set w := nandEval gs (false :: true :: x)
    have h1 : nandEval (gs ++ [(a, a), (b, b), (n + 2 + gs.length, n + 2 + gs.length + 1)]) (false :: true :: x) =
        nandEval [(n + 2 + gs.length, n + 2 + gs.length + 1)]
          (nandEval [(b, b)] (nandEval [(a, a)] w)) := by
      rw [nandEval_append]
      change nandEval ([(a, a)] ++ [(b, b)] ++ [(n + 2 + gs.length, n + 2 + gs.length + 1)]) w = _
      rw [nandEval_append, nandEval_append]
    rw [h1]
    set w1 := nandEval [(a, a)] w
    set w2 := nandEval [(b, b)] w1
    have hlen1 : w1.length = n + 2 + gs.length + 1 := by
      rw [nandEval_length, hlen]; rfl
    have hlen2 : w2.length = n + 2 + gs.length + 2 := by
      rw [nandEval_length, hlen1]; rfl
    have hw1_b : w1[b]? = w[b]? := nandEval_prefix [(a, a)] w (by omega)
    have hw2_0 : w2[n + 2 + gs.length]? = some (!(w[a]?.getD false && w[a]?.getD false)) := by
      rw [nandEval_prefix [(b, b)] w1 (by omega), ← hlen, nandEval_last]
    have hw2_1 : w2[n + 2 + gs.length + 1]? = some (!(w[b]?.getD false && w[b]?.getD false)) := by
      rw [← hlen1, nandEval_last, hw1_b]
    rw [← hlen2, nandEval_last, Option.getD_some, hw2_0, hw2_1]
    simp only [Option.getD_some, Bool.and_self, Bool.not_and, Bool.not_not]

/- ### Negating all `n` input wires -/

private def notInputGates (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).map (fun i => (i + 2, i + 2))

private lemma notInputGates_spec (n : ℕ) (x : List Bool) (hx : x.length = n) :
    (notInputGates n).length = n ∧
    wireVal (notInputGates n) x 0 = false ∧
    wireVal (notInputGates n) x 1 = true ∧
    (∀ i < n, wireVal (notInputGates n) x (i + 2) = x[i]?.getD false) ∧
    (∀ i < n, wireVal (notInputGates n) x (n + 2 + i) = !(x[i]?.getD false)) := by
  have hlen : (notInputGates n).length = n := by simp [notInputGates]
  refine ⟨hlen, ?_, ?_, ?_, ?_⟩
  · unfold wireVal; rw [nandEval_prefix _ _ (by simp)]; rfl
  · unfold wireVal; rw [nandEval_prefix _ _ (by simp)]; rfl
  · intro i hi
    unfold wireVal
    rw [nandEval_prefix _ _ (by simp [hx]; omega)]
    rfl
  · intro i hi
    have hsplit : notInputGates n =
        notInputGates i ++ [(i + 2, i + 2)] ++ (List.range (n - i - 1)).map (fun j => (i + 1 + j + 2, i + 1 + j + 2)) := by
      unfold notInputGates
      have hr : List.range n = List.range i ++ [i] ++ (List.range (n - i - 1)).map (fun j => i + 1 + j) := by
        have h1 : n = i + 1 + (n - i - 1) := by omega
        conv_lhs => rw [h1]
        rw [List.range_add, List.range_add, List.range_one]
        simp [List.append_assoc]
      rw [hr]
      simp [List.map_append, List.map_map, Function.comp_def]
    unfold wireVal
    rw [hsplit, nandEval_append, nandEval_append]
    have hli : (nandEval (notInputGates i) (false :: true :: x)).length = n + 2 + i := by
      rw [nandEval_length]; simp [notInputGates, hx]
    have hli1 : (nandEval [(i + 2, i + 2)] (nandEval (notInputGates i) (false :: true :: x))).length = n + 2 + i + 1 := by
      rw [nandEval_length, hli]; rfl
    rw [nandEval_prefix _ _ (by omega), ← hli, nandEval_last, Option.getD_some]
    have hpre : (nandEval (notInputGates i) (false :: true :: x))[i + 2]? = x[i]? := by
      rw [nandEval_prefix _ _ (by simp [hx]; omega)]; rfl
    rw [hpre, Bool.and_self]

/- ### Matching a single string `u : List Bool` of length `n` -/

private def matchWordAux (n : ℕ) (u : List Bool) : ℕ → List (ℕ × ℕ) → ℕ → List (ℕ × ℕ) × ℕ
  | 0, gs, accW => (gs, accW)
  | k + 1, gs, accW =>
    let litW := if u[k]?.getD false then k + 2 else n + 2 + k
    let r := addAnd n gs accW litW
    matchWordAux n u k r.1 r.2

private lemma matchWordAux_spec (n : ℕ) (u : List Bool) :
    ∀ (k : ℕ) (hk : k ≤ n) (gs : List (ℕ × ℕ)) (accW : ℕ)
      (hgs : n ≤ gs.length) (hacc : accW < n + 2 + gs.length),
      let r := matchWordAux n u k gs accW
      r.1.length = gs.length + 2 * k ∧
      r.2 < n + 2 + r.1.length ∧
      (∀ (x : List Bool), x.length = n → ∀ i < n + 2 + gs.length,
        wireVal r.1 x i = wireVal gs x i) ∧
      (∀ (x : List Bool), x.length = n →
        (∀ j < n, wireVal gs x (j + 2) = x[j]?.getD false) →
        (∀ j < n, wireVal gs x (n + 2 + j) = !(x[j]?.getD false)) →
        wireVal r.1 x r.2 =
          (wireVal gs x accW && decide (∀ j < k, x[j]?.getD false = u[j]?.getD false))) := by
  intro k
  induction k with
  | zero =>
    intro _ gs accW _ hacc
    refine ⟨by simp [matchWordAux], hacc, fun _ _ _ _ => rfl, fun _ _ _ _ => by simp [matchWordAux]⟩
  | succ k ih =>
    intro hk gs accW hgs hacc
    dsimp only [matchWordAux]
    set litW := if u[k]?.getD false then k + 2 else n + 2 + k
    have hlit : litW < n + 2 + gs.length := by
      dsimp only [litW]; split_ifs <;> omega
    have hstep := addAnd_spec gs accW litW hacc hlit
    set r1 := addAnd n gs accW litW
    have hih := ih (by omega) r1.1 r1.2 (by omega) (by omega)
    refine ⟨by omega, hih.2.1, fun x hx i hi => ?_, fun x hx hpos hneg => ?_⟩
    · rw [hih.2.2.1 x hx i (by omega), hstep.2.2.1 x hx i hi]
    · have hpos1 : ∀ j < n, wireVal r1.1 x (j + 2) = x[j]?.getD false := fun j hj => by
        rw [hstep.2.2.1 x hx _ (by omega), hpos j hj]
      have hneg1 : ∀ j < n, wireVal r1.1 x (n + 2 + j) = !(x[j]?.getD false) := fun j hj => by
        rw [hstep.2.2.1 x hx _ (by omega), hneg j hj]
      rw [hih.2.2.2 x hx hpos1 hneg1, hstep.2.2.2 x hx]
      have hlit_val : wireVal gs x litW = decide (x[k]?.getD false = u[k]?.getD false) := by
        dsimp only [litW]
        cases huk : u[k]?.getD false
        · simp only [Bool.false_eq_true, ↓reduceIte, hneg k (by omega)]
          cases x[k]?.getD false <;> rfl
        · simp only [↓reduceIte, hpos k (by omega)]
          cases x[k]?.getD false <;> rfl
      rw [hlit_val, Bool.and_assoc]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hkEq, hltEq⟩ j hj
        by_cases hj' : j = k
        · subst hj'; exact hkEq
        · exact hltEq j (by omega)
      · intro hall
        exact ⟨hall k (by omega), fun j hj => hall j (by omega)⟩

/- ### Disjunction over a list `W` of accepted strings of length `n` -/

private def matchListAux (n : ℕ) : List (List Bool) → List (ℕ × ℕ) → ℕ → List (ℕ × ℕ) × ℕ
  | [], gs, orW => (gs, orW)
  | u :: us, gs, orW =>
    let rW := matchWordAux n u n gs 1
    let rO := addOr n rW.1 orW rW.2
    matchListAux n us rO.1 rO.2

private lemma matchListAux_spec (n : ℕ) (W : List (List Bool)) (hWlen : ∀ u ∈ W, u.length = n) :
    ∀ (gs : List (ℕ × ℕ)) (orW : ℕ)
      (hgs : n ≤ gs.length) (hor : orW < n + 2 + gs.length),
      let r := matchListAux n W gs orW
      r.1.length = gs.length + W.length * (2 * n + 3) ∧
      r.2 < n + 2 + r.1.length ∧
      (∀ (x : List Bool), x.length = n →
        wireVal gs x 1 = true →
        (∀ j < n, wireVal gs x (j + 2) = x[j]?.getD false) →
        (∀ j < n, wireVal gs x (n + 2 + j) = !(x[j]?.getD false)) →
        wireVal r.1 x r.2 = (wireVal gs x orW || decide (x ∈ W))) := by
  induction W with
  | nil =>
    intro gs orW _ hor
    refine ⟨by simp [matchListAux], hor, fun _ _ _ _ _ => by simp [matchListAux]⟩
  | cons u us ih =>
    intro gs orW hgs hor
    have hu : u.length = n := hWlen u (List.mem_cons_self ..)
    have hus : ∀ v ∈ us, v.length = n := fun v hv => hWlen v (List.mem_cons_of_mem u hv)
    dsimp only [matchListAux]
    have hm := matchWordAux_spec n u n le_rfl gs 1 hgs (by omega)
    set rW := matchWordAux n u n gs 1
    have ho := addOr_spec rW.1 orW rW.2 (by omega) hm.2.1
    set rO := addOr n rW.1 orW rW.2
    have hih := ih hus rO.1 rO.2 (by omega) (by omega)
    refine ⟨by rw [hih.1, ho.1, hm.1, List.length_cons]; ring, hih.2.1, fun x hx h1 hpos hneg => ?_⟩
    have h1' : wireVal rO.1 x 1 = true := by
      rw [ho.2.2.1 x hx 1 (by omega), hm.2.2.1 x hx 1 (by omega), h1]
    have hpos' : ∀ j < n, wireVal rO.1 x (j + 2) = x[j]?.getD false := fun j hj => by
      rw [ho.2.2.1 x hx _ (by omega), hm.2.2.1 x hx _ (by omega), hpos j hj]
    have hneg' : ∀ j < n, wireVal rO.1 x (n + 2 + j) = !(x[j]?.getD false) := fun j hj => by
      rw [ho.2.2.1 x hx _ (by omega), hm.2.2.1 x hx _ (by omega), hneg j hj]
    rw [hih.2.2 x hx h1' hpos' hneg', ho.2.2.2 x hx,
      hm.2.2.1 x hx orW hor, hm.2.2.2 x hx hpos hneg, h1, Bool.true_and, Bool.or_assoc]
    congr 1
    have hxu : (decide (∀ j < n, x[j]?.getD false = u[j]?.getD false)) = decide (x = u) := by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · intro hall
        apply List.ext_getElem (by omega)
        intro j hj1 hj2
        have h := hall j (by omega)
        rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2] at h
        simpa using h
      · intro h j _
        rw [h]
    rw [hxu]
    apply Bool.eq_iff_iff.mpr
    simp

theorem main : OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1.H1 := by
  dsimp only [OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1.H1]
  rintro S ⟨c, hS⟩
  let d := max (c + 5) (5 * c + 6)
  refine ⟨d, fun n => ?_⟩
  let accFin : Finset (List.Vector Bool n) := Finset.univ.filter (fun v => S v.toList = true)
  let W : List (List Bool) := accFin.toList.map List.Vector.toList
  have hWlen : ∀ u ∈ W, u.length = n := by
    intro u hu
    simp only [W, List.mem_map] at hu
    rcases hu with ⟨v, _, rfl⟩
    exact v.2
  have hWcard : W.length ≤ n ^ c + c := by
    have h1 : W.length = accFin.card := by simp [W]
    have h2 : accFin.card = Fintype.card {v : List.Vector Bool n // S v.toList = true} := by
      rw [Fintype.card_subtype]
    rw [h1, h2]
    exact hS n
  let gs0 := notInputGates n
  have hgs0_len : gs0.length = n := by simp [gs0, notInputGates]
  let circ := matchListAux n W gs0 0
  have hspec := matchListAux_spec n W hWlen gs0 0 (by omega) (by omega)
  refine ⟨circ, ?_, fun x hx => ?_⟩
  · have hclen : circ.1.length = n + W.length * (2 * n + 3) := by
      rw [hspec.1, hgs0_len]
    rw [hclen]
    have hle : n + W.length * (2 * n + 3) ≤ n + (n ^ c + c) * (2 * n + 3) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hWcard) n
    apply hle.trans
    by_cases hn0 : n = 0
    · subst hn0
      have h0c : (0 : ℕ) ^ c ≤ 1 := by cases c <;> simp
      have hd : 5 * c + 6 ≤ d := le_max_right _ _
      have h3 : 0 + ((0 : ℕ) ^ c + c) * 3 ≤ d := by omega
      exact h3.trans (Nat.le_add_left d _)
    · by_cases hn1 : n = 1
      · subst hn1
        have hd : 5 * c + 6 ≤ d := le_max_right _ _
        simp only [one_pow]
        omega
      · have hn2 : 2 ≤ n := by omega
        have hc_le : c ≤ n ^ c :=
          (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left hn2 c)
        have h2n3 : 2 * n + 3 ≤ 4 * n := by omega
        have h16 : 16 ≤ n ^ 4 := by
          have : 2 ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left hn2 4
          omega
        have hn_le : n ≤ n ^ (c + 1) := by
          have h1 : 1 ≤ n ^ c := Nat.one_le_pow _ _ (by omega)
          calc n = n * 1 := (mul_one n).symm
            _ ≤ n * n ^ c := Nat.mul_le_mul_left n h1
            _ = n ^ (c + 1) := (pow_succ' n c).symm
        have hpow_d : n ^ (c + 5) ≤ n ^ d :=
          Nat.pow_le_pow_right (by omega) (le_max_left _ _)
        calc n + (n ^ c + c) * (2 * n + 3)
            ≤ n ^ (c + 1) + (n ^ c + n ^ c) * (4 * n) :=
              Nat.add_le_add hn_le (Nat.mul_le_mul (Nat.add_le_add_left hc_le _) h2n3)
          _ = 9 * n ^ (c + 1) := by rw [pow_succ']; ring
          _ ≤ 16 * n ^ (c + 1) := Nat.mul_le_mul_right _ (by omega)
          _ ≤ n ^ 4 * n ^ (c + 1) := Nat.mul_le_mul_right _ h16
          _ = n ^ (c + 5) := by rw [← pow_add]; congr 1; omega
          _ ≤ n ^ d := hpow_d
          _ ≤ n ^ d + d := Nat.le_add_right _ _
  · have hnot := notInputGates_spec n x hx
    change wireVal circ.1 x circ.2 = S x
    rw [hspec.2.2 x hx hnot.2.2.1 hnot.2.2.2.1 hnot.2.2.2.2, hnot.2.1, Bool.false_or]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, W, accFin, List.mem_map, Finset.mem_toList, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact hv
    · intro hSx
      exact ⟨⟨x, hx⟩, hSx, rfl⟩

end OMA.SparseInPPoly

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1.H1 :=
  OMA.SparseInPPoly.main
