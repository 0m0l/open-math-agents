import OMAReductions.R_ComplexityTheory_P_ne_NP_R16_H3_R1
import Mathlib.Data.Nat.Pairing

-- Credit: @Zauberio

/-!
# Hartmanis–Immerman–Sewelson (1985): `SPARSE ∩ NP ⊄ P` implies `TALLY ∩ PH ⊄ P`

This reduction formalizes the classical census-and-bit-extraction theorem of Hartmanis, Immerman,
and Sewelson (1985): if there exists a sparse language `S ∈ NP \ P` (with at most `n ^ c + c`
accepted strings of length `n`), then there exists a tally language `T ⊆ {1}*` in `Σ₁ᴾ \ P`
(hence in `TALLY ∩ PH \ P`, establishing `OMA.R_ComplexityTheory_P_ne_NP_R16_H3_R1.H4`).

## Construction

Order length-`n` bitstrings by their little-endian binary value
`val x = x.foldr (fun b acc => 2 * acc + cond b 1 0) 0`, which is strictly injective on strings of
equal length. For a sparse `NP` language `S` with sparsity bound `B(n) = n ^ c + c` and
polynomial-time verifier `R` with witness bound `p`, define a single tally language `T ⊆ {1}*`
indexed via `Nat.pair (Nat.pair n k) (Nat.pair r i)`:

* `T (1^(pair (pair n k) (pair 0 0)))` holds iff `k ≤ n ^ c + c` and `S` contains at least `k`
  distinct (strictly `val`-increasing) strings of length `n` with `R`-witnesses of length `≤ p n`.
* `T (1^(pair (pair n k) (pair (j + 1) i)))` holds iff `k ≤ n ^ c + c` and there exist `k`
  strictly `val`-increasing length-`n` strings with valid `R`-witnesses whose `j`-th string has
  `i`-th bit `true`.

## Proof of `main`

1. **Tally & `Σ₁ᴾ` membership**: `T` accepts only all-`true` strings by construction, and lies in
   `Σ₁ᴾ` (`k = 1`) by `H1`.
2. **Exact census**: For every `n`, let `xs_A` be the unique strictly `val`-increasing list of all
   `cn = |S ∩ {0,1}ⁿ| ≤ n ^ c + c` accepted strings of length `n`. For `1 ≤ k ≤ n ^ c + c`,
   `T (1^(pair (pair n k) (pair 0 0))) = true ↔ k ≤ cn`, so counting the `true` answers over
   `k = 1, …, n ^ c + c` yields `cn` exactly.
3. **Uniqueness and bit extraction**: When `k = cn`, any strictly `val`-increasing `cn`-tuple of
   length-`n` strings in `S` has the same elements as `xs_A`, hence equals `xs_A` identically.
   Thus `T (1^(pair (pair n cn) (pair (j + 1) i)))` equals the `i`-th bit of `xs_A[j]`, so
   reconstructing all `cn` strings bit-by-bit and testing equality with `x` decides `S` exactly.
4. **Contradiction**: If `T ∈ P`, then `H2` puts this reconstructed decider `S` in `P`,
   contradicting `S ∉ P` (`H3`).

* `H1` (true, `NP` verifier): the census-and-bit-extraction tally language lies in `Σ₁ᴾ`.
* `H2` (true, poly-time oracle simulation): given `T ∈ P`, computing the census `cn ≤ n ^ c + c`
  and reconstructing all `cn` strings of length `n` bit-by-bit runs in `P`.
* `H3` (open core): `SPARSE ∩ NP ⊄ P`, equivalent to `TALLY ∩ NP ⊄ P` and `NE ≠ E`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R16_H3_R1_H4_R1

open ComplexityTheory BitstringEncoding

/-- For any sparsity degree `c`, polynomial `p`, and polynomial-time verifier `R`, the
census-and-bit-extraction tally language `T` lies in `Σ₁ᴾ` (level `1` of the polynomial
hierarchy). -/
def H1 : Prop :=
  let val : List Bool → ℕ := fun x => x.foldr (fun b acc => 2 * acc + cond b 1 0) 0
  ∀ (c : ℕ) (p : Polynomial ℕ) (R : List Bool × List Bool → Bool) (T : DecisionProblem),
    IsPolyTime R →
    (∀ y : List Bool, T y = true ↔
      (∀ b ∈ y, b = true) ∧
      let p1 := Nat.unpair y.length
      let nk := Nat.unpair p1.1
      let ri := Nat.unpair p1.2
      nk.2 ≤ nk.1 ^ c + c ∧
      ∃ (xs ws : List (List Bool)),
        xs.length = nk.2 ∧ ws.length = nk.2 ∧
        (∀ x ∈ xs, x.length = nk.1) ∧
        xs.Pairwise (fun a b => val a < val b) ∧
        (∀ j < nk.2,
          (ws[j]?.getD []).length ≤ p.eval nk.1 ∧
          R (xs[j]?.getD [], ws[j]?.getD []) = true) ∧
        (ri.1 = 0 ∨ (ri.1 - 1 < nk.2 ∧ (xs[ri.1 - 1]?.getD [])[ri.2]?.getD false = true))) →
    T ∈ (Nat.rec (motive := fun _ => Set DecisionProblem) P
      (fun _ S => {L : DecisionProblem | ∃ (q : Polynomial ℕ) (M : DecisionProblem),
        Mᶜ ∈ S ∧ ∀ y, L y = true ↔ ∃ w : List Bool, w.length ≤ q.eval y.length ∧
          M (delimit y ++ w) = true}) 1 : Set DecisionProblem)

/-- Given a polynomial-time decider `T ∈ P` and degree `c`, counting the census `cn ≤ n ^ c + c`
and reconstructing all `cn` strings of length `n` bit-by-bit via unary `Nat.pair` queries to `T`
decides a language in `P`. -/
def H2 : Prop :=
  ∀ (c : ℕ) (T : DecisionProblem), T ∈ P →
    (fun x : List Bool =>
      let n := x.length
      let B := n ^ c + c
      let cn := ((List.range B).filter fun k =>
        T (List.replicate (Nat.pair (Nat.pair n (k + 1)) (Nat.pair 0 0)) true)).length
      decide (∃ j ∈ List.range cn,
        x = List.ofFn fun i : Fin n =>
          T (List.replicate (Nat.pair (Nat.pair n cn) (Nat.pair (j + 1) i.val)) true))) ∈ P

/-- `SPARSE ∩ NP ⊄ P`: some sparse language in `NP` (with at most `n ^ c + c` accepted strings
of length `n`) is not in `P`. -/
def H3 : Prop :=
  ∃ (S : DecisionProblem) (c : ℕ),
    S ∈ NP ∧
    (∀ n : ℕ, Fintype.card {v : List.Vector Bool n // S v.toList = true} ≤ n ^ c + c) ∧
    S ∉ P

lemma val_injective_of_length_eq :
    ∀ (x y : List Bool), x.length = y.length →
      x.foldr (fun b acc => 2 * acc + cond b 1 0) 0 =
      y.foldr (fun b acc => 2 * acc + cond b 1 0) 0 → x = y := by
  intro x
  induction x with
  | nil =>
    intro y hlen _
    cases y with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a xs ih =>
    intro y hlen hval
    cases y with
    | nil => simp at hlen
    | cons b ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.foldr_cons] at hval
      have hab : a = b := by
        cases a <;> cases b <;> simp only [cond_true, cond_false] at hval
        · rfl
        · omega
        · omega
        · rfl
      subst hab
      have hrest : xs.foldr (fun b acc => 2 * acc + cond b 1 0) 0 =
          ys.foldr (fun b acc => 2 * acc + cond b 1 0) 0 := by
        cases a <;> simp only [cond_true, cond_false] at hval <;> omega
      rw [ih ys hlen hrest]

lemma pairwise_val_nodup (xs : List (List Bool))
    (h : xs.Pairwise (fun a b =>
      a.foldr (fun bit acc => 2 * acc + cond bit 1 0) 0 <
      b.foldr (fun bit acc => 2 * acc + cond bit 1 0) 0)) : xs.Nodup := by
  refine List.Pairwise.imp ?_ h
  intro a b hlt heq
  subst heq
  exact Nat.lt_irrefl _ hlt

lemma pairwise_val_unique (n : ℕ) :
    ∀ (xs ys : List (List Bool)),
      (∀ x ∈ xs, x.length = n) →
      (∀ y ∈ ys, y.length = n) →
      xs.Pairwise (fun a b =>
        a.foldr (fun bit acc => 2 * acc + cond bit 1 0) 0 <
        b.foldr (fun bit acc => 2 * acc + cond bit 1 0) 0) →
      ys.Pairwise (fun a b =>
        a.foldr (fun bit acc => 2 * acc + cond bit 1 0) 0 <
        b.foldr (fun bit acc => 2 * acc + cond bit 1 0) 0) →
      (∀ u : List Bool, u ∈ xs ↔ u ∈ ys) →
      xs = ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys _ _ _ _ heq
    cases ys with
    | nil => rfl
    | cons b bs =>
      have : b ∈ ([] : List (List Bool)) := (heq b).2 List.mem_cons_self
      cases this
  | cons a as ih =>
    intro ys hlenx hleny hpx hpy heq
    cases ys with
    | nil =>
      have : a ∈ ([] : List (List Bool)) := (heq a).1 List.mem_cons_self
      cases this
    | cons b bs =>
      rw [List.pairwise_cons] at hpx hpy
      have ha_in : a ∈ b :: bs := (heq a).1 List.mem_cons_self
      have hb_in : b ∈ a :: as := (heq b).2 List.mem_cons_self
      have hab : a = b := by
        rcases List.mem_cons.mp ha_in with rfl | ha_bs
        · rfl
        · rcases List.mem_cons.mp hb_in with rfl | hb_as
          · rfl
          · have h1 := hpy.1 a ha_bs
            have h2 := hpx.1 b hb_as
            omega
      rcases hab with rfl
      congr 1
      refine ih bs
        (fun x hx => hlenx x (List.mem_cons_of_mem _ hx))
        (fun y hy => hleny y (List.mem_cons_of_mem _ hy))
        hpx.2 hpy.2 (fun u => ?_)
      have hau : u = a → u ∉ as ∧ u ∉ bs := by
        rintro rfl
        exact ⟨fun h => Nat.lt_irrefl _ (hpx.1 u h), fun h => Nat.lt_irrefl _ (hpy.1 u h)⟩
      by_cases hu : u = a
      · have ⟨h1, h2⟩ := hau hu
        exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
      · constructor
        · intro h
          have := (heq u).1 (List.mem_cons_of_mem _ h)
          rcases List.mem_cons.mp this with rfl | h'
          · exact absurd rfl hu
          · exact h'
        · intro h
          have := (heq u).2 (List.mem_cons_of_mem _ h)
          rcases List.mem_cons.mp this with rfl | h'
          · exact absurd rfl hu
          · exact h'

lemma insert_sorted_val (n : ℕ) (a : List Bool) (ha : a.length = n) :
    ∀ (xs : List (List Bool)),
      (∀ x ∈ xs, x.length = n) →
      xs.Pairwise (fun u v =>
        u.foldr (fun bit acc => 2 * acc + cond bit 1 0) 0 <
        v.foldr (fun bit acc => 2 * acc + cond bit 1 0) 0) →
      a ∉ xs →
      ∃ ys : List (List Bool),
        ys.length = xs.length + 1 ∧
        (∀ y ∈ ys, y.length = n) ∧
        ys.Pairwise (fun u v =>
          u.foldr (fun bit acc => 2 * acc + cond bit 1 0) 0 <
          v.foldr (fun bit acc => 2 * acc + cond bit 1 0) 0) ∧
        (∀ u : List Bool, u ∈ ys ↔ u = a ∨ u ∈ xs) := by
  intro xs
  induction xs with
  | nil =>
    intro _ _ _
    exact ⟨[a], rfl, fun y hy => by rcases List.mem_singleton.mp hy with rfl; exact ha,
      List.pairwise_singleton _ _, fun u => by simp⟩
  | cons x xs ih =>
    intro hlen hp hnotin
    rw [List.pairwise_cons] at hp
    have hxlen : x.length = n := hlen x List.mem_cons_self
    have hne : a ≠ x := fun h => hnotin (h ▸ List.mem_cons_self)
    have hval_ne : a.foldr (fun bit acc => 2 * acc + cond bit 1 0) 0 ≠
        x.foldr (fun bit acc => 2 * acc + cond bit 1 0) 0 := fun h =>
      hne (val_injective_of_length_eq a x (ha.trans hxlen.symm) h)
    by_cases hlt : a.foldr (fun bit acc => 2 * acc + cond bit 1 0) 0 <
        x.foldr (fun bit acc => 2 * acc + cond bit 1 0) 0
    · refine ⟨a :: x :: xs, rfl, ?_, ?_, fun u => by simp⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ha
        · exact hlen y hy
      · rw [List.pairwise_cons]
        refine ⟨fun v hv => ?_, List.pairwise_cons.mpr hp⟩
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hlt
        · exact lt_trans hlt (hp.1 v hv)
    · have hgt : x.foldr (fun bit acc => 2 * acc + cond bit 1 0) 0 <
          a.foldr (fun bit acc => 2 * acc + cond bit 1 0) 0 := by omega
      obtain ⟨ys, hylen, hylen_el, hyp, hymem⟩ :=
        ih (fun y hy => hlen y (List.mem_cons_of_mem _ hy)) hp.2
          (fun h => hnotin (List.mem_cons_of_mem _ h))
      refine ⟨x :: ys, by simp [hylen], ?_, ?_, fun u => ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hxlen
        · exact hylen_el y hy
      · rw [List.pairwise_cons]
        refine ⟨fun v hv => ?_, hyp⟩
        rcases (hymem v).1 hv with rfl | hv
        · exact hgt
        · exact hp.1 v hv
      · simp only [List.mem_cons, hymem]
        tauto

lemma exists_sorted_list_of_finset (n : ℕ) (F : Finset (List.Vector Bool n)) :
    ∃ xs : List (List Bool),
      xs.length = F.card ∧
      (∀ x ∈ xs, x.length = n) ∧
      xs.Pairwise (fun u v =>
        u.foldr (fun bit acc => 2 * acc + cond bit 1 0) 0 <
        v.foldr (fun bit acc => 2 * acc + cond bit 1 0) 0) ∧
      (∀ u : List Bool, u ∈ xs ↔ ∃ h : u.length = n, (⟨u, h⟩ : List.Vector Bool n) ∈ F) := by
  classical
  induction F using Finset.induction with
  | empty =>
    refine ⟨[], rfl, fun _ h => ?_, List.Pairwise.nil, fun u => ⟨fun h => ?_, fun ⟨_, h⟩ => False.elim (Finset.notMem_empty _ h)⟩⟩
    · cases h
    · cases h
  | @insert v F hv ih =>
    obtain ⟨xs, hlen, hlen_el, hp, hmem⟩ := ih
    have hnotin : v.toList ∉ xs := by
      intro h
      obtain ⟨hl, hF⟩ := (hmem v.toList).1 h
      have hveq : (⟨v.toList, hl⟩ : List.Vector Bool n) = v := Subtype.ext rfl
      rw [hveq] at hF
      exact hv hF
    obtain ⟨ys, hylen, hylen_el, hyp, hymem⟩ :=
      insert_sorted_val n v.toList v.2 xs hlen_el hp hnotin
    refine ⟨ys, ?_, hylen_el, hyp, fun u => ?_⟩
    · rw [Finset.card_insert_of_notMem hv, hylen, hlen]
    · rw [hymem, hmem]
      constructor
      · rintro (rfl | ⟨hl, hF⟩)
        · exact ⟨v.2, Finset.mem_insert_self v F⟩
        · exact ⟨hl, Finset.mem_insert_of_mem hF⟩
      · rintro ⟨hl, hF⟩
        rcases Finset.mem_insert.mp hF with hveq | hF
        · left
          exact congrArg Subtype.val hveq
        · right
          exact ⟨hl, hF⟩

lemma filter_range_lt_length (B cn : ℕ) (h : cn ≤ B) :
    ((List.range B).filter fun k => decide (k < cn)).length = cn := by
  induction B with
  | zero =>
    have : cn = 0 := by omega
    subst this; rfl
  | succ B ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases hlt : B < cn
    · have heq : cn = B + 1 := by omega
      subst heq
      have h1 : (List.range B).filter (fun k => decide (k < B + 1)) = List.range B := by
        refine List.filter_eq_self.mpr fun k hk => ?_
        rw [List.mem_range] at hk
        simp only [decide_eq_true_eq]
        omega
      rw [h1, List.length_range]
      simp
    · have hle : cn ≤ B := by omega
      simp [ih hle, hlt]

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R16_H3_R1.H4 := by
  classical
  rintro h1 h2 ⟨S, c, ⟨p, R, hR, hRspec⟩, hSparse, hSnotP⟩
  let val : List Bool → ℕ := fun x => x.foldr (fun b acc => 2 * acc + cond b 1 0) 0
  let T : DecisionProblem := fun y =>
    decide (
      (∀ b ∈ y, b = true) ∧
      let p1 := Nat.unpair y.length
      let nk := Nat.unpair p1.1
      let ri := Nat.unpair p1.2
      nk.2 ≤ nk.1 ^ c + c ∧
      ∃ (xs ws : List (List Bool)),
        xs.length = nk.2 ∧ ws.length = nk.2 ∧
        (∀ x ∈ xs, x.length = nk.1) ∧
        xs.Pairwise (fun a b => val a < val b) ∧
        (∀ j < nk.2,
          (ws[j]?.getD []).length ≤ p.eval nk.1 ∧
          R (xs[j]?.getD [], ws[j]?.getD []) = true) ∧
        (ri.1 = 0 ∨ (ri.1 - 1 < nk.2 ∧ (xs[ri.1 - 1]?.getD [])[ri.2]?.getD false = true)))
  have hTspec : ∀ y : List Bool, T y = true ↔
      (∀ b ∈ y, b = true) ∧
      let p1 := Nat.unpair y.length
      let nk := Nat.unpair p1.1
      let ri := Nat.unpair p1.2
      nk.2 ≤ nk.1 ^ c + c ∧
      ∃ (xs ws : List (List Bool)),
        xs.length = nk.2 ∧ ws.length = nk.2 ∧
        (∀ x ∈ xs, x.length = nk.1) ∧
        xs.Pairwise (fun a b => val a < val b) ∧
        (∀ j < nk.2,
          (ws[j]?.getD []).length ≤ p.eval nk.1 ∧
          R (xs[j]?.getD [], ws[j]?.getD []) = true) ∧
        (ri.1 = 0 ∨ (ri.1 - 1 < nk.2 ∧ (xs[ri.1 - 1]?.getD [])[ri.2]?.getD false = true)) := by
    intro y
    simp only [T, decide_eq_true_eq]
  have hTally : ∀ y : List Bool, T y = true → ∀ b ∈ y, b = true := fun y hy => ((hTspec y).1 hy).1
  have hTPh : T ∈ (Nat.rec (motive := fun _ => Set DecisionProblem) P
      (fun _ S => {L : DecisionProblem | ∃ (q : Polynomial ℕ) (M : DecisionProblem),
        Mᶜ ∈ S ∧ ∀ y, L y = true ↔ ∃ w : List Bool, w.length ≤ q.eval y.length ∧
          M (delimit y ++ w) = true}) 1 : Set DecisionProblem) :=
    h1 c p R T hR hTspec
  refine ⟨1, T, hTally, hTPh, ?_⟩
  intro hTP
  have hS'P := h2 c T hTP
  -- Show that the reconstructed language equals `S`
  have hSeq : (fun x : List Bool =>
      let n := x.length
      let B := n ^ c + c
      let cn := ((List.range B).filter fun k =>
        T (List.replicate (Nat.pair (Nat.pair n (k + 1)) (Nat.pair 0 0)) true)).length
      decide (∃ j ∈ List.range cn,
        x = List.ofFn fun i : Fin n =>
          T (List.replicate (Nat.pair (Nat.pair n cn) (Nat.pair (j + 1) i.val)) true))) = S := by
    funext x
    set n := x.length
    set B := n ^ c + c
    let F : Finset (List.Vector Bool n) :=
      Finset.univ.filter (fun v : List.Vector Bool n => S v.toList = true)
    have hFcard : F.card ≤ B := by
      have hcard_eq : F.card = Fintype.card {v : List.Vector Bool n // S v.toList = true} := by
        rw [Fintype.card_subtype]
      rw [hcard_eq]
      exact hSparse n
    obtain ⟨xsA, hxsA_len, hxsA_el, hxsA_pair, hxsA_mem⟩ := exists_sorted_list_of_finset n F
    have hxsA_iff : ∀ u : List Bool, u ∈ xsA ↔ u.length = n ∧ S u = true := by
      intro u
      rw [hxsA_mem]
      constructor
      · rintro ⟨hl, hF⟩
        let v : List.Vector Bool n := ⟨u, hl⟩
        exact ⟨hl, ((Finset.mem_filter (a := v)).1 hF).2⟩
      · rintro ⟨hl, hSu⟩
        let v : List.Vector Bool n := ⟨u, hl⟩
        exact ⟨hl, (Finset.mem_filter (a := v)).2 ⟨Finset.mem_univ v, hSu⟩⟩
    have hxsA_nodup : xsA.Nodup := pairwise_val_nodup xsA hxsA_pair
    -- Helper: witnesses for any sublist of `xsA`
    have hex_ws : ∀ (xs : List (List Bool)), (∀ u ∈ xs, u.length = n ∧ S u = true) →
        ∃ ws : List (List Bool), ws.length = xs.length ∧
          ∀ j < xs.length,
            (ws[j]?.getD []).length ≤ p.eval n ∧
            R (xs[j]?.getD [], ws[j]?.getD []) = true := by
      intro xs hxs
      have hch : ∀ u : List Bool, u.length = n ∧ S u = true →
          ∃ w : List Bool, w.length ≤ p.eval n ∧ R (u, w) = true := by
        intro u ⟨hul, hSu⟩
        have := (hRspec u).1 hSu
        rwa [hul] at this
      let getW : List Bool → List Bool := fun u =>
        if h : u.length = n ∧ S u = true then (hch u h).choose else []
      refine ⟨xs.map getW, List.length_map _, fun j hj => ?_⟩
      have hxget : xs[j]?.getD [] = xs[j] := by
        rw [List.getElem?_eq_getElem hj]; rfl
      have hjmap : j < (xs.map getW).length := by rw [List.length_map]; exact hj
      have hwget : (xs.map getW)[j]?.getD [] = getW xs[j] := by
        rw [List.getElem?_eq_getElem hjmap, List.getElem_map]; rfl
      rw [hxget, hwget]
      have hmemj : xs[j] ∈ xs := List.getElem_mem hj
      have hcond := hxs xs[j] hmemj
      dsimp only [getW]
      rw [dif_pos hcond]
      exact (hch xs[j] hcond).choose_spec
    -- Census query characterization: for `k ≤ B`, `T (1^(pair (pair n k) 0)) = true ↔ k ≤ F.card`
    have hT_census : ∀ k ≤ B,
        T (List.replicate (Nat.pair (Nat.pair n k) (Nat.pair 0 0)) true) = true ↔ k ≤ F.card := by
      intro k hkB
      rw [hTspec]
      dsimp only
      simp only [List.length_replicate, Nat.unpair_pair]
      constructor
      · rintro ⟨_, _, xs, ws, hxsl, hwsl, hxs_el, hxs_pair, hxs_R, _⟩
        have hxs_sub : ∀ u ∈ xs, u ∈ xsA := by
          intro u hu
          rw [hxsA_iff]
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
          have hj' : j < k := hxsl ▸ hj
          have hR_j := hxs_R j hj'
          have hlen_j : xs[j].length = n := hxs_el xs[j] (List.getElem_mem hj)
          have hgetx : xs[j]?.getD [] = xs[j] := by rw [List.getElem?_eq_getElem hj]; rfl
          rw [hgetx] at hR_j
          refine ⟨hlen_j, (hRspec xs[j]).2 ⟨ws[j]?.getD [], ?_, hR_j.2⟩⟩
          rw [hlen_j]; exact hR_j.1
        have hnodup : xs.Nodup := pairwise_val_nodup xs hxs_pair
        have hsub : xs.toFinset ⊆ xsA.toFinset := by
          intro u hu
          exact List.mem_toFinset.mpr (hxs_sub u (List.mem_toFinset.mp hu))
        have hcard := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hnodup, List.toFinset_card_of_nodup hxsA_nodup,
          hxsl, hxsA_len] at hcard
        exact hcard
      · intro hkF
        refine ⟨fun b hb => List.eq_of_mem_replicate hb, hkB, ?_⟩
        let xs := xsA.take k
        have hxsl : xs.length = k := by simp [xs, hxsA_len, hkF]
        have hxs_sub : ∀ u ∈ xs, u.length = n ∧ S u = true := fun u hu =>
          (hxsA_iff u).1 (List.mem_of_mem_take hu)
        obtain ⟨ws, hwsl, hwsR⟩ := hex_ws xs hxs_sub
        refine ⟨xs, ws, hxsl, hwsl.trans hxsl, fun u hu => (hxs_sub u hu).1,
          hxsA_pair.take, fun j hj => hwsR j (hxsl.symm ▸ hj), Or.inl trivial⟩
    -- Exact census count equals `F.card`
    have hcn_eq : ((List.range B).filter fun k =>
        T (List.replicate (Nat.pair (Nat.pair n (k + 1)) (Nat.pair 0 0)) true)).length = F.card := by
      have hfilt : (List.range B).filter (fun k =>
          T (List.replicate (Nat.pair (Nat.pair n (k + 1)) (Nat.pair 0 0)) true)) =
          (List.range B).filter (fun k => decide (k < F.card)) := by
        refine List.filter_congr fun k hk => ?_
        rw [List.mem_range] at hk
        rw [Bool.eq_iff_iff, hT_census (k + 1) (by omega), decide_eq_true_eq]
        omega
      rw [hfilt]
      exact filter_range_lt_length B F.card hFcard
    -- Bit extraction at exact census `F.card`
    have hT_bit : ∀ (j : ℕ) (hj : j < F.card) (i : Fin n),
        T (List.replicate (Nat.pair (Nat.pair n F.card) (Nat.pair (j + 1) i.val)) true) =
        (xsA[j]?.getD [])[i.val]?.getD false := by
      intro j hj i
      rw [Bool.eq_iff_iff, hTspec]
      dsimp only
      simp only [List.length_replicate, Nat.unpair_pair]
      constructor
      · rintro ⟨_, _, xs, ws, hxsl, hwsl, hxs_el, hxs_pair, hxs_R, hbit⟩
        have hxs_sub : ∀ u ∈ xs, u ∈ xsA := by
          intro u hu
          rw [hxsA_iff]
          obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hu
          have hm' : m < F.card := hxsl ▸ hm
          have hR_m := hxs_R m hm'
          have hlen_m : xs[m].length = n := hxs_el xs[m] (List.getElem_mem hm)
          have hgetx : xs[m]?.getD [] = xs[m] := by rw [List.getElem?_eq_getElem hm]; rfl
          rw [hgetx] at hR_m
          refine ⟨hlen_m, (hRspec xs[m]).2 ⟨ws[m]?.getD [], ?_, hR_m.2⟩⟩
          rw [hlen_m]; exact hR_m.1
        have hnodup : xs.Nodup := pairwise_val_nodup xs hxs_pair
        have hsub : xs.toFinset ⊆ xsA.toFinset := fun u hu =>
          List.mem_toFinset.mpr (hxs_sub u (List.mem_toFinset.mp hu))
        have hcards : xs.toFinset.card = xsA.toFinset.card := by
          rw [List.toFinset_card_of_nodup hnodup, List.toFinset_card_of_nodup hxsA_nodup,
            hxsl, hxsA_len]
        have heqFin : xs.toFinset = xsA.toFinset := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcards.symm)
        have hmem_eq : ∀ u, u ∈ xs ↔ u ∈ xsA := fun u => by
          rw [← List.mem_toFinset, ← List.mem_toFinset, heqFin]
        have hxs_eq : xs = xsA := pairwise_val_unique n xs xsA hxs_el hxsA_el hxs_pair hxsA_pair hmem_eq
        rcases hbit with h0 | ⟨_, hb⟩
        · cases h0
        · rw [hxs_eq, Nat.add_sub_cancel] at hb
          exact hb
      · intro hbit
        refine ⟨fun b hb => List.eq_of_mem_replicate hb, hFcard, ?_⟩
        obtain ⟨ws, hwsl, hwsR⟩ := hex_ws xsA (fun u hu => (hxsA_iff u).1 hu)
        refine ⟨xsA, ws, hxsA_len, hwsl.trans hxsA_len, hxsA_el, hxsA_pair,
          fun m hm => hwsR m (hxsA_len.symm ▸ hm), Or.inr ⟨by omega, ?_⟩⟩
        simpa only [Nat.add_sub_cancel] using hbit
    -- Reconstructed strings match `xsA`
    have hrec_eq : ∀ (j : ℕ) (hj : j < F.card),
        (List.ofFn fun i : Fin n =>
          T (List.replicate (Nat.pair (Nat.pair n F.card) (Nat.pair (j + 1) i.val)) true)) =
        xsA[j]?.getD [] := by
      intro j hj
      have hj' : j < xsA.length := hxsA_len.symm ▸ hj
      have hget : xsA[j]?.getD [] = xsA[j] := by simp [List.getElem?_eq_getElem hj']
      have hlen_j : xsA[j].length = n := hxsA_el xsA[j] (List.getElem_mem hj')
      refine List.ext_getElem (by simp [hget, hlen_j]) fun i hi1 hi2 => ?_
      have hi_n : i < n := by simpa using hi1
      simp only [List.getElem_ofFn, hT_bit j hj ⟨i, hi_n⟩, hget]
      simp [List.getElem?_eq_getElem (hlen_j.symm ▸ hi_n)]
    -- Conclude pointwise equality with `S x`
    dsimp only
    rw [hcn_eq, Bool.eq_iff_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨j, hj, hx_eq⟩
      rw [List.mem_range] at hj
      rw [hrec_eq j hj] at hx_eq
      have hj' : j < xsA.length := hxsA_len.symm ▸ hj
      have hmem_x : x ∈ xsA := by
        rw [hx_eq, show xsA[j]?.getD [] = xsA[j] by simp [List.getElem?_eq_getElem hj']]
        exact List.getElem_mem hj'
      exact ((hxsA_iff x).1 hmem_x).2
    · intro hSx
      have hmem_x : x ∈ xsA := (hxsA_iff x).2 ⟨rfl, hSx⟩
      obtain ⟨j, hj, hxj⟩ := List.getElem_of_mem hmem_x
      have hjF : j < F.card := hxsA_len ▸ hj
      refine ⟨j, List.mem_range.mpr hjF, ?_⟩
      rw [hrec_eq j hjF]
      simp [List.getElem?_eq_getElem hj, hxj]
  rw [hSeq] at hS'P
  exact hSnotP hS'P

end OMA.R_ComplexityTheory_P_ne_NP_R16_H3_R1_H4_R1
