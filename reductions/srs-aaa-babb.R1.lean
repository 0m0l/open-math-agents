import OMAStatements.S_srs_aaa_babb
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# All-Width Normalized First-Return and Mod-3 Multiplicity Reduction for srs-aaa-babb

Reduces termination of the two-rule string rewriting system
`aaa -> empty`, `babb -> abbba` (`OMA.S_srs_aaa_babb.main`) to two all-width
hypotheses (`H1` and `H2`) on normalized `1000`-first-return cycles of the
length-preserving ternary gap-residue system `R3`:

1. Gap-residue quotient `R3`: mapping each binary word to its list of `0`-run
   lengths modulo `3` leaves `aaa -> empty` invariant while strictly decreasing
   word length, and turns `babb -> abbba` into the length-preserving ternary
   rewrite `(x, 1, 0, y) -> (x + 1, 0, 0, y + 1)` in `Fin 3`. By finiteness of
   `Fin N -> Fin 3`, any infinite derivation yields a finite directed cycle in `R3`.
2. Active-span trimming and exact mod-3 firing conservation: restricting to the
   active span `[L .. R + 1]` while tracking the left exterior gap `L - 1`
   preserves periodicity and inductively forces `3 ∣ f_j` at every site `j`.
3. Commutation and bubble-sort normalization: firings at distance at least `3`
   commute; swapping `pos (t + 1) >= pos t + 3` on `3 * 3^m + 1` periods strictly
   decreases `sum t * pos t`, and Pigeonhole on `(ext, state)` at `0`-firings
   extracts a normalized cycle with `pos 0 = 0`, `pos ((t + 1) % p) <= pos t + 2`,
   and `3 ∣ f_j` for every site `j`.
4. Forced `1000`-prefix and viable-suffix invariant: every `0`-firing in a
   normalized cycle forces `5 <= m`, prefix `[1, 0, 0, 0]`, and suffix starting
   with `[2]` or `[0, 0]`.

Since every site fires a multiple of `3` times, any normalized cycle satisfies
either `forall j, f_j <= 6` (ruled out by `H1`) or `exists j, 9 <= f_j`
(ruled out by `H2`).
-/

namespace OMA.R_srs_aaa_babb_R1

/-- All-width low-multiplicity exclusion: no normalized `1000`-first-return `R3`
cycle of any width has every site firing a multiple of `3` times with at most
`6` firings per site. -/
def H1 : Prop :=
  ¬ ∃ (m p : ℕ) (w : ℕ → Fin m → Fin 3) (pos : ℕ → ℕ),
    5 ≤ m ∧ 0 < p ∧ w p = w 0 ∧ pos 0 = 0 ∧
    (∀ t, t < p → pos t + 1 < m ∧
      (∀ i : Fin m, i.1 = pos t → w t i = 1) ∧
      (∀ i : Fin m, i.1 = pos t + 1 → w t i = 0) ∧
      (∀ i : Fin m, w (t + 1) i =
        if i.1 = pos t ∨ i.1 = pos t + 1 then 0
        else if i.1 + 1 = pos t ∨ i.1 = pos t + 2 then w t i + 1
        else w t i)) ∧
    (∀ t, t < p → pos ((t + 1) % p) ≤ pos t + 2) ∧
    (∀ t, t < p → pos t = 0 →
      (∀ i : Fin m, (i.1 = 0 → w t i = 1) ∧ ((i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3) → w t i = 0)) ∧
      ((∃ i : Fin m, i.1 = 4 ∧ w t i = 2) ∨
       (∃ i j : Fin m, i.1 = 4 ∧ j.1 = 5 ∧ w t i = 0 ∧ w t j = 0))) ∧
    (∀ j : ℕ, 3 ∣ ((Finset.range p).filter (fun t => pos t = j)).card) ∧
    (∀ j : ℕ, ((Finset.range p).filter (fun t => pos t = j)).card ≤ 6)

/-- Open high-multiplicity frontier: no normalized `1000`-first-return `R3` cycle
of any width has every site firing a multiple of `3` times with some site firing
at least `9` times. -/
def H2 : Prop :=
  ¬ ∃ (m p : ℕ) (w : ℕ → Fin m → Fin 3) (pos : ℕ → ℕ),
    5 ≤ m ∧ 0 < p ∧ w p = w 0 ∧ pos 0 = 0 ∧
    (∀ t, t < p → pos t + 1 < m ∧
      (∀ i : Fin m, i.1 = pos t → w t i = 1) ∧
      (∀ i : Fin m, i.1 = pos t + 1 → w t i = 0) ∧
      (∀ i : Fin m, w (t + 1) i =
        if i.1 = pos t ∨ i.1 = pos t + 1 then 0
        else if i.1 + 1 = pos t ∨ i.1 = pos t + 2 then w t i + 1
        else w t i)) ∧
    (∀ t, t < p → pos ((t + 1) % p) ≤ pos t + 2) ∧
    (∀ t, t < p → pos t = 0 →
      (∀ i : Fin m, (i.1 = 0 → w t i = 1) ∧ ((i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3) → w t i = 0)) ∧
      ((∃ i : Fin m, i.1 = 4 ∧ w t i = 2) ∨
       (∃ i j : Fin m, i.1 = 4 ∧ j.1 = 5 ∧ w t i = 0 ∧ w t j = 0))) ∧
    (∀ j : ℕ, 3 ∣ ((Finset.range p).filter (fun t => pos t = j)).card) ∧
    (∃ j : ℕ, 9 ≤ ((Finset.range p).filter (fun t => pos t = j)).card)

section

private lemma fin3_add_three (x : Fin 3) : x + 1 + 1 + 1 = x := by
  rcases x with ⟨v, hv⟩
  have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases hv' with rfl | rfl | rfl <;> rfl

private lemma fin3_add_one_eq_one {x : Fin 3} (h : x + 1 = 1) : x = 0 := by
  rcases x with ⟨v, hv⟩
  have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases hv' with rfl | rfl | rfl <;> simp_all

private lemma fin3_add_one_eq_zero {x : Fin 3} (h : x + 1 = 0) : x = 2 := by
  rcases x with ⟨v, hv⟩
  have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases hv' with rfl | rfl | rfl <;> simp_all

private lemma fin3_add_one_val (x : Fin 3) : (x + 1).1 = (x.1 + 1) % 3 := by
  rcases x with ⟨v, hv⟩
  have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases hv' with rfl | rfl | rfl <;> rfl

private lemma infinite_step_to_r3_cycle
    (f : ℕ → OMA.S_srs_aaa_babb.Word)
    (hf : ∀ n, OMA.S_srs_aaa_babb.Step (f n) (f (n + 1))) :
    ∃ (N p : ℕ) (g : ℕ → Fin N → Fin 3) (pos : ℕ → ℕ),
      0 < p ∧ g p = g 0 ∧
      (∀ t, t < p → 1 ≤ pos t ∧ pos t + 2 < N ∧
        (∀ i : Fin N, i.1 = pos t → g t i = 1) ∧
        (∀ i : Fin N, i.1 = pos t + 1 → g t i = 0) ∧
        (∀ i : Fin N, g (t + 1) i =
          if i.1 = pos t ∨ i.1 = pos t + 1 then 0
          else if i.1 + 1 = pos t ∨ i.1 = pos t + 2 then g t i + 1
          else g t i)) := by
  let encStep : Fin 2 → List (Fin 3) → List (Fin 3) := fun c acc =>
    if c = 1 then (0 : Fin 3) :: acc
    else match acc with
      | [] => [1]
      | x :: xs => (x + 1) :: xs
  let enc : List (Fin 2) → List (Fin 3) := fun w => w.foldr encStep [0]
  have h_ne : ∀ w : List (Fin 2), enc w ≠ [] := by
    intro w
    induction w with
    | nil => simp [enc]
    | cons c ws ih =>
      show encStep c (enc ws) ≠ []
      dsimp only [encStep]
      split_ifs
      · simp
      · cases h : enc ws with
        | nil => simp
        | cons x xs => simp
  have h_app : ∀ u v : List (Fin 2), enc (u ++ v) = u.foldr encStep (enc v) := by
    intro u v
    exact List.foldr_append
  have h_rule1_nil : ∀ v : List (Fin 2), enc ([0, 0, 0] ++ v) = enc v := by
    intro v
    cases hv : enc v with
    | nil => exact absurd hv (h_ne v)
    | cons x xs =>
      have h0 : (0 : Fin 2) ≠ 1 := by decide
      rw [h_app, hv]
      simp only [List.foldr_cons, List.foldr_nil, encStep, h0, ↓reduceIte]
      rw [fin3_add_three]
  have h_rule1 : ∀ u v : List (Fin 2), enc (u ++ [0, 0, 0] ++ v) = enc (u ++ v) := by
    intro u v
    rw [List.append_assoc, h_app, h_rule1_nil, ← h_app]
  have h_lift : ∀ (u : List (Fin 2)) (x y : Fin 3) (ys : List (Fin 3)),
      ∃ (pre : List (Fin 3)) (z : Fin 3),
        u.foldr encStep (x :: 1 :: 0 :: y :: ys) = pre ++ z :: 1 :: 0 :: y :: ys ∧
        u.foldr encStep ((x + 1) :: 0 :: 0 :: (y + 1) :: ys) =
          pre ++ (z + 1) :: 0 :: 0 :: (y + 1) :: ys := by
    intro u
    induction u with
    | nil =>
      intro x y ys
      exact ⟨[], x, rfl, rfl⟩
    | cons c us ih =>
      intro x y ys
      rcases ih x y ys with ⟨pre, z, h1, h2⟩
      simp only [List.foldr_cons, h1, h2]
      by_cases hc : c = 1
      · refine ⟨(0 : Fin 3) :: pre, z, ?_, ?_⟩ <;> simp [encStep, hc]
      · cases pre with
        | nil =>
          refine ⟨[], z + 1, ?_, ?_⟩ <;> simp [encStep, hc]
        | cons p ps =>
          refine ⟨(p + 1) :: ps, z, ?_, ?_⟩ <;> simp [encStep, hc]
  have h_rule2 : ∀ u v : List (Fin 2),
      ∃ j : ℕ, 1 ≤ j ∧ j + 2 < (enc (u ++ [1, 0, 1, 1] ++ v)).length ∧
        (enc (u ++ [0, 1, 1, 1, 0] ++ v)).length = (enc (u ++ [1, 0, 1, 1] ++ v)).length ∧
        (∀ i : ℕ, (hi : i < (enc (u ++ [1, 0, 1, 1] ++ v)).length) →
          (i = j → (enc (u ++ [1, 0, 1, 1] ++ v))[i]'hi = 1) ∧
          (i = j + 1 → (enc (u ++ [1, 0, 1, 1] ++ v))[i]'hi = 0) ∧
          ∀ hi' : i < (enc (u ++ [0, 1, 1, 1, 0] ++ v)).length,
            (enc (u ++ [0, 1, 1, 1, 0] ++ v))[i]'hi' =
              if i = j ∨ i = j + 1 then 0
              else if i + 1 = j ∨ i = j + 2 then (enc (u ++ [1, 0, 1, 1] ++ v))[i]'hi + 1
              else (enc (u ++ [1, 0, 1, 1] ++ v))[i]'hi) := by
    intro u v
    cases hv : enc v with
    | nil => exact absurd hv (h_ne v)
    | cons y ys =>
      have h0 : (0 : Fin 2) ≠ 1 := by decide
      have hl0 : enc ([1, 0, 1, 1] ++ v) = (0 : Fin 3) :: 1 :: 0 :: y :: ys := by
        rw [h_app, hv]
        simp [encStep, h0]
      have hr0 : enc ([0, 1, 1, 1, 0] ++ v) = ((0 : Fin 3) + 1) :: 0 :: 0 :: (y + 1) :: ys := by
        rw [h_app, hv]
        simp [encStep, h0]
      rcases h_lift u 0 y ys with ⟨pre, z, hL, hR⟩
      have hLHS : enc (u ++ [1, 0, 1, 1] ++ v) = pre ++ z :: 1 :: 0 :: y :: ys := by
        rw [List.append_assoc, h_app, hl0, hL]
      have hRHS : enc (u ++ [0, 1, 1, 1, 0] ++ v) = pre ++ (z + 1) :: 0 :: 0 :: (y + 1) :: ys := by
        rw [List.append_assoc, h_app, hr0, hR]
      refine ⟨pre.length + 1, by omega, ?_, ?_, ?_⟩
      · rw [hLHS]; simp; omega
      · rw [hLHS, hRHS]; simp
      · intro i hi
        have hiL : i < (pre ++ z :: 1 :: 0 :: y :: ys).length := by rwa [← hLHS]
        have getL : (enc (u ++ [1, 0, 1, 1] ++ v))[i]'hi =
            (pre ++ z :: 1 :: 0 :: y :: ys)[i]'hiL := by
          simp only [hLHS]
        refine ⟨?_, ?_, ?_⟩
        · intro hij
          rw [getL]
          subst hij
          rw [List.getElem_append_right (by omega)]
          have hsub1 : pre.length + 1 - pre.length = 1 := by omega
          simp only [hsub1, List.getElem_cons_succ, List.getElem_cons_zero]
        · intro hij
          rw [getL]
          subst hij
          rw [List.getElem_append_right (by omega)]
          have hsub2 : pre.length + 1 + 1 - pre.length = 2 := by omega
          simp only [hsub2, List.getElem_cons_succ, List.getElem_cons_zero]
        · intro hi'
          have hiR : i < (pre ++ (z + 1) :: 0 :: 0 :: (y + 1) :: ys).length := by rwa [← hRHS]
          have getR : (enc (u ++ [0, 1, 1, 1, 0] ++ v))[i]'hi' =
              (pre ++ (z + 1) :: 0 :: 0 :: (y + 1) :: ys)[i]'hiR := by
            simp only [hRHS]
          rw [getL, getR]
          by_cases hlt : i < pre.length
          · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
            have h1 : ¬ (i = pre.length + 1 ∨ i = pre.length + 1 + 1) := by omega
            have h2 : ¬ (i + 1 = pre.length + 1 ∨ i = pre.length + 1 + 2) := by omega
            simp only [h1, h2, ↓reduceIte]
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            by_cases h0i : i = pre.length
            · subst h0i
              have h1 : ¬ (pre.length = pre.length + 1 ∨ pre.length = pre.length + 1 + 1) := by omega
              have h2 : pre.length + 1 = pre.length + 1 ∨ pre.length = pre.length + 1 + 2 := Or.inl rfl
              rw [if_neg h1, if_pos h2]
              simp only [Nat.sub_self, List.getElem_cons_zero]
            · by_cases h1i : i = pre.length + 1
              · subst h1i
                have hsub1 : pre.length + 1 - pre.length = 1 := by omega
                have hc1 : pre.length + 1 = pre.length + 1 ∨ pre.length + 1 = pre.length + 1 + 1 := Or.inl rfl
                rw [if_pos hc1]
                simp only [hsub1, List.getElem_cons_succ, List.getElem_cons_zero]
              · by_cases h2i : i = pre.length + 2
                · subst h2i
                  have hsub2 : pre.length + 2 - pre.length = 2 := by omega
                  have hc1 : pre.length + 2 = pre.length + 1 ∨ pre.length + 2 = pre.length + 1 + 1 :=
                    Or.inr (by omega)
                  rw [if_pos hc1]
                  simp only [hsub2, List.getElem_cons_succ, List.getElem_cons_zero]
                · by_cases h3i : i = pre.length + 3
                  · subst h3i
                    have hsub3 : pre.length + 3 - pre.length = 3 := by omega
                    have hc1 : ¬ (pre.length + 3 = pre.length + 1 ∨ pre.length + 3 = pre.length + 1 + 1) := by omega
                    have hc2 : pre.length + 3 + 1 = pre.length + 1 ∨ pre.length + 3 = pre.length + 1 + 2 :=
                      Or.inr (by omega)
                    rw [if_neg hc1, if_pos hc2]
                    simp only [hsub3, List.getElem_cons_succ, List.getElem_cons_zero]
                  · have hge : pre.length + 4 ≤ i := by omega
                    have hsub : i - pre.length = (i - (pre.length + 4)) + 4 := by omega
                    have hc1 : ¬ (i = pre.length + 1 ∨ i = pre.length + 1 + 1) := by omega
                    have hc2 : ¬ (i + 1 = pre.length + 1 ∨ i = pre.length + 1 + 2) := by omega
                    simp only [hc1, hc2, ↓reduceIte]
                    have hidx : i - (pre.length + 4) < ys.length := by
                      simp only [List.length_append, List.length_cons] at hiL
                      omega
                    have hget1 : (z :: 1 :: 0 :: y :: ys)[i - pre.length]'(by
                        simp only [List.length_append, List.length_cons] at hiL ⊢; omega) =
                        ys[i - (pre.length + 4)]'hidx := by
                      simp only [hsub, List.getElem_cons_succ]
                    have hget2 : ((z + 1) :: 0 :: 0 :: (y + 1) :: ys)[i - pre.length]'(by
                        simp only [List.length_append, List.length_cons] at hiR ⊢; omega) =
                        ys[i - (pre.length + 4)]'hidx := by
                      simp only [hsub, List.getElem_cons_succ]
                    rw [hget1, hget2]
  have h_step_class : ∀ n : ℕ,
      (enc (f (n + 1)) = enc (f n) ∧ (f (n + 1)).length + 3 = (f n).length) ∨
      (∃ j : ℕ, 1 ≤ j ∧ j + 2 < (enc (f n)).length ∧
        (enc (f (n + 1))).length = (enc (f n)).length ∧
        ∀ i : ℕ, (hi : i < (enc (f n)).length) →
          (i = j → (enc (f n))[i]'hi = 1) ∧
          (i = j + 1 → (enc (f n))[i]'hi = 0) ∧
          ∀ hi' : i < (enc (f (n + 1))).length,
            (enc (f (n + 1)))[i]'hi' =
              if i = j ∨ i = j + 1 then 0
              else if i + 1 = j ∨ i = j + 2 then (enc (f n))[i]'hi + 1
              else (enc (f n))[i]'hi) := by
    intro n
    rcases hf n with ⟨u, v, l, r, hmem, hs, ht⟩
    simp only [OMA.S_srs_aaa_babb.rules, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      refine ⟨?_, ?_⟩
      · rw [hs, ht, List.append_nil]; exact (h_rule1 u v).symm
      · rw [hs, ht]; simp; omega
    · right
      rw [hs, ht]
      exact h_rule2 u v
  have h_len_const : ∀ n : ℕ, (enc (f n)).length = (enc (f 0)).length := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      rcases h_step_class k with ⟨heq, _⟩ | ⟨_, _, _, hlen, _⟩
      · rw [heq, ih]
      · rw [hlen, ih]
  have h_next_r2 : ∀ n : ℕ, ∃ k : ℕ, n ≤ k ∧ enc (f k) = enc (f n) ∧
      ∃ j : ℕ, 1 ≤ j ∧ j + 2 < (enc (f k)).length ∧
        (enc (f (k + 1))).length = (enc (f k)).length ∧
        ∀ i : ℕ, (hi : i < (enc (f k)).length) →
          (i = j → (enc (f k))[i]'hi = 1) ∧
          (i = j + 1 → (enc (f k))[i]'hi = 0) ∧
          ∀ hi' : i < (enc (f (k + 1))).length,
            (enc (f (k + 1)))[i]'hi' =
              if i = j ∨ i = j + 1 then 0
              else if i + 1 = j ∨ i = j + 2 then (enc (f k))[i]'hi + 1
              else (enc (f k))[i]'hi := by
    intro n
    have haux : ∀ m : ℕ, ∀ n : ℕ, (f n).length = m →
        ∃ k : ℕ, n ≤ k ∧ enc (f k) = enc (f n) ∧
          ∃ j : ℕ, 1 ≤ j ∧ j + 2 < (enc (f k)).length ∧
            (enc (f (k + 1))).length = (enc (f k)).length ∧
            ∀ i : ℕ, (hi : i < (enc (f k)).length) →
              (i = j → (enc (f k))[i]'hi = 1) ∧
              (i = j + 1 → (enc (f k))[i]'hi = 0) ∧
              ∀ hi' : i < (enc (f (k + 1))).length,
                (enc (f (k + 1)))[i]'hi' =
                  if i = j ∨ i = j + 1 then 0
                  else if i + 1 = j ∨ i = j + 2 then (enc (f k))[i]'hi + 1
                  else (enc (f k))[i]'hi := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro n hlen_n
        rcases h_step_class n with ⟨heq, hdrop⟩ | hr2
        · have hlt : (f (n + 1)).length < m := by omega
          rcases ih (f (n + 1)).length hlt (n + 1) rfl with ⟨k, hk, heqk, hr2k⟩
          exact ⟨k, by omega, heqk.trans heq, hr2k⟩
        · exact ⟨n, le_rfl, rfl, hr2⟩
    exact haux (f n).length n rfl
  let idx : ℕ → ℕ := Nat.rec (h_next_r2 0).choose (fun _ prev => (h_next_r2 (prev + 1)).choose)
  have h_idx_r2 : ∀ t : ℕ, ∃ j : ℕ, 1 ≤ j ∧ j + 2 < (enc (f (idx t))).length ∧
      (enc (f (idx t + 1))).length = (enc (f (idx t))).length ∧
      ∀ i : ℕ, (hi : i < (enc (f (idx t))).length) →
        (i = j → (enc (f (idx t)))[i]'hi = 1) ∧
        (i = j + 1 → (enc (f (idx t)))[i]'hi = 0) ∧
        ∀ hi' : i < (enc (f (idx t + 1))).length,
          (enc (f (idx t + 1)))[i]'hi' =
            if i = j ∨ i = j + 1 then 0
            else if i + 1 = j ∨ i = j + 2 then (enc (f (idx t)))[i]'hi + 1
            else (enc (f (idx t)))[i]'hi := by
    intro t
    cases t with
    | zero => exact (h_next_r2 0).choose_spec.2.2
    | succ t => exact (h_next_r2 (idx t + 1)).choose_spec.2.2
  have h_idx_link : ∀ t : ℕ, enc (f (idx (t + 1))) = enc (f (idx t + 1)) := by
    intro t
    exact (h_next_r2 (idx t + 1)).choose_spec.2.1
  let N : ℕ := (enc (f 0)).length
  let G : ℕ → Fin N → Fin 3 := fun t i =>
    (enc (f (idx t)))[i.1]'(by rw [h_len_const]; exact i.2)
  let P : ℕ → ℕ := fun t => (h_idx_r2 t).choose
  have hG_step : ∀ t : ℕ, 1 ≤ P t ∧ P t + 2 < N ∧
      (∀ i : Fin N, i.1 = P t → G t i = 1) ∧
      (∀ i : Fin N, i.1 = P t + 1 → G t i = 0) ∧
      (∀ i : Fin N, G (t + 1) i =
        if i.1 = P t ∨ i.1 = P t + 1 then 0
        else if i.1 + 1 = P t ∨ i.1 = P t + 2 then G t i + 1
        else G t i) := by
    intro t
    have hs := (h_idx_r2 t).choose_spec
    refine ⟨hs.1, by dsimp only [N]; rw [← h_len_const (idx t)]; exact hs.2.1, ?_, ?_, ?_⟩
    · intro i hi
      exact (hs.2.2.2 i.1 (by rw [h_len_const]; exact i.2)).1 hi
    · intro i hi
      exact (hs.2.2.2 i.1 (by rw [h_len_const]; exact i.2)).2.1 hi
    · intro i
      have hlink := h_idx_link t
      have hget : G (t + 1) i =
          (enc (f (idx t + 1)))[i.1]'(by rw [h_len_const]; exact i.2) := by
        dsimp only [G]
        simp only [hlink]
      rw [hget]
      exact (hs.2.2.2 i.1 (by rw [h_len_const]; exact i.2)).2.2 (by rw [h_len_const]; exact i.2)
  rcases Finite.exists_ne_map_eq_of_infinite G with ⟨a, b, hab, hGab⟩
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine ⟨N, b - a, fun t => G (a + t), fun t => P (a + t), by omega, ?_, ?_⟩
    · dsimp only
      have : a + (b - a) = b := by omega
      rw [this, Nat.add_zero, hGab.symm]
    · intro t _
      dsimp only
      have h := hG_step (a + t)
      have hadd : a + (t + 1) = a + t + 1 := by omega
      rw [hadd]
      exact h
  · refine ⟨N, a - b, fun t => G (b + t), fun t => P (b + t), by omega, ?_, ?_⟩
    · dsimp only
      have : b + (a - b) = a := by omega
      rw [this, Nat.add_zero, hGab]
    · intro t _
      dsimp only
      have h := hG_step (b + t)
      have hadd : b + (t + 1) = b + t + 1 := by omega
      rw [hadd]
      exact h

private lemma r3_cycle_trim_to_ext_interior
    (N p : ℕ) (g : ℕ → Fin N → Fin 3) (pos : ℕ → ℕ)
    (hp : 0 < p) (hcyc : g p = g 0)
    (hstep : ∀ t, t < p → 1 ≤ pos t ∧ pos t + 2 < N ∧
      (∀ i : Fin N, i.1 = pos t → g t i = 1) ∧
      (∀ i : Fin N, i.1 = pos t + 1 → g t i = 0) ∧
      (∀ i : Fin N, g (t + 1) i =
        if i.1 = pos t ∨ i.1 = pos t + 1 then 0
        else if i.1 + 1 = pos t ∨ i.1 = pos t + 2 then g t i + 1
        else g t i)) :
    ∃ (m : ℕ) (E : ℕ → Fin 3) (W : ℕ → Fin m → Fin 3) (pos' : ℕ → ℕ),
      2 ≤ m ∧ W p = W 0 ∧ E p = E 0 ∧ (∃ t0, t0 < p ∧ pos' t0 = 0) ∧
      (∀ t, t < p → pos' t + 1 < m ∧
        (∀ i : Fin m, i.1 = pos' t → W t i = 1) ∧
        (∀ i : Fin m, i.1 = pos' t + 1 → W t i = 0) ∧
        (∀ i : Fin m, W (t + 1) i =
          if i.1 = pos' t ∨ i.1 = pos' t + 1 then 0
          else if i.1 + 1 = pos' t ∨ i.1 = pos' t + 2 then W t i + 1
          else W t i) ∧
        E (t + 1) = if pos' t = 0 then E t + 1 else E t) := by
  let S : Finset ℕ := (Finset.range p).image pos
  have hSne : S.Nonempty := ⟨pos 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp, rfl⟩⟩
  let L : ℕ := S.min' hSne
  let R : ℕ := S.max' hSne
  have hL_mem : L ∈ S := Finset.min'_mem S hSne
  have hR_mem : R ∈ S := Finset.max'_mem S hSne
  rcases Finset.mem_image.mp hL_mem with ⟨tL, htL, hposL⟩
  rcases Finset.mem_image.mp hR_mem with ⟨tR, htR, hposR⟩
  have htL' : tL < p := Finset.mem_range.mp htL
  have htR' : tR < p := Finset.mem_range.mp htR
  have hL_ge : 1 ≤ L := by rw [← hposL]; exact (hstep tL htL').1
  have hR_lt : R + 2 < N := by rw [← hposR]; exact (hstep tR htR').2.1
  have hLR : L ≤ R := Finset.min'_le S R hR_mem
  have h_bounds : ∀ t, t < p → L ≤ pos t ∧ pos t ≤ R := by
    intro t ht
    have hm : pos t ∈ S := Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, rfl⟩
    exact ⟨Finset.min'_le S (pos t) hm, Finset.le_max' S (pos t) hm⟩
  let m : ℕ := R - L + 2
  have hm_ge : 2 ≤ m := by omega
  have hL1_lt : L - 1 < N := by omega
  let E : ℕ → Fin 3 := fun t => g t ⟨L - 1, hL1_lt⟩
  let W : ℕ → Fin m → Fin 3 := fun t i => g t ⟨L + i.1, by omega⟩
  let pos' : ℕ → ℕ := fun t => pos t - L
  refine ⟨m, E, W, pos', hm_ge, ?_, ?_, ⟨tL, htL', by dsimp only [pos']; omega⟩, ?_⟩
  · funext i; dsimp only [W]; rw [hcyc]
  · dsimp only [E]; rw [hcyc]
  · intro t ht
    have hb := h_bounds t ht
    have hs := hstep t ht
    refine ⟨by dsimp only [pos', m]; omega, ?_, ?_, ?_, ?_⟩
    · intro i hi
      exact hs.2.2.1 ⟨L + i.1, by omega⟩ (by dsimp only [pos'] at hi ⊢; omega)
    · intro i hi
      exact hs.2.2.2.1 ⟨L + i.1, by omega⟩ (by dsimp only [pos'] at hi ⊢; omega)
    · intro i
      have hupd := hs.2.2.2.2 ⟨L + i.1, by omega⟩
      dsimp only [W, pos'] at hupd ⊢
      have hc1 : (L + i.1 = pos t ∨ L + i.1 = pos t + 1) ↔
          (i.1 = pos t - L ∨ i.1 = pos t - L + 1) := by omega
      have hc2 : (L + i.1 + 1 = pos t ∨ L + i.1 = pos t + 2) ↔
          (i.1 + 1 = pos t - L ∨ i.1 = pos t - L + 2) := by omega
      simp only [hc1, hc2] at hupd
      exact hupd
    · have hupd := hs.2.2.2.2 ⟨L - 1, hL1_lt⟩
      dsimp only [E, pos'] at hupd ⊢
      have hc1 : ¬ (L - 1 = pos t ∨ L - 1 = pos t + 1) := by omega
      have hc2 : (L - 1 + 1 = pos t ∨ L - 1 = pos t + 2) ↔ (pos t - L = 0) := by omega
      simp only [hc1, hc2, ↓reduceIte] at hupd
      exact hupd

private lemma ext_interior_cycle_normalize
    (m p : ℕ) (E : ℕ → Fin 3) (W : ℕ → Fin m → Fin 3) (pos : ℕ → ℕ)
    (hp : 0 < p) (hWcyc : W p = W 0) (hEcyc : E p = E 0)
    (h0ex : ∃ t0, t0 < p ∧ pos t0 = 0)
    (hstep : ∀ t, t < p → pos t + 1 < m ∧
      (∀ i : Fin m, i.1 = pos t → W t i = 1) ∧
      (∀ i : Fin m, i.1 = pos t + 1 → W t i = 0) ∧
      (∀ i : Fin m, W (t + 1) i =
        if i.1 = pos t ∨ i.1 = pos t + 1 then 0
        else if i.1 + 1 = pos t ∨ i.1 = pos t + 2 then W t i + 1
        else W t i) ∧
      E (t + 1) = if pos t = 0 then E t + 1 else E t) :
    ∃ (q : ℕ) (E' : ℕ → Fin 3) (W' : ℕ → Fin m → Fin 3) (J : ℕ → ℕ),
      0 < q ∧ W' q = W' 0 ∧ E' q = E' 0 ∧ J 0 = 0 ∧
      (∀ t, t < q → J t + 1 < m ∧
        (∀ i : Fin m, i.1 = J t → W' t i = 1) ∧
        (∀ i : Fin m, i.1 = J t + 1 → W' t i = 0) ∧
        (∀ i : Fin m, W' (t + 1) i =
          if i.1 = J t ∨ i.1 = J t + 1 then 0
          else if i.1 + 1 = J t ∨ i.1 = J t + 2 then W' t i + 1
          else W' t i) ∧
        E' (t + 1) = if J t = 0 then E' t + 1 else E' t) ∧
      (∀ t, t < q → J ((t + 1) % q) ≤ J t + 2) := by
  let K : ℕ := Fintype.card (Fin 3 × (Fin m → Fin 3)) + 1
  let P : ℕ := K * p
  let E0 : ℕ → Fin 3 := fun t => E (t % p)
  let W0 : ℕ → Fin m → Fin 3 := fun t => W (t % p)
  let J0 : ℕ → ℕ := fun t => pos (t % p)
  have h_unroll_step : ∀ t : ℕ, t < P → J0 t + 1 < m ∧
      (∀ i : Fin m, i.1 = J0 t → W0 t i = 1) ∧
      (∀ i : Fin m, i.1 = J0 t + 1 → W0 t i = 0) ∧
      (∀ i : Fin m, W0 (t + 1) i =
        if i.1 = J0 t ∨ i.1 = J0 t + 1 then 0
        else if i.1 + 1 = J0 t ∨ i.1 = J0 t + 2 then W0 t i + 1
        else W0 t i) ∧
      E0 (t + 1) = if J0 t = 0 then E0 t + 1 else E0 t := by
    intro t _
    have hmod : t % p < p := Nat.mod_lt t hp
    have hs := hstep (t % p) hmod
    have hnextW : W0 (t + 1) = W (t % p + 1) := by
      dsimp only [W0]
      have h1 : (t + 1) % p = (t % p + 1) % p := by
        simp only [Nat.add_mod, Nat.mod_mod]
      by_cases hlast : t % p + 1 < p
      · rw [h1, Nat.mod_eq_of_lt hlast]
      · have hlast' : t % p + 1 = p := by omega
        rw [h1, hlast', Nat.mod_self, hWcyc]
    have hnextE : E0 (t + 1) = E (t % p + 1) := by
      dsimp only [E0]
      have h1 : (t + 1) % p = (t % p + 1) % p := by
        simp only [Nat.add_mod, Nat.mod_mod]
      by_cases hlast : t % p + 1 < p
      · rw [h1, Nat.mod_eq_of_lt hlast]
      · have hlast' : t % p + 1 = p := by omega
        rw [h1, hlast', Nat.mod_self, hEcyc]
    refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_, ?_⟩
    · intro i; rw [hnextW]; exact hs.2.2.2.1 i
    · rw [hnextE]; exact hs.2.2.2.2
  have h_zero_count : K ≤ ((Finset.range P).filter (fun t => J0 t = 0)).card := by
    rcases h0ex with ⟨t0, ht0, hpos0⟩
    let inj : ℕ → ℕ := fun r => r * p + t0
    have hsub : (Finset.range K).image inj ⊆ (Finset.range P).filter (fun t => J0 t = 0) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
      have hr' : r < K := Finset.mem_range.mp hr
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
      · dsimp only [inj, P]
        have hmul : (r + 1) * p ≤ K * p := Nat.mul_le_mul_right p hr'
        have hexp : (r + 1) * p = r * p + p := Nat.add_mul r 1 p |>.trans (by simp)
        omega
      · dsimp only [J0, inj]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ht0, hpos0]
    have hcard : ((Finset.range K).image inj).card = K := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range K
      · intro r1 r2 heq
        dsimp only [inj] at heq
        have : r1 * p = r2 * p := by omega
        exact Nat.eq_of_mul_eq_mul_right hp this
    calc
      K = ((Finset.range K).image inj).card := hcard.symm
      _ ≤ ((Finset.range P).filter (fun t => J0 t = 0)).card := Finset.card_le_card hsub
  have h_bubble : ∀ (φ : ℕ) (Ec : ℕ → Fin 3) (Wc : ℕ → Fin m → Fin 3) (Jc : ℕ → ℕ),
      ((Finset.range P).sum (fun t => t * Jc t)) = φ →
      K ≤ ((Finset.range P).filter (fun t => Jc t = 0)).card →
      (∀ t, t < P → Jc t + 1 < m ∧
        (∀ i : Fin m, i.1 = Jc t → Wc t i = 1) ∧
        (∀ i : Fin m, i.1 = Jc t + 1 → Wc t i = 0) ∧
        (∀ i : Fin m, Wc (t + 1) i =
          if i.1 = Jc t ∨ i.1 = Jc t + 1 then 0
          else if i.1 + 1 = Jc t ∨ i.1 = Jc t + 2 then Wc t i + 1
          else Wc t i) ∧
        Ec (t + 1) = if Jc t = 0 then Ec t + 1 else Ec t) →
      ∃ (Ef : ℕ → Fin 3) (Wf : ℕ → Fin m → Fin 3) (Jf : ℕ → ℕ),
        K ≤ ((Finset.range P).filter (fun t => Jf t = 0)).card ∧
        (∀ t, t < P → Jf t + 1 < m ∧
          (∀ i : Fin m, i.1 = Jf t → Wf t i = 1) ∧
          (∀ i : Fin m, i.1 = Jf t + 1 → Wf t i = 0) ∧
          (∀ i : Fin m, Wf (t + 1) i =
            if i.1 = Jf t ∨ i.1 = Jf t + 1 then 0
            else if i.1 + 1 = Jf t ∨ i.1 = Jf t + 2 then Wf t i + 1
            else Wf t i) ∧
          Ef (t + 1) = if Jf t = 0 then Ef t + 1 else Ef t) ∧
        (∀ t, t + 1 < P → Jf (t + 1) ≤ Jf t + 2) := by
    intro φ
    induction φ using Nat.strong_induction_on with
    | h φ ih =>
      intro Ec Wc Jc hφ hK hst
      by_cases hnorm : ∀ t, t + 1 < P → Jc (t + 1) ≤ Jc t + 2
      · exact ⟨Ec, Wc, Jc, hK, hst, hnorm⟩
      · have hex : ∃ t, t + 1 < P ∧ Jc t + 3 ≤ Jc (t + 1) := by
          by_contra hnone
          apply hnorm
          intro t ht
          by_contra hgt
          exact hnone ⟨t, ht, by omega⟩
        rcases hex with ⟨t0, ht0P, hgap⟩
        let a : ℕ := Jc t0
        let b : ℕ := Jc (t0 + 1)
        have hst0 := hst t0 (by omega)
        have hst1 := hst (t0 + 1) ht0P
        let J' : ℕ → ℕ := fun s => if s = t0 then b else if s = t0 + 1 then a else Jc s
        let E' : ℕ → Fin 3 := fun s => if s = t0 + 1 then Ec t0 else Ec s
        let Wmid : Fin m → Fin 3 := fun i =>
          if i.1 = b ∨ i.1 = b + 1 then 0
          else if i.1 + 1 = b ∨ i.1 = b + 2 then Wc t0 i + 1
          else Wc t0 i
        let W' : ℕ → Fin m → Fin 3 := fun s => if s = t0 + 1 then Wmid else Wc s
        have h_sum_drop :
            (Finset.range P).sum (fun s => s * J' s) + (b - a) =
            (Finset.range P).sum (fun s => s * Jc s) := by
          have hgen : ∀ n : ℕ, t0 + 2 ≤ n →
              (Finset.range n).sum (fun s => s * J' s) + (b - a) =
              (Finset.range n).sum (fun s => s * Jc s) := by
            intro n hn
            induction n with
            | zero => omega
            | succ k ihk =>
              by_cases hbase : k = t0 + 1
              · subst hbase
                have hpref : (Finset.range t0).sum (fun s => s * J' s) =
                    (Finset.range t0).sum (fun s => s * Jc s) := by
                  apply Finset.sum_congr rfl
                  intro s hs
                  have hs' : s < t0 := Finset.mem_range.mp hs
                  dsimp only [J']
                  have h1 : s ≠ t0 := by omega
                  have h2 : s ≠ t0 + 1 := by omega
                  simp [h1, h2]
                rw [Finset.sum_range_succ, Finset.sum_range_succ,
                    Finset.sum_range_succ, Finset.sum_range_succ, hpref]
                have hJt0 : J' t0 = b := by simp only [J', ↓reduceIte]
                have hJt1 : J' (t0 + 1) = a := by
                  dsimp only [J']
                  have hne1 : t0 + 1 ≠ t0 := by omega
                  simp only [hne1, ↓reduceIte]
                rw [hJt0, hJt1]
                change (Finset.range t0).sum (fun s => s * Jc s) + t0 * b + (t0 + 1) * a + (b - a) =
                  (Finset.range t0).sum (fun s => s * Jc s) + t0 * a + (t0 + 1) * b
                have hba : a ≤ b := by omega
                have hmul1 : (t0 + 1) * a = t0 * a + a := by rw [Nat.add_mul, Nat.one_mul]
                have hmul2 : (t0 + 1) * b = t0 * b + b := by rw [Nat.add_mul, Nat.one_mul]
                omega
              · have hk : t0 + 2 ≤ k := by omega
                rw [Finset.sum_range_succ, Finset.sum_range_succ]
                have hJk : J' k = Jc k := by
                  dsimp only [J']
                  have h1 : k ≠ t0 := by omega
                  have h2 : k ≠ t0 + 1 := by omega
                  simp only [h1, h2, ↓reduceIte]
                rw [hJk]
                have := ihk hk
                omega
          exact hgen P (by omega)
        have h_cnt_eq :
            ((Finset.range P).filter (fun s => J' s = 0)).card =
            ((Finset.range P).filter (fun s => Jc s = 0)).card := by
          have hgen : ∀ n : ℕ, t0 + 2 ≤ n →
              ((Finset.range n).filter (fun s => J' s = 0)).card =
              ((Finset.range n).filter (fun s => Jc s = 0)).card := by
            intro n hn
            induction n with
            | zero => omega
            | succ k ihk =>
              by_cases hbase : k = t0 + 1
              · subst hbase
                have hpref : (Finset.range t0).filter (fun s => J' s = 0) =
                    (Finset.range t0).filter (fun s => Jc s = 0) := by
                  apply Finset.filter_congr
                  intro s hs
                  have hs' : s < t0 := Finset.mem_range.mp hs
                  dsimp only [J']
                  have h1 : s ≠ t0 := by omega
                  have h2 : s ≠ t0 + 1 := by omega
                  simp only [h1, h2, ↓reduceIte]
                have hJt0 : J' t0 = b := by simp only [J', ↓reduceIte]
                have hJt1 : J' (t0 + 1) = a := by
                  dsimp only [J']
                  have hne1 : t0 + 1 ≠ t0 := by omega
                  simp only [hne1, ↓reduceIte]
                simp only [Finset.range_add_one, Finset.filter_insert]
                rw [hJt0, hJt1]
                change (if a = 0 then insert (t0 + 1) (if b = 0 then insert t0 ((Finset.range t0).filter (fun s => J' s = 0))
                    else (Finset.range t0).filter (fun s => J' s = 0))
                  else if b = 0 then insert t0 ((Finset.range t0).filter (fun s => J' s = 0))
                  else (Finset.range t0).filter (fun s => J' s = 0)).card =
                  (if b = 0 then insert (t0 + 1) (if a = 0 then insert t0 ((Finset.range t0).filter (fun s => Jc s = 0))
                    else (Finset.range t0).filter (fun s => Jc s = 0))
                  else if a = 0 then insert t0 ((Finset.range t0).filter (fun s => Jc s = 0))
                  else (Finset.range t0).filter (fun s => Jc s = 0)).card
                rw [hpref]
                by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
                · rw [if_pos ha0, if_pos hb0, if_pos hb0, if_pos ha0]
                · rw [if_pos ha0, if_neg hb0, if_neg hb0, if_pos ha0]
                  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem] <;>
                  simp only [Finset.mem_filter, Finset.mem_range] <;> omega
                · rw [if_neg ha0, if_pos hb0, if_pos hb0, if_neg ha0]
                  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem] <;>
                  simp only [Finset.mem_filter, Finset.mem_range] <;> omega
                · rw [if_neg ha0, if_neg hb0, if_neg hb0, if_neg ha0]
              · have hk : t0 + 2 ≤ k := by omega
                have hJk : J' k = Jc k := by
                  dsimp only [J']
                  have h1 : k ≠ t0 := by omega
                  have h2 : k ≠ t0 + 1 := by omega
                  simp only [h1, h2, ↓reduceIte]
                simp only [Finset.range_add_one, Finset.filter_insert, hJk]
                split_ifs with hkz
                · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, ihk hk] <;>
                  simp only [Finset.mem_filter, Finset.mem_range] <;> omega
                · exact ihk hk
          exact hgen P (by omega)
        have hst' : ∀ s, s < P → J' s + 1 < m ∧
            (∀ i : Fin m, i.1 = J' s → W' s i = 1) ∧
            (∀ i : Fin m, i.1 = J' s + 1 → W' s i = 0) ∧
            (∀ i : Fin m, W' (s + 1) i =
              if i.1 = J' s ∨ i.1 = J' s + 1 then 0
              else if i.1 + 1 = J' s ∨ i.1 = J' s + 2 then W' s i + 1
              else W' s i) ∧
            E' (s + 1) = if J' s = 0 then E' s + 1 else E' s := by
          intro s hs
          by_cases hs0 : s = t0
          · rw [hs0]
            have hne01 : t0 ≠ t0 + 1 := by omega
            have hJs : J' t0 = b := by simp only [J', ↓reduceIte]
            have hWs : W' t0 = Wc t0 := by dsimp only [W']; simp only [hne01, ↓reduceIte]
            have hWs1 : W' (t0 + 1) = Wmid := by simp only [W', ↓reduceIte]
            have hEs : E' t0 = Ec t0 := by dsimp only [E']; simp only [hne01, ↓reduceIte]
            have hEs1 : E' (t0 + 1) = Ec t0 := by simp only [E', ↓reduceIte]
            rw [hJs, hWs, hWs1, hEs, hEs1]
            refine ⟨hst1.1, ?_, ?_, ?_, ?_⟩
            · intro i hi
              have h1 := hst1.2.1 i hi
              have h2 := hst0.2.2.2.1 i
              have hc1 : ¬ (i.1 = a ∨ i.1 = a + 1) := by omega
              have hc2 : ¬ (i.1 + 1 = a ∨ i.1 = a + 2) := by omega
              change Wc (t0 + 1) i = if i.1 = a ∨ i.1 = a + 1 then 0
                else if i.1 + 1 = a ∨ i.1 = a + 2 then Wc t0 i + 1 else Wc t0 i at h2
              simp only [hc1, hc2, ↓reduceIte] at h2
              rw [← h2, h1]
            · intro i hi
              have h1 := hst1.2.2.1 i hi
              have h2 := hst0.2.2.2.1 i
              have hc1 : ¬ (i.1 = a ∨ i.1 = a + 1) := by omega
              have hc2 : ¬ (i.1 + 1 = a ∨ i.1 = a + 2) := by omega
              change Wc (t0 + 1) i = if i.1 = a ∨ i.1 = a + 1 then 0
                else if i.1 + 1 = a ∨ i.1 = a + 2 then Wc t0 i + 1 else Wc t0 i at h2
              simp only [hc1, hc2, ↓reduceIte] at h2
              rw [← h2, h1]
            · intro i; rfl
            · have hb0 : b ≠ 0 := by omega
              simp only [hb0, ↓reduceIte]
          · by_cases hs1 : s = t0 + 1
            · rw [hs1]
              have hne10 : t0 + 1 ≠ t0 := by omega
              have hne21 : t0 + 1 + 1 ≠ t0 + 1 := by omega
              have hJs : J' (t0 + 1) = a := by dsimp only [J']; simp only [hne10, ↓reduceIte]
              have hWs : W' (t0 + 1) = Wmid := by simp only [W', ↓reduceIte]
              have hWs1 : W' (t0 + 1 + 1) = Wc (t0 + 1 + 1) := by
                dsimp only [W']; simp only [hne21, ↓reduceIte]
              have hEs : E' (t0 + 1) = Ec t0 := by simp only [E', ↓reduceIte]
              have hEs1 : E' (t0 + 1 + 1) = Ec (t0 + 1 + 1) := by
                dsimp only [E']; simp only [hne21, ↓reduceIte]
              rw [hJs, hWs, hWs1, hEs, hEs1]
              refine ⟨hst0.1, ?_, ?_, ?_, ?_⟩
              · intro i hi
                dsimp only [Wmid]
                have hc1 : ¬ (i.1 = b ∨ i.1 = b + 1) := by omega
                have hc2 : ¬ (i.1 + 1 = b ∨ i.1 = b + 2) := by omega
                simp only [hc1, hc2, ↓reduceIte]
                exact hst0.2.1 i hi
              · intro i hi
                dsimp only [Wmid]
                have hc1 : ¬ (i.1 = b ∨ i.1 = b + 1) := by omega
                have hc2 : ¬ (i.1 + 1 = b ∨ i.1 = b + 2) := by omega
                simp only [hc1, hc2, ↓reduceIte]
                exact hst0.2.2.1 i hi
              · intro i
                have h2 := hst1.2.2.2.1 i
                have h1 := hst0.2.2.2.1 i
                change Wc (t0 + 1 + 1) i = if i.1 = b ∨ i.1 = b + 1 then 0
                  else if i.1 + 1 = b ∨ i.1 = b + 2 then Wc (t0 + 1) i + 1 else Wc (t0 + 1) i at h2
                change Wc (t0 + 1) i = if i.1 = a ∨ i.1 = a + 1 then 0
                  else if i.1 + 1 = a ∨ i.1 = a + 2 then Wc t0 i + 1 else Wc t0 i at h1
                rw [h2, h1]
                dsimp only [Wmid]
                split_ifs <;> first | rfl | omega
              · have hE2 := hst1.2.2.2.2
                have hE1 := hst0.2.2.2.2
                have hb0 : b ≠ 0 := by omega
                change Ec (t0 + 1 + 1) = if b = 0 then Ec (t0 + 1) + 1 else Ec (t0 + 1) at hE2
                change Ec (t0 + 1) = if a = 0 then Ec t0 + 1 else Ec t0 at hE1
                simp only [hb0, ↓reduceIte] at hE2
                rw [hE2, hE1]
            · have hne_s1 : s + 1 ≠ t0 + 1 := by omega
              have hJs : J' s = Jc s := by dsimp only [J']; simp only [hs0, hs1, ↓reduceIte]
              have hWs : W' s = Wc s := by dsimp only [W']; simp only [hs1, ↓reduceIte]
              have hWs1 : W' (s + 1) = Wc (s + 1) := by dsimp only [W']; simp only [hne_s1, ↓reduceIte]
              have hEs : E' s = Ec s := by dsimp only [E']; simp only [hs1, ↓reduceIte]
              have hEs1 : E' (s + 1) = Ec (s + 1) := by dsimp only [E']; simp only [hne_s1, ↓reduceIte]
              rw [hJs, hWs, hWs1, hEs, hEs1]
              exact hst s hs
        have hlt_φ : (Finset.range P).sum (fun s => s * J' s) < φ := by omega
        exact ih ((Finset.range P).sum (fun s => s * J' s)) hlt_φ E' W' J' rfl
          (by rw [h_cnt_eq]; exact hK) hst'
  rcases h_bubble ((Finset.range P).sum (fun t => t * J0 t)) E0 W0 J0 rfl h_zero_count
    h_unroll_step with ⟨Ef, Wf, Jf, hKf, hstf, hnormf⟩
  let S0 : Finset ℕ := (Finset.range P).filter (fun t => Jf t = 0)
  have hcard_lt : (Finset.univ : Finset (Fin 3 × (Fin m → Fin 3))).card < S0.card := by
    rw [Finset.card_univ]
    dsimp only [K, S0] at hKf ⊢
    omega
  rcases Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt
    (fun (t : ℕ) _ => Finset.mem_univ (Ef t, Wf t)) with ⟨t1, ht1, t2, ht2, hne, heq⟩
  have hmem1 := Finset.mem_filter.mp ht1
  have hmem2 := Finset.mem_filter.mp ht2
  have ht1P : t1 < P := Finset.mem_range.mp hmem1.1
  have ht2P : t2 < P := Finset.mem_range.mp hmem2.1
  have hJ1 : Jf t1 = 0 := hmem1.2
  have hJ2 : Jf t2 = 0 := hmem2.2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨t2 - t1, fun s => Ef (t1 + s), fun s => Wf (t1 + s), fun s => Jf (t1 + s),
      by omega, ?_, ?_, by dsimp only; rw [Nat.add_zero]; exact hJ1, ?_, ?_⟩
    · dsimp only
      have : t1 + (t2 - t1) = t2 := by omega
      rw [this, Nat.add_zero]
      exact (Prod.mk.inj heq).2.symm
    · dsimp only
      have : t1 + (t2 - t1) = t2 := by omega
      rw [this, Nat.add_zero]
      exact (Prod.mk.inj heq).1.symm
    · intro s hs
      dsimp only
      have h := hstf (t1 + s) (by omega)
      have hadd : t1 + (s + 1) = t1 + s + 1 := by omega
      rw [hadd]
      exact h
    · intro s hs
      dsimp only
      by_cases hlast : s + 1 < t2 - t1
      · rw [Nat.mod_eq_of_lt hlast]
        have hadd : t1 + (s + 1) = t1 + s + 1 := by omega
        rw [hadd]
        exact hnormf (t1 + s) (by omega)
      · have hlast' : s + 1 = t2 - t1 := by omega
        rw [hlast', Nat.mod_self, Nat.add_zero, hJ1]
        omega
  · refine ⟨t1 - t2, fun s => Ef (t2 + s), fun s => Wf (t2 + s), fun s => Jf (t2 + s),
      by omega, ?_, ?_, by dsimp only; rw [Nat.add_zero]; exact hJ2, ?_, ?_⟩
    · dsimp only
      have : t2 + (t1 - t2) = t1 := by omega
      rw [this, Nat.add_zero]
      exact (Prod.mk.inj heq).2
    · dsimp only
      have : t2 + (t1 - t2) = t1 := by omega
      rw [this, Nat.add_zero]
      exact (Prod.mk.inj heq).1
    · intro s hs
      dsimp only
      have h := hstf (t2 + s) (by omega)
      have hadd : t2 + (s + 1) = t2 + s + 1 := by omega
      rw [hadd]
      exact h
    · intro s hs
      dsimp only
      by_cases hlast : s + 1 < t1 - t2
      · rw [Nat.mod_eq_of_lt hlast]
        have hadd : t2 + (s + 1) = t2 + s + 1 := by omega
        rw [hadd]
        exact hnormf (t2 + s) (by omega)
      · have hlast' : s + 1 = t1 - t2 := by omega
        rw [hlast', Nat.mod_self, Nat.add_zero, hJ2]
        omega

private lemma ext_interior_cycle_mod3_counts
    (m q : ℕ) (E : ℕ → Fin 3) (W : ℕ → Fin m → Fin 3) (J : ℕ → ℕ)
    (hWcyc : W q = W 0) (hEcyc : E q = E 0)
    (hstep : ∀ t, t < q → J t + 1 < m ∧
      (∀ i : Fin m, i.1 = J t → W t i = 1) ∧
      (∀ i : Fin m, i.1 = J t + 1 → W t i = 0) ∧
      (∀ i : Fin m, W (t + 1) i =
        if i.1 = J t ∨ i.1 = J t + 1 then 0
        else if i.1 + 1 = J t ∨ i.1 = J t + 2 then W t i + 1
        else W t i) ∧
      E (t + 1) = if J t = 0 then E t + 1 else E t) :
    ∀ j : ℕ, 3 ∣ ((Finset.range q).filter (fun t => J t = j)).card := by
  have hE_mod : ∀ k, k ≤ q →
      (E k).1 % 3 = ((E 0).1 + ((Finset.range k).filter (fun t => J t = 0)).card) % 3 := by
    intro k hk
    induction k with
    | zero => simp
    | succ r ihr =>
      have hr : r < q := by omega
      have hEr := (hstep r hr).2.2.2.2
      have hih := ihr (by omega)
      have hnot : r ∉ (Finset.range r).filter (fun t => J t = 0) := by
        simp only [Finset.mem_filter, Finset.mem_range]; omega
      simp only [Finset.range_add_one, Finset.filter_insert]
      by_cases hJ0 : J r = 0
      · simp only [hJ0, ↓reduceIte] at hEr ⊢
        rw [hEr, fin3_add_one_val, Finset.card_insert_of_notMem hnot]
        omega
      · simp only [hJ0, ↓reduceIte] at hEr ⊢
        rw [hEr]
        exact hih
  have hdiv0 : 3 ∣ ((Finset.range q).filter (fun t => J t = 0)).card := by
    have h := hE_mod q le_rfl
    rw [hEcyc] at h
    omega
  have hW_mod : ∀ (i : Fin m) (k : ℕ), k ≤ q →
      ((W k i).1 + ((Finset.range k).filter (fun t => J t = i.1)).card) % 3 =
      ((W 0 i).1 + ((Finset.range k).filter (fun t => J t = i.1 + 1)).card +
        if 2 ≤ i.1 then ((Finset.range k).filter (fun t => J t = i.1 - 2)).card else 0) % 3 := by
    intro i k hk
    induction k with
    | zero => simp
    | succ r ihr =>
      have hr : r < q := by omega
      have hs := hstep r hr
      have hih := ihr (by omega)
      have hupd := hs.2.2.2.1 i
      have hnot : ∀ j : ℕ, r ∉ (Finset.range r).filter (fun t => J t = j) := by
        intro j; simp only [Finset.mem_filter, Finset.mem_range]; omega
      simp only [Finset.range_add_one, Finset.filter_insert]
      by_cases h0 : J r = i.1
      · have hW1 : W r i = 1 := hs.2.1 i h0.symm
        have hW1v : (W r i).1 = 1 := by rw [hW1]; rfl
        have hc1 : i.1 = J r ∨ i.1 = J r + 1 := Or.inl h0.symm
        simp only [hc1, ↓reduceIte] at hupd
        have hWnext : (W (r + 1) i).1 = 0 := by rw [hupd]; rfl
        have hne1 : J r ≠ i.1 + 1 := by omega
        rw [hWnext, if_pos h0, if_neg hne1, Finset.card_insert_of_notMem (hnot i.1)]
        by_cases hi2 : 2 ≤ i.1
        · have hne2 : J r ≠ i.1 - 2 := by omega
          simp only [hi2, ↓reduceIte] at hih ⊢
          rw [if_neg hne2]
          omega
        · simp only [hi2, ↓reduceIte] at hih ⊢
          omega
      · by_cases h1 : i.1 = J r + 1
        · have hW0 : W r i = 0 := hs.2.2.1 i h1
          have hW0v : (W r i).1 = 0 := by rw [hW0]; rfl
          have hc1 : i.1 = J r ∨ i.1 = J r + 1 := Or.inr h1
          simp only [hc1, ↓reduceIte] at hupd
          have hWnext : (W (r + 1) i).1 = 0 := by rw [hupd]; rfl
          have hne1 : J r ≠ i.1 + 1 := by omega
          rw [hWnext, if_neg h0, if_neg hne1]
          by_cases hi2 : 2 ≤ i.1
          · have hne2 : J r ≠ i.1 - 2 := by omega
            simp only [hi2, ↓reduceIte] at hih ⊢
            rw [if_neg hne2]
            omega
          · simp only [hi2, ↓reduceIte] at hih ⊢
            omega
        · by_cases h2 : J r = i.1 + 1
          · have hc1 : ¬ (i.1 = J r ∨ i.1 = J r + 1) := by omega
            have hc2 : i.1 + 1 = J r ∨ i.1 = J r + 2 := Or.inl h2.symm
            simp only [hc1, hc2, ↓reduceIte] at hupd
            have hWnext : (W (r + 1) i).1 = ((W r i).1 + 1) % 3 := by
              rw [hupd, fin3_add_one_val]
            rw [hWnext, if_neg h0, if_pos h2, Finset.card_insert_of_notMem (hnot (i.1 + 1))]
            by_cases hi2 : 2 ≤ i.1
            · have hne2 : J r ≠ i.1 - 2 := by omega
              simp only [hi2, ↓reduceIte] at hih ⊢
              rw [if_neg hne2]
              omega
            · simp only [hi2, ↓reduceIte] at hih ⊢
              omega
          · by_cases h3 : i.1 = J r + 2
            · have hi2 : 2 ≤ i.1 := by omega
              have hj2 : J r = i.1 - 2 := by omega
              have hc1 : ¬ (i.1 = J r ∨ i.1 = J r + 1) := by omega
              have hc2 : i.1 + 1 = J r ∨ i.1 = J r + 2 := Or.inr h3
              simp only [hc1, hc2, ↓reduceIte] at hupd
              have hWnext : (W (r + 1) i).1 = ((W r i).1 + 1) % 3 := by
                rw [hupd, fin3_add_one_val]
              simp only [hi2, ↓reduceIte] at hih ⊢
              rw [hWnext, if_neg h0, if_neg h2, if_pos hj2,
                  Finset.card_insert_of_notMem (hnot (i.1 - 2))]
              omega
            · have hc1 : ¬ (i.1 = J r ∨ i.1 = J r + 1) := by omega
              have hc2 : ¬ (i.1 + 1 = J r ∨ i.1 = J r + 2) := by omega
              simp only [hc1, hc2, ↓reduceIte] at hupd
              rw [hupd, if_neg h0, if_neg h2]
              by_cases hi2 : 2 ≤ i.1
              · have hne2 : J r ≠ i.1 - 2 := by omega
                simp only [hi2, ↓reduceIte] at hih ⊢
                rw [if_neg hne2]
                exact hih
              · simp only [hi2, ↓reduceIte] at hih ⊢
                exact hih
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => exact hdiv0
    | succ k =>
      by_cases hkm : k < m
      · have hrel := hW_mod ⟨k, hkm⟩ q le_rfl
        rw [hWcyc] at hrel
        have hdk : 3 ∣ ((Finset.range q).filter (fun t => J t = k)).card := ih k (by omega)
        by_cases hk2 : 2 ≤ k
        · simp only [hk2, ↓reduceIte] at hrel
          have hdk2 : 3 ∣ ((Finset.range q).filter (fun t => J t = k - 2)).card := ih (k - 2) (by omega)
          omega
        · simp only [hk2, ↓reduceIte] at hrel
          omega
      · have hemp : (Finset.range q).filter (fun t => J t = k + 1) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro t ht
          have hlt := (hstep t (Finset.mem_range.mp ht)).1
          omega
        rw [hemp, Finset.card_empty]
        exact Nat.dvd_zero 3

private lemma normalized_cycle_1000_viable
    (m q : ℕ) (W : ℕ → Fin m → Fin 3) (J : ℕ → ℕ)
    (hq : 0 < q) (hWcyc : W q = W 0) (hJ0 : J 0 = 0)
    (hstep : ∀ t, t < q → J t + 1 < m ∧
      (∀ i : Fin m, i.1 = J t → W t i = 1) ∧
      (∀ i : Fin m, i.1 = J t + 1 → W t i = 0) ∧
      (∀ i : Fin m, W (t + 1) i =
        if i.1 = J t ∨ i.1 = J t + 1 then 0
        else if i.1 + 1 = J t ∨ i.1 = J t + 2 then W t i + 1
        else W t i))
    (hnorm : ∀ t, t < q → J ((t + 1) % q) ≤ J t + 2) :
    5 ≤ m ∧
    (∀ t, t < q → J t = 0 →
      (∀ i : Fin m, (i.1 = 0 → W t i = 1) ∧ ((i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3) → W t i = 0)) ∧
      ((∃ i : Fin m, i.1 = 4 ∧ W t i = 2) ∨
       (∃ i j : Fin m, i.1 = 4 ∧ j.1 = 5 ∧ W t i = 0 ∧ W t j = 0))) := by
  have hW_wrap : ∀ t, t < q → W ((t + 1) % q) = W (t + 1) := by
    intro t ht
    by_cases hlast : t + 1 < q
    · rw [Nat.mod_eq_of_lt hlast]
    · have hlast' : t + 1 = q := by omega
      rw [hlast', Nat.mod_self, hWcyc]
  have h1000 : ∀ t, t < q → J t = 0 →
      4 ≤ m ∧ J ((t + 1) % q) = 2 ∧
      ∀ i : Fin m, (i.1 = 0 → W t i = 1) ∧ ((i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3) → W t i = 0) := by
    intro t ht hJt
    have hs0 := hstep t ht
    have ht1 : (t + 1) % q < q := Nat.mod_lt (t + 1) hq
    have hs1 := hstep ((t + 1) % q) ht1
    have hle1 : J ((t + 1) % q) ≤ 2 := by
      have := hnorm t ht; omega
    have hne0 : J ((t + 1) % q) ≠ 0 := by
      intro h0
      have hw1 : W ((t + 1) % q) ⟨0, by omega⟩ = 1 := hs1.2.1 ⟨0, by omega⟩ (by dsimp only; omega)
      rw [hW_wrap t ht] at hw1
      have hw0 := hs0.2.2.2 ⟨0, by omega⟩
      dsimp only at hw0
      simp only [hJt, true_or, ↓reduceIte] at hw0
      rw [hw0] at hw1
      exact absurd hw1 (by decide)
    have hne1 : J ((t + 1) % q) ≠ 1 := by
      intro h1
      have hw1 : W ((t + 1) % q) ⟨1, by omega⟩ = 1 := hs1.2.1 ⟨1, by omega⟩ (by dsimp only; omega)
      rw [hW_wrap t ht] at hw1
      have hw0 := hs0.2.2.2 ⟨1, by omega⟩
      dsimp only at hw0
      simp only [hJt, or_true, ↓reduceIte] at hw0
      rw [hw0] at hw1
      exact absurd hw1 (by decide)
    have hJ1 : J ((t + 1) % q) = 2 := by omega
    have hm4 : 4 ≤ m := by have := hs1.1; omega
    refine ⟨hm4, hJ1, ?_⟩
    intro i
    refine ⟨fun hi0 => hs0.2.1 i (by omega), fun hi => ?_⟩
    rcases hi with hi1 | hi2 | hi3
    · exact hs0.2.2.1 i (by omega)
    · have hw1 : W ((t + 1) % q) i = 1 := hs1.2.1 i (by omega)
      rw [hW_wrap t ht] at hw1
      have hw0 := hs0.2.2.2 i
      have hc1 : ¬ (i.1 = J t ∨ i.1 = J t + 1) := by omega
      have hc2 : i.1 + 1 = J t ∨ i.1 = J t + 2 := Or.inr (by omega)
      simp only [hc1, hc2, ↓reduceIte] at hw0
      rw [hw0] at hw1
      exact fin3_add_one_eq_one hw1
    · have hw1 : W ((t + 1) % q) i = 0 := hs1.2.2.1 i (by omega)
      rw [hW_wrap t ht] at hw1
      have hw0 := hs0.2.2.2 i
      have hc1 : ¬ (i.1 = J t ∨ i.1 = J t + 1) := by omega
      have hc2 : ¬ (i.1 + 1 = J t ∨ i.1 = J t + 2) := by omega
      simp only [hc1, hc2, ↓reduceIte] at hw0
      rw [hw0] at hw1
      exact hw1
  have hviab : ∀ t, t < q → J t = 0 →
      5 ≤ m ∧
      ((∃ i : Fin m, i.1 = 4 ∧ W t i = 2) ∨
       (∃ i j : Fin m, i.1 = 4 ∧ j.1 = 5 ∧ W t i = 0 ∧ W t j = 0)) := by
    intro t ht hJt
    rcases h1000 t ht hJt with ⟨hm4, hJ1, hpref⟩
    let t1 : ℕ := (t + 1) % q
    let t2 : ℕ := (t1 + 1) % q
    have hJ1' : J t1 = 2 := hJ1
    have ht1 : t1 < q := Nat.mod_lt (t + 1) hq
    have ht2 : t2 < q := Nat.mod_lt (t1 + 1) hq
    have hs0 := hstep t ht
    have hs1 := hstep t1 ht1
    have hs2 := hstep t2 ht2
    have hW1 : W t1 = W (t + 1) := hW_wrap t ht
    have hW2 : W t2 = W (t1 + 1) := hW_wrap t1 ht1
    have hW2_0 : W t2 ⟨0, by omega⟩ = 0 := by
      rw [hW2]
      have h2 := hs1.2.2.2 ⟨0, by omega⟩
      have h1 := hs0.2.2.2 ⟨0, by omega⟩
      dsimp only at h2 h1
      have hc1 : ¬ (0 = J t1 ∨ 0 = J t1 + 1) := by omega
      have hc2 : ¬ (0 + 1 = J t1 ∨ 0 = J t1 + 2) := by omega
      simp only [hc1, hc2, ↓reduceIte] at h2
      simp only [hJt, true_or, ↓reduceIte] at h1
      rw [h2, hW1, h1]
    have hW2_2 : W t2 ⟨2, by omega⟩ = 0 := by
      rw [hW2]
      have h2 := hs1.2.2.2 ⟨2, by omega⟩
      dsimp only at h2
      have hc1 : 2 = J t1 ∨ 2 = J t1 + 1 := Or.inl (by omega)
      simp only [hc1, ↓reduceIte] at h2
      exact h2
    have hW2_3 : W t2 ⟨3, by omega⟩ = 0 := by
      rw [hW2]
      have h2 := hs1.2.2.2 ⟨3, by omega⟩
      dsimp only at h2
      have hc1 : 3 = J t1 ∨ 3 = J t1 + 1 := Or.inr (by omega)
      simp only [hc1, ↓reduceIte] at h2
      exact h2
    have hle2 : J t2 ≤ 4 := by have := hnorm t1 ht1; change J ((t1 + 1) % q) ≤ 4; omega
    have hne0 : J t2 ≠ 0 := by
      intro h0; have := hs2.2.1 ⟨0, by omega⟩ (by dsimp only; omega); rw [hW2_0] at this; exact absurd this (by decide)
    have hne2 : J t2 ≠ 2 := by
      intro h2; have := hs2.2.1 ⟨2, by omega⟩ (by dsimp only; omega); rw [hW2_2] at this; exact absurd this (by decide)
    have hne3 : J t2 ≠ 3 := by
      intro h3; have := hs2.2.1 ⟨3, by omega⟩ (by dsimp only; omega); rw [hW2_3] at this; exact absurd this (by decide)
    have hJ2_cases : J t2 = 1 ∨ J t2 = 4 := by omega
    rcases hJ2_cases with hJ2_1 | hJ2_4
    · let t3 : ℕ := (t2 + 1) % q
      have ht3 : t3 < q := Nat.mod_lt (t2 + 1) hq
      have hs3 := hstep t3 ht3
      have hW3 : W t3 = W (t2 + 1) := hW_wrap t2 ht2
      have hW3_1 : W t3 ⟨1, by omega⟩ = 0 := by
        rw [hW3]
        have h3 := hs2.2.2.2 ⟨1, by omega⟩
        dsimp only at h3
        have hc1 : 1 = J t2 ∨ 1 = J t2 + 1 := Or.inl (by omega)
        simp only [hc1, ↓reduceIte] at h3
        exact h3
      have hW3_2 : W t3 ⟨2, by omega⟩ = 0 := by
        rw [hW3]
        have h3 := hs2.2.2.2 ⟨2, by omega⟩
        dsimp only at h3
        have hc1 : 2 = J t2 ∨ 2 = J t2 + 1 := Or.inr (by omega)
        simp only [hc1, ↓reduceIte] at h3
        exact h3
      have hW3_3 : W t3 ⟨3, by omega⟩ = 1 := by
        rw [hW3]
        have h3 := hs2.2.2.2 ⟨3, by omega⟩
        dsimp only at h3
        have hc1 : ¬ (3 = J t2 ∨ 3 = J t2 + 1) := by omega
        have hc2 : 3 + 1 = J t2 ∨ 3 = J t2 + 2 := Or.inr (by omega)
        simp only [hc1, hc2, ↓reduceIte] at h3
        rw [h3, hW2_3]
        rfl
      have hle3 : J t3 ≤ 3 := by have := hnorm t2 ht2; change J ((t2 + 1) % q) ≤ 3; omega
      have hne3_0 : J t3 ≠ 0 := by
        intro h0
        have hp3 := (h1000 t3 ht3 h0).2.2 ⟨3, by omega⟩
        have h00 : W t3 ⟨3, by omega⟩ = 0 := hp3.2 (Or.inr (Or.inr rfl))
        rw [hW3_3] at h00
        exact absurd h00 (by decide)
      have hne3_1 : J t3 ≠ 1 := by
        intro h1; have := hs3.2.1 ⟨1, by omega⟩ (by dsimp only; omega); rw [hW3_1] at this; exact absurd this (by decide)
      have hne3_2 : J t3 ≠ 2 := by
        intro h2; have := hs3.2.1 ⟨2, by omega⟩ (by dsimp only; omega); rw [hW3_2] at this; exact absurd this (by decide)
      have hJ3 : J t3 = 3 := by omega
      have hm5 : 5 ≤ m := by have := hs3.1; omega
      refine ⟨hm5, Or.inl ⟨⟨4, by omega⟩, rfl, ?_⟩⟩
      have hw4_3 : W t3 ⟨4, by omega⟩ = 0 := hs3.2.2.1 ⟨4, by omega⟩ (by dsimp only; omega)
      rw [hW3] at hw4_3
      have hstep3 := hs2.2.2.2 ⟨4, by omega⟩
      have hstep2 := hs1.2.2.2 ⟨4, by omega⟩
      have hstep1 := hs0.2.2.2 ⟨4, by omega⟩
      dsimp only at hstep3 hstep2 hstep1
      have hc31 : ¬ (4 = J t2 ∨ 4 = J t2 + 1) := by omega
      have hc32 : ¬ (4 + 1 = J t2 ∨ 4 = J t2 + 2) := by omega
      simp only [hc31, hc32, ↓reduceIte] at hstep3
      have hc21 : ¬ (4 = J t1 ∨ 4 = J t1 + 1) := by omega
      have hc22 : 4 + 1 = J t1 ∨ 4 = J t1 + 2 := Or.inr (by omega)
      simp only [hc21, hc22, ↓reduceIte] at hstep2
      have hc11 : ¬ (4 = J t ∨ 4 = J t + 1) := by omega
      have hc12 : ¬ (4 + 1 = J t ∨ 4 = J t + 2) := by omega
      simp only [hc11, hc12, ↓reduceIte] at hstep1
      rw [hstep3, hW2, hstep2, hW1, hstep1] at hw4_3
      exact fin3_add_one_eq_zero hw4_3
    · have hm6 : 6 ≤ m := by have := hs2.1; omega
      refine ⟨by omega, Or.inr ⟨⟨4, by omega⟩, ⟨5, by omega⟩, rfl, rfl, ?_, ?_⟩⟩
      · have hw4_2 : W t2 ⟨4, by omega⟩ = 1 := hs2.2.1 ⟨4, by omega⟩ (by dsimp only; omega)
        rw [hW2] at hw4_2
        have hstep2 := hs1.2.2.2 ⟨4, by omega⟩
        have hstep1 := hs0.2.2.2 ⟨4, by omega⟩
        dsimp only at hstep2 hstep1
        have hc21 : ¬ (4 = J t1 ∨ 4 = J t1 + 1) := by omega
        have hc22 : 4 + 1 = J t1 ∨ 4 = J t1 + 2 := Or.inr (by omega)
        simp only [hc21, hc22, ↓reduceIte] at hstep2
        have hc11 : ¬ (4 = J t ∨ 4 = J t + 1) := by omega
        have hc12 : ¬ (4 + 1 = J t ∨ 4 = J t + 2) := by omega
        simp only [hc11, hc12, ↓reduceIte] at hstep1
        rw [hstep2, hW1, hstep1] at hw4_2
        exact fin3_add_one_eq_one hw4_2
      · have hw5_2 : W t2 ⟨5, by omega⟩ = 0 := hs2.2.2.1 ⟨5, by omega⟩ (by dsimp only; omega)
        rw [hW2] at hw5_2
        have hstep2 := hs1.2.2.2 ⟨5, by omega⟩
        have hstep1 := hs0.2.2.2 ⟨5, by omega⟩
        dsimp only at hstep2 hstep1
        have hc21 : ¬ (5 = J t1 ∨ 5 = J t1 + 1) := by omega
        have hc22 : ¬ (5 + 1 = J t1 ∨ 5 = J t1 + 2) := by omega
        simp only [hc21, hc22, ↓reduceIte] at hstep2
        have hc11 : ¬ (5 = J t ∨ 5 = J t + 1) := by omega
        have hc12 : ¬ (5 + 1 = J t ∨ 5 = J t + 2) := by omega
        simp only [hc11, hc12, ↓reduceIte] at hstep1
        rw [hstep2, hW1, hstep1] at hw5_2
        exact hw5_2
  exact ⟨(hviab 0 hq hJ0).1, fun t ht hJt => ⟨(h1000 t ht hJt).2.2, (hviab t ht hJt).2⟩⟩

end

theorem main : H1 → H2 → type_of% @OMA.S_srs_aaa_babb.main := by
  intro h1 h2 ⟨f, hf⟩
  rcases infinite_step_to_r3_cycle f hf with ⟨N, p, g, pos, hp, hcyc, hstep⟩
  rcases r3_cycle_trim_to_ext_interior N p g pos hp hcyc hstep with
    ⟨m, E, W, pos', _, hWcyc, hEcyc, h0ex, hstep'⟩
  rcases ext_interior_cycle_normalize m p E W pos' hp hWcyc hEcyc h0ex hstep' with
    ⟨q, E', W', J, hq, hW'cyc, hE'cyc, hJ0, hstep'', hnorm⟩
  have hmod3 := ext_interior_cycle_mod3_counts m q E' W' J hW'cyc hE'cyc hstep''
  have hstep_noE : ∀ t, t < q → J t + 1 < m ∧
      (∀ i : Fin m, i.1 = J t → W' t i = 1) ∧
      (∀ i : Fin m, i.1 = J t + 1 → W' t i = 0) ∧
      (∀ i : Fin m, W' (t + 1) i =
        if i.1 = J t ∨ i.1 = J t + 1 then 0
        else if i.1 + 1 = J t ∨ i.1 = J t + 2 then W' t i + 1
        else W' t i) :=
    fun t ht => let h := hstep'' t ht; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  rcases normalized_cycle_1000_viable m q W' J hq hW'cyc hJ0 hstep_noE hnorm with ⟨hm5, h1000v⟩
  by_cases hle6 : ∀ j : ℕ, ((Finset.range q).filter (fun t => J t = j)).card ≤ 6
  · exact h1 ⟨m, q, W', J, hm5, hq, hW'cyc, hJ0, hstep_noE, hnorm, h1000v, hmod3, hle6⟩
  · have hge9 : ∃ j : ℕ, 9 ≤ ((Finset.range q).filter (fun t => J t = j)).card := by
      by_contra hnone
      apply hle6
      intro j
      have hdiv := hmod3 j
      by_contra hgt6
      exact hnone ⟨j, by omega⟩
    exact h2 ⟨m, q, W', J, hm5, hq, hW'cyc, hJ0, hstep_noE, hnorm, h1000v, hmod3, hge9⟩

end OMA.R_srs_aaa_babb_R1
