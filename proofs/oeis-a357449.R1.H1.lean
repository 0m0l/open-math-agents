import OMAReductions.R_oeis_a357449_R1
import Mathlib

-- Proof of oeis-a357449.R1.H1: every m with 1 ≤ m ≤ 20 occurs in A357449.
-- Credit: @bigdegenenergy
-- Method: the greedy rule is replayed for 41 steps by a Boolean checker that the kernel
-- evaluates. The checker confirms a(1), ..., a(41) =
-- 1, 2, 3, 4, 5, 10, 6, 7, 9, 14, 15, 16, 17, 18, 20, 12, 24, 8, 28, 26, 30, 22, 33, 11, 21,
-- 31, 32, 36, 37, 27, 35, 41, 13, 23, 40, 44, 38, 62, 46, 66, 19, and 1..20 all occur there.

open OMA.S_oeis_a357449

namespace OMA.P_oeis_a357449_R1_H1

/-- Binary digits (least significant first) by structural recursion on a fuel argument. -/
private def dg : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else (n % 2) :: dg f (n / 2)

private theorem dg_eq : ∀ (f n : ℕ), n ≤ f → dg f n = Nat.digits 2 n
  | 0, n, h => by
    have h0 : n = 0 := Nat.le_zero.1 h
    subst h0
    simp [dg]
  | f + 1, n, h => by
    by_cases hn : n = 0
    · subst hn
      simp [dg]
    · have h1 : dg (f + 1) n = (n % 2) :: dg f (n / 2) := by simp [dg, hn]
      rw [h1, dg_eq f (n / 2) (by omega),
        Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hn)]

/-- Kernel-friendly copy of `bin`. -/
private def bin' (x : ℕ) : List ℕ := if x = 0 then [0] else (dg x x).reverse

private theorem bin'_eq : bin' = bin := by
  funext x
  unfold bin' bin
  rw [dg_eq x x le_rfl]

/-- Boolean infix test. -/
private def isInf (p : List ℕ) : List ℕ → Bool
  | [] => p.isPrefixOf []
  | b :: t => p.isPrefixOf (b :: t) || isInf p t

private theorem isInf_iff (p : List ℕ) : ∀ l : List ℕ, isInf p l = true ↔ p <:+: l
  | [] => by
    have h : isInf p [] = p.isPrefixOf [] := rfl
    rw [h, List.isPrefixOf_iff_prefix, List.prefix_nil, List.infix_nil]
  | b :: t => by
    have h : isInf p (b :: t) = (p.isPrefixOf (b :: t) || isInf p t) := rfl
    rw [h, Bool.or_eq_true, List.isPrefixOf_iff_prefix, isInf_iff p t, List.infix_cons_iff]

/-- Admissibility of the candidate `m`, with the maximum `M` and the concatenation `F`. -/
private def adm (l : List ℕ) (M : ℕ) (F : List ℕ) (m : ℕ) : Bool :=
  decide (0 < m ∧ m ∉ l ∧ ¬ isInf (bin' (m + M)) F = true)

private theorem adm_iff (l : List ℕ) (m : ℕ) :
    adm l (l.foldr max 0) (l.flatMap bin') m = true ↔
      (0 < m ∧ m ∉ l ∧ ¬ (bin (m + l.foldr max 0)).IsInfix (l.flatMap bin)) := by
  unfold adm
  rw [decide_eq_true_eq, isInf_iff, bin'_eq]

/-- `k` is admissible and no smaller candidate is admissible. -/
private def good (l : List ℕ) (k : ℕ) : Bool :=
  adm l (l.foldr max 0) (l.flatMap bin') k &&
    decide (∀ j < k, adm l (l.foldr max 0) (l.flatMap bin') j = false)

private theorem next_eq {l : List ℕ} {k : ℕ} (hl : l ≠ []) (h : good l k = true) :
    next l = k := by
  unfold good at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hk, hlt⟩ := h
  have hmem := (adm_iff l k).1 hk
  unfold next
  rw [if_neg hl]
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · apply le_csInf ⟨k, hmem⟩
    intro b hb
    by_contra hcon
    have h1 := hlt b (not_le.1 hcon)
    have h2 := (adm_iff l b).2 hb
    rw [h2] at h1
    exact Bool.noConfusion h1

/-- Replay of the greedy rule: `l` is the current prefix, the second list holds the claimed
next terms. -/
private def chk : List ℕ → List ℕ → Bool
  | _, [] => true
  | l, k :: rest => good l k && chk (l ++ [k]) rest

private theorem run : ∀ (rest l : List ℕ) (n : ℕ), l ≠ [] → pre n = l → chk l rest = true →
    ∀ m ∈ rest, ∃ i, a (n + i) = m
  | [], _, _, _, _, _ => by
    intro m hm
    cases hm
  | k :: rest, l, n, hl, hp, hc => by
    have hc2 : (good l k && chk (l ++ [k]) rest) = true := hc
    rw [Bool.and_eq_true] at hc2
    obtain ⟨hg, hc'⟩ := hc2
    have hk : next l = k := next_eq hl hg
    have hp' : pre (n + 1) = l ++ [k] := by
      have h0 : pre (n + 1) = pre n ++ [next (pre n)] := rfl
      rw [h0, hp, hk]
    have ha : a n = k := by
      have h0 : a n = next (pre n) := rfl
      rw [h0, hp, hk]
    intro m hm
    rcases List.mem_cons.1 hm with hmk | hm'
    · exact ⟨0, by rw [Nat.add_zero, ha, hmk]⟩
    · obtain ⟨i, hi⟩ := run rest (l ++ [k]) (n + 1) (by simp) hp' hc' m hm'
      exact ⟨i + 1, by rw [show n + (i + 1) = n + 1 + i by omega]; exact hi⟩

/-- The terms a(1), ..., a(41). -/
private def terms : List ℕ :=
  [1, 2, 3, 4, 5, 10, 6, 7, 9, 14, 15, 16, 17, 18, 20, 12, 24, 8, 28, 26, 30, 22, 33, 11, 21,
    31, 32, 36, 37, 27, 35, 41, 13, 23, 40, 44, 38, 62, 46, 66, 19]

private theorem chk_terms : chk [0] terms = true := by decide +kernel

private theorem mem_terms : ∀ m < 21, 0 < m → m ∈ terms := by decide +kernel

private theorem pre_one : pre 1 = [0] := by
  have h0 : pre 1 = pre 0 ++ [next (pre 0)] := rfl
  have h1 : pre 0 = [] := rfl
  have h2 : next [] = 0 := by
    unfold next
    rw [if_pos rfl]
  rw [h0, h1, h2]
  rfl

end OMA.P_oeis_a357449_R1_H1

open OMA.P_oeis_a357449_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a357449_R1.H1 := by
  intro m hm0 hm20
  obtain ⟨i, hi⟩ := run terms [0] 1 (by simp) pre_one chk_terms m
    (mem_terms m (by omega) hm0)
  exact ⟨i, by rw [Nat.add_comm]; exact hi⟩
