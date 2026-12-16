import OMAStatements.S_mo_319442
import Mathlib

-- Problem: mo-319442
-- Upstream: https://mathoverflow.net/questions/319442
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace P319442
open OMA.S_mo_319442

theorem sumFin_eq (r : Nat) (f : Fin r → Int) : sumFin r f = ∑ i, f i := by
  induction r with
  | zero => simp [sumFin]
  | succ r ih => rw [sumFin, ih, Fin.sum_univ_castSucc]; rfl

theorem pair_one {r : Nat} (C : CartanDatum r) (i : Fin r) :
    ∑ j, C.A j i = 2 - dynkinValency C i := by
  have h : ∀ j, C.A j i = (if j = i then 2 else 0) - (if j = i then 0 else -C.A j i) := by
    intro j
    by_cases h : j = i
    · subst h; simp [C.diag_two]
    · simp [h]
  rw [dynkinValency, sumFin_eq, Finset.sum_congr rfl (fun j _ => h j), Finset.sum_sub_distrib]
  simp

theorem pair_prime {r : Nat} (C : CartanDatum r) (v : RootVec r) (i : Fin r) :
    corootPair C (twoRhoPrimeOf v) i = corootPair C v i - (2 - dynkinValency C i) := by
  rw [← pair_one, corootPair, corootPair, sumFin_eq, sumFin_eq, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [twoRhoPrimeOf, rootSub, sumSimpleRoots]
  ring

theorem val_nonneg {r : Nat} (C : CartanDatum r) (i : Fin r) : 0 ≤ dynkinValency C i := by
  rw [dynkinValency, sumFin_eq]
  apply Finset.sum_nonneg
  intro j _
  by_cases h : j = i
  · simp [h]
  · have := C.off_nonpos j i h
    simp only [h, if_false]; omega

theorem height_prime {r : Nat} (v : RootVec r) :
    rootHeight (twoRhoPrimeOf v) = rootHeight v - (r : Int) := by
  rw [rootHeight, rootHeight, sumFin_eq, sumFin_eq]
  simp [twoRhoPrimeOf, rootSub, sumSimpleRoots, Finset.sum_sub_distrib]

theorem height_interval (r a b : Nat) :
    sumFin r (intervalRoot r a b) = ((min r (b + 1) - a : Nat) : Int) := by
  induction r with
  | zero => simp [sumFin]
  | succ r ih =>
    have e : sumFin (r + 1) (intervalRoot (r + 1) a b)
      = sumFin r (intervalRoot r a b) + (if a ≤ r ∧ r ≤ b then 1 else 0) := rfl
    rw [e, ih]
    split_ifs <;> omega

theorem sumRoots_cons {r : Nat} (v : RootVec r) (l : List (RootVec r)) (k : Fin r) :
    sumRoots (v :: l) k = v k + sumRoots l k := rfl

theorem sumRoots_append {r : Nat} (l m : List (RootVec r)) (k : Fin r) :
    sumRoots (l ++ m) k = sumRoots l k + sumRoots m k := by
  induction l with
  | nil => simp [sumRoots, rootZero]
  | cons v l ih => rw [List.cons_append, sumRoots_cons, sumRoots_cons, ih]; ring

theorem from_len (n a m : Nat) : (posRootsAFrom n a m).length = m - a := by
  induction m with
  | zero => simp [posRootsAFrom]
  | succ m ih =>
    rw [posRootsAFrom]
    split_ifs
    · rw [List.length_cons, ih]; omega
    · rw [ih]; omega

theorem from_sum (n a m : Nat) (k : Fin n) : sumRoots (posRootsAFrom n a m) k
    = if a ≤ k.val ∧ k.val < m then (m : Int) - k.val else 0 := by
  induction m with
  | zero => simp [posRootsAFrom, sumRoots, rootZero]
  | succ m ih =>
    rw [posRootsAFrom]
    by_cases h : a ≤ m
    · rw [if_pos h, sumRoots_cons, ih, intervalRoot]
      push_cast
      split_ifs <;> omega
    · rw [if_neg h, ih]
      push_cast
      split_ifs <;> omega

abbrev flt {n : Nat} (l : List (RootVec n)) : List (RootVec n) :=
  l.filter (fun v => decide (2 ≤ rootHeight v))

theorem from_flt (n a m : Nat) (hm : m ≤ n) :
    (flt (posRootsAFrom n a m)).length = m - a - 1 ∧
    ∀ k : Fin n, sumRoots (flt (posRootsAFrom n a m)) k
      = sumRoots (posRootsAFrom n a m) k - if a = k.val ∧ a < m then 1 else 0 := by
  induction m with
  | zero => simp [posRootsAFrom, sumRoots, rootZero, flt]
  | succ m ih =>
    obtain ⟨i1, i2⟩ := ih (by omega)
    rw [posRootsAFrom]
    by_cases h : a ≤ m
    · have hh : rootHeight (intervalRoot n a m) = ((m + 1 - a : Nat) : Int) := by
        rw [rootHeight, height_interval, Nat.min_eq_right hm]
      rw [if_pos h]
      by_cases h2 : a = m
      · have hn : ¬ (2 ≤ rootHeight (intervalRoot n a m)) := by rw [hh]; omega
        have e : flt (intervalRoot n a m :: posRootsAFrom n a m) = flt (posRootsAFrom n a m) := by
          simp [flt, List.filter_cons, hn]
        rw [e]
        refine ⟨by omega, fun k => ?_⟩
        rw [i2, sumRoots_cons, intervalRoot]
        split_ifs <;> omega
      · have hn : (2 ≤ rootHeight (intervalRoot n a m)) := by rw [hh]; omega
        have e : flt (intervalRoot n a m :: posRootsAFrom n a m)
            = intervalRoot n a m :: flt (posRootsAFrom n a m) := by
          simp [flt, List.filter_cons, hn]
        rw [e]
        refine ⟨by rw [List.length_cons]; omega, fun k => ?_⟩
        rw [sumRoots_cons, i2, sumRoots_cons]
        split_ifs <;> omega
    · rw [if_neg h]
      refine ⟨by omega, fun k => ?_⟩
      rw [i2]
      split_ifs <;> omega

theorem aux_len (n j : Nat) (hj : j ≤ n) :
    2 * ((posRootsAAux n j).length : Int) = j * (2 * n - j + 1) := by
  induction j with
  | zero => simp [posRootsAAux]
  | succ j ih =>
    have := ih (by omega)
    rw [posRootsAAux, List.length_append, from_len]
    push_cast [Nat.cast_sub (show j ≤ n by omega)]
    linarith

theorem aux_sum (n j : Nat) (k : Fin n) : sumRoots (posRootsAAux n j) k
    = (min j (k.val + 1) : Nat) * ((n : Int) - k.val) := by
  induction j with
  | zero => simp [posRootsAAux, sumRoots, rootZero]
  | succ j ih =>
    rw [posRootsAAux, sumRoots_append, ih, from_sum]
    have hk := k.isLt
    by_cases h : j ≤ k.val
    · rw [if_pos ⟨h, hk⟩, Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
      push_cast; ring
    · rw [if_neg (by omega), Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
      ring

theorem aux_flt (n j : Nat) (hj : j ≤ n) :
    (flt (posRootsAAux n j)).length + j = (posRootsAAux n j).length ∧
    ∀ k : Fin n, sumRoots (flt (posRootsAAux n j)) k
      = sumRoots (posRootsAAux n j) k - if k.val < j then 1 else 0 := by
  induction j with
  | zero => simp [posRootsAAux, sumRoots, rootZero, flt]
  | succ j ih =>
    obtain ⟨i1, i2⟩ := ih (by omega)
    obtain ⟨f1, f2⟩ := from_flt n j n le_rfl
    have e : flt (posRootsAAux n (j + 1)) = flt (posRootsAFrom n j n) ++ flt (posRootsAAux n j) := by
      simp [flt, posRootsAAux, List.filter_append]
    rw [e, posRootsAAux]
    refine ⟨?_, fun k => ?_⟩
    · rw [List.length_append, List.length_append, from_len, f1]; omega
    · rw [sumRoots_append, sumRoots_append, f2, i2]
      split_ifs <;> omega

theorem tri (f : Nat → Int) (i r : Nat) :
    sumFin r (fun j => f j.val * (if j.val = i then 2
      else if j.val + 1 = i ∨ i + 1 = j.val then -1 else 0))
    = (if i < r then 2 * f i else 0) - (if 1 ≤ i ∧ i - 1 < r then f (i - 1) else 0)
      - (if i + 1 < r then f (i + 1) else 0) := by
  induction r with
  | zero => simp [sumFin]
  | succ r ih =>
    rw [sumFin]
    refine (congrArg (· + _) ih).trans ?_
    beta_reduce
    rcases (by omega : r = i ∨ r + 1 = i ∨ r = i + 1 ∨ (r ≠ i ∧ r + 1 ≠ i ∧ r ≠ i + 1)) with h | h | h | h
    · subst h
      by_cases h0 : 1 ≤ r
      · have : r - 1 < r := by omega
        have h3 : r - 1 < r + 1 := by omega
        simp [h0, this, h3]; ring
      · simp [h0]; ring
    · subst h
      simp
      intro h
      omega
    · subst h
      have h3 : i - 1 < i + 1 := by omega
      have h4 : i - 1 < i + 1 + 1 := by omega
      have h5 : i < i + 1 + 1 := by omega
      simp [h3, h4, h5]; ring
    · obtain ⟨a, b, c⟩ := h
      have e1 : (i < r + 1) ↔ i < r := by omega
      have e2 : (1 ≤ i ∧ i - 1 < r + 1) ↔ (1 ≤ i ∧ i - 1 < r) := by omega
      have e3 : (i + 1 < r + 1) ↔ i + 1 < r := by omega
      have e4 : ¬ (r + 1 = i ∨ i + 1 = r) := by omega
      simp only [e1, e2, e3, if_neg a, if_neg e4]; ring

theorem hsum (n : Int) (r : Nat) :
    6 * sumFin r (fun k => ((k.val : Int) + 1) * (n - k.val)) = r * (r + 1) * (3 * n - 2 * r + 2) := by
  induction r with
  | zero => simp [sumFin]
  | succ r ih =>
    rw [sumFin, mul_add]
    refine (congrArg (· + _) ih).trans ?_
    push_cast; ring

def CA (n : Nat) : CartanDatum n where
  A := cartanAMat n
  diag_two := by intro i; simp [cartanAMat]
  off_nonpos := by
    intro i j h
    have : i.val ≠ j.val := fun e => h (Fin.ext e)
    rw [cartanAMat]; split_ifs <;> omega
  sym_zero := by
    intro i j h
    rw [cartanAMat] at h ⊢
    split_ifs at h ⊢ <;> omega

theorem pairA (n : Nat) (f : Nat → Int) (v : RootVec n) (hv : ∀ k : Fin n, v k = f k.val) (i : Fin n) :
    corootPair (CA n) v i = 2 * f i.val - (if 1 ≤ i.val then f (i.val - 1) else 0)
      - (if i.val + 1 < n then f (i.val + 1) else 0) := by
  have e : corootPair (CA n) v i = sumFin n (fun j => f j.val * (if j.val = i.val then 2
      else if j.val + 1 = i.val ∨ i.val + 1 = j.val then -1 else 0)) := by
    rw [corootPair]; congr 1; funext j; rw [hv]; rfl
  have hi := i.isLt
  have e2 : (1 ≤ i.val ∧ i.val - 1 < n) ↔ 1 ≤ i.val := by omega
  rw [e, tri, if_pos hi]
  simp only [e2]

theorem pillar2 (n : Nat) (hn : 1 ≤ n) :
      ∃ CA : CartanDatum n,
        CA.A = cartanAMat n ∧
        2 * (posRootsA n).length = n * (n + 1) ∧
        2 * (nonSimpleRootsA n).length = n * (n - 1) ∧
        (∀ k : Fin n, sumRoots (posRootsA n) k = ((k.val + 1 : Nat) : Int) * ((n - k.val : Nat) : Int)) ∧
        (∀ k : Fin n, sumRoots (nonSimpleRootsA n) k = ((k.val + 1 : Nat) : Int) * ((n - k.val : Nat) : Int) - 1) ∧
        sumRoots (nonSimpleRootsA n) = twoRhoPrimeOf (sumRoots (posRootsA n)) ∧
        (∀ i : Fin n, corootPair CA (sumRoots (posRootsA n)) i = 2) ∧
        (∀ i : Fin n,
          corootPair CA (sumRoots (nonSimpleRootsA n)) i =
            if n = 1 then 0
            else if i.val = 0 ∨ i.val + 1 = n then 1
            else 2) ∧
        (n = 1 → IsHalfIntegral CA (sumRoots (nonSimpleRootsA n))) ∧
        (2 ≤ n → ¬ IsHalfIntegral CA (sumRoots (nonSimpleRootsA n))) ∧
        6 * rootHeight (sumRoots (posRootsA n)) = (n : Int) * ((n : Int) + 1) * ((n : Int) + 2) ∧
        6 * rootHeight (sumRoots (nonSimpleRootsA n)) = (n : Int) * ((n : Int) - 1) * ((n : Int) + 4) := by
  have L := aux_len n n le_rfl
  obtain ⟨F1, F2⟩ := aux_flt n n le_rfl
  have S : ∀ k : Fin n, sumRoots (posRootsA n) k = ((k.val : Int) + 1) * ((n : Int) - k.val) := by
    intro k
    have := k.isLt
    rw [posRootsA, aux_sum, Nat.min_eq_right (by omega)]; push_cast; ring
  have N : ∀ k : Fin n, sumRoots (nonSimpleRootsA n) k = sumRoots (posRootsA n) k - 1 := by
    intro k
    have := F2 k
    rw [if_pos k.isLt] at this
    exact this
  have N' : sumRoots (nonSimpleRootsA n) = twoRhoPrimeOf (sumRoots (posRootsA n)) := funext N
  have c : ∀ k : Fin n, ((k.val + 1 : Nat) : Int) * ((n - k.val : Nat) : Int)
      = ((k.val : Int) + 1) * ((n : Int) - k.val) := by
    intro k
    rw [Nat.cast_sub k.isLt.le]; push_cast; ring
  have P : ∀ i : Fin n, corootPair (CA n) (sumRoots (nonSimpleRootsA n)) i =
            if n = 1 then 0
            else if i.val = 0 ∨ i.val + 1 = n then 1
            else 2 := by
    intro i
    have hi := i.isLt
    rw [pairA n (fun k => ((k : Int) + 1) * ((n : Int) - k) - 1) _ (fun k => by rw [N, S])]
    generalize i.val = t at hi
    beta_reduce
    by_cases h1 : 1 ≤ t
    · rw [if_pos h1, Nat.cast_sub h1, if_neg (show ¬ n = 1 by omega)]
      by_cases h2 : t + 1 < n
      · rw [if_pos h2, if_neg (by omega)]; push_cast; ring
      · have : n = t + 1 := by omega
        subst this
        rw [if_neg h2, if_pos (by omega)]; push_cast; ring
    · have : t = 0 := by omega
      subst this
      by_cases h2 : 0 + 1 < n
      · rw [if_neg h1, if_pos h2, if_neg (by omega), if_pos (by omega)]; push_cast; ring
      · have : n = 1 := by omega
        subst this; simp
  have H : 6 * rootHeight (sumRoots (posRootsA n)) = (n : Int) * ((n : Int) + 1) * ((n : Int) + 2) := by
    have e : sumRoots (posRootsA n) = fun k : Fin n => ((k.val : Int) + 1) * ((n : Int) - k.val) :=
      funext S
    rw [rootHeight, e, hsum]; ring
  refine ⟨CA n, rfl, ?_, ?_, ?_, ?_, N', ?_, P, ?_, ?_, H, ?_⟩
  · rw [posRootsA]; zify; rw [L]; ring
  · have F1' : ((nonSimpleRootsA n).length : Int) + n = ((posRootsAAux n n).length : Int) := by
      exact_mod_cast F1
    zify [hn]
    linarith
  · intro k; rw [c, S]
  · intro k; rw [c, N, S]
  · intro i
    have hi := i.isLt
    rw [pairA n (fun k => ((k : Int) + 1) * ((n : Int) - k)) _ S]
    generalize i.val = t at hi
    beta_reduce
    have a1 : (if 1 ≤ t then (((t - 1 : Nat) : Int) + 1) * ((n : Int) - ((t - 1 : Nat) : Int)) else 0)
        = (t : Int) * (n - t + 1) := by
      by_cases h1 : 1 ≤ t
      · rw [if_pos h1, Nat.cast_sub h1]; push_cast; ring
      · have : t = 0 := by omega
        subst this; simp
    have a2 : (if t + 1 < n then (((t + 1 : Nat) : Int) + 1) * ((n : Int) - ((t + 1 : Nat) : Int)) else 0)
        = ((t : Int) + 2) * (n - t - 1) := by
      by_cases h1 : t + 1 < n
      · rw [if_pos h1]; push_cast; ring
      · have : n = t + 1 := by omega
        subst this; simp
    rw [a1, a2]; ring
  · intro h i
    rw [P, if_pos h]; rfl
  · intro h hh
    have := hh ⟨0, by omega⟩
    rw [P, if_neg (by omega), if_pos (Or.inl rfl)] at this
    omega
  · rw [N', height_prime]; linarith

def CB : CartanDatum 2 := ⟨cartanB2Mat, by decide +kernel, by decide +kernel, by decide +kernel⟩
def CD : CartanDatum 4 := ⟨cartanD4Mat, by decide +kernel, by decide +kernel, by decide +kernel⟩

end P319442

open OMA.S_mo_319442 P319442 in
theorem OMA.solution : type_of% @OMA.S_mo_319442.main := by
  refine ⟨?_, pillar2, ?_, ?_⟩
  · intro r C v hv
    have h1 : ∀ i, corootPair C (twoRhoPrimeOf v) i = dynkinValency C i := by
      intro i; rw [pair_prime, hv]; ring
    refine ⟨h1, ?_, height_prime v, ?_, ?_, ?_⟩
    · intro i; rw [h1]; exact val_nonneg C i
    · intro i; rw [simpleRefl, hv]
    · intro i; rw [simpleRefl, h1]
    · exact forall_congr' (fun i => by rw [h1])
  · refine ⟨CB, rfl, by decide +kernel, funext (by decide +kernel), by decide +kernel,
      by decide +kernel, fun h => absurd (h 0) (by decide +kernel)⟩
  · refine ⟨CD, rfl, by decide +kernel, funext (by decide +kernel), by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, fun h => absurd (h 1) (by decide +kernel)⟩
