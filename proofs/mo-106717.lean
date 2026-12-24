import OMAStatements.S_mo_106717
import Mathlib

open OMA.S_mo_106717
open scoped BigOperators

namespace OMA.P_mo_106717

lemma factor (c : LocalCrossing) :
    c.fourShiftSum = c.s * (c.aL + c.aR) * (c.bB + c.bT) := by
  simp [LocalCrossing.fourShiftSum, LocalCrossing.shift4]
  ring

lemma sum_eq {n : Nat} (f : Fin n → Int) : sumFin n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    rw [sumFin, ih, Fin.sum_univ_castSucc]
    rfl

lemma telescope {n : Nat} (f : Fin (n + 1) → Int) :
    (∑ i : Fin n, (f i.castSucc - f i.succ)) = f 0 - f (Fin.last n) := by
  rw [Finset.sum_sub_distrib]
  have h₁ := Fin.sum_univ_castSucc f
  have h₂ := Fin.sum_univ_succ f
  omega

lemma strip : Part2TelescopingStokes := by
  intro m hm D
  let f (i : Fin (m + 2)) := D.mTop i + D.mBot i
  let d (i : Fin (m + 1)) := f i.castSucc - f i.succ
  have h (i : Fin (m + 1)) : (D.crossingAt i).fourShiftSum =
      2 * d i - (if i = 0 then d i else 0) - (if i = Fin.last m then d i else 0) := by
    have hz : i.val = 0 ↔ i = 0 := (Fin.ext_iff (a := i) (b := 0)).symm
    have hl : i.val = m ↔ i = Fin.last m := (Fin.ext_iff (a := i) (b := Fin.last m)).symm
    rw [factor]
    simp only [StripDomain.crossingAt, hz, hl, one_mul]
    change ((if i = 0 then 0 else 1) + (if i = Fin.last m then 0 else 1)) *
      (D.mBot i.castSucc - D.mBot i.succ + (D.mTop i.castSucc - D.mTop i.succ)) = _
    split_ifs <;> simp only [d, f] <;> ring
  have hd : (∑ i : Fin (m + 1), d i) = f 0 - f (Fin.last (m + 1)) := telescope f
  simp_rw [StripDomain.chainPairing4, sum_eq, h, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, hd]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hh₀ : D.pointMeasure4 (0 : Fin (m + 1)) = f 0 + f (0 : Fin (m + 1)).succ := by
    unfold StripDomain.pointMeasure4 f
    change D.mTop 0 + D.mTop (0 : Fin (m + 1)).succ + D.mBot 0 +
      D.mBot (0 : Fin (m + 1)).succ = _
    ring
  have hhm : D.pointMeasure4 (Fin.last m) = f (Fin.last m).castSucc + f (Fin.last (m + 1)) := by
    unfold StripDomain.pointMeasure4 f
    change D.mTop (Fin.last m).castSucc + D.mTop (Fin.last (m + 1)) +
      D.mBot (Fin.last m).castSucc + D.mBot (Fin.last (m + 1)) = _
    ring
  change _ = D.pointMeasure4 (0 : Fin (m + 1)) - D.pointMeasure4 (Fin.last m)
  rw [hh₀, hhm]
  have hz : (0 : Fin (m + 1)).castSucc = 0 := Fin.ext rfl
  have hl : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext rfl
  simp only [d, hz, hl]
  ring

def tri {n : Nat} (p : Fin n → Fin n → Int) : Int :=
  ∑ i, ∑ j, if i.val < j.val then p j i else 0

lemma tri_first {n : Nat} (p : Fin (n + 1) → Fin (n + 1) → Int) :
    tri p = (∑ j : Fin n, p j.succ 0) + tri (fun j i => p j.succ i.succ) := by
  unfold tri
  rw [Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_succ (n := n) (f := fun j => if (0 : Fin (n+1)).val < j.val then p j 0 else 0)]
  simp_rw [Fin.sum_univ_succ (n := n) (f := fun j => if (Fin.succ _).val < j.val then p j (Fin.succ _) else 0)]
  simp [Fin.val_succ]

lemma tri_last {n : Nat} (p : Fin (n + 1) → Fin (n + 1) → Int) :
    tri p = tri (fun j i => p j.castSucc i.castSucc) + ∑ i : Fin n, p (Fin.last n) i.castSucc := by
  unfold tri
  rw [Fin.sum_univ_castSucc]
  simp_rw [Fin.sum_univ_castSucc (n := n) (f := fun j => if (Fin.castSucc _).val < j.val then p j (Fin.castSucc _) else 0)]
  have hj (j : Fin (n + 1)) : ¬ n < j.val := by have := j.isLt; omega
  simp [Finset.sum_add_distrib, Fin.isLt, hj]

lemma rot_add {n : Nat} (h : 0 < n) (r i : Fin n) :
    cycAdd n h r i.val = r + i := rfl

lemma rot_next {n : Nat} (h : 0 < n) (r : Fin n) (s : Nat) :
    cycAdd n h (cycNext n h r) s = cycAdd n h r (s + 1) := by
  apply Fin.ext
  simp [cycNext, cycAdd, Nat.mod_add_mod, Nat.add_left_comm, Nat.add_comm]

lemma rot_end {n : Nat} (h : 0 < n) (r : Fin n) : cycAdd n h r n = r := by
  apply Fin.ext
  simp [cycAdd, Nat.mod_eq_of_lt r.isLt]

lemma rot_zero {n : Nat} (h : 0 < n) (r : Fin n) : cycAdd n h r 0 = r := by
  apply Fin.ext
  simp [cycAdd, Nat.mod_eq_of_lt r.isLt]

lemma invariant_step (n : Nat) (hn : 2 ≤ n) (D : NGonBoundaryData n)
    (v : D.Valid (by omega)) (r : Fin n) :
    D.sarkarMaslov4 (by omega) (cycNext n (by omega) r) = D.sarkarMaslov4 (by omega) r := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  let h : 0 < k + 2 := by omega
  let x (i : Fin (k + 2)) := cycAdd (k + 2) h r i.val
  let s := cycNext (k + 2) h r
  let p := D.pair4
  have hrow (a : Fin (k + 2)) :
      (∑ i : Fin k, p a (x i.succ.succ)) =
        D.muPt4 (cycPrev (k + 2) h a) - D.muPt4 a - p a r - p a s := by
    have eq := Equiv.sum_comp (Equiv.addLeft r) (fun i => p a i)
    change (∑ i, p a (r + i)) = ∑ i, p a i at eq
    simp_rw [← rot_add h] at eq
    change (∑ i, p a (x i)) = ∑ i, p a i at eq
    rw [← sum_eq (fun i => p a i), v.2 a] at eq
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at eq
    change p a (cycAdd _ h r 0) + (p a s + _) = _ at eq
    rw [rot_zero] at eq
    omega
  have hprev : cycPrev (k + 2) h s = r := by
    unfold cycPrev
    rw [rot_next, show k + 2 - 1 + 1 = k + 2 by omega, rot_end]
  have hdiag (a : Fin (k+2)) : p a a = 0 := by
    have := v.1 a a
    change p a a = -p a a at this
    omega
  have hskew : p r s = -p s r := v.1 r s
  change D.sarkarMaslov4 h s = D.sarkarMaslov4 h r
  unfold NGonBoundaryData.sarkarMaslov4 NGonBoundaryData.orderedPairSum4
  simp_rw [sum_eq]
  change _ + tri (fun j i : Fin (k + 1) => p (cycAdd _ h s (j.val + 1))
      (cycAdd _ h s (i.val + 1))) = _ + tri (fun j i : Fin (k + 1) =>
      p (x j.succ) (x i.succ))
  rw [tri_last, tri_first, hprev]
  simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last]
  simp_rw [show ∀ a, cycAdd (k + 2) h s a = cycAdd (k + 2) h r (a + 1) from rot_next h r]
  have he : cycAdd (k + 2) h r (k + 1 + 1) = r := rot_end h r
  rw [he]
  change _ + (tri (fun j i : Fin k => p (x j.succ.succ) (x i.succ.succ)) +
    ∑ i : Fin k, p r (x i.succ.succ)) =
    _ + ((∑ i : Fin k, p (x i.succ.succ) s) + tri (fun j i : Fin k =>
      p (x j.succ.succ) (x i.succ.succ)))
  simp_rw [show ∀ i : Fin k, p (x i.succ.succ) s = -p s (x i.succ.succ) from fun i => v.1 _ _,
    Finset.sum_neg_distrib, hrow, hprev, hdiag]
  omega

lemma invariant (n : Nat) (hn : 2 ≤ n) (D : NGonBoundaryData n)
    (v : D.Valid (by omega)) (r t : Fin n) :
    D.sarkarMaslov4 (by omega) r = D.sarkarMaslov4 (by omega) t := by
  letI : NeZero n := ⟨by omega⟩
  let h : 0 < n := by omega
  have walk (a : Nat) : D.sarkarMaslov4 h (cycAdd n h r a) = D.sarkarMaslov4 h r := by
    induction a with
    | zero => rw [rot_zero]
    | succ a ih =>
      have hs : cycNext n h (cycAdd n h r a) = cycAdd n h r (a + 1) := by
        apply Fin.ext
        simp [cycAdd, cycNext, Nat.mod_add_mod, Nat.add_assoc]
      rw [← hs, invariant_step n hn D v, ih]
  simpa [rot_add h] using (walk (t - r).val).symm

lemma cyclic : Part3CyclicInvariance := by
  refine ⟨invariant_step, invariant, ?_, ?_⟩
  · intro n hn D v
    simp_rw [sum_eq, fun r => invariant n hn D v r ⟨0, by omega⟩]
    simp [mul_comm]
  · intro D
    simp [NGonBoundaryData.sarkarMaslov4, NGonBoundaryData.orderedPairSum4, sumFin,
      cycPrev, cycAdd]

lemma convex (n : Nat) (hn : 2 ≤ n) :
    (convexNGonData n hn).Valid (by omega) ∧
    ∀ r : Fin n, (convexNGonData n hn).sarkarMaslov4 (by omega) r = 4 * (3 - (n : Int)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  cases k with
  | zero =>
    simp [convexNGonData, NGonBoundaryData.Valid, NGonBoundaryData.sarkarMaslov4,
      NGonBoundaryData.orderedPairSum4, sumFin, sarkarEuler4]
  | succ k =>
    let n := k + 3
    let h : 0 < n := by dsimp [n]; omega
    let D := convexNGonData n (by dsimp [n]; omega)
    let next := cycNext n h
    have he (i : Fin n) : next i = (Equiv.addRight (1 : Fin n)) i := rfl
    have hn₂ : n ≠ 2 := by dsimp [n]; omega
    have hp (i j : Fin n) : D.pair4 i j =
        (if j = next i then 1 else 0) - (if i = next j then 1 else 0) := by
      change (if n = 2 then 0 else if i = next j then -1 else if j = next i then 1 else 0) = _
      rw [if_neg hn₂]
      have noBoth (a : j = next i) (b : i = next j) : False := by
        have hh : i = cycAdd n h i 2 := b.trans (show next j = cycAdd n h i 2 by
          calc
            next j = next (next i) := congrArg next a
            _ = cycAdd n h i 2 := rot_next h i 1)
        have hv := congrArg Fin.val hh
        have hi := i.isLt
        change i.val = (i.val + 2) % n at hv
        by_cases lt : i.val + 2 < n
        · rw [Nat.mod_eq_of_lt lt] at hv
          omega
        · rw [Nat.mod_eq_sub_mod (by omega : n ≤ i.val + 2),
            Nat.mod_eq_of_lt (by dsimp [n] at *; omega)] at hv
          dsimp [n] at *
          omega
      by_cases a : j = next i
      · have b : i ≠ next j := fun b => noBoth a b
        rw [if_neg b, if_pos a, if_neg b, sub_zero]
      · by_cases b : i = next j
        · rw [if_pos b, if_neg a, if_pos b, zero_sub]
        · rw [if_neg b, if_neg a, if_neg b, sub_zero]
    have v : D.Valid h := by
      constructor
      · intro i j
        rw [hp, hp]
        omega
      · intro i
        simp_rw [sum_eq, hp, Finset.sum_sub_distrib, he]
        rw [show (∑ j : Fin n, if i = (Equiv.addRight (1 : Fin n)) j then (1 : Int) else 0) =
            ∑ j : Fin n, if i = j then (1 : Int) else 0 from
              Equiv.sum_comp (Equiv.addRight (1 : Fin n)) (fun j => if i = j then (1 : Int) else 0)]
        have hf : (∑ j : Fin n, if j = i + 1 then (1 : Int) else 0) = 1 :=
          Finset.sum_ite_eq_of_mem' Finset.univ (i + 1) (fun _ => 1) (Finset.mem_univ _)
        change (∑ j : Fin n, if j = i + 1 then (1 : Int) else 0) - _ = _
        rw [hf]
        simp [D, convexNGonData]
    refine ⟨v, fun r => ?_⟩
    rw [invariant n (by dsimp [n]; omega) D v r 0]
    have ha (i : Fin (k + 2)) :
        cycAdd n h (0 : Fin n) (i.val + 1) = i.succ := by
      apply Fin.ext
      simp only [cycAdd, Fin.val_zero, Nat.zero_add, Fin.val_succ]
      exact Nat.mod_eq_of_lt i.succ.isLt
    have hb (i j : Fin (k + 2)) (lt : i.val < j.val) :
        D.pair4 j.succ i.succ = if j.val = i.val + 1 then -1 else 0 := by
      rw [hp]
      have h₁ : i.succ ≠ next j.succ := by
        intro e
        have hv := congrArg Fin.val e
        change i.val + 1 = (j.val + 1 + 1) % n at hv
        have := j.isLt
        by_cases lt' : j.val + 1 + 1 < n
        · rw [Nat.mod_eq_of_lt lt'] at hv
          omega
        · have eq : j.val + 1 + 1 = n := by dsimp [n] at *; omega
          rw [eq, Nat.mod_self] at hv
          omega
      have h₂ : j.succ = next i.succ ↔ j.val = i.val + 1 := by
        have hi := j.isLt
        have bound : i.val + 1 + 1 < n := by dsimp [n]; omega
        rw [Fin.ext_iff]
        change j.val + 1 = (i.val + 1 + 1) % n ↔ _
        rw [Nat.mod_eq_of_lt bound]
        omega
      by_cases eq : j.val = i.val + 1 <;> simp [h₁, h₂, eq]
    have ho : D.orderedPairSum4 h 0 = -(k + 1 : Int) := by
      unfold NGonBoundaryData.orderedPairSum4
      change sumFin (k + 2) _ = _
      simp_rw [sum_eq, ha]
      have inner (i : Fin (k + 2)) :
          (∑ j : Fin (k + 2), if i.val < j.val then D.pair4 j.succ i.succ else 0) =
          if i = Fin.last (k + 1) then 0 else -1 := by
        trans ∑ j : Fin (k + 2), if j.val = i.val + 1 then (-1 : Int) else 0
        · apply Finset.sum_congr rfl
          intro j _
          split_ifs with lt hj hj
          · rw [hb _ _ lt, if_pos hj]
          · rw [hb _ _ lt, if_neg hj]
          · omega
          · rfl
        · by_cases e : i = Fin.last (k + 1)
          · subst i
            simp [show ∀ j : Fin (k + 2), j.val ≠ k + 1 + 1 from fun j => Nat.ne_of_lt j.isLt]
          · have hi : i.val ≠ k + 1 := fun e' => e (Fin.ext e')
            let j₀ : Fin (k + 2) := ⟨i.val + 1, by have := i.isLt; omega⟩
            simp [show ∀ j : Fin (k + 2), j.val = i.val + 1 ↔ j = j₀ from fun j =>
              (Fin.ext_iff (a := j) (b := j₀)).symm, e]
      change (∑ i : Fin (k + 2), ∑ j : Fin (k + 2),
        if i.val < j.val then D.pair4 j.succ i.succ else 0) = _
      rw [Finset.sum_congr rfl (fun i _ => inner i)]
      rw [Fin.sum_univ_castSucc]
      simp [Fin.castSucc_ne_last]
    unfold NGonBoundaryData.sarkarMaslov4
    rw [ho]
    change 1 + 1 + (4 - (n : Int)) - 2 * (1 : Int) * ((n : Int) - 2) + _ = _
    dsimp [n]
    push_cast
    ring

end OMA.P_mo_106717

open OMA.P_mo_106717

theorem OMA.solution : type_of% @OMA.S_mo_106717.main := by
  refine ⟨⟨factor, ?_, ?_, ?_⟩, strip, cyclic, ⟨?_, ?_, by decide, convex⟩⟩
  · intro c
    rw [factor, factor]
    simp [LocalCrossing.swap]
    ring
  · intro s a b
    rw [factor]
    ring
  · intro s hs
    rw [factor]
    simp
    omega
  · intro n
    simp [PolygonDomain.lipshitzEuler4, sarkarEuler4]
  · intro n₁ n₂ h₁ h₂
    simp [PolygonDomain.lipshitzEuler4]
    omega
