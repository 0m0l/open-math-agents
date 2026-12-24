import OMAStatements.S_mo_313951
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_313951

namespace OMA.P_mo_313951

variable {N : Nat}

lemma allTrue (m : Nat) (f : Fin m → Bool) : finAll m f = true ↔ ∀ i, f i = true := by
  induction m with
  | zero => simp [finAll]
  | succ m ih => simp [finAll, ih, Fin.forall_iff_castSucc, Fin.last, and_comm]

lemma permTrue {u v : Fin N → Fin N} : permEqB N u v = true ↔ u = v := by
  simp [permEqB, allTrue, funext_iff]

@[simp] lemma listMem {u : Fin N → Fin N} {l : List (Fin N → Fin N)} :
    memPerm N u l ↔ u ∈ l := by
  induction l <;> simp [memPerm, permTrue, *]

@[simp] lemma listDistinct {l : List (Fin N → Fin N)} : noDupPerm N l ↔ l.Nodup := by
  induction l <;> simp [noDupPerm, *]

lemma finSum (m : Nat) (f : Fin m → Int) : finSumInt m f = ∑ i, f i := by
  induction m with
  | zero => simp [finSumInt]
  | succ m ih => simp [finSumInt, Fin.sum_univ_castSucc, ih, Fin.last]

lemma listSum {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup) (f : α → Int) :
    listSumInt l f = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp [listSumInt]
  | cons x xs ih =>
    simp only [List.nodup_cons] at hl
    rw [listSumInt, ih hl.2, List.toFinset_cons, Finset.sum_insert (by simpa using hl.1)]

lemma rootExpansion (a b k : Fin N) (hab : a.val < b.val) :
    rootVec N a b k = finSumInt (N - 1) (fun r =>
      if a.val ≤ r.val ∧ r.val < b.val then
        rootVec N ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩ k
      else 0) := by
  let f (j : Nat) : Int := if k.val = max a.val (min b.val j) then 1 else 0
  rw [finSum]
  calc
    rootVec N a b k = f 0 - f (N - 1) := by
      have hb : b.val ≤ N - 1 := by omega
      simp [rootVec, f, Fin.ext_iff, min_eq_left hb, max_eq_right (Nat.le_of_lt hab)]
    _ = ∑ j ∈ Finset.range (N - 1), (f j - f (j + 1)) := by
      symm
      exact Finset.sum_range_sub' f (N - 1)
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j _
      by_cases ha : a.val ≤ j.val
      · by_cases hb : j.val < b.val
        · have hb' : j.val + 1 ≤ b.val := by omega
          have ha' : a.val ≤ j.val + 1 := by omega
          simp [ha, hb, f, rootVec, Fin.ext_iff, min_eq_right (Nat.le_of_lt hb),
            min_eq_right hb', max_eq_right ha, max_eq_right ha']
        · have hb' : b.val ≤ j.val + 1 := by omega
          simp [hb, f, min_eq_left (Nat.le_of_not_gt hb), min_eq_left hb', max_eq_right (Nat.le_of_lt hab)]
      · have h₁ : j.val + 1 ≤ a.val := by omega
        have h₂ : j.val + 1 ≤ b.val := by omega
        simp [ha, f, min_eq_right (show j.val ≤ b.val by omega), min_eq_right h₂,
          max_eq_left (show j.val ≤ a.val by omega), max_eq_left h₁]

lemma swapTwice (u : Fin N → Fin N) (a b : Fin N) :
    compSwap (compSwap u a b) a b = u := by
  funext x
  by_cases h : a = b
  · subst b
    by_cases hx : x = a <;> simp [compSwap, hx]
  by_cases ha : x = a
  · subst x
    simp [compSwap, h, Ne.symm h]
  by_cases hb : x = b
  · subst x
    simp [compSwap, h, Ne.symm h]
  simp [compSwap, ha, hb]

lemma swapEq (u v : Fin N → Fin N) (a b : Fin N) :
    compSwap u a b = v ↔ compSwap v a b = u := by
  constructor <;> rintro rfl <;> exact swapTwice _ _ _

lemma step (u v : Fin N → Fin N) (r : Fin (N - 1)) :
    T_skew N u v 1 (fun _ => r) =
      ∑ a : Fin N, ∑ b : Fin N,
        if a.val < b.val ∧ a.val ≤ r.val ∧ r.val < b.val ∧
            invCount N (compSwap u a b) = invCount N u + 1 then
          if compSwap u a b = v then 1 else 0
        else 0 := by
  simp only [T_skew, finSum, permTrue]

lemma zeroIndex (m : Nat) : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m+1)) = 0 := by
  apply Fin.ext
  simp

lemma forward (s : Finset (Fin N → Fin N))
    (closed : ∀ u ∈ s, ∀ a b : Fin N, a.val < b.val → compSwap u a b ∈ s)
    (u w : Fin N → Fin N) (hu : u ∈ s) (m : Nat) (r : Fin (m+1) → Fin (N-1)) :
    T_skew N u w (m+1) r = ∑ v ∈ s,
      T_skew N u v 1 (fun _ => r 0) * T_skew N v w m (fun i => r i.succ) := by
  classical
  simp_rw [step, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := s)]
  rw [T_skew, finSum]
  simp only [zeroIndex]
  apply Finset.sum_congr rfl
  intro a _
  rw [finSum]
  apply Finset.sum_congr rfl
  intro b _
  split_ifs with h
  · simp [h, ite_mul, Finset.sum_ite_eq, closed u hu a b h.1]
  · simp [h]

lemma backward (r : Fin (N - 1)) (f : (Fin N → Fin N) → Int) (w : Fin N → Fin N) :
    monkApply N r f w = ∑ u, f u * T_skew N u w 1 (fun _ => r) := by
  classical
  simp_rw [step, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin N → Fin N)))]
  simp only [monkApply, finSum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp_rw [mul_ite, mul_one, mul_zero]
  have he (u : Fin N → Fin N) :
      (if a.val < b.val ∧ a.val ≤ r.val ∧ r.val < b.val ∧
          invCount N (compSwap u a b) = invCount N u + 1 then
        if compSwap u a b = w then f u else 0 else 0) =
      (if compSwap w a b = u then
        if a.val < b.val ∧ a.val ≤ r.val ∧ r.val < b.val ∧
          invCount N (compSwap w a b) + 1 = invCount N w then f u else 0 else 0) := by
    by_cases h : compSwap w a b = u
    · subst u
      simp [swapTwice, eq_comm (a := invCount N w)]
    · simp [swapEq u w a b, h]
  simp_rw [he, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma iter (m : Nat) (r : Fin m → Fin (N - 1)) (f : (Fin N → Fin N) → Int)
    (w : Fin N → Fin N) : monkIter N m r f w = ∑ u, f u * T_skew N u w m r := by
  classical
  induction m generalizing f with
  | zero => simp [monkIter, T_skew, permTrue, mul_ite, Finset.sum_ite_eq']
  | succ m ih =>
    rw [monkIter, ih]
    simp only [zeroIndex]
    simp_rw [backward, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [forward Finset.univ (by simp) u w (Finset.mem_univ u) m r]


abbrev simple (r : Fin (N - 1)) : Fin N → Fin N :=
  swapPerm N ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩

lemma expand (s : Finset (Fin N → Fin N)) (c : (Fin N → Fin N) → (Fin N → Fin N) → (Fin N → Fin N) → Int)
    (hid : idPerm N ∈ s)
    (closed : ∀ u ∈ s, ∀ a b : Fin N, a.val < b.val → compSwap u a b ∈ s)
    (left : ∀ v ∈ s, ∀ w ∈ s, c (idPerm N) v w = if permEqB N v w then 1 else 0)
    (right : ∀ u ∈ s, ∀ w ∈ s, c u (idPerm N) w = if permEqB N u w then 1 else 0)
    (assoc : ∀ u ∈ s, ∀ v ∈ s, ∀ x ∈ s, ∀ w ∈ s,
      (∑ y ∈ s, c u v y * c y x w) = ∑ y ∈ s, c v x y * c u y w)
    (monk : ∀ u ∈ s, ∀ w ∈ s, ∀ (r : Fin (N-1)),
      c u (simple r) w = T_skew N u w 1 (fun _ => r))
    (m : Nat) (r : Fin m → Fin (N-1)) (u w : Fin N → Fin N) (hu : u ∈ s) (hw : w ∈ s) :
      T_skew N u w m r = ∑ v ∈ s, c u v w * T_perm N v m r := by
  classical
  induction m generalizing u w with
  | zero => simp [T_perm, T_skew, permTrue, mul_ite, Finset.sum_ite_eq, hid, right u hu w hw]
  | succ m ih =>
    let a := simple (r 0)
    let t := fun i : Fin m => r i.succ
    have ha : a ∈ s := closed _ hid _ _ (by exact Nat.lt_succ_self _)
    have ht (v : Fin N → Fin N) (hv : v ∈ s) : T_perm N v (m+1) r = T_skew N a v m t := by
      unfold T_perm
      rw [forward s closed _ _ hid]
      trans ∑ x ∈ s, (if a = x then 1 else 0) * T_skew N x v m t
      · apply Finset.sum_congr rfl
        intro x hx
        rw [← monk _ hid x hx, left a ha x hx]
        simp [permTrue, t]
      · simp [ite_mul, Finset.sum_ite_eq, ha]
    calc
      _ = ∑ v ∈ s, c u a v * (∑ x ∈ s, c v x w * T_perm N x m t) := by
        rw [forward s closed _ _ hu]
        apply Finset.sum_congr rfl
        intro v hv
        rw [monk u hu v hv, ih t v w hv hw]
      _ = ∑ x ∈ s, (∑ v ∈ s, c u a v * c v x w) * T_perm N x m t := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      _ = ∑ x ∈ s, (∑ v ∈ s, c a x v * c u v w) * T_perm N x m t := by
        exact Finset.sum_congr rfl fun x hx => by rw [assoc u hu a ha x hx w hw]
      _ = ∑ v ∈ s, c u v w * (∑ x ∈ s, c a x v * T_perm N x m t) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := Finset.sum_congr rfl fun v hv => by rw [← ih t a v ha hv, ht v hv]

lemma distribute {α β : Type} (s : Finset α) (l : List β) (f : α → β → Int) :
    (∑ x ∈ s, listSumInt l (f x)) = listSumInt l (fun y => ∑ x ∈ s, f x y) := by
  induction l with
  | nil => simp [listSumInt]
  | cons y ys ih => simp only [listSumInt, Finset.sum_add_distrib, ih]

lemma listScale {α : Type} (l : List α) (k : Int) (f : α → Int) :
    k * listSumInt l f = listSumInt l (fun x => k * f x) := by
  induction l <;> simp [listSumInt, mul_add, *]

lemma detect (s : Finset (Fin N → Fin N)) (m : Nat) (coeff : (Fin N → Fin N) → Int)
    (h : ∀ r, ∑ x ∈ s, coeff x * T_perm N x m r = 0)
    (v : Fin N → Fin N) (hv : v ∈ s) (l : List (Int × (Fin m → Fin (N-1))))
    (hl : ∀ x ∈ s, listSumInt l (fun p => p.1 * T_perm N x m p.2) =
      if permEqB N v x then 1 else 0) : coeff v = 0 := by
  classical
  calc
    _ = ∑ x ∈ s, coeff x * listSumInt l (fun p => p.1 * T_perm N x m p.2) := by
      symm
      trans ∑ x ∈ s, (if v = x then coeff x else 0)
      · exact Finset.sum_congr rfl fun x hx => by simp [hl x hx, permTrue, mul_ite]
      · simp [Finset.sum_ite_eq, hv]
    _ = listSumInt l (fun p => p.1 * (∑ x ∈ s, coeff x * T_perm N x m p.2)) := by
      simp_rw [listScale, mul_left_comm (a := coeff _), distribute, Finset.mul_sum]
    _ = 0 := by
      simp only [h, mul_zero]
      clear hl
      induction l <;> simp [listSumInt, *]

lemma generic (l : List (Fin N → Fin N)) (c : (Fin N → Fin N) → (Fin N → Fin N) → (Fin N → Fin N) → Int)
    (hd : noDupPerm N l) (hi : memPerm N (idPerm N) l)
    (hc : ∀ u, memPerm N u l → ∀ a b : Fin N, a.val < b.val → memPerm N (compSwap u a b) l)
    (hl : ∀ v w, memPerm N v l → memPerm N w l →
      c (idPerm N) v w = if permEqB N v w then 1 else 0)
    (hr : ∀ u w, memPerm N u l → memPerm N w l →
      c u (idPerm N) w = if permEqB N u w then 1 else 0)
    (ha : ∀ u v x w, memPerm N u l → memPerm N v l → memPerm N x l → memPerm N w l →
      listSumInt l (fun y => c u v y * c y x w) = listSumInt l (fun y => c v x y * c u y w))
    (hm : ∀ u w, memPerm N u l → memPerm N w l → ∀ r : Fin (N-1),
      c u (simple r) w = T_skew N u w 1 (fun _ => r)) :
    ∀ u w, memPerm N u l → memPerm N w l → ∀ m r,
      T_skew N u w m r = listSumInt l (fun v => c u v w * T_perm N v m r) := by
  classical
  have hd' := listDistinct.mp hd
  simp only [listSum l hd', listMem, ← List.mem_toFinset] at *
  intro u w hu hw m r
  exact expand _ c hi (fun u hu => hc u hu) (fun v hv w hw => hl v w hv hw)
    (fun u hu w hw => hr u w hu hw) (fun u hu v hv x hx w hw => ha u v x w hu hv hx hw)
    (fun u hu w hw => hm u w hu hw) m r u w hu hw

lemma basis3Expand :
    ∀ u w, memPerm 3 u basis3 → memPerm 3 w basis3 → ∀ m r,
      T_skew 3 u w m r = listSumInt basis3 (fun v => cFl3 u v w * T_perm 3 v m r) := by
  apply generic
  · simp only [basis3, noDupPerm, memPerm]; decide +kernel
  · simp only [basis3, memPerm]; decide +kernel
  · intro u hu
    rw [listMem, List.mem_iff_get] at hu
    obtain ⟨i, rfl⟩ := hu
    exact (show ∀ (i : Fin 6) (a b : Fin 3), a.val < b.val →
      memPerm 3 (compSwap (basis3.get i) a b) basis3 by
        simp only [basis3, memPerm]; decide +kernel) i
  · simp only [listMem, ← List.forall_mem_iff_get]
    exact (by
      intro v w hv hw
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hv
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hw
      exact (show ∀ i j : Fin 6, cFl3 (idPerm 3) (basis3.get i) (basis3.get j) =
        (if permEqB 3 (basis3.get i) (basis3.get j) then 1 else 0) by decide +kernel) i j)
  · have h : ∀ i j : Fin 6, cFl3 (basis3.get i) (idPerm 3) (basis3.get j) =
        (if permEqB 3 (basis3.get i) (basis3.get j) then 1 else 0) := by decide +kernel
    intro u w hu hw
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (listMem.mp hu)
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp (listMem.mp hw)
    exact h i j
  · have h : ∀ i j k t : Fin 6,
        listSumInt basis3 (fun y => cFl3 (basis3.get i) (basis3.get j) y * cFl3 y (basis3.get k) (basis3.get t)) =
        listSumInt basis3 (fun y => cFl3 (basis3.get j) (basis3.get k) y * cFl3 (basis3.get i) y (basis3.get t)) := by
      decide +kernel
    intro u v x w hu hv hx hw
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (listMem.mp hu)
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp (listMem.mp hv)
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp (listMem.mp hx)
    obtain ⟨t, rfl⟩ := List.mem_iff_get.mp (listMem.mp hw)
    exact h i j k t
  · have h : ∀ (i j : Fin 6) (r : Fin 2), cFl3 (basis3.get i) (simple r) (basis3.get j) =
        T_skew 3 (basis3.get i) (basis3.get j) 1 (fun _ => r) := by decide +kernel
    intro u w hu hw
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (listMem.mp hu)
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp (listMem.mp hw)
    exact h i j

lemma basis3Independent (m : Nat) (coeff : (Fin 3 → Fin 3) → Int)
    (h : ∀ r, listSumInt basis3 (fun v => coeff v * T_perm 3 v m r) = 0)
    (v : Fin 3 → Fin 3) (hv : memPerm 3 v basis3) (hd : invCount 3 v = m) : coeff v = 0 := by
  subst m
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (listMem.mp hv)
  let word (i : Fin 6) (j : Fin (invCount 3 (basis3.get i))) : Fin 2 :=
    if i = 2 ∨ i = 4 ∨ (i = 5 ∧ j.val = 1) then 1 else 0
  have hword : ∀ i j : Fin 6, T_perm 3 (basis3.get j) (invCount 3 (basis3.get i)) (word i) =
      if permEqB 3 (basis3.get i) (basis3.get j) then 1 else 0 := by decide +kernel
  classical
  have hd' : basis3.Nodup := listDistinct.mp (by simp only [basis3, noDupPerm, memPerm]; decide +kernel)
  specialize h (word i)
  rw [listSum _ hd'] at h
  have he (x : Fin 3 → Fin 3) (hx : x ∈ basis3.toFinset) :
      T_perm 3 x (invCount 3 (basis3.get i)) (word i) =
        if basis3.get i = x then 1 else 0 := by
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hx)
    simpa only [permTrue] using hword i j
  rw [Finset.sum_congr rfl (fun x hx => congrArg (coeff x * ·) (he x hx))] at h
  have hi : basis3.get i ∈ basis3.toFinset := List.mem_toFinset.mpr (listMem.mp hv)
  simpa [mul_ite, Finset.sum_ite_eq, hi] using h

end OMA.P_mo_313951

open OMA.P_mo_313951

theorem OMA.solution : type_of% @OMA.S_mo_313951.main := by
  refine ⟨⟨?_, fun _ => rootExpansion⟩, ?_, ?_, ⟨basis3Expand, basis3Independent⟩⟩
  · intros; unfold rootVec; omega
  · intro N u w m r
    classical
    rw [iter]
    simp [deltaPerm, permTrue, ite_mul, Finset.sum_ite_eq]
  · intro N l c hd hi hc hl hr ha hm
    refine ⟨generic l c hd hi hc hl hr ha hm, ?_⟩
    intro m coeff h generate v hv hvlen
    classical
    obtain ⟨words, hwords⟩ := generate v hv hvlen
    have hd' := listDistinct.mp hd
    simp only [listSum l hd', listMem, ← List.mem_toFinset] at h hv hwords
    exact detect l.toFinset m coeff h v hv words hwords
