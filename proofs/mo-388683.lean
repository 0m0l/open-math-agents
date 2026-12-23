import OMAStatements.S_mo_388683
import Mathlib

open OMA.S_mo_388683

namespace OMA.P_mo_388683

lemma tail_valid {a : Nat} {l : List Nat} (h : IsValidPart (a::l)) : IsValidPart l := by
  obtain ⟨hp, ha⟩ := h
  cases l with
  | nil => simp [IsValidPart, IsAntitone]
  | cons b l => exact ⟨fun p hm => hp p (by simp [hm]), ha.2⟩

lemma bound_head {l : List Nat} (h : IsAntitone l) (p : Nat) (hp : p ∈ l) : p ≤ firstPart l := by
  induction l with
  | nil => simp at hp
  | cons a l ih =>
    rw [List.mem_cons] at hp
    change p ≤ a
    rcases hp with rfl | hp
    · exact le_rfl
    · cases l with
      | nil => simp at hp
      | cons b l =>
        change b ≤ a ∧ IsAntitone (b::l) at h
        exact (ih h.2 hp).trans h.1

lemma row_bound {l : List Nat} (h : IsAntitone l) (i : Nat) : l.getD i 0 ≤ firstPart l := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem l 0 hi]
    exact bound_head h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default l 0 (by omega : l.length ≤ i)]
    omega

lemma valid_cons {a : Nat} {l : List Nat} (ha : 0 < a) (hv : IsValidPart l)
    (hb : firstPart l ≤ a) : IsValidPart (a::l) := by
  constructor
  · simp only [List.mem_cons]
    rintro p (rfl | hp)
    · exact ha
    · exact hv.1 p hp
  · cases l with
    | nil => trivial
    | cons b l => exact ⟨hb, hv.2⟩

lemma col_cons (a : Nat) (l : List Nat) (j : Nat) :
    colLen (a::l) j = (if j ≤ a then 1 else 0) + colLen l j := by
  by_cases h : j ≤ a <;> simp [colLen, h, Nat.add_comm]

lemma col_zero {l : List Nat} (j : Nat) (h : ∀ p ∈ l, p < j) : colLen l j = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [col_cons, if_neg (by have := h a (by simp); omega), ih (fun p hp => h p (by simp [hp]))]

lemma col_mono (l : List Nat) {j k : Nat} (h : j ≤ k) : colLen l k ≤ colLen l j := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [col_cons, col_cons]
    split <;> split <;> omega

lemma box {l : List Nat} (h : IsValidPart l) (i j : Nat) :
    j < l.getD i 0 ↔ i < colLen l (j+1) := by
  induction l generalizing i with
  | nil => simp [colLen]
  | cons a l ih =>
    have hv := tail_valid h
    rw [col_cons]
    by_cases hj : j < a
    · rw [if_pos (by omega)]
      cases i with
      | zero => simp [hj]
      | succ i =>
        change j < l.getD i 0 ↔ i+1 < 1 + colLen l (j+1)
        rw [ih hv]
        omega
    · rw [if_neg (by omega)]
      have hz : colLen l (j+1) = 0 := col_zero _ (fun p hp => by
        have := bound_head h.2 p (List.mem_cons_of_mem a hp)
        change p ≤ a at this
        omega)
      have hb := row_bound h.2 i
      change (a::l).getD i 0 ≤ a at hb
      omega

lemma col_one {l : List Nat} (h : IsValidPart l) : colLen l 1 = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [col_cons, if_pos (by have := h.1 a (by simp); omega), ih (tail_valid h)]
    simp [Nat.add_comm]

lemma conj_len (l : List Nat) : (conjParts l).length = firstPart l := by simp [conjParts]

lemma conj_get {l : List Nat} (h : IsValidPart l) (i : Nat) :
    (conjParts l).getD i 0 = colLen l (i+1) := by
  by_cases hi : i < firstPart l
  · rw [List.getD_eq_getElem _ 0 (by simpa [conj_len] using hi)]
    simp [conjParts]
  · rw [List.getD_eq_default _ 0 (by rw [conj_len]; omega)]
    symm
    exact col_zero _ (fun p hp => by have := bound_head h.2 p hp; omega)

lemma antitone_adj (l : List Nat)
    (h : ∀ i, l.getD (i+1) 0 ≤ l.getD i 0) : IsAntitone l := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    cases l with
    | nil => trivial
    | cons b l =>
      exact ⟨h 0, ih (fun i => h (i+1))⟩

lemma conj_valid {l : List Nat} (h : IsValidPart l) : IsValidPart (conjParts l) := by
  constructor
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    rw [← List.getD_eq_getElem _ 0 hi, conj_get h, ← box h 0 i]
    rw [conj_len] at hi
    cases l <;> simpa [firstPart] using hi
  · apply antitone_adj
    intro i
    rw [conj_get h, conj_get h]
    exact col_mono l (by omega)

lemma first_conj {l : List Nat} (h : IsValidPart l) : firstPart (conjParts l) = l.length := by
  have he : firstPart (conjParts l) = (conjParts l).getD 0 0 := by cases conjParts l <;> rfl
  rw [he, conj_get h, col_one h]

lemma conj_twice {l : List Nat} (h : IsValidPart l) : conjParts (conjParts l) = l := by
  apply List.ext_getElem
  · rw [conj_len, first_conj h]
  · intro i hi hj
    rw [← List.getD_eq_getElem _ 0 hi, ← List.getD_eq_getElem _ 0 hj, conj_get (conj_valid h)]
    have eq : ∀ j, j < colLen (conjParts l) (i+1) ↔ j < l.getD i 0 := by
      intro j
      rw [← box (conj_valid h) j i, conj_get h, ← box h i j]
    have h₁ := eq (colLen (conjParts l) (i+1))
    have h₂ := eq (l.getD i 0)
    omega

lemma row_in {l : List Nat} {i j : Nat} (h : j < l.getD i 0) : i < l.length := by
  by_contra hn
  rw [List.getD_eq_default l 0 (by omega : l.length ≤ i)] at h
  omega

lemma core_conj {l : List Nat} (h : IsValidPart l) (t : Nat) :
    IsTCore t (conjParts l) ↔ IsTCore t l := by
  have forward : ∀ l : List Nat, IsValidPart l → IsTCore t l → IsTCore t (conjParts l) := by
    intro l hv hc i j hi hj
    rw [conj_get hv] at hj
    have hb := (box hv j i).2 hj
    have hc' := hc j i (row_in hb) hb
    have he := conj_get (conj_valid hv) j
    rw [conj_twice hv] at he
    unfold hookLen at hc' ⊢
    rw [conj_get hv, ← he, Nat.add_comm (colLen l (i+1) - (j+1))] at *
    exact hc'
  constructor
  · intro hc
    simpa [conj_twice h] using forward _ (conj_valid h) hc
  · exact forward _ h

lemma sum_pad (l : List Nat) (f : Nat → Nat) (hf : f 0 = 0) (n : Nat)
    (h : IsValidPart l) (hn : firstPart l ≤ n) :
    ((List.range n).map (fun j => f (colLen l (j+1)))).sum =
      ((conjParts l).map f).sum := by
  induction n with
  | zero =>
    have hz : firstPart l = 0 := by omega
    simp [conjParts, hz]
  | succ n ih =>
    by_cases hn' : firstPart l ≤ n
    · rw [List.range_succ, List.map_append, List.sum_append, ih hn']
      have hz : colLen l (n+1) = 0 := col_zero _ (fun p hp => by have := bound_head h.2 p hp; omega)
      simp [hz, hf]
    · have he : firstPart l = n+1 := by omega
      simp [conjParts, he, List.map_map, Function.comp_def]

lemma sum_ind (a n : Nat) :
    ((List.range n).map (fun j => if j+1 ≤ a then 1 else 0)).sum = min a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_singleton, List.sum_singleton]
    split <;> omega

lemma sum_cols (l : List Nat) (h : IsValidPart l) (n : Nat) (hn : firstPart l ≤ n) :
    ((List.range n).map (fun j => colLen l (j+1))).sum = size l := by
  induction l with
  | nil => simp [colLen, size]
  | cons a l ih =>
    have ht := row_bound h.2 1
    have ht : firstPart l ≤ a := by
      cases l <;> exact ht
    change a ≤ n at hn
    simp only [col_cons, List.sum_map_add, sum_ind, ih (tail_valid h) (ht.trans hn), size, List.sum_cons]
    omega

lemma size_conj {l : List Nat} (h : IsValidPart l) : size (conjParts l) = size l := by
  simpa [size, conjParts] using sum_cols l h (firstPart l) le_rfl

lemma nu_conj {l : List Nat} (h : IsValidPart l) : nuT (conjParts l) = -nuT l := by
  simp [nuT, conj_twice h]

lemma nu_self {l : List Nat} (h : conjParts l = l) : nuT l = 0 := by
  simp [nuT, h]

lemma rho_valid {l : List Nat} (h : IsValidPart l) : IsValidPart (rho l) :=
  valid_cons (by omega) h (by omega)

lemma first_rho (l : List Nat) : firstPart (rho l) = firstPart l + 2 := rfl

lemma size_rho (l : List Nat) : size (rho l) = size l + firstPart l + 2 := by
  simp [size, rho]
  omega

lemma core_rho {l : List Nat} (h : IsValidPart l) :
    IsTCore 3 (rho l) ↔ IsTCore 3 l := by
  constructor
  · intro hc i j hi hj
    have hb := col_mono l (show j+1 ≤ j+1 from le_rfl)
    have hx := row_bound h.2 i
    have hh := (box h i j).1 hj
    have hc' := hc (i+1) j (by simp [rho]; omega) (by simpa [rho] using hj)
    simpa only [hookLen, rho, List.getD_cons_succ, col_cons, if_pos (show j+1 ≤ firstPart l+2 by omega),
      show 1 + colLen l (j+1) - (i+1+1) = colLen l (j+1) - (i+1) by omega] using hc'
  · intro hc i j hi hj
    cases i with
    | succ i =>
      have hj' : j < l.getD i 0 := by simpa [rho] using hj
      have hx := row_bound h.2 i
      have hc' := hc i j (row_in hj') hj'
      simpa only [hookLen, rho, List.getD_cons_succ, col_cons, if_pos (show j+1 ≤ firstPart l+2 by omega),
        show 1 + colLen l (j+1) - (i+1+1) = colLen l (j+1) - (i+1) by omega] using hc'
    | zero =>
      change j < firstPart l + 2 at hj
      simp only [hookLen, rho, List.getD_cons_zero, col_cons, if_pos (show j+1 ≤ firstPart l+2 by omega)]
      by_cases hb : j < firstPart l
      · have hh : j < l.getD 0 0 := by cases l <;> simpa [firstPart] using hb
        have hc' := hc 0 j (row_in hh) hh
        have hp := (box h 0 j).1 hh
        have he : l.getD 0 0 = firstPart l := by cases l <;> rfl
        unfold hookLen at hc'
        rw [he] at hc'
        simp only [Nat.zero_add] at hc' ⊢
        omega
      · have hz : colLen l (j+1) = 0 := col_zero _ (fun p hp => by have := bound_head h.2 p hp; omega)
        omega

lemma choose_step (a : Nat) : (a+1)*((a+1)-1)/2 = a*(a-1)/2 + a := by
  have he : (a+1)*((a+1)-1) = a*(a-1)+2*a := by
    cases a <;> simp <;> ring
  omega

lemma eta_rho_conj {l : List Nat} (h : IsValidPart l) :
    eta (conjParts (rho l)) = eta (conjParts l) + size l := by
  unfold eta
  rw [← sum_pad l (fun a => a*(a-1)/2) (by decide) (firstPart l+2) h (by omega)]
  unfold conjParts
  rw [first_rho]
  simp only [List.map_map, Function.comp_def]
  have he : ∀ j ∈ List.range (firstPart l+2),
      colLen (rho l) (j+1) * (colLen (rho l) (j+1)-1)/2 =
        colLen l (j+1) * (colLen l (j+1)-1)/2 + colLen l (j+1) := by
    intro j hj
    have hh : j < firstPart l+2 := List.mem_range.mp hj
    rw [rho, col_cons, if_pos (by omega), Nat.add_comm 1, choose_step]
  rw [List.map_congr_left he, List.sum_map_add, sum_cols l h _ (by omega)]

lemma nu_rho {l : List Nat} (h : IsValidPart l) :
    2 * nuT (rho l) = 2 * nuT l - 2*(size l : Int) +
       ((firstPart l : Int)+2)*((firstPart l : Int)+1) := by
  have he := eta_rho_conj h
  have hc : 2 * ((firstPart l+2)*(firstPart l+1)/2) = (firstPart l+2)*(firstPart l+1) := by
    have hh := Nat.two_dvd_mul_add_one (firstPart l+1)
    change 2 ∣ (firstPart l+1)*(firstPart l+2) at hh
    rw [mul_comm (firstPart l+1)] at hh
    omega
  unfold nuT
  rw [he]
  simp only [eta, rho, List.map_cons, List.sum_cons]
  simp only [show firstPart l + 2 - 1 = firstPart l+1 by omega]
  push_cast
  have hh := congrArg (fun n : Nat => (n : Int)) hc
  push_cast at hh
  linarith

lemma iter_form {l : List Nat} (h : IsValidPart l) (k : Nat) :
    IsValidPart (rhoIter k l) ∧ (IsTCore 3 (rhoIter k l) ↔ IsTCore 3 l) ∧
    firstPart (rhoIter k l) = firstPart l + 2*k ∧
    size (rhoIter k l) = size l+k*firstPart l+k*(k+1) ∧
    6*nuT (rhoIter k l) = 6*nuT l-6*(k:Int)*(size l:Int)+
    3*(k:Int)*(firstPart l:Int)*(firstPart l:Int)+
    3*(k:Int)*((k:Int)+2)*(firstPart l:Int)+(k:Int)*((k:Int)+1)*(2*(k:Int)+1) := by
  induction k with
  | zero => simp [rhoIter, h]
  | succ k ih =>
    obtain ⟨hv, hc, hf, hs, hn⟩ := ih
    have he := nu_rho hv
    simp only [rhoIter, first_rho, size_rho, hf, hs] at *
    refine ⟨rho_valid hv, (core_rho hv).trans hc, by omega, by ring, ?_⟩
    push_cast at *
    linear_combination 3*he + hn

lemma stairs (m : Nat) :
    IsValidPart (staircase m) ∧ firstPart (staircase m) = m ∧
    (staircase m).length = m ∧ (∀ i, (staircase m).getD i 0 = m-i) ∧
    colLen (staircase m) 1 = m ∧ 2*size (staircase m) = m*(m+1) := by
  induction m with
  | zero => simp [staircase, IsValidPart, IsAntitone, firstPart, size, colLen]
  | succ m ih =>
    obtain ⟨hv,hf,hl,hg,hc,hs⟩ := ih
    have hv' : IsValidPart (staircase (m+1)) := valid_cons (by omega) hv (by omega)
    refine ⟨hv', rfl, by simp [staircase, hl], ?_, ?_, ?_⟩
    · intro i
      cases i with
      | zero => rfl
      | succ i =>
        change (staircase m).getD i 0 = m+1-(i+1)
        rw [hg]
        omega
    · rw [col_one hv']
      simp [staircase, hl]
    · change 2*((m+1)+size (staircase m)) = _
      nlinarith

lemma stairs_col (m j : Nat) : colLen (staircase m) (j+1) = m-j := by
  have h := stairs m
  have he : ∀ i, i < colLen (staircase m) (j+1) ↔ i < m-j := by
    intro i
    rw [← box h.1, h.2.2.2.1]
    omega
  have h1 := he (m-j)
  have h2 := he (colLen (staircase m) (j+1))
  omega

lemma stairs_conj (m : Nat) : conjParts (staircase m) = staircase m := by
  have h := stairs m
  apply List.ext_getElem
  · rw [conj_len, h.2.1, h.2.2.1]
  · intro i hi hj
    rw [← List.getD_eq_getElem _ 0 hi, ← List.getD_eq_getElem _ 0 hj, conj_get h.1, stairs_col, h.2.2.2.1]

lemma stairs_core (m : Nat) : IsTCore 2 (staircase m) := by
  intro i j hi hj
  have h := stairs m
  rw [h.2.2.2.1] at hj
  simp only [hookLen, h.2.2.2.1, stairs_col]
  omega

end OMA.P_mo_388683

open OMA.P_mo_388683

theorem OMA.solution : type_of% @OMA.S_mo_388683.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l h
    exact ⟨conj_valid h, size_conj h, conj_twice h, nu_conj h, nu_self, core_conj h⟩
  · intro l k h
    obtain ⟨hv,hc,hf,hs,hn⟩ := iter_form h k
    refine ⟨hv,hc,hs,hn,?_,?_⟩
    · intro a ha hself hsz hfp
      have hnu := nu_self hself
      rw [hnu, hsz, hfp] at hn
      constructor
      · rw [hs, hsz, hfp]
        have he : 3*a-1 = 3*a-2+1 := by omega
        rw [he]
        ring
      · push_cast [Nat.cast_sub (show 2 ≤ 3*a by omega)] at hn
        linarith
    · intro a hself hsz hfp
      have hnu := nu_self hself
      rw [hnu, hsz, hfp] at hn
      constructor
      · rw [hs, hsz, hfp]
        ring
      · push_cast at hn
        linarith
  · intro m
    exact ⟨(stairs m).1, stairs_conj m, stairs_core m, (stairs m).2.2.2.2.2, nu_self (stairs_conj m)⟩
  · refine ⟨by simp [rho, firstPart, IsValidPart, IsAntitone], ?_, by decide, ?_⟩
    · intro i j hi hj
      change i < 2 at hi
      interval_cases i
      · change j < 3 at hj
        interval_cases j <;> decide
      · change j < 1 at hj
        interval_cases j <;> decide
    · intro h
      exact h 0 1 (by decide) (by decide) (by decide)
