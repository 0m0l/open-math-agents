import OMAStatements.S_mo_248514

namespace OMA.S_mo_248514

/-! ## Section 1: Finite Sum & Count Toolbox and Pillar 1 (Abstract AR Quivers) -/

private theorem sumRange_congr {f g : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    sumRange f n = sumRange g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem sumRange_add (f g : Nat → Nat) (n : Nat) :
    sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange, ih]
    omega

private theorem sumRange_zero (n : Nat) : sumRange (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumRange, ih]

private theorem sumRange_const (c n : Nat) : sumRange (fun _ => c) n = n * c := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange, ih, Nat.succ_mul]

private theorem sumRange_swap (f : Nat → Nat → Nat) (m n : Nat) :
    sumRange (fun i => sumRange (fun j => f i j) n) m =
    sumRange (fun j => sumRange (fun i => f i j) m) n := by
  induction m with
  | zero =>
    simp only [sumRange]
    symm
    exact sumRange_zero n
  | succ m ih =>
    simp only [sumRange, ih]
    rw [← sumRange_add]

private theorem sumRange_ite_single (a c n : Nat) :
    sumRange (fun i => if i = a then c else 0) n = if a < n then c else 0 := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange, ih]
    by_cases hna : n = a
    · subst hna
      have h1 : ¬ (n < n) := Nat.lt_irrefl n
      have h2 : n < n + 1 := Nat.lt_succ_self n
      simp [h1, h2]
    · by_cases hlt : a < n
      · have hlt2 : a < n + 1 := Nat.lt_succ_of_lt hlt
        simp [hna, hlt, hlt2]
      · have hlt2 : ¬ (a < n + 1) := by omega
        simp [hna, hlt, hlt2]

private theorem countRange_congr {p q : Nat → Bool} {n : Nat} (h : ∀ i, i < n → p i = q i) :
    countRange p n = countRange q n :=
  sumRange_congr (fun i hi => by rw [h i hi])

private theorem countRange_eq_single (a n : Nat) :
    countRange (fun i => decide (i = a)) n = if a < n then 1 else 0 := by
  unfold countRange
  refine Eq.trans (sumRange_congr (fun i _ => by
    by_cases h : i = a <;> simp [h])) (sumRange_ite_single a 1 n)

private theorem countRange_zero (n : Nat) : countRange (fun _ => false) n = 0 :=
  sumRange_zero n

private theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ x, f x = g x) :
    sumFin f = sumFin g :=
  sumRange_congr (fun i hi => by simp only [dif_pos hi, h])

private theorem sumFin_zero {n : Nat} : sumFin (fun _ : Fin n => 0) = 0 := by
  unfold sumFin
  refine Eq.trans (sumRange_congr (fun i hi => by simp [dif_pos hi])) (sumRange_zero n)

private theorem sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin (fun x => f x + g x) = sumFin f + sumFin g := by
  unfold sumFin
  rw [← sumRange_add]
  exact sumRange_congr (fun i hi => by simp [dif_pos hi])

private theorem sumFin_swap {m n : Nat} (f : Fin m → Fin n → Nat) :
    sumFin (fun x => sumFin (fun y => f x y)) = sumFin (fun y => sumFin (fun x => f x y)) := by
  unfold sumFin
  refine Eq.trans (b := (sumRange (fun i => sumRange (fun j =>
    if hi : i < m then if hj : j < n then f ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0) n) m)) ?_ ?_
  · apply sumRange_congr; intro i hi
    simp only [dif_pos hi]
  · rw [sumRange_swap]
    apply sumRange_congr; intro j hj
    simp only [dif_pos hj]

private theorem sumFin_ite_single {n : Nat} (a : Fin n) (c : Nat) :
    sumFin (fun x => if x = a then c else 0) = c := by
  unfold sumFin
  have h1 : sumRange (fun i => if h : i < n then (if (⟨i, h⟩ : Fin n) = a then c else 0) else 0) n =
      sumRange (fun i => if i = a.val then c else 0) n := by
    apply sumRange_congr; intro i hi
    simp only [dif_pos hi]
    by_cases hia : i = a.val
    · have hfeq : (⟨i, hi⟩ : Fin n) = a := Fin.ext hia
      simp [hia]
    · have hfne : (⟨i, hi⟩ : Fin n) ≠ a := fun h => hia (congrArg Fin.val h)
      simp [hia, hfne]
  rw [h1, sumRange_ite_single, if_pos a.isLt]

private theorem sumFin_bijection {n : Nat} (p q : Fin n → Bool) (f : Fin n → Fin n)
    (h g : Fin n → Nat)
    (hmap : ∀ x, p x = true → q (f x) = true)
    (hinj : ∀ x y, p x = true → p y = true → f x = f y → x = y)
    (hsurj : ∀ y, q y = true → ∃ x, p x = true ∧ f x = y)
    (hval : ∀ x, p x = true → h x = g (f x)) :
    sumFin (fun x => if p x then h x else 0) = sumFin (fun y => if q y then g y else 0) := by
  have hL : sumFin (fun x => if p x then h x else 0) =
      sumFin (fun x => sumFin (fun y => if p x && decide (f x = y) then h x else 0)) := by
    apply sumFin_congr; intro x
    cases hpx : p x
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      symm; exact sumFin_zero
    · simp only [Bool.true_and, ↓reduceIte]
      symm
      refine Eq.trans (b := (sumFin (fun y => if y = f x then h x else 0))) ?_ ?_
      · apply sumFin_congr; intro y
        by_cases hy : y = f x
        · subst hy; simp
        · have hy2 : f x ≠ y := fun h => hy h.symm
          simp [hy, hy2]
      · exact sumFin_ite_single (f x) (h x)
  have hR : sumFin (fun y => if q y then g y else 0) =
      sumFin (fun y => sumFin (fun x => if p x && decide (f x = y) then h x else 0)) := by
    apply sumFin_congr; intro y
    cases hqy : q y
    · simp only [Bool.false_eq_true, ↓reduceIte]
      symm
      refine Eq.trans (b := (sumFin (fun _ : Fin n => 0))) ?_ ?_
      · apply sumFin_congr; intro x
        cases hpx : p x
        · simp
        · have hne : f x ≠ y := fun heq => by
            have := hmap x hpx
            rw [heq, hqy] at this
            exact Bool.noConfusion this
          simp [hne]
      · exact sumFin_zero
    · simp only [↓reduceIte]
      rcases hsurj y hqy with ⟨x0, hx0p, hx0f⟩
      symm
      refine Eq.trans (b := (sumFin (fun x => if x = x0 then g y else 0))) ?_ ?_
      · apply sumFin_congr; intro x
        by_cases hx : x = x0
        · subst hx
          rw [hval x hx0p]; simp [hx0p, hx0f]
        · simp only [hx, ↓reduceIte]
          cases hpx : p x
          · simp
          · have hne : f x ≠ y := fun hfx => hx (hinj x x0 hpx hx0p (hfx.trans hx0f.symm))
            simp [hne]
      · exact sumFin_ite_single x0 (g y)
  rw [hL, sumFin_swap, ← hR]

private theorem ar_proj_inj_balance (Q : ARQuiver) : arProjRadSum Q = arInjCoradSum Q := by
  have htot : sumFin (arInDeg Q) = sumFin (arOutDeg Q) := by
    unfold arInDeg arOutDeg countFin
    exact sumFin_swap (fun x y => if Q.arr y x then 1 else 0)
  have hsplitIn : sumFin (arInDeg Q) =
      arProjRadSum Q + sumFin (fun x => if !Q.isProj x then arInDeg Q x else 0) := by
    unfold arProjRadSum
    rw [← sumFin_add]
    apply sumFin_congr; intro x
    cases Q.isProj x <;> simp
  have hsplitOut : sumFin (arOutDeg Q) =
      arInjCoradSum Q + sumFin (fun y => if !Q.isInj y then arOutDeg Q y else 0) := by
    unfold arInjCoradSum
    rw [← sumFin_add]
    apply sumFin_congr; intro y
    cases Q.isInj y <;> simp
  have hbij : sumFin (fun x => if !Q.isProj x then arInDeg Q x else 0) =
      sumFin (fun y => if !Q.isInj y then arOutDeg Q y else 0) := by
    apply sumFin_bijection (fun x => !Q.isProj x) (fun y => !Q.isInj y) Q.tau (arInDeg Q) (arOutDeg Q)
    · intro x hx
      have hx0 : Q.isProj x = false := by cases h : Q.isProj x <;> simp [h] at hx ⊢
      simp [Q.tau_nonInj x hx0]
    · intro x y hx hy hxy
      have hx0 : Q.isProj x = false := by cases h : Q.isProj x <;> simp [h] at hx ⊢
      have hy0 : Q.isProj y = false := by cases h : Q.isProj y <;> simp [h] at hy ⊢
      exact Q.tau_inj x y hx0 hy0 hxy
    · intro y hy
      have hy0 : Q.isInj y = false := by cases h : Q.isInj y <;> simp [h] at hy ⊢
      rcases Q.tau_surj y hy0 with ⟨x, hxp, hxt⟩
      exact ⟨x, by simp [hxp], hxt⟩
    · intro x hx
      have hx0 : Q.isProj x = false := by cases h : Q.isProj x <;> simp [h] at hx ⊢
      exact Q.mesh_deg x hx0
  omega

private theorem ar_mesh_counting (Q : ARQuiver)
    (hm : ∀ x : Fin Q.N, Q.isProj x = false →
      arInDeg Q x = 1 ∨ arInDeg Q x = 2 ∨ arInDeg Q x = 3) :
    arMiddleCount Q 1 + arArrowCount Q =
      2 * (Q.N - Q.n) + arProjRadSum Q + arMiddleCount Q 3 := by
  have hN : countFin Q.isProj + countFin (fun x => !Q.isProj x) = Q.N := by
    unfold countFin
    rw [← sumFin_add]
    have h1 : sumFin (fun x : Fin Q.N => (if Q.isProj x then 1 else 0) + (if !Q.isProj x then 1 else 0)) =
        sumFin (fun _ : Fin Q.N => 1) := by
      apply sumFin_congr; intro x; cases Q.isProj x <;> rfl
    rw [h1]
    unfold sumFin
    refine Eq.trans (b := sumRange (fun _ => 1) Q.N) (sumRange_congr (fun i hi => by simp [dif_pos hi])) ?_
    rw [sumRange_const, Nat.mul_one]
  have hnonProj : countFin (fun x => !Q.isProj x) = Q.N - Q.n := by
    have hp := Q.proj_count
    omega
  have hsumM : arMiddleCount Q 1 + arMiddleCount Q 2 + arMiddleCount Q 3 =
      countFin (fun x => !Q.isProj x) := by
    unfold arMiddleCount countFin
    rw [← sumFin_add, ← sumFin_add]
    apply sumFin_congr; intro x
    cases hpx : Q.isProj x
    · rcases hm x hpx with h | h | h <;> simp [hpx, h]
    · simp [hpx]
  have hsumArr : arArrowCount Q =
      arProjRadSum Q + arMiddleCount Q 1 + 2 * arMiddleCount Q 2 + 3 * arMiddleCount Q 3 := by
    have h1 : arArrowCount Q =
        arProjRadSum Q + sumFin (fun x => if !Q.isProj x then arInDeg Q x else 0) := by
      unfold arArrowCount arProjRadSum
      rw [← sumFin_add]
      apply sumFin_congr; intro x
      cases Q.isProj x <;> simp
    have h2 : sumFin (fun x => if !Q.isProj x then arInDeg Q x else 0) =
        arMiddleCount Q 1 + 2 * arMiddleCount Q 2 + 3 * arMiddleCount Q 3 := by
      have hmul2 : 2 * arMiddleCount Q 2 =
          sumFin (fun x => if !Q.isProj x && decide (arInDeg Q x = 2) then 2 else 0) := by
        unfold arMiddleCount countFin
        rw [Nat.two_mul, ← sumFin_add]
        apply sumFin_congr; intro x
        cases h : (!Q.isProj x && decide (arInDeg Q x = 2)) <;> simp [h]
      have hmul3 : 3 * arMiddleCount Q 3 =
          sumFin (fun x => if !Q.isProj x && decide (arInDeg Q x = 3) then 3 else 0) := by
        unfold arMiddleCount countFin
        have h3 : ∀ k, 3 * k = k + k + k := fun k => by omega
        rw [h3, ← sumFin_add, ← sumFin_add]
        apply sumFin_congr; intro x
        cases h : (!Q.isProj x && decide (arInDeg Q x = 3)) <;> simp [h]
      rw [hmul2, hmul3]
      unfold arMiddleCount countFin
      rw [← sumFin_add, ← sumFin_add]
      apply sumFin_congr; intro x
      cases hpx : Q.isProj x
      · rcases hm x hpx with h | h | h <;> simp [hpx, h]
      · simp [hpx]
    omega
  omega

private theorem ar_mesh_corollary (Q : ARQuiver)
    (hm : ∀ x : Fin Q.N, Q.isProj x = false →
      arInDeg Q x = 1 ∨ arInDeg Q x = 2 ∨ arInDeg Q x = 3)
    (hm3 : arMiddleCount Q 3 = 0)
    (harr : arArrowCount Q = 2 * (Q.N - Q.n))
    (hrad : arProjRadSum Q = Q.n - 1) :
    arMiddleCount Q 1 = Q.n - 1 := by
  have h := ar_mesh_counting Q hm
  omega

/-! ## Section 2: Pillar 2 — Universal `A_n / I` Theorem -/

private theorem noRelInRange_iff (Q : AnBoundQuiver) (l r : Nat) :
    noRelInRange Q l r = true ↔ ∀ a b, l ≤ a → a ≤ b → b ≤ r → Q.rel a b = false := by
  unfold noRelInRange
  rw [List.all_eq_true]
  constructor
  · intro h a b hla hab hbr
    have ha : a ∈ List.range (r + 1) := List.mem_range.mpr (by omega)
    have h1 := h a ha
    have hnotlt : ¬ (a < l) := by omega
    rw [if_neg hnotlt, List.all_eq_true] at h1
    have hb : b ∈ List.range (r + 1) := List.mem_range.mpr (by omega)
    have h2 := h1 b hb
    simp [hab] at h2
    exact h2
  · intro h a ha
    have har : a ≤ r := Nat.lt_succ_iff.mp (List.mem_range.mp ha)
    by_cases hal : a < l
    · rw [if_pos hal]
    · rw [if_neg hal, List.all_eq_true]
      intro b hb
      have hbr : b ≤ r := Nat.lt_succ_iff.mp (List.mem_range.mp hb)
      by_cases hab : a ≤ b
      · simp [hab, h a b (by omega) hab hbr]
      · simp [hab]

private theorem anAllowed_iff (Q : AnBoundQuiver) (l r : Nat) :
    anAllowed Q l r = true ↔
      l ≤ r ∧ r < Q.n ∧ ∀ a b, l ≤ a → a ≤ b → b ≤ r → Q.rel a b = false := by
  unfold anAllowed
  simp only [Bool.and_eq_true, decide_eq_true_eq, noRelInRange_iff, and_assoc]

private theorem anAllowed_diag (Q : AnBoundQuiver) {i : Nat} (hi : i < Q.n) :
    anAllowed Q i i = true := by
  rw [anAllowed_iff]
  refine ⟨Nat.le_refl i, hi, fun a b h1 _ h3 => ?_⟩
  cases hrel : Q.rel a b
  · rfl
  · have hdir := Q.rel_directed a b hrel
    omega

private theorem anAllowed_adj (Q : AnBoundQuiver) {i : Nat} (hi : i + 1 < Q.n) :
    anAllowed Q i (i + 1) = true := by
  rw [anAllowed_iff]
  refine ⟨by omega, hi, fun a b h1 _ h3 => ?_⟩
  cases hrel : Q.rel a b
  · rfl
  · have hdir := Q.rel_directed a b hrel
    omega

private theorem anAllowed_sub (Q : AnBoundQuiver) {l l' r' r : Nat}
    (h1 : l ≤ l') (h2 : l' ≤ r') (h3 : r' ≤ r) (hall : anAllowed Q l r = true) :
    anAllowed Q l' r' = true := by
  rw [anAllowed_iff] at hall ⊢
  refine ⟨h2, by omega, fun a b ha hab hb => hall.2.2 a b (by omega) hab (by omega)⟩

private theorem anAllowed_join (Q : AnBoundQuiver) {l i r : Nat}
    (hli : l < i) (hir : i < r) (hchg : Q.ori (i - 1) ≠ Q.ori i)
    (h1 : anAllowed Q l i = true) (h2 : anAllowed Q i r = true) :
    anAllowed Q l r = true := by
  rw [anAllowed_iff] at h1 h2 ⊢
  refine ⟨by omega, h2.2.1, fun a b ha hab hb => ?_⟩
  cases hrel : Q.rel a b
  · rfl
  · have ⟨hlen, _, hdir⟩ := Q.rel_directed a b hrel
    by_cases hbi : b ≤ i
    · have := h1.2.2 a b ha hab hbi
      rw [hrel] at this; exact Bool.noConfusion this
    · by_cases hai : i ≤ a
      · have := h2.2.2 a b hai hab hb
        rw [hrel] at this; exact Bool.noConfusion this
      · have heq1 := hdir (i - 1) (by omega) (by omega)
        have heq2 := hdir i (by omega) (by omega)
        exact False.elim (hchg (heq1.trans heq2.symm))

private theorem anLeftExtAux_spec (Q : AnBoundQuiver) (p : Nat) :
    ∀ k, k ≤ p → anAllowed Q k p = true →
      anLeftExtAux Q p k ≤ k ∧
      anAllowed Q (anLeftExtAux Q p k) p = true ∧
      (∀ j, anLeftExtAux Q p k ≤ j → j < k → Q.ori j = false) ∧
      (anLeftExtAux Q p k = 0 ∨ Q.ori (anLeftExtAux Q p k - 1) = true ∨
        anAllowed Q (anLeftExtAux Q p k - 1) p = false) := by
  intro k
  induction k with
  | zero =>
    intro _ hall
    exact ⟨Nat.le_refl 0, hall, fun j _ hj => by omega, Or.inl rfl⟩
  | succ k ih =>
    intro hkp hall
    simp only [anLeftExtAux]
    by_cases hcond : Q.ori k = false ∧ anAllowed Q k p = true
    · have hcondB : (Q.ori k = false && anAllowed Q k p) = true := by
        simp [hcond.1, hcond.2]
      rw [if_pos hcondB]
      rcases ih (by omega) hcond.2 with ⟨hle, ha, hori, hmax⟩
      refine ⟨by omega, ha, fun j hj1 hj2 => ?_, hmax⟩
      by_cases hjk : j < k
      · exact hori j hj1 hjk
      · have hjeq : j = k := by omega
        subst hjeq; exact hcond.1
    · have hcondB : ¬ ((Q.ori k = false && anAllowed Q k p) = true) := by
        intro hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact hcond hc
      rw [if_neg hcondB]
      refine ⟨Nat.le_refl _, hall, fun j hj1 hj2 => by omega, ?_⟩
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub]
      cases ho : Q.ori k
      · right; right
        cases ha : anAllowed Q k p
        · rfl
        · exact False.elim (hcond ⟨ho, ha⟩)
      · right; left; rfl

private theorem anLeftExt_spec (Q : AnBoundQuiver) {p : Nat} (hp : p < Q.n) :
    anLeftExt Q p ≤ p ∧
    anAllowed Q (anLeftExt Q p) p = true ∧
    (∀ j, anLeftExt Q p ≤ j → j < p → Q.ori j = false) ∧
    (anLeftExt Q p = 0 ∨ Q.ori (anLeftExt Q p - 1) = true ∨
      anAllowed Q (anLeftExt Q p - 1) p = false) :=
  anLeftExtAux_spec Q p p (Nat.le_refl p) (anAllowed_diag Q hp)

private theorem anLeftExt_unique (Q : AnBoundQuiver) {l p : Nat} (hp : p < Q.n)
    (hlp : l ≤ p) (hall : anAllowed Q l p = true)
    (hori : ∀ j, l ≤ j → j < p → Q.ori j = false)
    (hmax : l = 0 ∨ Q.ori (l - 1) = true ∨ anAllowed Q (l - 1) p = false) :
    l = anLeftExt Q p := by
  rcases anLeftExt_spec Q hp with ⟨hle, hall2, hori2, hmax2⟩
  by_cases hlt : l < anLeftExt Q p
  · rcases hmax2 with h0 | ho | hno
    · omega
    · have := hori (anLeftExt Q p - 1) (by omega) (by omega)
      rw [ho] at this; exact Bool.noConfusion this
    · have := anAllowed_sub Q (by omega : l ≤ anLeftExt Q p - 1) (by omega) (Nat.le_refl p) hall
      rw [hno] at this; exact Bool.noConfusion this
  · by_cases hgt : anLeftExt Q p < l
    · rcases hmax with h0 | ho | hno
      · omega
      · have := hori2 (l - 1) (by omega) (by omega)
        rw [ho] at this; exact Bool.noConfusion this
      · have := anAllowed_sub Q (by omega : anLeftExt Q p ≤ l - 1) (by omega) (Nat.le_refl p) hall2
        rw [hno] at this; exact Bool.noConfusion this
    · omega

private theorem anDualLeftExtAux_spec (Q : AnBoundQuiver) (p : Nat) :
    ∀ k, k ≤ p → anAllowed Q k p = true →
      anDualLeftExtAux Q p k ≤ k ∧
      anAllowed Q (anDualLeftExtAux Q p k) p = true ∧
      (∀ j, anDualLeftExtAux Q p k ≤ j → j < k → Q.ori j = true) ∧
      (anDualLeftExtAux Q p k = 0 ∨ Q.ori (anDualLeftExtAux Q p k - 1) = false ∨
        anAllowed Q (anDualLeftExtAux Q p k - 1) p = false) := by
  intro k
  induction k with
  | zero =>
    intro _ hall
    exact ⟨Nat.le_refl 0, hall, fun j _ hj => by omega, Or.inl rfl⟩
  | succ k ih =>
    intro hkp hall
    simp only [anDualLeftExtAux]
    by_cases hcond : Q.ori k = true ∧ anAllowed Q k p = true
    · have hcondB : (Q.ori k = true && anAllowed Q k p) = true := by
        simp [hcond.1, hcond.2]
      rw [if_pos hcondB]
      rcases ih (by omega) hcond.2 with ⟨hle, ha, hori, hmax⟩
      refine ⟨by omega, ha, fun j hj1 hj2 => ?_, hmax⟩
      by_cases hjk : j < k
      · exact hori j hj1 hjk
      · have hjeq : j = k := by omega
        subst hjeq; exact hcond.1
    · have hcondB : ¬ ((Q.ori k = true && anAllowed Q k p) = true) := by
        intro hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact hcond hc
      rw [if_neg hcondB]
      refine ⟨Nat.le_refl _, hall, fun j hj1 hj2 => by omega, ?_⟩
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub]
      cases ho : Q.ori k
      · right; left; rfl
      · right; right
        cases ha : anAllowed Q k p
        · rfl
        · exact False.elim (hcond ⟨ho, ha⟩)

private theorem anDualLeftExt_spec (Q : AnBoundQuiver) {p : Nat} (hp : p < Q.n) :
    anDualLeftExt Q p ≤ p ∧
    anAllowed Q (anDualLeftExt Q p) p = true ∧
    (∀ j, anDualLeftExt Q p ≤ j → j < p → Q.ori j = true) ∧
    (anDualLeftExt Q p = 0 ∨ Q.ori (anDualLeftExt Q p - 1) = false ∨
      anAllowed Q (anDualLeftExt Q p - 1) p = false) :=
  anDualLeftExtAux_spec Q p p (Nat.le_refl p) (anAllowed_diag Q hp)

private theorem anRightExtAux_spec (Q : AnBoundQuiver) (p : Nat) :
    ∀ fuel curr, p ≤ curr → curr + fuel = Q.n - 1 → curr < Q.n → anAllowed Q p curr = true →
      curr ≤ anRightExtAux Q p fuel curr ∧
      anRightExtAux Q p fuel curr < Q.n ∧
      anAllowed Q p (anRightExtAux Q p fuel curr) = true ∧
      (∀ j, curr ≤ j → j < anRightExtAux Q p fuel curr → Q.ori j = true) ∧
      (anRightExtAux Q p fuel curr + 1 = Q.n ∨ Q.ori (anRightExtAux Q p fuel curr) = false ∨
        anAllowed Q p (anRightExtAux Q p fuel curr + 1) = false) := by
  intro fuel
  induction fuel with
  | zero =>
    intro curr _ hsum hlt hall
    simp only [anRightExtAux]
    exact ⟨Nat.le_refl _, hlt, hall, fun j hj1 hj2 => by omega, Or.inl (by omega)⟩
  | succ fuel ih =>
    intro curr hpc hsum hlt hall
    simp only [anRightExtAux]
    have hlt1 : curr + 1 < Q.n := by omega
    by_cases hcond : Q.ori curr = true ∧ anAllowed Q p (curr + 1) = true
    · have hcondB : (curr + 1 < Q.n && Q.ori curr = true && anAllowed Q p (curr + 1)) = true := by
        simp [hlt1, hcond.1, hcond.2]
      rw [if_pos hcondB]
      rcases ih (curr + 1) (by omega) (by omega) hlt1 hcond.2 with ⟨hle, hlt2, ha, hori, hmax⟩
      refine ⟨by omega, hlt2, ha, fun j hj1 hj2 => ?_, hmax⟩
      by_cases hjc : j = curr
      · subst hjc; exact hcond.1
      · exact hori j (by omega) hj2
    · have hcondB : ¬ ((curr + 1 < Q.n && Q.ori curr = true && anAllowed Q p (curr + 1)) = true) := by
        intro hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact hcond ⟨hc.1.2, hc.2⟩
      rw [if_neg hcondB]
      refine ⟨Nat.le_refl _, hlt, hall, fun j hj1 hj2 => by omega, ?_⟩
      cases ho : Q.ori curr
      · right; left; rfl
      · right; right
        cases ha : anAllowed Q p (curr + 1)
        · rfl
        · exact False.elim (hcond ⟨ho, ha⟩)

private theorem anRightExt_spec (Q : AnBoundQuiver) {p : Nat} (hp : p < Q.n) :
    p ≤ anRightExt Q p ∧
    anRightExt Q p < Q.n ∧
    anAllowed Q p (anRightExt Q p) = true ∧
    (∀ j, p ≤ j → j < anRightExt Q p → Q.ori j = true) ∧
    (anRightExt Q p + 1 = Q.n ∨ Q.ori (anRightExt Q p) = false ∨
      anAllowed Q p (anRightExt Q p + 1) = false) :=
  anRightExtAux_spec Q p (Q.n - 1 - p) p (Nat.le_refl p) (by omega) hp (anAllowed_diag Q hp)

private theorem anRightExt_unique (Q : AnBoundQuiver) {p r : Nat} (hp : p < Q.n)
    (hpr : p ≤ r) (hall : anAllowed Q p r = true)
    (hori : ∀ j, p ≤ j → j < r → Q.ori j = true)
    (hmax : r + 1 = Q.n ∨ Q.ori r = false ∨ anAllowed Q p (r + 1) = false) :
    r = anRightExt Q p := by
  rcases anRightExt_spec Q hp with ⟨hle, hlt2, hall2, hori2, hmax2⟩
  by_cases hlt : r < anRightExt Q p
  · rcases hmax with h0 | ho | hno
    · omega
    · have := hori2 r hpr hlt
      rw [ho] at this; exact Bool.noConfusion this
    · have := anAllowed_sub Q (Nat.le_refl p) (by omega) (by omega : r + 1 ≤ anRightExt Q p) hall2
      rw [hno] at this; exact Bool.noConfusion this
  · by_cases hgt : anRightExt Q p < r
    · rcases hmax2 with h0 | ho | hno
      · have := (anAllowed_iff Q p r).mp hall; omega
      · have := hori (anRightExt Q p) hle hgt
        rw [ho] at this; exact Bool.noConfusion this
      · have := anAllowed_sub Q (Nat.le_refl p) (by omega) (by omega : anRightExt Q p + 1 ≤ r) hall
        rw [hno] at this; exact Bool.noConfusion this
    · omega

private theorem anDualRightExtAux_spec (Q : AnBoundQuiver) (p : Nat) :
    ∀ fuel curr, p ≤ curr → curr + fuel = Q.n - 1 → curr < Q.n → anAllowed Q p curr = true →
      curr ≤ anDualRightExtAux Q p fuel curr ∧
      anDualRightExtAux Q p fuel curr < Q.n ∧
      anAllowed Q p (anDualRightExtAux Q p fuel curr) = true ∧
      (∀ j, curr ≤ j → j < anDualRightExtAux Q p fuel curr → Q.ori j = false) ∧
      (anDualRightExtAux Q p fuel curr + 1 = Q.n ∨ Q.ori (anDualRightExtAux Q p fuel curr) = true ∨
        anAllowed Q p (anDualRightExtAux Q p fuel curr + 1) = false) := by
  intro fuel
  induction fuel with
  | zero =>
    intro curr _ hsum hlt hall
    simp only [anDualRightExtAux]
    exact ⟨Nat.le_refl _, hlt, hall, fun j hj1 hj2 => by omega, Or.inl (by omega)⟩
  | succ fuel ih =>
    intro curr hpc hsum hlt hall
    simp only [anDualRightExtAux]
    have hlt1 : curr + 1 < Q.n := by omega
    by_cases hcond : Q.ori curr = false ∧ anAllowed Q p (curr + 1) = true
    · have hcondB : (curr + 1 < Q.n && Q.ori curr = false && anAllowed Q p (curr + 1)) = true := by
        simp [hlt1, hcond.1, hcond.2]
      rw [if_pos hcondB]
      rcases ih (curr + 1) (by omega) (by omega) hlt1 hcond.2 with ⟨hle, hlt2, ha, hori, hmax⟩
      refine ⟨by omega, hlt2, ha, fun j hj1 hj2 => ?_, hmax⟩
      by_cases hjc : j = curr
      · subst hjc; exact hcond.1
      · exact hori j (by omega) hj2
    · have hcondB : ¬ ((curr + 1 < Q.n && Q.ori curr = false && anAllowed Q p (curr + 1)) = true) := by
        intro hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact hcond ⟨hc.1.2, hc.2⟩
      rw [if_neg hcondB]
      refine ⟨Nat.le_refl _, hlt, hall, fun j hj1 hj2 => by omega, ?_⟩
      cases ho : Q.ori curr
      · right; right
        cases ha : anAllowed Q p (curr + 1)
        · rfl
        · exact False.elim (hcond ⟨ho, ha⟩)
      · right; left; rfl

private theorem anDualRightExt_spec (Q : AnBoundQuiver) {p : Nat} (hp : p < Q.n) :
    p ≤ anDualRightExt Q p ∧
    anDualRightExt Q p < Q.n ∧
    anAllowed Q p (anDualRightExt Q p) = true ∧
    (∀ j, p ≤ j → j < anDualRightExt Q p → Q.ori j = false) ∧
    (anDualRightExt Q p + 1 = Q.n ∨ Q.ori (anDualRightExt Q p) = true ∨
      anAllowed Q p (anDualRightExt Q p + 1) = false) :=
  anDualRightExtAux_spec Q p (Q.n - 1 - p) p (Nat.le_refl p) (by omega) hp (anAllowed_diag Q hp)

private theorem anAllowed_leftHook (Q : AnBoundQuiver) {l r : Nat}
    (hl : 0 < l) (ho : Q.ori (l - 1) = true) (hall : anAllowed Q (l - 1) r = true) :
    anAllowed Q (anLeftExt Q (l - 1)) r = true := by
  have hlt : l - 1 < Q.n := by
    have := (anAllowed_iff Q (l - 1) r).mp hall; omega
  rcases anLeftExt_spec Q hlt with ⟨hle, ha1, hori, _⟩
  by_cases heq : anLeftExt Q (l - 1) = l - 1
  · rw [heq]; exact hall
  · by_cases hlr : l - 1 = r
    · rw [← hlr]; exact ha1
    · have hchg : Q.ori (l - 1 - 1) ≠ Q.ori (l - 1) := by
        rw [hori (l - 1 - 1) (by omega) (by omega), ho]
        exact Bool.noConfusion
      have hlr2 : l - 1 < r := by
        have := (anAllowed_iff Q (l - 1) r).mp hall; omega
      exact anAllowed_join Q (by omega) hlr2 hchg ha1 hall

private theorem anAllowed_dualLeftHook (Q : AnBoundQuiver) {l r : Nat}
    (hl : 0 < l) (ho : Q.ori (l - 1) = false) (hall : anAllowed Q (l - 1) r = true) :
    anAllowed Q (anDualLeftExt Q (l - 1)) r = true := by
  have hlt : l - 1 < Q.n := by
    have := (anAllowed_iff Q (l - 1) r).mp hall; omega
  rcases anDualLeftExt_spec Q hlt with ⟨hle, ha1, hori, _⟩
  by_cases heq : anDualLeftExt Q (l - 1) = l - 1
  · rw [heq]; exact hall
  · by_cases hlr : l - 1 = r
    · rw [← hlr]; exact ha1
    · have hchg : Q.ori (l - 1 - 1) ≠ Q.ori (l - 1) := by
        rw [hori (l - 1 - 1) (by omega) (by omega), ho]
        exact Bool.noConfusion
      have hlr2 : l - 1 < r := by
        have := (anAllowed_iff Q (l - 1) r).mp hall; omega
      exact anAllowed_join Q (by omega) hlr2 hchg ha1 hall

private theorem anAllowed_rightHook (Q : AnBoundQuiver) {l r : Nat}
    (hr : r + 1 < Q.n) (ho : Q.ori r = false) (hall : anAllowed Q l (r + 1) = true) :
    anAllowed Q l (anRightExt Q (r + 1)) = true := by
  rcases anRightExt_spec Q hr with ⟨hle, _, ha2, hori, _⟩
  by_cases heq : anRightExt Q (r + 1) = r + 1
  · rw [heq]; exact hall
  · by_cases hlr : l = r + 1
    · rw [hlr]; exact ha2
    · have hchg : Q.ori (r + 1 - 1) ≠ Q.ori (r + 1) := by
        have hsub : r + 1 - 1 = r := by omega
        rw [hsub, ho, hori (r + 1) (Nat.le_refl _) (by omega)]
        exact Bool.noConfusion
      have hlr2 : l < r + 1 := by
        have := (anAllowed_iff Q l (r + 1)).mp hall; omega
      exact anAllowed_join Q hlr2 (by omega) hchg hall ha2

private theorem anAllowed_dualRightHook (Q : AnBoundQuiver) {l r : Nat}
    (hr : r + 1 < Q.n) (ho : Q.ori r = true) (hall : anAllowed Q l (r + 1) = true) :
    anAllowed Q l (anDualRightExt Q (r + 1)) = true := by
  rcases anDualRightExt_spec Q hr with ⟨hle, _, ha2, hori, _⟩
  by_cases heq : anDualRightExt Q (r + 1) = r + 1
  · rw [heq]; exact hall
  · by_cases hlr : l = r + 1
    · rw [hlr]; exact ha2
    · have hchg : Q.ori (r + 1 - 1) ≠ Q.ori (r + 1) := by
        have hsub : r + 1 - 1 = r := by omega
        rw [hsub, ho, hori (r + 1) (Nat.le_refl _) (by omega)]
        exact Bool.noConfusion
      have hlr2 : l < r + 1 := by
        have := (anAllowed_iff Q l (r + 1)).mp hall; omega
      exact anAllowed_join Q hlr2 (by omega) hchg hall ha2

private theorem anAllowed_proj (Q : AnBoundQuiver) {i : Nat} (hi : i < Q.n) :
    anAllowed Q (anLeftExt Q i) (anRightExt Q i) = true := by
  rcases anLeftExt_spec Q hi with ⟨hleL, haL, horiL, _⟩
  rcases anRightExt_spec Q hi with ⟨hleR, _, haR, horiR, _⟩
  by_cases hL : anLeftExt Q i = i
  · rw [hL]; exact haR
  · by_cases hR : anRightExt Q i = i
    · rw [hR]; exact haL
    · have hchg : Q.ori (i - 1) ≠ Q.ori i := by
        rw [horiL (i - 1) (by omega) (by omega), horiR i (Nat.le_refl _) (by omega)]
        exact Bool.noConfusion
      exact anAllowed_join Q (by omega) (by omega) hchg haL haR

private theorem anLeftArrow_ne (Q : AnBoundQuiver) {l1 r1 l2 r2 : Nat}
    (h : anLeftArrow Q l1 r1 l2 r2 = true) : r1 = r2 ∧ l1 ≠ l2 := by
  unfold anLeftArrow at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hr, ha1⟩, ha2⟩, hcase⟩
  refine ⟨hr, ?_⟩
  rcases hcase with ⟨⟨⟨hl1, _⟩, _⟩, hl2eq⟩ | ⟨⟨⟨hl2, _⟩, _⟩, hl1eq⟩
  · have hlt : l1 - 1 < Q.n := by have := (anAllowed_iff Q l1 r1).mp ha1; omega
    have hle := (anLeftExt_spec Q hlt).1
    omega
  · have hlt : l2 - 1 < Q.n := by have := (anAllowed_iff Q l2 r2).mp ha2; omega
    have hle := (anDualLeftExt_spec Q hlt).1
    omega

private theorem anRightArrow_ne (Q : AnBoundQuiver) {l1 r1 l2 r2 : Nat}
    (h : anRightArrow Q l1 r1 l2 r2 = true) : l1 = l2 ∧ r1 ≠ r2 := by
  unfold anRightArrow at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hl, _⟩, _⟩, hcase⟩
  refine ⟨hl, ?_⟩
  rcases hcase with ⟨⟨⟨hr1, _⟩, _⟩, hr2eq⟩ | ⟨⟨⟨hr2, _⟩, _⟩, hr1eq⟩
  · have hle := (anRightExt_spec Q hr1).1
    omega
  · have hle := (anDualRightExt_spec Q hr2).1
    omega

private def anLeftInDeg (Q : AnBoundQuiver) (l r : Nat) : Nat :=
  countRange (fun l1 => anLeftArrow Q l1 r l r) Q.n

private def anRightInDeg (Q : AnBoundQuiver) (l r : Nat) : Nat :=
  countRange (fun r1 => anRightArrow Q l r1 l r) Q.n

private theorem anInDeg_split (Q : AnBoundQuiver) (l r : Nat) :
    anInDeg Q l r = anLeftInDeg Q l r + anRightInDeg Q l r := by
  have hdisj : ∀ l1 r1, (if anArrow Q l1 r1 l r then 1 else 0) =
      (if anLeftArrow Q l1 r1 l r then 1 else 0) + (if anRightArrow Q l1 r1 l r then 1 else 0) := by
    intro l1 r1
    unfold anArrow
    cases hL : anLeftArrow Q l1 r1 l r
    · simp
    · cases hR : anRightArrow Q l1 r1 l r
      · simp
      · have h1 := anLeftArrow_ne Q hL
        have h2 := anRightArrow_ne Q hR
        omega
  unfold anInDeg countRange
  refine Eq.trans (b := (sumRange (fun l1 => sumRange (fun r1 =>
      (if anLeftArrow Q l1 r1 l r then 1 else 0) + (if anRightArrow Q l1 r1 l r then 1 else 0)) Q.n) Q.n)) ?_ ?_
  · apply sumRange_congr; intro l1 _
    apply sumRange_congr; intro r1 _
    exact hdisj l1 r1
  · have hadd : ∀ l1, sumRange (fun r1 =>
        (if anLeftArrow Q l1 r1 l r then 1 else 0) + (if anRightArrow Q l1 r1 l r then 1 else 0)) Q.n =
        sumRange (fun r1 => if anLeftArrow Q l1 r1 l r then 1 else 0) Q.n +
        sumRange (fun r1 => if anRightArrow Q l1 r1 l r then 1 else 0) Q.n :=
      fun l1 => sumRange_add _ _ Q.n
    rw [sumRange_congr (fun l1 _ => hadd l1), sumRange_add]
    congr 1
    · unfold anLeftInDeg countRange
      apply sumRange_congr; intro l1 _
      refine Eq.trans (b := (sumRange (fun r1 => if r1 = r then (if anLeftArrow Q l1 r l r then 1 else 0) else 0) Q.n)) ?_ ?_
      · apply sumRange_congr; intro r1 _
        by_cases hrr : r1 = r
        · subst hrr; simp
        · simp only [hrr, ↓reduceIte]
          cases hL : anLeftArrow Q l1 r1 l r
          · rfl
          · exact False.elim (hrr (anLeftArrow_ne Q hL).1)
      · rw [sumRange_ite_single]
        by_cases hrl : r < Q.n
        · simp [hrl]
        · simp only [hrl, ↓reduceIte]
          by_cases hL : anLeftArrow Q l1 r l r = true
          · unfold anLeftArrow at hL
            simp only [Bool.and_eq_true] at hL
            have := (anAllowed_iff Q l r).mp hL.1.2
            omega
          · rw [if_neg hL]
    · unfold anRightInDeg countRange
      rw [sumRange_swap]
      apply sumRange_congr; intro r1 _
      refine Eq.trans (b := (sumRange (fun l1 => if l1 = l then (if anRightArrow Q l r1 l r then 1 else 0) else 0) Q.n)) ?_ ?_
      · apply sumRange_congr; intro l1 _
        by_cases hll : l1 = l
        · subst hll; simp
        · simp only [hll, ↓reduceIte]
          cases hR : anRightArrow Q l1 r1 l r
          · rfl
          · exact False.elim (hll (anRightArrow_ne Q hR).1)
      · rw [sumRange_ite_single]
        by_cases hll : l < Q.n
        · simp [hll]
        · simp only [hll, ↓reduceIte]
          by_cases hR : anRightArrow Q l r1 l r = true
          · unfold anRightArrow at hR
            simp only [Bool.and_eq_true] at hR
            have := (anAllowed_iff Q l r).mp hR.1.2
            omega
          · rw [if_neg hR]

private theorem anLeftArrowCount_eq (Q : AnBoundQuiver) :
    sumRange (fun l => sumRange (fun r => if anAllowed Q l r then anLeftInDeg Q l r else 0) Q.n) Q.n =
    anStringCount Q - Q.n := by
  -- Swap outer sums to fix r first
  rw [sumRange_swap]
  have hperR : ∀ r, r < Q.n →
      sumRange (fun l => if anAllowed Q l r then anLeftInDeg Q l r else 0) Q.n + 1 =
      countRange (fun l => anAllowed Q l r) Q.n := by
    intro r hr
    -- Rewrite LHS as double sum over l2, l1 of (if anLeftArrow Q l1 r l2 r then 1 else 0)
    have hdrop : sumRange (fun l2 => if anAllowed Q l2 r then anLeftInDeg Q l2 r else 0) Q.n =
        sumRange (fun l2 => sumRange (fun l1 => if anLeftArrow Q l1 r l2 r then 1 else 0) Q.n) Q.n := by
      apply sumRange_congr; intro l2 _
      cases ha2 : anAllowed Q l2 r
      · simp only [Bool.false_eq_true, ↓reduceIte]
        symm
        refine Eq.trans (b := (sumRange (fun _ => 0) Q.n)) ?_ ?_
        · apply sumRange_congr; intro l1 _
          unfold anLeftArrow; simp [ha2]
        · exact sumRange_zero Q.n
      · rfl
    rw [hdrop]
    -- Split anLeftArrow into hook (l2 < l1) and cohook (l1 < l2)
    let isHook (l1 l2 : Nat) : Bool :=
      anAllowed Q l1 r && anAllowed Q l2 r &&
      decide (0 < l1) && Q.ori (l1 - 1) && anAllowed Q (l1 - 1) r &&
      decide (l2 = anLeftExt Q (l1 - 1))
    let isCohook (l1 l2 : Nat) : Bool :=
      anAllowed Q l1 r && anAllowed Q l2 r &&
      decide (0 < l2) && !Q.ori (l2 - 1) && anAllowed Q (l2 - 1) r &&
      decide (l1 = anDualLeftExt Q (l2 - 1))
    have hsplit : ∀ l1 l2, (if anLeftArrow Q l1 r l2 r then 1 else 0) =
        (if isHook l1 l2 then 1 else 0) + (if isCohook l1 l2 then 1 else 0) := by
      intro l1 l2
      have hdisj : ¬ (isHook l1 l2 = true ∧ isCohook l1 l2 = true) := by
        rintro ⟨hh, hc⟩
        simp only [isHook, isCohook, Bool.and_eq_true, decide_eq_true_eq] at hh hc
        have hlt1 : l1 - 1 < Q.n := by have := (anAllowed_iff Q l1 r).mp hh.1.1.1.1.1; omega
        have hlt2 : l2 - 1 < Q.n := by have := (anAllowed_iff Q l2 r).mp hc.1.1.1.1.2; omega
        have hle1 := (anLeftExt_spec Q hlt1).1
        have hle2 := (anDualLeftExt_spec Q hlt2).1
        omega
      cases hh : isHook l1 l2 <;> cases hc : isCohook l1 l2
      · have hne : anLeftArrow Q l1 r l2 r = false := by
          unfold anLeftArrow
          cases h1 : anAllowed Q l1 r <;> cases h2 : anAllowed Q l2 r
          · simp
          · simp
          · simp
          · simp only [isHook, isCohook, h1, h2, Bool.true_and] at hh hc
            simp [hh, hc]
        simp [hne]
      · have heq : anLeftArrow Q l1 r l2 r = true := by
          unfold anLeftArrow
          simp only [isCohook, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
          rcases hc with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
          subst h6; simp [h1, h2, h3, h4, h5]
        simp [heq]
      · have heq : anLeftArrow Q l1 r l2 r = true := by
          unfold anLeftArrow
          simp only [isHook, Bool.and_eq_true, decide_eq_true_eq] at hh
          rcases hh with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
          subst h6; simp [h1, h2, h3, h4, h5]
        simp [heq]
      · exact False.elim (hdisj ⟨hh, hc⟩)
    have hsumSplit : sumRange (fun l2 => sumRange (fun l1 => if anLeftArrow Q l1 r l2 r then 1 else 0) Q.n) Q.n =
        sumRange (fun l1 => sumRange (fun l2 => if isHook l1 l2 then 1 else 0) Q.n) Q.n +
        sumRange (fun l2 => sumRange (fun l1 => if isCohook l1 l2 then 1 else 0) Q.n) Q.n := by
      refine Eq.trans (b := (sumRange (fun l2 =>
          sumRange (fun l1 => if isHook l1 l2 then 1 else 0) Q.n +
          sumRange (fun l1 => if isCohook l1 l2 then 1 else 0) Q.n) Q.n)) ?_ ?_
      · apply sumRange_congr; intro l2 _
        rw [← sumRange_add]
        apply sumRange_congr; intro l1 _
        exact hsplit l1 l2
      · rw [sumRange_add, sumRange_swap]
    rw [hsumSplit]
    -- Evaluate hook sum over l2 for each l1
    have hhookSum : sumRange (fun l1 => sumRange (fun l2 => if isHook l1 l2 then 1 else 0) Q.n) Q.n =
        sumRange (fun l => if 0 < l ∧ l ≤ r ∧ anAllowed Q (l - 1) r = true ∧ Q.ori (l - 1) = true then 1 else 0) Q.n := by
      apply sumRange_congr; intro l1 hl1
      by_cases hc : 0 < l1 ∧ l1 ≤ r ∧ anAllowed Q (l1 - 1) r = true ∧ Q.ori (l1 - 1) = true
      · rw [if_pos hc]
        have ha1 : anAllowed Q l1 r = true := anAllowed_sub Q (by omega) hc.2.1 (Nat.le_refl r) hc.2.2.1
        have ha2 : anAllowed Q (anLeftExt Q (l1 - 1)) r = true :=
          anAllowed_leftHook Q hc.1 hc.2.2.2 hc.2.2.1
        have hlt2 : anLeftExt Q (l1 - 1) < Q.n := by
          have := (anAllowed_iff Q (anLeftExt Q (l1 - 1)) r).mp ha2; omega
        refine Eq.trans (b := (sumRange (fun l2 => if l2 = anLeftExt Q (l1 - 1) then 1 else 0) Q.n)) ?_ ?_
        · apply sumRange_congr; intro l2 _
          by_cases h2 : l2 = anLeftExt Q (l1 - 1)
          · subst h2; simp [isHook, ha1, ha2, hc.1, hc.2.2.1, hc.2.2.2]
          · simp [isHook, h2]
        · rw [sumRange_ite_single, if_pos hlt2]
      · rw [if_neg hc]
        refine Eq.trans (b := (sumRange (fun _ => 0) Q.n)) ?_ ?_
        · apply sumRange_congr; intro l2 _
          cases hh : isHook l1 l2
          · rfl
          · simp only [isHook, Bool.and_eq_true, decide_eq_true_eq] at hh
            have hle := (anAllowed_iff Q l1 r).mp hh.1.1.1.1.1
            exact False.elim (hc ⟨hh.1.1.1.2, hle.1, hh.1.2, hh.1.1.2⟩)
        · exact sumRange_zero Q.n
    -- Evaluate cohook sum over l1 for each l2
    have hcohookSum : sumRange (fun l2 => sumRange (fun l1 => if isCohook l1 l2 then 1 else 0) Q.n) Q.n =
        sumRange (fun l => if 0 < l ∧ l ≤ r ∧ anAllowed Q (l - 1) r = true ∧ Q.ori (l - 1) = false then 1 else 0) Q.n := by
      apply sumRange_congr; intro l2 hl2
      by_cases hc : 0 < l2 ∧ l2 ≤ r ∧ anAllowed Q (l2 - 1) r = true ∧ Q.ori (l2 - 1) = false
      · rw [if_pos hc]
        have ha2 : anAllowed Q l2 r = true := anAllowed_sub Q (by omega) hc.2.1 (Nat.le_refl r) hc.2.2.1
        have ha1 : anAllowed Q (anDualLeftExt Q (l2 - 1)) r = true :=
          anAllowed_dualLeftHook Q hc.1 hc.2.2.2 hc.2.2.1
        have hlt1 : anDualLeftExt Q (l2 - 1) < Q.n := by
          have := (anAllowed_iff Q (anDualLeftExt Q (l2 - 1)) r).mp ha1; omega
        refine Eq.trans (b := (sumRange (fun l1 => if l1 = anDualLeftExt Q (l2 - 1) then 1 else 0) Q.n)) ?_ ?_
        · apply sumRange_congr; intro l1 _
          by_cases h1 : l1 = anDualLeftExt Q (l2 - 1)
          · subst h1; simp [isCohook, ha1, ha2, hc.1, hc.2.2.1, hc.2.2.2]
          · simp [isCohook, h1]
        · rw [sumRange_ite_single, if_pos hlt1]
      · rw [if_neg hc]
        refine Eq.trans (b := (sumRange (fun _ => 0) Q.n)) ?_ ?_
        · apply sumRange_congr; intro l1 _
          cases hh : isCohook l1 l2
          · rfl
          · simp only [isCohook, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hh
            have hle := (anAllowed_iff Q l2 r).mp hh.1.1.1.1.2
            exact False.elim (hc ⟨hh.1.1.1.2, hle.1, hh.1.2, hh.1.1.2⟩)
        · exact sumRange_zero Q.n
    rw [hhookSum, hcohookSum, ← sumRange_add]
    -- Combine hook + cohook into: sum_{l < n} [0 < l ∧ l ≤ r ∧ anAllowed (l - 1) r]
    have hcomb : sumRange (fun l =>
        (if 0 < l ∧ l ≤ r ∧ anAllowed Q (l - 1) r = true ∧ Q.ori (l - 1) = true then 1 else 0) +
        (if 0 < l ∧ l ≤ r ∧ anAllowed Q (l - 1) r = true ∧ Q.ori (l - 1) = false then 1 else 0)) Q.n =
        sumRange (fun l => if 0 < l ∧ l ≤ r ∧ anAllowed Q (l - 1) r = true then 1 else 0) Q.n := by
      apply sumRange_congr; intro l _
      cases Q.ori (l - 1) <;> by_cases hc : 0 < l ∧ l ≤ r ∧ anAllowed Q (l - 1) r = true <;> simp [hc]
    rw [hcomb]
    -- Direct induction on k <= r:
    have hshift2 : ∀ k, k ≤ r →
        sumRange (fun l => if 0 < l ∧ l ≤ r ∧ anAllowed Q (l - 1) r = true then 1 else 0) (k + 1) =
        sumRange (fun l => if anAllowed Q l r = true then 1 else 0) k := by
      intro k
      induction k with
      | zero =>
        intro _; simp [sumRange]
      | succ k ih =>
        intro hkr
        have hprev := ih (by omega)
        change sumRange (fun l => if 0 < l ∧ l ≤ r ∧ anAllowed Q (l - 1) r = true then 1 else 0) (k + 1) +
          (if 0 < k + 1 ∧ k + 1 ≤ r ∧ anAllowed Q (k + 1 - 1) r = true then 1 else 0) =
          sumRange (fun l => if anAllowed Q l r = true then 1 else 0) k +
          (if anAllowed Q k r = true then 1 else 0)
        rw [hprev]
        have hcond : (0 < k + 1 ∧ k + 1 ≤ r ∧ anAllowed Q (k + 1 - 1) r = true) ↔
            anAllowed Q k r = true := by
          constructor
          · intro h; exact h.2.2
          · intro h; exact ⟨by omega, by omega, h⟩
        by_cases ha : anAllowed Q k r = true
        · rw [if_pos (hcond.mpr ha), if_pos ha]
        · rw [if_neg (fun h => ha (hcond.mp h)), if_neg ha]
    have htail1 : ∀ m, r + 1 ≤ m →
        sumRange (fun l => if 0 < l ∧ l ≤ r ∧ anAllowed Q (l - 1) r = true then 1 else 0) m =
        sumRange (fun l => if 0 < l ∧ l ≤ r ∧ anAllowed Q (l - 1) r = true then 1 else 0) (r + 1) := by
      intro m
      induction m with
      | zero => intro h; omega
      | succ m ih =>
        intro hm
        by_cases heq : m = r
        · subst heq; rfl
        · change sumRange (fun l => if 0 < l ∧ l ≤ r ∧ anAllowed Q (l - 1) r = true then 1 else 0) m +
            (if 0 < m ∧ m ≤ r ∧ anAllowed Q (m - 1) r = true then 1 else 0) = _
          rw [ih (by omega), if_neg (fun h => by omega), Nat.add_zero]
    have htail2 : ∀ m, r + 1 ≤ m →
        sumRange (fun l => if anAllowed Q l r = true then 1 else 0) m =
        sumRange (fun l => if anAllowed Q l r = true then 1 else 0) (r + 1) := by
      intro m
      induction m with
      | zero => intro h; omega
      | succ m ih =>
        intro hm
        by_cases heq : m = r
        · subst heq; rfl
        · change sumRange (fun l => if anAllowed Q l r = true then 1 else 0) m +
            (if anAllowed Q m r = true then 1 else 0) = _
          rw [ih (by omega)]
          have hno : anAllowed Q m r = false := by
            cases ha : anAllowed Q m r
            · rfl
            · have := (anAllowed_iff Q m r).mp ha; omega
          simp [hno]
    rw [htail1 Q.n (by omega), hshift2 r (Nat.le_refl r)]
    unfold countRange
    rw [htail2 Q.n (by omega)]
    simp only [sumRange, anAllowed_diag Q hr, ↓reduceIte]
  -- Sum hperR over r < Q.n
  have hsumAll : sumRange (fun r => sumRange (fun l => if anAllowed Q l r then anLeftInDeg Q l r else 0) Q.n) Q.n + Q.n =
      anStringCount Q := by
    have hconst : Q.n = sumRange (fun _ => 1) Q.n := by rw [sumRange_const, Nat.mul_one]
    refine Eq.trans (b := sumRange (fun r => sumRange (fun l => if anAllowed Q l r then anLeftInDeg Q l r else 0) Q.n) Q.n + sumRange (fun _ => 1) Q.n) (by rw [← hconst]) ?_
    rw [← sumRange_add]
    refine Eq.trans (b := (sumRange (fun r => countRange (fun l => anAllowed Q l r) Q.n) Q.n)) ?_ ?_
    · apply sumRange_congr; intro r hr
      exact hperR r hr
    · unfold anStringCount countRange
      exact sumRange_swap (fun r l => if anAllowed Q l r then 1 else 0) Q.n Q.n
  omega

private theorem anRightArrowCount_eq (Q : AnBoundQuiver) :
    sumRange (fun l => sumRange (fun r => if anAllowed Q l r then anRightInDeg Q l r else 0) Q.n) Q.n =
    anStringCount Q - Q.n := by
  have hperL : ∀ l, l < Q.n →
      sumRange (fun r => if anAllowed Q l r then anRightInDeg Q l r else 0) Q.n + 1 =
      countRange (fun r => anAllowed Q l r) Q.n := by
    intro l hl
    have hdrop : sumRange (fun r2 => if anAllowed Q l r2 then anRightInDeg Q l r2 else 0) Q.n =
        sumRange (fun r2 => sumRange (fun r1 => if anRightArrow Q l r1 l r2 then 1 else 0) Q.n) Q.n := by
      apply sumRange_congr; intro r2 _
      cases ha2 : anAllowed Q l r2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        symm
        refine Eq.trans (b := (sumRange (fun _ => 0) Q.n)) ?_ ?_
        · apply sumRange_congr; intro r1 _
          unfold anRightArrow; simp [ha2]
        · exact sumRange_zero Q.n
      · rfl
    rw [hdrop]
    let isHook (r1 r2 : Nat) : Bool :=
      anAllowed Q l r1 && anAllowed Q l r2 &&
      decide (r1 + 1 < Q.n) && !Q.ori r1 && anAllowed Q l (r1 + 1) &&
      decide (r2 = anRightExt Q (r1 + 1))
    let isCohook (r1 r2 : Nat) : Bool :=
      anAllowed Q l r1 && anAllowed Q l r2 &&
      decide (r2 + 1 < Q.n) && Q.ori r2 && anAllowed Q l (r2 + 1) &&
      decide (r1 = anDualRightExt Q (r2 + 1))
    have hsplit : ∀ r1 r2, (if anRightArrow Q l r1 l r2 then 1 else 0) =
        (if isHook r1 r2 then 1 else 0) + (if isCohook r1 r2 then 1 else 0) := by
      intro r1 r2
      have hdisj : ¬ (isHook r1 r2 = true ∧ isCohook r1 r2 = true) := by
        rintro ⟨hh, hc⟩
        simp only [isHook, isCohook, Bool.and_eq_true, decide_eq_true_eq] at hh hc
        have hle1 := (anRightExt_spec Q hh.1.1.1.2).1
        have hle2 := (anDualRightExt_spec Q hc.1.1.1.2).1
        omega
      cases hh : isHook r1 r2 <;> cases hc : isCohook r1 r2
      · have hne : anRightArrow Q l r1 l r2 = false := by
          unfold anRightArrow
          cases h1 : anAllowed Q l r1 <;> cases h2 : anAllowed Q l r2
          · simp
          · simp
          · simp
          · simp only [isHook, isCohook, h1, h2, Bool.true_and] at hh hc
            simp [hh, hc]
        simp [hne]
      · have heq : anRightArrow Q l r1 l r2 = true := by
          unfold anRightArrow
          simp only [isCohook, Bool.and_eq_true, decide_eq_true_eq] at hc
          rcases hc with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
          subst h6; simp [h1, h2, h3, h4, h5]
        simp [heq]
      · have heq : anRightArrow Q l r1 l r2 = true := by
          unfold anRightArrow
          simp only [isHook, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hh
          rcases hh with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
          subst h6; simp [h1, h2, h3, h4, h5]
        simp [heq]
      · exact False.elim (hdisj ⟨hh, hc⟩)
    have hsumSplit : sumRange (fun r2 => sumRange (fun r1 => if anRightArrow Q l r1 l r2 then 1 else 0) Q.n) Q.n =
        sumRange (fun r1 => sumRange (fun r2 => if isHook r1 r2 then 1 else 0) Q.n) Q.n +
        sumRange (fun r2 => sumRange (fun r1 => if isCohook r1 r2 then 1 else 0) Q.n) Q.n := by
      refine Eq.trans (b := (sumRange (fun r2 =>
          sumRange (fun r1 => if isHook r1 r2 then 1 else 0) Q.n +
          sumRange (fun r1 => if isCohook r1 r2 then 1 else 0) Q.n) Q.n)) ?_ ?_
      · apply sumRange_congr; intro r2 _
        rw [← sumRange_add]
        apply sumRange_congr; intro r1 _
        exact hsplit r1 r2
      · rw [sumRange_add, sumRange_swap]
    rw [hsumSplit]
    have hhookSum : sumRange (fun r1 => sumRange (fun r2 => if isHook r1 r2 then 1 else 0) Q.n) Q.n =
        sumRange (fun r => if l ≤ r ∧ r + 1 < Q.n ∧ anAllowed Q l (r + 1) = true ∧ Q.ori r = false then 1 else 0) Q.n := by
      apply sumRange_congr; intro r1 _
      by_cases hc : l ≤ r1 ∧ r1 + 1 < Q.n ∧ anAllowed Q l (r1 + 1) = true ∧ Q.ori r1 = false
      · rw [if_pos hc]
        have ha1 : anAllowed Q l r1 = true := anAllowed_sub Q (Nat.le_refl l) hc.1 (by omega) hc.2.2.1
        have ha2 : anAllowed Q l (anRightExt Q (r1 + 1)) = true :=
          anAllowed_rightHook Q hc.2.1 hc.2.2.2 hc.2.2.1
        have hlt2 := (anRightExt_spec Q hc.2.1).2.1
        refine Eq.trans (b := (sumRange (fun r2 => if r2 = anRightExt Q (r1 + 1) then 1 else 0) Q.n)) ?_ ?_
        · apply sumRange_congr; intro r2 _
          by_cases h2 : r2 = anRightExt Q (r1 + 1)
          · subst h2; simp [isHook, ha1, ha2, hc.2.1, hc.2.2.1, hc.2.2.2]
          · simp [isHook, h2]
        · rw [sumRange_ite_single, if_pos hlt2]
      · rw [if_neg hc]
        refine Eq.trans (b := (sumRange (fun _ => 0) Q.n)) ?_ ?_
        · apply sumRange_congr; intro r2 _
          cases hh : isHook r1 r2
          · rfl
          · simp only [isHook, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hh
            have hle := (anAllowed_iff Q l r1).mp hh.1.1.1.1.1
            exact False.elim (hc ⟨hle.1, hh.1.1.1.2, hh.1.2, hh.1.1.2⟩)
        · exact sumRange_zero Q.n
    have hcohookSum : sumRange (fun r2 => sumRange (fun r1 => if isCohook r1 r2 then 1 else 0) Q.n) Q.n =
        sumRange (fun r => if l ≤ r ∧ r + 1 < Q.n ∧ anAllowed Q l (r + 1) = true ∧ Q.ori r = true then 1 else 0) Q.n := by
      apply sumRange_congr; intro r2 _
      by_cases hc : l ≤ r2 ∧ r2 + 1 < Q.n ∧ anAllowed Q l (r2 + 1) = true ∧ Q.ori r2 = true
      · rw [if_pos hc]
        have ha2 : anAllowed Q l r2 = true := anAllowed_sub Q (Nat.le_refl l) hc.1 (by omega) hc.2.2.1
        have ha1 : anAllowed Q l (anDualRightExt Q (r2 + 1)) = true :=
          anAllowed_dualRightHook Q hc.2.1 hc.2.2.2 hc.2.2.1
        have hlt1 := (anDualRightExt_spec Q hc.2.1).2.1
        refine Eq.trans (b := (sumRange (fun r1 => if r1 = anDualRightExt Q (r2 + 1) then 1 else 0) Q.n)) ?_ ?_
        · apply sumRange_congr; intro r1 _
          by_cases h1 : r1 = anDualRightExt Q (r2 + 1)
          · subst h1; simp [isCohook, ha1, ha2, hc.2.1, hc.2.2.1, hc.2.2.2]
          · simp [isCohook, h1]
        · rw [sumRange_ite_single, if_pos hlt1]
      · rw [if_neg hc]
        refine Eq.trans (b := (sumRange (fun _ => 0) Q.n)) ?_ ?_
        · apply sumRange_congr; intro r1 _
          cases hh : isCohook r1 r2
          · rfl
          · simp only [isCohook, Bool.and_eq_true, decide_eq_true_eq] at hh
            have hle := (anAllowed_iff Q l r2).mp hh.1.1.1.1.2
            exact False.elim (hc ⟨hle.1, hh.1.1.1.2, hh.1.2, hh.1.1.2⟩)
        · exact sumRange_zero Q.n
    rw [hhookSum, hcohookSum, ← sumRange_add]
    have hcomb : sumRange (fun r =>
        (if l ≤ r ∧ r + 1 < Q.n ∧ anAllowed Q l (r + 1) = true ∧ Q.ori r = false then 1 else 0) +
        (if l ≤ r ∧ r + 1 < Q.n ∧ anAllowed Q l (r + 1) = true ∧ Q.ori r = true then 1 else 0)) Q.n =
        sumRange (fun r => if l ≤ r ∧ r + 1 < Q.n ∧ anAllowed Q l (r + 1) = true then 1 else 0) Q.n := by
      apply sumRange_congr; intro r _
      cases Q.ori r <;> by_cases hc : l ≤ r ∧ r + 1 < Q.n ∧ anAllowed Q l (r + 1) = true <;> simp [hc]
    rw [hcomb]
    -- Compare sum_{r < n} [l <= r /\ r + 1 < n /\ anAllowed l (r + 1)] + 1 = sum_{r < n} [anAllowed l r]
    have hshift : ∀ m, l < m → m ≤ Q.n →
        sumRange (fun r => if l ≤ r ∧ r + 1 < m ∧ anAllowed Q l (r + 1) = true then 1 else 0) m + 1 =
        sumRange (fun r => if anAllowed Q l r = true then 1 else 0) m := by
      intro m
      induction m with
      | zero => intro h; omega
      | succ m ih =>
        intro hlm hm
        by_cases hlmEq : m = l
        · subst m
          have hzero1 : sumRange (fun r => if l ≤ r ∧ r + 1 < l + 1 ∧ anAllowed Q l (r + 1) = true then 1 else 0) (l + 1) = 0 := by
            refine Eq.trans (b := (sumRange (fun _ => 0) (l + 1))) ?_ ?_
            · apply sumRange_congr; intro r _; rw [if_neg (by omega)]
            · exact sumRange_zero (l + 1)
          have hzero2 : sumRange (fun r => if anAllowed Q l r = true then 1 else 0) l = 0 := by
            refine Eq.trans (b := (sumRange (fun _ => 0) l)) ?_ ?_
            · apply sumRange_congr; intro r hr
              have hno : anAllowed Q l r = false := by
                cases ha : anAllowed Q l r
                · rfl
                · have := (anAllowed_iff Q l r).mp ha; omega
              simp [hno]
            · exact sumRange_zero l
          rw [hzero1]
          simp only [sumRange, hzero2, anAllowed_diag Q hl, ↓reduceIte]
        · have hprev := ih (by omega) (by omega)
          -- Split LHS at m (which is 0 since m + 1 < m + 1 is false), and split m-1 term where r + 1 < m+1 vs r + 1 < m
          have hL : sumRange (fun r => if l ≤ r ∧ r + 1 < m + 1 ∧ anAllowed Q l (r + 1) = true then 1 else 0) (m + 1) =
              sumRange (fun r => if l ≤ r ∧ r + 1 < m ∧ anAllowed Q l (r + 1) = true then 1 else 0) m +
              (if anAllowed Q l m = true then 1 else 0) := by
            simp only [sumRange]
            rw [if_neg (fun h => by omega), Nat.add_zero]
            -- On 0..m-1, only r = m - 1 differs between r + 1 < m + 1 and r + 1 < m
            cases m with
            | zero => omega
            | succ m' =>
              simp only [sumRange]
              have hsame : sumRange (fun r => if l ≤ r ∧ r + 1 < m' + 2 ∧ anAllowed Q l (r + 1) = true then 1 else 0) m' =
                  sumRange (fun r => if l ≤ r ∧ r + 1 < m' + 1 ∧ anAllowed Q l (r + 1) = true then 1 else 0) m' := by
                apply sumRange_congr; intro r hr
                by_cases h1 : l ≤ r ∧ anAllowed Q l (r + 1) = true
                · rw [if_pos ⟨h1.1, by omega, h1.2⟩, if_pos ⟨h1.1, by omega, h1.2⟩]
                · rw [if_neg (fun h => h1 ⟨h.1, h.2.2⟩), if_neg (fun h => h1 ⟨h.1, h.2.2⟩)]
              have hneg : ¬ (l ≤ m' ∧ m' + 1 < m' + 1 ∧ anAllowed Q l (m' + 1) = true) := by omega
              rw [hsame, if_neg hneg, Nat.add_zero]
              by_cases ha : anAllowed Q l (m' + 1) = true
              · rw [if_pos (⟨by omega, by omega, ha⟩ : l ≤ m' ∧ m' + 1 < m' + 2 ∧ anAllowed Q l (m' + 1) = true), if_pos ha]
              · rw [if_neg (fun h => ha h.2.2), if_neg ha]
          rw [hL]
          simp only [sumRange]
          omega
    exact hshift Q.n hl (Nat.le_refl Q.n)
  have hsumAll : sumRange (fun l => sumRange (fun r => if anAllowed Q l r then anRightInDeg Q l r else 0) Q.n) Q.n + Q.n =
      anStringCount Q := by
    have hconst : Q.n = sumRange (fun _ => 1) Q.n := by rw [sumRange_const, Nat.mul_one]
    refine Eq.trans (b := sumRange (fun l => sumRange (fun r => if anAllowed Q l r then anRightInDeg Q l r else 0) Q.n) Q.n + sumRange (fun _ => 1) Q.n) (by rw [← hconst]) ?_
    rw [← sumRange_add]
    exact sumRange_congr (fun l hl => hperL l hl)
  omega

private theorem anArrowCount_eq (Q : AnBoundQuiver) :
    anArrowCount Q = 2 * (anStringCount Q - Q.n) := by
  unfold anArrowCount
  have h1 : sumRange (fun l => sumRange (fun r => if anAllowed Q l r then anInDeg Q l r else 0) Q.n) Q.n =
      sumRange (fun l => sumRange (fun r => if anAllowed Q l r then anLeftInDeg Q l r else 0) Q.n) Q.n +
      sumRange (fun l => sumRange (fun r => if anAllowed Q l r then anRightInDeg Q l r else 0) Q.n) Q.n := by
    rw [← sumRange_add]
    apply sumRange_congr; intro l _
    rw [← sumRange_add]
    apply sumRange_congr; intro r _
    cases anAllowed Q l r
    · rfl
    · exact anInDeg_split Q l r
  rw [h1, anLeftArrowCount_eq Q, anRightArrowCount_eq Q]
  omega

private theorem anLeftInDeg_le_one (Q : AnBoundQuiver) (l r : Nat) :
    anLeftInDeg Q l r ≤ 1 := by
  have huniq : ∀ l1 l1', anLeftArrow Q l1 r l r = true → anLeftArrow Q l1' r l r = true → l1 = l1' := by
    intro l1 l1' h1 h2
    unfold anLeftArrow at h1 h2
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1 h2
    rcases h1.2 with ⟨⟨⟨hl1pos, ho1⟩, ha1m⟩, hle1⟩ | ⟨⟨⟨hlpos, ho⟩, ham⟩, heq1⟩
    · rcases h2.2 with ⟨⟨⟨hl1pos', ho1'⟩, ha1m'⟩, hle1'⟩ | ⟨⟨⟨hlpos, ho⟩, ham⟩, _⟩
      · have hlt1 : l1 - 1 < Q.n := by have := (anAllowed_iff Q l1 r).mp h1.1.1.2; omega
        have hlt1' : l1' - 1 < Q.n := by have := (anAllowed_iff Q l1' r).mp h2.1.1.2; omega
        have hspec1 := anLeftExt_spec Q hlt1
        have hspec1' := anLeftExt_spec Q hlt1'
        by_cases hlt : l1 < l1'
        · have := hspec1'.2.2.1 (l1 - 1) (by omega) (by omega)
          rw [ho1] at this; exact Bool.noConfusion this
        · by_cases hgt : l1' < l1
          · have := hspec1.2.2.1 (l1' - 1) (by omega) (by omega)
            rw [ho1'] at this; exact Bool.noConfusion this
          · omega
      · have hlt1 : l1 - 1 < Q.n := by have := (anAllowed_iff Q l1 r).mp h1.1.1.2; omega
        have hle1_ext := (anLeftExt_spec Q hlt1).1
        have hmax := (anLeftExt_spec Q hlt1).2.2.2
        rw [← hle1] at hmax
        rcases hmax with h0 | hot | hno
        · omega
        · rw [ho] at hot; exact Bool.noConfusion hot
        · have hle1r := (anAllowed_iff Q l1 r).mp h1.1.1.2
          have hsub := anAllowed_sub Q (Nat.le_refl (l - 1)) (by omega) (by omega : l1 - 1 ≤ r) ham
          rw [hno] at hsub; exact Bool.noConfusion hsub
    · rcases h2.2 with ⟨⟨⟨hl1pos', ho1'⟩, ha1m'⟩, hle1'⟩ | ⟨_, heq2⟩
      · have hlt1' : l1' - 1 < Q.n := by have := (anAllowed_iff Q l1' r).mp h2.1.1.2; omega
        have hle1_ext' := (anLeftExt_spec Q hlt1').1
        have hmax := (anLeftExt_spec Q hlt1').2.2.2
        rw [← hle1'] at hmax
        rcases hmax with h0 | hot | hno
        · omega
        · rw [ho] at hot; exact Bool.noConfusion hot
        · have hle1r' := (anAllowed_iff Q l1' r).mp h2.1.1.2
          have hsub := anAllowed_sub Q (Nat.le_refl (l - 1)) (by omega) (by omega : l1' - 1 ≤ r) ham
          rw [hno] at hsub; exact Bool.noConfusion hsub
      · exact heq1.trans heq2.symm
  -- Any Bool predicate on [0..n-1] with at most one true index has countRange <= 1
  have hcnt : ∀ m, (∀ a b, a < m → b < m → anLeftArrow Q a r l r = true → anLeftArrow Q b r l r = true → a = b) →
      countRange (fun l1 => anLeftArrow Q l1 r l r) m ≤ 1 := by
    intro m
    induction m with
    | zero => intro _; simp [countRange, sumRange]
    | succ m ih =>
      intro hu
      unfold countRange
      simp only [sumRange]
      by_cases hm : anLeftArrow Q m r l r = true
      · rw [if_pos hm]
        have hzero : sumRange (fun i => if anLeftArrow Q i r l r = true then 1 else 0) m = 0 := by
          refine Eq.trans (b := (sumRange (fun _ => 0) m)) ?_ ?_
          · apply sumRange_congr; intro i hi
            cases hi2 : anLeftArrow Q i r l r
            · rfl
            · have := hu i m (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self m) hi2 hm
              omega
          · exact sumRange_zero m
        rw [hzero]
        exact Nat.le_refl 1
      · rw [if_neg hm, Nat.add_zero]
        exact ih (fun a b ha hb => hu a b (Nat.lt_succ_of_lt ha) (Nat.lt_succ_of_lt hb))
  exact hcnt Q.n (fun a b _ _ => huniq a b)

private theorem anRightInDeg_le_one (Q : AnBoundQuiver) (l r : Nat) :
    anRightInDeg Q l r ≤ 1 := by
  have huniq : ∀ r1 r1', anRightArrow Q l r1 l r = true → anRightArrow Q l r1' l r = true → r1 = r1' := by
    intro r1 r1' h1 h2
    unfold anRightArrow at h1 h2
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1 h2
    rcases h1.2 with ⟨⟨⟨hr1lt, ho1⟩, ha1p⟩, hre1⟩ | ⟨⟨⟨hrlt, ho⟩, hap⟩, heq1⟩
    · rcases h2.2 with ⟨⟨⟨hr1lt', ho1'⟩, ha1p'⟩, hre1'⟩ | ⟨⟨⟨hrlt, ho⟩, hap⟩, _⟩
      · have hspec1 := anRightExt_spec Q hr1lt
        have hspec1' := anRightExt_spec Q hr1lt'
        by_cases hlt : r1 < r1'
        · have := hspec1.2.2.2.1 r1' (by omega) (by omega)
          rw [ho1'] at this; exact Bool.noConfusion this
        · by_cases hgt : r1' < r1
          · have := hspec1'.2.2.2.1 r1 (by omega) (by omega)
            rw [ho1] at this; exact Bool.noConfusion this
          · omega
      · have hle1_ext := (anRightExt_spec Q hr1lt).1
        have hmax := (anRightExt_spec Q hr1lt).2.2.2.2
        rw [← hre1] at hmax
        rcases hmax with h0 | hof | hno
        · omega
        · rw [ho] at hof; exact Bool.noConfusion hof
        · have hle1 := (anAllowed_iff Q l r1).mp h1.1.1.2
          have hsub := anAllowed_sub Q (by omega : l ≤ r1 + 1) (by omega : r1 + 1 ≤ r + 1) (Nat.le_refl (r + 1)) hap
          rw [hno] at hsub; exact Bool.noConfusion hsub
    · rcases h2.2 with ⟨⟨⟨hr1lt', ho1'⟩, ha1p'⟩, hre1'⟩ | ⟨_, heq2⟩
      · have hle1_ext' := (anRightExt_spec Q hr1lt').1
        have hmax := (anRightExt_spec Q hr1lt').2.2.2.2
        rw [← hre1'] at hmax
        rcases hmax with h0 | hof | hno
        · omega
        · rw [ho] at hof; exact Bool.noConfusion hof
        · have hle1' := (anAllowed_iff Q l r1').mp h2.1.1.2
          have hsub := anAllowed_sub Q (by omega : l ≤ r1' + 1) (by omega : r1' + 1 ≤ r + 1) (Nat.le_refl (r + 1)) hap
          rw [hno] at hsub; exact Bool.noConfusion hsub
      · exact heq1.trans heq2.symm
  have hcnt : ∀ m, (∀ a b, a < m → b < m → anRightArrow Q l a l r = true → anRightArrow Q l b l r = true → a = b) →
      countRange (fun r1 => anRightArrow Q l r1 l r) m ≤ 1 := by
    intro m
    induction m with
    | zero => intro _; simp [countRange, sumRange]
    | succ m ih =>
      intro hu
      unfold countRange
      simp only [sumRange]
      by_cases hm : anRightArrow Q l m l r = true
      · rw [if_pos hm]
        have hzero : sumRange (fun i => if anRightArrow Q l i l r = true then 1 else 0) m = 0 := by
          refine Eq.trans (b := (sumRange (fun _ => 0) m)) ?_ ?_
          · apply sumRange_congr; intro i hi
            cases hi2 : anRightArrow Q l i l r
            · rfl
            · have := hu i m (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self m) hi2 hm
              omega
          · exact sumRange_zero m
        rw [hzero]
        exact Nat.le_refl 1
      · rw [if_neg hm, Nat.add_zero]
        exact ih (fun a b ha hb => hu a b (Nat.lt_succ_of_lt ha) (Nat.lt_succ_of_lt hb))
  exact hcnt Q.n (fun a b _ _ => huniq a b)

private theorem countRange_pos_of_mem {p : Nat → Bool} {a n : Nat} (ha : a < n) (hp : p a = true) :
    0 < countRange p n := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold countRange
    simp only [sumRange]
    by_cases hna : a = n
    · subst hna; simp [hp]
    · have := ih (by omega)
      unfold countRange at this
      omega

private theorem find_first_true (f : Nat → Bool) :
    ∀ k l, (∃ j, l ≤ j ∧ j < l + k ∧ f j = true) →
      ∃ j, l ≤ j ∧ j < l + k ∧ f j = true ∧ ∀ t, l ≤ t → t < j → f t = false := by
  intro k
  induction k with
  | zero => intro l ⟨j, h1, h2, _⟩; omega
  | succ k ih =>
    intro l hex
    cases fl : f l
    · have hex2 : ∃ j, l + 1 ≤ j ∧ j < (l + 1) + k ∧ f j = true := by
        rcases hex with ⟨j, h1, h2, hfj⟩
        by_cases hjl : j = l
        · subst hjl; rw [fl] at hfj; exact Bool.noConfusion hfj
        · exact ⟨j, by omega, by omega, hfj⟩
      rcases ih (l + 1) hex2 with ⟨j, h1, h2, hfj, hmin⟩
      refine ⟨j, by omega, by omega, hfj, fun t ht1 ht2 => ?_⟩
      by_cases htl : t = l
      · subst htl; exact fl
      · exact hmin t (by omega) ht2
    · exact ⟨l, Nat.le_refl l, by omega, fl, fun t ht1 ht2 => by omega⟩

private theorem find_last_false (f : Nat → Bool) :
    ∀ k l, (∃ j, l ≤ j ∧ j < l + k ∧ f j = false) →
      ∃ j, l ≤ j ∧ j < l + k ∧ f j = false ∧ ∀ t, j < t → t < l + k → f t = true := by
  intro k
  induction k with
  | zero => intro l ⟨j, h1, h2, _⟩; omega
  | succ k ih =>
    intro l hex
    cases fl : f (l + k)
    · exact ⟨l + k, by omega, by omega, fl, fun t ht1 ht2 => by omega⟩
    · have hex2 : ∃ j, l ≤ j ∧ j < l + k ∧ f j = false := by
        rcases hex with ⟨j, h1, h2, hfj⟩
        by_cases hjl : j = l + k
        · subst hjl; rw [fl] at hfj; exact Bool.noConfusion hfj
        · exact ⟨j, h1, by omega, hfj⟩
      rcases ih l hex2 with ⟨j, h1, h2, hfj, hmax⟩
      refine ⟨j, h1, by omega, hfj, fun t ht1 ht2 => ?_⟩
      by_cases htk : t = l + k
      · subst htk; exact fl
      · exact hmax t ht1 (by omega)

private theorem anInDeg_pos_of_nonProj (Q : AnBoundQuiver) {l r : Nat}
    (hall : anAllowed Q l r = true) (hnp : anIsProj Q l r = false) :
    0 < anInDeg Q l r := by
  have hlr : l ≤ r ∧ r < Q.n := by
    have := (anAllowed_iff Q l r).mp hall; exact ⟨this.1, this.2.1⟩
  by_cases hpos : 0 < anInDeg Q l r
  · exact hpos
  · exfalso
    have h0 : anInDeg Q l r = 0 := by omega
    rw [anInDeg_split] at h0
    have hL0 : anLeftInDeg Q l r = 0 := by omega
    have hR0 : anRightInDeg Q l r = 0 := by omega
    -- No left-cohook incoming to (l, r)
    have hnoCohL : l = 0 ∨ Q.ori (l - 1) = true ∨ anAllowed Q (l - 1) r = false := by
      by_cases hl0 : l = 0
      · exact Or.inl hl0
      · cases ho : Q.ori (l - 1)
        · cases ha : anAllowed Q (l - 1) r
          · exact Or.inr (Or.inr rfl)
          · exfalso
            have ha1 := anAllowed_dualLeftHook Q (by omega) ho ha
            have hlt1 : anDualLeftExt Q (l - 1) < Q.n := by
              have := (anAllowed_iff Q (anDualLeftExt Q (l - 1)) r).mp ha1; omega
            have harr : anLeftArrow Q (anDualLeftExt Q (l - 1)) r l r = true := by
              unfold anLeftArrow
              simp [ha1, hall, (by omega : 0 < l), ho, ha]
            have := countRange_pos_of_mem (p := fun l1 => anLeftArrow Q l1 r l r) hlt1 harr
            unfold anLeftInDeg at hL0; omega
        · exact Or.inr (Or.inl rfl)
    -- No right-cohook incoming to (l, r)
    have hnoCohR : r + 1 = Q.n ∨ Q.ori r = false ∨ anAllowed Q l (r + 1) = false := by
      by_cases hrn : r + 1 = Q.n
      · exact Or.inl hrn
      · cases ho : Q.ori r
        · exact Or.inr (Or.inl rfl)
        · cases ha : anAllowed Q l (r + 1)
          · exact Or.inr (Or.inr rfl)
          · exfalso
            have ha1 := anAllowed_dualRightHook Q (by omega) ho ha
            have hlt1 := (anDualRightExt_spec Q (by omega : r + 1 < Q.n)).2.1
            have harr : anRightArrow Q l (anDualRightExt Q (r + 1)) l r = true := by
              unfold anRightArrow
              simp [ha1, hall, (by omega : r + 1 < Q.n), ho, ha]
            have := countRange_pos_of_mem (p := fun r1 => anRightArrow Q l r1 l r) hlt1 harr
            unfold anRightInDeg at hR0; omega
    -- No arrow in [l, r) has ori = true
    have hallFalse : ∀ j, l ≤ j → j < r → Q.ori j = false := by
      intro j hj1 hj2
      cases hoj : Q.ori j
      · rfl
      · exfalso
        have hex : ∃ j0, l ≤ j0 ∧ j0 < l + (r - l) ∧ Q.ori j0 = true :=
          ⟨j, hj1, by omega, hoj⟩
        rcases find_first_true Q.ori (r - l) l hex with ⟨j0, hj01, hj02, hoj0, hmin⟩
        have hall_lj0 : anAllowed Q l j0 = true := anAllowed_sub Q (Nat.le_refl l) hj01 (by omega) hall
        have hmax_lj0 : l = 0 ∨ Q.ori (l - 1) = true ∨ anAllowed Q (l - 1) j0 = false := by
          by_cases hl0 : l = 0
          · exact Or.inl hl0
          · cases hol : Q.ori (l - 1)
            · right; right
              cases ha : anAllowed Q (l - 1) j0
              · rfl
              · exfalso
                rcases hnoCohL with h0 | ht | hno
                · omega
                · rw [hol] at ht; exact Bool.noConfusion ht
                · have hchg : Q.ori (j0 - 1) ≠ Q.ori j0 := by
                    by_cases hlj0 : l = j0
                    · subst hlj0; rw [hol, hoj0]; exact Bool.noConfusion
                    · rw [hmin (j0 - 1) (by omega) (by omega), hoj0]; exact Bool.noConfusion
                  have hall_j0r : anAllowed Q j0 r = true :=
                    anAllowed_sub Q hj01 (by omega) (Nat.le_refl r) hall
                  have hjoin := anAllowed_join Q (by omega : l - 1 < j0) (by omega : j0 < r) hchg ha hall_j0r
                  rw [hno] at hjoin; exact Bool.noConfusion hjoin
            · exact Or.inr (Or.inl rfl)
        have hlext : l = anLeftExt Q j0 :=
          anLeftExt_unique Q (by omega) hj01 hall_lj0 hmin hmax_lj0
        have ha_j0p : anAllowed Q (j0 + 1) r = true := anAllowed_sub Q (by omega) (by omega) (Nat.le_refl r) hall
        have ha_j0r : anAllowed Q j0 r = true := anAllowed_sub Q hj01 (by omega) (Nat.le_refl r) hall
        have harr : anLeftArrow Q (j0 + 1) r l r = true := by
          unfold anLeftArrow
          have hsub : j0 + 1 - 1 = j0 := by omega
          simp [ha_j0p, hall, hsub, hoj0, ha_j0r, ← hlext]
        have := countRange_pos_of_mem (p := fun l1 => anLeftArrow Q l1 r l r) (by omega : j0 + 1 < Q.n) harr
        unfold anLeftInDeg at hL0; omega
    -- No arrow in [l, r) has ori = false
    have hallTrue : ∀ j, l ≤ j → j < r → Q.ori j = true := by
      intro j hj1 hj2
      cases hoj : Q.ori j
      · exfalso
        have hex : ∃ j0, l ≤ j0 ∧ j0 < l + (r - l) ∧ Q.ori j0 = false :=
          ⟨j, hj1, by omega, hoj⟩
        rcases find_last_false Q.ori (r - l) l hex with ⟨j0, hj01, hj02, hoj0, hmax_t⟩
        have hall_j0r : anAllowed Q (j0 + 1) r = true := anAllowed_sub Q (by omega) (by omega) (Nat.le_refl r) hall
        have hmax_j0r : r + 1 = Q.n ∨ Q.ori r = false ∨ anAllowed Q (j0 + 1) (r + 1) = false := by
          by_cases hrn : r + 1 = Q.n
          · exact Or.inl hrn
          · cases hor : Q.ori r
            · exact Or.inr (Or.inl rfl)
            · right; right
              cases ha : anAllowed Q (j0 + 1) (r + 1)
              · rfl
              · exfalso
                rcases hnoCohR with h0 | hf | hno
                · omega
                · rw [hor] at hf; exact Bool.noConfusion hf
                · have hchg : Q.ori (j0 + 1 - 1) ≠ Q.ori (j0 + 1) := by
                    have hsub : j0 + 1 - 1 = j0 := by omega
                    rw [hsub, hoj0]
                    by_cases hjr : j0 + 1 = r
                    · rw [hjr, hor]; exact Bool.noConfusion
                    · rw [hmax_t (j0 + 1) (by omega) (by omega)]; exact Bool.noConfusion
                  have hall_lj0p : anAllowed Q l (j0 + 1) = true :=
                    anAllowed_sub Q (Nat.le_refl l) (by omega) (by omega) hall
                  have hjoin := anAllowed_join Q (by omega : l < j0 + 1) (by omega : j0 + 1 < r + 1) hchg hall_lj0p ha
                  rw [hno] at hjoin; exact Bool.noConfusion hjoin
        have hrext : r = anRightExt Q (j0 + 1) :=
          anRightExt_unique Q (by omega) (by omega) hall_j0r (fun t ht1 ht2 => hmax_t t (by omega) (by omega)) hmax_j0r
        have ha_lj0 : anAllowed Q l j0 = true := anAllowed_sub Q (Nat.le_refl l) hj01 (by omega) hall
        have ha_lj0p : anAllowed Q l (j0 + 1) = true := anAllowed_sub Q (Nat.le_refl l) (by omega) (by omega) hall
        have harr : anRightArrow Q l j0 l r = true := by
          unfold anRightArrow
          simp [ha_lj0, hall, (by omega : j0 + 1 < Q.n), hoj0, ha_lj0p, ← hrext]
        have := countRange_pos_of_mem (p := fun r1 => anRightArrow Q l r1 l r) (by omega : j0 < Q.n) harr
        unfold anRightInDeg at hR0; omega
      · rfl
    -- Hence l = r
    have hleqr : l = r := by
      by_cases hlt : l < r
      · have h1 := hallFalse l (Nat.le_refl l) hlt
        have h2 := hallTrue l (Nat.le_refl l) hlt
        rw [h1] at h2; exact Bool.noConfusion h2
      · omega
    subst hleqr
    -- And (l, l) = P_l is projective!
    have hLext : l = anLeftExt Q l :=
      anLeftExt_unique Q hlr.2 (Nat.le_refl l) hall (fun j h1 h2 => by omega) hnoCohL
    have hRext : l = anRightExt Q l :=
      anRightExt_unique Q hlr.2 (Nat.le_refl l) hall (fun j h1 h2 => by omega) hnoCohR
    have hproj : anIsProj Q l l = true := by
      unfold anIsProj
      rw [List.any_eq_true]
      exact ⟨l, List.mem_range.mpr hlr.2, by simp [← hLext, ← hRext]⟩
    rw [hproj] at hnp
    exact Bool.noConfusion hnp

private theorem anProj_inj (Q : AnBoundQuiver) {i1 i2 : Nat} (h1 : i1 < Q.n) (h2 : i2 < Q.n)
    (hL : anLeftExt Q i1 = anLeftExt Q i2) (hR : anRightExt Q i1 = anRightExt Q i2) :
    i1 = i2 := by
  have hs1L := anLeftExt_spec Q h1
  have hs1R := anRightExt_spec Q h1
  have hs2L := anLeftExt_spec Q h2
  have hs2R := anRightExt_spec Q h2
  by_cases hlt : i1 < i2
  · have ht := hs1R.2.2.2.1 i1 (Nat.le_refl i1) (by omega)
    have hf := hs2L.2.2.1 i1 (by omega) hlt
    rw [ht] at hf; exact Bool.noConfusion hf
  · by_cases hgt : i2 < i1
    · have ht := hs2R.2.2.2.1 i2 (Nat.le_refl i2) (by omega)
      have hf := hs1L.2.2.1 i2 (by omega) hgt
      rw [ht] at hf; exact Bool.noConfusion hf
    · omega

private theorem anProj_inDeg (Q : AnBoundQuiver) {i : Nat} (hi : i < Q.n) :
    anInDeg Q (anLeftExt Q i) (anRightExt Q i) =
      (if i + 1 < Q.n ∧ Q.ori i = true then 1 else 0) +
      (if 0 < i ∧ Q.ori (i - 1) = false then 1 else 0) := by
  rw [anInDeg_split]
  have haP := anAllowed_proj Q hi
  have hsL := anLeftExt_spec Q hi
  have hsR := anRightExt_spec Q hi
  congr 1
  · -- Left in-degree of P_i
    by_cases hc : i + 1 < Q.n ∧ Q.ori i = true
    · rw [if_pos hc]
      have hgt : i < anRightExt Q i := by
        by_cases heq : anRightExt Q i = i
        · rcases hsR.2.2.2.2 with h0 | hf | hno
          · omega
          · rw [heq, hc.2] at hf; exact Bool.noConfusion hf
          · rw [heq] at hno
            have hadj := anAllowed_adj Q hc.1
            rw [hno] at hadj; exact Bool.noConfusion hadj
        · omega
      have ha1 : anAllowed Q (i + 1) (anRightExt Q i) = true :=
        anAllowed_sub Q (by omega) (by omega) (Nat.le_refl _) haP
      have ha2 : anAllowed Q i (anRightExt Q i) = true := hsR.2.2.1
      have harr : anLeftArrow Q (i + 1) (anRightExt Q i) (anLeftExt Q i) (anRightExt Q i) = true := by
        unfold anLeftArrow
        simp [ha1, haP, hc.2, ha2]
      have hpos := countRange_pos_of_mem (p := fun l1 => anLeftArrow Q l1 (anRightExt Q i) (anLeftExt Q i) (anRightExt Q i)) hc.1 harr
      have hle := anLeftInDeg_le_one Q (anLeftExt Q i) (anRightExt Q i)
      unfold anLeftInDeg at hle ⊢; omega
    · rw [if_neg hc]
      -- No left incoming arrow to P_i
      refine Eq.trans (b := (countRange (fun _ => false) Q.n)) ?_ ?_
      · apply countRange_congr; intro l1 hl1
        cases hL : anLeftArrow Q l1 (anRightExt Q i) (anLeftExt Q i) (anRightExt Q i)
        · rfl
        · exfalso
          unfold anLeftArrow at hL
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hL
          rcases hL.2 with ⟨⟨⟨hl1p, ho1⟩, _⟩, hlext⟩ | ⟨⟨⟨hLp, hoL⟩, haLm⟩, _⟩
          · -- Left-hook from l1: l1 - 1 <= anRightExt Q i
            have hlt1 : l1 - 1 < Q.n := by omega
            have hs1L := anLeftExt_spec Q hlt1
            by_cases hlti : l1 - 1 < i
            · have := hsL.2.2.1 (l1 - 1) (by omega) hlti
              rw [ho1] at this; exact Bool.noConfusion this
            · by_cases heqi : l1 - 1 = i
              · have hl1r := (anAllowed_iff Q l1 (anRightExt Q i)).mp hL.1.1.2
                exact hc ⟨by omega, by rw [← heqi]; exact ho1⟩
              · -- l1 - 1 > i, so i < l1 - 1 <= anRightExt Q i!
                -- Then ori i = true (since i < anRightExt Q i), contradicting hc!
                have hl1r := (anAllowed_iff Q l1 (anRightExt Q i)).mp hL.1.1.2
                have hot := hsR.2.2.2.1 i (Nat.le_refl i) (by omega)
                exact hc ⟨by omega, hot⟩
          · -- Left-cohook to anLeftExt Q i: impossible by maximality of anLeftExt Q i!
            rcases hsL.2.2.2 with h0 | hot | hno
            · omega
            · rw [hoL] at hot; exact Bool.noConfusion hot
            · have hsub := anAllowed_sub Q (Nat.le_refl _) (by omega) hsR.1 haLm
              rw [hno] at hsub; exact Bool.noConfusion hsub
      · exact countRange_zero Q.n
  · -- Right in-degree of P_i
    by_cases hc : 0 < i ∧ Q.ori (i - 1) = false
    · rw [if_pos hc]
      have hlt : anLeftExt Q i < i := by
        by_cases heq : anLeftExt Q i = i
        · rcases hsL.2.2.2 with h0 | ht | hno
          · omega
          · rw [heq, hc.2] at ht; exact Bool.noConfusion ht
          · rw [heq] at hno
            have hadj := anAllowed_adj Q (by omega : i - 1 + 1 < Q.n)
            have hsub : i - 1 + 1 = i := by omega
            rw [hsub, hno] at hadj; exact Bool.noConfusion hadj
        · omega
      have ha1 : anAllowed Q (anLeftExt Q i) (i - 1) = true :=
        anAllowed_sub Q (Nat.le_refl _) (by omega) (by omega) haP
      have ha2 : anAllowed Q (anLeftExt Q i) i = true := hsL.2.1
      have hsub : i - 1 + 1 = i := by omega
      have harr : anRightArrow Q (anLeftExt Q i) (i - 1) (anLeftExt Q i) (anRightExt Q i) = true := by
        unfold anRightArrow
        simp [ha1, haP, hsub, hi, hc.2, ha2]
      have hpos := countRange_pos_of_mem (p := fun r1 => anRightArrow Q (anLeftExt Q i) r1 (anLeftExt Q i) (anRightExt Q i)) (by omega : i - 1 < Q.n) harr
      have hle := anRightInDeg_le_one Q (anLeftExt Q i) (anRightExt Q i)
      unfold anRightInDeg at hle ⊢; omega
    · rw [if_neg hc]
      refine Eq.trans (b := (countRange (fun _ => false) Q.n)) ?_ ?_
      · apply countRange_congr; intro r1 hr1
        cases hR : anRightArrow Q (anLeftExt Q i) r1 (anLeftExt Q i) (anRightExt Q i)
        · rfl
        · exfalso
          unfold anRightArrow at hR
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hR
          rcases hR.2 with ⟨⟨⟨hr1lt, ho1⟩, _⟩, hrext⟩ | ⟨⟨⟨hRlt, hoR⟩, haRp⟩, _⟩
          · by_cases hgti : i < r1 + 1
            · have hleR1 := (anRightExt_spec Q hr1lt).1
              have := hsR.2.2.2.1 r1 (by omega) (by omega)
              rw [ho1] at this; exact Bool.noConfusion this
            · by_cases heqi : r1 + 1 = i
              · exact hc ⟨by omega, by rw [show i - 1 = r1 by omega]; exact ho1⟩
              · -- r1 + 1 < i, so anLeftExt Q i <= r1 < i - 1 < i, hence ori (i - 1) = false!
                have hr1l := (anAllowed_iff Q (anLeftExt Q i) r1).mp hR.1.1.2
                have hof := hsL.2.2.1 (i - 1) (by omega) (by omega)
                exact hc ⟨by omega, hof⟩
          · rcases hsR.2.2.2.2 with h0 | hof | hno
            · omega
            · rw [hoR] at hof; exact Bool.noConfusion hof
            · have hsub := anAllowed_sub Q hsL.1 (by omega) (Nat.le_refl _) haRp
              rw [hno] at hsub; exact Bool.noConfusion hsub
      · exact countRange_zero Q.n

private theorem anProj_count_and_radSum (Q : AnBoundQuiver) :
    sumRange (fun l => countRange (fun r => anAllowed Q l r && anIsProj Q l r) Q.n) Q.n = Q.n ∧
    anProjRadSum Q = Q.n - 1 := by
  have hproj_iff : ∀ l r, (anAllowed Q l r && anIsProj Q l r) = true ↔
      ∃ i, i < Q.n ∧ l = anLeftExt Q i ∧ r = anRightExt Q i := by
    intro l r
    simp only [Bool.and_eq_true, anIsProj, List.any_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨_, i, hi, hl, hr⟩; exact ⟨i, hi, hl, hr⟩
    · rintro ⟨i, hi, hl, hr⟩
      subst hl; subst hr
      exact ⟨anAllowed_proj Q hi, i, hi, rfl, rfl⟩
  -- General bijection sum over projective strings -> sum over i < Q.n
  have hsumProj : ∀ F : Nat → Nat → Nat,
      sumRange (fun l => sumRange (fun r => if anAllowed Q l r && anIsProj Q l r then F l r else 0) Q.n) Q.n =
      sumRange (fun i => F (anLeftExt Q i) (anRightExt Q i)) Q.n := by
    intro F
    have hL : sumRange (fun l => sumRange (fun r => if anAllowed Q l r && anIsProj Q l r then F l r else 0) Q.n) Q.n =
        sumRange (fun l => sumRange (fun r => sumRange (fun i =>
          if l = anLeftExt Q i ∧ r = anRightExt Q i then F l r else 0) Q.n) Q.n) Q.n := by
      apply sumRange_congr; intro l _
      apply sumRange_congr; intro r _
      cases hp : (anAllowed Q l r && anIsProj Q l r)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        symm
        refine Eq.trans (b := (sumRange (fun _ => 0) Q.n)) ?_ ?_
        · apply sumRange_congr; intro i hi
          rw [if_neg]; rintro ⟨hl, hr⟩
          have := (hproj_iff l r).mpr ⟨i, hi, hl, hr⟩
          rw [hp] at this; exact Bool.noConfusion this
        · exact sumRange_zero Q.n
      · simp only [↓reduceIte]
        rcases (hproj_iff l r).mp hp with ⟨i0, hi0, hl0, hr0⟩
        symm
        refine Eq.trans (b := (sumRange (fun i => if i = i0 then F l r else 0) Q.n)) ?_ ?_
        · apply sumRange_congr; intro i hi
          by_cases heq : i = i0
          · subst heq; simp [hl0, hr0]
          · simp only [heq, ↓reduceIte]
            rw [if_neg]; rintro ⟨hl, hr⟩
            exact heq (anProj_inj Q hi hi0 (hl.symm.trans hl0) (hr.symm.trans hr0))
        · rw [sumRange_ite_single, if_pos hi0]
    rw [hL]
    -- Swap i to the outside
    refine Eq.trans (b := (sumRange (fun l => sumRange (fun i => sumRange (fun r =>
        if l = anLeftExt Q i ∧ r = anRightExt Q i then F l r else 0) Q.n) Q.n) Q.n)) ?_ ?_
    · apply sumRange_congr; intro l _
      exact sumRange_swap _ Q.n Q.n
    · rw [sumRange_swap]
      apply sumRange_congr; intro i hi
      have hltL : anLeftExt Q i < Q.n := by have := (anLeftExt_spec Q hi).1; omega
      have hltR := (anRightExt_spec Q hi).2.1
      refine Eq.trans (b := (sumRange (fun l => if l = anLeftExt Q i then F (anLeftExt Q i) (anRightExt Q i) else 0) Q.n)) ?_ ?_
      · apply sumRange_congr; intro l _
        by_cases hll : l = anLeftExt Q i
        · subst hll
          simp only [↓reduceIte, true_and]
          refine Eq.trans (b := (sumRange (fun r => if r = anRightExt Q i then F (anLeftExt Q i) (anRightExt Q i) else 0) Q.n)) ?_ ?_
          · apply sumRange_congr; intro r _
            by_cases hrr : r = anRightExt Q i
            · subst hrr; simp
            · simp [hrr]
          · rw [sumRange_ite_single, if_pos hltR]
        · simp only [hll, false_and, ↓reduceIte]
          exact sumRange_zero Q.n
      · rw [sumRange_ite_single, if_pos hltL]
  constructor
  · have hc := hsumProj (fun _ _ => 1)
    unfold countRange
    rw [hc, sumRange_const, Nat.mul_one]
  · unfold anProjRadSum
    rw [hsumProj (anInDeg Q)]
    rw [sumRange_congr (fun i hi => anProj_inDeg Q hi), sumRange_add]
    -- Sum of [i + 1 < n ∧ ori i = true] + sum of [0 < i ∧ ori (i - 1) = false] = n - 1
    have hshift : ∀ m,
        sumRange (fun i => if 0 < i ∧ Q.ori (i - 1) = false then 1 else 0) (m + 1) =
        sumRange (fun i => if Q.ori i = false then 1 else 0) m := by
      intro m
      induction m with
      | zero => simp [sumRange]
      | succ m ih =>
        change sumRange (fun i => if 0 < i ∧ Q.ori (i - 1) = false then 1 else 0) (m + 1) +
          (if 0 < m + 1 ∧ Q.ori (m + 1 - 1) = false then 1 else 0) =
          sumRange (fun i => if Q.ori i = false then 1 else 0) m +
          (if Q.ori m = false then 1 else 0)
        rw [ih]
        have hsub : m + 1 - 1 = m := by omega
        by_cases hf : Q.ori m = false
        · rw [if_pos ⟨by omega, by rw [hsub]; exact hf⟩, if_pos hf]
        · rw [if_neg (fun h => hf (by rw [← hsub]; exact h.2)), if_neg hf]
    have hfirst : ∀ m,
        sumRange (fun i => if i + 1 < m + 1 ∧ Q.ori i = true then 1 else 0) (m + 1) =
        sumRange (fun i => if Q.ori i = true then 1 else 0) m := by
      intro m
      simp only [sumRange, if_neg (by omega : ¬ (m + 1 < m + 1 ∧ Q.ori m = true)), Nat.add_zero]
      apply sumRange_congr; intro i hi
      by_cases ht : Q.ori i = true
      · rw [if_pos ⟨by omega, ht⟩, if_pos ht]
      · rw [if_neg (fun h => ht h.2), if_neg ht]
    have hn1 : Q.n = (Q.n - 1) + 1 := by have := Q.hn; omega
    refine Eq.trans (b := sumRange (fun i => if i + 1 < (Q.n - 1) + 1 ∧ Q.ori i = true then 1 else 0) ((Q.n - 1) + 1) + sumRange (fun i => if 0 < i ∧ Q.ori (i - 1) = false then 1 else 0) ((Q.n - 1) + 1)) (by rw [← hn1]) ?_
    rw [hfirst (Q.n - 1), hshift (Q.n - 1), ← sumRange_add]
    refine Eq.trans (b := (sumRange (fun _ => 1) (Q.n - 1))) ?_ ?_
    · apply sumRange_congr; intro i _
      cases Q.ori i <;> rfl
    · rw [sumRange_const, Nat.mul_one]

private theorem an_universal_theorem (Q : AnBoundQuiver) :
    anArrowCount Q = 2 * (anStringCount Q - Q.n) ∧
    anProjRadSum Q = Q.n - 1 ∧
    (∀ l r, anAllowed Q l r = true → anIsProj Q l r = false →
      anInDeg Q l r = 1 ∨ anInDeg Q l r = 2) ∧
    anMiddleCount Q 1 = Q.n - 1 := by
  have harr := anArrowCount_eq Q
  rcases anProj_count_and_radSum Q with ⟨hprojCnt, hradSum⟩
  have hinDeg : ∀ l r, anAllowed Q l r = true → anIsProj Q l r = false →
      anInDeg Q l r = 1 ∨ anInDeg Q l r = 2 := by
    intro l r hall hnp
    have hpos := anInDeg_pos_of_nonProj Q hall hnp
    have hle : anInDeg Q l r ≤ 2 := by
      rw [anInDeg_split]
      have h1 := anLeftInDeg_le_one Q l r
      have h2 := anRightInDeg_le_one Q l r
      omega
    omega
  have hm1 : anMiddleCount Q 1 = Q.n - 1 := by
    -- Non-projective count = anStringCount Q - Q.n = M1 + M2
    have hnpCnt : sumRange (fun l => countRange (fun r => anAllowed Q l r && !anIsProj Q l r) Q.n) Q.n =
        anStringCount Q - Q.n := by
      have hadd : sumRange (fun l => countRange (fun r => anAllowed Q l r && anIsProj Q l r) Q.n) Q.n +
          sumRange (fun l => countRange (fun r => anAllowed Q l r && !anIsProj Q l r) Q.n) Q.n =
          anStringCount Q := by
        unfold anStringCount countRange
        rw [← sumRange_add]
        apply sumRange_congr; intro l _
        rw [← sumRange_add]
        apply sumRange_congr; intro r _
        cases h1 : anAllowed Q l r <;> cases h2 : anIsProj Q l r <;> simp [h1, h2]
      omega
    have hM12 : anMiddleCount Q 1 + anMiddleCount Q 2 =
        sumRange (fun l => countRange (fun r => anAllowed Q l r && !anIsProj Q l r) Q.n) Q.n := by
      unfold anMiddleCount countRange
      rw [← sumRange_add]
      apply sumRange_congr; intro l _
      rw [← sumRange_add]
      apply sumRange_congr; intro r _
      cases ha : anAllowed Q l r
      · simp [ha]
      · cases hp : anIsProj Q l r
        · rcases hinDeg l r ha hp with h | h <;> simp [ha, hp, h]
        · simp [ha, hp]
    have hArrDecomp : anArrowCount Q = anProjRadSum Q + anMiddleCount Q 1 + 2 * anMiddleCount Q 2 := by
      have hmul2 : 2 * anMiddleCount Q 2 =
          sumRange (fun l => sumRange (fun r =>
            if anAllowed Q l r && !anIsProj Q l r && decide (anInDeg Q l r = 2) then 2 else 0) Q.n) Q.n := by
        unfold anMiddleCount countRange
        rw [Nat.two_mul, ← sumRange_add]
        apply sumRange_congr; intro l _
        rw [← sumRange_add]
        apply sumRange_congr; intro r _
        cases h : (anAllowed Q l r && !anIsProj Q l r && decide (anInDeg Q l r = 2)) <;> simp [h]
      rw [hmul2]
      unfold anArrowCount anProjRadSum anMiddleCount countRange
      rw [← sumRange_add, ← sumRange_add]
      apply sumRange_congr; intro l _
      rw [← sumRange_add, ← sumRange_add]
      apply sumRange_congr; intro r _
      cases ha : anAllowed Q l r
      · simp [ha]
      · cases hp : anIsProj Q l r
        · rcases hinDeg l r ha hp with h | h <;> simp [ha, hp, h]
        · simp [ha, hp]
    omega
  exact ⟨harr, hradSum, hinDeg, hm1⟩

/-! ## Section 3: Pillar 3 — Hereditary `D_n` (`n >= 4`) and Truncated `D_n / I_k` -/

private theorem dnNextSliceStem_indep (n : Nat) (prev : Nat → Nat → Int) :
    ∀ fuel v j, 1 ≤ v → v < n → n - v ≤ fuel →
      dnNextSliceStem n prev fuel v j = dnNextSliceStem n prev (n - v) v j := by
  intro fuel
  induction fuel with
  | zero => intro v _ _ hv hle; omega
  | succ fuel ih =>
    intro v j hv1 hv hle
    by_cases heq : fuel + 1 = n - v
    · rw [heq]
    · simp only [dnNextSliceStem, if_neg (by omega : v ≠ n - 1 - fuel)]
      exact ih v j hv1 hv (by omega)

private theorem dnNextSliceStem_eq (n : Nat) (prev : Nat → Nat → Int) (hn : 4 ≤ n)
    {v : Nat} (hv3 : 3 ≤ v) (hv : v < n) (j : Nat) :
    dnNextSliceStem n prev (n - 3) v j =
      if v = n - 1 then
        prev (n - 2) j - prev (n - 1) j
      else
        prev (v - 1) j + dnNextSliceStem n prev (n - 3) (v + 1) j - prev v j := by
  rw [dnNextSliceStem_indep n prev (n - 3) v j (by omega) hv (by omega)]
  have hnv : n - v = (n - 1 - v) + 1 := by omega
  rw [hnv]
  simp only [dnNextSliceStem]
  have hidx : n - 1 - (n - 1 - v) = v := by omega
  rw [hidx, if_pos rfl]
  by_cases hvlast : v = n - 1
  · rw [if_pos hvlast, if_pos hvlast]
  · rw [if_neg hvlast, if_neg hvlast]
    have hrec := dnNextSliceStem_indep n prev (n - 3) (v + 1) j (by omega) (by omega) (by omega)
    have hsub : n - (v + 1) = n - 1 - v := by omega
    rw [hsub] at hrec
    rw [hrec]

private def sumInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => sumInt f k + f k

private theorem sumInt_congr {f g : Nat → Int} {k : Nat}
    (h : ∀ i, i < k → f i = g i) : sumInt f k = sumInt g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumInt]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

private theorem sumInt_zero (k : Nat) : sumInt (fun _ => (0 : Int)) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [sumInt, ih]

private theorem sumInt_add (f g : Nat → Int) (k : Nat) :
    sumInt (fun i => f i + g i) k = sumInt f k + sumInt g k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumInt, ih]; omega

private theorem sumInt_ite_single (k a : Nat) (c : Int) :
    sumInt (fun i => if i = a then c else 0) k = if a < k then c else 0 := by
  induction k with
  | zero => simp [sumInt]
  | succ k ih =>
    simp only [sumInt, ih]
    by_cases hka : k = a
    · subst hka; simp
    · by_cases ha : a < k
      · have ha1 : a < k + 1 := by omega
        simp [hka, ha, ha1]
      · have ha1 : ¬ (a < k + 1) := by omega
        simp [hka, ha, ha1]

private theorem dnPredDimSum_eq_sumInt (n v t j : Nat) :
    dnPredDimSum n v t j =
      sumInt (fun v1 => sumInt (fun t1 => if dnArrow n v1 t1 v t then dnDim n t1 v1 j else 0) (n - 1)) n := by
  have hT : ∀ v1 s, dnPredDimSum.sumT n v t j v1 s =
      sumInt (fun t1 => if dnArrow n v1 t1 v t then dnDim n t1 v1 j else 0) s := by
    intro v1 s
    induction s with
    | zero => rfl
    | succ s ih => simp only [dnPredDimSum.sumT, sumInt, ih]
  have hV : ∀ u, dnPredDimSum.sumV n v t j u =
      sumInt (fun v1 => sumInt (fun t1 => if dnArrow n v1 t1 v t then dnDim n t1 v1 j else 0) (n - 1)) u := by
    intro u
    induction u with
    | zero => rfl
    | succ u ih => simp only [dnPredDimSum.sumV, sumInt, ih, hT]
  exact hV n

private theorem dnDim_mesh (n v t j : Nat) (hn : 4 ≤ n) (hv : v < n) (ht : t + 1 < n - 1) :
    dnDim n (t + 1) v j + dnDim n t v j = dnPredDimSum n v (t + 1) j := by
  rw [dnPredDimSum_eq_sumInt]
  have hinner : ∀ v1, v1 < n →
      sumInt (fun t1 => if dnArrow n v1 t1 v (t + 1) then dnDim n t1 v1 j else 0) (n - 1) =
        if (v = 0 ∧ v1 = 2) ∨ (v = 1 ∧ v1 = 2) ∨
           (3 ≤ v ∧ v < n - 1 ∧ v1 + 1 = v) ∨ (v = n - 1 ∧ v1 = n - 2) then
          dnDim n t v1 j
        else if (v = 2 ∧ (v1 = 0 ∨ v1 = 1 ∨ v1 = 3)) ∨ (3 ≤ v ∧ v < n - 1 ∧ v1 = v + 1) then
          dnDim n (t + 1) v1 j
        else 0 := by
    intro v1 hv1
    by_cases hc1 : (v = 0 ∧ v1 = 2) ∨ (v = 1 ∧ v1 = 2) ∨
        (3 ≤ v ∧ v < n - 1 ∧ v1 + 1 = v) ∨ (v = n - 1 ∧ v1 = n - 2)
    · rw [if_pos hc1]
      refine Eq.trans (b := (sumInt (fun t1 => if t1 = t then dnDim n t v1 j else 0) (n - 1))) ?_ ?_
      · apply sumInt_congr; intro t1 ht1
        unfold dnArrow
        by_cases hteq : t1 = t
        · subst hteq
          simp only [hv1, ht1, hv, ht, and_self, decide_true, Bool.true_and]
          rcases hc1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h3, hlt, h1⟩ | ⟨rfl, rfl⟩
          · simp
          · simp
          · have hcond : 2 ≤ v1 ∧ v1 + 1 = v ∧ v < n := ⟨by omega, h1, hv⟩
            simp [hcond]
          · have hcond : 2 ≤ n - 2 ∧ n - 2 + 1 = n - 1 ∧ n - 1 < n := ⟨by omega, by omega, by omega⟩
            simp [hcond]
        · rw [if_neg hteq]
          have hf : (decide (v1 < n ∧ t1 < n - 1 ∧ v < n ∧ t + 1 < n - 1) &&
            (decide (v1 = 0 ∧ v = 2 ∧ t1 = t + 1) || decide (v1 = 1 ∧ v = 2 ∧ t1 = t + 1) ||
             decide (v1 = 2 ∧ v = 0 ∧ t1 + 1 = t + 1) || decide (v1 = 2 ∧ v = 1 ∧ t1 + 1 = t + 1) ||
             decide (2 ≤ v1 ∧ v1 + 1 = v ∧ v < n ∧ t1 + 1 = t + 1) ||
             decide (2 ≤ v ∧ v + 1 = v1 ∧ v1 < n ∧ t1 = t + 1))) = false := by
            rw [Bool.eq_false_iff]; intro h
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
            rcases hc1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h3, hlt, h1⟩ | ⟨rfl, rfl⟩ <;> omega
          rw [hf]; rfl
      · rw [sumInt_ite_single, if_pos (by omega)]
    · rw [if_neg hc1]
      by_cases hc2 : (v = 2 ∧ (v1 = 0 ∨ v1 = 1 ∨ v1 = 3)) ∨ (3 ≤ v ∧ v < n - 1 ∧ v1 = v + 1)
      · rw [if_pos hc2]
        refine Eq.trans (b := (sumInt (fun t1 => if t1 = t + 1 then dnDim n (t + 1) v1 j else 0) (n - 1))) ?_ ?_
        · apply sumInt_congr; intro t1 ht1
          unfold dnArrow
          by_cases hteq : t1 = t + 1
          · subst hteq
            simp only [hv1, ht1, hv, and_self, decide_true, Bool.true_and]
            rcases hc2 with ⟨rfl, rfl | rfl | rfl⟩ | ⟨h3, hlt, rfl⟩
            · simp
            · simp
            · have h3 : 2 ≤ 2 ∧ 2 + 1 = 3 ∧ 3 < n := ⟨by omega, rfl, by omega⟩
              simp [h3]
            · have hv1lt : v + 1 < n := by omega
              have h3 : 2 ≤ v ∧ v + 1 = v + 1 ∧ v + 1 < n := ⟨by omega, rfl, hv1lt⟩
              simp [h3]
          · rw [if_neg hteq]
            have hf : (decide (v1 < n ∧ t1 < n - 1 ∧ v < n ∧ t + 1 < n - 1) &&
              (decide (v1 = 0 ∧ v = 2 ∧ t1 = t + 1) || decide (v1 = 1 ∧ v = 2 ∧ t1 = t + 1) ||
               decide (v1 = 2 ∧ v = 0 ∧ t1 + 1 = t + 1) || decide (v1 = 2 ∧ v = 1 ∧ t1 + 1 = t + 1) ||
               decide (2 ≤ v1 ∧ v1 + 1 = v ∧ v < n ∧ t1 + 1 = t + 1) ||
               decide (2 ≤ v ∧ v + 1 = v1 ∧ v1 < n ∧ t1 = t + 1))) = false := by
              rw [Bool.eq_false_iff]; intro h
              simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
              rcases hc2 with ⟨rfl, rfl | rfl | rfl⟩ | ⟨h3, hlt, rfl⟩ <;> omega
            rw [hf]; rfl
        · rw [sumInt_ite_single, if_pos ht]
      · rw [if_neg hc2]
        refine Eq.trans (b := (sumInt (fun _ => (0 : Int)) (n - 1))) ?_ ?_
        · apply sumInt_congr; intro t1 _
          cases h : dnArrow n v1 t1 v (t + 1)
          · rfl
          · exfalso
            unfold dnArrow at h
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
            rcases h.2 with (((((⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩) | ⟨rfl, rfl, _⟩) | ⟨rfl, rfl, _⟩) | ⟨h2, h1, _, _⟩) | ⟨h2, h1, _, _⟩)
            · exact hc2 (Or.inl ⟨rfl, Or.inl rfl⟩)
            · exact hc2 (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)
            · exact hc1 (Or.inl ⟨rfl, rfl⟩)
            · exact hc1 (Or.inr (Or.inl ⟨rfl, rfl⟩))
            · by_cases hvlast : v = n - 1
              · exact hc1 (Or.inr (Or.inr (Or.inr ⟨hvlast, by omega⟩)))
              · exact hc1 (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, h1⟩)))
            · by_cases hv2 : v = 2
              · exact hc2 (Or.inl ⟨hv2, Or.inr (Or.inr (by omega))⟩)
              · exact hc2 (Or.inr ⟨by omega, by omega, h1.symm⟩)
        · exact sumInt_zero (n - 1)
  rw [sumInt_congr hinner]
  by_cases hv0 : v = 0
  · subst hv0
    refine Eq.trans (b := (dnDim n t 2 j)) ?_ ?_
    · simp only [dnDim, dnNextSlice, ↓reduceIte]; omega
    · symm
      refine Eq.trans (b := (sumInt (fun v1 => if v1 = 2 then dnDim n t 2 j else 0) n)) ?_ ?_
      · apply sumInt_congr; intro v1 _
        by_cases h : v1 = 2
        · subst h; simp
        · rw [if_neg (by omega), if_neg (by omega), if_neg h]
      · rw [sumInt_ite_single, if_pos (by omega)]
  · by_cases hv1 : v = 1
    · subst hv1
      refine Eq.trans (b := (dnDim n t 2 j)) ?_ ?_
      · simp only [dnDim, dnNextSlice, ↓reduceIte]; omega
      · symm
        refine Eq.trans (b := (sumInt (fun v1 => if v1 = 2 then dnDim n t 2 j else 0) n)) ?_ ?_
        · apply sumInt_congr; intro v1 _
          by_cases h : v1 = 2
          · subst h; simp
          · rw [if_neg (by omega), if_neg (by omega), if_neg h]
        · rw [sumInt_ite_single, if_pos (by omega)]
    · by_cases hv2 : v = 2
      · subst hv2
        refine Eq.trans (b := (dnDim n (t + 1) 0 j + dnDim n (t + 1) 1 j + dnDim n (t + 1) 3 j)) ?_ ?_
        · simp only [dnDim, dnNextSlice, ↓reduceIte]
          have h3ne0 : (3 : Nat) ≠ 0 := by omega
          have h3ne1 : (3 : Nat) ≠ 1 := by omega
          have h3ne2 : (3 : Nat) ≠ 2 := by omega
          simp only [h3ne0, h3ne1, h3ne2, ↓reduceIte]
          omega
        · symm
          refine Eq.trans (b := (sumInt (fun v1 =>
              (if v1 = 0 then dnDim n (t + 1) 0 j else 0) +
              (if v1 = 1 then dnDim n (t + 1) 1 j else 0) +
              (if v1 = 3 then dnDim n (t + 1) 3 j else 0)) n)) ?_ ?_
          · apply sumInt_congr; intro v1 _
            by_cases h0 : v1 = 0 <;> by_cases h1 : v1 = 1 <;> by_cases h3 : v1 = 3 <;>
              simp [h0, h1, h3] <;> omega
          · rw [sumInt_add, sumInt_add, sumInt_ite_single, sumInt_ite_single, sumInt_ite_single,
                if_pos (by omega), if_pos (by omega), if_pos (by omega)]
      · by_cases hvlast : v = n - 1
        · subst hvlast
          refine Eq.trans (b := (dnDim n t (n - 2) j)) ?_ ?_
          · simp only [dnDim, dnNextSlice, hv0, hv1, hv2, ↓reduceIte]
            rw [dnNextSliceStem_eq n (dnDim n t) hn (by omega) hv j, if_pos rfl]
            omega
          · symm
            refine Eq.trans (b := (sumInt (fun v1 => if v1 = n - 2 then dnDim n t (n - 2) j else 0) n)) ?_ ?_
            · apply sumInt_congr; intro v1 _
              by_cases h : v1 = n - 2
              · subst h; simp
              · simp [h]; omega
            · rw [sumInt_ite_single, if_pos (by omega)]
        · refine Eq.trans (b := (dnDim n t (v - 1) j + dnDim n (t + 1) (v + 1) j)) ?_ ?_
          · simp only [dnDim, dnNextSlice, hv0, hv1, hv2, ↓reduceIte]
            rw [dnNextSliceStem_eq n (dnDim n t) hn (by omega) hv j, if_neg hvlast]
            have hvp0 : v + 1 ≠ 0 := by omega
            have hvp1 : v + 1 ≠ 1 := by omega
            have hvp2 : v + 1 ≠ 2 := by omega
            simp only [hvp0, hvp1, hvp2, ↓reduceIte]
            omega
          · symm
            refine Eq.trans (b := (sumInt (fun v1 =>
                (if v1 = v - 1 then dnDim n t (v - 1) j else 0) +
                (if v1 = v + 1 then dnDim n (t + 1) (v + 1) j else 0)) n)) ?_ ?_
            · apply sumInt_congr; intro v1 _
              by_cases ha : v1 = v - 1 <;> by_cases hb : v1 = v + 1 <;>
                simp [ha, hb] <;> omega
            · rw [sumInt_add, sumInt_ite_single, sumInt_ite_single,
                  if_pos (by omega), if_pos (by omega)]

private theorem dnInDeg_eval (n v t : Nat) (hn : 4 ≤ n) (hv : v < n) (ht : 0 < t) (htn : t < n - 1) :
    dnInDeg n v t =
      if v = 0 ∨ v = 1 ∨ v = n - 1 then 1
      else if v = 2 then 3
      else 2 := by
  unfold dnInDeg
  -- Evaluate inner countRange for each v1 < n
  have hinner : ∀ v1, v1 < n →
      countRange (fun t1 => dnArrow n v1 t1 v t) (n - 1) =
        if (v = 0 ∧ v1 = 2) ∨ (v = 1 ∧ v1 = 2) ∨
           (v = 2 ∧ (v1 = 0 ∨ v1 = 1 ∨ v1 = 3)) ∨
           (3 ≤ v ∧ v < n - 1 ∧ (v1 + 1 = v ∨ v1 = v + 1)) ∨
           (v = n - 1 ∧ v1 = n - 2) then 1 else 0 := by
    intro v1 hv1
    by_cases hc : (v = 0 ∧ v1 = 2) ∨ (v = 1 ∧ v1 = 2) ∨
        (v = 2 ∧ (v1 = 0 ∨ v1 = 1 ∨ v1 = 3)) ∨
        (3 ≤ v ∧ v < n - 1 ∧ (v1 + 1 = v ∨ v1 = v + 1)) ∨
        (v = n - 1 ∧ v1 = n - 2)
    · rw [if_pos hc]
      -- Find the unique t1 in [0, n - 2]
      by_cases hsame : (v = 2 ∧ (v1 = 0 ∨ v1 = 1 ∨ v1 = 3)) ∨ (3 ≤ v ∧ v < n - 1 ∧ v1 = v + 1)
      · refine Eq.trans (b := (countRange (fun t1 => decide (t1 = t)) (n - 1))) ?_ ?_
        · apply countRange_congr; intro t1 ht1
          by_cases hteq : t1 = t
          · subst hteq
            unfold dnArrow
            simp only [hv1, ht1, hv, and_self, decide_true, Bool.true_and]
            rcases hsame with ⟨rfl, rfl | rfl | rfl⟩ | ⟨h3, hlt, rfl⟩
            · simp
            · simp
            · have h3 : 2 ≤ 2 ∧ 2 + 1 = 3 ∧ 3 < n := ⟨by omega, rfl, by omega⟩
              simp [h3]
            · have h3 : 2 ≤ v ∧ v + 1 = v + 1 ∧ v + 1 < n := ⟨by omega, rfl, by omega⟩
              simp [h3]
          · rw [decide_eq_false hteq, Bool.eq_false_iff]; intro h
            unfold dnArrow at h
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
            rcases h.2 with (((((h' | h') | h') | h') | h') | h') <;>
              rcases hsame with ⟨rfl, rfl | rfl | rfl⟩ | ⟨h3, hlt, rfl⟩ <;> omega
        · rw [countRange_eq_single, if_pos htn]
      · -- Otherwise t1 = t - 1
        refine Eq.trans (b := (countRange (fun t1 => decide (t1 = t - 1)) (n - 1))) ?_ ?_
        · apply countRange_congr; intro t1 ht1
          by_cases hteq : t1 = t - 1
          · subst hteq
            unfold dnArrow
            simp only [hv1, ht1, hv, htn, and_self, decide_true, Bool.true_and]
            have ht1eq : t - 1 + 1 = t := by omega
            rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h2 | ⟨h3, hlt, h1 | h2⟩ | ⟨rfl, rfl⟩
            · simp [ht1eq]
            · simp [ht1eq]
            · exact False.elim (hsame (Or.inl h2))
            · have hcond : 2 ≤ v1 ∧ v1 + 1 = v ∧ v < n ∧ t - 1 + 1 = t := ⟨by omega, h1, hv, ht1eq⟩
              simp [hcond]
            · exact False.elim (hsame (Or.inr ⟨h3, hlt, h2⟩))
            · have hcond : 2 ≤ n - 2 ∧ n - 2 + 1 = n - 1 ∧ n - 1 < n ∧ t - 1 + 1 = t := ⟨by omega, by omega, by omega, ht1eq⟩
              simp [hcond]
          · rw [decide_eq_false hteq, Bool.eq_false_iff]; intro h
            unfold dnArrow at h
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
            rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h2 | ⟨h3, hlt, h1 | h2⟩ | ⟨rfl, rfl⟩
            · rcases h.2 with (((((h' | h') | h') | h') | h') | h') <;> omega
            · rcases h.2 with (((((h' | h') | h') | h') | h') | h') <;> omega
            · exact False.elim (hsame (Or.inl h2))
            · rcases h.2 with (((((h' | h') | h') | h') | h') | h') <;> omega
            · exact False.elim (hsame (Or.inr ⟨h3, hlt, h2⟩))
            · rcases h.2 with (((((h' | h') | h') | h') | h') | h') <;> omega
        · rw [countRange_eq_single, if_pos (by omega)]
    · rw [if_neg hc]
      refine Eq.trans (b := (countRange (fun _ => false) (n - 1))) ?_ ?_
      · apply countRange_congr; intro t1 _
        cases h : dnArrow n v1 t1 v t
        · rfl
        · exfalso
          unfold dnArrow at h
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
          rcases h.2 with (((((⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩) | ⟨rfl, rfl, _⟩) | ⟨rfl, rfl, _⟩) | ⟨h2, h1, _, _⟩) | ⟨h2, h1, _, _⟩)
          · exact hc (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))
          · exact hc (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)))
          · exact hc (Or.inl ⟨rfl, rfl⟩)
          · exact hc (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · by_cases hvlast : v = n - 1
            · exact hc (Or.inr (Or.inr (Or.inr (Or.inr ⟨hvlast, by omega⟩))))
            · exact hc (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, Or.inl h1⟩))))
          · by_cases hv2 : v = 2
            · exact hc (Or.inr (Or.inr (Or.inl ⟨hv2, Or.inr (Or.inr (by omega))⟩)))
            · exact hc (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, Or.inr h1.symm⟩))))
      · exact countRange_zero (n - 1)
  rw [sumRange_congr hinner]
  by_cases hv0 : v = 0
  · subst hv0
    rw [if_pos (Or.inl rfl)]
    refine Eq.trans (b := (sumRange (fun v1 => if v1 = 2 then 1 else 0) n)) ?_ ?_
    · apply sumRange_congr; intro v1 _; by_cases h : v1 = 2 <;> simp [h] <;> omega
    · rw [sumRange_ite_single, if_pos (by omega)]
  · by_cases hv1 : v = 1
    · subst hv1
      rw [if_pos (Or.inr (Or.inl rfl))]
      refine Eq.trans (b := (sumRange (fun v1 => if v1 = 2 then 1 else 0) n)) ?_ ?_
      · apply sumRange_congr; intro v1 _; by_cases h : v1 = 2 <;> simp [h] <;> omega
      · rw [sumRange_ite_single, if_pos (by omega)]
    · by_cases hvlast : v = n - 1
      · subst hvlast
        rw [if_pos (Or.inr (Or.inr rfl))]
        refine Eq.trans (b := (sumRange (fun v1 => if v1 = n - 2 then 1 else 0) n)) ?_ ?_
        · apply sumRange_congr; intro v1 _; by_cases h : v1 = n - 2 <;> simp [h] <;> omega
        · rw [sumRange_ite_single, if_pos (by omega)]
      · rw [if_neg (by omega)]
        by_cases hv2 : v = 2
        · subst hv2
          rw [if_pos rfl]
          refine Eq.trans (b := (sumRange (fun v1 => (if v1 = 0 then 1 else 0) + (if v1 = 1 then 1 else 0) + (if v1 = 3 then 1 else 0)) n)) ?_ ?_
          · apply sumRange_congr; intro v1 _
            by_cases h0 : v1 = 0 <;> by_cases h1 : v1 = 1 <;> by_cases h3 : v1 = 3 <;> simp [h0, h1, h3] <;> omega
          · rw [sumRange_add, sumRange_add, sumRange_ite_single, sumRange_ite_single, sumRange_ite_single,
                if_pos (by omega), if_pos (by omega), if_pos (by omega)]
        · rw [if_neg hv2]
          refine Eq.trans (b := (sumRange (fun v1 => (if v1 = v - 1 then 1 else 0) + (if v1 = v + 1 then 1 else 0)) n)) ?_ ?_
          · apply sumRange_congr; intro v1 _
            by_cases ha : v1 = v - 1
            · subst ha; have hne : v - 1 ≠ v + 1 := by omega
              have h1 : v - 1 + 1 = v := by omega
              simp [hne, h1, (by omega : 3 ≤ v), (by omega : v < n - 1)]
            · by_cases hb : v1 = v + 1
              · subst hb; simp [ha, (by omega : 3 ≤ v), (by omega : v < n - 1)]
              · have hcond : ¬ ((v = 0 ∧ v1 = 2) ∨ (v = 1 ∧ v1 = 2) ∨ (v = 2 ∧ (v1 = 0 ∨ v1 = 1 ∨ v1 = 3)) ∨ (3 ≤ v ∧ v < n - 1 ∧ (v1 + 1 = v ∨ v1 = v + 1)) ∨ (v = n - 1 ∧ v1 = n - 2)) := by omega
                rw [if_neg hcond, if_neg ha, if_neg hb]
          · rw [sumRange_add, sumRange_ite_single, sumRange_ite_single,
                if_pos (by omega), if_pos (by omega)]

private theorem dnMiddleCount_eval (n : Nat) (hn : 4 ≤ n) :
    dnMiddleCount n 1 = 3 * n - 6 ∧
    dnMiddleCount n 2 = (n - 4) * (n - 2) ∧
    dnMiddleCount n 3 = n - 2 := by
  have hcountT : ∀ (c : Nat) (p : Nat → Bool),
      (∀ t, 0 < t → t < n - 1 → p t = (decide (c = 1))) →
      countRange (fun t => decide (0 < t) && p t) (n - 1) = if c = 1 then n - 2 else 0 := by
    intro c p hp
    cases hc : decide (c = 1)
    · have hne : c ≠ 1 := by simp at hc; exact hc
      rw [if_neg hne]
      refine Eq.trans (b := (countRange (fun _ => false) (n - 1))) ?_ ?_
      · apply countRange_congr; intro t ht
        by_cases h0 : 0 < t
        · simp [h0, hp t h0 ht, hc]
        · simp [h0]
      · exact countRange_zero (n - 1)
    · have heq : c = 1 := by simp at hc; exact hc
      rw [if_pos heq]
      refine Eq.trans (b := (countRange (fun t => decide (0 < t)) (n - 1))) ?_ ?_
      · apply countRange_congr; intro t ht
        by_cases h0 : 0 < t
        · simp [h0, hp t h0 ht, hc]
        · simp [h0]
      · have hpos : ∀ m, 1 ≤ m → countRange (fun t => decide (0 < t)) m = m - 1 := by
          intro m
          induction m with
          | zero => intro h; omega
          | succ m ih =>
            intro _
            cases m with
            | zero => simp [countRange, sumRange]
            | succ m' =>
              unfold countRange
              change sumRange (fun i => if decide (0 < i) = true then 1 else 0) (m' + 1) +
                (if decide (0 < m' + 1) = true then 1 else 0) = m' + 2 - 1
              have := ih (by omega)
              unfold countRange at this
              rw [this]; simp
        exact hpos (n - 1) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · unfold dnMiddleCount
    refine Eq.trans (b := (sumRange (fun v => if v = 0 ∨ v = 1 ∨ v = n - 1 then n - 2 else 0) n)) ?_ ?_
    · apply sumRange_congr; intro v hv
      by_cases hleaf : v = 0 ∨ v = 1 ∨ v = n - 1
      · rw [if_pos hleaf]
        exact hcountT 1 _ (fun t ht htn => by rw [dnInDeg_eval n v t hn hv ht htn, if_pos hleaf])
      · rw [if_neg hleaf]
        by_cases hv2 : v = 2
        · exact hcountT 3 _ (fun t ht htn => by rw [dnInDeg_eval n v t hn hv ht htn, if_neg hleaf, if_pos hv2])
        · exact hcountT 2 _ (fun t ht htn => by rw [dnInDeg_eval n v t hn hv ht htn, if_neg hleaf, if_neg hv2])
    · refine Eq.trans (b := (sumRange (fun v => (if v = 0 then n - 2 else 0) + (if v = 1 then n - 2 else 0) + (if v = n - 1 then n - 2 else 0)) n)) ?_ ?_
      · apply sumRange_congr; intro v _
        by_cases h0 : v = 0 <;> by_cases h1 : v = 1 <;> by_cases hl : v = n - 1 <;> simp [h0, h1, hl] <;> omega
      · rw [sumRange_add, sumRange_add, sumRange_ite_single, sumRange_ite_single, sumRange_ite_single,
            if_pos (by omega), if_pos (by omega), if_pos (by omega)]
        omega
  · unfold dnMiddleCount
    refine Eq.trans (b := (sumRange (fun v => if 3 ≤ v ∧ v < n - 1 then n - 2 else 0) n)) ?_ ?_
    · apply sumRange_congr; intro v hv
      by_cases hmid : 3 ≤ v ∧ v < n - 1
      · rw [if_pos hmid]
        exact hcountT 1 _ (fun t ht htn => by
          rw [dnInDeg_eval n v t hn hv ht htn, if_neg (by omega), if_neg (by omega)]; rfl)
      · rw [if_neg hmid]
        by_cases hleaf : v = 0 ∨ v = 1 ∨ v = n - 1
        · exact hcountT 0 _ (fun t ht htn => by
            rw [dnInDeg_eval n v t hn hv ht htn, if_pos hleaf]; rfl)
        · have hv2 : v = 2 := by omega
          exact hcountT 0 _ (fun t ht htn => by
            rw [dnInDeg_eval n v t hn hv ht htn, if_neg hleaf, if_pos hv2]; rfl)
    · have hsumMid : ∀ m, 3 ≤ m →
          sumRange (fun v => if 3 ≤ v ∧ v < m then n - 2 else 0) (m + 1) = (m - 3) * (n - 2) := by
        intro m
        induction m with
        | zero => intro h; omega
        | succ m ih =>
          intro hm
          by_cases hm3 : m = 2
          · subst hm3
            refine Eq.trans (b := (sumRange (fun _ => 0) 4)) ?_ ?_
            · apply sumRange_congr; intro v _; rw [if_neg (by omega)]
            · rw [sumRange_zero]; simp
          · have hprev := ih (by omega)
            change sumRange (fun v => if 3 ≤ v ∧ v < m + 1 then n - 2 else 0) (m + 1) +
              (if 3 ≤ m + 1 ∧ m + 1 < m + 1 then n - 2 else 0) = _
            rw [if_neg (by omega), Nat.add_zero]
            have hstep : sumRange (fun v => if 3 ≤ v ∧ v < m + 1 then n - 2 else 0) (m + 1) =
                sumRange (fun v => if 3 ≤ v ∧ v < m then n - 2 else 0) (m + 1) + (n - 2) := by
              simp only [sumRange, if_neg (by omega : ¬ (3 ≤ m ∧ m < m)), Nat.add_zero,
                         if_pos (by omega : 3 ≤ m ∧ m < m + 1)]
              congr 1
              apply sumRange_congr; intro v hv
              by_cases h3 : 3 ≤ v
              · rw [if_pos ⟨h3, by omega⟩, if_pos ⟨h3, hv⟩]
              · rw [if_neg (fun h => h3 h.1), if_neg (fun h => h3 h.1)]
            rw [hstep, hprev]
            have : m + 1 - 3 = (m - 3) + 1 := by omega
            rw [this, Nat.succ_mul]
      have hn1 : n = (n - 1) + 1 := by omega
      refine Eq.trans (b := sumRange (fun v => if 3 ≤ v ∧ v < n - 1 then n - 2 else 0) ((n - 1) + 1)) (by rw [← hn1]) ?_
      rw [hsumMid (n - 1) (by omega)]
      have : n - 1 - 3 = n - 4 := by omega
      rw [this]
  · unfold dnMiddleCount
    refine Eq.trans (b := (sumRange (fun v => if v = 2 then n - 2 else 0) n)) ?_ ?_
    · apply sumRange_congr; intro v hv
      by_cases hv2 : v = 2
      · rw [if_pos hv2]
        exact hcountT 1 _ (fun t ht htn => by
          rw [dnInDeg_eval n v t hn hv ht htn, if_neg (by omega), if_pos hv2]; rfl)
      · rw [if_neg hv2]
        by_cases hleaf : v = 0 ∨ v = 1 ∨ v = n - 1
        · exact hcountT 0 _ (fun t ht htn => by
            rw [dnInDeg_eval n v t hn hv ht htn, if_pos hleaf]; rfl)
        · exact hcountT 0 _ (fun t ht htn => by
            rw [dnInDeg_eval n v t hn hv ht htn, if_neg hleaf, if_neg hv2]; rfl)
    · rw [sumRange_ite_single, if_pos (by omega)]

/-! ### Truncated `D_n / I_k` (`4 <= k <= n`) -/

private theorem list_filter_range_len (p : Nat → Bool) (m : Nat) :
    ((List.range m).filter p).length = countRange p m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    unfold countRange
    simp only [sumRange]
    cases h : p m <;> simp [h]

private theorem list_filter_map_range_len {α : Type} (f : Nat → α) (p : α → Bool) (m : Nat) :
    (((List.range m).map f).filter p).length = countRange (fun i => p (f i)) m := by
  rw [List.filter_map, List.length_map]; exact list_filter_range_len (fun i => p (f i)) m

private theorem list_filter_flatMap_range_len {α : Type} (g : Nat → List α) (p : α → Bool) (m : Nat) :
    (((List.range m).flatMap g).filter p).length =
      sumRange (fun i => ((g i).filter p).length) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.filter_append, List.length_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, sumRange]

private theorem dnInDeg_core_zero (k : Nat) (hk : 4 ≤ k) :
    dnInDeg k (k - 1) 0 = 0 := by
  unfold dnInDeg
  refine Eq.trans (b := (sumRange (fun _ => 0) k)) ?_ ?_
  · apply sumRange_congr; intro v1 _
    refine Eq.trans (b := (countRange (fun _ => false) (k - 1))) ?_ ?_
    · apply countRange_congr; intro t1 _
      unfold dnArrow
      cases h : (decide (v1 < k ∧ t1 < k - 1 ∧ k - 1 < k ∧ 0 < k - 1) &&
        (decide (v1 = 0 ∧ k - 1 = 2 ∧ t1 = 0) || decide (v1 = 1 ∧ k - 1 = 2 ∧ t1 = 0) ||
         decide (v1 = 2 ∧ k - 1 = 0 ∧ t1 + 1 = 0) || decide (v1 = 2 ∧ k - 1 = 1 ∧ t1 + 1 = 0) ||
         decide (2 ≤ v1 ∧ v1 + 1 = k - 1 ∧ k - 1 < k ∧ t1 + 1 = 0) ||
         decide (2 ≤ k - 1 ∧ k - 1 + 1 = v1 ∧ v1 < k ∧ t1 = 0)))
      · rfl
      · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
        omega
    · exact countRange_zero (k - 1)
  · exact sumRange_zero k

private theorem dnTruncInDeg_core (n k v t : Nat) :
    dnTruncInDeg n k (.core v t) =
      dnInDeg k v t + (if k < n ∧ v = k - 1 ∧ t = 0 then 1 else 0) := by
  unfold dnTruncInDeg dnTruncVertices
  rw [List.filter_append, List.filter_append, List.length_append, List.length_append]
  have h1 : (((List.range k).flatMap (fun v1 => (List.range (k - 1)).map (fun t1 => DnTruncVertex.core v1 t1))).filter
      (fun y => dnTruncArrow n k y (.core v t))).length = dnInDeg k v t := by
    rw [list_filter_flatMap_range_len]
    unfold dnInDeg
    apply sumRange_congr; intro v1 _
    rw [list_filter_map_range_len]
    rfl
  have h2 : (((List.range (n - k)).map DnTruncVertex.tailProj).filter
      (fun y => dnTruncArrow n k y (.core v t))).length =
      if k < n ∧ v = k - 1 ∧ t = 0 then 1 else 0 := by
    rw [list_filter_map_range_len]
    by_cases hc : k < n ∧ v = k - 1 ∧ t = 0
    · rw [if_pos hc]
      refine Eq.trans (b := (countRange (fun i => decide (i = 0)) (n - k))) ?_ ?_
      · apply countRange_congr; intro i _
        cases i with
        | zero => simp [dnTruncArrow, hc]
        | succ i => simp [dnTruncArrow]
      · rw [countRange_eq_single, if_pos (by omega)]
    · rw [if_neg hc]
      refine Eq.trans (b := (countRange (fun _ => false) (n - k))) ?_ ?_
      · apply countRange_congr; intro i _
        cases i with
        | zero => simp [dnTruncArrow, hc]
        | succ i => simp [dnTruncArrow]
      · exact countRange_zero (n - k)
  have h3 : (((List.range (n - k)).map DnTruncVertex.tailSimple).filter
      (fun y => dnTruncArrow n k y (.core v t))).length = 0 := by
    rw [list_filter_map_range_len]
    exact countRange_zero (n - k)
  rw [h1, h2, h3, Nat.add_zero]

private theorem dnTruncInDeg_tailSimple (n k i : Nat) (hi : i + 1 < n - k) :
    dnTruncInDeg n k (.tailSimple i) = 1 := by
  unfold dnTruncInDeg dnTruncVertices
  rw [List.filter_append, List.filter_append, List.length_append, List.length_append]
  have h1 : (((List.range k).flatMap (fun v1 => (List.range (k - 1)).map (fun t1 => DnTruncVertex.core v1 t1))).filter
      (fun y => dnTruncArrow n k y (.tailSimple i))).length = 0 := by
    rw [list_filter_flatMap_range_len]
    refine Eq.trans (b := (sumRange (fun _ => 0) k)) ?_ ?_
    · apply sumRange_congr; intro v1 _
      rw [list_filter_map_range_len]
      exact countRange_zero (k - 1)
    · exact sumRange_zero k
  have h2 : (((List.range (n - k)).map DnTruncVertex.tailProj).filter
      (fun y => dnTruncArrow n k y (.tailSimple i))).length = 1 := by
    rw [list_filter_map_range_len]
    refine Eq.trans (b := (countRange (fun j => decide (j = i + 1)) (n - k))) ?_ ?_
    · apply countRange_congr; intro j hj
      simp only [dnTruncArrow]
      by_cases h : j = i + 1
      · subst h; simp [hj]
      · simp [h]; omega
    · rw [countRange_eq_single, if_pos hi]
  have h3 : (((List.range (n - k)).map DnTruncVertex.tailSimple).filter
      (fun y => dnTruncArrow n k y (.tailSimple i))).length = 0 := by
    rw [list_filter_map_range_len]
    exact countRange_zero (n - k)
  rw [h1, h2, h3]

private theorem dnTruncMiddleCount_eval (n k : Nat) (hk : 4 ≤ k) (hkn : k ≤ n) :
    dnTruncMiddleCount n k 3 = k - 2 ∧
    dnTruncMiddleCount n k 1 = n + 2 * k - 6 := by
  have hcore_split : ∀ m,
      (((List.range k).flatMap (fun v => (List.range (k - 1)).map (fun t => DnTruncVertex.core v t))).filter
        (fun x => !dnTruncIsProj n k x && decide (dnTruncInDeg n k x = m))).length =
      dnMiddleCount k m + (if k < n ∧ m = 1 then 1 else 0) := by
    intro m
    rw [list_filter_flatMap_range_len]
    have hperV : ∀ v, v < k →
        (((List.range (k - 1)).map (fun t => DnTruncVertex.core v t)).filter
          (fun x => !dnTruncIsProj n k x && decide (dnTruncInDeg n k x = m))).length =
        countRange (fun t => decide (0 < t) && decide (dnInDeg k v t = m)) (k - 1) +
        (if k < n ∧ v = k - 1 ∧ m = 1 then 1 else 0) := by
      intro v hv
      rw [list_filter_map_range_len]
      unfold countRange
      have hkm1 : k - 1 = (k - 2) + 1 := by omega
      -- Split t = 0 and t > 0 via sumRange_congr after isolating t = 0
      have hsplit : ∀ t, t < k - 1 →
          (if (!dnTruncIsProj n k (.core v t) && decide (dnTruncInDeg n k (.core v t) = m)) then 1 else 0) =
          (if (decide (0 < t) && decide (dnInDeg k v t = m)) then 1 else 0) +
          (if t = 0 ∧ k < n ∧ v = k - 1 ∧ m = 1 then 1 else 0) := by
        intro t ht
        rw [dnTruncInDeg_core n k v t]
        by_cases ht0 : t = 0
        · subst ht0
          simp only [Nat.lt_irrefl, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          by_cases hlt : k < n
          · by_cases hvk : v = k - 1
            · subst hvk
              simp only [dnTruncIsProj, hlt, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
                         decide_false, Bool.not_false, Bool.true_and, and_self, dnInDeg_core_zero k hk,
                         Nat.zero_add]
              by_cases hm1 : m = 1
              · subst hm1; simp
              · simp [hm1]; omega
            · simp [dnTruncIsProj, hlt, hvk]
          · simp [dnTruncIsProj, hlt]
        · have hpos : 0 < t := by omega
          simp only [dnTruncIsProj, ht0, hpos, decide_true, Bool.true_and, false_and, and_false]
          by_cases hlt : k < n <;> simp [hlt]
      rw [sumRange_congr hsplit, sumRange_add]
      congr 1
      refine Eq.trans (b := (sumRange (fun t => if t = 0 then (if k < n ∧ v = k - 1 ∧ m = 1 then 1 else 0) else 0) (k - 1))) ?_ ?_
      · apply sumRange_congr; intro t _
        by_cases ht0 : t = 0 <;> simp [ht0]
      · rw [sumRange_ite_single, if_pos (by omega)]
    rw [sumRange_congr hperV, sumRange_add]
    congr 1
    refine Eq.trans (b := (sumRange (fun v => if v = k - 1 then (if k < n ∧ m = 1 then 1 else 0) else 0) k)) ?_ ?_
    · apply sumRange_congr; intro v _
      by_cases hvk : v = k - 1
      · subst hvk; by_cases hc : k < n ∧ m = 1 <;> simp [hc]
      · simp [hvk]
    · rw [sumRange_ite_single, if_pos (by omega)]
  have htailProj_zero : ∀ m,
      (((List.range (n - k)).map DnTruncVertex.tailProj).filter
        (fun x => !dnTruncIsProj n k x && decide (dnTruncInDeg n k x = m))).length = 0 := by
    intro m
    rw [list_filter_map_range_len]
    refine Eq.trans (b := (countRange (fun _ => false) (n - k))) ?_ ?_
    · apply countRange_congr; intro i _; simp [dnTruncIsProj]
    · exact countRange_zero (n - k)
  rcases dnMiddleCount_eval k hk with ⟨hM1, _, hM3⟩
  constructor
  · unfold dnTruncMiddleCount dnTruncVertices
    rw [List.filter_append, List.filter_append, List.length_append, List.length_append,
        hcore_split 3, htailProj_zero 3]
    have hts : (((List.range (n - k)).map DnTruncVertex.tailSimple).filter
        (fun x => !dnTruncIsProj n k x && decide (dnTruncInDeg n k x = 3))).length = 0 := by
      rw [list_filter_map_range_len]
      refine Eq.trans (b := (countRange (fun _ => false) (n - k))) ?_ ?_
      · apply countRange_congr; intro i hi
        by_cases hlast : i + 1 = n - k
        · simp [dnTruncIsProj, hlast]
        · have hlt : i + 1 < n - k := by omega
          simp [dnTruncIsProj, hlast, dnTruncInDeg_tailSimple n k i hlt]
      · exact countRange_zero (n - k)
    rw [hts, hM3]
    simp
  · unfold dnTruncMiddleCount dnTruncVertices
    rw [List.filter_append, List.filter_append, List.length_append, List.length_append,
        hcore_split 1, htailProj_zero 1]
    have hts : (((List.range (n - k)).map DnTruncVertex.tailSimple).filter
        (fun x => !dnTruncIsProj n k x && decide (dnTruncInDeg n k x = 1))).length =
        if k < n then n - k - 1 else 0 := by
      rw [list_filter_map_range_len]
      by_cases hlt : k < n
      · rw [if_pos hlt]
        have hcount : countRange (fun i => decide (i ≠ n - k - 1)) (n - k) = n - k - 1 := by
          have hadd : countRange (fun i => decide (i ≠ n - k - 1)) (n - k) +
              countRange (fun i => decide (i = n - k - 1)) (n - k) = n - k := by
            unfold countRange
            rw [← sumRange_add]
            refine Eq.trans (b := (sumRange (fun _ => 1) (n - k))) ?_ ?_
            · apply sumRange_congr; intro i _
              by_cases h : i = n - k - 1 <;> simp [h]
            · rw [sumRange_const, Nat.mul_one]
          rw [countRange_eq_single, if_pos (by omega)] at hadd
          omega
        rw [← hcount]
        apply countRange_congr; intro i hi
        by_cases hlast : i + 1 = n - k
        · have heq : i = n - k - 1 := by omega
          have hd : decide (i ≠ n - k - 1) = false := by simp [heq]
          simp [dnTruncIsProj, hlast, hd]
        · have hne : i ≠ n - k - 1 := by omega
          have hd : decide (i ≠ n - k - 1) = true := decide_eq_true hne
          have hi1 : i + 1 < n - k := by omega
          simp [dnTruncIsProj, hlast, hd, dnTruncInDeg_tailSimple n k i hi1]
      · rw [if_neg hlt]
        have h0 : n - k = 0 := by omega
        rw [h0]; rfl
    rw [hts, hM1]
    by_cases hlt : k < n <;> simp [hlt] <;> omega

/-! ## Section 4: Pillar 4 — Universal String `D_n / <0 -> 2 -> 3>` (`n >= 4`) -/

private theorem list_filter_map_range_eq_nil {α : Type} (f : Nat → α) (p : α → Bool) (m : Nat)
    (h : ∀ i, i < m → p (f i) = false) :
    ((List.range m).map f).filter p = [] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.filter_append, ih (fun i hi => h i (by omega))]
    simp [h m (by omega)]

private theorem list_filter_map_range_eq_single {α : Type} (f : Nat → α) (p : α → Bool)
    (m a : Nat) (ha : a < m) (hpa : p (f a) = true)
    (hother : ∀ i, i < m → i ≠ a → p (f i) = false) :
    ((List.range m).map f).filter p = [f a] := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.filter_append]
    by_cases ham : a = m
    · subst ham
      rw [list_filter_map_range_eq_nil f p a (fun i hi => hother i (by omega) (by omega))]
      simp [hpa]
    · rw [ih (by omega) (fun i hi hne => hother i (by omega) hne)]
      simp [hother m (by omega) (by omega)]

private theorem list_filter_flatMap_range_eq_nil {α : Type} (g : Nat → List α) (p : α → Bool) (m : Nat)
    (h : ∀ i, i < m → (g i).filter p = []) :
    ((List.range m).flatMap g).filter p = [] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.filter_append, ih (fun i hi => h i (by omega))]
    simp [h m (by omega)]

private theorem list_filter_flatMap_range_eq_single {α : Type} (g : Nat → List α) (p : α → Bool)
    (m a : Nat) (ha : a < m)
    (hother : ∀ i, i < m → i ≠ a → (g i).filter p = []) :
    ((List.range m).flatMap g).filter p = (g a).filter p := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.filter_append]
    by_cases ham : a = m
    · subst ham
      rw [list_filter_flatMap_range_eq_nil g p a (fun i hi => hother i (by omega) (by omega))]
      simp
    · rw [ih (by omega) (fun i hi hne => hother i (by omega) hne)]
      simp [hother m (by omega) (by omega)]

private theorem list_filter_flatMap_range_eq_two {α : Type} (g : Nat → List α) (p : α → Bool)
    (m a b : Nat) (hab : a < b) (hb : b < m)
    (hother : ∀ i, i < m → i ≠ a → i ≠ b → (g i).filter p = []) :
    ((List.range m).flatMap g).filter p = (g a).filter p ++ (g b).filter p := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.filter_append]
    by_cases hbm : b = m
    · subst hbm
      rw [list_filter_flatMap_range_eq_single g p b a hab
            (fun i hi hne => hother i (by omega) hne (by omega))]
      simp
    · rw [ih (by omega) (fun i hi h1 h2 => hother i (by omega) h1 h2)]
      simp [hother m (by omega) (by omega) (by omega)]

private def dnStrChains (n : Nat) : List DnStrVertex :=
  (List.range (n - 1)).flatMap (fun i =>
    (List.range (n - 1 - i)).map (fun d => DnStrVertex.chain (i + 1) (i + 1 + d)))

private theorem dnStrChains_filter_none (n : Nat) (p : DnStrVertex → Bool)
    (h : ∀ l r, 1 ≤ l → l ≤ r → r < n → p (.chain l r) = false) :
    (dnStrChains n).filter p = [] := by
  unfold dnStrChains
  apply list_filter_flatMap_range_eq_nil
  intro i hi
  apply list_filter_map_range_eq_nil
  intro d hd
  exact h (i + 1) (i + 1 + d) (by omega) (by omega) (by omega)

private theorem dnStrChains_filter_one (n l0 r0 : Nat) (p : DnStrVertex → Bool)
    (hl0 : 1 ≤ l0) (hlr0 : l0 ≤ r0) (hr0 : r0 < n)
    (hp : p (.chain l0 r0) = true)
    (hother : ∀ l r, 1 ≤ l → l ≤ r → r < n → (l ≠ l0 ∨ r ≠ r0) → p (.chain l r) = false) :
    (dnStrChains n).filter p = [.chain l0 r0] := by
  unfold dnStrChains
  rw [list_filter_flatMap_range_eq_single _ p (n - 1) (l0 - 1) (by omega)]
  · have hsub1 : l0 - 1 + 1 = l0 := by omega
    have hsub2 : l0 + (r0 - l0) = r0 := by omega
    rw [list_filter_map_range_eq_single (fun d => DnStrVertex.chain (l0 - 1 + 1) (l0 - 1 + 1 + d)) p (n - 1 - (l0 - 1)) (r0 - l0) (by omega)]
    · rw [hsub1, hsub2]
    · rw [hsub1, hsub2]; exact hp
    · intro d hd hne
      exact hother (l0 - 1 + 1) (l0 - 1 + 1 + d) (by omega) (by omega) (by omega) (Or.inr (by omega))
  · intro i hi hne
    apply list_filter_map_range_eq_nil
    intro d hd
    exact hother (i + 1) (i + 1 + d) (by omega) (by omega) (by omega) (Or.inl (by omega))

private theorem dnStrChains_filter_two (n l1 r1 l2 r2 : Nat) (p : DnStrVertex → Bool)
    (hl1 : 1 ≤ l1) (hlr1 : l1 ≤ r1) (hr1 : r1 < n)
    (hl2 : 1 ≤ l2) (hlr2 : l2 ≤ r2) (hr2 : r2 < n)
    (hlt : l1 < l2)
    (hp1 : p (.chain l1 r1) = true) (hp2 : p (.chain l2 r2) = true)
    (hother : ∀ l r, 1 ≤ l → l ≤ r → r < n →
      (l ≠ l1 ∨ r ≠ r1) → (l ≠ l2 ∨ r ≠ r2) → p (.chain l r) = false) :
    (dnStrChains n).filter p = [.chain l1 r1, .chain l2 r2] := by
  unfold dnStrChains
  rw [list_filter_flatMap_range_eq_two _ p (n - 1) (l1 - 1) (l2 - 1) (by omega) (by omega)]
  · have ha1 : l1 - 1 + 1 = l1 := by omega
    have ha2 : l1 + (r1 - l1) = r1 := by omega
    have hb1 : l2 - 1 + 1 = l2 := by omega
    have hb2 : l2 + (r2 - l2) = r2 := by omega
    rw [list_filter_map_range_eq_single (fun d => DnStrVertex.chain (l1 - 1 + 1) (l1 - 1 + 1 + d)) p (n - 1 - (l1 - 1)) (r1 - l1) (by omega),
        list_filter_map_range_eq_single (fun d => DnStrVertex.chain (l2 - 1 + 1) (l2 - 1 + 1 + d)) p (n - 1 - (l2 - 1)) (r2 - l2) (by omega)]
    · rw [ha1, ha2, hb1, hb2]; rfl
    · rw [hb1, hb2]; exact hp2
    · intro d hd hne
      exact hother (l2 - 1 + 1) (l2 - 1 + 1 + d) (by omega) (by omega) (by omega)
        (Or.inl (by omega)) (Or.inr (by omega))
    · rw [ha1, ha2]; exact hp1
    · intro d hd hne
      exact hother (l1 - 1 + 1) (l1 - 1 + 1 + d) (by omega) (by omega) (by omega)
        (Or.inr (by omega)) (Or.inl (by omega))
  · intro i hi hne1 hne2
    apply list_filter_map_range_eq_nil
    intro d hd
    exact hother (i + 1) (i + 1 + d) (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega))

private theorem dnStrPreds_str0 (n : Nat) :
    (dnStrVertices n).filter (fun y => dnStrArrow n y .str0) = [.str021] := by
  unfold dnStrVertices
  rw [List.filter_append]
  have hc : (dnStrChains n).filter (fun y => dnStrArrow n y .str0) = [] :=
    dnStrChains_filter_none n _ (fun l r _ _ _ => by simp [dnStrArrow])
  change ([DnStrVertex.str0, .str02, .str021].filter (fun y => dnStrArrow n y .str0)) ++
      (dnStrChains n).filter (fun y => dnStrArrow n y .str0) = _
  rw [hc]; rfl

private theorem dnStrPreds_str021 (n : Nat) (hn : 4 ≤ n) :
    (dnStrVertices n).filter (fun y => dnStrArrow n y .str021) = [.str02, .chain 1 2] := by
  unfold dnStrVertices
  rw [List.filter_append]
  have hc : (dnStrChains n).filter (fun y => dnStrArrow n y .str021) = [.chain 1 2] := by
    apply dnStrChains_filter_one n 1 2 _ (by omega) (by omega) (by omega) rfl
    intro l r _ _ _ hne
    rcases hne with hl | hr
    · cases l with
      | zero => rfl
      | succ l =>
        cases l with
        | zero => omega
        | succ l => simp [dnStrArrow]
    · cases l with
      | zero => rfl
      | succ l =>
        cases l with
        | zero =>
          cases r with
          | zero => rfl
          | succ r =>
            cases r with
            | zero => rfl
            | succ r =>
              cases r with
              | zero => omega
              | succ r => rfl
        | succ l => simp [dnStrArrow]
  change ([DnStrVertex.str0, .str02, .str021].filter (fun y => dnStrArrow n y .str021)) ++
      (dnStrChains n).filter (fun y => dnStrArrow n y .str021) = _
  rw [hc]; rfl

private theorem dnStrPreds_chain11 (n : Nat) :
    (dnStrVertices n).filter (fun y => dnStrArrow n y (.chain 1 1)) = [.str021] := by
  unfold dnStrVertices
  rw [List.filter_append]
  have hc : (dnStrChains n).filter (fun y => dnStrArrow n y (.chain 1 1)) = [] := by
    apply dnStrChains_filter_none n _
    intro l r hl hlr hr
    unfold dnStrArrow
    simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not,
               Bool.not_eq_false', decide_eq_true_eq]
    right; constructor
    · omega
    · right; exact ⟨trivial, trivial⟩
  change ([DnStrVertex.str0, .str02, .str021].filter (fun y => dnStrArrow n y (.chain 1 1))) ++
      (dnStrChains n).filter (fun y => dnStrArrow n y (.chain 1 1)) = _
  rw [hc]; rfl

private theorem dnStrPreds_chainDiag (n l : Nat) (hl : 2 ≤ l) (hln : l + 1 < n) :
    (dnStrVertices n).filter (fun y => dnStrArrow n y (.chain l l)) = [.chain l (l + 1)] := by
  unfold dnStrVertices
  rw [List.filter_append]
  have hpref : [DnStrVertex.str0, .str02, .str021].filter (fun y => dnStrArrow n y (.chain l l)) = [] := by
    cases l with
    | zero => omega
    | succ l =>
      cases l with
      | zero => omega
      | succ l => rfl
  have hc : (dnStrChains n).filter (fun y => dnStrArrow n y (.chain l l)) = [.chain l (l + 1)] := by
    apply dnStrChains_filter_one n l (l + 1) _ (by omega) (by omega) hln
    · unfold dnStrArrow
      simp [(by omega : 1 ≤ l), (by omega : l ≤ l + 1), hln, (by omega : l < n)]; omega
    · intro l1 r1 hl1 hlr1 hr1 hne
      unfold dnStrArrow
      simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not,
                 Bool.not_eq_false', decide_eq_true_eq]
      right; constructor
      · omega
      · left; omega
  change ([DnStrVertex.str0, .str02, .str021].filter (fun y => dnStrArrow n y (.chain l l))) ++
      (dnStrChains n).filter (fun y => dnStrArrow n y (.chain l l)) = _
  rw [hpref, hc]; rfl

private theorem dnStrPreds_chainOff (n l r : Nat) (hl : 1 ≤ l) (hlr : l < r) (hrn : r + 1 < n) :
    (dnStrVertices n).filter (fun y => dnStrArrow n y (.chain l r)) =
      [.chain l (r + 1), .chain (l + 1) r] := by
  unfold dnStrVertices
  rw [List.filter_append]
  have hpref : [DnStrVertex.str0, .str02, .str021].filter (fun y => dnStrArrow n y (.chain l r)) = [] := by
    cases r with
    | zero => omega
    | succ r =>
      cases r with
      | zero => omega
      | succ r =>
        cases l with
        | zero => omega
        | succ l =>
          cases l with
          | zero => rfl
          | succ l => rfl
  have hc : (dnStrChains n).filter (fun y => dnStrArrow n y (.chain l r)) =
      [.chain l (r + 1), .chain (l + 1) r] := by
    apply dnStrChains_filter_two n l (r + 1) (l + 1) r _
      hl (by omega) hrn (by omega) (by omega) (by omega) (by omega)
    · unfold dnStrArrow
      have hne : ¬ (l = 1 ∧ r = 1) := by omega
      simp [hl, (by omega : l ≤ r + 1), hrn, (by omega : l ≤ r), (by omega : r < n), hne]
    · unfold dnStrArrow
      simp [(by omega : 1 ≤ l + 1), (by omega : l + 1 ≤ r), (by omega : r < n), hl, (by omega : l ≤ r)]
    · intro l1 r1 hl1 hlr1 hr1 hne1 hne2
      unfold dnStrArrow
      simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not,
                 Bool.not_eq_false', decide_eq_true_eq]
      right; constructor
      · omega
      · left; omega
  change ([DnStrVertex.str0, .str02, .str021].filter (fun y => dnStrArrow n y (.chain l r))) ++
      (dnStrChains n).filter (fun y => dnStrArrow n y (.chain l r)) = _
  rw [hpref, hc]; rfl

private theorem dnStr_mem_chain_bounds {n l r : Nat} (h : DnStrVertex.chain l r ∈ dnStrVertices n) :
    1 ≤ l ∧ l ≤ r ∧ r < n := by
  unfold dnStrVertices at h
  rw [List.mem_append] at h
  rcases h with h1 | h2
  · simp at h1
  · rw [List.mem_flatMap] at h2
    rcases h2 with ⟨i, hi, h3⟩
    rw [List.mem_map] at h3
    rcases h3 with ⟨d, hd, heq⟩
    rw [List.mem_range] at hi hd
    injection heq with hl hr
    omega

private theorem dnStr_universal (n : Nat) (hn : 4 ≤ n) :
    (∀ x, x ∈ dnStrVertices n → dnStrIsProj n x = false →
      ∀ j, j < n → dnStrDim x j + dnStrDim (dnStrTau x) j = dnStrPredDimSum n x j) ∧
    dnStrMiddleCount n 3 = 0 ∧
    dnStrMiddleCount n 1 = n - 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx hnp j _
    cases x with
    | str02 => simp [dnStrIsProj] at hnp
    | str0 =>
      unfold dnStrPredDimSum
      rw [dnStrPreds_str0 n]
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, dnStrTau, dnStrDim]
      by_cases h0 : j = 0 <;> by_cases h1 : j = 1 <;> by_cases h2 : j = 2 <;>
        simp [h0, h1, h2] <;> omega
    | str021 =>
      unfold dnStrPredDimSum
      rw [dnStrPreds_str021 n hn]
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, dnStrTau, dnStrDim]
      by_cases h0 : j = 0 <;> by_cases h1 : j = 1 <;> by_cases h2 : j = 2
      · omega
      · omega
      · omega
      · subst h0; simp
      · omega
      · subst h1; simp
      · subst h2; simp
      · have hne2 : ¬ (2 ≤ j ∧ j ≤ 2) := by omega
        have hne12 : ¬ (1 ≤ j ∧ j ≤ 2) := by omega
        simp [h0, h1, h2, hne2, hne12]
    | chain l r =>
      rcases dnStr_mem_chain_bounds hx with ⟨hl, hlr, hrn⟩
      have hrne : r ≠ n - 1 := by
        simp only [dnStrIsProj, decide_eq_false_iff_not] at hnp
        exact hnp
      have hr1 : r + 1 < n := by omega
      by_cases h11 : l = 1 ∧ r = 1
      · rcases h11 with ⟨rfl, rfl⟩
        unfold dnStrPredDimSum
        rw [dnStrPreds_chain11 n]
        simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, dnStrTau, dnStrDim]
        by_cases h0 : j = 0 <;> by_cases h1 : j = 1 <;> by_cases h2 : j = 2 <;>
          simp [h0, h1, h2] <;> omega
      · have htau : dnStrTau (.chain l r) = .chain (l + 1) (r + 1) := by
          cases l with
          | zero => omega
          | succ l =>
            cases l with
            | zero =>
              cases r with
              | zero => omega
              | succ r =>
                cases r with
                | zero => exact False.elim (h11 ⟨rfl, rfl⟩)
                | succ r => rfl
            | succ l => rfl
        by_cases heq : l = r
        · subst heq
          have hl2 : 2 ≤ l := by omega
          unfold dnStrPredDimSum
          rw [dnStrPreds_chainDiag n l hl2 hr1, htau]
          simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, dnStrDim]
          by_cases hj1 : l ≤ j ∧ j ≤ l <;> by_cases hj2 : l + 1 ≤ j ∧ j ≤ l + 1 <;>
            by_cases hj3 : l ≤ j ∧ j ≤ l + 1 <;> simp [hj1, hj2, hj3] <;> omega
        · have hlt : l < r := by omega
          unfold dnStrPredDimSum
          rw [dnStrPreds_chainOff n l r hl hlt hr1, htau]
          simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, dnStrDim]
          by_cases h1 : l ≤ j ∧ j ≤ r <;> by_cases h2 : l + 1 ≤ j ∧ j ≤ r + 1 <;>
            by_cases h3 : l ≤ j ∧ j ≤ r + 1 <;> by_cases h4 : l + 1 ≤ j ∧ j ≤ r <;>
            simp [h1, h2, h3, h4] <;> omega
  · -- dnStrMiddleCount n 3 = 0
    have hdeg_le2 : ∀ x, x ∈ dnStrVertices n → dnStrIsProj n x = false →
        dnStrInDeg n x = 1 ∨ dnStrInDeg n x = 2 := by
      intro x hx hnp
      cases x with
      | str02 => simp [dnStrIsProj] at hnp
      | str0 => left; unfold dnStrInDeg; rw [dnStrPreds_str0 n]; rfl
      | str021 => right; unfold dnStrInDeg; rw [dnStrPreds_str021 n hn]; rfl
      | chain l r =>
        rcases dnStr_mem_chain_bounds hx with ⟨hl, hlr, hrn⟩
        have hrne : r ≠ n - 1 := by simp only [dnStrIsProj, decide_eq_false_iff_not] at hnp; exact hnp
        have hr1 : r + 1 < n := by omega
        by_cases h11 : l = 1 ∧ r = 1
        · rcases h11 with ⟨rfl, rfl⟩
          left; unfold dnStrInDeg; rw [dnStrPreds_chain11 n]; rfl
        · by_cases heq : l = r
          · subst heq
            left; unfold dnStrInDeg; rw [dnStrPreds_chainDiag n l (by omega) hr1]; rfl
          · right; unfold dnStrInDeg; rw [dnStrPreds_chainOff n l r hl (by omega) hr1]; rfl
    unfold dnStrMiddleCount
    have hnil : ∀ L : List DnStrVertex, (∀ x, x ∈ L → x ∈ dnStrVertices n) →
        (L.filter (fun x => !dnStrIsProj n x && decide (dnStrInDeg n x = 3))).length = 0 := by
      intro L hL
      induction L with
      | nil => rfl
      | cons a t ih =>
        have ha := hL a (by simp)
        have hfalse : (!dnStrIsProj n a && decide (dnStrInDeg n a = 3)) = false := by
          cases hp : dnStrIsProj n a
          · rcases hdeg_le2 a ha hp with h | h <;> simp [h]
          · simp
        simp only [List.filter_cons, hfalse]
        exact ih (fun x hx => hL x (by simp [hx]))
    exact hnil (dnStrVertices n) (fun _ hx => hx)
  · -- dnStrMiddleCount n 1 = n - 1
    unfold dnStrMiddleCount dnStrVertices
    rw [List.filter_append, List.length_append]
    have hpref : ([DnStrVertex.str0, .str02, .str021].filter
        (fun x => !dnStrIsProj n x && decide (dnStrInDeg n x = 1))).length = 1 := by
      have h0 : dnStrInDeg n .str0 = 1 := by unfold dnStrInDeg; rw [dnStrPreds_str0 n]; rfl
      have h021 : dnStrInDeg n .str021 = 2 := by unfold dnStrInDeg; rw [dnStrPreds_str021 n hn]; rfl
      simp [dnStrIsProj, h0, h021]
    have hchains : (((List.range (n - 1)).flatMap (fun i =>
        (List.range (n - 1 - i)).map (fun d => DnStrVertex.chain (i + 1) (i + 1 + d)))).filter
        (fun x => !dnStrIsProj n x && decide (dnStrInDeg n x = 1))).length = n - 2 := by
      rw [list_filter_flatMap_range_len]
      refine Eq.trans (b := (sumRange (fun i => if i < n - 2 then 1 else 0) (n - 1))) ?_ ?_
      · apply sumRange_congr; intro i hi
        rw [list_filter_map_range_len]
        by_cases hilast : i < n - 2
        · rw [if_pos hilast]
          refine Eq.trans (b := (countRange (fun d => decide (d = 0)) (n - 1 - i))) ?_ ?_
          · apply countRange_congr; intro d hd
            by_cases hd0 : d = 0
            · subst hd0
              have hnp : dnStrIsProj n (.chain (i + 1) (i + 1 + 0)) = false := by
                simp only [dnStrIsProj, decide_eq_false_iff_not]; omega
              have hdeg : dnStrInDeg n (.chain (i + 1) (i + 1 + 0)) = 1 := by
                unfold dnStrInDeg
                by_cases hi0 : i = 0
                · subst hi0; rw [dnStrPreds_chain11 n]; rfl
                · rw [dnStrPreds_chainDiag n (i + 1) (by omega) (by omega)]; rfl
              simp [hnp, hdeg]
            · simp only [hd0, decide_false]
              cases hp : dnStrIsProj n (.chain (i + 1) (i + 1 + d))
              · have hrne : i + 1 + d ≠ n - 1 := by
                  simp only [dnStrIsProj, decide_eq_false_iff_not] at hp; exact hp
                have hdeg : dnStrInDeg n (.chain (i + 1) (i + 1 + d)) = 2 := by
                  unfold dnStrInDeg
                  rw [dnStrPreds_chainOff n (i + 1) (i + 1 + d) (by omega) (by omega) (by omega)]; rfl
                simp [hdeg]
              · simp
          · rw [countRange_eq_single, if_pos (by omega)]
        · rw [if_neg hilast]
          refine Eq.trans (b := (countRange (fun _ => false) (n - 1 - i))) ?_ ?_
          · apply countRange_congr; intro d hd
            have hp : dnStrIsProj n (.chain (i + 1) (i + 1 + d)) = true := by
              simp only [dnStrIsProj, decide_eq_true_eq]; omega
            simp [hp]
          · exact countRange_zero (n - 1 - i)
      · have hn1 : n - 1 = (n - 2) + 1 := by omega
        rw [hn1]
        simp only [sumRange, Nat.lt_irrefl, ↓reduceIte, Nat.add_zero]
        refine Eq.trans (b := (sumRange (fun _ => 1) (n - 2))) ?_ ?_
        · apply sumRange_congr; intro i hi; rw [if_pos hi]
        · rw [sumRange_const, Nat.mul_one]
    rw [hpref, hchains]
    omega

end OMA.S_mo_248514

/-- Verified complete proof of `OMA.S_mo_248514.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_248514.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨OMA.S_mo_248514.ar_proj_inj_balance,
           OMA.S_mo_248514.ar_mesh_counting,
           OMA.S_mo_248514.ar_mesh_corollary⟩
  · exact OMA.S_mo_248514.an_universal_theorem
  · refine ⟨fun n hn => ?_, fun n k hk hkn => OMA.S_mo_248514.dnTruncMiddleCount_eval n k hk hkn⟩
    rcases OMA.S_mo_248514.dnMiddleCount_eval n hn with ⟨h1, h2, h3⟩
    exact ⟨fun v t j hv ht _ => OMA.S_mo_248514.dnDim_mesh n v t j hn hv ht, h1, h2, h3⟩
  · refine ⟨fun n hn => OMA.S_mo_248514.dnStr_universal n hn, ?_, ?_⟩
    · exact ⟨(OMA.S_mo_248514.dnStr_universal 4 (by omega)).2.2,
             (OMA.S_mo_248514.dnMiddleCount_eval 4 (by omega)).1⟩
    · exact ⟨(OMA.S_mo_248514.dnStr_universal 5 (by omega)).2.2,
             (OMA.S_mo_248514.dnTruncMiddleCount_eval 5 4 (by omega) (by omega)).2,
             (OMA.S_mo_248514.dnMiddleCount_eval 5 (by omega)).1⟩
