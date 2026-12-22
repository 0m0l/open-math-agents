import OMAStatements.S_mo_501070

-- ==================== PART 1 ====================
section Part1Section

namespace OMA.S_mo_501070.Part1

open OMA.S_mo_501070

/-! ### Simple reflections and inversion numbers -/

private lemma perm_apply_inv {n : ℕ} (w : Equiv.Perm (Fin n)) (x : Fin n) :
    w (w⁻¹ x) = x :=
  w.apply_symm_apply x

private lemma perm_inv_apply {n : ℕ} (w : Equiv.Perm (Fin n)) (x : Fin n) :
    w⁻¹ (w x) = x :=
  w.symm_apply_apply x

private lemma simpleRefl_mul_self {n : ℕ} (i : Fin (n - 1)) :
    simpleRefl i * simpleRefl i = 1 := by
  simp [simpleRefl, Equiv.swap_mul_self]

private lemma simpleRefl_inv {n : ℕ} (i : Fin (n - 1)) :
    (simpleRefl i)⁻¹ = simpleRefl i :=
  (mul_eq_one_iff_eq_inv.mp (simpleRefl_mul_self i)).symm

private lemma simpleRefl_mul_cancel_left {n : ℕ} (i : Fin (n - 1)) (w : Equiv.Perm (Fin n)) :
    simpleRefl i * (simpleRefl i * w) = w := by
  rw [← mul_assoc, simpleRefl_mul_self, one_mul]

private lemma simpleRefl_mul_cancel_right {n : ℕ} (i : Fin (n - 1)) (w : Equiv.Perm (Fin n)) :
    w * simpleRefl i * simpleRefl i = w := by
  rw [mul_assoc, simpleRefl_mul_self, mul_one]

private lemma simpleRefl_ne_one {n : ℕ} (i : Fin (n - 1)) :
    simpleRefl i ≠ 1 := by
  intro h
  have happ := congrArg (fun p => (p ⟨i.val, by omega⟩).val) h
  simp only [simpleRefl, Equiv.swap_apply_left, Equiv.Perm.one_apply] at happ
  omega

private lemma simpleRefl_apply_lt_iff {n : ℕ} (i : Fin (n - 1)) (u v : Fin n)
    (hne : ¬ ((u = ⟨i.val, by omega⟩ ∧ v = ⟨i.val + 1, by omega⟩) ∨
              (u = ⟨i.val + 1, by omega⟩ ∧ v = ⟨i.val, by omega⟩))) :
    simpleRefl i u < simpleRefl i v ↔ u < v := by
  have hi : i.val + 1 < n := by omega
  let a : Fin n := ⟨i.val, by omega⟩
  let b : Fin n := ⟨i.val + 1, hi⟩
  have hswap : simpleRefl i = Equiv.swap a b := rfl
  rw [hswap]
  by_cases hua : u = a
  · subst hua
    by_cases hvb : v = b
    · exact False.elim (hne (Or.inl ⟨rfl, hvb⟩))
    · by_cases hva : v = a
      · subst hva; simp
      · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hva hvb]
        simp only [Fin.lt_def, a, b]
        have hva' : v.val ≠ i.val := fun h => hva (Fin.ext h)
        have hvb' : v.val ≠ i.val + 1 := fun h => hvb (Fin.ext h)
        omega
  · by_cases hub : u = b
    · subst hub
      by_cases hva : v = a
      · exact False.elim (hne (Or.inr ⟨rfl, hva⟩))
      · by_cases hvb : v = b
        · subst hvb; simp
        · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hva hvb]
          simp only [Fin.lt_def, a, b]
          have hva' : v.val ≠ i.val := fun h => hva (Fin.ext h)
          have hvb' : v.val ≠ i.val + 1 := fun h => hvb (Fin.ext h)
          omega
    · rw [Equiv.swap_apply_of_ne_of_ne hua hub]
      by_cases hva : v = a
      · subst hva
        rw [Equiv.swap_apply_left]
        simp only [Fin.lt_def, a, b]
        have hua' : u.val ≠ i.val := fun h => hua (Fin.ext h)
        have hub' : u.val ≠ i.val + 1 := fun h => hub (Fin.ext h)
        omega
      · by_cases hvb : v = b
        · subst hvb
          rw [Equiv.swap_apply_right]
          simp only [Fin.lt_def, a, b]
          have hua' : u.val ≠ i.val := fun h => hua (Fin.ext h)
          have hub' : u.val ≠ i.val + 1 := fun h => hub (Fin.ext h)
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne hva hvb]

private lemma coxeterLen_simpleRefl_mul_of_gt {n : ℕ} (i : Fin (n - 1)) (w : Equiv.Perm (Fin n))
    (h : w⁻¹ ⟨i.val, by omega⟩ < w⁻¹ ⟨i.val + 1, by omega⟩) :
    coxeterLen (simpleRefl i * w) = coxeterLen w + 1 := by
  let a : Fin n := ⟨i.val, by omega⟩
  let b : Fin n := ⟨i.val + 1, by omega⟩
  let p0 : Fin n × Fin n := (w⁻¹ a, w⁻¹ b)
  let S : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1)
  let S' : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p : Fin n × Fin n =>
      p.1 < p.2 ∧ (simpleRefl i * w) p.2 < (simpleRefl i * w) p.1)
  have hp0_not : p0 ∉ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, p0, perm_apply_inv]
    intro hlt
    have hab : a < b := by simp [Fin.lt_def, a, b]
    exact lt_asymm hab hlt.2
  have hS'_eq : S' = insert p0 S := by
    ext p
    simp only [S', S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hp : p = p0
    · subst hp
      simp only [true_or, iff_true, p0, Equiv.Perm.mul_apply, perm_apply_inv]
      refine ⟨h, ?_⟩
      have hswap : simpleRefl i = Equiv.swap a b := rfl
      rw [hswap, Equiv.swap_apply_right, Equiv.swap_apply_left]
      simp [Fin.lt_def, a, b]
    · simp only [hp, false_or]
      constructor
      · intro ⟨h12, hlt⟩
        refine ⟨h12, ?_⟩
        have hne : ¬ ((w p.2 = a ∧ w p.1 = b) ∨ (w p.2 = b ∧ w p.1 = a)) := by
          rintro (⟨h2, h1⟩ | ⟨h2, h1⟩)
          · have hp1 : p.1 = w⁻¹ b := by rw [← h1, perm_inv_apply]
            have hp2 : p.2 = w⁻¹ a := by rw [← h2, perm_inv_apply]
            rw [hp1, hp2] at h12
            exact lt_asymm h h12
          · apply hp
            exact Prod.ext (by dsimp only [p0]; rw [← h1, perm_inv_apply]) (by dsimp only [p0]; rw [← h2, perm_inv_apply])
        exact (simpleRefl_apply_lt_iff i (w p.2) (w p.1) hne).mp hlt
      · intro ⟨h12, hlt⟩
        refine ⟨h12, ?_⟩
        have hne : ¬ ((w p.2 = a ∧ w p.1 = b) ∨ (w p.2 = b ∧ w p.1 = a)) := by
          rintro (⟨h2, h1⟩ | ⟨h2, h1⟩)
          · have hp1 : p.1 = w⁻¹ b := by rw [← h1, perm_inv_apply]
            have hp2 : p.2 = w⁻¹ a := by rw [← h2, perm_inv_apply]
            rw [hp1, hp2] at h12
            exact lt_asymm h h12
          · apply hp
            exact Prod.ext (by dsimp only [p0]; rw [← h1, perm_inv_apply]) (by dsimp only [p0]; rw [← h2, perm_inv_apply])
        exact (simpleRefl_apply_lt_iff i (w p.2) (w p.1) hne).mpr hlt
  change S'.card = S.card + 1
  rw [hS'_eq, Finset.card_insert_of_notMem hp0_not]

private lemma coxeterLen_simpleRefl_mul_of_lt {n : ℕ} (i : Fin (n - 1)) (w : Equiv.Perm (Fin n))
    (h : w⁻¹ ⟨i.val + 1, by omega⟩ < w⁻¹ ⟨i.val, by omega⟩) :
    coxeterLen (simpleRefl i * w) + 1 = coxeterLen w := by
  have hgt : (simpleRefl i * w)⁻¹ ⟨i.val, by omega⟩ <
      (simpleRefl i * w)⁻¹ ⟨i.val + 1, by omega⟩ := by
    rw [mul_inv_rev, simpleRefl_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    let a : Fin n := ⟨i.val, by omega⟩
    let b : Fin n := ⟨i.val + 1, by omega⟩
    have hswap : simpleRefl i = Equiv.swap a b := rfl
    change w⁻¹ (simpleRefl i a) < w⁻¹ (simpleRefl i b)
    rw [hswap, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact h
  have heq := coxeterLen_simpleRefl_mul_of_gt i (simpleRefl i * w) hgt
  rw [simpleRefl_mul_cancel_left] at heq
  exact heq.symm

private lemma coxeterLen_simpleRefl_mul_lt_iff {n : ℕ} (i : Fin (n - 1)) (w : Equiv.Perm (Fin n)) :
    coxeterLen (simpleRefl i * w) < coxeterLen w ↔
      w⁻¹ ⟨i.val + 1, by omega⟩ < w⁻¹ ⟨i.val, by omega⟩ := by
  let a : Fin n := ⟨i.val, by omega⟩
  let b : Fin n := ⟨i.val + 1, by omega⟩
  have hne : w⁻¹ a ≠ w⁻¹ b := by
    intro heq
    have hab : a = b := w⁻¹.injective heq
    have : a.val = b.val := congrArg Fin.val hab
    simp only [a, b] at this
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have heq := coxeterLen_simpleRefl_mul_of_gt i w hlt
    constructor
    · intro h; omega
    · intro h; exact False.elim (lt_asymm hlt h)
  · have heq := coxeterLen_simpleRefl_mul_of_lt i w hgt
    constructor
    · intro _; exact hgt
    · intro _; omega

private lemma coxeterLen_simpleRefl_mul_ne {n : ℕ} (i : Fin (n - 1)) (w : Equiv.Perm (Fin n)) :
    coxeterLen (simpleRefl i * w) ≠ coxeterLen w := by
  by_cases h : w⁻¹ ⟨i.val + 1, by omega⟩ < w⁻¹ ⟨i.val, by omega⟩
  · have := coxeterLen_simpleRefl_mul_of_lt i w h; omega
  · have hne : w⁻¹ ⟨i.val, by omega⟩ ≠ w⁻¹ ⟨i.val + 1, by omega⟩ := by
      intro heq
      have := congrArg Fin.val (w⁻¹.injective heq)
      simp only at this
      omega
    have hgt : w⁻¹ ⟨i.val, by omega⟩ < w⁻¹ ⟨i.val + 1, by omega⟩ :=
      lt_of_le_of_ne (not_lt.mp h) hne
    have := coxeterLen_simpleRefl_mul_of_gt i w hgt; omega

private lemma coxeterLen_inv {n : ℕ} (w : Equiv.Perm (Fin n)) :
    coxeterLen w⁻¹ = coxeterLen w := by
  unfold coxeterLen
  apply Finset.card_bij (fun p _ => (w⁻¹ p.2, w⁻¹ p.1))
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨hp.2, ?_⟩
    rw [perm_apply_inv, perm_apply_inv]
    exact hp.1
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (w⁻¹.injective h.2) (w⁻¹.injective h.1)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(w q.2, w q.1), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, perm_inv_apply]
      exact ⟨hq.2, hq.1⟩
    · simp only [perm_inv_apply]

private lemma coxeterLen_mul_simpleRefl_lt_iff {n : ℕ} (j : Fin (n - 1)) (w : Equiv.Perm (Fin n)) :
    coxeterLen (w * simpleRefl j) < coxeterLen w ↔
      w ⟨j.val + 1, by omega⟩ < w ⟨j.val, by omega⟩ := by
  have heq : (w * simpleRefl j)⁻¹ = simpleRefl j * w⁻¹ := by
    rw [mul_inv_rev, simpleRefl_inv]
  rw [← coxeterLen_inv (w * simpleRefl j), ← coxeterLen_inv w, heq,
    coxeterLen_simpleRefl_mul_lt_iff]
  simp

private lemma coxeterLen_mul_simpleRefl_ne {n : ℕ} (j : Fin (n - 1)) (w : Equiv.Perm (Fin n)) :
    coxeterLen (w * simpleRefl j) ≠ coxeterLen w := by
  have heq : (w * simpleRefl j)⁻¹ = simpleRefl j * w⁻¹ := by
    rw [mul_inv_rev, simpleRefl_inv]
  rw [← coxeterLen_inv (w * simpleRefl j), ← coxeterLen_inv w, heq]
  exact coxeterLen_simpleRefl_mul_ne j w⁻¹

private lemma coxeterLen_one {n : ℕ} : coxeterLen (1 : Equiv.Perm (Fin n)) = 0 := by
  unfold coxeterLen
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ ⟨h1, h2⟩
  exact lt_asymm h1 h2

private lemma coxeterLen_simpleRefl {n : ℕ} (i : Fin (n - 1)) :
    coxeterLen (simpleRefl i) = 1 := by
  have hgt : (1 : Equiv.Perm (Fin n))⁻¹ ⟨i.val, by omega⟩ <
      (1 : Equiv.Perm (Fin n))⁻¹ ⟨i.val + 1, by omega⟩ := by
    simp [Fin.lt_def]
  have heq := coxeterLen_simpleRefl_mul_of_gt i 1 hgt
  rw [mul_one, coxeterLen_one] at heq
  exact heq

private lemma firstLeftDescent_lt {n : ℕ} {x : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (h : firstLeftDescent x = some i) :
    coxeterLen (simpleRefl i * x) < coxeterLen x := by
  unfold firstLeftDescent at h
  have hmem := List.find?_some h
  exact of_decide_eq_true hmem

private lemma firstLeftDescent_one {n : ℕ} :
    firstLeftDescent (1 : Equiv.Perm (Fin n)) = none := by
  unfold firstLeftDescent
  rw [List.find?_eq_none]
  intro i _
  simp [coxeterLen_one]

private lemma strictMono_perm_eq_one {n : ℕ} (w : Equiv.Perm (Fin n)) (h : StrictMono w) :
    w = 1 := by
  have hge : ∀ (k : ℕ) (hk : k < n), k ≤ (w ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; omega
    | succ k ih =>
      intro hk
      have h1 : k ≤ (w ⟨k, by omega⟩).val := ih (by omega)
      have h2 : (w ⟨k, by omega⟩).val < (w ⟨k + 1, hk⟩).val :=
        h (show (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩ by simp [Fin.lt_def])
      omega
  have hinv : StrictMono (w⁻¹ : Equiv.Perm (Fin n)) := by
    intro u v huv
    by_contra hle
    have h1 : w⁻¹ v ≤ w⁻¹ u := not_lt.mp hle
    have h2 : v ≤ u := by
      have := h.monotone h1
      simpa only [perm_apply_inv] using this
    exact not_le_of_gt huv h2
  have hge_inv : ∀ (k : ℕ) (hk : k < n), k ≤ (w⁻¹ ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; omega
    | succ k ih =>
      intro hk
      have h1 : k ≤ (w⁻¹ ⟨k, by omega⟩).val := ih (by omega)
      have h2 : (w⁻¹ ⟨k, by omega⟩).val < (w⁻¹ ⟨k + 1, hk⟩).val :=
        hinv (show (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩ by simp [Fin.lt_def])
      omega
  ext x
  have h1 : x.val ≤ (w x).val := hge x.val x.isLt
  have h2 : (w x).val ≤ (w⁻¹ (w x)).val := hge_inv (w x).val (w x).isLt
  rw [perm_inv_apply] at h2
  simp only [Equiv.Perm.one_apply]
  omega

private lemma firstLeftDescent_eq_none_iff {n : ℕ} (w : Equiv.Perm (Fin n)) :
    firstLeftDescent w = none ↔ w = 1 := by
  constructor
  · intro hnone
    unfold firstLeftDescent at hnone
    rw [List.find?_eq_none] at hnone
    have hstep : ∀ (k : ℕ) (hk : k + 1 < n),
        w⁻¹ ⟨k, by omega⟩ < w⁻¹ ⟨k + 1, hk⟩ := by
      intro k hk
      let i : Fin (n - 1) := ⟨k, by omega⟩
      have hmem : i ∈ List.finRange (n - 1) := List.mem_finRange i
      have hnot := hnone i hmem
      simp only [decide_eq_true_eq] at hnot
      rw [coxeterLen_simpleRefl_mul_lt_iff] at hnot
      have hne : w⁻¹ ⟨k, by omega⟩ ≠ w⁻¹ ⟨k + 1, hk⟩ := by
        intro heq
        have := congrArg Fin.val (w⁻¹.injective heq)
        simp only at this
        omega
      exact lt_of_le_of_ne (not_lt.mp hnot) hne
    have hmono : StrictMono (w⁻¹ : Equiv.Perm (Fin n)) := by
      intro u v huv
      have haux : ∀ d : ℕ, ∀ hu : u.val + d + 1 < n,
          w⁻¹ u < w⁻¹ ⟨u.val + d + 1, hu⟩ := by
        intro d
        induction d with
        | zero =>
          intro hu
          exact hstep u.val hu
        | succ d ih =>
          intro hu
          exact lt_trans (ih (by omega)) (hstep (u.val + d + 1) hu)
      have hv : v = ⟨u.val + (v.val - u.val - 1) + 1, by omega⟩ := by
        ext; simp; omega
      rw [hv]
      exact haux (v.val - u.val - 1) (by omega)
    have hinv_one : w⁻¹ = 1 := strictMono_perm_eq_one w⁻¹ hmono
    exact inv_eq_one.mp hinv_one
  · intro hw
    subst hw
    exact firstLeftDescent_one

private lemma coxeterLen_eq_zero_iff {n : ℕ} (w : Equiv.Perm (Fin n)) :
    coxeterLen w = 0 ↔ w = 1 := by
  constructor
  · intro h0
    rw [← firstLeftDescent_eq_none_iff]
    unfold firstLeftDescent
    rw [List.find?_eq_none]
    intro i _
    simp [h0]
  · intro hw
    subst hw
    exact coxeterLen_one

private lemma simpleRefl_injective {n : ℕ} {i j : Fin (n - 1)}
    (h : simpleRefl i = simpleRefl j) : i = j := by
  by_contra hne
  have hval : i.val ≠ j.val := fun hv => hne (Fin.ext hv)
  wlog hij : i.val < j.val generalizing i j
  · exact this h.symm (Ne.symm hne) (Ne.symm hval) (by omega)
  have happ := congrArg (fun p => p ⟨i.val, by omega⟩) h
  have hL : simpleRefl i ⟨i.val, by omega⟩ = ⟨i.val + 1, by omega⟩ := by
    simp [simpleRefl, Equiv.swap_apply_left]
  have hR : simpleRefl j ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ := by
    unfold simpleRefl
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h1; have := congrArg Fin.val h1; simp only at this; omega
    · intro h2; have := congrArg Fin.val h2; simp only at this; omega
  rw [hL, hR] at happ
  have := congrArg Fin.val happ
  simp only at this
  omega

private lemma firstLeftDescent_simpleRefl {n : ℕ} (i : Fin (n - 1)) :
    firstLeftDescent (simpleRefl i) = some i := by
  unfold firstLeftDescent
  rw [List.find?_eq_some_iff_append]
  refine ⟨?_, ?_⟩
  · simp [simpleRefl_mul_self, coxeterLen_one, coxeterLen_simpleRefl]
  · refine ⟨(List.finRange (n - 1)).take i.val, (List.finRange (n - 1)).drop (i.val + 1), ?_, ?_⟩
    · have hget : (List.finRange (n - 1))[i.val]'(by simp) = i := by simp
      have hsplit := List.take_append_drop i.val (List.finRange (n - 1))
      have hdrop : (List.finRange (n - 1)).drop i.val =
          i :: (List.finRange (n - 1)).drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons (by simp), hget]
      rw [hdrop] at hsplit
      exact hsplit.symm
    · intro j hj
      have hjlt : j.val < i.val := by
        rw [List.mem_take_iff_getElem] at hj
        obtain ⟨k, hk, hget⟩ := hj
        simp only [List.getElem_finRange] at hget
        have hval : j.val = k := by
          have := congrArg Fin.val hget
          simpa using this.symm
        omega
      simp only [coxeterLen_simpleRefl, Nat.lt_one_iff, coxeterLen_eq_zero_iff,
        Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
      intro hmul
      have heq : simpleRefl j = simpleRefl i := by
        have := congrArg (fun p => p * simpleRefl i) hmul
        simpa [mul_assoc, simpleRefl_mul_self] using this
      have := simpleRefl_injective heq
      omega

/-! ### Left and right Hecke generator actions & Humphreys commutation -/

private noncomputable def heckeRightGen {n : ℕ} (j : Fin (n - 1))
    (a : Equiv.Perm (Fin n) → Polynomial ℤ) : Equiv.Perm (Fin n) → Polynomial ℤ :=
  fun w =>
    let ws := w * simpleRefl j
    if coxeterLen ws < coxeterLen w then
      a ws + (Polynomial.X - 1) * a w
    else
      Polynomial.X * a ws

private lemma heckeLeftGen_add {n : ℕ} (i : Fin (n - 1))
    (a b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeLeftGen i (fun w => a w + b w) =
      fun w => heckeLeftGen i a w + heckeLeftGen i b w := by
  funext w
  unfold heckeLeftGen
  dsimp only
  split_ifs <;> ring

private lemma heckeLeftGen_smul {n : ℕ} (i : Fin (n - 1)) (c : Polynomial ℤ)
    (a : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeLeftGen i (fun w => c * a w) = fun w => c * heckeLeftGen i a w := by
  funext w
  unfold heckeLeftGen
  dsimp only
  split_ifs <;> ring

private lemma heckeLeftGen_zero {n : ℕ} (i : Fin (n - 1)) :
    heckeLeftGen i (fun _ : Equiv.Perm (Fin n) => (0 : Polynomial ℤ)) = fun _ => 0 := by
  funext w
  unfold heckeLeftGen
  dsimp only
  split_ifs <;> simp

private lemma heckeRightGen_add {n : ℕ} (j : Fin (n - 1))
    (a b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeRightGen j (fun w => a w + b w) =
      fun w => heckeRightGen j a w + heckeRightGen j b w := by
  funext w
  unfold heckeRightGen
  dsimp only
  split_ifs <;> ring

private lemma heckeRightGen_smul {n : ℕ} (j : Fin (n - 1)) (c : Polynomial ℤ)
    (a : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeRightGen j (fun w => c * a w) = fun w => c * heckeRightGen j a w := by
  funext w
  unfold heckeRightGen
  dsimp only
  split_ifs <;> ring

private lemma heckeRightGen_zero {n : ℕ} (j : Fin (n - 1)) :
    heckeRightGen j (fun _ : Equiv.Perm (Fin n) => (0 : Polynomial ℤ)) = fun _ => 0 := by
  funext w
  unfold heckeRightGen
  dsimp only
  split_ifs <;> simp

private lemma heckeLeftGen_comm_heckeRightGen {n : ℕ} (i j : Fin (n - 1))
    (a : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeLeftGen i (heckeRightGen j a) = heckeRightGen j (heckeLeftGen i a) := by
  funext w
  let s : Equiv.Perm (Fin n) := simpleRefl i
  let t : Equiv.Perm (Fin n) := simpleRefl j
  let ai : Fin n := ⟨i.val, by omega⟩
  let bi : Fin n := ⟨i.val + 1, by omega⟩
  let aj : Fin n := ⟨j.val, by omega⟩
  let bj : Fin n := ⟨j.val + 1, by omega⟩
  have hsw_t : (s * w) * t = s * (w * t) := mul_assoc s w t
  by_cases hcomm : s * w = w * t
  · have hswt : s * w * t = w := by
      rw [hcomm, mul_assoc, simpleRefl_mul_self, mul_one]
    have hlen_eq : coxeterLen (s * w) = coxeterLen (w * t) := congrArg coxeterLen hcomm
    have hne : coxeterLen (s * w) ≠ coxeterLen w := coxeterLen_simpleRefl_mul_ne i w
    unfold heckeLeftGen heckeRightGen
    change
      (if coxeterLen (s * w) < coxeterLen w then
        (if coxeterLen (s * w * t) < coxeterLen (s * w) then
          a (s * w * t) + (Polynomial.X - 1) * a (s * w)
        else Polynomial.X * a (s * w * t)) +
        (Polynomial.X - 1) *
          (if coxeterLen (w * t) < coxeterLen w then
            a (w * t) + (Polynomial.X - 1) * a w
          else Polynomial.X * a (w * t))
      else
        Polynomial.X *
          (if coxeterLen (s * w * t) < coxeterLen (s * w) then
            a (s * w * t) + (Polynomial.X - 1) * a (s * w)
          else Polynomial.X * a (s * w * t))) =
      (if coxeterLen (w * t) < coxeterLen w then
        (if coxeterLen (s * (w * t)) < coxeterLen (w * t) then
          a (s * (w * t)) + (Polynomial.X - 1) * a (w * t)
        else Polynomial.X * a (s * (w * t))) +
        (Polynomial.X - 1) *
          (if coxeterLen (s * w) < coxeterLen w then
            a (s * w) + (Polynomial.X - 1) * a w
          else Polynomial.X * a (s * w))
      else
        Polynomial.X *
          (if coxeterLen (s * (w * t)) < coxeterLen (w * t) then
            a (s * (w * t)) + (Polynomial.X - 1) * a (w * t)
          else Polynomial.X * a (s * (w * t))))
    rw [← hsw_t, hswt, hlen_eq]
    by_cases hlt : coxeterLen (w * t) < coxeterLen w
    · have hnot : ¬ (coxeterLen w < coxeterLen (w * t)) := by omega
      simp only [hlt, hnot, ↓reduceIte, hcomm]
    · have hgt : coxeterLen w < coxeterLen (w * t) := by
        rw [← hlen_eq]; omega
      simp only [hlt, hgt, ↓reduceIte, hcomm]
  · have hpair_r : ¬ ((w bj = ai ∧ w aj = bi) ∨ (w bj = bi ∧ w aj = ai)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · apply hcomm
        ext x
        simp only [Equiv.Perm.mul_apply]
        by_cases hxa : x = aj
        · subst hxa; rw [h2]; simp [s, t, simpleRefl, ai, bi, aj, bj, h1]
        · by_cases hxb : x = bj
          · subst hxb; rw [h1]; simp [s, t, simpleRefl, ai, bi, aj, bj, h2]
          · have ht : t x = x := Equiv.swap_apply_of_ne_of_ne hxa hxb
            have hwa : w x ≠ ai := fun heq => hxb (w.injective (heq.trans h1.symm))
            have hwb : w x ≠ bi := fun heq => hxa (w.injective (heq.trans h2.symm))
            have hs : s (w x) = w x := Equiv.swap_apply_of_ne_of_ne hwa hwb
            rw [ht, hs]
      · apply hcomm
        ext x
        simp only [Equiv.Perm.mul_apply]
        by_cases hxa : x = aj
        · subst hxa; rw [h2]; simp [s, t, simpleRefl, ai, bi, aj, bj, h1]
        · by_cases hxb : x = bj
          · subst hxb; rw [h1]; simp [s, t, simpleRefl, ai, bi, aj, bj, h2]
          · have ht : t x = x := Equiv.swap_apply_of_ne_of_ne hxa hxb
            have hwa : w x ≠ ai := fun heq => hxa (w.injective (heq.trans h2.symm))
            have hwb : w x ≠ bi := fun heq => hxb (w.injective (heq.trans h1.symm))
            have hs : s (w x) = w x := Equiv.swap_apply_of_ne_of_ne hwa hwb
            rw [ht, hs]
    have hpair_l : ¬ ((w⁻¹ bi = aj ∧ w⁻¹ ai = bj) ∨ (w⁻¹ bi = bj ∧ w⁻¹ ai = aj)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hpair_r (Or.inl ⟨by rw [← h2, perm_apply_inv], by rw [← h1, perm_apply_inv]⟩)
      · exact hpair_r (Or.inr ⟨by rw [← h1, perm_apply_inv], by rw [← h2, perm_apply_inv]⟩)
    have hP3 : coxeterLen (s * w * t) < coxeterLen (s * w) ↔
        coxeterLen (w * t) < coxeterLen w := by
      rw [coxeterLen_mul_simpleRefl_lt_iff, coxeterLen_mul_simpleRefl_lt_iff]
      exact simpleRefl_apply_lt_iff i (w bj) (w aj) hpair_r
    have hP4 : coxeterLen (s * (w * t)) < coxeterLen (w * t) ↔
        coxeterLen (s * w) < coxeterLen w := by
      rw [coxeterLen_simpleRefl_mul_lt_iff, coxeterLen_simpleRefl_mul_lt_iff]
      simp only [mul_inv_rev, Equiv.Perm.mul_apply]
      have ht_inv : t⁻¹ = simpleRefl j := simpleRefl_inv j
      rw [ht_inv]
      exact simpleRefl_apply_lt_iff j (w⁻¹ bi) (w⁻¹ ai) hpair_l
    unfold heckeLeftGen heckeRightGen
    change
      (if coxeterLen (s * w) < coxeterLen w then
        (if coxeterLen (s * w * t) < coxeterLen (s * w) then
          a (s * w * t) + (Polynomial.X - 1) * a (s * w)
        else Polynomial.X * a (s * w * t)) +
        (Polynomial.X - 1) *
          (if coxeterLen (w * t) < coxeterLen w then
            a (w * t) + (Polynomial.X - 1) * a w
          else Polynomial.X * a (w * t))
      else
        Polynomial.X *
          (if coxeterLen (s * w * t) < coxeterLen (s * w) then
            a (s * w * t) + (Polynomial.X - 1) * a (s * w)
          else Polynomial.X * a (s * w * t))) =
      (if coxeterLen (w * t) < coxeterLen w then
        (if coxeterLen (s * (w * t)) < coxeterLen (w * t) then
          a (s * (w * t)) + (Polynomial.X - 1) * a (w * t)
        else Polynomial.X * a (s * (w * t))) +
        (Polynomial.X - 1) *
          (if coxeterLen (s * w) < coxeterLen w then
            a (s * w) + (Polynomial.X - 1) * a w
          else Polynomial.X * a (s * w))
      else
        Polynomial.X *
          (if coxeterLen (s * (w * t)) < coxeterLen (w * t) then
            a (s * (w * t)) + (Polynomial.X - 1) * a (w * t)
          else Polynomial.X * a (s * (w * t))))
    simp only [hP4]
    simp only [hP3, ← hsw_t]
    by_cases h1 : coxeterLen (s * w) < coxeterLen w <;>
      by_cases h2 : coxeterLen (w * t) < coxeterLen w <;>
      simp only [h1, h2, ↓reduceIte] <;> ring

/-! ### Action of `heckeLeftGen` and `heckeRightGen` on basis elements -/

private lemma heckeLeftGen_heckeBasis_of_gt {n : ℕ} (i : Fin (n - 1)) (w : Equiv.Perm (Fin n))
    (h : ¬ coxeterLen (simpleRefl i * w) < coxeterLen w) :
    heckeLeftGen i (heckeBasis w) = heckeBasis (simpleRefl i * w) := by
  funext z
  unfold heckeLeftGen heckeBasis
  dsimp only
  by_cases hzs : z = simpleRefl i * w
  · subst hzs
    rw [simpleRefl_mul_cancel_left]
    have hlt : coxeterLen w < coxeterLen (simpleRefl i * w) := by
      have hne := coxeterLen_simpleRefl_mul_ne i w
      omega
    have hne_w : simpleRefl i * w ≠ w := by
      intro heq
      exact coxeterLen_simpleRefl_mul_ne i w (congrArg coxeterLen heq)
    simp [hlt, hne_w]
  · by_cases hzw : z = w
    · subst hzw
      simp [h, simpleRefl_ne_one]
    · have hne1 : simpleRefl i * z ≠ w := by
        intro heq
        apply hzs
        rw [← heq, simpleRefl_mul_cancel_left]
      simp only [hne1, hzw, hzs, ↓reduceIte, mul_zero, add_zero, ite_self]

private lemma heckeLeftGen_heckeBasis_of_lt {n : ℕ} (i : Fin (n - 1)) (w : Equiv.Perm (Fin n))
    (h : coxeterLen (simpleRefl i * w) < coxeterLen w) :
    heckeLeftGen i (heckeBasis w) =
      fun z => (Polynomial.X - 1) * heckeBasis w z +
        Polynomial.X * heckeBasis (simpleRefl i * w) z := by
  funext z
  unfold heckeLeftGen heckeBasis
  dsimp only
  by_cases hzs : z = simpleRefl i * w
  · subst hzs
    rw [simpleRefl_mul_cancel_left]
    have hnot : ¬ coxeterLen w < coxeterLen (simpleRefl i * w) := by omega
    have hne_w : simpleRefl i * w ≠ w := by
      intro heq
      exact coxeterLen_simpleRefl_mul_ne i w (congrArg coxeterLen heq)
    simp [hnot, hne_w]
  · by_cases hzw : z = w
    · subst hzw
      simp [h, simpleRefl_ne_one, hzs]
    · have hne1 : simpleRefl i * z ≠ w := by
        intro heq
        apply hzs
        rw [← heq, simpleRefl_mul_cancel_left]
      simp only [hne1, hzw, hzs, ↓reduceIte, mul_zero, add_zero, ite_self]

private lemma heckeRightGen_heckeBasis_of_gt {n : ℕ} (j : Fin (n - 1)) (w : Equiv.Perm (Fin n))
    (h : ¬ coxeterLen (w * simpleRefl j) < coxeterLen w) :
    heckeRightGen j (heckeBasis w) = heckeBasis (w * simpleRefl j) := by
  funext z
  unfold heckeRightGen heckeBasis
  dsimp only
  by_cases hzs : z = w * simpleRefl j
  · subst hzs
    rw [simpleRefl_mul_cancel_right]
    have hlt : coxeterLen w < coxeterLen (w * simpleRefl j) := by
      have hne := coxeterLen_mul_simpleRefl_ne j w
      omega
    have hne_w : w * simpleRefl j ≠ w := by
      intro heq
      exact coxeterLen_mul_simpleRefl_ne j w (congrArg coxeterLen heq)
    simp [hlt, hne_w]
  · by_cases hzw : z = w
    · subst hzw
      simp [h, simpleRefl_ne_one]
    · have hne1 : z * simpleRefl j ≠ w := by
        intro heq
        apply hzs
        rw [← heq, simpleRefl_mul_cancel_right]
      simp only [hne1, hzw, hzs, ↓reduceIte, mul_zero, add_zero, ite_self]

/-! ### Recursive right action and associativity via Humphreys commutation -/

private noncomputable def heckeRightAction {n : ℕ} (y : Equiv.Perm (Fin n))
    (a : Equiv.Perm (Fin n) → Polynomial ℤ) : Equiv.Perm (Fin n) → Polynomial ℤ :=
  match _h : firstLeftDescent y⁻¹ with
  | none => a
  | some j => heckeRightGen j (heckeRightAction (y * simpleRefl j) a)
termination_by coxeterLen y
decreasing_by
  have hlt : coxeterLen (simpleRefl j * y⁻¹) < coxeterLen y⁻¹ := firstLeftDescent_lt _h
  rw [coxeterLen_inv] at hlt
  have heq : (y * simpleRefl j)⁻¹ = simpleRefl j * y⁻¹ := by
    rw [mul_inv_rev, simpleRefl_inv]
  rw [← coxeterLen_inv (y * simpleRefl j), heq]
  exact hlt

private lemma heckeRightAction_lt {n : ℕ} {y : Equiv.Perm (Fin n)} {j : Fin (n - 1)}
    (h : firstLeftDescent y⁻¹ = some j) :
    coxeterLen (y * simpleRefl j) < coxeterLen y := by
  have h1 : coxeterLen (simpleRefl j * y⁻¹) < coxeterLen y⁻¹ := firstLeftDescent_lt h
  rw [coxeterLen_inv] at h1
  have heq : (y * simpleRefl j)⁻¹ = simpleRefl j * y⁻¹ := by
    rw [mul_inv_rev, simpleRefl_inv]
  rw [← coxeterLen_inv (y * simpleRefl j), heq]
  exact h1

private lemma heckeLeftAction_one {n : ℕ} (b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeLeftAction (1 : Equiv.Perm (Fin n)) b = b := by
  rw [heckeLeftAction, firstLeftDescent_one]

private lemma heckeLeftAction_simpleRefl {n : ℕ} (i : Fin (n - 1))
    (b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeLeftAction (simpleRefl i) b = heckeLeftGen i b := by
  rw [heckeLeftAction, firstLeftDescent_simpleRefl]
  dsimp only
  rw [simpleRefl_mul_self, heckeLeftAction_one]

private lemma heckeLeftAction_add {n : ℕ} (x : Equiv.Perm (Fin n))
    (a b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeLeftAction x (fun w => a w + b w) =
      fun w => heckeLeftAction x a w + heckeLeftAction x b w := by
  match h : firstLeftDescent x with
  | none =>
    rw [heckeLeftAction, h, heckeLeftAction, h, heckeLeftAction, h]
  | some i =>
    have _hlt : coxeterLen (simpleRefl i * x) < coxeterLen x := firstLeftDescent_lt h
    rw [heckeLeftAction, h, heckeLeftAction, h, heckeLeftAction, h]
    dsimp only
    rw [heckeLeftAction_add (simpleRefl i * x) a b, heckeLeftGen_add]
termination_by coxeterLen x

private lemma heckeLeftAction_smul {n : ℕ} (x : Equiv.Perm (Fin n)) (c : Polynomial ℤ)
    (a : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeLeftAction x (fun w => c * a w) = fun w => c * heckeLeftAction x a w := by
  match h : firstLeftDescent x with
  | none =>
    rw [heckeLeftAction, h, heckeLeftAction, h]
  | some i =>
    have _hlt : coxeterLen (simpleRefl i * x) < coxeterLen x := firstLeftDescent_lt h
    rw [heckeLeftAction, h, heckeLeftAction, h]
    dsimp only
    rw [heckeLeftAction_smul (simpleRefl i * x) c a, heckeLeftGen_smul]
termination_by coxeterLen x

private lemma heckeLeftAction_zero {n : ℕ} (x : Equiv.Perm (Fin n)) :
    heckeLeftAction x (fun _ : Equiv.Perm (Fin n) => (0 : Polynomial ℤ)) = fun _ => 0 := by
  match h : firstLeftDescent x with
  | none =>
    rw [heckeLeftAction, h]
  | some i =>
    have _hlt : coxeterLen (simpleRefl i * x) < coxeterLen x := firstLeftDescent_lt h
    rw [heckeLeftAction, h]
    dsimp only
    rw [heckeLeftAction_zero (simpleRefl i * x), heckeLeftGen_zero]
termination_by coxeterLen x

private lemma heckeRightAction_add {n : ℕ} (y : Equiv.Perm (Fin n))
    (a b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeRightAction y (fun w => a w + b w) =
      fun w => heckeRightAction y a w + heckeRightAction y b w := by
  match h : firstLeftDescent y⁻¹ with
  | none =>
    rw [heckeRightAction, h, heckeRightAction, h, heckeRightAction, h]
  | some j =>
    have _hlt : coxeterLen (y * simpleRefl j) < coxeterLen y := heckeRightAction_lt h
    rw [heckeRightAction, h, heckeRightAction, h, heckeRightAction, h]
    dsimp only
    rw [heckeRightAction_add (y * simpleRefl j) a b, heckeRightGen_add]
termination_by coxeterLen y

private lemma heckeRightAction_smul {n : ℕ} (y : Equiv.Perm (Fin n)) (c : Polynomial ℤ)
    (a : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeRightAction y (fun w => c * a w) = fun w => c * heckeRightAction y a w := by
  match h : firstLeftDescent y⁻¹ with
  | none =>
    rw [heckeRightAction, h, heckeRightAction, h]
  | some j =>
    have _hlt : coxeterLen (y * simpleRefl j) < coxeterLen y := heckeRightAction_lt h
    rw [heckeRightAction, h, heckeRightAction, h]
    dsimp only
    rw [heckeRightAction_smul (y * simpleRefl j) c a, heckeRightGen_smul]
termination_by coxeterLen y

private lemma heckeRightAction_zero {n : ℕ} (y : Equiv.Perm (Fin n)) :
    heckeRightAction y (fun _ : Equiv.Perm (Fin n) => (0 : Polynomial ℤ)) = fun _ => 0 := by
  match h : firstLeftDescent y⁻¹ with
  | none =>
    rw [heckeRightAction, h]
  | some j =>
    have _hlt : coxeterLen (y * simpleRefl j) < coxeterLen y := heckeRightAction_lt h
    rw [heckeRightAction, h]
    dsimp only
    rw [heckeRightAction_zero (y * simpleRefl j), heckeRightGen_zero]
termination_by coxeterLen y

private lemma heckeLeftAction_sum {n : ℕ} {ι : Type*} (s : Finset ι) (x : Equiv.Perm (Fin n))
    (f : ι → Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeLeftAction x (fun w => ∑ k ∈ s, f k w) =
      fun w => ∑ k ∈ s, heckeLeftAction x (f k) w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [heckeLeftAction_zero]
  | @insert k s hk ih =>
    have hfun : (fun w => ∑ m ∈ insert k s, f m w) =
        fun w => f k w + ∑ m ∈ s, f m w := by
      funext w
      exact Finset.sum_insert hk
    rw [hfun, heckeLeftAction_add, ih]
    funext w
    rw [Finset.sum_insert hk]

private lemma heckeRightAction_sum {n : ℕ} {ι : Type*} (s : Finset ι) (y : Equiv.Perm (Fin n))
    (f : ι → Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeRightAction y (fun w => ∑ k ∈ s, f k w) =
      fun w => ∑ k ∈ s, heckeRightAction y (f k) w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [heckeRightAction_zero]
  | @insert k s hk ih =>
    have hfun : (fun w => ∑ m ∈ insert k s, f m w) =
        fun w => f k w + ∑ m ∈ s, f m w := by
      funext w
      exact Finset.sum_insert hk
    rw [hfun, heckeRightAction_add, ih]
    funext w
    rw [Finset.sum_insert hk]

private lemma heckeLeftAction_comm_rightGen {n : ℕ} (x : Equiv.Perm (Fin n)) (j : Fin (n - 1))
    (a : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeLeftAction x (heckeRightGen j a) = heckeRightGen j (heckeLeftAction x a) := by
  match h : firstLeftDescent x with
  | none =>
    rw [heckeLeftAction, h, heckeLeftAction, h]
  | some i =>
    have _hlt : coxeterLen (simpleRefl i * x) < coxeterLen x := firstLeftDescent_lt h
    rw [heckeLeftAction, h, heckeLeftAction, h]
    dsimp only
    rw [heckeLeftAction_comm_rightGen (simpleRefl i * x) j a, heckeLeftGen_comm_heckeRightGen]
termination_by coxeterLen x

private lemma heckeLeftAction_comm_rightAction {n : ℕ} (x y : Equiv.Perm (Fin n))
    (a : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeLeftAction x (heckeRightAction y a) = heckeRightAction y (heckeLeftAction x a) := by
  match h : firstLeftDescent y⁻¹ with
  | none =>
    rw [heckeRightAction, h, heckeRightAction, h]
  | some j =>
    have _hlt : coxeterLen (y * simpleRefl j) < coxeterLen y := heckeRightAction_lt h
    rw [heckeRightAction, h, heckeRightAction, h]
    dsimp only
    rw [heckeLeftAction_comm_rightGen, heckeLeftAction_comm_rightAction x (y * simpleRefl j) a]
termination_by coxeterLen y

private lemma heckeLeftAction_basis_one {n : ℕ} (x : Equiv.Perm (Fin n)) :
    heckeLeftAction x (heckeBasis 1) = heckeBasis x := by
  match h : firstLeftDescent x with
  | none =>
    have hx : x = 1 := (firstLeftDescent_eq_none_iff x).mp h
    rw [heckeLeftAction, h, hx]
  | some i =>
    have hlt : coxeterLen (simpleRefl i * x) < coxeterLen x := firstLeftDescent_lt h
    rw [heckeLeftAction, h]
    dsimp only
    rw [heckeLeftAction_basis_one (simpleRefl i * x)]
    have hgt : ¬ coxeterLen (simpleRefl i * (simpleRefl i * x)) <
        coxeterLen (simpleRefl i * x) := by
      rw [simpleRefl_mul_cancel_left]
      omega
    rw [heckeLeftGen_heckeBasis_of_gt i (simpleRefl i * x) hgt, simpleRefl_mul_cancel_left]
termination_by coxeterLen x

private lemma heckeRightAction_basis_one {n : ℕ} (y : Equiv.Perm (Fin n)) :
    heckeRightAction y (heckeBasis 1) = heckeBasis y := by
  match h : firstLeftDescent y⁻¹ with
  | none =>
    have hyinv : y⁻¹ = 1 := (firstLeftDescent_eq_none_iff y⁻¹).mp h
    have hy : y = 1 := inv_eq_one.mp hyinv
    rw [heckeRightAction, h, hy]
  | some j =>
    have hlt : coxeterLen (y * simpleRefl j) < coxeterLen y := heckeRightAction_lt h
    rw [heckeRightAction, h]
    dsimp only
    rw [heckeRightAction_basis_one (y * simpleRefl j)]
    have hgt : ¬ coxeterLen (y * simpleRefl j * simpleRefl j) <
        coxeterLen (y * simpleRefl j) := by
      rw [simpleRefl_mul_cancel_right]
      omega
    rw [heckeRightGen_heckeBasis_of_gt j (y * simpleRefl j) hgt, simpleRefl_mul_cancel_right]
termination_by coxeterLen y

private lemma heckeLeftAction_heckeBasis_eq_rightAction {n : ℕ} (x y : Equiv.Perm (Fin n)) :
    heckeLeftAction x (heckeBasis y) = heckeRightAction y (heckeBasis x) := by
  calc
    heckeLeftAction x (heckeBasis y)
      = heckeLeftAction x (heckeRightAction y (heckeBasis 1)) := by
          rw [heckeRightAction_basis_one]
    _ = heckeRightAction y (heckeLeftAction x (heckeBasis 1)) :=
          heckeLeftAction_comm_rightAction x y (heckeBasis 1)
    _ = heckeRightAction y (heckeBasis x) := by
          rw [heckeLeftAction_basis_one]

private lemma hecke_expand_basis {n : ℕ} (a : Equiv.Perm (Fin n) → Polynomial ℤ) :
    a = fun w => ∑ x : Equiv.Perm (Fin n), a x * heckeBasis x w := by
  funext w
  rw [Finset.sum_eq_single w]
  · simp [heckeBasis]
  · intro x _ hne
    have hne' : w ≠ x := Ne.symm hne
    simp [heckeBasis, hne']
  · intro h
    exact False.elim (h (Finset.mem_univ w))

private lemma heckeMul_heckeBasis_left {n : ℕ} (x : Equiv.Perm (Fin n))
    (b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeMul (heckeBasis x) b = heckeLeftAction x b := by
  funext z
  unfold heckeMul
  rw [Finset.sum_eq_single x]
  · simp [heckeBasis]
  · intro y _ hne
    simp [heckeBasis, hne]
  · intro h
    exact False.elim (h (Finset.mem_univ x))

private lemma heckeLeftAction_comp_basis {n : ℕ} (x y z : Equiv.Perm (Fin n)) :
    heckeLeftAction x (heckeLeftAction y (heckeBasis z)) =
      heckeMul (heckeLeftAction x (heckeBasis y)) (heckeBasis z) := by
  calc
    heckeLeftAction x (heckeLeftAction y (heckeBasis z))
      = heckeLeftAction x (heckeRightAction z (heckeBasis y)) := by
          rw [heckeLeftAction_heckeBasis_eq_rightAction]
    _ = heckeRightAction z (heckeLeftAction x (heckeBasis y)) :=
          heckeLeftAction_comm_rightAction x z (heckeBasis y)
    _ = heckeRightAction z
          (fun w => ∑ u : Equiv.Perm (Fin n),
            heckeLeftAction x (heckeBasis y) u * heckeBasis u w) := by
          conv_lhs => rw [hecke_expand_basis (heckeLeftAction x (heckeBasis y))]
    _ = fun w => ∑ u : Equiv.Perm (Fin n),
          heckeLeftAction x (heckeBasis y) u * heckeRightAction z (heckeBasis u) w := by
          rw [heckeRightAction_sum]
          funext w
          apply Finset.sum_congr rfl
          intro u _
          rw [heckeRightAction_smul]
    _ = heckeMul (heckeLeftAction x (heckeBasis y)) (heckeBasis z) := by
          funext w
          unfold heckeMul
          apply Finset.sum_congr rfl
          intro u _
          rw [← heckeLeftAction_heckeBasis_eq_rightAction]

private lemma heckeLeftAction_comp {n : ℕ} (x y : Equiv.Perm (Fin n))
    (c : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeLeftAction x (heckeLeftAction y c) =
      heckeMul (heckeLeftAction x (heckeBasis y)) c := by
  conv_lhs => rw [hecke_expand_basis c]
  conv_rhs => rw [hecke_expand_basis c]
  have hL : heckeLeftAction x
      (heckeLeftAction y (fun w => ∑ z : Equiv.Perm (Fin n), c z * heckeBasis z w)) =
      fun w => ∑ z : Equiv.Perm (Fin n),
        c z * heckeLeftAction x (heckeLeftAction y (heckeBasis z)) w := by
    rw [heckeLeftAction_sum]
    have hinner : (fun w => ∑ z : Equiv.Perm (Fin n),
        heckeLeftAction y (fun u => c z * heckeBasis z u) w) =
        fun w => ∑ z : Equiv.Perm (Fin n), c z * heckeLeftAction y (heckeBasis z) w := by
      funext w
      apply Finset.sum_congr rfl
      intro z _
      rw [heckeLeftAction_smul]
    rw [hinner, heckeLeftAction_sum]
    funext w
    apply Finset.sum_congr rfl
    intro z _
    rw [heckeLeftAction_smul]
  rw [hL]
  funext w
  unfold heckeMul
  have hR : ∀ u : Equiv.Perm (Fin n),
      heckeLeftAction u (fun v => ∑ z : Equiv.Perm (Fin n), c z * heckeBasis z v) w =
      ∑ z : Equiv.Perm (Fin n), c z * heckeLeftAction u (heckeBasis z) w := by
    intro u
    rw [heckeLeftAction_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [heckeLeftAction_smul]
  simp_rw [hR, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [heckeLeftAction_comp_basis]
  unfold heckeMul
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  ring

private lemma heckeMul_assoc {n : ℕ} (a b c : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeMul (heckeMul a b) c = heckeMul a (heckeMul b c) := by
  funext w
  unfold heckeMul
  have h1 : ∀ u : Equiv.Perm (Fin n),
      (∑ x : Equiv.Perm (Fin n), a x * heckeLeftAction x b u) * heckeLeftAction u c w =
      ∑ x : Equiv.Perm (Fin n), a x * (heckeLeftAction x b u * heckeLeftAction u c w) := by
    intro u
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ x : Equiv.Perm (Fin n),
      heckeLeftAction x (fun z => ∑ y : Equiv.Perm (Fin n), b y * heckeLeftAction y c z) w =
      ∑ y : Equiv.Perm (Fin n), b y * heckeLeftAction x (heckeLeftAction y c) w := by
    intro x
    rw [heckeLeftAction_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [heckeLeftAction_smul]
  simp_rw [h2]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum]
  congr 1
  have hb : heckeLeftAction x b =
      fun u => ∑ y : Equiv.Perm (Fin n), b y * heckeLeftAction x (heckeBasis y) u := by
    conv_lhs => rw [hecke_expand_basis b]
    rw [heckeLeftAction_sum]
    funext u
    apply Finset.sum_congr rfl
    intro y _
    rw [heckeLeftAction_smul]
  simp_rw [hb, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [heckeLeftAction_comp, heckeMul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  ring

private lemma heckeMul_one_left {n : ℕ} (a : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeMul (heckeBasis 1) a = a := by
  rw [heckeMul_heckeBasis_left, heckeLeftAction_one]

private lemma heckeMul_one_right {n : ℕ} (a : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeMul a (heckeBasis 1) = a := by
  funext w
  unfold heckeMul
  simp_rw [heckeLeftAction_basis_one]
  exact (congrFun (hecke_expand_basis a) w).symm

/-! ### Quadratic, distant commutation, and braid relations -/

private lemma hecke_quadratic {n : ℕ} (i : Fin (n - 1)) :
    heckeMul (heckeBasis (simpleRefl i)) (heckeBasis (simpleRefl i)) =
      fun w => (Polynomial.X - 1) * heckeBasis (simpleRefl i) w +
        Polynomial.X * heckeBasis 1 w := by
  rw [heckeMul_heckeBasis_left, heckeLeftAction_simpleRefl]
  have hlt : coxeterLen (simpleRefl i * simpleRefl i) < coxeterLen (simpleRefl i) := by
    rw [simpleRefl_mul_self, coxeterLen_one, coxeterLen_simpleRefl]
    omega
  rw [heckeLeftGen_heckeBasis_of_lt i (simpleRefl i) hlt, simpleRefl_mul_self]

private lemma hecke_distant_comm {n : ℕ} (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    heckeMul (heckeBasis (simpleRefl i)) (heckeBasis (simpleRefl j)) =
      heckeMul (heckeBasis (simpleRefl j)) (heckeBasis (simpleRefl i)) := by
  let ai : Fin n := ⟨i.val, by omega⟩
  let bi : Fin n := ⟨i.val + 1, by omega⟩
  let aj : Fin n := ⟨j.val, by omega⟩
  let bj : Fin n := ⟨j.val + 1, by omega⟩
  have h1 : ai ≠ aj := by intro heq; have := congrArg Fin.val heq; simp only [ai, aj] at this; omega
  have h2 : ai ≠ bj := by intro heq; have := congrArg Fin.val heq; simp only [ai, bj] at this; omega
  have h3 : bi ≠ aj := by intro heq; have := congrArg Fin.val heq; simp only [bi, aj] at this; omega
  have h4 : bi ≠ bj := by intro heq; have := congrArg Fin.val heq; simp only [bi, bj] at this; omega
  have hsi : simpleRefl i = Equiv.swap ai bi := rfl
  have hsj : simpleRefl j = Equiv.swap aj bj := rfl
  have hcomm : simpleRefl i * simpleRefl j = simpleRefl j * simpleRefl i := by
    ext x
    simp only [Equiv.Perm.mul_apply, hsi, hsj]
    by_cases hxi : x = ai
    · rw [hxi, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne h3 h4]
    · by_cases hxi1 : x = bi
      · rw [hxi1, Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne h1 h2]
      · rw [Equiv.swap_apply_of_ne_of_ne hxi hxi1]
        by_cases hxj : x = aj
        · rw [hxj, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm]
        · by_cases hxj1 : x = bj
          · rw [hxj1, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1.symm h3.symm]
          · rw [Equiv.swap_apply_of_ne_of_ne hxj hxj1, Equiv.swap_apply_of_ne_of_ne hxi hxi1]
  have hgt_ij : ¬ coxeterLen (simpleRefl i * simpleRefl j) < coxeterLen (simpleRefl j) := by
    rw [coxeterLen_simpleRefl_mul_lt_iff, simpleRefl_inv]
    change ¬ simpleRefl j bi < simpleRefl j ai
    rw [hsj, Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_of_ne_of_ne h1 h2]
    simp [Fin.lt_def, ai, bi]
  have hgt_ji : ¬ coxeterLen (simpleRefl j * simpleRefl i) < coxeterLen (simpleRefl i) := by
    rw [coxeterLen_simpleRefl_mul_lt_iff, simpleRefl_inv]
    change ¬ simpleRefl i bj < simpleRefl i aj
    rw [hsi, Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm,
      Equiv.swap_apply_of_ne_of_ne h1.symm h3.symm]
    simp [Fin.lt_def, aj, bj]
  rw [heckeMul_heckeBasis_left, heckeLeftAction_simpleRefl,
    heckeLeftGen_heckeBasis_of_gt i (simpleRefl j) hgt_ij]
  rw [heckeMul_heckeBasis_left, heckeLeftAction_simpleRefl,
    heckeLeftGen_heckeBasis_of_gt j (simpleRefl i) hgt_ji]
  rw [hcomm]

private lemma hecke_braid {n : ℕ} (i : ℕ) (h : i + 2 < n) :
    heckeMul
      (heckeMul (heckeBasis (simpleRefl (n := n) ⟨i, by omega⟩))
        (heckeBasis (simpleRefl (n := n) ⟨i + 1, by omega⟩)))
      (heckeBasis (simpleRefl (n := n) ⟨i, by omega⟩)) =
    heckeMul
      (heckeMul (heckeBasis (simpleRefl (n := n) ⟨i + 1, by omega⟩))
        (heckeBasis (simpleRefl (n := n) ⟨i, by omega⟩)))
      (heckeBasis (simpleRefl (n := n) ⟨i + 1, by omega⟩)) := by
  let fi : Fin (n - 1) := ⟨i, by omega⟩
  let fi1 : Fin (n - 1) := ⟨i + 1, by omega⟩
  let si : Equiv.Perm (Fin n) := simpleRefl fi
  let si1 : Equiv.Perm (Fin n) := simpleRefl fi1
  let a0 : Fin n := ⟨i, by omega⟩
  let a1 : Fin n := ⟨i + 1, by omega⟩
  let a2 : Fin n := ⟨i + 2, h⟩
  have h01 : a0 ≠ a1 := by intro heq; have := congrArg Fin.val heq; simp only [a0, a1] at this; omega
  have h02 : a0 ≠ a2 := by intro heq; have := congrArg Fin.val heq; simp only [a0, a2] at this; omega
  have h12 : a1 ≠ a2 := by intro heq; have := congrArg Fin.val heq; simp only [a1, a2] at this; omega
  have hsi_def : si = Equiv.swap a0 a1 := rfl
  have hsi1_def : si1 = Equiv.swap a1 a2 := rfl
  have hbraid_perm : si * (si1 * si) = si1 * (si * si1) := by
    ext x
    simp only [Equiv.Perm.mul_apply, hsi_def, hsi1_def]
    by_cases hx0 : x = a0
    · rw [hx0, Equiv.swap_apply_left, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm,
        Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left, Equiv.swap_apply_left]
    · by_cases hx1 : x = a1
      · rw [hx1, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h01 h02,
          Equiv.swap_apply_left, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm, Equiv.swap_apply_right]
      · by_cases hx2 : x = a2
        · rw [hx2, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm, Equiv.swap_apply_right,
            Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h01 h02]
        · simp [Equiv.swap_apply_of_ne_of_ne, hx0, hx1, hx2]
  have hgt1 : ¬ coxeterLen (si1 * si) < coxeterLen si := by
    rw [coxeterLen_simpleRefl_mul_lt_iff, simpleRefl_inv]
    change ¬ si a2 < si a1
    rw [hsi_def, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm, Equiv.swap_apply_right]
    simp [Fin.lt_def, a0, a2]
  have hgt2 : ¬ coxeterLen (si * si1) < coxeterLen si1 := by
    rw [coxeterLen_simpleRefl_mul_lt_iff, simpleRefl_inv]
    change ¬ si1 a1 < si1 a0
    rw [hsi1_def, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h01 h02]
    simp [Fin.lt_def, a0, a2]
  have hgt3 : ¬ coxeterLen (si * (si1 * si)) < coxeterLen (si1 * si) := by
    rw [coxeterLen_simpleRefl_mul_lt_iff, mul_inv_rev, simpleRefl_inv, simpleRefl_inv]
    change ¬ si (si1 a1) < si (si1 a0)
    rw [hsi1_def, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h01 h02,
      hsi_def, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm, Equiv.swap_apply_left]
    simp [Fin.lt_def, a1, a2]
  have hgt4 : ¬ coxeterLen (si1 * (si * si1)) < coxeterLen (si * si1) := by
    rw [coxeterLen_simpleRefl_mul_lt_iff, mul_inv_rev, simpleRefl_inv, simpleRefl_inv]
    change ¬ si1 (si a2) < si1 (si a1)
    rw [hsi_def, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm, Equiv.swap_apply_right,
      hsi1_def, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h01 h02]
    simp [Fin.lt_def, a0, a1]
  have hL : heckeMul (heckeMul (heckeBasis si) (heckeBasis si1)) (heckeBasis si) =
      heckeBasis (si * (si1 * si)) := by
    rw [heckeMul_assoc,
      heckeMul_heckeBasis_left si1, heckeLeftAction_simpleRefl fi1,
      heckeLeftGen_heckeBasis_of_gt fi1 si hgt1,
      heckeMul_heckeBasis_left si, heckeLeftAction_simpleRefl fi,
      heckeLeftGen_heckeBasis_of_gt fi (si1 * si) hgt3]
  have hR : heckeMul (heckeMul (heckeBasis si1) (heckeBasis si)) (heckeBasis si1) =
      heckeBasis (si1 * (si * si1)) := by
    rw [heckeMul_assoc,
      heckeMul_heckeBasis_left si, heckeLeftAction_simpleRefl fi,
      heckeLeftGen_heckeBasis_of_gt fi si1 hgt2,
      heckeMul_heckeBasis_left si1, heckeLeftAction_simpleRefl fi1,
      heckeLeftGen_heckeBasis_of_gt fi1 (si * si1) hgt4]
  change heckeMul (heckeMul (heckeBasis si) (heckeBasis si1)) (heckeBasis si) =
    heckeMul (heckeMul (heckeBasis si1) (heckeBasis si)) (heckeBasis si1)
  rw [hL, hR, hbraid_perm]

/-! ### Specialization at `q = 1` -/

private lemma eval_one_heckeLeftGen {n : ℕ} (i : Fin (n - 1))
    (b : Equiv.Perm (Fin n) → Polynomial ℤ) (z : Equiv.Perm (Fin n)) :
    (heckeLeftGen i b z).eval 1 = (b (simpleRefl i * z)).eval 1 := by
  unfold heckeLeftGen
  dsimp only
  split_ifs
  · simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one]
  · simp [Polynomial.eval_mul, Polynomial.eval_X]

private lemma eval_one_heckeLeftAction {n : ℕ} (x : Equiv.Perm (Fin n))
    (b : Equiv.Perm (Fin n) → Polynomial ℤ) (z : Equiv.Perm (Fin n)) :
    (heckeLeftAction x b z).eval 1 = (b (x⁻¹ * z)).eval 1 := by
  match h : firstLeftDescent x with
  | none =>
    have hx : x = 1 := (firstLeftDescent_eq_none_iff x).mp h
    rw [heckeLeftAction, h, hx, inv_one, one_mul]
  | some i =>
    have _hlt : coxeterLen (simpleRefl i * x) < coxeterLen x := firstLeftDescent_lt h
    rw [heckeLeftAction, h]
    dsimp only
    rw [eval_one_heckeLeftGen,
      eval_one_heckeLeftAction (simpleRefl i * x) b (simpleRefl i * z)]
    rw [mul_inv_rev, simpleRefl_inv, mul_assoc, simpleRefl_mul_cancel_left]
termination_by coxeterLen x

private lemma hecke_eval_one {n : ℕ} (x y z : Equiv.Perm (Fin n)) :
    (heckeMul (heckeBasis x) (heckeBasis y) z).eval 1 = if z = x * y then 1 else 0 := by
  rw [heckeMul_heckeBasis_left, eval_one_heckeLeftAction]
  unfold heckeBasis
  have hiff : x⁻¹ * z = y ↔ z = x * y := inv_mul_eq_iff_eq_mul
  simp only [hiff]
  split_ifs <;> simp

/-! ### Public Part 1 Theorem -/

theorem part1_hecke_algebra_structure :
    ∀ n : ℕ,
      (∀ a b c : Equiv.Perm (Fin n) → Polynomial ℤ,
        heckeMul (heckeMul a b) c = heckeMul a (heckeMul b c)) ∧
      (∀ a : Equiv.Perm (Fin n) → Polynomial ℤ,
        heckeMul (heckeBasis 1) a = a ∧ heckeMul a (heckeBasis 1) = a) ∧
      (∀ i : Fin (n - 1),
        heckeMul (heckeBasis (simpleRefl i)) (heckeBasis (simpleRefl i)) =
          fun w => (Polynomial.X - 1) * heckeBasis (simpleRefl i) w +
            Polynomial.X * heckeBasis 1 w) ∧
      (∀ i j : Fin (n - 1), i.val + 2 ≤ j.val →
        heckeMul (heckeBasis (simpleRefl i)) (heckeBasis (simpleRefl j)) =
          heckeMul (heckeBasis (simpleRefl j)) (heckeBasis (simpleRefl i))) ∧
      (∀ (i : ℕ) (h : i + 2 < n),
        heckeMul
          (heckeMul (heckeBasis (simpleRefl (n := n) ⟨i, by omega⟩))
            (heckeBasis (simpleRefl (n := n) ⟨i + 1, by omega⟩)))
          (heckeBasis (simpleRefl (n := n) ⟨i, by omega⟩)) =
        heckeMul
          (heckeMul (heckeBasis (simpleRefl (n := n) ⟨i + 1, by omega⟩))
            (heckeBasis (simpleRefl (n := n) ⟨i, by omega⟩)))
          (heckeBasis (simpleRefl (n := n) ⟨i + 1, by omega⟩))) ∧
      (∀ x y z : Equiv.Perm (Fin n),
        (heckeMul (heckeBasis x) (heckeBasis y) z).eval 1 = if z = x * y then 1 else 0) := by
  intro n
  exact ⟨heckeMul_assoc,
    fun a => ⟨heckeMul_one_left a, heckeMul_one_right a⟩,
    hecke_quadratic,
    hecke_distant_comm,
    hecke_braid,
    hecke_eval_one⟩

end OMA.S_mo_501070.Part1

end Part1Section

-- ==================== PART 2 ====================
section Part2Section

namespace OMA.S_mo_501070.Part2

open OMA.S_mo_501070

private lemma simpleRefl_mul_self {n : ℕ} (i : Fin (n - 1)) :
    simpleRefl i * simpleRefl i = 1 := by
  ext x
  simp [simpleRefl]

private lemma simpleRefl_inv {n : ℕ} (i : Fin (n - 1)) :
    (simpleRefl i)⁻¹ = simpleRefl i := by
  ext x
  simp [simpleRefl]

private lemma simpleRefl_apply_fst {n : ℕ} (i : Fin (n - 1)) :
    simpleRefl i ⟨i.val, by omega⟩ = ⟨i.val + 1, by omega⟩ := by
  simp [simpleRefl]

private lemma simpleRefl_apply_snd {n : ℕ} (i : Fin (n - 1)) :
    simpleRefl i ⟨i.val + 1, by omega⟩ = ⟨i.val, by omega⟩ := by
  simp [simpleRefl]

private lemma simpleRefl_apply_ne {n : ℕ} (i : Fin (n - 1)) (x : Fin n)
    (h1 : x.val ≠ i.val) (h2 : x.val ≠ i.val + 1) :
    simpleRefl i x = x := by
  have hx1 : x ≠ ⟨i.val, by omega⟩ := fun h => h1 (congrArg Fin.val h)
  have hx2 : x ≠ ⟨i.val + 1, by omega⟩ := fun h => h2 (congrArg Fin.val h)
  exact Equiv.swap_apply_of_ne_of_ne hx1 hx2

private lemma simpleRefl_lt_iff {n : ℕ} (i : Fin (n - 1)) (p q : Fin n)
    (hpq : ¬ (p.val = i.val ∧ q.val = i.val + 1))
    (hqp : ¬ (p.val = i.val + 1 ∧ q.val = i.val)) :
    simpleRefl i p < simpleRefl i q ↔ p < q := by
  by_cases hp1 : p.val = i.val
  · have hq2 : q.val ≠ i.val + 1 := fun h => hpq ⟨hp1, h⟩
    have hp : p = ⟨i.val, by omega⟩ := Fin.ext hp1
    rw [hp, simpleRefl_apply_fst]
    by_cases hq1 : q.val = i.val
    · have hq : q = ⟨i.val, by omega⟩ := Fin.ext hq1
      rw [hq, simpleRefl_apply_fst]
      simp
    · rw [simpleRefl_apply_ne i q hq1 hq2]
      simp [Fin.lt_def]
      omega
  · by_cases hp2 : p.val = i.val + 1
    · have hq1 : q.val ≠ i.val := fun h => hqp ⟨hp2, h⟩
      have hp : p = ⟨i.val + 1, by omega⟩ := Fin.ext hp2
      rw [hp, simpleRefl_apply_snd]
      by_cases hq2 : q.val = i.val + 1
      · have hq : q = ⟨i.val + 1, by omega⟩ := Fin.ext hq2
        rw [hq, simpleRefl_apply_snd]
        simp
      · rw [simpleRefl_apply_ne i q hq1 hq2]
        simp [Fin.lt_def]
        omega
    · rw [simpleRefl_apply_ne i p hp1 hp2]
      by_cases hq1 : q.val = i.val
      · have hq : q = ⟨i.val, by omega⟩ := Fin.ext hq1
        rw [hq, simpleRefl_apply_fst]
        simp [Fin.lt_def]
        omega
      · by_cases hq2 : q.val = i.val + 1
        · have hq : q = ⟨i.val + 1, by omega⟩ := Fin.ext hq2
          rw [hq, simpleRefl_apply_snd]
          simp [Fin.lt_def]
          omega
        · rw [simpleRefl_apply_ne i q hq1 hq2]

private lemma coxeterLen_inv {n : ℕ} (w : Equiv.Perm (Fin n)) :
    coxeterLen w⁻¹ = coxeterLen w := by
  unfold coxeterLen
  refine Finset.card_bij (fun p _ => (w⁻¹ p.2, w⁻¹ p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.2, by simpa using hp.1⟩
  · intro p1 _ p2 _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (w⁻¹.injective h.2) (w⁻¹.injective h.1)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(w q.2, w q.1), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hq.2, by simpa using hq.1⟩
    · simp

private lemma coxeterLen_mul_simpleRefl_of_lt {n : ℕ} (w : Equiv.Perm (Fin n))
    (i : Fin (n - 1))
    (hlt : w ⟨i.val + 1, by omega⟩ < w ⟨i.val, by omega⟩) :
    coxeterLen (w * simpleRefl i) + 1 = coxeterLen w := by
  let a : Fin n := ⟨i.val, by omega⟩
  let b : Fin n := ⟨i.val + 1, by omega⟩
  let S := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1)
  let T := Finset.univ.filter
    (fun p : Fin n × Fin n => p.1 < p.2 ∧ (w * simpleRefl i) p.2 < (w * simpleRefl i) p.1)
  have hab_mem : (a, b) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, a, b, Fin.lt_def]
    exact ⟨by omega, hlt⟩
  have hcard_eq : T.card = (S.erase (a, b)).card := by
    refine Finset.card_bij (fun p _ => (simpleRefl i p.1, simpleRefl i p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hp_ne : p ≠ (a, b) := by
        intro h
        subst h
        simp only [Equiv.Perm.mul_apply, a, b, simpleRefl_apply_fst, simpleRefl_apply_snd] at hp
        exact lt_asymm hlt hp.2
      have h1 : ¬ (p.1.val = i.val ∧ p.2.val = i.val + 1) := by
        rintro ⟨h1, h2⟩
        exact hp_ne (Prod.ext (Fin.ext h1) (Fin.ext h2))
      have h2 : ¬ (p.1.val = i.val + 1 ∧ p.2.val = i.val) := by
        rintro ⟨h1, h2⟩
        have : p.1.val < p.2.val := hp.1
        omega
      have hsp_lt : simpleRefl i p.1 < simpleRefl i p.2 :=
        (simpleRefl_lt_iff i p.1 p.2 h1 h2).2 hp.1
      have hne_ab : (simpleRefl i p.1, simpleRefl i p.2) ≠ (a, b) := by
        intro h
        simp only [Prod.mk.injEq] at h
        have h1' : p.1 = b := by
          have := congrArg (simpleRefl i) h.1
          simpa [simpleRefl, a, b] using this
        have h2' : p.2 = a := by
          have := congrArg (simpleRefl i) h.2
          simpa [simpleRefl, a, b] using this
        have : p.1.val < p.2.val := hp.1
        rw [h1', h2'] at this
        simp [a, b] at this
      simp only [Finset.mem_erase, S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hne_ab, hsp_lt, hp.2⟩
    · intro p1 _ p2 _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext ((simpleRefl i).injective h.1) ((simpleRefl i).injective h.2)
    · intro q hq
      simp only [Finset.mem_erase, S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have h1 : ¬ (q.1.val = i.val ∧ q.2.val = i.val + 1) := by
        rintro ⟨h1, h2⟩
        exact hq.1 (Prod.ext (Fin.ext h1) (Fin.ext h2))
      have h2 : ¬ (q.1.val = i.val + 1 ∧ q.2.val = i.val) := by
        rintro ⟨h1, h2⟩
        have : q.1.val < q.2.val := hq.2.1
        omega
      refine ⟨(simpleRefl i q.1, simpleRefl i q.2), ?_, ?_⟩
      · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        have hsq : simpleRefl i q.1 < simpleRefl i q.2 :=
          (simpleRefl_lt_iff i q.1 q.2 h1 h2).2 hq.2.1
        refine ⟨hsq, ?_⟩
        simp only [Equiv.Perm.mul_apply]
        have hinv1 : simpleRefl i (simpleRefl i q.1) = q.1 := by simp [simpleRefl]
        have hinv2 : simpleRefl i (simpleRefl i q.2) = q.2 := by simp [simpleRefl]
        rw [hinv1, hinv2]
        exact hq.2.2
      · simp [simpleRefl]
  change T.card + 1 = S.card
  rw [hcard_eq, Finset.card_erase_add_one hab_mem]

private lemma coxeterLen_mul_simpleRefl_of_gt {n : ℕ} (w : Equiv.Perm (Fin n))
    (i : Fin (n - 1))
    (hgt : w ⟨i.val, by omega⟩ < w ⟨i.val + 1, by omega⟩) :
    coxeterLen (w * simpleRefl i) = coxeterLen w + 1 := by
  have hlt : (w * simpleRefl i) ⟨i.val + 1, by omega⟩ < (w * simpleRefl i) ⟨i.val, by omega⟩ := by
    simpa [Equiv.Perm.mul_apply, simpleRefl_apply_fst, simpleRefl_apply_snd] using hgt
  have h := coxeterLen_mul_simpleRefl_of_lt (w * simpleRefl i) i hlt
  rw [mul_assoc, simpleRefl_mul_self, mul_one] at h
  exact h.symm

private lemma coxeterLen_mul_simpleRefl_lt_iff {n : ℕ} (w : Equiv.Perm (Fin n))
    (i : Fin (n - 1)) :
    coxeterLen (w * simpleRefl i) < coxeterLen w ↔
      w ⟨i.val + 1, by omega⟩ < w ⟨i.val, by omega⟩ := by
  constructor
  · intro h
    by_contra hge
    have hne : w ⟨i.val + 1, by omega⟩ ≠ w ⟨i.val, by omega⟩ := by
      intro heq
      have := w.injective heq
      simp [Fin.ext_iff] at this
    have hgt : w ⟨i.val, by omega⟩ < w ⟨i.val + 1, by omega⟩ :=
      lt_of_le_of_ne (le_of_not_gt hge) hne.symm
    have heq := coxeterLen_mul_simpleRefl_of_gt w i hgt
    omega
  · intro hlt
    have heq := coxeterLen_mul_simpleRefl_of_lt w i hlt
    omega

private lemma coxeterLen_mul_simpleRefl_dichotomy {n : ℕ} (w : Equiv.Perm (Fin n))
    (i : Fin (n - 1)) :
    coxeterLen (w * simpleRefl i) + 1 = coxeterLen w ∨
      coxeterLen (w * simpleRefl i) = coxeterLen w + 1 := by
  by_cases h : w ⟨i.val + 1, by omega⟩ < w ⟨i.val, by omega⟩
  · exact Or.inl (coxeterLen_mul_simpleRefl_of_lt w i h)
  · have hne : w ⟨i.val + 1, by omega⟩ ≠ w ⟨i.val, by omega⟩ := by
      intro heq
      have := w.injective heq
      simp [Fin.ext_iff] at this
    exact Or.inr (coxeterLen_mul_simpleRefl_of_gt w i (lt_of_le_of_ne (le_of_not_gt h) hne.symm))

private lemma coxeterLen_simpleRefl_mul_lt_iff {n : ℕ} (i : Fin (n - 1))
    (w : Equiv.Perm (Fin n)) :
    coxeterLen (simpleRefl i * w) < coxeterLen w ↔
      w⁻¹ ⟨i.val + 1, by omega⟩ < w⁻¹ ⟨i.val, by omega⟩ := by
  have h1 : coxeterLen (simpleRefl i * w) = coxeterLen (w⁻¹ * simpleRefl i) := by
    rw [← coxeterLen_inv (simpleRefl i * w), mul_inv_rev, simpleRefl_inv]
  rw [h1, ← coxeterLen_inv w, coxeterLen_mul_simpleRefl_lt_iff]

private lemma coxeterLen_simpleRefl_mul_dichotomy {n : ℕ} (i : Fin (n - 1))
    (w : Equiv.Perm (Fin n)) :
    coxeterLen (simpleRefl i * w) + 1 = coxeterLen w ∨
      coxeterLen (simpleRefl i * w) = coxeterLen w + 1 := by
  have h1 : coxeterLen (simpleRefl i * w) = coxeterLen (w⁻¹ * simpleRefl i) := by
    rw [← coxeterLen_inv (simpleRefl i * w), mul_inv_rev, simpleRefl_inv]
  rw [h1, ← coxeterLen_inv w]
  exact coxeterLen_mul_simpleRefl_dichotomy w⁻¹ i

private lemma coxeterLen_one {n : ℕ} : coxeterLen (1 : Equiv.Perm (Fin n)) = 0 := by
  unfold coxeterLen
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  exact lt_asymm hp.1 hp.2

private lemma coxeterLen_simpleRefl {n : ℕ} (i : Fin (n - 1)) :
    coxeterLen (simpleRefl i) = 1 := by
  have h := coxeterLen_mul_simpleRefl_of_gt (1 : Equiv.Perm (Fin n)) i (by simp [Fin.lt_def])
  simpa [coxeterLen_one] using h

private lemma eq_one_of_strictMono {n : ℕ} (w : Equiv.Perm (Fin n))
    (hmono : ∀ x y : Fin n, x < y → w x < w y) : w = 1 := by
  have hle : ∀ (k : ℕ) (hk : k < n), k ≤ (w ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; omega
    | succ k ih =>
      intro hk
      have h1 : k ≤ (w ⟨k, by omega⟩).val := ih (by omega)
      have h2 : w ⟨k, by omega⟩ < w ⟨k + 1, hk⟩ := hmono ⟨k, by omega⟩ ⟨k + 1, hk⟩ (by simp [Fin.lt_def])
      have h3 : (w ⟨k, by omega⟩).val < (w ⟨k + 1, hk⟩).val := h2
      omega
  have hmono_inv : ∀ x y : Fin n, x < y → w⁻¹ x < w⁻¹ y := by
    intro x y hxy
    by_contra hge
    have hle' : w⁻¹ y ≤ w⁻¹ x := le_of_not_gt hge
    rcases lt_or_eq_of_le hle' with hlt | heq
    · have h := hmono (w⁻¹ y) (w⁻¹ x) hlt
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
      exact lt_asymm hxy h
    · have h := congrArg w heq
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
      exact ne_of_lt hxy h.symm
  have hle_inv : ∀ (k : ℕ) (hk : k < n), k ≤ (w⁻¹ ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; omega
    | succ k ih =>
      intro hk
      have h1 : k ≤ (w⁻¹ ⟨k, by omega⟩).val := ih (by omega)
      have h2 : w⁻¹ ⟨k, by omega⟩ < w⁻¹ ⟨k + 1, hk⟩ :=
        hmono_inv ⟨k, by omega⟩ ⟨k + 1, hk⟩ (by simp [Fin.lt_def])
      have h3 : (w⁻¹ ⟨k, by omega⟩).val < (w⁻¹ ⟨k + 1, hk⟩).val := h2
      omega
  ext x
  have h1 : x.val ≤ (w x).val := hle x.val x.isLt
  have h2 : (w x).val ≤ (w⁻¹ (w x)).val := hle_inv (w x).val (w x).isLt
  simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h2
  exact le_antisymm h2 h1

private lemma coxeterLen_eq_zero_iff {n : ℕ} (w : Equiv.Perm (Fin n)) :
    coxeterLen w = 0 ↔ w = 1 := by
  constructor
  · intro h
    apply eq_one_of_strictMono
    intro x y hxy
    by_contra hge
    have hne : w y ≠ w x := fun heq => ne_of_lt hxy (w.injective heq).symm
    have hlt : w y < w x := lt_of_le_of_ne (le_of_not_gt hge) hne
    unfold coxeterLen at h
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
    exact h (Finset.mem_univ (x, y)) ⟨hxy, hlt⟩
  · rintro rfl
    exact coxeterLen_one

private lemma firstLeftDescent_lt {n : ℕ} {x : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (h : firstLeftDescent x = some i) :
    coxeterLen (simpleRefl i * x) < coxeterLen x := by
  unfold firstLeftDescent at h
  have hmem := List.find?_some h
  exact of_decide_eq_true hmem

private lemma firstLeftDescent_eq_none_iff {n : ℕ} (w : Equiv.Perm (Fin n)) :
    firstLeftDescent w = none ↔ w = 1 := by
  constructor
  · intro h
    have hstep : ∀ (k : ℕ) (hk : k + 1 < n),
        w⁻¹ ⟨k, by omega⟩ < w⁻¹ ⟨k + 1, hk⟩ := by
      intro k hk
      let i : Fin (n - 1) := ⟨k, by omega⟩
      have hmem : i ∈ List.finRange (n - 1) := List.mem_finRange i
      have hfalse := List.find?_eq_none.mp h i hmem
      have hnotlt : ¬ (coxeterLen (simpleRefl i * w) < coxeterLen w) := by
        simpa using hfalse
      rw [coxeterLen_simpleRefl_mul_lt_iff] at hnotlt
      have hne : w⁻¹ ⟨k + 1, hk⟩ ≠ w⁻¹ ⟨k, by omega⟩ := by
        intro heq
        have := w⁻¹.injective heq
        simp [Fin.ext_iff] at this
      exact lt_of_le_of_ne (le_of_not_gt hnotlt) hne.symm
    have hmono : ∀ x y : Fin n, x < y → w⁻¹ x < w⁻¹ y := by
      intro x y hxy
      obtain ⟨d, hd⟩ : ∃ d : ℕ, y.val = x.val + 1 + d := ⟨y.val - x.val - 1, by
        have : x.val < y.val := hxy
        omega⟩
      induction d generalizing y with
      | zero =>
        have hy : y = ⟨x.val + 1, by omega⟩ := Fin.ext (by omega)
        rw [hy]
        exact hstep x.val (by omega)
      | succ d ih =>
        have hz_lt : x.val + 1 + d < n := by omega
        have hxz : x < ⟨x.val + 1 + d, hz_lt⟩ := by
          show x.val < x.val + 1 + d
          omega
        have h1 : w⁻¹ x < w⁻¹ ⟨x.val + 1 + d, hz_lt⟩ := ih ⟨x.val + 1 + d, hz_lt⟩ hxz rfl
        have hy : y = ⟨x.val + 1 + d + 1, by omega⟩ := Fin.ext (by omega)
        have h2 : w⁻¹ ⟨x.val + 1 + d, hz_lt⟩ < w⁻¹ y := by
          rw [hy]
          exact hstep (x.val + 1 + d) (by omega)
        exact lt_trans h1 h2
    have hw_inv : w⁻¹ = 1 := eq_one_of_strictMono w⁻¹ hmono
    simpa using congrArg Inv.inv hw_inv
  · rintro rfl
    unfold firstLeftDescent
    rw [List.find?_eq_none]
    intro i _
    simp [coxeterLen_one]

private lemma simpleRefl_eq_iff {n : ℕ} (i j : Fin (n - 1)) :
    simpleRefl i = simpleRefl j ↔ i = j := by
  constructor
  · intro h
    by_contra hne
    have hval : i.val ≠ j.val := fun hv => hne (Fin.ext hv)
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · have h1 := congrFun (congrArg DFunLike.coe h) ⟨i.val, by omega⟩
      have hne1 : (⟨i.val, by omega⟩ : Fin n).val ≠ j.val := by dsimp; omega
      have hne2 : (⟨i.val, by omega⟩ : Fin n).val ≠ j.val + 1 := by dsimp; omega
      rw [simpleRefl_apply_fst, simpleRefl_apply_ne j ⟨i.val, by omega⟩ hne1 hne2] at h1
      simp [Fin.ext_iff] at h1
    · have h1 := congrFun (congrArg DFunLike.coe h) ⟨j.val, by omega⟩
      have hne1 : (⟨j.val, by omega⟩ : Fin n).val ≠ i.val := by dsimp; omega
      have hne2 : (⟨j.val, by omega⟩ : Fin n).val ≠ i.val + 1 := by dsimp; omega
      rw [simpleRefl_apply_fst, simpleRefl_apply_ne i ⟨j.val, by omega⟩ hne1 hne2] at h1
      simp [Fin.ext_iff] at h1
  · rintro rfl; rfl

private lemma firstLeftDescent_simpleRefl {n : ℕ} (i : Fin (n - 1)) :
    firstLeftDescent (simpleRefl i) = some i := by
  unfold firstLeftDescent
  have hp : ∀ j : Fin (n - 1),
      decide (coxeterLen (simpleRefl j * simpleRefl i) < coxeterLen (simpleRefl i)) =
        decide (j = i) := by
    intro j
    rw [coxeterLen_simpleRefl]
    have hiff : coxeterLen (simpleRefl j * simpleRefl i) < 1 ↔ j = i := by
      rw [Nat.lt_one_iff, coxeterLen_eq_zero_iff]
      constructor
      · intro h
        have h' : simpleRefl j = simpleRefl i := by
          calc simpleRefl j = simpleRefl j * (simpleRefl i * simpleRefl i) := by
                rw [simpleRefl_mul_self, mul_one]
            _ = (simpleRefl j * simpleRefl i) * simpleRefl i := by rw [mul_assoc]
            _ = simpleRefl i := by rw [h, one_mul]
        exact (simpleRefl_eq_iff j i).mp h'
      · rintro rfl
        exact simpleRefl_mul_self j
    simp [hiff]
  simp_rw [hp]
  have hmem : i ∈ List.finRange (n - 1) := List.mem_finRange i
  cases h : (List.finRange (n - 1)).find? (fun j => decide (j = i)) with
  | none =>
    have := List.find?_eq_none.mp h i hmem
    simp at this
  | some k =>
    have hk_b := List.find?_some h
    rw [of_decide_eq_true hk_b]

private noncomputable def heckeRightGen {n : ℕ} (j : Fin (n - 1))
    (a : Equiv.Perm (Fin n) → Polynomial ℤ) : Equiv.Perm (Fin n) → Polynomial ℤ :=
  fun w =>
    let ws := w * simpleRefl j
    if coxeterLen ws < coxeterLen w then
      a ws + (Polynomial.X - 1) * a w
    else
      Polynomial.X * a ws

private lemma swap_pair_eq_iff {n : ℕ} (i j : Fin (n - 1)) (w : Equiv.Perm (Fin n)) :
    ((w⁻¹ ⟨i.val, by omega⟩).val = j.val ∧ (w⁻¹ ⟨i.val + 1, by omega⟩).val = j.val + 1) ∨
    ((w⁻¹ ⟨i.val, by omega⟩).val = j.val + 1 ∧ (w⁻¹ ⟨i.val + 1, by omega⟩).val = j.val) ↔
      simpleRefl i * w = w * simpleRefl j := by
  let ai : Fin n := ⟨i.val, by omega⟩
  let bi : Fin n := ⟨i.val + 1, by omega⟩
  let aj : Fin n := ⟨j.val, by omega⟩
  let bj : Fin n := ⟨j.val + 1, by omega⟩
  constructor
  · intro h
    have hconj : w⁻¹ * simpleRefl i * w = simpleRefl j := by
      ext x
      simp only [Equiv.Perm.mul_apply, simpleRefl]
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1_eq : w⁻¹ ai = aj := Fin.ext h1
        have h2_eq : w⁻¹ bi = bj := Fin.ext h2
        have h1' : w aj = ai := by
          have := congrArg (fun y => w y) h1_eq
          simpa using this.symm
        have h2' : w bj = bi := by
          have := congrArg (fun y => w y) h2_eq
          simpa using this.symm
        by_cases hx1 : x = aj
        · subst hx1
          rw [h1', Equiv.swap_apply_left, Equiv.swap_apply_left, h2_eq]
        · by_cases hx2 : x = bj
          · subst hx2
            rw [h2', Equiv.swap_apply_right, Equiv.swap_apply_right, h1_eq]
          · have hne1 : w x ≠ ai := fun heq => hx1 (w.injective (heq.trans h1'.symm))
            have hne2 : w x ≠ bi := fun heq => hx2 (w.injective (heq.trans h2'.symm))
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
            simp
      · have h1_eq : w⁻¹ ai = bj := Fin.ext h1
        have h2_eq : w⁻¹ bi = aj := Fin.ext h2
        have h1' : w bj = ai := by
          have := congrArg (fun y => w y) h1_eq
          simpa using this.symm
        have h2' : w aj = bi := by
          have := congrArg (fun y => w y) h2_eq
          simpa using this.symm
        by_cases hx1 : x = aj
        · subst hx1
          rw [h2', Equiv.swap_apply_right, Equiv.swap_apply_left, h1_eq]
        · by_cases hx2 : x = bj
          · subst hx2
            rw [h1', Equiv.swap_apply_left, Equiv.swap_apply_right, h2_eq]
          · have hne1 : w x ≠ ai := fun heq => hx2 (w.injective (heq.trans h1'.symm))
            have hne2 : w x ≠ bi := fun heq => hx1 (w.injective (heq.trans h2'.symm))
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
            simp
    calc simpleRefl i * w = (w * w⁻¹) * (simpleRefl i * w) := by rw [mul_inv_cancel, one_mul]
      _ = w * (w⁻¹ * simpleRefl i * w) := by simp only [mul_assoc]
      _ = w * simpleRefl j := by rw [hconj]
  · intro h
    have hwaj : w aj = simpleRefl i (w bj) := by
      have := congrFun (congrArg DFunLike.coe h) bj
      simp only [Equiv.Perm.mul_apply, bj, simpleRefl_apply_snd] at this
      exact this.symm
    have hne : w aj ≠ w bj := by
      intro heq
      have := w.injective heq
      simp [aj, bj, Fin.ext_iff] at this
    by_cases h1 : w bj = ai
    · right
      have h2 : w aj = bi := by rw [hwaj, h1]; exact simpleRefl_apply_fst i
      exact ⟨by simpa [ai, bj] using congrArg Fin.val (congrArg (fun y => w⁻¹ y) h1.symm),
             by simpa [bi, aj] using congrArg Fin.val (congrArg (fun y => w⁻¹ y) h2.symm)⟩
    · by_cases h2 : w bj = bi
      · left
        have h1' : w aj = ai := by rw [hwaj, h2]; exact simpleRefl_apply_snd i
        exact ⟨by simpa [ai, aj] using congrArg Fin.val (congrArg (fun y => w⁻¹ y) h1'.symm),
               by simpa [bi, bj] using congrArg Fin.val (congrArg (fun y => w⁻¹ y) h2.symm)⟩
      · exfalso
        have hne1 : (w bj).val ≠ i.val := fun hv => h1 (Fin.ext hv)
        have hne2 : (w bj).val ≠ i.val + 1 := fun hv => h2 (Fin.ext hv)
        rw [simpleRefl_apply_ne i (w bj) hne1 hne2] at hwaj
        exact hne hwaj

private lemma heckeLeftGen_heckeRightGen_comm {n : ℕ} (i j : Fin (n - 1))
    (a : Equiv.Perm (Fin n) → Polynomial ℤ) (w : Equiv.Perm (Fin n)) :
    heckeLeftGen i (heckeRightGen j a) w = heckeRightGen j (heckeLeftGen i a) w := by
  let s := simpleRefl i
  let t := simpleRefl j
  have hst_assoc : s * (w * t) = s * w * t := (mul_assoc s w t).symm
  have hdich : coxeterLen (s * w) + 1 = coxeterLen w ∨ coxeterLen (s * w) = coxeterLen w + 1 :=
    coxeterLen_simpleRefl_mul_dichotomy i w
  by_cases hcomm : s * w = w * t
  · have hswt : s * w * t = w := by
      calc s * w * t = w * t * t := by rw [hcomm]
        _ = w * (t * t) := by rw [mul_assoc]
        _ = w := by rw [simpleRefl_mul_self, mul_one]
    have hL1R1 : coxeterLen (s * w) < coxeterLen w ↔ coxeterLen (w * t) < coxeterLen w := by
      rw [hcomm]
    have hL2 : coxeterLen (s * (w * t)) < coxeterLen (w * t) ↔ ¬ (coxeterLen (s * w) < coxeterLen w) := by
      rw [hst_assoc, hswt, ← hcomm]
      rcases hdich with h1 | h2 <;> omega
    have hR2 : coxeterLen (s * w * t) < coxeterLen (s * w) ↔ ¬ (coxeterLen (s * w) < coxeterLen w) := by
      rw [hswt]
      rcases hdich with h1 | h2 <;> omega
    unfold heckeLeftGen heckeRightGen
    change (if coxeterLen (s * w) < coxeterLen w then
        (if coxeterLen (s * w * t) < coxeterLen (s * w) then
            a (s * w * t) + (Polynomial.X - 1) * a (s * w)
          else Polynomial.X * a (s * w * t)) +
        (Polynomial.X - 1) *
          (if coxeterLen (w * t) < coxeterLen w then
            a (w * t) + (Polynomial.X - 1) * a w
          else Polynomial.X * a (w * t))
      else
        Polynomial.X *
          (if coxeterLen (s * w * t) < coxeterLen (s * w) then
            a (s * w * t) + (Polynomial.X - 1) * a (s * w)
          else Polynomial.X * a (s * w * t))) =
      (if coxeterLen (w * t) < coxeterLen w then
        (if coxeterLen (s * (w * t)) < coxeterLen (w * t) then
            a (s * (w * t)) + (Polynomial.X - 1) * a (w * t)
          else Polynomial.X * a (s * (w * t))) +
        (Polynomial.X - 1) *
          (if coxeterLen (s * w) < coxeterLen w then
            a (s * w) + (Polynomial.X - 1) * a w
          else Polynomial.X * a (s * w))
      else
        Polynomial.X *
          (if coxeterLen (s * (w * t)) < coxeterLen (w * t) then
            a (s * (w * t)) + (Polynomial.X - 1) * a (w * t)
          else Polynomial.X * a (s * (w * t))))
    by_cases hL : coxeterLen (s * w) < coxeterLen w
    · have hR : coxeterLen (w * t) < coxeterLen w := hL1R1.mp hL
      have hL2' : ¬ (coxeterLen (s * (w * t)) < coxeterLen (w * t)) := fun h => hL2.mp h hL
      have hR2' : ¬ (coxeterLen (s * w * t) < coxeterLen (s * w)) := fun h => hR2.mp h hL
      rw [if_pos hL, if_neg hR2', if_pos hR, if_pos hR, if_neg hL2', if_pos hL, hst_assoc, hcomm]
    · have hR : ¬ (coxeterLen (w * t) < coxeterLen w) := fun h => hL (hL1R1.mpr h)
      have hL2' : coxeterLen (s * (w * t)) < coxeterLen (w * t) := hL2.mpr hL
      have hR2' : coxeterLen (s * w * t) < coxeterLen (s * w) := hR2.mpr hL
      rw [if_neg hL, if_pos hR2', if_neg hR, if_pos hL2', hst_assoc, hcomm]
  · have hnotpair := mt (swap_pair_eq_iff i j w).mp hcomm
    have hL2 : coxeterLen (s * (w * t)) < coxeterLen (w * t) ↔ coxeterLen (s * w) < coxeterLen w := by
      rw [coxeterLen_simpleRefl_mul_lt_iff, coxeterLen_simpleRefl_mul_lt_iff, mul_inv_rev, simpleRefl_inv]
      simp only [Equiv.Perm.mul_apply]
      have h1 : ¬ ((w⁻¹ ⟨i.val + 1, by omega⟩).val = j.val ∧ (w⁻¹ ⟨i.val, by omega⟩).val = j.val + 1) :=
        fun h => hnotpair (Or.inr ⟨h.2, h.1⟩)
      have h2 : ¬ ((w⁻¹ ⟨i.val + 1, by omega⟩).val = j.val + 1 ∧ (w⁻¹ ⟨i.val, by omega⟩).val = j.val) :=
        fun h => hnotpair (Or.inl ⟨h.2, h.1⟩)
      exact simpleRefl_lt_iff j (w⁻¹ ⟨i.val + 1, by omega⟩) (w⁻¹ ⟨i.val, by omega⟩) h1 h2
    have hR2 : coxeterLen (s * w * t) < coxeterLen (s * w) ↔ coxeterLen (w * t) < coxeterLen w := by
      rw [coxeterLen_mul_simpleRefl_lt_iff, coxeterLen_mul_simpleRefl_lt_iff]
      simp only [Equiv.Perm.mul_apply]
      have h1 : ¬ ((w ⟨j.val + 1, by omega⟩).val = i.val ∧ (w ⟨j.val, by omega⟩).val = i.val + 1) := by
        rintro ⟨ha, hb⟩
        have ha' : (w⁻¹ ⟨i.val, by omega⟩).val = j.val + 1 := by
          have := congrArg (fun y => w⁻¹ y) (Fin.ext ha : w ⟨j.val + 1, by omega⟩ = ⟨i.val, by omega⟩)
          simpa using congrArg Fin.val this.symm
        have hb' : (w⁻¹ ⟨i.val + 1, by omega⟩).val = j.val := by
          have := congrArg (fun y => w⁻¹ y) (Fin.ext hb : w ⟨j.val, by omega⟩ = ⟨i.val + 1, by omega⟩)
          simpa using congrArg Fin.val this.symm
        exact hnotpair (Or.inr ⟨ha', hb'⟩)
      have h2 : ¬ ((w ⟨j.val + 1, by omega⟩).val = i.val + 1 ∧ (w ⟨j.val, by omega⟩).val = i.val) := by
        rintro ⟨ha, hb⟩
        have ha' : (w⁻¹ ⟨i.val, by omega⟩).val = j.val := by
          have := congrArg (fun y => w⁻¹ y) (Fin.ext hb : w ⟨j.val, by omega⟩ = ⟨i.val, by omega⟩)
          simpa using congrArg Fin.val this.symm
        have hb' : (w⁻¹ ⟨i.val + 1, by omega⟩).val = j.val + 1 := by
          have := congrArg (fun y => w⁻¹ y) (Fin.ext ha : w ⟨j.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩)
          simpa using congrArg Fin.val this.symm
        exact hnotpair (Or.inl ⟨ha', hb'⟩)
      exact simpleRefl_lt_iff i (w ⟨j.val + 1, by omega⟩) (w ⟨j.val, by omega⟩) h1 h2
    unfold heckeLeftGen heckeRightGen
    change (if coxeterLen (s * w) < coxeterLen w then
        (if coxeterLen (s * w * t) < coxeterLen (s * w) then
            a (s * w * t) + (Polynomial.X - 1) * a (s * w)
          else Polynomial.X * a (s * w * t)) +
        (Polynomial.X - 1) *
          (if coxeterLen (w * t) < coxeterLen w then
            a (w * t) + (Polynomial.X - 1) * a w
          else Polynomial.X * a (w * t))
      else
        Polynomial.X *
          (if coxeterLen (s * w * t) < coxeterLen (s * w) then
            a (s * w * t) + (Polynomial.X - 1) * a (s * w)
          else Polynomial.X * a (s * w * t))) =
      (if coxeterLen (w * t) < coxeterLen w then
        (if coxeterLen (s * (w * t)) < coxeterLen (w * t) then
            a (s * (w * t)) + (Polynomial.X - 1) * a (w * t)
          else Polynomial.X * a (s * (w * t))) +
        (Polynomial.X - 1) *
          (if coxeterLen (s * w) < coxeterLen w then
            a (s * w) + (Polynomial.X - 1) * a w
          else Polynomial.X * a (s * w))
      else
        Polynomial.X *
          (if coxeterLen (s * (w * t)) < coxeterLen (w * t) then
            a (s * (w * t)) + (Polynomial.X - 1) * a (w * t)
          else Polynomial.X * a (s * (w * t))))
    by_cases hL : coxeterLen (s * w) < coxeterLen w <;>
    by_cases hR : coxeterLen (w * t) < coxeterLen w
    · rw [if_pos hL, if_pos (hR2.mpr hR), if_pos hR, if_pos hR, if_pos (hL2.mpr hL), if_pos hL, hst_assoc]
      ring
    · rw [if_pos hL, if_neg (mt hR2.mp hR), if_neg hR, if_neg hR, if_pos (hL2.mpr hL), hst_assoc]
      ring
    · rw [if_neg hL, if_pos (hR2.mpr hR), if_pos hR, if_neg (mt hL2.mp hL), if_neg hL, hst_assoc]
      ring
    · rw [if_neg hL, if_neg (mt hR2.mp hR), if_neg hR, if_neg (mt hL2.mp hL), hst_assoc]

private lemma heckeLeftGen_heckeBasis_of_gt {n : ℕ} (i : Fin (n - 1)) (y : Equiv.Perm (Fin n))
    (hgt : coxeterLen y < coxeterLen (simpleRefl i * y)) :
    heckeLeftGen i (heckeBasis y) = heckeBasis (simpleRefl i * y) := by
  funext w
  unfold heckeLeftGen heckeBasis
  by_cases hw : w = simpleRefl i * y
  · subst hw
    have hsw : simpleRefl i * (simpleRefl i * y) = y := by
      rw [← mul_assoc, simpleRefl_mul_self, one_mul]
    have hne : simpleRefl i * y ≠ y := fun h => ne_of_lt hgt (by rw [h])
    simp [hsw, hgt, hne]
  · have hsw_ne : simpleRefl i * w ≠ y := by
      intro h
      apply hw
      calc w = simpleRefl i * (simpleRefl i * w) := by rw [← mul_assoc, simpleRefl_mul_self, one_mul]
        _ = simpleRefl i * y := by rw [h]
    by_cases hwy : w = y
    · subst hwy
      have hnot : ¬ (coxeterLen (simpleRefl i * w) < coxeterLen w) := not_lt_of_gt hgt
      simp [hnot, hsw_ne, hw]
    · by_cases hlt : coxeterLen (simpleRefl i * w) < coxeterLen w
      · simp [hlt, hsw_ne, hwy, hw]
      · simp [hlt, hsw_ne, hw]

private lemma heckeLeftGen_heckeBasis_of_lt {n : ℕ} (i : Fin (n - 1)) (y : Equiv.Perm (Fin n))
    (hlt : coxeterLen (simpleRefl i * y) < coxeterLen y) :
    heckeLeftGen i (heckeBasis y) =
      fun w => (Polynomial.X - 1) * heckeBasis y w +
        Polynomial.X * heckeBasis (simpleRefl i * y) w := by
  funext w
  unfold heckeLeftGen heckeBasis
  by_cases hw : w = y
  · subst hw
    have hne : simpleRefl i * w ≠ w := fun h => ne_of_lt hlt (by rw [h])
    simp [hlt, hne, Ne.symm hne]
  · by_cases hsw : w = simpleRefl i * y
    · subst hsw
      have hmul : simpleRefl i * (simpleRefl i * y) = y := by
        rw [← mul_assoc, simpleRefl_mul_self, one_mul]
      have hnot : ¬ (coxeterLen y < coxeterLen (simpleRefl i * y)) := not_lt_of_gt hlt
      simp [hmul, hnot, hw]
    · have hsw_ne : simpleRefl i * w ≠ y := by
        intro h
        apply hsw
        calc w = simpleRefl i * (simpleRefl i * w) := by rw [← mul_assoc, simpleRefl_mul_self, one_mul]
          _ = simpleRefl i * y := by rw [h]
      by_cases hlt' : coxeterLen (simpleRefl i * w) < coxeterLen w
      · simp [hlt', hsw_ne, hw, hsw]
      · simp [hlt', hsw_ne, hw, hsw]

private lemma heckeRightGen_heckeBasis_of_gt {n : ℕ} (j : Fin (n - 1)) (y : Equiv.Perm (Fin n))
    (hgt : coxeterLen y < coxeterLen (y * simpleRefl j)) :
    heckeRightGen j (heckeBasis y) = heckeBasis (y * simpleRefl j) := by
  funext w
  unfold heckeRightGen heckeBasis
  by_cases hw : w = y * simpleRefl j
  · subst hw
    have hws : y * simpleRefl j * simpleRefl j = y := by
      rw [mul_assoc, simpleRefl_mul_self, mul_one]
    have hne : y * simpleRefl j ≠ y := fun h => ne_of_lt hgt (by rw [h])
    simp [hws, hgt, hne]
  · have hws_ne : w * simpleRefl j ≠ y := by
      intro h
      apply hw
      calc w = w * simpleRefl j * simpleRefl j := by rw [mul_assoc, simpleRefl_mul_self, mul_one]
        _ = y * simpleRefl j := by rw [h]
    by_cases hwy : w = y
    · subst hwy
      have hnot : ¬ (coxeterLen (w * simpleRefl j) < coxeterLen w) := not_lt_of_gt hgt
      simp [hnot, hws_ne, hw]
    · by_cases hlt : coxeterLen (w * simpleRefl j) < coxeterLen w
      · simp [hlt, hws_ne, hwy, hw]
      · simp [hlt, hws_ne, hw]

private lemma heckeRightGen_heckeBasis_of_lt {n : ℕ} (j : Fin (n - 1)) (y : Equiv.Perm (Fin n))
    (hlt : coxeterLen (y * simpleRefl j) < coxeterLen y) :
    heckeRightGen j (heckeBasis y) =
      fun w => (Polynomial.X - 1) * heckeBasis y w +
        Polynomial.X * heckeBasis (y * simpleRefl j) w := by
  funext w
  unfold heckeRightGen heckeBasis
  by_cases hw : w = y
  · subst hw
    have hne : w * simpleRefl j ≠ w := fun h => ne_of_lt hlt (by rw [h])
    simp [hlt, hne, Ne.symm hne]
  · by_cases hws : w = y * simpleRefl j
    · subst hws
      have hmul : y * simpleRefl j * simpleRefl j = y := by
        rw [mul_assoc, simpleRefl_mul_self, mul_one]
      have hnot : ¬ (coxeterLen y < coxeterLen (y * simpleRefl j)) := not_lt_of_gt hlt
      simp [hmul, hnot, hw]
    · have hws_ne : w * simpleRefl j ≠ y := by
        intro h
        apply hws
        calc w = w * simpleRefl j * simpleRefl j := by rw [mul_assoc, simpleRefl_mul_self, mul_one]
          _ = y * simpleRefl j := by rw [h]
      by_cases hlt' : coxeterLen (w * simpleRefl j) < coxeterLen w
      · simp [hlt', hws_ne, hw, hws]
      · simp [hlt', hws_ne, hw, hws]

private lemma heckeLeftAction_comm_right {n : ℕ} (j : Fin (n - 1))
    (x : Equiv.Perm (Fin n)) (b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeLeftAction x (heckeRightGen j b) = heckeRightGen j (heckeLeftAction x b) := by
  have h : ∀ (k : ℕ) (x : Equiv.Perm (Fin n)), coxeterLen x = k →
      heckeLeftAction x (heckeRightGen j b) = heckeRightGen j (heckeLeftAction x b) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x hx
      rw [heckeLeftAction, heckeLeftAction]
      cases hdesc : firstLeftDescent x with
      | none => rfl
      | some i =>
        dsimp only
        have hlt : coxeterLen (simpleRefl i * x) < k := by
          rw [← hx]
          exact firstLeftDescent_lt hdesc
        rw [ih _ hlt (simpleRefl i * x) rfl]
        funext w
        exact heckeLeftGen_heckeRightGen_comm i j _ w
  exact h (coxeterLen x) x rfl

private lemma heckeLeftAction_basis_one {n : ℕ} (x : Equiv.Perm (Fin n)) :
    heckeLeftAction x (heckeBasis 1) = heckeBasis x := by
  have h : ∀ (k : ℕ) (x : Equiv.Perm (Fin n)), coxeterLen x = k →
      heckeLeftAction x (heckeBasis 1) = heckeBasis x := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x hx
      rw [heckeLeftAction]
      cases hdesc : firstLeftDescent x with
      | none =>
        have hx1 : x = 1 := (firstLeftDescent_eq_none_iff x).mp hdesc
        rw [hx1]
      | some i =>
        dsimp only
        have hlt : coxeterLen (simpleRefl i * x) < coxeterLen x := firstLeftDescent_lt hdesc
        rw [ih _ (hx ▸ hlt) (simpleRefl i * x) rfl]
        have hgt : coxeterLen (simpleRefl i * x) < coxeterLen (simpleRefl i * (simpleRefl i * x)) := by
          rw [← mul_assoc, simpleRefl_mul_self, one_mul]
          exact hlt
        rw [heckeLeftGen_heckeBasis_of_gt i (simpleRefl i * x) hgt, ← mul_assoc,
          simpleRefl_mul_self, one_mul]
  exact h (coxeterLen x) x rfl

private lemma heckeMul_heckeBasis_left {n : ℕ} (x : Equiv.Perm (Fin n))
    (b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeMul (heckeBasis x) b = heckeLeftAction x b := by
  funext z
  unfold heckeMul heckeBasis
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [hy]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

private lemma heckeMul_simpleRefl_left {n : ℕ} (i : Fin (n - 1))
    (b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeMul (heckeBasis (simpleRefl i)) b = heckeLeftGen i b := by
  rw [heckeMul_heckeBasis_left, heckeLeftAction, firstLeftDescent_simpleRefl]
  dsimp only
  rw [simpleRefl_mul_self, heckeLeftAction, (firstLeftDescent_eq_none_iff 1).mpr rfl]

private lemma heckeMul_simpleRefl_right {n : ℕ} (y : Equiv.Perm (Fin n)) (j : Fin (n - 1)) :
    heckeMul (heckeBasis y) (heckeBasis (simpleRefl j)) = heckeRightGen j (heckeBasis y) := by
  have h1 : heckeBasis (simpleRefl j) = heckeRightGen j (heckeBasis 1) := by
    have hgt : coxeterLen (1 : Equiv.Perm (Fin n)) < coxeterLen (1 * simpleRefl j) := by
      simp [coxeterLen_one, coxeterLen_simpleRefl]
    simpa using (heckeRightGen_heckeBasis_of_gt j 1 hgt).symm
  rw [heckeMul_heckeBasis_left, h1, heckeLeftAction_comm_right, heckeLeftAction_basis_one]

private lemma trace_conj_eq_len {n : ℕ}
    (τ : (Equiv.Perm (Fin n) → Polynomial ℤ) → Polynomial ℤ) (hτ : IsHeckeTrace τ)
    (i : Fin (n - 1)) (w : Equiv.Perm (Fin n))
    (hlen : coxeterLen (simpleRefl i * w * simpleRefl i) = coxeterLen w) :
    τ (heckeBasis (simpleRefl i * w * simpleRefl i)) = τ (heckeBasis w) := by
  have hsy : simpleRefl i * (simpleRefl i * w) = w := by
    rw [← mul_assoc, simpleRefl_mul_self, one_mul]
  have hcomm : τ (heckeMul (heckeBasis (simpleRefl i)) (heckeBasis (simpleRefl i * w))) =
      τ (heckeMul (heckeBasis (simpleRefl i * w)) (heckeBasis (simpleRefl i))) := hτ.2.2 _ _
  rw [heckeMul_simpleRefl_left, heckeMul_simpleRefl_right] at hcomm
  rcases coxeterLen_simpleRefl_mul_dichotomy i w with hlt | hgt
  · have h1 : coxeterLen (simpleRefl i * w) < coxeterLen (simpleRefl i * (simpleRefl i * w)) := by
      rw [hsy]; omega
    have h2 : coxeterLen (simpleRefl i * w) < coxeterLen (simpleRefl i * w * simpleRefl i) := by
      rw [hlen]; omega
    rw [heckeLeftGen_heckeBasis_of_gt i (simpleRefl i * w) h1,
      heckeRightGen_heckeBasis_of_gt i (simpleRefl i * w) h2, hsy] at hcomm
    exact hcomm.symm
  · have h1 : coxeterLen (simpleRefl i * (simpleRefl i * w)) < coxeterLen (simpleRefl i * w) := by
      rw [hsy]; omega
    have h2 : coxeterLen (simpleRefl i * w * simpleRefl i) < coxeterLen (simpleRefl i * w) := by
      rw [hlen]; omega
    rw [heckeLeftGen_heckeBasis_of_lt i (simpleRefl i * w) h1,
      heckeRightGen_heckeBasis_of_lt i (simpleRefl i * w) h2, hsy] at hcomm
    rw [hτ.1, hτ.2.1, hτ.2.1, hτ.1, hτ.2.1, hτ.2.1] at hcomm
    have hX : Polynomial.X * τ (heckeBasis w) =
        Polynomial.X * τ (heckeBasis (simpleRefl i * w * simpleRefl i)) :=
      add_left_cancel hcomm
    exact (mul_left_cancel₀ Polynomial.X_ne_zero hX).symm

private lemma trace_conj_lt_len {n : ℕ}
    (τ : (Equiv.Perm (Fin n) → Polynomial ℤ) → Polynomial ℤ) (hτ : IsHeckeTrace τ)
    (i : Fin (n - 1)) (w : Equiv.Perm (Fin n))
    (hlt : coxeterLen (simpleRefl i * w * simpleRefl i) < coxeterLen w) :
    τ (heckeBasis w) =
      (Polynomial.X - 1) * τ (heckeBasis (simpleRefl i * w)) +
        Polynomial.X * τ (heckeBasis (simpleRefl i * w * simpleRefl i)) := by
  have hsy : simpleRefl i * (simpleRefl i * w) = w := by
    rw [← mul_assoc, simpleRefl_mul_self, one_mul]
  have hy_lt : coxeterLen (simpleRefl i * w) < coxeterLen w := by
    rcases coxeterLen_simpleRefl_mul_dichotomy i w with h1 | h2
    · omega
    · rcases coxeterLen_mul_simpleRefl_dichotomy (simpleRefl i * w) i with h3 | h4 <;> omega
  have hys_lt : coxeterLen (simpleRefl i * w * simpleRefl i) < coxeterLen (simpleRefl i * w) := by
    rcases coxeterLen_simpleRefl_mul_dichotomy i w with h1 | h2
    · rcases coxeterLen_mul_simpleRefl_dichotomy (simpleRefl i * w) i with h3 | h4 <;> omega
    · omega
  have hcomm : τ (heckeMul (heckeBasis (simpleRefl i)) (heckeBasis (simpleRefl i * w))) =
      τ (heckeMul (heckeBasis (simpleRefl i * w)) (heckeBasis (simpleRefl i))) := hτ.2.2 _ _
  rw [heckeMul_simpleRefl_left, heckeMul_simpleRefl_right] at hcomm
  rw [heckeLeftGen_heckeBasis_of_gt i (simpleRefl i * w) (by rw [hsy]; exact hy_lt),
    heckeRightGen_heckeBasis_of_lt i (simpleRefl i * w) hys_lt, hsy] at hcomm
  rw [hτ.1, hτ.2.1, hτ.2.1] at hcomm
  exact hcomm

private lemma trace_eval_one_conj_simpleRefl {n : ℕ}
    (τ : (Equiv.Perm (Fin n) → Polynomial ℤ) → Polynomial ℤ) (hτ : IsHeckeTrace τ)
    (i : Fin (n - 1)) (w : Equiv.Perm (Fin n)) :
    (τ (heckeBasis (simpleRefl i * w * simpleRefl i))).eval 1 = (τ (heckeBasis w)).eval 1 := by
  rcases lt_trichotomy (coxeterLen (simpleRefl i * w * simpleRefl i)) (coxeterLen w) with
    hlt | heq | hgt
  · have h := trace_conj_lt_len τ hτ i w hlt
    have hev := congrArg (Polynomial.eval 1) h
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, sub_self, zero_mul, zero_add, one_mul] at hev
    exact hev.symm
  · rw [trace_conj_eq_len τ hτ i w heq]
  · let w' := simpleRefl i * w * simpleRefl i
    have hw' : simpleRefl i * w' * simpleRefl i = w := by
      change simpleRefl i * (simpleRefl i * w * simpleRefl i) * simpleRefl i = w
      calc simpleRefl i * (simpleRefl i * w * simpleRefl i) * simpleRefl i
          = (simpleRefl i * simpleRefl i) * w * (simpleRefl i * simpleRefl i) := by
              simp only [mul_assoc]
        _ = w := by rw [simpleRefl_mul_self, one_mul, mul_one]
    have hlt' : coxeterLen (simpleRefl i * w' * simpleRefl i) < coxeterLen w' := by
      rw [hw']; exact hgt
    have h := trace_conj_lt_len τ hτ i w' hlt'
    rw [hw'] at h
    have hev := congrArg (Polynomial.eval 1) h
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, sub_self, zero_mul, zero_add, one_mul] at hev
    exact hev

theorem part2_starkey_geck_pfeiffer_trace :
    ∀ (n : ℕ) (τ : (Equiv.Perm (Fin n) → Polynomial ℤ) → Polynomial ℤ),
      IsHeckeTrace τ →
      (∀ (i : Fin (n - 1)) (w : Equiv.Perm (Fin n)),
        coxeterLen (simpleRefl i * w * simpleRefl i) = coxeterLen w →
        τ (heckeBasis (simpleRefl i * w * simpleRefl i)) = τ (heckeBasis w)) ∧
      (∀ (i : Fin (n - 1)) (w : Equiv.Perm (Fin n)),
        coxeterLen (simpleRefl i * w * simpleRefl i) < coxeterLen w →
        τ (heckeBasis w) =
          (Polynomial.X - 1) * τ (heckeBasis (simpleRefl i * w)) +
            Polynomial.X * τ (heckeBasis (simpleRefl i * w * simpleRefl i))) ∧
      (∀ x w : Equiv.Perm (Fin n),
        (τ (heckeBasis (x * w * x⁻¹))).eval 1 = (τ (heckeBasis w)).eval 1) := by
  intro n τ hτ
  refine ⟨trace_conj_eq_len τ hτ, trace_conj_lt_len τ hτ, ?_⟩
  intro x
  have hind : ∀ (k : ℕ) (x : Equiv.Perm (Fin n)), coxeterLen x = k →
      ∀ w : Equiv.Perm (Fin n),
        (τ (heckeBasis (x * w * x⁻¹))).eval 1 = (τ (heckeBasis w)).eval 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x hx w
      cases hdesc : firstLeftDescent x with
      | none =>
        have hx1 : x = 1 := (firstLeftDescent_eq_none_iff x).mp hdesc
        simp [hx1]
      | some i =>
        have hlt : coxeterLen (simpleRefl i * x) < k := by
          rw [← hx]
          exact firstLeftDescent_lt hdesc
        let y := simpleRefl i * x
        have hconj : x * w * x⁻¹ = simpleRefl i * (y * w * y⁻¹) * simpleRefl i := by
          change x * w * x⁻¹ = simpleRefl i * (simpleRefl i * x * w * (simpleRefl i * x)⁻¹) * simpleRefl i
          rw [mul_inv_rev, simpleRefl_inv]
          calc x * w * x⁻¹ = (simpleRefl i * simpleRefl i) * x * w * x⁻¹ * (simpleRefl i * simpleRefl i) := by
                rw [simpleRefl_mul_self, one_mul, mul_one]
            _ = simpleRefl i * (simpleRefl i * x * w * (x⁻¹ * simpleRefl i)) * simpleRefl i := by
                simp only [mul_assoc]
        rw [hconj, trace_eval_one_conj_simpleRefl τ hτ i (y * w * y⁻¹)]
        exact ih _ hlt y rfl w
  exact hind (coxeterLen x) x rfl

end OMA.S_mo_501070.Part2

end Part2Section

-- ==================== PART 3 ====================
section Part3Section

namespace OMA.S_mo_501070.Part3

open OMA.S_mo_501070

private lemma simpleRefl_mul_self {n : ℕ} (i : Fin (n - 1)) :
    simpleRefl i * simpleRefl i = 1 :=
  Equiv.swap_mul_self _ _

private lemma simpleRefl_inv {n : ℕ} (i : Fin (n - 1)) :
    (simpleRefl i)⁻¹ = simpleRefl i :=
  Equiv.swap_inv _ _

private lemma simpleRefl_apply_val {n : ℕ} (i : Fin (n - 1)) (x : Fin n) :
    (simpleRefl i x).val =
      if x.val = i.val then i.val + 1
      else if x.val = i.val + 1 then i.val
      else x.val := by
  unfold simpleRefl
  by_cases h1 : x.val = i.val
  · have hx : x = ⟨i.val, by omega⟩ := Fin.ext h1
    rw [if_pos h1, hx, Equiv.swap_apply_left]
  · rw [if_neg h1]
    by_cases h2 : x.val = i.val + 1
    · have hx : x = ⟨i.val + 1, by omega⟩ := Fin.ext h2
      rw [if_pos h2, hx, Equiv.swap_apply_right]
    · rw [if_neg h2]
      have hx1 : x ≠ ⟨i.val, by omega⟩ := fun h => h1 (congrArg Fin.val h)
      have hx2 : x ≠ ⟨i.val + 1, by omega⟩ := fun h => h2 (congrArg Fin.val h)
      rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]

private lemma simpleRefl_comm {n : ℕ} (i j : Fin (n - 1)) (hij : i.val + 2 ≤ j.val) :
    simpleRefl i * simpleRefl j = simpleRefl j * simpleRefl i := by
  ext x
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, simpleRefl_apply_val]
  by_cases h1 : x.val = i.val
  · simp only [h1, ↓reduceIte, show ¬ (i.val = j.val) by omega,
      show ¬ (i.val = j.val + 1) by omega, show ¬ (i.val + 1 = j.val) by omega,
      show ¬ (i.val + 1 = j.val + 1) by omega]
  · by_cases h2 : x.val = i.val + 1
    · simp only [h2, ↓reduceIte, show ¬ (i.val + 1 = i.val) by omega,
        show ¬ (i.val + 1 = j.val) by omega, show ¬ (i.val + 1 = j.val + 1) by omega,
        show ¬ (i.val = j.val) by omega, show ¬ (i.val = j.val + 1) by omega]
    · by_cases h3 : x.val = j.val
      · simp only [h3, ↓reduceIte, show ¬ (j.val = i.val) by omega,
          show ¬ (j.val = i.val + 1) by omega, show ¬ (j.val + 1 = i.val) by omega,
          show ¬ (j.val + 1 = i.val + 1) by omega]
      · by_cases h4 : x.val = j.val + 1
        · simp only [h4, ↓reduceIte, show ¬ (j.val + 1 = j.val) by omega,
            show ¬ (j.val + 1 = i.val) by omega, show ¬ (j.val + 1 = i.val + 1) by omega,
            show ¬ (j.val = i.val) by omega, show ¬ (j.val = i.val + 1) by omega]
        · simp only [h1, h2, h3, h4, ↓reduceIte]

private lemma simpleRefl_braid {n : ℕ} (i j : Fin (n - 1)) (hij : j.val = i.val + 1) :
    simpleRefl i * simpleRefl j * simpleRefl i = simpleRefl j * simpleRefl i * simpleRefl j := by
  ext x
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, simpleRefl_apply_val, hij]
  by_cases h0 : x.val = i.val
  · simp only [h0, ↓reduceIte, show ¬ (i.val = i.val + 1) by omega,
      show ¬ (i.val = i.val + 1 + 1) by omega, show ¬ (i.val + 1 + 1 = i.val) by omega,
      show ¬ (i.val + 1 + 1 = i.val + 1) by omega]
  · by_cases h1 : x.val = i.val + 1
    · simp only [h1, ↓reduceIte, show ¬ (i.val + 1 = i.val) by omega,
        show ¬ (i.val = i.val + 1) by omega, show ¬ (i.val = i.val + 1 + 1) by omega,
        show ¬ (i.val + 1 + 1 = i.val) by omega, show ¬ (i.val + 1 + 1 = i.val + 1) by omega]
    · by_cases h2 : x.val = i.val + 1 + 1
      · simp only [h2, ↓reduceIte, show ¬ (i.val + 1 + 1 = i.val) by omega,
          show ¬ (i.val + 1 + 1 = i.val + 1) by omega, show ¬ (i.val + 1 = i.val) by omega,
          show ¬ (i.val = i.val + 1) by omega, show ¬ (i.val = i.val + 1 + 1) by omega]
      · simp only [h0, h1, h2, ↓reduceIte]

private lemma coxeterLen_simpleRefl_mul_of_lt {n : ℕ} (i : Fin (n - 1)) (w : Equiv.Perm (Fin n))
    (h : w⁻¹ ⟨i.val, by omega⟩ < w⁻¹ ⟨i.val + 1, by omega⟩) :
    coxeterLen (simpleRefl i * w) = coxeterLen w + 1 := by
  unfold coxeterLen
  let a : Fin n := ⟨i.val, by omega⟩
  let b : Fin n := ⟨i.val + 1, by omega⟩
  let p0 : Fin n × Fin n := (w⁻¹ a, w⁻¹ b)
  have hwa : w (w⁻¹ a) = a := w.apply_symm_apply a
  have hwb : w (w⁻¹ b) = b := w.apply_symm_apply b
  have hp0_not : p0 ∉ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, p0, hwa, hwb, not_and, not_lt]
    intro _
    exact Fin.mk_le_mk.mpr (by omega)
  have hset :
      Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ (simpleRefl i * w) p.2 < (simpleRefl i * w) p.1) =
      insert p0 (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1)) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Prod.mk.injEq, p0]
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    have hvu : (simpleRefl i (w v) < simpleRefl i (w u)) ↔
        (simpleRefl i (w v)).val < (simpleRefl i (w u)).val := Iff.rfl
    have hwu : (w v < w u) ↔ (w v).val < (w u).val := Iff.rfl
    rw [hvu, hwu, simpleRefl_apply_val, simpleRefl_apply_val]
    have hu_eq : u = w⁻¹ a ↔ (w u).val = i.val := by
      constructor
      · intro hu; rw [hu, hwa]
      · intro hu; exact (Equiv.eq_symm_apply w).mpr (Fin.ext hu)
    have hv_eq : v = w⁻¹ b ↔ (w v).val = i.val + 1 := by
      constructor
      · intro hv; rw [hv, hwb]
      · intro hv; exact (Equiv.eq_symm_apply w).mpr (Fin.ext hv)
    have huv_ne : u < v → (w u).val ≠ (w v).val := by
      intro huv heq
      exact ne_of_lt huv (w.injective (Fin.ext heq))
    constructor
    · rintro ⟨huv, hlt⟩
      have hne := huv_ne huv
      by_cases h1 : (w u).val = i.val ∧ (w v).val = i.val + 1
      · left
        exact ⟨hu_eq.mpr h1.1, hv_eq.mpr h1.2⟩
      · right
        refine ⟨huv, ?_⟩
        split_ifs at hlt <;> omega
    · rintro (⟨rfl, rfl⟩ | ⟨huv, hlt⟩)
      · refine ⟨h, ?_⟩
        rw [hwa, hwb]
        dsimp only [a, b]
        split_ifs <;> omega
      · refine ⟨huv, ?_⟩
        have hne := huv_ne huv
        have hnot_ab : ¬ ((w v).val = i.val ∧ (w u).val = i.val + 1) := by
          rintro ⟨hv1, hu1⟩
          have hv2 : v = w⁻¹ a := (Equiv.eq_symm_apply w).mpr (Fin.ext hv1)
          have hu2 : u = w⁻¹ b := (Equiv.eq_symm_apply w).mpr (Fin.ext hu1)
          rw [hu2, hv2] at huv
          exact not_lt_of_gt h huv
        split_ifs <;> omega
  rw [hset, Finset.card_insert_of_notMem hp0_not]

private lemma coxeterLen_simpleRefl_mul_of_gt {n : ℕ} (i : Fin (n - 1)) (w : Equiv.Perm (Fin n))
    (h : w⁻¹ ⟨i.val + 1, by omega⟩ < w⁻¹ ⟨i.val, by omega⟩) :
    coxeterLen (simpleRefl i * w) + 1 = coxeterLen w := by
  have h' : (simpleRefl i * w)⁻¹ ⟨i.val, by omega⟩ < (simpleRefl i * w)⁻¹ ⟨i.val + 1, by omega⟩ := by
    simp only [mul_inv_rev, simpleRefl_inv, Equiv.Perm.coe_mul, Function.comp_apply]
    have h1 : simpleRefl i ⟨i.val, by omega⟩ = ⟨i.val + 1, by omega⟩ := by
      apply Fin.ext; rw [simpleRefl_apply_val]; simp
    have h2 : simpleRefl i ⟨i.val + 1, by omega⟩ = ⟨i.val, by omega⟩ := by
      apply Fin.ext; rw [simpleRefl_apply_val]; simp
    rw [h1, h2]
    exact h
  have hlen := coxeterLen_simpleRefl_mul_of_lt i (simpleRefl i * w) h'
  rw [← mul_assoc, simpleRefl_mul_self, one_mul] at hlen
  exact hlen.symm

private lemma coxeterLen_simpleRefl_mul_lt_iff {n : ℕ} (i : Fin (n - 1)) (w : Equiv.Perm (Fin n)) :
    coxeterLen (simpleRefl i * w) < coxeterLen w ↔
      w⁻¹ ⟨i.val + 1, by omega⟩ < w⁻¹ ⟨i.val, by omega⟩ := by
  have hne : w⁻¹ ⟨i.val + 1, by omega⟩ ≠ w⁻¹ ⟨i.val, by omega⟩ := by
    intro h
    have := congrArg Fin.val (w⁻¹.injective h)
    dsimp only at this
    omega
  constructor
  · intro hlt
    rcases lt_or_gt_of_ne hne with h | h
    · exact h
    · have := coxeterLen_simpleRefl_mul_of_lt i w h
      omega
  · intro h
    have := coxeterLen_simpleRefl_mul_of_gt i w h
    omega

private lemma coxeterLen_simpleRefl_mul_eq_add_one {n : ℕ} (i : Fin (n - 1)) (w : Equiv.Perm (Fin n))
    (h : ¬ coxeterLen (simpleRefl i * w) < coxeterLen w) :
    coxeterLen (simpleRefl i * w) = coxeterLen w + 1 := by
  have hne : w⁻¹ ⟨i.val + 1, by omega⟩ ≠ w⁻¹ ⟨i.val, by omega⟩ := by
    intro heq
    have := congrArg Fin.val (w⁻¹.injective heq)
    dsimp only at this
    omega
  have hlt : w⁻¹ ⟨i.val, by omega⟩ < w⁻¹ ⟨i.val + 1, by omega⟩ := by
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exfalso; exact h ((coxeterLen_simpleRefl_mul_lt_iff i w).mpr h1)
    · exact h1
  exact coxeterLen_simpleRefl_mul_of_lt i w hlt

private lemma coxeterLen_simpleRefl_mul_add_one {n : ℕ} (i : Fin (n - 1)) (w : Equiv.Perm (Fin n))
    (h : coxeterLen (simpleRefl i * w) < coxeterLen w) :
    coxeterLen (simpleRefl i * w) + 1 = coxeterLen w :=
  coxeterLen_simpleRefl_mul_of_gt i w ((coxeterLen_simpleRefl_mul_lt_iff i w).mp h)

private lemma coxeterLen_one {n : ℕ} : coxeterLen (1 : Equiv.Perm (Fin n)) = 0 := by
  unfold coxeterLen
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ h
  exact not_lt_of_gt h.1 h.2

private lemma firstLeftDescent_none_iff {n : ℕ} (w : Equiv.Perm (Fin n)) :
    firstLeftDescent w = none ↔ w = 1 := by
  constructor
  · intro hnone
    have hstep : ∀ (k : ℕ) (hk : k + 1 < n),
        (w⁻¹ ⟨k, by omega⟩).val < (w⁻¹ ⟨k + 1, by omega⟩).val := by
      intro k hk
      let i : Fin (n - 1) := ⟨k, by omega⟩
      have hmem : i ∈ List.finRange (n - 1) := List.mem_finRange i
      have hfalse := List.find?_eq_none.mp hnone i hmem
      have hnotlt : ¬ coxeterLen (simpleRefl i * w) < coxeterLen w := by
        intro hlt
        exact hfalse (decide_eq_true hlt)
      have hne : w⁻¹ ⟨k + 1, by omega⟩ ≠ w⁻¹ ⟨k, by omega⟩ := by
        intro heq
        have := congrArg Fin.val (w⁻¹.injective heq)
        dsimp only at this
        omega
      rcases lt_or_gt_of_ne hne with h1 | h1
      · exfalso; exact hnotlt ((coxeterLen_simpleRefl_mul_lt_iff i w).mpr h1)
      · exact h1
    have hge : ∀ (k : ℕ) (hk : k < n), k ≤ (w⁻¹ ⟨k, hk⟩).val := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hstep k hk
        omega
    have hle : ∀ (d : ℕ) (k : ℕ) (hk : k < n), n - 1 - k = d → (w⁻¹ ⟨k, hk⟩).val ≤ k := by
      intro d
      induction d with
      | zero =>
        intro k hk hd
        have hkn : k = n - 1 := by omega
        have hlt := (w⁻¹ ⟨k, hk⟩).isLt
        omega
      | succ d ih =>
        intro k hk hd
        have hk1 : k + 1 < n := by omega
        have h1 := ih (k + 1) hk1 (by omega)
        have h2 := hstep k hk1
        omega
    have hinv : w⁻¹ = 1 := by
      ext x
      have h1 := hge x.val x.isLt
      have h2 := hle (n - 1 - x.val) x.val x.isLt rfl
      rw [Fin.eta] at h1 h2
      simp only [Equiv.Perm.coe_one, id_eq]
      omega
    exact inv_eq_one.mp hinv
  · rintro rfl
    unfold firstLeftDescent
    rw [List.find?_eq_none]
    intro i _
    rw [coxeterLen_one]
    simp

private lemma firstLeftDescent_some_lt {n : ℕ} {w : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (h : firstLeftDescent w = some i) :
    coxeterLen (simpleRefl i * w) < coxeterLen w := by
  unfold firstLeftDescent at h
  have hmem := List.find?_some (p := fun i => decide (coxeterLen (simpleRefl i * w) < coxeterLen w)) h
  exact of_decide_eq_true hmem

private lemma firstLeftDescent_some_min {n : ℕ} {w : Equiv.Perm (Fin n)} {i j : Fin (n - 1)}
    (h : firstLeftDescent w = some j) (hi : coxeterLen (simpleRefl i * w) < coxeterLen w) :
    j.val ≤ i.val := by
  by_contra hgt
  have hij : i.val < j.val := by omega
  unfold firstLeftDescent at h
  have hlt := List.find?_eq_some_iff_append.mp h
  rcases hlt with ⟨_, xs, ys, hsplit, hno⟩
  have hi_mem : i ∈ xs := by
    have hrange : (List.finRange (n - 1)).length = n - 1 := List.length_finRange
    have hget : ∀ (k : ℕ) (hk : k < (List.finRange (n - 1)).length),
        ((List.finRange (n - 1))[k]'hk).val = k := by
      intro k hk
      simp [List.getElem_finRange]
    have hj_len : xs.length = j.val := by
      have hj_pos : xs.length < (List.finRange (n - 1)).length := by
        rw [hsplit]; simp
      have hj_eq : (List.finRange (n - 1))[xs.length]'hj_pos = j := by
        simp [hsplit]
      have := hget xs.length hj_pos
      rw [hj_eq] at this
      exact this.symm
    have hi_pos : i.val < xs.length := by omega
    have hi_eq : xs[i.val]'hi_pos = i := by
      have hi_pos2 : i.val < (List.finRange (n - 1)).length := by rw [hrange]; exact i.isLt
      have h1 : (List.finRange (n - 1))[i.val]'hi_pos2 = xs[i.val]'hi_pos := by
        simp [hsplit, List.getElem_append_left hi_pos]
      apply Fin.ext
      rw [← h1]
      exact hget i.val hi_pos2
    rw [← hi_eq]
    exact List.getElem_mem hi_pos
  have hfalse := hno i hi_mem
  simp [hi] at hfalse

private noncomputable def heckeScalarChar (n : ℕ) (c : Polynomial ℤ)
    (a : Equiv.Perm (Fin n) → Polynomial ℤ) : Polynomial ℤ :=
  ∑ w : Equiv.Perm (Fin n), a w * c ^ coxeterLen w

private lemma heckeScalarChar_add (n : ℕ) (c : Polynomial ℤ)
    (a b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeScalarChar n c (fun w => a w + b w) =
      heckeScalarChar n c a + heckeScalarChar n c b := by
  unfold heckeScalarChar
  simp_rw [add_mul, Finset.sum_add_distrib]

private lemma heckeScalarChar_smul (n : ℕ) (c r : Polynomial ℤ)
    (a : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeScalarChar n c (fun w => r * a w) = r * heckeScalarChar n c a := by
  unfold heckeScalarChar
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  ring

private lemma heckeScalarChar_heckeLeftGen (n : ℕ) (c : Polynomial ℤ)
    (hc : c * c = (Polynomial.X - 1) * c + Polynomial.X)
    (i : Fin (n - 1)) (b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeScalarChar n c (heckeLeftGen i b) = c * heckeScalarChar n c b := by
  unfold heckeScalarChar heckeLeftGen
  have hsplit :
      (∑ w : Equiv.Perm (Fin n),
        (if coxeterLen (simpleRefl i * w) < coxeterLen w then
          b (simpleRefl i * w) + (Polynomial.X - 1) * b w
        else Polynomial.X * b (simpleRefl i * w)) * c ^ coxeterLen w) =
      (∑ w : Equiv.Perm (Fin n),
        (if coxeterLen (simpleRefl i * w) < coxeterLen w then
          b (simpleRefl i * w) * c ^ coxeterLen w
        else Polynomial.X * b (simpleRefl i * w) * c ^ coxeterLen w)) +
      (∑ w : Equiv.Perm (Fin n),
        if coxeterLen (simpleRefl i * w) < coxeterLen w then
          (Polynomial.X - 1) * b w * c ^ coxeterLen w
        else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    split_ifs <;> ring
  rw [hsplit]
  have hreindex :
      (∑ w : Equiv.Perm (Fin n),
        if coxeterLen (simpleRefl i * w) < coxeterLen w then
          b (simpleRefl i * w) * c ^ coxeterLen w
        else Polynomial.X * b (simpleRefl i * w) * c ^ coxeterLen w) =
      ∑ w : Equiv.Perm (Fin n),
        if coxeterLen w < coxeterLen (simpleRefl i * w) then
          b w * c ^ coxeterLen (simpleRefl i * w)
        else Polynomial.X * b w * c ^ coxeterLen (simpleRefl i * w) := by
    rw [← Equiv.sum_comp (Equiv.mulLeft (simpleRefl i))]
    apply Finset.sum_congr rfl
    intro w _
    simp only [Equiv.coe_mulLeft, ← mul_assoc, simpleRefl_mul_self, one_mul]
  rw [hreindex, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hlt : coxeterLen (simpleRefl i * w) < coxeterLen w
  · have hnot : ¬ coxeterLen w < coxeterLen (simpleRefl i * w) := not_lt_of_gt hlt
    have hlen := coxeterLen_simpleRefl_mul_add_one i w hlt
    rw [if_neg hnot, if_pos hlt, ← hlen, pow_succ]
    calc
      Polynomial.X * b w * c ^ coxeterLen (simpleRefl i * w) +
          (Polynomial.X - 1) * b w * (c ^ coxeterLen (simpleRefl i * w) * c)
        = b w * c ^ coxeterLen (simpleRefl i * w) * ((Polynomial.X - 1) * c + Polynomial.X) := by ring
      _ = b w * c ^ coxeterLen (simpleRefl i * w) * (c * c) := by rw [← hc]
      _ = c * (b w * (c ^ coxeterLen (simpleRefl i * w) * c)) := by ring
  · have hlen := coxeterLen_simpleRefl_mul_eq_add_one i w hlt
    have hgt : coxeterLen w < coxeterLen (simpleRefl i * w) := by omega
    rw [if_pos hgt, if_neg hlt, hlen, pow_succ]
    ring

private lemma heckeScalarChar_heckeLeftAction (n : ℕ) (c : Polynomial ℤ)
    (hc : c * c = (Polynomial.X - 1) * c + Polynomial.X)
    (x : Equiv.Perm (Fin n)) (b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeScalarChar n c (heckeLeftAction x b) = c ^ coxeterLen x * heckeScalarChar n c b := by
  induction hlen : coxeterLen x using Nat.strong_induction_on generalizing x with
  | h k ih =>
    unfold heckeLeftAction
    split
    · rename_i hnone
      have hx1 : x = 1 := (firstLeftDescent_none_iff x).mp hnone
      subst hx1
      rw [← hlen, coxeterLen_one, pow_zero, one_mul]
    · rename_i i hsome
      have hlt : coxeterLen (simpleRefl i * x) < coxeterLen x := firstLeftDescent_some_lt hsome
      have hstep := coxeterLen_simpleRefl_mul_add_one i x hlt
      rw [heckeScalarChar_heckeLeftGen n c hc i]
      rw [ih (coxeterLen (simpleRefl i * x)) (by omega) (simpleRefl i * x) rfl]
      rw [← hlen, ← hstep, pow_succ]
      ring

private lemma heckeScalarChar_heckeMul (n : ℕ) (c : Polynomial ℤ)
    (hc : c * c = (Polynomial.X - 1) * c + Polynomial.X)
    (a b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeScalarChar n c (heckeMul a b) = heckeScalarChar n c a * heckeScalarChar n c b := by
  unfold heckeScalarChar heckeMul
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ x : Equiv.Perm (Fin n),
      (∑ z : Equiv.Perm (Fin n), a x * heckeLeftAction x b z * c ^ coxeterLen z) =
        a x * c ^ coxeterLen x * ∑ w : Equiv.Perm (Fin n), b w * c ^ coxeterLen w := by
    intro x
    have h1 : (∑ z : Equiv.Perm (Fin n), a x * heckeLeftAction x b z * c ^ coxeterLen z) =
        a x * heckeScalarChar n c (heckeLeftAction x b) := by
      unfold heckeScalarChar
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring
    rw [h1, heckeScalarChar_heckeLeftAction n c hc x b]
    unfold heckeScalarChar
    ring
  simp_rw [hinner]

private lemma isHeckeTrace_heckeScalarChar (n : ℕ) (c : Polynomial ℤ)
    (hc : c * c = (Polynomial.X - 1) * c + Polynomial.X) :
    IsHeckeTrace (heckeScalarChar n c) := by
  refine ⟨heckeScalarChar_add n c, heckeScalarChar_smul n c, ?_⟩
  intro a b
  rw [heckeScalarChar_heckeMul n c hc a b, heckeScalarChar_heckeMul n c hc b a, mul_comm]

private lemma mul_evalGenWord {n d : ℕ}
    (G : Fin (n - 1) → Matrix (Fin d) (Fin d) (Polynomial ℤ))
    (hquad : ∀ i : Fin (n - 1),
      G i * G i = ((Polynomial.X : Polynomial ℤ) - 1) • G i + (Polynomial.X : Polynomial ℤ) • 1)
    (hcomm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → G i * G j = G j * G i)
    (hbraid : ∀ i j : Fin (n - 1), j.val = i.val + 1 → G i * G j * G i = G j * G i * G j)
    (w : Equiv.Perm (Fin n)) (i : Fin (n - 1)) :
    G i * evalGenWord G w =
      if coxeterLen (simpleRefl i * w) < coxeterLen w then
        ((Polynomial.X : Polynomial ℤ) - 1) • evalGenWord G w +
          (Polynomial.X : Polynomial ℤ) • evalGenWord G (simpleRefl i * w)
      else
        evalGenWord G (simpleRefl i * w) := by
  induction hlen : coxeterLen w using Nat.strong_induction_on generalizing w i with
  | h k ih =>
    rw [← hlen]
    by_cases hlt : coxeterLen (simpleRefl i * w) < coxeterLen w
    · rw [if_pos hlt]
      let u := simpleRefl i * w
      have hu_lt : coxeterLen u < k := by dsimp only [u]; omega
      have hsu : simpleRefl i * u = w := by simp [u, ← mul_assoc, simpleRefl_mul_self]
      have hnot : ¬ coxeterLen (simpleRefl i * u) < coxeterLen u := by rw [hsu]; omega
      have hrec := ih (coxeterLen u) hu_lt u i rfl
      rw [if_neg hnot, hsu] at hrec
      calc
        G i * evalGenWord G w = G i * (G i * evalGenWord G u) := by rw [hrec]
        _ = (G i * G i) * evalGenWord G u := by rw [mul_assoc]
        _ = (((Polynomial.X : Polynomial ℤ) - 1) • G i +
              (Polynomial.X : Polynomial ℤ) • 1) * evalGenWord G u := by rw [hquad i]
        _ = ((Polynomial.X : Polynomial ℤ) - 1) • (G i * evalGenWord G u) +
              (Polynomial.X : Polynomial ℤ) • evalGenWord G u := by
              rw [add_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul]
        _ = ((Polynomial.X : Polynomial ℤ) - 1) • evalGenWord G w +
              (Polynomial.X : Polynomial ℤ) • evalGenWord G (simpleRefl i * w) := by
              rw [hrec]
    · rw [if_neg hlt]
      let v := simpleRefl i * w
      have hvl : coxeterLen v = coxeterLen w + 1 := coxeterLen_simpleRefl_mul_eq_add_one i w hlt
      have hsv : simpleRefl i * v = w := by simp [v, ← mul_assoc, simpleRefl_mul_self]
      have hi_desc_v : coxeterLen (simpleRefl i * v) < coxeterLen v := by rw [hsv]; omega
      cases hdesc : firstLeftDescent v with
      | none =>
        exfalso
        have hv1 : v = 1 := (firstLeftDescent_none_iff v).mp hdesc
        rw [hv1, coxeterLen_one] at hi_desc_v
        omega
      | some j =>
        have hj_desc_v : coxeterLen (simpleRefl j * v) < coxeterLen v :=
          firstLeftDescent_some_lt hdesc
        have hj_le_i : j.val ≤ i.val := firstLeftDescent_some_min hdesc hi_desc_v
        have heval_v : evalGenWord G v = G j * evalGenWord G (simpleRefl j * v) := by
          conv_lhs => unfold evalGenWord
          rw [hdesc]
        by_cases hji : j = i
        · subst hji
          rw [heval_v, hsv]
        · by_cases hfar : j.val + 2 ≤ i.val
          · have hcomm_s : simpleRefl j * simpleRefl i = simpleRefl i * simpleRefl j :=
              simpleRefl_comm j i hfar
            have hj_desc_w : coxeterLen (simpleRefl j * w) < coxeterLen w := by
              rw [coxeterLen_simpleRefl_mul_lt_iff] at hj_desc_v ⊢
              have hvinv : v⁻¹ = w⁻¹ * simpleRefl i := by
                simp [v, mul_inv_rev, simpleRefl_inv]
              rw [hvinv] at hj_desc_v
              have h1 : simpleRefl i ⟨j.val, by omega⟩ = ⟨j.val, by omega⟩ := by
                apply Fin.ext; rw [simpleRefl_apply_val]; dsimp only; split_ifs <;> omega
              have h2 : simpleRefl i ⟨j.val + 1, by omega⟩ = ⟨j.val + 1, by omega⟩ := by
                apply Fin.ext; rw [simpleRefl_apply_val]; dsimp only; split_ifs <;> omega
              simpa only [Equiv.Perm.coe_mul, Function.comp_apply, h1, h2] using hj_desc_v
            let u := simpleRefl j * w
            have hu_len : coxeterLen u + 1 = coxeterLen w :=
              coxeterLen_simpleRefl_mul_add_one j w hj_desc_w
            have hu_lt : coxeterLen u < k := by omega
            have hsu_j : simpleRefl j * u = w := by simp [u, ← mul_assoc, simpleRefl_mul_self]
            have hsu_i : simpleRefl i * u = simpleRefl j * v := by
              simp [u, v, ← mul_assoc, hcomm_s]
            have hnot_j : ¬ coxeterLen (simpleRefl j * u) < coxeterLen u := by
              rw [hsu_j]; omega
            have hjv_len : coxeterLen (simpleRefl j * v) + 1 = coxeterLen v :=
              coxeterLen_simpleRefl_mul_add_one j v hj_desc_v
            have hnot_i : ¬ coxeterLen (simpleRefl i * u) < coxeterLen u := by
              rw [hsu_i]; omega
            have hrec_j := ih (coxeterLen u) hu_lt u j rfl
            rw [if_neg hnot_j, hsu_j] at hrec_j
            have hrec_i := ih (coxeterLen u) hu_lt u i rfl
            rw [if_neg hnot_i, hsu_i] at hrec_i
            calc
              G i * evalGenWord G w = G i * (G j * evalGenWord G u) := by rw [hrec_j]
              _ = (G i * G j) * evalGenWord G u := by rw [mul_assoc]
              _ = (G j * G i) * evalGenWord G u := by rw [hcomm j i hfar]
              _ = G j * (G i * evalGenWord G u) := by rw [mul_assoc]
              _ = G j * evalGenWord G (simpleRefl j * v) := by rw [hrec_i]
              _ = evalGenWord G v := heval_v.symm
          · have hij : i.val = j.val + 1 := by
              have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
              omega
            have hi_inv_v : v⁻¹ ⟨j.val + 2, by omega⟩ < v⁻¹ ⟨j.val + 1, by omega⟩ := by
              have := (coxeterLen_simpleRefl_mul_lt_iff i v).mp hi_desc_v
              simpa only [hij] using this
            have hj_inv_v : v⁻¹ ⟨j.val + 1, by omega⟩ < v⁻¹ ⟨j.val, by omega⟩ :=
              (coxeterLen_simpleRefl_mul_lt_iff j v).mp hj_desc_v
            have hinv_trans : v⁻¹ ⟨j.val + 2, by omega⟩ < v⁻¹ ⟨j.val, by omega⟩ :=
              lt_trans hi_inv_v hj_inv_v
            have hj_desc_w : coxeterLen (simpleRefl j * w) < coxeterLen w := by
              rw [coxeterLen_simpleRefl_mul_lt_iff]
              have hwinv : w⁻¹ = v⁻¹ * simpleRefl i := by
                rw [← hsv]; simp [mul_inv_rev, simpleRefl_inv]
              rw [hwinv]
              have h1 : simpleRefl i ⟨j.val, by omega⟩ = ⟨j.val, by omega⟩ := by
                apply Fin.ext; rw [simpleRefl_apply_val]; dsimp only; split_ifs <;> omega
              have h2 : simpleRefl i ⟨j.val + 1, by omega⟩ = ⟨j.val + 2, by omega⟩ := by
                apply Fin.ext; rw [simpleRefl_apply_val]; dsimp only; split_ifs <;> omega
              simpa only [Equiv.Perm.coe_mul, Function.comp_apply, h1, h2] using hinv_trans
            let w₁ := simpleRefl j * w
            have hw₁_len : coxeterLen w₁ + 1 = coxeterLen w :=
              coxeterLen_simpleRefl_mul_add_one j w hj_desc_w
            have hi_desc_w₁ : coxeterLen (simpleRefl i * w₁) < coxeterLen w₁ := by
              rw [coxeterLen_simpleRefl_mul_lt_iff]
              have hw₁inv : w₁⁻¹ = v⁻¹ * simpleRefl i * simpleRefl j := by
                simp [w₁, ← hsv, mul_inv_rev, simpleRefl_inv, mul_assoc]
              rw [hw₁inv]
              have h1 : simpleRefl i (simpleRefl j ⟨i.val + 1, by omega⟩) = ⟨j.val + 1, by omega⟩ := by
                apply Fin.ext; simp only [simpleRefl_apply_val]; split_ifs <;> omega
              have h2 : simpleRefl i (simpleRefl j ⟨i.val, by omega⟩) = ⟨j.val, by omega⟩ := by
                apply Fin.ext; simp only [simpleRefl_apply_val]; split_ifs <;> omega
              simpa only [Equiv.Perm.coe_mul, Function.comp_apply, h1, h2] using hj_inv_v
            let u := simpleRefl i * w₁
            have hu_len : coxeterLen u + 1 = coxeterLen w₁ :=
              coxeterLen_simpleRefl_mul_add_one i w₁ hi_desc_w₁
            let v₁ := simpleRefl j * v
            have hv₁_len : coxeterLen v₁ + 1 = coxeterLen v :=
              coxeterLen_simpleRefl_mul_add_one j v hj_desc_v
            have hi_desc_v₁ : coxeterLen (simpleRefl i * v₁) < coxeterLen v₁ := by
              rw [coxeterLen_simpleRefl_mul_lt_iff]
              have hv₁inv : v₁⁻¹ = v⁻¹ * simpleRefl j := by
                simp [v₁, mul_inv_rev, simpleRefl_inv]
              rw [hv₁inv]
              have h1 : simpleRefl j ⟨i.val + 1, by omega⟩ = ⟨j.val + 2, by omega⟩ := by
                apply Fin.ext; simp only [simpleRefl_apply_val]; split_ifs <;> omega
              have h2 : simpleRefl j ⟨i.val, by omega⟩ = ⟨j.val, by omega⟩ := by
                apply Fin.ext; simp only [simpleRefl_apply_val]; split_ifs <;> omega
              simpa only [Equiv.Perm.coe_mul, Function.comp_apply, h1, h2] using hinv_trans
            let v₂ := simpleRefl i * v₁
            have hv₂_len : coxeterLen v₂ + 1 = coxeterLen v₁ :=
              coxeterLen_simpleRefl_mul_add_one i v₁ hi_desc_v₁
            have hsu_i : simpleRefl i * u = w₁ := by
              simp [u, ← mul_assoc, simpleRefl_mul_self]
            have hsw₁_j : simpleRefl j * w₁ = w := by
              simp [w₁, ← mul_assoc, simpleRefl_mul_self]
            have hsu_j : simpleRefl j * u = v₂ := by
              have hbr := simpleRefl_braid j i hij
              have hbr2 : simpleRefl j * (simpleRefl i * (simpleRefl j * (simpleRefl i * v))) =
                  simpleRefl i * (simpleRefl j * v) := by
                calc
                  simpleRefl j * (simpleRefl i * (simpleRefl j * (simpleRefl i * v)))
                    = (simpleRefl j * simpleRefl i * simpleRefl j) * (simpleRefl i * v) := by
                        simp [mul_assoc]
                  _ = (simpleRefl i * simpleRefl j * simpleRefl i) * (simpleRefl i * v) := by
                        rw [hbr]
                  _ = simpleRefl i * simpleRefl j * ((simpleRefl i * simpleRefl i) * v) := by
                        simp [mul_assoc]
                  _ = simpleRefl i * (simpleRefl j * v) := by
                        rw [simpleRefl_mul_self, one_mul, mul_assoc]
              simpa only [u, w₁, v₂, v₁, ← hsv] using hbr2
            have hsv₂_i : simpleRefl i * v₂ = v₁ := by
              simp [v₂, ← mul_assoc, simpleRefl_mul_self]
            have hrec1 := ih (coxeterLen u) (by omega) u i rfl
            rw [if_neg (by rw [hsu_i]; omega), hsu_i] at hrec1
            have hrec2 := ih (coxeterLen w₁) (by omega) w₁ j rfl
            rw [if_neg (by rw [hsw₁_j]; omega), hsw₁_j] at hrec2
            have hrec3 := ih (coxeterLen u) (by omega) u j rfl
            rw [if_neg (by rw [hsu_j]; omega), hsu_j] at hrec3
            have hrec4 := ih (coxeterLen v₂) (by omega) v₂ i rfl
            rw [if_neg (by rw [hsv₂_i]; omega), hsv₂_i] at hrec4
            calc
              G i * evalGenWord G w = G i * (G j * evalGenWord G w₁) := by rw [hrec2]
              _ = G i * (G j * (G i * evalGenWord G u)) := by rw [hrec1]
              _ = (G i * G j * G i) * evalGenWord G u := by simp [mul_assoc]
              _ = (G j * G i * G j) * evalGenWord G u := by rw [(hbraid j i hij).symm]
              _ = G j * (G i * (G j * evalGenWord G u)) := by simp [mul_assoc]
              _ = G j * (G i * evalGenWord G v₂) := by rw [hrec3]
              _ = G j * evalGenWord G v₁ := by rw [hrec4]
              _ = evalGenWord G v := heval_v.symm

private lemma evalGenRep_heckeLeftGen {n d : ℕ}
    (G : Fin (n - 1) → Matrix (Fin d) (Fin d) (Polynomial ℤ))
    (hquad : ∀ i : Fin (n - 1),
      G i * G i = ((Polynomial.X : Polynomial ℤ) - 1) • G i + (Polynomial.X : Polynomial ℤ) • 1)
    (hcomm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → G i * G j = G j * G i)
    (hbraid : ∀ i j : Fin (n - 1), j.val = i.val + 1 → G i * G j * G i = G j * G i * G j)
    (i : Fin (n - 1)) (b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    evalGenRep G (heckeLeftGen i b) = G i * evalGenRep G b := by
  unfold evalGenRep heckeLeftGen
  have hsplit :
      (∑ w : Equiv.Perm (Fin n),
        (if coxeterLen (simpleRefl i * w) < coxeterLen w then
          b (simpleRefl i * w) + (Polynomial.X - 1) * b w
        else Polynomial.X * b (simpleRefl i * w)) • evalGenWord G w) =
      (∑ w : Equiv.Perm (Fin n),
        if coxeterLen (simpleRefl i * w) < coxeterLen w then
          b (simpleRefl i * w) • evalGenWord G w
        else (Polynomial.X * b (simpleRefl i * w)) • evalGenWord G w) +
      (∑ w : Equiv.Perm (Fin n),
        if coxeterLen (simpleRefl i * w) < coxeterLen w then
          ((Polynomial.X - 1) * b w) • evalGenWord G w
        else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    split_ifs
    · rw [add_smul]
    · rw [add_zero]
  rw [hsplit]
  have hreindex :
      (∑ w : Equiv.Perm (Fin n),
        if coxeterLen (simpleRefl i * w) < coxeterLen w then
          b (simpleRefl i * w) • evalGenWord G w
        else (Polynomial.X * b (simpleRefl i * w)) • evalGenWord G w) =
      ∑ w : Equiv.Perm (Fin n),
        if coxeterLen w < coxeterLen (simpleRefl i * w) then
          b w • evalGenWord G (simpleRefl i * w)
        else (Polynomial.X * b w) • evalGenWord G (simpleRefl i * w) := by
    rw [← Equiv.sum_comp (Equiv.mulLeft (simpleRefl i))]
    apply Finset.sum_congr rfl
    intro w _
    simp only [Equiv.coe_mulLeft, ← mul_assoc, simpleRefl_mul_self, one_mul]
  rw [hreindex, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [Matrix.mul_smul, mul_evalGenWord G hquad hcomm hbraid w i]
  by_cases hlt : coxeterLen (simpleRefl i * w) < coxeterLen w
  · have hnot : ¬ coxeterLen w < coxeterLen (simpleRefl i * w) := not_lt_of_gt hlt
    rw [if_neg hnot, if_pos hlt, if_pos hlt, smul_add, smul_smul, smul_smul, add_comm]
    congr 2 <;> ring
  · have hlen := coxeterLen_simpleRefl_mul_eq_add_one i w hlt
    have hgt : coxeterLen w < coxeterLen (simpleRefl i * w) := by omega
    rw [if_pos hgt, if_neg hlt, if_neg hlt, add_zero]

private lemma evalGenRep_heckeLeftAction {n d : ℕ}
    (G : Fin (n - 1) → Matrix (Fin d) (Fin d) (Polynomial ℤ))
    (hquad : ∀ i : Fin (n - 1),
      G i * G i = ((Polynomial.X : Polynomial ℤ) - 1) • G i + (Polynomial.X : Polynomial ℤ) • 1)
    (hcomm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → G i * G j = G j * G i)
    (hbraid : ∀ i j : Fin (n - 1), j.val = i.val + 1 → G i * G j * G i = G j * G i * G j)
    (x : Equiv.Perm (Fin n)) (b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    evalGenRep G (heckeLeftAction x b) = evalGenWord G x * evalGenRep G b := by
  induction hlen : coxeterLen x using Nat.strong_induction_on generalizing x with
  | h k ih =>
    conv_lhs => unfold heckeLeftAction
    conv_rhs => unfold evalGenWord
    split
    · rw [one_mul]
    · rename_i i hsome
      have hlt : coxeterLen (simpleRefl i * x) < coxeterLen x := firstLeftDescent_some_lt hsome
      rw [evalGenRep_heckeLeftGen G hquad hcomm hbraid i]
      rw [ih (coxeterLen (simpleRefl i * x)) (by omega) (simpleRefl i * x) rfl, mul_assoc]

private lemma evalGenRep_heckeBasis {n d : ℕ}
    (G : Fin (n - 1) → Matrix (Fin d) (Fin d) (Polynomial ℤ))
    (w : Equiv.Perm (Fin n)) :
    evalGenRep G (heckeBasis w) = evalGenWord G w := by
  unfold evalGenRep heckeBasis
  rw [Finset.sum_eq_single w]
  · simp
  · intro x _ hne
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ w) h

private lemma isHeckeRep_evalGenRep {n d : ℕ}
    (G : Fin (n - 1) → Matrix (Fin d) (Fin d) (Polynomial ℤ))
    (hquad : ∀ i : Fin (n - 1),
      G i * G i = ((Polynomial.X : Polynomial ℤ) - 1) • G i + (Polynomial.X : Polynomial ℤ) • 1)
    (hcomm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → G i * G j = G j * G i)
    (hbraid : ∀ i j : Fin (n - 1), j.val = i.val + 1 → G i * G j * G i = G j * G i * G j) :
    IsHeckeRep (evalGenRep G) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [evalGenRep_heckeBasis]
    unfold evalGenWord
    have hnone : firstLeftDescent (1 : Equiv.Perm (Fin n)) = none :=
      (firstLeftDescent_none_iff 1).mpr rfl
    rw [hnone]
  · intro a b
    unfold evalGenRep
    simp_rw [add_smul, Finset.sum_add_distrib]
  · intro c a
    unfold evalGenRep
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [mul_smul]
  · intro a b
    unfold evalGenRep heckeMul
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    have h1 : (∑ z : Equiv.Perm (Fin n), (a x * heckeLeftAction x b z) • evalGenWord G z) =
        a x • evalGenRep G (heckeLeftAction x b) := by
      unfold evalGenRep
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro z _
      rw [mul_smul]
    rw [h1, evalGenRep_heckeLeftAction G hquad hcomm hbraid x b, Matrix.smul_mul]
    rfl

private lemma qPermGen_apply_i {n : ℕ} (i : Fin (n - 1)) {r c : Fin n} (hr : r.val = i.val) :
    qPermGen i r c = if c.val = i.val + 1 then Polynomial.X else 0 := by
  unfold qPermGen
  by_cases hc0 : c.val = i.val
  · simp [hr, hc0]
  · by_cases hc1 : c.val = i.val + 1
    · simp [hr, hc1]
    · have hrc : r ≠ c := fun h => hc0 (by rw [← h]; exact hr)
      simp [hr, hc0, hc1, hrc]

private lemma qPermGen_apply_i1 {n : ℕ} (i : Fin (n - 1)) {r c : Fin n} (hr : r.val = i.val + 1) :
    qPermGen i r c =
      if c.val = i.val then 1
      else if c.val = i.val + 1 then Polynomial.X - 1
      else 0 := by
  unfold qPermGen
  by_cases hc0 : c.val = i.val
  · simp [hr, hc0]
  · by_cases hc1 : c.val = i.val + 1
    · simp [hr, hc1]
    · have hrc : r ≠ c := fun h => hc1 (by rw [← h]; exact hr)
      simp [hr, hc0, hc1, hrc]

private lemma qPermGen_apply_other {n : ℕ} (i : Fin (n - 1)) {r c : Fin n}
    (hr0 : r.val ≠ i.val) (hr1 : r.val ≠ i.val + 1) :
    qPermGen i r c = if r = c then Polynomial.X else 0 := by
  unfold qPermGen
  simp [hr0, hr1]

private lemma qPermGen_mul_apply {n : ℕ} (i : Fin (n - 1))
    (M : Matrix (Fin n) (Fin n) (Polynomial ℤ)) (r c : Fin n) :
    (qPermGen i * M) r c =
      if r.val = i.val then
        Polynomial.X * M ⟨i.val + 1, by omega⟩ c
      else if r.val = i.val + 1 then
        M ⟨i.val, by omega⟩ c + (Polynomial.X - 1) * M ⟨i.val + 1, by omega⟩ c
      else
        Polynomial.X * M r c := by
  rw [Matrix.mul_apply]
  let a : Fin n := ⟨i.val, by omega⟩
  let b : Fin n := ⟨i.val + 1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have := congrArg Fin.val h
    dsimp only [a, b] at this
    omega
  split_ifs with h1 h2
  · rw [Finset.sum_eq_single b]
    · rw [qPermGen_apply_i i h1]
      simp [b]
    · intro k _ hkb
      rw [qPermGen_apply_i i h1]
      have hkne : k.val ≠ i.val + 1 := fun h => hkb (Fin.ext h)
      simp [hkne]
    · intro h; exact absurd (Finset.mem_univ b) h
  · have hsum : (∑ k : Fin n, qPermGen i r k * M k c) =
        qPermGen i r a * M a c + qPermGen i r b * M b c := by
      have hmem : a ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ a
      have hmem2 : b ∈ (Finset.univ.erase a : Finset (Fin n)) :=
        Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
      rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem2]
      have hzero : ∑ k ∈ (Finset.univ.erase a).erase b, qPermGen i r k * M k c = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hkb : k ≠ b := (Finset.mem_erase.mp hk).1
        have hka : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hka' : k.val ≠ i.val := fun h => hka (Fin.ext h)
        have hkb' : k.val ≠ i.val + 1 := fun h => hkb (Fin.ext h)
        rw [qPermGen_apply_i1 i h2]
        simp [hka', hkb']
      rw [hzero, add_zero]
    rw [hsum, qPermGen_apply_i1 i h2, qPermGen_apply_i1 i h2]
    simp [a, b]
  · rw [Finset.sum_eq_single r]
    · rw [qPermGen_apply_other i h1 h2]
      simp
    · intro k _ hkr
      rw [qPermGen_apply_other i h1 h2]
      simp [hkr.symm]
    · intro h; exact absurd (Finset.mem_univ r) h

private lemma qPermGen_mul_apply_i {n : ℕ} (i : Fin (n - 1))
    (M : Matrix (Fin n) (Fin n) (Polynomial ℤ)) {r : Fin n} (c : Fin n) (hr : r.val = i.val) :
    (qPermGen i * M) r c = Polynomial.X * M ⟨i.val + 1, by omega⟩ c := by
  rw [qPermGen_mul_apply, if_pos hr]

private lemma qPermGen_mul_apply_i1 {n : ℕ} (i : Fin (n - 1))
    (M : Matrix (Fin n) (Fin n) (Polynomial ℤ)) {r : Fin n} (c : Fin n) (hr : r.val = i.val + 1) :
    (qPermGen i * M) r c =
      M ⟨i.val, by omega⟩ c + (Polynomial.X - 1) * M ⟨i.val + 1, by omega⟩ c := by
  rw [qPermGen_mul_apply, if_neg (by omega), if_pos hr]

private lemma qPermGen_mul_apply_other {n : ℕ} (i : Fin (n - 1))
    (M : Matrix (Fin n) (Fin n) (Polynomial ℤ)) {r : Fin n} (c : Fin n)
    (hr0 : r.val ≠ i.val) (hr1 : r.val ≠ i.val + 1) :
    (qPermGen i * M) r c = Polynomial.X * M r c := by
  rw [qPermGen_mul_apply, if_neg hr0, if_neg hr1]

private lemma qPermGen_quad {n : ℕ} (i : Fin (n - 1)) :
    qPermGen i * qPermGen i =
      ((Polynomial.X : Polynomial ℤ) - 1) • qPermGen i + (Polynomial.X : Polynomial ℤ) • 1 := by
  apply Matrix.ext
  intro r c
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases h1 : r.val = i.val
  · rw [qPermGen_mul_apply_i i _ c h1, qPermGen_apply_i1 i rfl, qPermGen_apply_i i h1]
    by_cases hc0 : c.val = i.val
    · have hrc : r = c := Fin.ext (by omega)
      simp only [hc0, hrc, show ¬ (i.val = i.val + 1) by omega, ↓reduceIte]
      ring
    · have hrc : r ≠ c := fun h => hc0 (by rw [← h]; exact h1)
      by_cases hc1 : c.val = i.val + 1
      · simp only [hc1, hrc, show ¬ (i.val + 1 = i.val) by omega, ↓reduceIte]
        ring
      · simp only [hc0, hc1, hrc, ↓reduceIte]
        ring
  · by_cases h2 : r.val = i.val + 1
    · rw [qPermGen_mul_apply_i1 i _ c h2, qPermGen_apply_i i rfl, qPermGen_apply_i1 i rfl,
        qPermGen_apply_i1 i h2]
      by_cases hc0 : c.val = i.val
      · have hrc : r ≠ c := fun h => h1 (by rw [h]; exact hc0)
        simp only [hc0, hrc, show ¬ (i.val = i.val + 1) by omega, ↓reduceIte]
        ring
      · by_cases hc1 : c.val = i.val + 1
        · have hrc : r = c := Fin.ext (by omega)
          simp only [hc1, hrc, show ¬ (i.val + 1 = i.val) by omega, ↓reduceIte]
          ring
        · have hrc : r ≠ c := fun h => hc1 (by rw [← h]; exact h2)
          simp only [hc0, hc1, hrc, ↓reduceIte]
          ring
    · rw [qPermGen_mul_apply_other i _ c h1 h2, qPermGen_apply_other i h1 h2]
      by_cases hrc : r = c
      · simp only [hrc, ↓reduceIte]
        ring
      · simp only [hrc, ↓reduceIte]
        ring

private lemma qPermGen_comm {n : ℕ} (i j : Fin (n - 1)) (hij : i.val + 2 ≤ j.val) :
    qPermGen i * qPermGen j = qPermGen j * qPermGen i := by
  apply Matrix.ext
  intro r c
  by_cases hri : r.val = i.val
  · rw [qPermGen_mul_apply_i i _ c hri,
      qPermGen_mul_apply_other j _ c (by omega) (by omega),
      qPermGen_apply_other j (by dsimp only; omega) (by dsimp only; omega),
      qPermGen_apply_i i hri]
    by_cases hc : c.val = i.val + 1
    · have h1 : (⟨i.val + 1, by omega⟩ : Fin n) = c := Fin.ext hc.symm
      simp [hc, h1]
    · have h1 : (⟨i.val + 1, by omega⟩ : Fin n) ≠ c := fun h => hc (congrArg Fin.val h).symm
      simp [hc, h1]
  · by_cases hri1 : r.val = i.val + 1
    · rw [qPermGen_mul_apply_i1 i _ c hri1,
        qPermGen_mul_apply_other j _ c (by omega) (by omega),
        qPermGen_apply_other j (by dsimp only; omega) (by dsimp only; omega),
        qPermGen_apply_other j (by dsimp only; omega) (by dsimp only; omega),
        qPermGen_apply_i1 i hri1]
      by_cases hc0 : c.val = i.val
      · have h1 : (⟨i.val, by omega⟩ : Fin n) = c := Fin.ext hc0.symm
        have h2 : (⟨i.val + 1, by omega⟩ : Fin n) ≠ c := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        simp [hc0, h1, h2]
      · by_cases hc1 : c.val = i.val + 1
        · have h1 : (⟨i.val, by omega⟩ : Fin n) ≠ c := fun h => hc0 (congrArg Fin.val h).symm
          have h2 : (⟨i.val + 1, by omega⟩ : Fin n) = c := Fin.ext hc1.symm
          simp only [hc1, h1, h2, show ¬ (i.val + 1 = i.val) by omega, ↓reduceIte]
          ring
        · have h1 : (⟨i.val, by omega⟩ : Fin n) ≠ c := fun h => hc0 (congrArg Fin.val h).symm
          have h2 : (⟨i.val + 1, by omega⟩ : Fin n) ≠ c := fun h => hc1 (congrArg Fin.val h).symm
          simp [hc0, hc1, h1, h2]
    · by_cases hrj : r.val = j.val
      · rw [qPermGen_mul_apply_other i _ c hri hri1,
          qPermGen_mul_apply_i j _ c hrj,
          qPermGen_apply_i j hrj,
          qPermGen_apply_other i (by dsimp only; omega) (by dsimp only; omega)]
        by_cases hc : c.val = j.val + 1
        · have h1 : (⟨j.val + 1, by omega⟩ : Fin n) = c := Fin.ext hc.symm
          simp [hc, h1]
        · have h1 : (⟨j.val + 1, by omega⟩ : Fin n) ≠ c := fun h => hc (congrArg Fin.val h).symm
          simp [hc, h1]
      · by_cases hrj1 : r.val = j.val + 1
        · rw [qPermGen_mul_apply_other i _ c hri hri1,
            qPermGen_mul_apply_i1 j _ c hrj1,
            qPermGen_apply_i1 j hrj1,
            qPermGen_apply_other i (by dsimp only; omega) (by dsimp only; omega),
            qPermGen_apply_other i (by dsimp only; omega) (by dsimp only; omega)]
          by_cases hc0 : c.val = j.val
          · have h1 : (⟨j.val, by omega⟩ : Fin n) = c := Fin.ext hc0.symm
            have h2 : (⟨j.val + 1, by omega⟩ : Fin n) ≠ c := fun h => by
              have := congrArg Fin.val h; dsimp only at this; omega
            simp [hc0, h1, h2]
          · by_cases hc1 : c.val = j.val + 1
            · have h1 : (⟨j.val, by omega⟩ : Fin n) ≠ c := fun h => hc0 (congrArg Fin.val h).symm
              have h2 : (⟨j.val + 1, by omega⟩ : Fin n) = c := Fin.ext hc1.symm
              simp only [hc1, h1, h2, show ¬ (j.val + 1 = j.val) by omega, ↓reduceIte]
              ring
            · have h1 : (⟨j.val, by omega⟩ : Fin n) ≠ c := fun h => hc0 (congrArg Fin.val h).symm
              have h2 : (⟨j.val + 1, by omega⟩ : Fin n) ≠ c := fun h => hc1 (congrArg Fin.val h).symm
              simp [hc0, hc1, h1, h2]
        · rw [qPermGen_mul_apply_other i _ c hri hri1,
            qPermGen_mul_apply_other j _ c hrj hrj1,
            qPermGen_apply_other j hrj hrj1,
            qPermGen_apply_other i hri hri1]

private lemma qPermGen_braid {n : ℕ} (i j : Fin (n - 1)) (hij : j.val = i.val + 1) :
    qPermGen i * qPermGen j * qPermGen i = qPermGen j * qPermGen i * qPermGen j := by
  apply Matrix.ext
  intro r c
  rw [mul_assoc, mul_assoc]
  by_cases h0 : r.val = i.val
  · rw [qPermGen_mul_apply_i i _ c h0,
      qPermGen_mul_apply_i j _ c (by dsimp only; omega),
      qPermGen_apply_other i (by dsimp only; omega) (by dsimp only; omega),
      qPermGen_mul_apply_other j _ c (by omega) (by omega),
      qPermGen_mul_apply_i i _ c h0,
      qPermGen_apply_i j (by dsimp only; omega)]
    by_cases hc2 : c.val = j.val + 1
    · have h2c : (⟨j.val + 1, by omega⟩ : Fin n) = c := Fin.ext hc2.symm
      simp only [hc2, h2c, ↓reduceIte]
    · have h2c : (⟨j.val + 1, by omega⟩ : Fin n) ≠ c := fun h => hc2 (congrArg Fin.val h).symm
      simp [hc2, h2c]
  · by_cases h1 : r.val = i.val + 1
    · rw [qPermGen_mul_apply_i1 i _ c h1,
        qPermGen_mul_apply_other j _ c (by dsimp only; omega) (by dsimp only; omega),
        qPermGen_mul_apply_i j _ c (by dsimp only; omega),
        qPermGen_apply_i i rfl,
        qPermGen_apply_other i (by dsimp only; omega) (by dsimp only; omega),
        qPermGen_mul_apply_i j _ c (by omega),
        qPermGen_mul_apply_other i _ c (by dsimp only; omega) (by dsimp only; omega),
        qPermGen_apply_i1 j rfl]
      by_cases hc0 : c.val = i.val
      · have h2c : (⟨j.val + 1, by omega⟩ : Fin n) ≠ c := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        simp only [h2c, show ¬ (c.val = i.val + 1) by omega,
          show ¬ (c.val = j.val) by omega, show ¬ (c.val = j.val + 1) by omega, ↓reduceIte]
        ring
      · by_cases hc1 : c.val = i.val + 1
        · have h2c : (⟨j.val + 1, by omega⟩ : Fin n) ≠ c := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          simp only [h2c, ↓reduceIte]
          simp only [hc1, hij, ↓reduceIte]
          ring
        · by_cases hc2 : c.val = j.val + 1
          · have h2c : (⟨j.val + 1, by omega⟩ : Fin n) = c := Fin.ext hc2.symm
            simp only [h2c, ↓reduceIte]
            simp only [hc2, hij, show ¬ (i.val + 1 + 1 = i.val + 1) by omega, ↓reduceIte]
            ring
          · have h2c : (⟨j.val + 1, by omega⟩ : Fin n) ≠ c := fun h => hc2 (congrArg Fin.val h).symm
            simp [hc1, hc2, h2c, show ¬ (c.val = j.val) by omega]
    · by_cases h2 : r.val = j.val + 1
      · rw [qPermGen_mul_apply_other i _ c h0 h1,
          qPermGen_mul_apply_i1 j _ c h2,
          qPermGen_apply_i1 i (by dsimp only; omega),
          qPermGen_apply_other i (by dsimp only; omega) (by dsimp only; omega),
          qPermGen_mul_apply_i1 j _ c h2,
          qPermGen_mul_apply_i1 i _ c (by dsimp only; omega),
          qPermGen_mul_apply_other i _ c (by dsimp only; omega) (by dsimp only; omega),
          qPermGen_apply_other j (by dsimp only; omega) (by dsimp only; omega),
          qPermGen_apply_i j (by dsimp only; omega),
          qPermGen_apply_i1 j rfl]
        by_cases hc0 : c.val = i.val
        · have h0c : (⟨i.val, by omega⟩ : Fin n) = c := Fin.ext hc0.symm
          have h2c : (⟨j.val + 1, by omega⟩ : Fin n) ≠ c := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          simp only [h2c, ↓reduceIte]
          simp only [hc0, h0c, hij, show ¬ (i.val = i.val + 1) by omega,
            show ¬ (i.val = i.val + 1 + 1) by omega, ↓reduceIte]
          ring
        · by_cases hc1 : c.val = i.val + 1
          · have h0c : (⟨i.val, by omega⟩ : Fin n) ≠ c := fun h => hc0 (congrArg Fin.val h).symm
            have h2c : (⟨j.val + 1, by omega⟩ : Fin n) ≠ c := fun h => by
              have := congrArg Fin.val h; dsimp only at this; omega
            simp only [h2c, ↓reduceIte]
            simp only [hc1, h0c, hij, show ¬ (i.val + 1 = i.val) by omega,
              show ¬ (i.val + 1 = i.val + 1 + 1) by omega, ↓reduceIte]
            ring
          · by_cases hc2 : c.val = j.val + 1
            · have h0c : (⟨i.val, by omega⟩ : Fin n) ≠ c := fun h => hc0 (congrArg Fin.val h).symm
              have h2c : (⟨j.val + 1, by omega⟩ : Fin n) = c := Fin.ext hc2.symm
              simp only [h2c, ↓reduceIte]
              simp only [hc2, h0c, hij, show ¬ (i.val + 1 + 1 = i.val) by omega,
                show ¬ (i.val + 1 + 1 = i.val + 1) by omega, ↓reduceIte]
              ring
            · have h0c : (⟨i.val, by omega⟩ : Fin n) ≠ c := fun h => hc0 (congrArg Fin.val h).symm
              have h2c : (⟨j.val + 1, by omega⟩ : Fin n) ≠ c := fun h => hc2 (congrArg Fin.val h).symm
              simp [hc0, hc1, hc2, h0c, h2c, show ¬ (c.val = j.val) by omega]
      · rw [qPermGen_mul_apply_other i _ c h0 h1,
          qPermGen_mul_apply_other j _ c (by omega) h2,
          qPermGen_apply_other i h0 h1,
          qPermGen_mul_apply_other j _ c (by omega) h2,
          qPermGen_mul_apply_other i _ c h0 h1,
          qPermGen_apply_other j (by omega) h2]

private lemma isHeckeRep_qPermRep (n : ℕ) : IsHeckeRep (qPermRep n) :=
  isHeckeRep_evalGenRep (qPermGen (n := n)) qPermGen_quad qPermGen_comm qPermGen_braid

private lemma isHeckeTrace_heckeStdChar (n : ℕ) : IsHeckeTrace (heckeStdChar n) := by
  have hrep := isHeckeRep_qPermRep n
  have htriv : IsHeckeTrace (heckeTrivChar n) :=
    isHeckeTrace_heckeScalarChar n Polynomial.X (by ring)
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    unfold heckeStdChar
    rw [hrep.2.1 a b, Matrix.trace_add, htriv.1 a b]
    ring
  · intro c a
    unfold heckeStdChar
    rw [hrep.2.2.1 c a, Matrix.trace_smul, smul_eq_mul, htriv.2.1 c a]
    ring
  · intro a b
    unfold heckeStdChar
    rw [hrep.2.2.2 a b, hrep.2.2.2 b a, Matrix.trace_mul_comm, htriv.2.2 a b]

private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (x : ℤ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]

private lemma neg_one_pow_coxeterLen_eq_sign {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (-1 : ℤ) ^ coxeterLen w = (Equiv.Perm.sign w : ℤ) := by
  induction hlen : coxeterLen w using Nat.strong_induction_on generalizing w with
  | h k ih =>
    cases hdesc : firstLeftDescent w with
    | none =>
      have hw1 : w = 1 := (firstLeftDescent_none_iff w).mp hdesc
      subst hw1
      rw [← hlen, coxeterLen_one]
      simp
    | some i =>
      have hlt : coxeterLen (simpleRefl i * w) < coxeterLen w := firstLeftDescent_some_lt hdesc
      have hstep := coxeterLen_simpleRefl_mul_add_one i w hlt
      have hrec := ih (coxeterLen (simpleRefl i * w)) (by omega) (simpleRefl i * w) rfl
      have hsgn : Equiv.Perm.sign (simpleRefl i) = -1 := by
        unfold simpleRefl
        apply Equiv.Perm.sign_swap
        intro h
        have := congrArg Fin.val h
        dsimp only at this
        omega
      have hw_eq : w = simpleRefl i * (simpleRefl i * w) := by
        rw [← mul_assoc, simpleRefl_mul_self, one_mul]
      rw [← hlen, ← hstep, pow_succ, hrec]
      conv_rhs => rw [hw_eq, map_mul, hsgn]
      simp [mul_comm]

private lemma eval_one_qPermGen_mul {n : ℕ} (i : Fin (n - 1))
    (M : Matrix (Fin n) (Fin n) (Polynomial ℤ)) (r c : Fin n) :
    ((qPermGen i * M) r c).eval 1 = (M (simpleRefl i r) c).eval 1 := by
  rw [qPermGen_mul_apply]
  split_ifs with h1 h2
  · have hr : simpleRefl i r = ⟨i.val + 1, by omega⟩ := by
      apply Fin.ext; rw [simpleRefl_apply_val]; simp [h1]
    rw [hr, Polynomial.eval_mul, Polynomial.eval_X, one_mul]
  · have hr : simpleRefl i r = ⟨i.val, by omega⟩ := by
      apply Fin.ext; rw [simpleRefl_apply_val, if_neg h1, if_pos h2]
    rw [hr, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, sub_self, zero_mul, add_zero]
  · have hr : simpleRefl i r = r := by
      apply Fin.ext; rw [simpleRefl_apply_val, if_neg h1, if_neg h2]
    rw [hr, Polynomial.eval_mul, Polynomial.eval_X, one_mul]

private lemma eval_one_evalGenWord_qPermGen {n : ℕ} (w : Equiv.Perm (Fin n)) (r c : Fin n) :
    (evalGenWord (qPermGen (n := n)) w r c).eval 1 = if r = w c then 1 else 0 := by
  induction hlen : coxeterLen w using Nat.strong_induction_on generalizing w r with
  | h k ih =>
    cases hdesc : firstLeftDescent w with
    | none =>
      have hw1 : w = 1 := (firstLeftDescent_none_iff w).mp hdesc
      subst hw1
      conv_lhs => unfold evalGenWord
      rw [hdesc]
      simp only [Matrix.one_apply, Equiv.Perm.coe_one, id_eq]
      by_cases hrc : r = c <;> simp [hrc]
    | some i =>
      have hlt : coxeterLen (simpleRefl i * w) < coxeterLen w := firstLeftDescent_some_lt hdesc
      conv_lhs => unfold evalGenWord
      rw [hdesc, eval_one_qPermGen_mul]
      rw [ih (coxeterLen (simpleRefl i * w)) (by omega) (simpleRefl i * w) (simpleRefl i r) rfl]
      have hiff : simpleRefl i r = (simpleRefl i * w) c ↔ r = w c := by
        simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        constructor
        · intro h
          exact (simpleRefl i).injective h
        · intro h
          rw [h]
      simp only [hiff]

theorem part3_all_n_hecke_lifts :
    ∀ n : ℕ,
      IsHeckeTrace (heckeTrivChar n) ∧
      IsHeckeTrace (heckeSignChar n) ∧
      IsHeckeRep (qPermRep n) ∧
      IsHeckeTrace (heckeStdChar n) ∧
      (∀ w : Equiv.Perm (Fin n),
        (heckeTrivChar n (heckeBasis w)).eval 1 = 1 ∧
        (heckeSignChar n (heckeBasis w)).eval 1 = (Equiv.Perm.sign w : ℤ)) ∧
      (2 ≤ n → ∀ w : Equiv.Perm (Fin n),
        (heckeStdChar n (heckeBasis w)).eval 1 =
          ((Finset.univ.filter (fun x : Fin n => w x = x)).card : ℤ) - 1) := by
  intro n
  have htriv : IsHeckeTrace (heckeTrivChar n) :=
    isHeckeTrace_heckeScalarChar n Polynomial.X (by ring)
  have hsign : IsHeckeTrace (heckeSignChar n) :=
    isHeckeTrace_heckeScalarChar n (-1) (by ring)
  have htriv_basis : ∀ w : Equiv.Perm (Fin n),
      (heckeTrivChar n (heckeBasis w)).eval 1 = 1 := by
    intro w
    unfold heckeTrivChar heckeBasis
    rw [Finset.sum_eq_single w]
    · simp
    · intro x _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ w) h
  refine ⟨htriv, hsign, isHeckeRep_qPermRep n, isHeckeTrace_heckeStdChar n, ?_, ?_⟩
  · intro w
    refine ⟨htriv_basis w, ?_⟩
    unfold heckeSignChar heckeBasis
    rw [Finset.sum_eq_single w]
    · simp only [↓reduceIte, one_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one]
      exact neg_one_pow_coxeterLen_eq_sign w
    · intro x _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ w) h
  · intro _ w
    unfold heckeStdChar qPermRep
    rw [Polynomial.eval_sub, evalGenRep_heckeBasis, htriv_basis w]
    unfold Matrix.trace Matrix.diag
    rw [eval_finset_sum]
    have hsum : (∑ x : Fin n, (evalGenWord (qPermGen (n := n)) w x x).eval 1) =
        ((Finset.univ.filter (fun x : Fin n => w x = x)).card : ℤ) := by
      have hterm : ∀ x : Fin n,
          (evalGenWord (qPermGen (n := n)) w x x).eval 1 = if w x = x then (1 : ℤ) else 0 := by
        intro x
        rw [eval_one_evalGenWord_qPermGen]
        simp only [eq_comm]
      simp_rw [hterm]
      rw [Finset.sum_boole]
    rw [hsum]

end OMA.S_mo_501070.Part3

end Part3Section

-- ==================== PART 4 ====================
section Part4Section

namespace OMA.S_mo_501070.Part4

open OMA.S_mo_501070

/-! ### Part 1: `q = 1` specialization of `ramMNChar` to `classicalMNChar` -/

private lemma eval_list_sum (l : List (Polynomial ℤ)) (x : ℤ) :
    l.sum.eval x = (l.map (fun p => p.eval x)).sum := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    simp only [List.sum_cons, List.map_cons, Polynomial.eval_add, ih]

private lemma ramMNChar_eval_one (lam μ : List ℕ) :
    (ramMNChar lam μ).eval 1 = classicalMNChar lam μ := by
  induction μ generalizing lam with
  | nil =>
    unfold ramMNChar classicalMNChar
    split_ifs <;> simp
  | cons m rest ih =>
    unfold ramMNChar classicalMNChar
    rw [eval_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro nu _
    simp only [Function.comp_apply]
    by_cases hbs : isBrokenBorderStrip lam nu = true
    · rw [if_pos hbs, hbs]
      set ll := stripLegLen lam nu
      set cc := stripCompCount lam nu
      by_cases hcc1 : cc = 1
      · simp only [hcc1, Nat.le_refl, beq_self_eq_true, Bool.and_self, ↓reduceIte, Nat.sub_self,
          pow_zero, mul_one, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg,
          Polynomial.eval_one, Polynomial.eval_X, one_pow, ih]
      · have hbeq : (cc == 1) = false := beq_false_of_ne hcc1
        simp only [hbeq, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hle : 1 ≤ cc
        · rw [if_pos hle]
          have hpos : 0 < cc - 1 := by omega
          simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_one, sub_self, zero_pow (Nat.ne_of_gt hpos),
            mul_zero, zero_mul]
        · rw [if_neg hle, Polynomial.eval_zero]
    · have hbs' : isBrokenBorderStrip lam nu = false := Bool.eq_false_iff.mpr hbs
      simp only [hbs', Bool.false_eq_true, Bool.false_and, ↓reduceIte, Polynomial.eval_zero]

/-! ### Part 2: General list and `subPartitions` helpers -/

private lemma flatMap_range_single {α : Type*} (N i : ℕ) (hi : i < N) (f : ℕ → List α)
    (hother : ∀ j < N, j ≠ i → f j = []) :
    (List.range N).flatMap f = f i := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    by_cases hiN : i = N
    · subst hiN
      have hnil : (List.range i).flatMap f = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro j hj
        have hlt : j < i := List.mem_range.mp hj
        exact hother j (by omega) (by omega)
      rw [hnil, List.nil_append]
    · have hlt : i < N := by omega
      have hN : f N = [] := hother N (by omega) (by omega)
      rw [hN, List.append_nil]
      exact ih hlt (fun j hj hne => hother j (by omega) hne)

private lemma flatMap_range_pair {α : Type*} (N i₁ i₂ : ℕ) (h12 : i₁ < i₂) (h2N : i₂ < N)
    (f : ℕ → List α) (hother : ∀ j < N, j ≠ i₁ → j ≠ i₂ → f j = []) :
    (List.range N).flatMap f = f i₁ ++ f i₂ := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    by_cases h2 : i₂ = N
    · subst h2
      have h1 : (List.range i₂).flatMap f = f i₁ :=
        flatMap_range_single i₂ i₁ h12 f (fun j hj hne => hother j (by omega) hne (by omega))
      rw [h1]
    · have hlt2 : i₂ < N := by omega
      have hN : f N = [] := hother N (by omega) (by omega) (by omega)
      rw [hN, List.append_nil]
      exact ih hlt2 (fun j hj hne1 hne2 => hother j (by omega) hne1 hne2)

private lemma subPartitionsAux_eq_nil_of_lt {lam : List ℕ} {k maxVal : ℕ} (h : lam.sum < k) :
    subPartitionsAux lam k maxVal = [] := by
  induction lam generalizing k maxVal with
  | nil =>
    unfold subPartitionsAux
    simp only [List.sum_nil] at h
    rw [if_neg (by omega)]
  | cons a rest ih =>
    unfold subPartitionsAux
    simp only [List.sum_cons] at h
    rw [if_neg (by omega), List.nil_append, List.flatMap_eq_nil_iff]
    intro b hb
    simp only [List.mem_map, List.mem_range] at hb
    rcases hb with ⟨j, hj, rfl⟩
    split_ifs with hle
    · have hlt : rest.sum < k - (a - (j + 1)) := by omega
      rw [ih hlt, List.map_nil]
    · rfl

private lemma list_length_le_sum {μ : List ℕ} (hpos : ∀ m ∈ μ, 1 ≤ m) :
    μ.length ≤ μ.sum := by
  induction μ with
  | nil => simp
  | cons m rest ih =>
    have hm : 1 ≤ m := hpos m List.mem_cons_self
    have hrest : rest.length ≤ rest.sum := ih (fun x hx => hpos x (List.mem_cons_of_mem m hx))
    simp only [List.length_cons, List.sum_cons]
    omega

private lemma list_eq_singleton_one_of_sum_one {μ : List ℕ} (hpos : ∀ m ∈ μ, 1 ≤ m)
    (hsum : μ.sum = 1) : μ = [1] := by
  cases μ with
  | nil => simp at hsum
  | cons m rest =>
    have hm : 1 ≤ m := hpos m List.mem_cons_self
    simp only [List.sum_cons] at hsum
    cases rest with
    | nil =>
      simp only [List.sum_nil, add_zero] at hsum
      subst hsum; rfl
    | cons m' rest' =>
      have hm' : 1 ≤ m' := hpos m' (List.mem_cons_of_mem m List.mem_cons_self)
      simp only [List.sum_cons] at hsum
      omega

private lemma list_count_one_eq_length_of_length_eq_sum {μ : List ℕ} (hpos : ∀ m ∈ μ, 1 ≤ m)
    (heq : μ.length = μ.sum) : μ.count 1 = μ.length := by
  induction μ with
  | nil => simp
  | cons m rest ih =>
    have hm : 1 ≤ m := hpos m List.mem_cons_self
    have hrest_pos : ∀ x ∈ rest, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem m hx)
    have hrest_le : rest.length ≤ rest.sum := list_length_le_sum hrest_pos
    simp only [List.length_cons, List.sum_cons] at heq
    have hm1 : m = 1 := by omega
    subst hm1
    have hrest_eq : rest.length = rest.sum := by omega
    simp only [List.count_cons_self, List.length_cons, ih hrest_pos hrest_eq]

private lemma list_count_le_length (μ : List ℕ) (a : ℕ) : μ.count a ≤ μ.length := by
  induction μ with
  | nil => simp
  | cons m rest ih =>
    simp only [List.count_cons, List.length_cons]
    split_ifs <;> omega

/-! ### Part 3: Closed form for `[n]` -/

private lemma subPartitions_row {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    subPartitions [n] m = if m = n then [[]] else [[n - m]] := by
  unfold subPartitions subPartitionsAux
  simp only [List.getD_cons_zero, List.sum_nil, add_zero, min_self, List.flatMap_map]
  by_cases hEq : m = n
  · subst hEq
    rw [if_pos rfl, if_pos rfl]
    have hnil : (List.range m).flatMap (fun j =>
        if m - (j + 1) ≤ m then
          (subPartitionsAux [] (m - (m - (j + 1))) (j + 1)).map (fun nuRest => (j + 1) :: nuRest)
        else []) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro j hj
      have hjlt : j < m := List.mem_range.mp hj
      have hle : m - (j + 1) ≤ m := by omega
      rw [if_pos hle]
      unfold subPartitionsAux
      rw [if_neg (by omega), List.map_nil]
    rw [hnil, List.append_nil]
  · rw [if_neg (by omega), if_neg hEq, List.nil_append]
    have hlt : n - m - 1 < n := by omega
    rw [flatMap_range_single n (n - m - 1) hlt]
    · have h1 : n - (n - m - 1 + 1) ≤ m := by omega
      have h2 : m - (n - (n - m - 1 + 1)) = 0 := by omega
      have h3 : n - m - 1 + 1 = n - m := by omega
      rw [if_pos h1, h2]
      unfold subPartitionsAux
      simp only [↓reduceIte, List.map_cons, List.map_nil, h3]
    · intro j hj hne
      split_ifs with hle
      · unfold subPartitionsAux
        rw [if_neg (by omega), List.map_nil]
      · rfl

private lemma ramMNChar_row {n : ℕ} {μ : List ℕ} (hpos : ∀ m ∈ μ, 1 ≤ m)
    (hsum : μ.sum = n) (hn : 1 ≤ n) :
    ramMNChar [n] μ = Polynomial.X ^ (n - μ.length) := by
  induction μ generalizing n with
  | nil =>
    simp only [List.sum_nil] at hsum
    omega
  | cons m rest ih =>
    have hm : 1 ≤ m := hpos m List.mem_cons_self
    have hrest_pos : ∀ x ∈ rest, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem m hx)
    simp only [List.sum_cons] at hsum
    have hmn : m ≤ n := by omega
    unfold ramMNChar
    rw [subPartitions_row hm hmn]
    by_cases hEq : m = n
    · subst hEq
      have hrest_nil : rest = [] := by
        cases rest with
        | nil => rfl
        | cons x xs =>
          have hx : 1 ≤ x := hrest_pos x List.mem_cons_self
          simp only [List.sum_cons] at hsum
          omega
      subst hrest_nil
      rw [if_pos rfl]
      have hbs : isBrokenBorderStrip [m] [] = true := by
        unfold isBrokenBorderStrip
        simp [List.range_one]
      have hnr : stripNonemptyRows [m] [] = 1 := by
        unfold stripNonemptyRows
        simp only [List.length_cons, List.length_nil, Nat.zero_add, List.range_one,
          List.filter_cons, List.filter_nil, List.getD_cons_zero, List.getD_nil]
        have h0 : decide (0 < m) = true := by simp; omega
        rw [h0]
        rfl
      have hll : stripLegLen [m] [] = 0 := by
        unfold stripLegLen
        simp [List.range_one]
      have hcc : stripCompCount [m] [] = 1 := by
        unfold stripCompCount
        rw [hnr, hll]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        hbs, hll, hcc, ↓reduceIte, Nat.le_refl, pow_zero, one_mul, Nat.sub_self, Nat.sub_zero,
        List.length_cons, List.length_nil]
      unfold ramMNChar
      simp
    · rw [if_neg hEq]
      have hnm_pos : 1 ≤ n - m := by omega
      have hrest_sum : rest.sum = n - m := by omega
      have hrest_le : rest.length ≤ n - m := by
        rw [← hrest_sum]
        exact list_length_le_sum hrest_pos
      have hbs : isBrokenBorderStrip [n] [n - m] = true := by
        unfold isBrokenBorderStrip
        simp [List.range_one]
      have hnr : stripNonemptyRows [n] [n - m] = 1 := by
        unfold stripNonemptyRows
        have hlt : n - m < n := by omega
        simp [List.range_one, hlt]
      have hll : stripLegLen [n] [n - m] = 0 := by
        unfold stripLegLen
        simp [List.range_one]
      have hcc : stripCompCount [n] [n - m] = 1 := by
        unfold stripCompCount
        rw [hnr, hll]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        hbs, hll, hcc, ↓reduceIte, Nat.le_refl, pow_zero, one_mul, Nat.sub_self, Nat.sub_zero]
      rw [ih hrest_pos hrest_sum hnm_pos, ← pow_add]
      congr 1
      simp only [List.length_cons]
      omega

/-! ### Part 4: Closed form for `List.replicate n 1` -/

private lemma subPartitionsAux_col {n k maxVal : ℕ} (hk : k ≤ n) (hmax : 1 ≤ maxVal) :
    subPartitionsAux (List.replicate n 1) k maxVal = [List.replicate (n - k) 1] := by
  induction n generalizing k maxVal with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    unfold subPartitionsAux
    simp
  | succ n ih =>
    rw [List.replicate_succ]
    unfold subPartitionsAux
    dsimp only
    have hsum : (List.replicate n 1).sum = n := by simp
    have hmin : min 1 maxVal = 1 := by omega
    rw [hsum, hmin, List.range_one, List.map_cons, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    simp only [Nat.zero_add, Nat.sub_self, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    by_cases hkn : k = n + 1
    · subst hkn
      have hlt : (List.replicate n 1).sum < n + 1 := by simp
      rw [if_pos (by omega), subPartitionsAux_eq_nil_of_lt hlt, List.map_nil, List.append_nil,
        Nat.sub_self, List.replicate_zero]
    · have hk' : k ≤ n := by omega
      rw [if_neg (by omega), List.nil_append, ih hk' (by omega), List.map_cons, List.map_nil]
      congr 1
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      rw [hsub, List.replicate_succ]

private lemma subPartitions_col {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n) :
    subPartitions (List.replicate n 1) m = [List.replicate (n - m) 1] := by
  unfold subPartitions
  have h0 : (List.replicate n 1).getD 0 0 = 1 := by
    cases n with
    | zero => omega
    | succ n' => simp
  rw [h0]
  exact subPartitionsAux_col hm (by omega)

private lemma filter_range_Ico_length (n a b : ℕ) (hab : a ≤ b) (hbn : b ≤ n) :
    ((List.range n).filter (fun r => decide (a ≤ r ∧ r < b))).length = b - a := by
  induction n generalizing b with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0
    simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
      List.filter_nil]
    by_cases hbn' : b ≤ n
    · have hfalse : decide (a ≤ n ∧ n < b) = false := by simp; omega
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, List.length_nil, add_zero]
      exact ih b hab hbn'
    · have hb : b = n + 1 := by omega
      subst hb
      by_cases han : a ≤ n
      · have htrue : decide (a ≤ n ∧ n < n + 1) = true := by simp; omega
        have hcongr :
            (List.range n).filter (fun r => decide (a ≤ r ∧ r < n + 1)) =
            (List.range n).filter (fun r => decide (a ≤ r ∧ r < n)) := by
          apply List.filter_congr
          intro r hr
          have hrlt : r < n := List.mem_range.mp hr
          simp [hrlt, Nat.lt_succ_of_lt hrlt]
        simp only [htrue, ↓reduceIte, List.length_singleton, hcongr, ih n han (le_refl n)]
        omega
      · have ha : a = n + 1 := by omega
        subst ha
        have hfalse : decide (n + 1 ≤ n ∧ n < n + 1) = false := by simp
        have hnil : (List.range n).filter (fun r => decide (n + 1 ≤ r ∧ r < n + 1)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro r hr
          have hrlt : r < n := List.mem_range.mp hr
          simp
        simp only [hfalse, hnil, Bool.false_eq_true, ↓reduceIte, List.length_nil, add_zero,
          Nat.sub_self]

private lemma getD_replicate_one (k r : ℕ) :
    (List.replicate k 1).getD r 0 = if r < k then 1 else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl

private lemma ramMNChar_col {n : ℕ} {μ : List ℕ} (hpos : ∀ m ∈ μ, 1 ≤ m)
    (hsum : μ.sum = n) :
    ramMNChar (List.replicate n 1) μ = (-1 : Polynomial ℤ) ^ (n - μ.length) := by
  induction μ generalizing n with
  | nil =>
    simp only [List.sum_nil] at hsum
    subst hsum
    unfold ramMNChar
    simp
  | cons m rest ih =>
    have hm : 1 ≤ m := hpos m List.mem_cons_self
    have hrest_pos : ∀ x ∈ rest, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem m hx)
    simp only [List.sum_cons] at hsum
    have hn : 1 ≤ n := by omega
    have hmn : m ≤ n := by omega
    have hrest_sum : rest.sum = n - m := by omega
    have hrest_le : rest.length ≤ n - m := by
      rw [← hrest_sum]
      exact list_length_le_sum hrest_pos
    unfold ramMNChar
    rw [subPartitions_col hn hmn]
    have hbs : isBrokenBorderStrip (List.replicate n 1) (List.replicate (n - m) 1) = true := by
      unfold isBrokenBorderStrip
      rw [List.all_eq_true]
      intro r _
      rw [getD_replicate_one, getD_replicate_one]
      simp only [decide_eq_true_eq]
      split_ifs <;> omega
    have hnr : stripNonemptyRows (List.replicate n 1) (List.replicate (n - m) 1) = m := by
      unfold stripNonemptyRows
      rw [List.length_replicate]
      have hcongr :
          (List.range n).filter (fun r =>
            decide ((List.replicate (n - m) 1).getD r 0 < (List.replicate n 1).getD r 0)) =
          (List.range n).filter (fun r => decide (n - m ≤ r ∧ r < n)) := by
        apply List.filter_congr
        intro r hr
        have hrlt : r < n := List.mem_range.mp hr
        rw [getD_replicate_one, getD_replicate_one, if_pos hrlt]
        by_cases h : r < n - m
        · rw [if_pos h]; simp; omega
        · rw [if_neg h]; simp; omega
      rw [hcongr, filter_range_Ico_length n (n - m) n (by omega) (le_refl n)]
      omega
    have hll : stripLegLen (List.replicate n 1) (List.replicate (n - m) 1) = m - 1 := by
      unfold stripLegLen
      rw [List.length_replicate]
      have hcongr :
          (List.range n).filter (fun r =>
            decide ((List.replicate (n - m) 1).getD r 0 < (List.replicate n 1).getD r 0 ∧
              (List.replicate (n - m) 1).getD (r + 1) 0 < (List.replicate n 1).getD (r + 1) 0 ∧
              (List.replicate (n - m) 1).getD r 0 < (List.replicate n 1).getD (r + 1) 0)) =
          (List.range n).filter (fun r => decide (n - m ≤ r ∧ r < n - 1)) := by
        apply List.filter_congr
        intro r hr
        have hrlt : r < n := List.mem_range.mp hr
        rw [getD_replicate_one, getD_replicate_one, getD_replicate_one, getD_replicate_one,
          if_pos hrlt]
        by_cases h1 : r < n - m
        · rw [if_pos h1]; simp; omega
        · rw [if_neg h1]
          by_cases h2 : r + 1 < n
          · have h3 : ¬ (r + 1 < n - m) := by omega
            rw [if_pos h2, if_neg h3]; simp; omega
          · rw [if_neg h2]; simp; omega
      rw [hcongr, filter_range_Ico_length n (n - m) (n - 1) (by omega) (by omega)]
      omega
    have hcc : stripCompCount (List.replicate n 1) (List.replicate (n - m) 1) = 1 := by
      unfold stripCompCount
      rw [hnr, hll]
      omega
    have hexp0 : m - (m - 1) - 1 = 0 := by omega
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hbs, hll, hcc, ↓reduceIte, Nat.le_refl, Nat.sub_self, pow_zero, mul_one, hexp0]
    rw [ih hrest_pos hrest_sum, ← pow_add]
    congr 1
    simp only [List.length_cons]
    omega

/-! ### Part 5: Closed form for `[n - 1, 1]` -/

private lemma natCast_add_one (k : ℕ) :
    (k : Polynomial ℤ) + 1 = ((k + 1 : ℕ) : Polynomial ℤ) := by
  rw [Nat.cast_add, Nat.cast_one]

private lemma subPartitionsAux_one (d b : ℕ) (hb : 1 ≤ b) :
    subPartitionsAux [1] d b = if d = 0 then [[1]] else if d = 1 then [[]] else [] := by
  unfold subPartitionsAux
  have hmin : min 1 b = 1 := by omega
  simp only [List.sum_nil, add_zero, hmin, List.range_one, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.zero_add, Nat.sub_self,
    Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  by_cases hd0 : d = 0
  · subst hd0
    unfold subPartitionsAux
    simp
  · by_cases hd1 : d = 1
    · subst hd1
      unfold subPartitionsAux
      simp
    · rw [if_neg (by omega), if_neg hd0, if_neg hd1, List.nil_append]
      unfold subPartitionsAux
      rw [if_neg hd0, List.map_nil]

private lemma subPartitions_std_eq_n {n : ℕ} (hn : 2 ≤ n) :
    subPartitions [n - 1, 1] n = [[]] := by
  unfold subPartitions subPartitionsAux
  simp only [List.getD_cons_zero, List.sum_cons, List.sum_nil, add_zero, min_self,
    List.flatMap_map]
  rw [if_pos (by omega)]
  have hnil : (List.range (n - 1)).flatMap (fun j =>
      if n - 1 - (j + 1) ≤ n then
        (subPartitionsAux [1] (n - (n - 1 - (j + 1))) (j + 1)).map
          (fun nuRest => (j + 1) :: nuRest)
      else []) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro j hj
    have hjlt : j < n - 1 := List.mem_range.mp hj
    have hle : n - 1 - (j + 1) ≤ n := by omega
    rw [if_pos hle, subPartitionsAux_one _ _ (by omega), if_neg (by omega), if_neg (by omega),
      List.map_nil]
  rw [hnil, List.append_nil]

private lemma subPartitions_std_eq_pred {n : ℕ} (hn : 2 ≤ n) :
    subPartitions [n - 1, 1] (n - 1) = [[1]] := by
  unfold subPartitions subPartitionsAux
  simp only [List.getD_cons_zero, List.sum_cons, List.sum_nil, add_zero, min_self,
    List.flatMap_map]
  rw [if_neg (by omega), List.nil_append]
  have h0lt : 0 < n - 1 := by omega
  rw [flatMap_range_single (n - 1) 0 h0lt]
  · have hle : n - 1 - (0 + 1) ≤ n - 1 := by omega
    have hd1 : n - 1 - (n - 1 - (0 + 1)) = 1 := by omega
    rw [if_pos hle, hd1, subPartitionsAux_one 1 1 (by omega)]
    simp
  · intro j hj hne
    have hle : n - 1 - (j + 1) ≤ n - 1 := by omega
    rw [if_pos hle, subPartitionsAux_one _ _ (by omega), if_neg (by omega), if_neg (by omega),
      List.map_nil]

private lemma subPartitions_std_lt_pred {n m : ℕ} (hm : 1 ≤ m) (hmn : m + 2 ≤ n) :
    subPartitions [n - 1, 1] m = [[n - 1 - m, 1], [n - m]] := by
  unfold subPartitions subPartitionsAux
  simp only [List.getD_cons_zero, List.sum_cons, List.sum_nil, add_zero, min_self,
    List.flatMap_map]
  rw [if_neg (by omega), List.nil_append]
  have h12 : n - 2 - m < n - 1 - m := by omega
  have h2N : n - 1 - m < n - 1 := by omega
  rw [flatMap_range_pair (n - 1) (n - 2 - m) (n - 1 - m) h12 h2N]
  · have hle1 : n - 1 - (n - 2 - m + 1) ≤ m := by omega
    have hd0 : m - (n - 1 - (n - 2 - m + 1)) = 0 := by omega
    have hb1 : n - 2 - m + 1 = n - 1 - m := by omega
    have hle2 : n - 1 - (n - 1 - m + 1) ≤ m := by omega
    have hd1 : m - (n - 1 - (n - 1 - m + 1)) = 1 := by omega
    have hb2 : n - 1 - m + 1 = n - m := by omega
    rw [if_pos hle1, hd0, subPartitionsAux_one 0 _ (by omega), if_pos rfl,
      if_pos hle2, hd1, subPartitionsAux_one 1 _ (by omega), if_neg (by omega), if_pos rfl]
    simp [hb1, hb2]
  · intro j hj hne1 hne2
    split_ifs with hle
    · rw [subPartitionsAux_one _ _ (by omega), if_neg (by omega), if_neg (by omega), List.map_nil]
    · rfl

private lemma ramMNChar_std_aux {n : ℕ} {μ : List ℕ} (hn : 2 ≤ n)
    (hpos : ∀ m ∈ μ, 1 ≤ m) (hsum : μ.sum = n) :
    ramMNChar [n - 1, 1] μ =
      if μ.length = n then ((n - 1 : ℕ) : Polynomial ℤ)
      else ((((μ.length - 1 : ℕ) : Polynomial ℤ) * Polynomial.X -
        ((μ.length - μ.count 1 : ℕ) : Polynomial ℤ)) *
          Polynomial.X ^ (n - μ.length - 1)) := by
  induction μ generalizing n with
  | nil =>
    simp only [List.sum_nil] at hsum
    omega
  | cons m rest ih =>
    have hm : 1 ≤ m := hpos m List.mem_cons_self
    have hrest_pos : ∀ x ∈ rest, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem m hx)
    simp only [List.sum_cons] at hsum
    have hmn : m ≤ n := by omega
    unfold ramMNChar
    by_cases hEqn : m = n
    · subst hEqn
      have hrest_nil : rest = [] := by
        cases rest with
        | nil => rfl
        | cons x xs =>
          have hx : 1 ≤ x := hrest_pos x List.mem_cons_self
          simp only [List.sum_cons] at hsum
          omega
      subst hrest_nil
      rw [subPartitions_std_eq_n hn]
      have hbs : isBrokenBorderStrip [m - 1, 1] [] = true := by
        unfold isBrokenBorderStrip
        simp [List.range_succ]
      have hnr : stripNonemptyRows [m - 1, 1] [] = 2 := by
        unfold stripNonemptyRows
        have hm1 : 0 < m - 1 := by omega
        simp [List.range_succ, hm1]
      have hll : stripLegLen [m - 1, 1] [] = 1 := by
        unfold stripLegLen
        have hm1 : 0 < m - 1 := by omega
        simp [List.range_succ, hm1]
      have hcc : stripCompCount [m - 1, 1] [] = 1 := by
        unfold stripCompCount
        rw [hnr, hll]
      have hcnt : ([m] : List ℕ).count 1 = 0 := by
        rw [List.count_cons_of_ne (by omega), List.count_nil]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        hbs, hll, hcc, ↓reduceIte, Nat.le_refl, pow_one, Nat.sub_self, pow_zero, mul_one,
        List.length_cons, List.length_nil, hcnt, Nat.sub_zero]
      rw [if_neg (by omega)]
      unfold ramMNChar
      simp only [↓reduceIte, mul_one, Nat.cast_zero, zero_mul, zero_sub]
      have hexp : m - 1 - 1 = m - 2 := by omega
      rw [hexp]
      ring
    · by_cases hEqp : m = n - 1
      · have hrest_sum : rest.sum = 1 := by omega
        have hrest_eq : rest = [1] := list_eq_singleton_one_of_sum_one hrest_pos hrest_sum
        subst hEqp
        subst hrest_eq
        rw [subPartitions_std_eq_pred hn]
        have hram1 : ramMNChar [1] [1] = 1 := by
          rw [ramMNChar_row (n := 1) (μ := [1]) (by simp) (by simp) (by omega)]
          simp
        by_cases hn2 : n = 2
        · subst hn2
          have hbs : isBrokenBorderStrip [1, 1] [1] = true := by
            unfold isBrokenBorderStrip
            simp [List.range_succ]
          have hnr : stripNonemptyRows [1, 1] [1] = 1 := by
            unfold stripNonemptyRows
            simp [List.range_succ]
          have hll : stripLegLen [1, 1] [1] = 0 := by
            unfold stripLegLen
            simp [List.range_succ]
          have hcc : stripCompCount [1, 1] [1] = 1 := by
            unfold stripCompCount
            rw [hnr, hll]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            hbs, hll, hcc, ↓reduceIte, Nat.le_refl, pow_zero, Nat.sub_self, mul_one, hram1,
            List.length_cons, List.length_nil]
          norm_num
        · have hn3 : 3 ≤ n := by omega
          have hbs : isBrokenBorderStrip [n - 1, 1] [1] = true := by
            unfold isBrokenBorderStrip
            simp [List.range_succ]
          have hnr : stripNonemptyRows [n - 1, 1] [1] = 2 := by
            unfold stripNonemptyRows
            have h1 : 1 < n - 1 := by omega
            simp [List.range_succ, h1]
          have hll : stripLegLen [n - 1, 1] [1] = 0 := by
            unfold stripLegLen
            simp [List.range_succ]
          have hcc : stripCompCount [n - 1, 1] [1] = 2 := by
            unfold stripCompCount
            rw [hnr, hll]
          have hcnt : ([n - 1, 1] : List ℕ).count 1 = 1 := by
            rw [List.count_cons_of_ne (by omega), List.count_cons_self, List.count_nil]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            hbs, hll, hcc, ↓reduceIte, Nat.one_le_ofNat, pow_zero, one_mul, hram1,
            mul_one, List.length_cons, List.length_nil, hcnt]
          rw [if_neg (by omega)]
          have h21 : (2 : ℕ) - 1 = 1 := rfl
          have hexp : n - 1 - 0 - 2 = n - 2 - 1 := by omega
          rw [h21, hexp]
          simp
      · have hmn2 : m + 2 ≤ n := by omega
        have hN2 : 2 ≤ n - m := by omega
        have hrest_sum : rest.sum = n - m := by omega
        have hrest_le : rest.length ≤ n - m := by
          rw [← hrest_sum]
          exact list_length_le_sum hrest_pos
        have hrest_pos_len : 1 ≤ rest.length := by
          cases rest with
          | nil => simp at hrest_sum; omega
          | cons _ _ => simp
        have hcnt_le : rest.count 1 ≤ rest.length := list_count_le_length rest 1
        rw [subPartitions_std_lt_pred hm hmn2]
        have hbs1 : isBrokenBorderStrip [n - 1, 1] [n - 1 - m, 1] = true := by
          unfold isBrokenBorderStrip
          simp [List.range_succ]
        have hnr1 : stripNonemptyRows [n - 1, 1] [n - 1 - m, 1] = 1 := by
          unfold stripNonemptyRows
          have h1 : n - 1 - m < n - 1 := by omega
          simp [List.range_succ, h1]
        have hll1 : stripLegLen [n - 1, 1] [n - 1 - m, 1] = 0 := by
          unfold stripLegLen
          simp [List.range_succ]
        have hcc1 : stripCompCount [n - 1, 1] [n - 1 - m, 1] = 1 := by
          unfold stripCompCount
          rw [hnr1, hll1]
        have hbs2 : isBrokenBorderStrip [n - 1, 1] [n - m] = true := by
          unfold isBrokenBorderStrip
          simp [List.range_succ]
        have hih := ih hN2 hrest_pos hrest_sum
        have hsub_eq : n - m - 1 = n - 1 - m := by omega
        rw [hsub_eq] at hih
        have hrow := ramMNChar_row hrest_pos hrest_sum (by omega)
        by_cases hm1 : m = 1
        · subst hm1
          have hnr2 : stripNonemptyRows [n - 1, 1] [n - 1] = 1 := by
            unfold stripNonemptyRows
            simp [List.range_succ]
          have hll2 : stripLegLen [n - 1, 1] [n - 1] = 0 := by
            unfold stripLegLen
            simp [List.range_succ]
          have hcc2 : stripCompCount [n - 1, 1] [n - 1] = 1 := by
            unfold stripCompCount
            rw [hnr2, hll2]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            hbs1, hll1, hcc1, hbs2, hll2, hcc2, ↓reduceIte, Nat.le_refl, pow_zero,
            Nat.sub_self, mul_one, one_mul, Nat.sub_zero, hih, hrow, List.length_cons,
            List.count_cons_self]
          by_cases hL : rest.length = n - 1
          · rw [if_pos hL, if_pos (by omega), hL, Nat.sub_self, pow_zero, natCast_add_one]
            congr 1; omega
          · rw [if_neg hL, if_neg (by omega)]
            have hL1 : rest.length + 1 - 1 = rest.length := by omega
            have hsubc : rest.length + 1 - (rest.count 1 + 1) = rest.length - rest.count 1 := by
              omega
            have hexp1 : n - (rest.length + 1) - 1 = n - 1 - rest.length - 1 := by omega
            have hexp_pow :
                (Polynomial.X : Polynomial ℤ) ^ (n - 1 - rest.length) =
                  Polynomial.X ^ (n - 1 - rest.length - 1) * Polynomial.X := by
              rw [← pow_succ, show n - 1 - rest.length - 1 + 1 = n - 1 - rest.length by omega]
            have hcastL : ((rest.length - 1 : ℕ) : Polynomial ℤ) + 1 =
                ((rest.length : ℕ) : Polynomial ℤ) := by
              rw [natCast_add_one]; congr 1; omega
            rw [hL1, hsubc, hexp1, hexp_pow, ← hcastL]
            ring
        · have hm2 : 2 ≤ m := by omega
          have hnr2 : stripNonemptyRows [n - 1, 1] [n - m] = 2 := by
            unfold stripNonemptyRows
            have h1 : n - m < n - 1 := by omega
            simp [List.range_succ, h1]
          have hll2 : stripLegLen [n - 1, 1] [n - m] = 0 := by
            unfold stripLegLen
            have h1 : ¬ (n - m < 1) := by omega
            simp [List.range_succ, h1]
          have hcc2 : stripCompCount [n - 1, 1] [n - m] = 2 := by
            unfold stripCompCount
            rw [hnr2, hll2]
          have hcnt : (m :: rest).count 1 = rest.count 1 := by
            rw [List.count_cons_of_ne (by omega)]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            hbs1, hll1, hcc1, hbs2, hll2, hcc2, ↓reduceIte, Nat.le_refl, Nat.one_le_ofNat,
            pow_zero, Nat.sub_self, one_mul, mul_one, Nat.sub_zero, hih, hrow,
            List.length_cons, hcnt]
          have hne_n : rest.length + 1 ≠ n := by omega
          have h21 : (2 : ℕ) - 1 = 1 := rfl
          rw [h21, pow_one]
          by_cases hL : rest.length = n - m
          · rw [if_pos hL, if_neg hne_n]
            have hcnt_eq : rest.count 1 = rest.length :=
              list_count_one_eq_length_of_length_eq_sum hrest_pos (by omega)
            have hL1 : rest.length + 1 - 1 = rest.length := by omega
            have hsubc : rest.length + 1 - rest.count 1 = 1 := by omega
            have hexp0 : n - m - rest.length = 0 := by omega
            have hexp1 : m - 1 = (m - 2) + 1 := by omega
            have hexp2 : n - (rest.length + 1) - 1 = m - 2 := by omega
            have hcastL : ((n - 1 - m : ℕ) : Polynomial ℤ) + 1 =
                ((rest.length : ℕ) : Polynomial ℤ) := by
              rw [natCast_add_one]; congr 1; omega
            rw [hL1, hsubc, hexp0, pow_zero, mul_one, hexp1, pow_succ, hexp2, ← hcastL]
            simp only [Nat.cast_one]
            ring
          · rw [if_neg hL, if_neg hne_n]
            have hL1 : rest.length + 1 - 1 = rest.length := by omega
            have hcastL : ((rest.length - 1 : ℕ) : Polynomial ℤ) + 1 =
                ((rest.length : ℕ) : Polynomial ℤ) := by
              rw [natCast_add_one]; congr 1; omega
            have hcastC : ((rest.length - rest.count 1 : ℕ) : Polynomial ℤ) + 1 =
                ((rest.length + 1 - rest.count 1 : ℕ) : Polynomial ℤ) := by
              rw [natCast_add_one]; congr 1; omega
            have hexpA : (m - 1) + (n - m - rest.length - 1) = n - (rest.length + 1) - 1 := by
              omega
            have hexpB : (m - 2) + (n - m - rest.length) = n - (rest.length + 1) - 1 := by
              omega
            rw [hL1, ← hcastL, ← hcastC]
            calc Polynomial.X ^ (m - 1) *
                    ((((rest.length - 1 : ℕ) : Polynomial ℤ) * Polynomial.X -
                      ((rest.length - rest.count 1 : ℕ) : Polynomial ℤ)) *
                        Polynomial.X ^ (n - m - rest.length - 1)) +
                  (Polynomial.X - 1) * Polynomial.X ^ (m - 2) *
                    Polynomial.X ^ (n - m - rest.length)
                = (((rest.length - 1 : ℕ) : Polynomial ℤ) * Polynomial.X -
                    ((rest.length - rest.count 1 : ℕ) : Polynomial ℤ)) *
                      (Polynomial.X ^ (m - 1) * Polynomial.X ^ (n - m - rest.length - 1)) +
                  (Polynomial.X - 1) *
                    (Polynomial.X ^ (m - 2) * Polynomial.X ^ (n - m - rest.length)) := by ring
              _ = (((rest.length - 1 : ℕ) : Polynomial ℤ) * Polynomial.X -
                    ((rest.length - rest.count 1 : ℕ) : Polynomial ℤ)) *
                      Polynomial.X ^ (n - (rest.length + 1) - 1) +
                  (Polynomial.X - 1) * Polynomial.X ^ (n - (rest.length + 1) - 1) := by
                    rw [← pow_add, hexpA, ← pow_add, hexpB]
              _ = ((((rest.length - 1 : ℕ) : Polynomial ℤ) + 1) * Polynomial.X -
                    (((rest.length - rest.count 1 : ℕ) : Polynomial ℤ) + 1)) *
                      Polynomial.X ^ (n - (rest.length + 1) - 1) := by ring

theorem part4_ram_q_murnaghan_nakayama :
    (∀ lam μ : List ℕ, (ramMNChar lam μ).eval 1 = classicalMNChar lam μ) ∧
    (∀ (n : ℕ) (μ : List ℕ), (∀ m ∈ μ, 1 ≤ m) → μ.sum = n → 1 ≤ n →
      ramMNChar [n] μ = Polynomial.X ^ (n - μ.length) ∧
      ramMNChar (List.replicate n 1) μ = (-1 : Polynomial ℤ) ^ (n - μ.length)) ∧
    (∀ (n : ℕ) (μ : List ℕ), 2 ≤ n → (∀ m ∈ μ, 1 ≤ m) → μ.sum = n →
      ramMNChar [n - 1, 1] μ =
        if μ.length = n then ((n - 1 : ℕ) : Polynomial ℤ)
        else ((((μ.length - 1 : ℕ) : Polynomial ℤ) * Polynomial.X -
          ((μ.length - μ.count 1 : ℕ) : Polynomial ℤ)) *
            Polynomial.X ^ (n - μ.length - 1))) :=
  ⟨ramMNChar_eval_one,
   fun _ _ hpos hsum hn => ⟨ramMNChar_row hpos hsum hn, ramMNChar_col hpos hsum⟩,
   fun _ _ hn hpos hsum => ramMNChar_std_aux hn hpos hsum⟩

end OMA.S_mo_501070.Part4

end Part4Section

-- ==================== PART 5 ====================
section Part5Section

/-!
# Flagship #9 (`mo-501070`) — Part 5: Complete Character Tables of `H_q(S_3)` and `H_q(S_4)`

Self-contained proof of `part5_s3_s4_character_tables` inside `namespace OMA.S_mo_501070.Part5`.
-/

namespace OMA.S_mo_501070.Part5

open OMA.S_mo_501070

/-! ### 1. Decidable Combinatorial Primitives on `S_3` and `S_4` -/

private lemma s4_mul_self (i : Fin 3) :
    simpleRefl (n := 4) i * simpleRefl (n := 4) i = 1 := by
  decide +revert

private lemma s4_comm :
    simpleRefl (n := 4) 0 * simpleRefl (n := 4) 2 =
      simpleRefl (n := 4) 2 * simpleRefl (n := 4) 0 := by
  decide

private lemma s4_braid01 :
    simpleRefl (n := 4) 0 * simpleRefl (n := 4) 1 * simpleRefl (n := 4) 0 =
      simpleRefl (n := 4) 1 * simpleRefl (n := 4) 0 * simpleRefl (n := 4) 1 := by
  decide

private lemma s4_braid12 :
    simpleRefl (n := 4) 1 * simpleRefl (n := 4) 2 * simpleRefl (n := 4) 1 =
      simpleRefl (n := 4) 2 * simpleRefl (n := 4) 1 * simpleRefl (n := 4) 2 := by
  decide

private lemma s4_len_step (i : Fin 3) (w : Equiv.Perm (Fin 4)) :
    (coxeterLen (simpleRefl i * w) < coxeterLen w ∧
      coxeterLen (simpleRefl i * w) + 1 = coxeterLen w) ∨
    (¬ coxeterLen (simpleRefl i * w) < coxeterLen w ∧
      coxeterLen (simpleRefl i * w) = coxeterLen w + 1) := by
  decide +revert

private lemma s4_firstLeftDescent_none (w : Equiv.Perm (Fin 4)) :
    firstLeftDescent w = none → w = 1 := by
  decide +revert

private lemma s4_firstLeftDescent_le (i : Fin 3) (w : Equiv.Perm (Fin 4)) (m : Fin 3) :
    ¬ coxeterLen (simpleRefl i * w) < coxeterLen w →
    firstLeftDescent (simpleRefl i * w) = some m →
    m.val ≤ i.val := by
  decide +revert

private lemma s4_distant_ascent (w : Equiv.Perm (Fin 4)) :
    ¬ coxeterLen (simpleRefl (n := 4) 2 * w) < coxeterLen w →
    firstLeftDescent (simpleRefl (n := 4) 2 * w) = some 0 →
    firstLeftDescent w = some 0 ∧
    ¬ coxeterLen (simpleRefl (n := 4) 2 * (simpleRefl (n := 4) 0 * w)) <
      coxeterLen (simpleRefl (n := 4) 0 * w) := by
  decide +revert

private lemma s4_adj_ascent (m i : Fin 3) (w : Equiv.Perm (Fin 4)) :
    ((m = 0 ∧ i = 1) ∨ (m = 1 ∧ i = 2)) →
    ¬ coxeterLen (simpleRefl i * w) < coxeterLen w →
    firstLeftDescent (simpleRefl i * w) = some m →
    coxeterLen (simpleRefl m * w) < coxeterLen w ∧
    coxeterLen (simpleRefl i * (simpleRefl m * w)) < coxeterLen (simpleRefl m * w) ∧
    ¬ coxeterLen (simpleRefl m * (simpleRefl i * (simpleRefl m * w))) <
      coxeterLen (simpleRefl i * (simpleRefl m * w)) ∧
    ¬ coxeterLen (simpleRefl i * (simpleRefl m * (simpleRefl i * (simpleRefl m * w)))) <
      coxeterLen (simpleRefl m * (simpleRefl i * (simpleRefl m * w))) := by
  intro h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +revert

private lemma firstLeftDescent_some_lt {n : ℕ} {w : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (h : firstLeftDescent w = some i) :
    coxeterLen (simpleRefl i * w) < coxeterLen w := by
  unfold firstLeftDescent at h
  have hmem := List.find?_some h
  exact of_decide_eq_true hmem

private lemma evalGenWord_none {n d : ℕ}
    (G : Fin (n - 1) → Matrix (Fin d) (Fin d) (Polynomial ℤ))
    {w : Equiv.Perm (Fin n)} (h : firstLeftDescent w = none) :
    evalGenWord G w = 1 := by
  rw [evalGenWord]
  split
  · rfl
  · rename_i i h'; rw [h] at h'; cases h'

private lemma evalGenWord_some {n d : ℕ}
    (G : Fin (n - 1) → Matrix (Fin d) (Fin d) (Polynomial ℤ))
    {w : Equiv.Perm (Fin n)} {i : Fin (n - 1)} (h : firstLeftDescent w = some i) :
    evalGenWord G w = G i * evalGenWord G (simpleRefl i * w) := by
  rw [evalGenWord]
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i j h'; rw [h] at h'; cases h'; rfl

private lemma heckeLeftAction_none {n : ℕ} {x : Equiv.Perm (Fin n)}
    (b : Equiv.Perm (Fin n) → Polynomial ℤ) (h : firstLeftDescent x = none) :
    heckeLeftAction x b = b := by
  rw [heckeLeftAction]
  split
  · rfl
  · rename_i i h'; rw [h] at h'; cases h'

private lemma heckeLeftAction_some {n : ℕ} {x : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (b : Equiv.Perm (Fin n) → Polynomial ℤ) (h : firstLeftDescent x = some i) :
    heckeLeftAction x b = heckeLeftGen i (heckeLeftAction (simpleRefl i * x) b) := by
  rw [heckeLeftAction]
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i j h'; rw [h] at h'; cases h'; rfl

/-! ### 2. Universal Representation Theorem on `H_q(S_4)` -/

private lemma evalGenRep_heckeBasis {n d : ℕ}
    (G : Fin (n - 1) → Matrix (Fin d) (Fin d) (Polynomial ℤ)) (w : Equiv.Perm (Fin n)) :
    evalGenRep G (heckeBasis w) = evalGenWord G w := by
  unfold evalGenRep heckeBasis
  rw [Finset.sum_eq_single w]
  · simp
  · intro x _ hx
    simp [hx]
  · intro h
    exact absurd (Finset.mem_univ w) h

private lemma evalGenRep_add {n d : ℕ}
    (G : Fin (n - 1) → Matrix (Fin d) (Fin d) (Polynomial ℤ))
    (a b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    evalGenRep G (fun w => a w + b w) = evalGenRep G a + evalGenRep G b := by
  unfold evalGenRep
  simp only [add_smul, Finset.sum_add_distrib]

private lemma evalGenRep_smul {n d : ℕ}
    (G : Fin (n - 1) → Matrix (Fin d) (Fin d) (Polynomial ℤ))
    (c : Polynomial ℤ) (a : Equiv.Perm (Fin n) → Polynomial ℤ) :
    evalGenRep G (fun w => c * a w) = c • evalGenRep G a := by
  unfold evalGenRep
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [mul_smul]

private lemma evalGenWord_ascent_s4 {d : ℕ}
    (G : Fin (4 - 1) → Matrix (Fin d) (Fin d) (Polynomial ℤ))
    (hcomm : G 0 * G 2 = G 2 * G 0)
    (hbraid01 : G 0 * G 1 * G 0 = G 1 * G 0 * G 1)
    (hbraid12 : G 1 * G 2 * G 1 = G 2 * G 1 * G 2) :
    ∀ (k : ℕ) (w : Equiv.Perm (Fin 4)), coxeterLen w ≤ k →
      ∀ (i : Fin (4 - 1)), ¬ coxeterLen (simpleRefl i * w) < coxeterLen w →
        G i * evalGenWord (n := 4) G w = evalGenWord (n := 4) G (simpleRefl i * w) := by
  intro k
  induction k with
  | zero =>
    intro w hw i hi
    have hlen0 : coxeterLen w = 0 := Nat.eq_zero_of_le_zero hw
    have hw1 : w = 1 := by
      apply s4_firstLeftDescent_none
      cases h : firstLeftDescent w with
      | none => rfl
      | some j =>
        have hlt := firstLeftDescent_some_lt h
        omega
    subst hw1
    have hnone : firstLeftDescent (1 : Equiv.Perm (Fin 4)) = none := by decide
    have h1 : evalGenWord (n := 4) G 1 = 1 := evalGenWord_none G hnone
    have hsi : firstLeftDescent (simpleRefl (n := 4) i * 1) = some i := by
      fin_cases i <;> decide
    rw [h1, mul_one, evalGenWord_some G hsi, mul_one, s4_mul_self, h1, mul_one]
  | succ k ih =>
    intro w hw i hi
    have hstep := s4_len_step i w
    have hsi_len : coxeterLen (simpleRefl i * w) = coxeterLen w + 1 := by
      rcases hstep with ⟨hlt, _⟩ | ⟨_, heq⟩
      · exact absurd hlt hi
      · exact heq
    cases hm : firstLeftDescent (simpleRefl i * w) with
    | none =>
      have h1 : simpleRefl i * w = 1 := s4_firstLeftDescent_none _ hm
      have hlen0 : coxeterLen (simpleRefl i * w) = 0 := by rw [h1]; decide
      omega
    | some m =>
      have hm_le : m.val ≤ i.val := s4_firstLeftDescent_le i w m hi hm
      by_cases hmi : m = i
      · subst hmi
        rw [evalGenWord_some G hm, ← mul_assoc, s4_mul_self, one_mul]
      · have hm_lt : m.val < i.val := by omega
        have hcases : (m = 0 ∧ i = 2) ∨ (m = 0 ∧ i = 1) ∨ (m = 1 ∧ i = 2) := by
          fin_cases m <;> fin_cases i <;> simp_all
        rcases hcases with ⟨rfl, rfl⟩ | hadj
        · have ⟨hfw, h20⟩ := s4_distant_ascent w hi hm
          have hlen0 : coxeterLen (simpleRefl (n := 4) 0 * w) ≤ k := by
            have hlt := firstLeftDescent_some_lt hfw
            omega
          have hew : evalGenWord (n := 4) G w =
              G 0 * evalGenWord (n := 4) G (simpleRefl (n := 4) 0 * w) :=
            evalGenWord_some G hfw
          have hes : evalGenWord (n := 4) G (simpleRefl (n := 4) 2 * w) =
              G 0 * evalGenWord (n := 4) G (simpleRefl (n := 4) 0 * (simpleRefl (n := 4) 2 * w)) :=
            evalGenWord_some G hm
          rw [hew, hes, ← mul_assoc, ← hcomm, mul_assoc]
          congr 1
          rw [ih (simpleRefl (n := 4) 0 * w) hlen0 2 h20, ← mul_assoc, ← mul_assoc, s4_comm]
        · have ⟨hlt1, hlt2, hasc1, hasc2⟩ := s4_adj_ascent m i w hadj hi hm
          set v := simpleRefl m * w
          set u := simpleRefl i * v
          have hv_le : coxeterLen v ≤ k := by omega
          have hu_le : coxeterLen u ≤ k := by omega
          have hmu_le : coxeterLen (simpleRefl m * u) ≤ k := by
            have h1 := s4_len_step m u
            rcases h1 with ⟨hlt, _⟩ | ⟨_, heq⟩
            · exact absurd hlt hasc1
            · omega
          have h_im_u : ¬ coxeterLen (simpleRefl i * u) < coxeterLen u := by
            have : simpleRefl i * u = v := by simp only [u, ← mul_assoc, s4_mul_self, one_mul]
            rw [this]; omega
          have h_ev_v : evalGenWord (n := 4) G v = G i * evalGenWord (n := 4) G u := by
            have := ih u hu_le i h_im_u
            have hiu : simpleRefl i * u = v := by simp only [u, ← mul_assoc, s4_mul_self, one_mul]
            rw [hiu] at this
            exact this.symm
          have h_mv : ¬ coxeterLen (simpleRefl m * v) < coxeterLen v := by
            have : simpleRefl m * v = w := by simp only [v, ← mul_assoc, s4_mul_self, one_mul]
            rw [this]; omega
          have h_ev_w : evalGenWord (n := 4) G w = G m * evalGenWord (n := 4) G v := by
            have := ih v hv_le m h_mv
            have hmv : simpleRefl m * v = w := by simp only [v, ← mul_assoc, s4_mul_self, one_mul]
            rw [hmv] at this
            exact this.symm
          have h_ev_mu : evalGenWord (n := 4) G (simpleRefl m * u) =
              G m * evalGenWord (n := 4) G u :=
            (ih u hu_le m hasc1).symm
          have h_ev_imu : evalGenWord (n := 4) G (simpleRefl i * (simpleRefl m * u)) =
              G i * evalGenWord (n := 4) G (simpleRefl m * u) :=
            (ih (simpleRefl m * u) hmu_le i hasc2).symm
          have hperm_eq : simpleRefl m * (simpleRefl i * w) =
              simpleRefl i * (simpleRefl m * u) := by
            have hbraid_perm : simpleRefl m * simpleRefl i * simpleRefl m =
                simpleRefl i * simpleRefl m * simpleRefl i := by
              rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact s4_braid01
              · exact s4_braid12
            calc
              simpleRefl m * (simpleRefl i * w) =
                  simpleRefl m * simpleRefl i * (simpleRefl m * simpleRefl m * w) := by
                rw [s4_mul_self, one_mul, mul_assoc]
              _ = (simpleRefl m * simpleRefl i * simpleRefl m) * v := by
                simp only [v, mul_assoc]
              _ = (simpleRefl i * simpleRefl m * simpleRefl i) * v := by rw [hbraid_perm]
              _ = simpleRefl i * (simpleRefl m * u) := by simp only [u, mul_assoc]
          have hbraid_G : G m * G i * G m = G i * G m * G i := by
            rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hbraid01
            · exact hbraid12
          have hes : evalGenWord (n := 4) G (simpleRefl i * w) =
              G m * evalGenWord (n := 4) G (simpleRefl m * (simpleRefl i * w)) :=
            evalGenWord_some G hm
          rw [hes, hperm_eq, h_ev_imu, h_ev_mu, h_ev_w, h_ev_v]
          simp only [← mul_assoc]
          rw [hbraid_G]

private lemma evalGenWord_left_s4 {d : ℕ}
    (G : Fin (4 - 1) → Matrix (Fin d) (Fin d) (Polynomial ℤ))
    (hquad : ∀ i : Fin (4 - 1),
      G i * G i = ((Polynomial.X : Polynomial ℤ) - 1) • G i + (Polynomial.X : Polynomial ℤ) • 1)
    (hcomm : G 0 * G 2 = G 2 * G 0)
    (hbraid01 : G 0 * G 1 * G 0 = G 1 * G 0 * G 1)
    (hbraid12 : G 1 * G 2 * G 1 = G 2 * G 1 * G 2)
    (i : Fin (4 - 1)) (w : Equiv.Perm (Fin 4)) :
    G i * evalGenWord (n := 4) G w =
      if coxeterLen (simpleRefl i * w) < coxeterLen w then
        ((Polynomial.X : Polynomial ℤ) - 1) • evalGenWord (n := 4) G w +
          (Polynomial.X : Polynomial ℤ) • evalGenWord (n := 4) G (simpleRefl i * w)
      else
        evalGenWord (n := 4) G (simpleRefl i * w) := by
  by_cases hlt : coxeterLen (simpleRefl i * w) < coxeterLen w
  · rw [if_pos hlt]
    have hasc : ¬ coxeterLen (simpleRefl i * (simpleRefl i * w)) <
        coxeterLen (simpleRefl i * w) := by
      rw [← mul_assoc, s4_mul_self, one_mul]
      omega
    have hw_eq : evalGenWord (n := 4) G w = G i * evalGenWord (n := 4) G (simpleRefl i * w) := by
      have := evalGenWord_ascent_s4 G hcomm hbraid01 hbraid12
        (coxeterLen (simpleRefl i * w)) (simpleRefl i * w) le_rfl i hasc
      rw [← mul_assoc, s4_mul_self, one_mul] at this
      exact this.symm
    conv_lhs => rw [hw_eq]
    rw [← mul_assoc, hquad i, add_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul, ← hw_eq]
  · rw [if_neg hlt]
    exact evalGenWord_ascent_s4 G hcomm hbraid01 hbraid12 (coxeterLen w) w le_rfl i hlt

private lemma evalGenRep_heckeLeftGen_s4 {d : ℕ}
    (G : Fin (4 - 1) → Matrix (Fin d) (Fin d) (Polynomial ℤ))
    (hquad : ∀ i : Fin (4 - 1),
      G i * G i = ((Polynomial.X : Polynomial ℤ) - 1) • G i + (Polynomial.X : Polynomial ℤ) • 1)
    (hcomm : G 0 * G 2 = G 2 * G 0)
    (hbraid01 : G 0 * G 1 * G 0 = G 1 * G 0 * G 1)
    (hbraid12 : G 1 * G 2 * G 1 = G 2 * G 1 * G 2)
    (i : Fin (4 - 1)) (b : Equiv.Perm (Fin 4) → Polynomial ℤ) :
    evalGenRep (n := 4) G (heckeLeftGen i b) = G i * evalGenRep (n := 4) G b := by
  unfold evalGenRep heckeLeftGen
  rw [Matrix.mul_sum]
  have hrhs :
      (∑ w : Equiv.Perm (Fin 4), G i * (b w • evalGenWord (n := 4) G w)) =
        ∑ w : Equiv.Perm (Fin 4),
          b w • (if coxeterLen (simpleRefl i * w) < coxeterLen w then
            ((Polynomial.X : Polynomial ℤ) - 1) • evalGenWord (n := 4) G w +
              (Polynomial.X : Polynomial ℤ) • evalGenWord (n := 4) G (simpleRefl i * w)
          else
            evalGenWord (n := 4) G (simpleRefl i * w)) := by
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Matrix.mul_smul, evalGenWord_left_s4 G hquad hcomm hbraid01 hbraid12 i w]
  rw [hrhs]
  have hsplit_lhs :
      (∑ w : Equiv.Perm (Fin 4),
        (if coxeterLen (simpleRefl i * w) < coxeterLen w then
          b (simpleRefl i * w) + (Polynomial.X - 1) * b w
        else
          Polynomial.X * b (simpleRefl i * w)) • evalGenWord (n := 4) G w) =
      (∑ w : Equiv.Perm (Fin 4),
        if coxeterLen (simpleRefl i * w) < coxeterLen w then
          (b w * (Polynomial.X - 1)) • evalGenWord (n := 4) G w
        else 0) +
      (∑ w : Equiv.Perm (Fin 4),
        (if coxeterLen (simpleRefl i * w) < coxeterLen w then
          b (simpleRefl i * w)
        else
          Polynomial.X * b (simpleRefl i * w)) • evalGenWord (n := 4) G w) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs
    · rw [add_smul, mul_comm (b w), add_comm]
    · rw [zero_add]
  have hsplit_rhs :
      (∑ w : Equiv.Perm (Fin 4),
        b w • (if coxeterLen (simpleRefl i * w) < coxeterLen w then
          ((Polynomial.X : Polynomial ℤ) - 1) • evalGenWord (n := 4) G w +
            (Polynomial.X : Polynomial ℤ) • evalGenWord (n := 4) G (simpleRefl i * w)
        else
          evalGenWord (n := 4) G (simpleRefl i * w))) =
      (∑ w : Equiv.Perm (Fin 4),
        if coxeterLen (simpleRefl i * w) < coxeterLen w then
          (b w * (Polynomial.X - 1)) • evalGenWord (n := 4) G w
        else 0) +
      (∑ w : Equiv.Perm (Fin 4),
        (if coxeterLen (simpleRefl i * w) < coxeterLen w then
          Polynomial.X * b w
        else
          b w) • evalGenWord (n := 4) G (simpleRefl i * w)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs
    · rw [smul_add, smul_smul, smul_smul, mul_comm (b w) Polynomial.X]
    · rw [zero_add]
  rw [hsplit_lhs, hsplit_rhs]
  apply congrArg (_ + ·)
  refine Fintype.sum_equiv (Equiv.mulLeft (simpleRefl i)) _ _ fun w => ?_
  simp only [Equiv.coe_mulLeft, ← mul_assoc, s4_mul_self, one_mul]
  rcases s4_len_step i w with ⟨hlt, heq⟩ | ⟨hnlt, heq⟩
  · have hnlt2 : ¬ coxeterLen w < coxeterLen (simpleRefl i * w) := by omega
    rw [if_pos hlt, if_neg hnlt2]
  · have hlt2 : coxeterLen w < coxeterLen (simpleRefl i * w) := by omega
    rw [if_neg hnlt, if_pos hlt2]

private lemma evalGenRep_heckeLeftAction_s4 {d : ℕ}
    (G : Fin (4 - 1) → Matrix (Fin d) (Fin d) (Polynomial ℤ))
    (hquad : ∀ i : Fin (4 - 1),
      G i * G i = ((Polynomial.X : Polynomial ℤ) - 1) • G i + (Polynomial.X : Polynomial ℤ) • 1)
    (hcomm : G 0 * G 2 = G 2 * G 0)
    (hbraid01 : G 0 * G 1 * G 0 = G 1 * G 0 * G 1)
    (hbraid12 : G 1 * G 2 * G 1 = G 2 * G 1 * G 2)
    (x : Equiv.Perm (Fin 4)) (b : Equiv.Perm (Fin 4) → Polynomial ℤ) :
    evalGenRep (n := 4) G (heckeLeftAction x b) =
      evalGenWord (n := 4) G x * evalGenRep (n := 4) G b := by
  cases h : firstLeftDescent x with
  | none =>
    rw [heckeLeftAction_none b h, evalGenWord_none G h, one_mul]
  | some i =>
    have _hlt : coxeterLen (simpleRefl i * x) < coxeterLen x := firstLeftDescent_some_lt h
    rw [heckeLeftAction_some b h, evalGenWord_some G h,
      evalGenRep_heckeLeftGen_s4 G hquad hcomm hbraid01 hbraid12 i,
      evalGenRep_heckeLeftAction_s4 G hquad hcomm hbraid01 hbraid12 (simpleRefl i * x) b,
      mul_assoc]
termination_by coxeterLen x

private lemma isHeckeRep_evalGenRep_s4 {d : ℕ}
    (G : Fin (4 - 1) → Matrix (Fin d) (Fin d) (Polynomial ℤ))
    (hquad : ∀ i : Fin (4 - 1),
      G i * G i = ((Polynomial.X : Polynomial ℤ) - 1) • G i + (Polynomial.X : Polynomial ℤ) • 1)
    (hcomm : G 0 * G 2 = G 2 * G 0)
    (hbraid01 : G 0 * G 1 * G 0 = G 1 * G 0 * G 1)
    (hbraid12 : G 1 * G 2 * G 1 = G 2 * G 1 * G 2) :
    IsHeckeRep (evalGenRep (n := 4) G) := by
  refine ⟨?_, evalGenRep_add G, evalGenRep_smul G, ?_⟩
  · have hnone : firstLeftDescent (1 : Equiv.Perm (Fin 4)) = none := by decide
    rw [evalGenRep_heckeBasis, evalGenWord_none G hnone]
  · intro a b
    have hmul_eq :
        evalGenRep (n := 4) G (heckeMul a b) =
          ∑ x : Equiv.Perm (Fin 4), a x • evalGenRep (n := 4) G (heckeLeftAction x b) := by
      unfold evalGenRep heckeMul
      calc
        (∑ z : Equiv.Perm (Fin 4),
          (∑ x : Equiv.Perm (Fin 4), a x * heckeLeftAction x b z) • evalGenWord (n := 4) G z) =
            ∑ z : Equiv.Perm (Fin 4), ∑ x : Equiv.Perm (Fin 4),
              (a x * heckeLeftAction x b z) • evalGenWord (n := 4) G z := by
          refine Finset.sum_congr rfl fun z _ => Finset.sum_smul ..
        _ = ∑ x : Equiv.Perm (Fin 4), ∑ z : Equiv.Perm (Fin 4),
              a x • (heckeLeftAction x b z • evalGenWord (n := 4) G z) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => mul_smul ..
        _ = ∑ x : Equiv.Perm (Fin 4),
              a x • ∑ z : Equiv.Perm (Fin 4), heckeLeftAction x b z • evalGenWord (n := 4) G z := by
          refine Finset.sum_congr rfl fun x _ => (Finset.smul_sum ..).symm
    rw [hmul_eq]
    have hact :
        (∑ x : Equiv.Perm (Fin 4), a x • evalGenRep (n := 4) G (heckeLeftAction x b)) =
          ∑ x : Equiv.Perm (Fin 4),
            a x • (evalGenWord (n := 4) G x * evalGenRep (n := 4) G b) :=
      Finset.sum_congr rfl fun x _ => by
        rw [evalGenRep_heckeLeftAction_s4 G hquad hcomm hbraid01 hbraid12 x b]
    rw [hact]
    change (∑ x : Equiv.Perm (Fin 4),
        a x • (evalGenWord (n := 4) G x * evalGenRep (n := 4) G b)) =
      (∑ x : Equiv.Perm (Fin 4), a x • evalGenWord (n := 4) G x) * evalGenRep (n := 4) G b
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun x _ => (Matrix.smul_mul ..).symm

private lemma isHeckeTrace_trace_of_isHeckeRep {n d : ℕ}
    {ρ : (Equiv.Perm (Fin n) → Polynomial ℤ) → Matrix (Fin d) (Fin d) (Polynomial ℤ)}
    (hρ : IsHeckeRep ρ) :
    IsHeckeTrace (fun a => Matrix.trace (ρ a)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b; dsimp only; rw [hρ.2.1, Matrix.trace_add]
  · intro c a; dsimp only; rw [hρ.2.2.1, Matrix.trace_smul, smul_eq_mul]
  · intro a b; dsimp only; rw [hρ.2.2.2, hρ.2.2.2, Matrix.trace_mul_comm]

/-! ### 3. `IsHeckeRep` and `IsHeckeTrace` for `repS4_22`, `repS4_imPerm`, `charS4_22`, `charS4_211` -/

private lemma isHeckeRep_repS4_22 : IsHeckeRep repS4_22 := by
  apply isHeckeRep_evalGenRep_s4
  · intro i
    fin_cases i <;>
      (apply Matrix.ext; intro r c; fin_cases r <;> fin_cases c <;>
        simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, Fin.sum_univ_two, genS4_22] <;>
        simp <;> ring)
  · apply Matrix.ext; intro r c; fin_cases r <;> fin_cases c <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, genS4_22] <;> simp
  · apply Matrix.ext; intro r c; fin_cases r <;> fin_cases c <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, genS4_22] <;> simp
  · apply Matrix.ext; intro r c; fin_cases r <;> fin_cases c <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, genS4_22] <;> simp

private lemma isHeckeRep_repS4_imPerm : IsHeckeRep repS4_imPerm := by
  apply isHeckeRep_evalGenRep_s4
  · intro i
    fin_cases i <;>
      (apply Matrix.ext; intro r c; fin_cases r <;> fin_cases c <;>
        simp [qPermGen, Matrix.mul_apply, Fin.sum_univ_four])
  · apply Matrix.ext; intro r c; fin_cases r <;> fin_cases c <;>
      simp [qPermGen, Matrix.mul_apply, Fin.sum_univ_four]
  · apply Matrix.ext; intro r c; fin_cases r <;> fin_cases c <;>
      simp [qPermGen, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  · apply Matrix.ext; intro r c; fin_cases r <;> fin_cases c <;>
      simp [qPermGen, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma isHeckeTrace_charS4_22 : IsHeckeTrace charS4_22 :=
  isHeckeTrace_trace_of_isHeckeRep isHeckeRep_repS4_22

private lemma heckeSignChar_heckeLeftGen_s4 (i : Fin 3)
    (b : Equiv.Perm (Fin 4) → Polynomial ℤ) :
    heckeSignChar 4 (heckeLeftGen i b) = (-1 : Polynomial ℤ) * heckeSignChar 4 b := by
  unfold heckeSignChar heckeLeftGen
  rw [Finset.mul_sum]
  have hsplit :
      (∑ w : Equiv.Perm (Fin 4),
        (if coxeterLen (simpleRefl i * w) < coxeterLen w then
          b (simpleRefl i * w) + (Polynomial.X - 1) * b w
        else
          Polynomial.X * b (simpleRefl i * w)) * (-1 : Polynomial ℤ) ^ coxeterLen w) =
      (∑ w : Equiv.Perm (Fin 4),
        if coxeterLen (simpleRefl i * w) < coxeterLen w then
          (Polynomial.X - 1) * b w * (-1 : Polynomial ℤ) ^ coxeterLen w
        else 0) +
      (∑ w : Equiv.Perm (Fin 4),
        (if coxeterLen (simpleRefl i * w) < coxeterLen w then
          b (simpleRefl i * w)
        else
          Polynomial.X * b (simpleRefl i * w)) * (-1 : Polynomial ℤ) ^ coxeterLen w) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> ring
  rw [hsplit]
  have hreindex :
      (∑ w : Equiv.Perm (Fin 4),
        (if coxeterLen (simpleRefl i * w) < coxeterLen w then
          b (simpleRefl i * w)
        else
          Polynomial.X * b (simpleRefl i * w)) * (-1 : Polynomial ℤ) ^ coxeterLen w) =
      ∑ w : Equiv.Perm (Fin 4),
        (if coxeterLen (simpleRefl i * w) < coxeterLen w then
          Polynomial.X * b w
        else
          b w) * (-1 : Polynomial ℤ) ^ coxeterLen (simpleRefl i * w) := by
    refine Fintype.sum_equiv (Equiv.mulLeft (simpleRefl i)) _ _ fun w => ?_
    simp only [Equiv.coe_mulLeft, ← mul_assoc, s4_mul_self, one_mul]
    rcases s4_len_step i w with ⟨hlt, heq⟩ | ⟨hnlt, heq⟩
    · have hnlt2 : ¬ coxeterLen w < coxeterLen (simpleRefl i * w) := by omega
      rw [if_pos hlt, if_neg hnlt2]
    · have hlt2 : coxeterLen w < coxeterLen (simpleRefl i * w) := by omega
      rw [if_neg hnlt, if_pos hlt2]
  rw [hreindex, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rcases s4_len_step i w with ⟨hlt, heq⟩ | ⟨hnlt, heq⟩
  · rw [if_pos hlt, if_pos hlt, ← heq, pow_succ]
    ring
  · rw [if_neg hnlt, if_neg hnlt, heq, pow_succ]
    ring

private lemma heckeSignChar_heckeLeftAction_s4 (x : Equiv.Perm (Fin 4))
    (b : Equiv.Perm (Fin 4) → Polynomial ℤ) :
    heckeSignChar 4 (heckeLeftAction x b) =
      (-1 : Polynomial ℤ) ^ coxeterLen x * heckeSignChar 4 b := by
  cases h : firstLeftDescent x with
  | none =>
    rw [heckeLeftAction_none b h]
    have hx1 : x = 1 := s4_firstLeftDescent_none x h
    subst hx1
    have h0 : coxeterLen (1 : Equiv.Perm (Fin 4)) = 0 := by decide
    simp [h0]
  | some i =>
    have hlt : coxeterLen (simpleRefl i * x) < coxeterLen x := firstLeftDescent_some_lt h
    have hstep : coxeterLen (simpleRefl i * x) + 1 = coxeterLen x := by
      rcases s4_len_step i x with ⟨_, heq⟩ | ⟨hnlt, _⟩
      · exact heq
      · exact absurd hlt hnlt
    rw [heckeLeftAction_some b h, heckeSignChar_heckeLeftGen_s4 i,
      heckeSignChar_heckeLeftAction_s4 (simpleRefl i * x) b, ← hstep, pow_succ]
    ring
termination_by coxeterLen x

private lemma isHeckeTrace_heckeSignChar_s4 : IsHeckeTrace (heckeSignChar 4) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    unfold heckeSignChar
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => by ring
  · intro c a
    unfold heckeSignChar
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => by ring
  · intro a b
    have hmul : ∀ u v : Equiv.Perm (Fin 4) → Polynomial ℤ,
        heckeSignChar 4 (heckeMul u v) = heckeSignChar 4 u * heckeSignChar 4 v := by
      intro u v
      unfold heckeSignChar heckeMul
      calc
        (∑ z : Equiv.Perm (Fin 4),
          (∑ x : Equiv.Perm (Fin 4), u x * heckeLeftAction x v z) *
            (-1 : Polynomial ℤ) ^ coxeterLen z) =
            ∑ x : Equiv.Perm (Fin 4), u x * heckeSignChar 4 (heckeLeftAction x v) := by
          trans (∑ z : Equiv.Perm (Fin 4), ∑ x : Equiv.Perm (Fin 4),
            u x * (heckeLeftAction x v z * (-1 : Polynomial ℤ) ^ coxeterLen z))
          · refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => by ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            unfold heckeSignChar
            rw [Finset.mul_sum]
        _ = (∑ x : Equiv.Perm (Fin 4), u x * (-1 : Polynomial ℤ) ^ coxeterLen x) *
            heckeSignChar 4 v := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [heckeSignChar_heckeLeftAction_s4 x v]
          ring
    rw [hmul a b, hmul b a, mul_comm]

private lemma isHeckeTrace_charS4_211 : IsHeckeTrace charS4_211 := by
  have h1 := isHeckeTrace_trace_of_isHeckeRep isHeckeRep_repS4_imPerm
  have h2 := isHeckeTrace_heckeSignChar_s4
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    unfold charS4_211
    have h1a := h1.1 a b
    dsimp only at h1a
    rw [h1a, h2.1]; ring
  · intro c a
    unfold charS4_211
    have h1s := h1.2.1 c a
    dsimp only at h1s
    rw [h1s, h2.2.1]; ring
  · intro a b
    unfold charS4_211
    have h1m := h1.2.2 a b
    dsimp only at h1m
    rw [h1m, h2.2.2]

/-! ### 4. Computable Polynomial Mirror of `ramMNChar` & Character Table Verification -/

private noncomputable def toPoly : List ℤ → Polynomial ℤ
  | [] => 0
  | a :: l => Polynomial.C a + Polynomial.X * toPoly l

private def polyTrim : List ℤ → List ℤ
  | [] => []
  | a :: l =>
    let l' := polyTrim l
    if l' = [] ∧ a = 0 then [] else a :: l'

private def polyAdd : List ℤ → List ℤ → List ℤ
  | [], l => l
  | l, [] => l
  | a :: l1, b :: l2 => (a + b) :: polyAdd l1 l2

private def polyScale (c : ℤ) : List ℤ → List ℤ :=
  List.map (c * ·)

private def polyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: l1, l2 => polyAdd (polyScale a l2) (0 :: polyMul l1 l2)

private def polyPow (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | k + 1 => polyMul p (polyPow p k)

private def polySum : List (List ℤ) → List ℤ
  | [] => []
  | p :: ps => polyAdd p (polySum ps)

private lemma toPoly_polyTrim (l : List ℤ) : toPoly (polyTrim l) = toPoly l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [polyTrim]
    split_ifs with h
    · rcases h with ⟨hl, rfl⟩
      simp [toPoly, ← ih, hl]
    · simp only [toPoly, ih]

private lemma toPoly_polyAdd (l1 l2 : List ℤ) :
    toPoly (polyAdd l1 l2) = toPoly l1 + toPoly l2 := by
  induction l1 generalizing l2 with
  | nil => simp [polyAdd, toPoly]
  | cons a l1 ih =>
    cases l2 with
    | nil => simp [polyAdd, toPoly]
    | cons b l2 =>
      simp only [polyAdd, toPoly, map_add, ih l2]
      ring

private lemma toPoly_polyScale (c : ℤ) (l : List ℤ) :
    toPoly (polyScale c l) = Polynomial.C c * toPoly l := by
  induction l with
  | nil => simp [polyScale, toPoly]
  | cons a l ih =>
    simp only [polyScale, List.map_cons, toPoly, map_mul] at ih ⊢
    rw [ih]
    ring

private lemma toPoly_polyMul (l1 l2 : List ℤ) :
    toPoly (polyMul l1 l2) = toPoly l1 * toPoly l2 := by
  induction l1 with
  | nil => simp [polyMul, toPoly]
  | cons a l1 ih =>
    simp only [polyMul, toPoly_polyAdd, toPoly_polyScale, toPoly, map_zero, zero_add, ih]
    ring

private lemma toPoly_polyPow (p : List ℤ) (k : ℕ) :
    toPoly (polyPow p k) = (toPoly p) ^ k := by
  induction k with
  | zero => simp [polyPow, toPoly]
  | succ k ih =>
    simp only [polyPow, toPoly_polyMul, ih, pow_succ']

private lemma toPoly_polySum (ls : List (List ℤ)) :
    toPoly (polySum ls) = (ls.map toPoly).sum := by
  induction ls with
  | nil => simp [polySum, toPoly]
  | cons p ps ih =>
    simp only [polySum, toPoly_polyAdd, ih, List.map_cons, List.sum_cons]

private def ramMNPoly (lam : List ℕ) : List ℕ → List ℤ
  | [] => if lam = [] then [1] else []
  | m :: rest =>
    polyTrim (polySum ((subPartitions lam m).map (fun nu =>
      if isBrokenBorderStrip lam nu then
        let ll := stripLegLen lam nu
        let cc := stripCompCount lam nu
        if 1 ≤ cc then
          polyMul
            (polyMul
              (polyMul (polyPow [-1] ll) (polyPow [-1, 1] (cc - 1)))
              (polyPow [0, 1] (m - ll - cc)))
            (ramMNPoly nu rest)
        else []
      else [])))

private lemma ramMNChar_eq_toPoly (lam μ : List ℕ) :
    ramMNChar lam μ = toPoly (ramMNPoly lam μ) := by
  induction μ generalizing lam with
  | nil =>
    simp only [ramMNChar, ramMNPoly]
    split_ifs <;> simp [toPoly]
  | cons m rest ih =>
    simp only [ramMNChar, ramMNPoly, toPoly_polyTrim, toPoly_polySum, List.map_map]
    congr 1
    refine List.map_congr_left fun nu _ => ?_
    simp only [Function.comp_apply]
    split_ifs with h1 h2
    · simp only [toPoly_polyMul, toPoly_polyPow, ← ih nu]
      have hneg : toPoly [-1] = (-1 : Polynomial ℤ) := by simp [toPoly]
      have hxm1 : toPoly [-1, 1] = (Polynomial.X : Polynomial ℤ) - 1 := by simp [toPoly]; ring
      have hx : toPoly [0, 1] = (Polynomial.X : Polynomial ℤ) := by simp [toPoly]
      rw [hneg, hxm1, hx]
    · simp [toPoly]
    · simp [toPoly]

private lemma ramMNChar_of_poly {lam μ : List ℕ} {p : List ℤ}
    (h : ramMNPoly lam μ = p) : ramMNChar lam μ = toPoly p := by
  rw [ramMNChar_eq_toPoly, h]

private lemma heckeTrivChar_basis {n : ℕ} (w : Equiv.Perm (Fin n)) :
    heckeTrivChar n (heckeBasis w) = Polynomial.X ^ coxeterLen w := by
  unfold heckeTrivChar heckeBasis
  rw [Finset.sum_eq_single w]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ w) h

private lemma heckeSignChar_basis {n : ℕ} (w : Equiv.Perm (Fin n)) :
    heckeSignChar n (heckeBasis w) = (-1 : Polynomial ℤ) ^ coxeterLen w := by
  unfold heckeSignChar heckeBasis
  rw [Finset.sum_eq_single w]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ w) h

private lemma s3_char_table :
    let s0 : Equiv.Perm (Fin 3) := simpleRefl ⟨0, by omega⟩
    let s1 : Equiv.Perm (Fin 3) := simpleRefl ⟨1, by omega⟩
    let reps3 : List (List ℕ × Equiv.Perm (Fin 3)) :=
      [([1, 1, 1], 1), ([2, 1], s0), ([3], s0 * s1)]
    let irreps3 : List (List ℕ × ((Equiv.Perm (Fin 3) → Polynomial ℤ) → Polynomial ℤ)) :=
      [([3], heckeTrivChar 3), ([2, 1], heckeStdChar 3), ([1, 1, 1], heckeSignChar 3)]
    ∀ r ∈ reps3, ∀ c ∈ irreps3, c.2 (heckeBasis r.2) = ramMNChar c.1 r.1 := by
  intro s0 s1 reps3 irreps3 r hr c hc
  have hnone3 : firstLeftDescent (1 : Equiv.Perm (Fin 3)) = none := by decide
  have hs0_d : firstLeftDescent s0 = some ⟨0, by omega⟩ := by decide
  have hs1_d : firstLeftDescent s1 = some ⟨1, by omega⟩ := by decide
  have hs01_d : firstLeftDescent (s0 * s1) = some ⟨0, by omega⟩ := by decide
  have hs0_sq : simpleRefl ⟨0, by omega⟩ * s0 = 1 := by decide
  have hs1_sq : simpleRefl ⟨1, by omega⟩ * s1 = 1 := by decide
  have hs01_step : simpleRefl ⟨0, by omega⟩ * (s0 * s1) = s1 := by decide
  have hl1 : coxeterLen (1 : Equiv.Perm (Fin 3)) = 0 := by decide
  have hl2 : coxeterLen s0 = 1 := by decide
  have hl3 : coxeterLen (s0 * s1) = 2 := by decide
  have h1 : evalGenWord (qPermGen (n := 3)) 1 = 1 := evalGenWord_none _ hnone3
  have h2 : evalGenWord (qPermGen (n := 3)) s0 = qPermGen ⟨0, by omega⟩ := by
    rw [evalGenWord_some _ hs0_d, hs0_sq, h1, mul_one]
  have h3 : evalGenWord (qPermGen (n := 3)) (s0 * s1) =
      qPermGen ⟨0, by omega⟩ * qPermGen ⟨1, by omega⟩ := by
    rw [evalGenWord_some _ hs01_d, hs01_step, evalGenWord_some _ hs1_d, hs1_sq, h1, mul_one]
  simp only [reps3, irreps3, List.mem_cons, List.not_mem_nil, or_false] at hr hc
  rcases hr with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl
  · rw [ramMNChar_of_poly (p := [1]) (by decide)]
    simp [heckeTrivChar_basis, hl1, toPoly]
  · rw [ramMNChar_of_poly (p := [2]) (by decide)]
    simp [heckeStdChar, qPermRep, evalGenRep_heckeBasis, heckeTrivChar_basis, h1, hl1,
      Matrix.trace, toPoly]; ring
  · rw [ramMNChar_of_poly (p := [1]) (by decide)]
    simp [heckeSignChar_basis, hl1, toPoly]
  · rw [ramMNChar_of_poly (p := [0, 1]) (by decide)]
    simp [heckeTrivChar_basis, hl2, toPoly]
  · rw [ramMNChar_of_poly (p := [-1, 1]) (by decide)]
    simp [heckeStdChar, qPermRep, evalGenRep_heckeBasis, heckeTrivChar_basis, h2, hl2,
      Matrix.trace, Fin.sum_univ_three, qPermGen, toPoly]; ring
  · rw [ramMNChar_of_poly (p := [-1]) (by decide)]
    simp [heckeSignChar_basis, hl2, toPoly]
  · rw [ramMNChar_of_poly (p := [0, 0, 1]) (by decide)]
    simp [heckeTrivChar_basis, hl3, toPoly]; ring
  · rw [ramMNChar_of_poly (p := [0, -1]) (by decide)]
    simp [heckeStdChar, qPermRep, evalGenRep_heckeBasis, heckeTrivChar_basis, h3, hl3,
      Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, qPermGen, toPoly]; ring
  · rw [ramMNChar_of_poly (p := [1]) (by decide)]
    simp [heckeSignChar_basis, hl3, toPoly]

private lemma s4_char_table :
    let s0 : Equiv.Perm (Fin 4) := simpleRefl ⟨0, by omega⟩
    let s1 : Equiv.Perm (Fin 4) := simpleRefl ⟨1, by omega⟩
    let s2 : Equiv.Perm (Fin 4) := simpleRefl ⟨2, by omega⟩
    let reps4 : List (List ℕ × Equiv.Perm (Fin 4)) :=
      [([1, 1, 1, 1], 1), ([2, 1, 1], s0), ([2, 2], s0 * s2),
       ([3, 1], s0 * s1), ([4], s0 * s1 * s2)]
    let irreps4 : List (List ℕ × ((Equiv.Perm (Fin 4) → Polynomial ℤ) → Polynomial ℤ)) :=
      [([4], heckeTrivChar 4), ([3, 1], heckeStdChar 4), ([2, 2], charS4_22),
       ([2, 1, 1], charS4_211), ([1, 1, 1, 1], heckeSignChar 4)]
    ∀ r ∈ reps4, ∀ c ∈ irreps4, c.2 (heckeBasis r.2) = ramMNChar c.1 r.1 := by
  intro s0 s1 s2 reps4 irreps4 r hr c hc
  have hnone4 : firstLeftDescent (1 : Equiv.Perm (Fin 4)) = none := by decide
  have hs0_d : firstLeftDescent s0 = some ⟨0, by omega⟩ := by decide
  have hs1_d : firstLeftDescent s1 = some ⟨1, by omega⟩ := by decide
  have hs2_d : firstLeftDescent s2 = some ⟨2, by omega⟩ := by decide
  have hs02_d : firstLeftDescent (s0 * s2) = some ⟨0, by omega⟩ := by decide
  have hs01_d : firstLeftDescent (s0 * s1) = some ⟨0, by omega⟩ := by decide
  have hs12_d : firstLeftDescent (s1 * s2) = some ⟨1, by omega⟩ := by decide
  have hs012_d : firstLeftDescent (s0 * s1 * s2) = some ⟨0, by omega⟩ := by decide
  have hs0_sq : simpleRefl ⟨0, by omega⟩ * s0 = 1 := by decide
  have hs1_sq : simpleRefl ⟨1, by omega⟩ * s1 = 1 := by decide
  have hs2_sq : simpleRefl ⟨2, by omega⟩ * s2 = 1 := by decide
  have hs02_step : simpleRefl ⟨0, by omega⟩ * (s0 * s2) = s2 := by decide
  have hs01_step : simpleRefl ⟨0, by omega⟩ * (s0 * s1) = s1 := by decide
  have hs12_step : simpleRefl ⟨1, by omega⟩ * (s1 * s2) = s2 := by decide
  have hs012_step : simpleRefl ⟨0, by omega⟩ * (s0 * s1 * s2) = s1 * s2 := by decide
  have hl1 : coxeterLen (1 : Equiv.Perm (Fin 4)) = 0 := by decide
  have hl2 : coxeterLen s0 = 1 := by decide
  have hl3 : coxeterLen (s0 * s2) = 2 := by decide
  have hl4 : coxeterLen (s0 * s1) = 2 := by decide
  have hl5 : coxeterLen (s0 * s1 * s2) = 3 := by decide
  have hw1 : ∀ {d : ℕ} (G : Fin (4 - 1) → Matrix (Fin d) (Fin d) (Polynomial ℤ)),
      evalGenWord (n := 4) G 1 = 1 := fun G => evalGenWord_none G hnone4
  have hw2 : ∀ {d : ℕ} (G : Fin (4 - 1) → Matrix (Fin d) (Fin d) (Polynomial ℤ)),
      evalGenWord (n := 4) G s0 = G 0 := fun G => by
    rw [evalGenWord_some G hs0_d, hs0_sq, hw1, mul_one]; rfl
  have hw3 : ∀ {d : ℕ} (G : Fin (4 - 1) → Matrix (Fin d) (Fin d) (Polynomial ℤ)),
      evalGenWord (n := 4) G (s0 * s2) = G 0 * G 2 := fun G => by
    rw [evalGenWord_some G hs02_d, hs02_step, evalGenWord_some G hs2_d, hs2_sq, hw1, mul_one]; rfl
  have hw4 : ∀ {d : ℕ} (G : Fin (4 - 1) → Matrix (Fin d) (Fin d) (Polynomial ℤ)),
      evalGenWord (n := 4) G (s0 * s1) = G 0 * G 1 := fun G => by
    rw [evalGenWord_some G hs01_d, hs01_step, evalGenWord_some G hs1_d, hs1_sq, hw1, mul_one]; rfl
  have hw5 : ∀ {d : ℕ} (G : Fin (4 - 1) → Matrix (Fin d) (Fin d) (Polynomial ℤ)),
      evalGenWord (n := 4) G (s0 * s1 * s2) = G 0 * (G 1 * G 2) := fun G => by
    rw [evalGenWord_some G hs012_d, hs012_step, evalGenWord_some G hs12_d, hs12_step,
      evalGenWord_some G hs2_d, hs2_sq, hw1, mul_one]; rfl
  simp only [reps4, irreps4, List.mem_cons, List.not_mem_nil, or_false] at hr hc
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl | rfl | rfl
  -- r = [1, 1, 1, 1] (w = 1)
  · rw [ramMNChar_of_poly (p := [1]) (by decide)]
    simp [heckeTrivChar_basis, hl1, toPoly]
  · rw [ramMNChar_of_poly (p := [3]) (by decide)]
    simp [heckeStdChar, qPermRep, evalGenRep_heckeBasis, heckeTrivChar_basis, hw1, hl1,
      Matrix.trace, toPoly]; ring
  · rw [ramMNChar_of_poly (p := [2]) (by decide)]
    simp [charS4_22, repS4_22, evalGenRep_heckeBasis, hw1, Matrix.trace, toPoly]
  · rw [ramMNChar_of_poly (p := [3]) (by decide)]
    simp [charS4_211, repS4_imPerm, evalGenRep_heckeBasis, heckeSignChar_basis, hw1, hl1,
      Matrix.trace, toPoly]; ring
  · rw [ramMNChar_of_poly (p := [1]) (by decide)]
    simp [heckeSignChar_basis, hl1, toPoly]
  -- r = [2, 1, 1] (w = s0)
  · rw [ramMNChar_of_poly (p := [0, 1]) (by decide)]
    simp [heckeTrivChar_basis, hl2, toPoly]
  · rw [ramMNChar_of_poly (p := [-1, 2]) (by decide)]
    simp [heckeStdChar, qPermRep, evalGenRep_heckeBasis, heckeTrivChar_basis, hw2, hl2,
      Matrix.trace, Fin.sum_univ_four, qPermGen, toPoly]; ring
  · rw [ramMNChar_of_poly (p := [-1, 1]) (by decide)]
    simp only [charS4_22, repS4_22, evalGenRep_heckeBasis, hw2, Matrix.trace, Matrix.diag,
      Fin.sum_univ_two, genS4_22, toPoly]
    simp; ring
  · rw [ramMNChar_of_poly (p := [-2, 1]) (by decide)]
    simp [charS4_211, repS4_imPerm, evalGenRep_heckeBasis, heckeSignChar_basis, hw2, hl2,
      Matrix.trace, Fin.sum_univ_four, qPermGen, toPoly]; ring
  · rw [ramMNChar_of_poly (p := [-1]) (by decide)]
    simp [heckeSignChar_basis, hl2, toPoly]
  -- r = [2, 2] (w = s0 * s2)
  · rw [ramMNChar_of_poly (p := [0, 0, 1]) (by decide)]
    simp [heckeTrivChar_basis, hl3, toPoly]; ring
  · rw [ramMNChar_of_poly (p := [0, -2, 1]) (by decide)]
    simp [heckeStdChar, qPermRep, evalGenRep_heckeBasis, heckeTrivChar_basis, hw3, hl3,
      Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, qPermGen, toPoly]; ring
  · rw [ramMNChar_of_poly (p := [1, 0, 1]) (by decide)]
    simp only [charS4_22, repS4_22, evalGenRep_heckeBasis, hw3, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fin.sum_univ_two, genS4_22, toPoly]
    simp; ring
  · rw [ramMNChar_of_poly (p := [1, -2]) (by decide)]
    simp [charS4_211, repS4_imPerm, evalGenRep_heckeBasis, heckeSignChar_basis, hw3, hl3,
      Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, qPermGen, toPoly]; ring
  · rw [ramMNChar_of_poly (p := [1]) (by decide)]
    simp [heckeSignChar_basis, hl3, toPoly]
  -- r = [3, 1] (w = s0 * s1)
  · rw [ramMNChar_of_poly (p := [0, 0, 1]) (by decide)]
    simp [heckeTrivChar_basis, hl4, toPoly]; ring
  · rw [ramMNChar_of_poly (p := [0, -1, 1]) (by decide)]
    simp [heckeStdChar, qPermRep, evalGenRep_heckeBasis, heckeTrivChar_basis, hw4, hl4,
      Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, qPermGen, toPoly]; ring
  · rw [ramMNChar_of_poly (p := [0, -1]) (by decide)]
    simp only [charS4_22, repS4_22, evalGenRep_heckeBasis, hw4, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fin.sum_univ_two, genS4_22, toPoly]
    simp
  · rw [ramMNChar_of_poly (p := [1, -1]) (by decide)]
    simp [charS4_211, repS4_imPerm, evalGenRep_heckeBasis, heckeSignChar_basis, hw4, hl4,
      Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, qPermGen, toPoly]; ring
  · rw [ramMNChar_of_poly (p := [1]) (by decide)]
    simp [heckeSignChar_basis, hl4, toPoly]
  -- r = [4] (w = s0 * s1 * s2)
  · rw [ramMNChar_of_poly (p := [0, 0, 0, 1]) (by decide)]
    simp [heckeTrivChar_basis, hl5, toPoly]; ring
  · rw [ramMNChar_of_poly (p := [0, 0, -1]) (by decide)]
    simp [heckeStdChar, qPermRep, evalGenRep_heckeBasis, heckeTrivChar_basis, hw5, hl5,
      Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, qPermGen, toPoly]; ring
  · rw [ramMNChar_of_poly (p := []) (by decide)]
    simp only [charS4_22, repS4_22, evalGenRep_heckeBasis, hw5, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fin.sum_univ_two, genS4_22, toPoly]
    simp
  · rw [ramMNChar_of_poly (p := [0, 1]) (by decide)]
    simp [charS4_211, repS4_imPerm, evalGenRep_heckeBasis, heckeSignChar_basis, hw5, hl5,
      Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, qPermGen, toPoly]; ring
  · rw [ramMNChar_of_poly (p := [-1]) (by decide)]
    simp [heckeSignChar_basis, hl5, toPoly]; ring

/-! ### 5. Structural Fuel-Based `q = 1` Integer Evaluator & Orthogonality on `S_3` and `S_4` -/

private def evalGenWordIntFuel {n d : ℕ} : ℕ →
    (Fin (n - 1) → Matrix (Fin d) (Fin d) ℤ) → Equiv.Perm (Fin n) → Matrix (Fin d) (Fin d) ℤ
  | 0, _, _ => 1
  | k + 1, G, w =>
    match firstLeftDescent w with
    | none => 1
    | some i => G i * evalGenWordIntFuel k G (simpleRefl i * w)

private lemma eval_one_evalGenWord_fuel {n d : ℕ}
    (G : Fin (n - 1) → Matrix (Fin d) (Fin d) (Polynomial ℤ))
    (GInt : Fin (n - 1) → Matrix (Fin d) (Fin d) ℤ)
    (hG : ∀ i r c, (G i r c).eval 1 = GInt i r c) :
    ∀ (k : ℕ) (w : Equiv.Perm (Fin n)), coxeterLen w ≤ k →
      ∀ r c : Fin d, (evalGenWord G w r c).eval 1 = evalGenWordIntFuel k GInt w r c := by
  intro k
  induction k with
  | zero =>
    intro w hw r c
    have hnone : firstLeftDescent w = none := by
      cases h : firstLeftDescent w with
      | none => rfl
      | some i =>
        have hlt := firstLeftDescent_some_lt h
        omega
    rw [evalGenWord_none G hnone]
    simp only [evalGenWordIntFuel, Matrix.one_apply]
    split_ifs <;> simp
  | succ k ih =>
    intro w hw r c
    cases h : firstLeftDescent w with
    | none =>
      rw [evalGenWord_none G h]
      simp only [evalGenWordIntFuel, h, Matrix.one_apply]
      split_ifs <;> simp
    | some i =>
      have hlt := firstLeftDescent_some_lt h
      have hle : coxeterLen (simpleRefl i * w) ≤ k := by omega
      rw [evalGenWord_some G h]
      simp only [evalGenWordIntFuel, h, Matrix.mul_apply, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.eval_mul, hG i r j, ih (simpleRefl i * w) hle j c]

private lemma eval_one_trace_evalGenWord_fuel {n d : ℕ}
    (G : Fin (n - 1) → Matrix (Fin d) (Fin d) (Polynomial ℤ))
    (GInt : Fin (n - 1) → Matrix (Fin d) (Fin d) ℤ)
    (hG : ∀ i r c, (G i r c).eval 1 = GInt i r c)
    (k : ℕ) (w : Equiv.Perm (Fin n)) (hw : coxeterLen w ≤ k) :
    (Matrix.trace (evalGenWord G w)).eval 1 = Matrix.trace (evalGenWordIntFuel k GInt w) := by
  unfold Matrix.trace Matrix.diag
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => eval_one_evalGenWord_fuel G GInt hG k w hw j j

private lemma s3_coxeterLen_le (w : Equiv.Perm (Fin 3)) : coxeterLen w ≤ 3 := by
  decide +revert

private lemma s4_coxeterLen_le (w : Equiv.Perm (Fin 4)) : coxeterLen w ≤ 6 := by
  decide +revert

private def qPermGenInt {n : ℕ} (i : Fin (n - 1)) : Matrix (Fin n) (Fin n) ℤ :=
  fun r c =>
    if r.val = i.val ∧ c.val = i.val then 0
    else if r.val = i.val ∧ c.val = i.val + 1 then 1
    else if r.val = i.val + 1 ∧ c.val = i.val then 1
    else if r.val = i.val + 1 ∧ c.val = i.val + 1 then 0
    else if r = c then 1
    else 0

private def genS4_22_Int (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℤ :=
  if i.val = 1 then
    fun r c =>
      match r.val, c.val with
      | 0, 0 => -1
      | 0, 1 => 0
      | 1, 0 => 1
      | _, _ => 1
  else
    fun r c =>
      match r.val, c.val with
      | 0, 0 => 1
      | 0, 1 => 1
      | 1, 0 => 0
      | _, _ => -1

private def genS4_imPerm_Int (i : Fin 3) : Matrix (Fin 4) (Fin 4) ℤ :=
  -qPermGenInt i

private lemma eval_one_qPermGen {n : ℕ} (i : Fin (n - 1)) (r c : Fin n) :
    (qPermGen i r c).eval 1 = qPermGenInt i r c := by
  unfold qPermGen qPermGenInt
  split_ifs <;> simp

private lemma eval_one_genS4_22 (i : Fin 3) (r c : Fin 2) :
    (genS4_22 i r c).eval 1 = genS4_22_Int i r c := by
  fin_cases i <;> fin_cases r <;> fin_cases c <;> simp [genS4_22, genS4_22_Int]

private lemma eval_one_genS4_imPerm (i : Fin 3) (r c : Fin 4) :
    ((((Polynomial.X : Polynomial ℤ) - 1) • (1 : Matrix (Fin 4) (Fin 4) (Polynomial ℤ)) -
      qPermGen (n := 4) i) r c).eval 1 = genS4_imPerm_Int i r c := by
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    genS4_imPerm_Int, Matrix.neg_apply, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_one, sub_self, zero_mul, zero_sub, eval_one_qPermGen]

private lemma eval_one_heckeTrivChar {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (heckeTrivChar n (heckeBasis w)).eval 1 = 1 := by
  rw [heckeTrivChar_basis, Polynomial.eval_pow, Polynomial.eval_X, one_pow]

private lemma eval_one_heckeSignChar {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (heckeSignChar n (heckeBasis w)).eval 1 = (-1 : ℤ) ^ coxeterLen w := by
  rw [heckeSignChar_basis, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one]

private lemma eval_one_heckeStdChar_s3 (w : Equiv.Perm (Fin 3)) :
    (heckeStdChar 3 (heckeBasis w)).eval 1 =
      Matrix.trace (evalGenWordIntFuel 3 (qPermGenInt (n := 3)) w) - 1 := by
  unfold heckeStdChar qPermRep
  rw [Polynomial.eval_sub, evalGenRep_heckeBasis,
    eval_one_trace_evalGenWord_fuel _ _ eval_one_qPermGen 3 w (s3_coxeterLen_le w),
    eval_one_heckeTrivChar]

private lemma eval_one_heckeStdChar_s4 (w : Equiv.Perm (Fin 4)) :
    (heckeStdChar 4 (heckeBasis w)).eval 1 =
      Matrix.trace (evalGenWordIntFuel 6 (qPermGenInt (n := 4)) w) - 1 := by
  unfold heckeStdChar qPermRep
  rw [Polynomial.eval_sub, evalGenRep_heckeBasis,
    eval_one_trace_evalGenWord_fuel _ _ eval_one_qPermGen 6 w (s4_coxeterLen_le w),
    eval_one_heckeTrivChar]

private lemma eval_one_charS4_22 (w : Equiv.Perm (Fin 4)) :
    (charS4_22 (heckeBasis w)).eval 1 =
      Matrix.trace (evalGenWordIntFuel 6 genS4_22_Int w) := by
  unfold charS4_22 repS4_22
  rw [evalGenRep_heckeBasis,
    eval_one_trace_evalGenWord_fuel _ _ eval_one_genS4_22 6 w (s4_coxeterLen_le w)]

private lemma eval_one_charS4_211 (w : Equiv.Perm (Fin 4)) :
    (charS4_211 (heckeBasis w)).eval 1 =
      Matrix.trace (evalGenWordIntFuel 6 genS4_imPerm_Int w) - (-1 : ℤ) ^ coxeterLen w := by
  unfold charS4_211 repS4_imPerm
  rw [Polynomial.eval_sub, evalGenRep_heckeBasis,
    eval_one_trace_evalGenWord_fuel _ _ eval_one_genS4_imPerm 6 w (s4_coxeterLen_le w),
    eval_one_heckeSignChar]

private lemma s3_orthogonality :
    let irreps3 : List (List ℕ × ((Equiv.Perm (Fin 3) → Polynomial ℤ) → Polynomial ℤ)) :=
      [([3], heckeTrivChar 3), ([2, 1], heckeStdChar 3), ([1, 1, 1], heckeSignChar 3)]
    ∀ c1 ∈ irreps3, ∀ c2 ∈ irreps3,
      (∑ w : Equiv.Perm (Fin 3),
        (c1.2 (heckeBasis w)).eval 1 * (c2.2 (heckeBasis w)).eval 1) =
      if c1.1 = c2.1 then 6 else 0 := by
  intro irreps3 c1 hc1 c2 hc2
  simp only [irreps3, List.mem_cons, List.not_mem_nil, or_false] at hc1 hc2
  rcases hc1 with rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl <;>
    simp only [eval_one_heckeTrivChar, eval_one_heckeStdChar_s3, eval_one_heckeSignChar] <;>
    decide

private lemma s4_orthogonality :
    let irreps4 : List (List ℕ × ((Equiv.Perm (Fin 4) → Polynomial ℤ) → Polynomial ℤ)) :=
      [([4], heckeTrivChar 4), ([3, 1], heckeStdChar 4), ([2, 2], charS4_22),
       ([2, 1, 1], charS4_211), ([1, 1, 1, 1], heckeSignChar 4)]
    ∀ c1 ∈ irreps4, ∀ c2 ∈ irreps4,
      (∑ w : Equiv.Perm (Fin 4),
        (c1.2 (heckeBasis w)).eval 1 * (c2.2 (heckeBasis w)).eval 1) =
      if c1.1 = c2.1 then 24 else 0 := by
  intro irreps4 c1 hc1 c2 hc2
  simp only [irreps4, List.mem_cons, List.not_mem_nil, or_false] at hc1 hc2
  rcases hc1 with rfl | rfl | rfl | rfl | rfl <;>
    rcases hc2 with rfl | rfl | rfl | rfl | rfl <;>
    simp only [eval_one_heckeTrivChar, eval_one_heckeStdChar_s4, eval_one_charS4_22,
      eval_one_charS4_211, eval_one_heckeSignChar] <;>
    decide

theorem part5_s3_s4_character_tables :
    IsHeckeRep repS4_22 ∧ IsHeckeRep repS4_imPerm ∧
    IsHeckeTrace charS4_22 ∧ IsHeckeTrace charS4_211 ∧
    (let s0 : Equiv.Perm (Fin 3) := simpleRefl ⟨0, by omega⟩
     let s1 : Equiv.Perm (Fin 3) := simpleRefl ⟨1, by omega⟩
     let reps3 : List (List ℕ × Equiv.Perm (Fin 3)) :=
       [([1, 1, 1], 1), ([2, 1], s0), ([3], s0 * s1)]
     let irreps3 : List (List ℕ × ((Equiv.Perm (Fin 3) → Polynomial ℤ) → Polynomial ℤ)) :=
       [([3], heckeTrivChar 3), ([2, 1], heckeStdChar 3), ([1, 1, 1], heckeSignChar 3)]
     (∀ r ∈ reps3, ∀ c ∈ irreps3, c.2 (heckeBasis r.2) = ramMNChar c.1 r.1) ∧
     (∀ c1 ∈ irreps3, ∀ c2 ∈ irreps3,
       (∑ w : Equiv.Perm (Fin 3),
         (c1.2 (heckeBasis w)).eval 1 * (c2.2 (heckeBasis w)).eval 1) =
       if c1.1 = c2.1 then 6 else 0)) ∧
    (let s0 : Equiv.Perm (Fin 4) := simpleRefl ⟨0, by omega⟩
     let s1 : Equiv.Perm (Fin 4) := simpleRefl ⟨1, by omega⟩
     let s2 : Equiv.Perm (Fin 4) := simpleRefl ⟨2, by omega⟩
     let reps4 : List (List ℕ × Equiv.Perm (Fin 4)) :=
       [([1, 1, 1, 1], 1), ([2, 1, 1], s0), ([2, 2], s0 * s2),
        ([3, 1], s0 * s1), ([4], s0 * s1 * s2)]
     let irreps4 : List (List ℕ × ((Equiv.Perm (Fin 4) → Polynomial ℤ) → Polynomial ℤ)) :=
       [([4], heckeTrivChar 4), ([3, 1], heckeStdChar 4), ([2, 2], charS4_22),
        ([2, 1, 1], charS4_211), ([1, 1, 1, 1], heckeSignChar 4)]
     (∀ r ∈ reps4, ∀ c ∈ irreps4, c.2 (heckeBasis r.2) = ramMNChar c.1 r.1) ∧
     (∀ c1 ∈ irreps4, ∀ c2 ∈ irreps4,
       (∑ w : Equiv.Perm (Fin 4),
         (c1.2 (heckeBasis w)).eval 1 * (c2.2 (heckeBasis w)).eval 1) =
       if c1.1 = c2.1 then 24 else 0)) :=
  ⟨isHeckeRep_repS4_22, isHeckeRep_repS4_imPerm,
   isHeckeTrace_charS4_22, isHeckeTrace_charS4_211,
   ⟨s3_char_table, s3_orthogonality⟩,
   ⟨s4_char_table, s4_orthogonality⟩⟩

end OMA.S_mo_501070.Part5

end Part5Section

-- ==================== PART 6 ====================
section Part6Section

namespace OMA.S_mo_501070.Part6

open OMA.S_mo_501070

/-! ### Section 1: General Kazhdan–Lusztig trace expansion -/

private lemma trace_zero {n : ℕ}
    {τ : (Equiv.Perm (Fin n) → Polynomial ℤ) → Polynomial ℤ}
    (hτ : IsHeckeTrace τ) :
    τ (fun _ => 0) = 0 := by
  have h := hτ.2.1 0 (fun _ => 0)
  simpa using h

private lemma trace_sum_basis {n : ℕ}
    {τ : (Equiv.Perm (Fin n) → Polynomial ℤ) → Polynomial ℤ}
    (hτ : IsHeckeTrace τ)
    (f : Equiv.Perm (Fin n) → Polynomial ℤ)
    (s : Finset (Equiv.Perm (Fin n))) :
    τ (fun z => ∑ x ∈ s, f x * heckeBasis x z) =
      ∑ x ∈ s, f x * τ (heckeBasis x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [trace_zero hτ]
  | @insert a s ha ih =>
    have hfun :
        (fun z => ∑ x ∈ insert a s, f x * heckeBasis x z) =
          fun z => f a * heckeBasis a z + ∑ x ∈ s, f x * heckeBasis x z := by
      funext z
      exact Finset.sum_insert ha
    rw [hfun, hτ.1, hτ.2.1, ih, Finset.sum_insert ha]

private lemma klElem_eq_sum_basis {n : ℕ}
    (P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ)
    (w : Equiv.Perm (Fin n)) :
    klElem P w = fun z => ∑ x : Equiv.Perm (Fin n), P x w * heckeBasis x z := by
  funext z
  simp only [klElem, heckeBasis]
  rw [Finset.sum_eq_single z]
  · simp
  · intro b _ hbz
    simp [hbz.symm]
  · intro hz
    exact absurd (Finset.mem_univ z) hz

private lemma part6_trace_expansion :
    ∀ (n : ℕ) (τ : (Equiv.Perm (Fin n) → Polynomial ℤ) → Polynomial ℤ)
      (P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ) (w : Equiv.Perm (Fin n)),
      IsHeckeTrace τ →
      τ (klElem P w) = ∑ x : Equiv.Perm (Fin n), P x w * τ (heckeBasis x) := by
  intro n τ P w hτ
  rw [klElem_eq_sum_basis P w]
  exact trace_sum_basis hτ (fun x => P x w) Finset.univ

/-! ### Section 2: Computable `List ℤ` polynomial engine -/

private noncomputable def toPoly : List ℤ → Polynomial ℤ
  | [] => 0
  | a :: r => Polynomial.C a + Polynomial.X * toPoly r

private def pAdd : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: pAdd xs ys

private def pNeg (xs : List ℤ) : List ℤ :=
  xs.map (fun x => -x)

private def pSub (xs ys : List ℤ) : List ℤ :=
  pAdd xs (pNeg ys)

private def pScale (c : ℤ) (xs : List ℤ) : List ℤ :=
  xs.map (fun x => c * x)

private def pMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: xs, ys => pAdd (pScale x ys) (0 :: pMul xs ys)

private def pPow (xs : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | k + 1 => pMul xs (pPow xs k)

private def pSum : List (List ℤ) → List ℤ
  | [] => []
  | x :: xs => pAdd x (pSum xs)

private lemma toPoly_pAdd (xs ys : List ℤ) :
    toPoly (pAdd xs ys) = toPoly xs + toPoly ys := by
  induction xs generalizing ys with
  | nil => simp [pAdd, toPoly]
  | cons x xs ih =>
    cases ys with
    | nil => simp [pAdd, toPoly]
    | cons y ys =>
      simp only [pAdd, toPoly, ih, map_add, mul_add]
      ring

private lemma toPoly_pNeg (xs : List ℤ) :
    toPoly (pNeg xs) = -toPoly xs := by
  induction xs with
  | nil => simp [pNeg, toPoly]
  | cons x xs ih =>
    rw [pNeg, List.map_cons, toPoly, toPoly, map_neg, ← pNeg, ih]
    ring

private lemma toPoly_pSub (xs ys : List ℤ) :
    toPoly (pSub xs ys) = toPoly xs - toPoly ys := by
  rw [pSub, toPoly_pAdd, toPoly_pNeg, sub_eq_add_neg]

private lemma toPoly_pScale (c : ℤ) (xs : List ℤ) :
    toPoly (pScale c xs) = Polynomial.C c * toPoly xs := by
  induction xs with
  | nil => simp [pScale, toPoly]
  | cons x xs ih =>
    rw [pScale, List.map_cons, toPoly, toPoly, map_mul, ← pScale, ih]
    ring

private lemma toPoly_pMul (xs ys : List ℤ) :
    toPoly (pMul xs ys) = toPoly xs * toPoly ys := by
  induction xs with
  | nil => simp [pMul, toPoly]
  | cons x xs ih =>
    simp only [pMul, toPoly_pAdd, toPoly_pScale, toPoly, map_zero, zero_add, ih]
    ring

private lemma toPoly_pPow (xs : List ℤ) (k : ℕ) :
    toPoly (pPow xs k) = (toPoly xs) ^ k := by
  induction k with
  | zero => simp [pPow, toPoly]
  | succ k ih =>
    rw [pPow, toPoly_pMul, ih, pow_succ']

private lemma toPoly_pSum (Ls : List (List ℤ)) :
    toPoly (pSum Ls) = (Ls.map toPoly).sum := by
  induction Ls with
  | nil => simp [pSum, toPoly]
  | cons L Ls ih =>
    simp [pSum, toPoly_pAdd, ih]

private lemma coeff_toPoly (L : List ℤ) (k : ℕ) :
    (toPoly L).coeff k = L.getD k 0 := by
  induction L generalizing k with
  | nil => simp [toPoly]
  | cons a r ih =>
    cases k with
    | zero => simp [toPoly]
    | succ k =>
      rw [toPoly, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul, ih]
      rfl

private lemma getD_of_length_le (L : List ℤ) {k : ℕ} (hk : L.length ≤ k) :
    L.getD k 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]

private lemma toPoly_eq_of_getD (L1 L2 : List ℤ)
    (h : (List.range (max L1.length L2.length)).all
      (fun k => decide (L1.getD k 0 = L2.getD k 0)) = true) :
    toPoly L1 = toPoly L2 := by
  ext k
  rw [coeff_toPoly, coeff_toPoly]
  by_cases hk : k < max L1.length L2.length
  · have hmem : k ∈ List.range (max L1.length L2.length) := List.mem_range.mpr hk
    exact of_decide_eq_true (List.all_eq_true.mp h k hmem)
  · have h1 : L1.length ≤ k := by omega
    have h2 : L2.length ≤ k := by omega
    rw [getD_of_length_le L1 h1, getD_of_length_le L2 h2]

private lemma isNonnegPalindromic_toPoly (d : ℕ) (L : List ℤ)
    (h1 : (List.range L.length).all (fun k => decide (0 ≤ L.getD k 0)) = true)
    (h2 : (List.range (d + 1)).all (fun k => decide (L.getD k 0 = L.getD (d - k) 0)) = true)
    (h3 : (List.range L.length).all (fun k => decide (k ≤ d ∨ L.getD k 0 = 0)) = true) :
    IsNonnegPalindromic d (toPoly L) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    rw [coeff_toPoly]
    by_cases hk : k < L.length
    · exact of_decide_eq_true (List.all_eq_true.mp h1 k (List.mem_range.mpr hk))
    · rw [getD_of_length_le L (by omega)]
  · intro k hkd
    rw [coeff_toPoly, coeff_toPoly]
    exact of_decide_eq_true (List.all_eq_true.mp h2 k (List.mem_range.mpr (by omega)))
  · intro k hdk
    rw [coeff_toPoly]
    by_cases hk : k < L.length
    · have hdisj := of_decide_eq_true (List.all_eq_true.mp h3 k (List.mem_range.mpr hk))
      rcases hdisj with hle | hzero
      · omega
      · exact hzero
    · exact getD_of_length_le L (by omega)

/-! ### Section 3: Fast list-based `Fin` sums, Bruhat order, and Coxeter length -/

private lemma sum_univ_eq_list_sum {α : Type*} [Fintype α] [DecidableEq α]
    (L : List α) (hnd : L.Nodup) (hlen : L.length = Fintype.card α)
    (f : α → Polynomial ℤ) :
    (∑ x : α, f x) = (L.map f).sum := by
  have huniv : L.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup hnd, hlen]
  rw [← huniv, List.sum_toFinset _ hnd]

private lemma sum_fin_eq_list_sum (d : ℕ) (f : Fin d → Polynomial ℤ) :
    (∑ i : Fin d, f i) = ((List.finRange d).map f).sum :=
  sum_univ_eq_list_sum (List.finRange d) (List.nodup_finRange d) (by simp) f

private lemma card_filter_fin_eq_length {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      ((List.finRange n).filter (fun a => decide (p a))).length := by
  have hnd : ((List.finRange n).filter (fun a => decide (p a))).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext a
  simp

private def bruhatLeB {n : ℕ} (x y : Equiv.Perm (Fin n)) : Bool :=
  (List.finRange n).all fun i =>
    (List.finRange n).all fun j =>
      decide (((List.finRange n).filter (fun a => decide (a ≤ i ∧ y a ≤ j))).length ≤
              ((List.finRange n).filter (fun a => decide (a ≤ i ∧ x a ≤ j))).length)

private lemma bruhatLeB_iff {n : ℕ} (x y : Equiv.Perm (Fin n)) :
    bruhatLeB x y = true ↔ BruhatLe x y := by
  simp only [bruhatLeB, BruhatLe, List.all_eq_true, List.mem_finRange, forall_true_left,
    decide_eq_true_eq, card_filter_fin_eq_length]

private def coxeterLenB {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  (((List.finRange n).flatMap (fun i => (List.finRange n).map (fun j => (i, j)))).filter
    (fun p => decide (p.1 < p.2 ∧ w p.2 < w p.1))).length

private lemma coxeterLenB_eq {n : ℕ} (w : Equiv.Perm (Fin n)) :
    coxeterLenB w = coxeterLen w := by
  unfold coxeterLenB coxeterLen
  let pairs : List (Fin n × Fin n) :=
    (List.finRange n).flatMap (fun i => (List.finRange n).map (fun j => (i, j)))
  have hnd_pairs : pairs.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro i _
      exact (List.nodup_finRange n).map (fun a b h => by cases h; rfl)
    · exact (List.nodup_finRange n).imp fun {i j} hij p hp1 hp2 => by
        simp only [List.mem_map] at hp1 hp2
        rcases hp1 with ⟨_, _, rfl⟩
        rcases hp2 with ⟨_, _, h⟩
        exact hij (Prod.mk.inj h).1.symm
  have hnd : (pairs.filter (fun p => decide (p.1 < p.2 ∧ w p.2 < w p.1))).Nodup :=
    hnd_pairs.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext ⟨i, j⟩
  simp [pairs]

private def firstLeftDescentB {n : ℕ} (w : Equiv.Perm (Fin n)) : Option (Fin (n - 1)) :=
  (List.finRange (n - 1)).find?
    (fun i => decide (coxeterLenB (simpleRefl i * w) < coxeterLenB w))

private lemma firstLeftDescentB_lt {n : ℕ} {w : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (h : firstLeftDescentB w = some i) :
    coxeterLenB (simpleRefl i * w) < coxeterLenB w := by
  unfold firstLeftDescentB at h
  have hmem := List.find?_some h
  exact of_decide_eq_true hmem

private lemma firstLeftDescentB_eq {n : ℕ} (w : Equiv.Perm (Fin n)) :
    firstLeftDescentB w = firstLeftDescent w := by
  unfold firstLeftDescentB firstLeftDescent
  congr 1
  funext i
  rw [coxeterLenB_eq, coxeterLenB_eq]

/-! ### Section 4: Computable matrix representation and character engine -/

private def matOneP (d : ℕ) : Fin d → Fin d → List ℤ :=
  fun r c => if r = c then [1] else []

private def matMulP {d : ℕ} (A B : Fin d → Fin d → List ℤ) : Fin d → Fin d → List ℤ :=
  fun r c => pSum ((List.finRange d).map (fun k => pMul (A r k) (B k c)))

private def matTraceP {d : ℕ} (A : Fin d → Fin d → List ℤ) : List ℤ :=
  pSum ((List.finRange d).map (fun r => A r r))

private lemma toPoly_matOneP (d : ℕ) (r c : Fin d) :
    toPoly (matOneP d r c) = (1 : Matrix (Fin d) (Fin d) (Polynomial ℤ)) r c := by
  by_cases h : r = c <;> simp [matOneP, h, toPoly, Matrix.one_apply]

private lemma toPoly_matMulP {d : ℕ}
    (A B : Fin d → Fin d → List ℤ)
    (M N : Matrix (Fin d) (Fin d) (Polynomial ℤ))
    (hA : ∀ r c, toPoly (A r c) = M r c)
    (hB : ∀ r c, toPoly (B r c) = N r c)
    (r c : Fin d) :
    toPoly (matMulP A B r c) = (M * N) r c := by
  rw [matMulP, toPoly_pSum, List.map_map, Matrix.mul_apply, sum_fin_eq_list_sum]
  congr 1
  apply List.map_congr_left
  intro k _
  simp [Function.comp, toPoly_pMul, hA, hB]

private lemma toPoly_matTraceP {d : ℕ}
    (A : Fin d → Fin d → List ℤ)
    (M : Matrix (Fin d) (Fin d) (Polynomial ℤ))
    (hA : ∀ r c, toPoly (A r c) = M r c) :
    toPoly (matTraceP A) = Matrix.trace M := by
  rw [matTraceP, toPoly_pSum, List.map_map, Matrix.trace, sum_fin_eq_list_sum]
  congr 1
  apply List.map_congr_left
  intro r _
  simp [Function.comp, Matrix.diag, hA]

private def evalGenWordAux {n d : ℕ}
    (Gp : Fin (n - 1) → Fin d → Fin d → List ℤ) :
    ℕ → Equiv.Perm (Fin n) → Fin d → Fin d → List ℤ
  | 0, _ => matOneP d
  | fuel + 1, w =>
    match firstLeftDescentB w with
    | none => matOneP d
    | some i => matMulP (Gp i) (evalGenWordAux Gp fuel (simpleRefl i * w))

private def evalGenWordP {n d : ℕ}
    (Gp : Fin (n - 1) → Fin d → Fin d → List ℤ)
    (w : Equiv.Perm (Fin n)) : Fin d → Fin d → List ℤ :=
  evalGenWordAux Gp (coxeterLenB w) w

private lemma evalGenWord_eq_one {n d : ℕ}
    (G : Fin (n - 1) → Matrix (Fin d) (Fin d) (Polynomial ℤ))
    (w : Equiv.Perm (Fin n)) (h : firstLeftDescent w = none) :
    evalGenWord G w = 1 := by
  rw [evalGenWord]
  split
  · rfl
  · rename_i i h2
    rw [h] at h2
    cases h2

private lemma evalGenWord_eq_mul {n d : ℕ}
    (G : Fin (n - 1) → Matrix (Fin d) (Fin d) (Polynomial ℤ))
    (w : Equiv.Perm (Fin n)) {i : Fin (n - 1)} (h : firstLeftDescent w = some i) :
    evalGenWord G w = G i * evalGenWord G (simpleRefl i * w) := by
  rw [evalGenWord]
  split
  · rename_i h2
    rw [h] at h2
    cases h2
  · rename_i j h2
    rw [h] at h2
    cases h2
    rfl

private lemma toPoly_evalGenWordAux {n d : ℕ}
    (Gp : Fin (n - 1) → Fin d → Fin d → List ℤ)
    (G : Fin (n - 1) → Matrix (Fin d) (Fin d) (Polynomial ℤ))
    (hG : ∀ i r c, toPoly (Gp i r c) = G i r c) :
    ∀ (fuel : ℕ) (w : Equiv.Perm (Fin n)), coxeterLenB w ≤ fuel →
      ∀ r c, toPoly (evalGenWordAux Gp fuel w r c) = evalGenWord G w r c := by
  intro fuel
  induction fuel with
  | zero =>
    intro w hw r c
    have hnone : firstLeftDescentB w = none := by
      cases h : firstLeftDescentB w with
      | none => rfl
      | some i =>
        have hlt := firstLeftDescentB_lt h
        omega
    have hfd : firstLeftDescent w = none := by rw [← firstLeftDescentB_eq, hnone]
    rw [evalGenWordAux, evalGenWord_eq_one G w hfd]
    exact toPoly_matOneP d r c
  | succ fuel ih =>
    intro w hw r c
    rw [evalGenWordAux]
    cases h : firstLeftDescentB w with
    | none =>
      have hfd : firstLeftDescent w = none := by rw [← firstLeftDescentB_eq, h]
      rw [evalGenWord_eq_one G w hfd]
      exact toPoly_matOneP d r c
    | some i =>
      have hlt := firstLeftDescentB_lt h
      have hfd : firstLeftDescent w = some i := by rw [← firstLeftDescentB_eq, h]
      rw [evalGenWord_eq_mul G w hfd]
      exact toPoly_matMulP (Gp i) (evalGenWordAux Gp fuel (simpleRefl i * w))
        (G i) (evalGenWord G (simpleRefl i * w))
        (hG i) (ih (simpleRefl i * w) (by omega)) r c

private lemma toPoly_evalGenWordP {n d : ℕ}
    (Gp : Fin (n - 1) → Fin d → Fin d → List ℤ)
    (G : Fin (n - 1) → Matrix (Fin d) (Fin d) (Polynomial ℤ))
    (hG : ∀ i r c, toPoly (Gp i r c) = G i r c)
    (w : Equiv.Perm (Fin n)) :
    ∀ r c, toPoly (evalGenWordP Gp w r c) = evalGenWord G w r c :=
  toPoly_evalGenWordAux Gp G hG (coxeterLenB w) w le_rfl

private lemma trace_evalGenRep {n d : ℕ}
    (G : Fin (n - 1) → Matrix (Fin d) (Fin d) (Polynomial ℤ))
    (a : Equiv.Perm (Fin n) → Polynomial ℤ) :
    Matrix.trace (evalGenRep G a) =
      ∑ w : Equiv.Perm (Fin n), a w * Matrix.trace (evalGenWord G w) := by
  rw [evalGenRep, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [Matrix.trace_smul, smul_eq_mul]

private def qPermGenP {n : ℕ} (i : Fin (n - 1)) : Fin n → Fin n → List ℤ :=
  fun r c =>
    if r.val = i.val ∧ c.val = i.val then []
    else if r.val = i.val ∧ c.val = i.val + 1 then [0, 1]
    else if r.val = i.val + 1 ∧ c.val = i.val then [1]
    else if r.val = i.val + 1 ∧ c.val = i.val + 1 then [-1, 1]
    else if r = c then [0, 1]
    else []

private lemma toPoly_qPermGenP {n : ℕ} (i : Fin (n - 1)) (r c : Fin n) :
    toPoly (qPermGenP i r c) = qPermGen i r c := by
  unfold qPermGenP qPermGen
  split_ifs <;> (simp [toPoly]; try ring)

private def genS4_22P (i : Fin 3) : Fin 2 → Fin 2 → List ℤ :=
  if i.val = 1 then
    fun r c =>
      match r.val, c.val with
      | 0, 0 => [-1]
      | 0, 1 => []
      | 1, 0 => [1]
      | _, _ => [0, 1]
  else
    fun r c =>
      match r.val, c.val with
      | 0, 0 => [0, 1]
      | 0, 1 => [0, 1]
      | 1, 0 => []
      | _, _ => [-1]

private lemma toPoly_genS4_22P (i : Fin 3) (r c : Fin 2) :
    toPoly (genS4_22P i r c) = genS4_22 i r c := by
  unfold genS4_22P genS4_22
  split_ifs with h
  · fin_cases r <;> fin_cases c <;> simp [h, toPoly]
  · fin_cases r <;> fin_cases c <;> simp [h, toPoly]

private def genS4_imPermP (i : Fin 3) : Fin 4 → Fin 4 → List ℤ :=
  fun r c => pSub (if r = c then [-1, 1] else []) (qPermGenP (n := 4) i r c)

private lemma toPoly_genS4_imPermP (i : Fin 3) (r c : Fin 4) :
    toPoly (genS4_imPermP i r c) =
      (((Polynomial.X : Polynomial ℤ) - 1) • (1 : Matrix (Fin 4) (Fin 4) (Polynomial ℤ)) -
        qPermGen (n := 4) i) r c := by
  rw [genS4_imPermP, toPoly_pSub, toPoly_qPermGenP, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply]
  by_cases h : r = c
  · simp [h, toPoly]; ring
  · simp [h, toPoly]

/-! ### Section 5: Explicit enumerations of `S_3` and `S_4` and KL polynomials -/

private def s3_0 : Equiv.Perm (Fin 3) := simpleRefl ⟨0, by omega⟩
private def s3_1 : Equiv.Perm (Fin 3) := simpleRefl ⟨1, by omega⟩

private def listS3 : List (Equiv.Perm (Fin 3)) :=
  [1, s3_0, s3_1, s3_0 * s3_1, s3_1 * s3_0, s3_0 * s3_1 * s3_0]

private lemma listS3_nodup : listS3.Nodup := by decide

private lemma listS3_length : listS3.length = Fintype.card (Equiv.Perm (Fin 3)) := by
  rw [Fintype.card_perm, Fintype.card_fin]
  decide

private def s4_0 : Equiv.Perm (Fin 4) := simpleRefl ⟨0, by omega⟩
private def s4_1 : Equiv.Perm (Fin 4) := simpleRefl ⟨1, by omega⟩
private def s4_2 : Equiv.Perm (Fin 4) := simpleRefl ⟨2, by omega⟩

private def listS4 : List (Equiv.Perm (Fin 4)) :=
  ([1, s4_2, s4_1 * s4_2, s4_0 * s4_1 * s4_2] : List (Equiv.Perm (Fin 4))).flatMap fun c =>
    ([1, s4_0, s4_1, s4_0 * s4_1, s4_1 * s4_0, s4_0 * s4_1 * s4_0] : List (Equiv.Perm (Fin 4))).map
      fun u => c * u

private lemma listS4_nodup : listS4.Nodup := by decide

private lemma listS4_length : listS4.length = Fintype.card (Equiv.Perm (Fin 4)) := by
  rw [Fintype.card_perm, Fintype.card_fin]
  decide

private def klPolyS3P (x y : Equiv.Perm (Fin 3)) : List ℤ :=
  if bruhatLeB x y then [1] else []

private lemma toPoly_klPolyS3P (x y : Equiv.Perm (Fin 3)) :
    toPoly (klPolyS3P x y) = klPolyS3 x y := by
  unfold klPolyS3P klPolyS3
  by_cases h : bruhatLeB x y = true
  · have hb : BruhatLe x y := (bruhatLeB_iff x y).mp h
    simp [h, hb, toPoly]
  · have hb : ¬ BruhatLe x y := fun hb' => h ((bruhatLeB_iff x y).mpr hb')
    simp [h, hb, toPoly]

private def klPolyS4P (x y : Equiv.Perm (Fin 4)) : List ℤ :=
  let x0 := (x ⟨0, by omega⟩).val
  let x1 := (x ⟨1, by omega⟩).val
  let x2 := (x ⟨2, by omega⟩).val
  let x3 := (x ⟨3, by omega⟩).val
  let y0 := (y ⟨0, by omega⟩).val
  let y1 := (y ⟨1, by omega⟩).val
  let y2 := (y ⟨2, by omega⟩).val
  let y3 := (y ⟨3, by omega⟩).val
  if (y0 = 2 ∧ y1 = 3 ∧ y2 = 0 ∧ y3 = 1 ∧
        ((x0 = 0 ∧ x1 = 1 ∧ x2 = 2 ∧ x3 = 3) ∨
         (x0 = 0 ∧ x1 = 2 ∧ x2 = 1 ∧ x3 = 3))) ∨
     (y0 = 3 ∧ y1 = 1 ∧ y2 = 2 ∧ y3 = 0 ∧
        ((x0 = 0 ∧ x1 = 1 ∧ x2 = 2 ∧ x3 = 3) ∨
         (x0 = 1 ∧ x1 = 0 ∧ x2 = 2 ∧ x3 = 3) ∨
         (x0 = 0 ∧ x1 = 1 ∧ x2 = 3 ∧ x3 = 2) ∨
         (x0 = 1 ∧ x1 = 0 ∧ x2 = 3 ∧ x3 = 2))) then
    [1, 1]
  else if bruhatLeB x y then [1] else []

private lemma toPoly_klPolyS4P (x y : Equiv.Perm (Fin 4)) :
    toPoly (klPolyS4P x y) = klPolyS4 x y := by
  unfold klPolyS4P klPolyS4
  dsimp only
  by_cases h1 :
      ((y ⟨0, by omega⟩).val = 2 ∧ (y ⟨1, by omega⟩).val = 3 ∧
        (y ⟨2, by omega⟩).val = 0 ∧ (y ⟨3, by omega⟩).val = 1 ∧
        (((x ⟨0, by omega⟩).val = 0 ∧ (x ⟨1, by omega⟩).val = 1 ∧
          (x ⟨2, by omega⟩).val = 2 ∧ (x ⟨3, by omega⟩).val = 3) ∨
         ((x ⟨0, by omega⟩).val = 0 ∧ (x ⟨1, by omega⟩).val = 2 ∧
          (x ⟨2, by omega⟩).val = 1 ∧ (x ⟨3, by omega⟩).val = 3))) ∨
      ((y ⟨0, by omega⟩).val = 3 ∧ (y ⟨1, by omega⟩).val = 1 ∧
        (y ⟨2, by omega⟩).val = 2 ∧ (y ⟨3, by omega⟩).val = 0 ∧
        (((x ⟨0, by omega⟩).val = 0 ∧ (x ⟨1, by omega⟩).val = 1 ∧
          (x ⟨2, by omega⟩).val = 2 ∧ (x ⟨3, by omega⟩).val = 3) ∨
         ((x ⟨0, by omega⟩).val = 1 ∧ (x ⟨1, by omega⟩).val = 0 ∧
          (x ⟨2, by omega⟩).val = 2 ∧ (x ⟨3, by omega⟩).val = 3) ∨
         ((x ⟨0, by omega⟩).val = 0 ∧ (x ⟨1, by omega⟩).val = 1 ∧
          (x ⟨2, by omega⟩).val = 3 ∧ (x ⟨3, by omega⟩).val = 2) ∨
         ((x ⟨0, by omega⟩).val = 1 ∧ (x ⟨1, by omega⟩).val = 0 ∧
          (x ⟨2, by omega⟩).val = 3 ∧ (x ⟨3, by omega⟩).val = 2)))
  · rw [if_pos h1, if_pos h1]
    simp [toPoly]
    ring
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : bruhatLeB x y = true
    · have hb : BruhatLe x y := (bruhatLeB_iff x y).mp h2
      simp [h2, hb, toPoly]
    · have hb : ¬ BruhatLe x y := fun hb' => h2 ((bruhatLeB_iff x y).mpr hb')
      simp [h2, hb, toPoly]

/-! ### Section 6: Computable character evaluators on `S_3` and `S_4` -/

private def trivCharP {n : ℕ} (L : List (Equiv.Perm (Fin n)))
    (a : Equiv.Perm (Fin n) → List ℤ) : List ℤ :=
  pSum (L.map fun x => pMul (a x) (pPow [0, 1] (coxeterLenB x)))

private def signCharP {n : ℕ} (L : List (Equiv.Perm (Fin n)))
    (a : Equiv.Perm (Fin n) → List ℤ) : List ℤ :=
  pSum (L.map fun x => pMul (a x) (pPow [-1] (coxeterLenB x)))

private def repTraceP {n d : ℕ} (L : List (Equiv.Perm (Fin n)))
    (Gp : Fin (n - 1) → Fin d → Fin d → List ℤ)
    (a : Equiv.Perm (Fin n) → List ℤ) : List ℤ :=
  pSum (L.map fun x => pMul (a x) (matTraceP (evalGenWordP Gp x)))

private def stdCharP {n : ℕ} (L : List (Equiv.Perm (Fin n)))
    (a : Equiv.Perm (Fin n) → List ℤ) : List ℤ :=
  pSub (repTraceP L qPermGenP a) (trivCharP L a)

private def charS4_22P (a : Equiv.Perm (Fin 4) → List ℤ) : List ℤ :=
  repTraceP listS4 genS4_22P a

private def charS4_211P (a : Equiv.Perm (Fin 4) → List ℤ) : List ℤ :=
  pSub (repTraceP listS4 genS4_imPermP a) (signCharP listS4 a)

private lemma toPoly_trivCharP {n : ℕ} (L : List (Equiv.Perm (Fin n)))
    (hnd : L.Nodup) (hlen : L.length = Fintype.card (Equiv.Perm (Fin n)))
    (ap : Equiv.Perm (Fin n) → List ℤ) (a : Equiv.Perm (Fin n) → Polynomial ℤ)
    (ha : ∀ x, toPoly (ap x) = a x) :
    toPoly (trivCharP L ap) = heckeTrivChar n a := by
  rw [trivCharP, toPoly_pSum, List.map_map, heckeTrivChar, sum_univ_eq_list_sum L hnd hlen]
  congr 1
  apply List.map_congr_left
  intro x _
  simp [Function.comp, toPoly_pMul, toPoly_pPow, ha, coxeterLenB_eq, toPoly]

private lemma toPoly_signCharP {n : ℕ} (L : List (Equiv.Perm (Fin n)))
    (hnd : L.Nodup) (hlen : L.length = Fintype.card (Equiv.Perm (Fin n)))
    (ap : Equiv.Perm (Fin n) → List ℤ) (a : Equiv.Perm (Fin n) → Polynomial ℤ)
    (ha : ∀ x, toPoly (ap x) = a x) :
    toPoly (signCharP L ap) = heckeSignChar n a := by
  rw [signCharP, toPoly_pSum, List.map_map, heckeSignChar, sum_univ_eq_list_sum L hnd hlen]
  congr 1
  apply List.map_congr_left
  intro x _
  simp [Function.comp, toPoly_pMul, toPoly_pPow, ha, coxeterLenB_eq, toPoly]

private lemma toPoly_repTraceP {n d : ℕ} (L : List (Equiv.Perm (Fin n)))
    (hnd : L.Nodup) (hlen : L.length = Fintype.card (Equiv.Perm (Fin n)))
    (Gp : Fin (n - 1) → Fin d → Fin d → List ℤ)
    (G : Fin (n - 1) → Matrix (Fin d) (Fin d) (Polynomial ℤ))
    (hG : ∀ i r c, toPoly (Gp i r c) = G i r c)
    (ap : Equiv.Perm (Fin n) → List ℤ) (a : Equiv.Perm (Fin n) → Polynomial ℤ)
    (ha : ∀ x, toPoly (ap x) = a x) :
    toPoly (repTraceP L Gp ap) = Matrix.trace (evalGenRep G a) := by
  rw [repTraceP, toPoly_pSum, List.map_map, trace_evalGenRep, sum_univ_eq_list_sum L hnd hlen]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [Function.comp, toPoly_pMul, ha]
  congr 1
  exact toPoly_matTraceP (evalGenWordP Gp x) (evalGenWord G x) (toPoly_evalGenWordP Gp G hG x)

private lemma toPoly_stdCharP {n : ℕ} (L : List (Equiv.Perm (Fin n)))
    (hnd : L.Nodup) (hlen : L.length = Fintype.card (Equiv.Perm (Fin n)))
    (ap : Equiv.Perm (Fin n) → List ℤ) (a : Equiv.Perm (Fin n) → Polynomial ℤ)
    (ha : ∀ x, toPoly (ap x) = a x) :
    toPoly (stdCharP L ap) = heckeStdChar n a := by
  rw [stdCharP, toPoly_pSub, heckeStdChar, qPermRep,
    toPoly_repTraceP L hnd hlen qPermGenP qPermGen toPoly_qPermGenP ap a ha,
    toPoly_trivCharP L hnd hlen ap a ha]

private lemma toPoly_charS4_22P
    (ap : Equiv.Perm (Fin 4) → List ℤ) (a : Equiv.Perm (Fin 4) → Polynomial ℤ)
    (ha : ∀ x, toPoly (ap x) = a x) :
    toPoly (charS4_22P ap) = charS4_22 a := by
  rw [charS4_22P, charS4_22, repS4_22]
  exact toPoly_repTraceP listS4 listS4_nodup listS4_length genS4_22P genS4_22 toPoly_genS4_22P
    ap a ha

private lemma toPoly_charS4_211P
    (ap : Equiv.Perm (Fin 4) → List ℤ) (a : Equiv.Perm (Fin 4) → Polynomial ℤ)
    (ha : ∀ x, toPoly (ap x) = a x) :
    toPoly (charS4_211P ap) = charS4_211 a := by
  rw [charS4_211P, toPoly_pSub, charS4_211, repS4_imPerm,
    toPoly_repTraceP listS4 listS4_nodup listS4_length genS4_imPermP
      (fun i => ((Polynomial.X : Polynomial ℤ) - 1) •
        (1 : Matrix (Fin 4) (Fin 4) (Polynomial ℤ)) - qPermGen (n := 4) i)
      toPoly_genS4_imPermP ap a ha,
    toPoly_signCharP listS4 listS4_nodup listS4_length ap a ha]

/-! ### Section 7: Universal `S_3` KL non-negativity, palindromicity, and exact evaluations -/

private def checkNonnegPalindromic (d : ℕ) (L : List ℤ) : Bool :=
  (List.range L.length).all (fun k => decide (0 ≤ L.getD k 0)) &&
  (List.range (d + 1)).all (fun k => decide (L.getD k 0 = L.getD (d - k) 0)) &&
  (List.range L.length).all (fun k => decide (k ≤ d ∨ L.getD k 0 = 0))

private lemma isNonnegPalindromic_of_check (d : ℕ) (L : List ℤ)
    (h : checkNonnegPalindromic d L = true) :
    IsNonnegPalindromic d (toPoly L) := by
  simp only [checkNonnegPalindromic, Bool.and_eq_true] at h
  exact isNonnegPalindromic_toPoly d L h.1.1 h.1.2 h.2

private lemma listS3_all_mem (w : Equiv.Perm (Fin 3)) : w ∈ listS3 := by
  have huniv : listS3.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup listS3_nodup, listS3_length]
  have hw : w ∈ listS3.toFinset := by
    rw [huniv]
    exact Finset.mem_univ w
  exact List.mem_toFinset.mp hw

private lemma part6_s3_all_palindromic :
    ∀ w : Equiv.Perm (Fin 3),
      IsNonnegPalindromic (coxeterLen w) (heckeTrivChar 3 (klElem klPolyS3 w)) ∧
      IsNonnegPalindromic (coxeterLen w) (heckeStdChar 3 (klElem klPolyS3 w)) ∧
      IsNonnegPalindromic (coxeterLen w) (heckeSignChar 3 (klElem klPolyS3 w)) := by
  have hall :
      listS3.all (fun w =>
        checkNonnegPalindromic (coxeterLenB w) (trivCharP listS3 (fun x => klPolyS3P x w)) &&
        checkNonnegPalindromic (coxeterLenB w) (stdCharP listS3 (fun x => klPolyS3P x w)) &&
        checkNonnegPalindromic (coxeterLenB w) (signCharP listS3 (fun x => klPolyS3P x w))) =
        true := by
    decide
  intro w
  have hw := List.all_eq_true.mp hall w (listS3_all_mem w)
  simp only [Bool.and_eq_true] at hw
  rw [← coxeterLenB_eq w,
    ← toPoly_trivCharP listS3 listS3_nodup listS3_length (fun x => klPolyS3P x w)
      (klElem klPolyS3 w) (fun x => toPoly_klPolyS3P x w),
    ← toPoly_stdCharP listS3 listS3_nodup listS3_length (fun x => klPolyS3P x w)
      (klElem klPolyS3 w) (fun x => toPoly_klPolyS3P x w),
    ← toPoly_signCharP listS3 listS3_nodup listS3_length (fun x => klPolyS3P x w)
      (klElem klPolyS3 w) (fun x => toPoly_klPolyS3P x w)]
  exact ⟨isNonnegPalindromic_of_check _ _ hw.1.1,
    isNonnegPalindromic_of_check _ _ hw.1.2,
    isNonnegPalindromic_of_check _ _ hw.2⟩

private lemma part6_s3_exact :
    heckeStdChar 3 (klElem klPolyS3 (simpleRefl ⟨0, by omega⟩ * simpleRefl ⟨1, by omega⟩)) =
      Polynomial.X ∧
    heckeTrivChar 3 (klElem klPolyS3 (longestPerm 3)) =
      Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X + 1 ∧
    heckeStdChar 3 (klElem klPolyS3 (longestPerm 3)) = 0 ∧
    heckeSignChar 3 (klElem klPolyS3 (longestPerm 3)) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change heckeStdChar 3 (klElem klPolyS3 (s3_0 * s3_1)) = Polynomial.X
    rw [← toPoly_stdCharP listS3 listS3_nodup listS3_length
      (fun x => klPolyS3P x (s3_0 * s3_1)) (klElem klPolyS3 (s3_0 * s3_1))
      (fun x => toPoly_klPolyS3P x _)]
    have h := toPoly_eq_of_getD (stdCharP listS3 (fun x => klPolyS3P x (s3_0 * s3_1))) [0, 1]
      (by decide)
    rw [h]
    simp [toPoly]
  · rw [← toPoly_trivCharP listS3 listS3_nodup listS3_length
      (fun x => klPolyS3P x (longestPerm 3)) (klElem klPolyS3 (longestPerm 3))
      (fun x => toPoly_klPolyS3P x _)]
    have h := toPoly_eq_of_getD (trivCharP listS3 (fun x => klPolyS3P x (longestPerm 3)))
      [1, 2, 2, 1] (by decide)
    rw [h]
    simp [toPoly]
    ring
  · rw [← toPoly_stdCharP listS3 listS3_nodup listS3_length
      (fun x => klPolyS3P x (longestPerm 3)) (klElem klPolyS3 (longestPerm 3))
      (fun x => toPoly_klPolyS3P x _)]
    have h := toPoly_eq_of_getD (stdCharP listS3 (fun x => klPolyS3P x (longestPerm 3)))
      [] (by decide)
    rw [h]
    simp [toPoly]
  · rw [← toPoly_signCharP listS3 listS3_nodup listS3_length
      (fun x => klPolyS3P x (longestPerm 3)) (klElem klPolyS3 (longestPerm 3))
      (fun x => toPoly_klPolyS3P x _)]
    have h := toPoly_eq_of_getD (signCharP listS3 (fun x => klPolyS3P x (longestPerm 3)))
      [] (by decide)
    rw [h]
    simp [toPoly]

/-! ### Section 8: `S_4` singular permutations `w_{3412}`, `w_{4231}`, and `w_0` -/

private lemma part6_s4_perm3412 :
    heckeTrivChar 4 (klElem klPolyS4 perm3412) = (Polynomial.X + 1) ^ 4 ∧
    heckeStdChar 4 (klElem klPolyS4 perm3412) = 2 * Polynomial.X * (Polynomial.X + 1) ^ 2 ∧
    charS4_22 (klElem klPolyS4 perm3412) = Polynomial.X * (Polynomial.X + 1) ^ 2 ∧
    charS4_211 (klElem klPolyS4 perm3412) = 0 ∧
    heckeSignChar 4 (klElem klPolyS4 perm3412) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← toPoly_trivCharP listS4 listS4_nodup listS4_length
      (fun x => klPolyS4P x perm3412) (klElem klPolyS4 perm3412)
      (fun x => toPoly_klPolyS4P x _)]
    have h := toPoly_eq_of_getD (trivCharP listS4 (fun x => klPolyS4P x perm3412))
      [1, 4, 6, 4, 1] (by decide)
    rw [h]; simp [toPoly]; ring
  · rw [← toPoly_stdCharP listS4 listS4_nodup listS4_length
      (fun x => klPolyS4P x perm3412) (klElem klPolyS4 perm3412)
      (fun x => toPoly_klPolyS4P x _)]
    have h := toPoly_eq_of_getD (stdCharP listS4 (fun x => klPolyS4P x perm3412))
      [0, 2, 4, 2] (by decide)
    rw [h]; simp [toPoly]; ring
  · rw [← toPoly_charS4_22P
      (fun x => klPolyS4P x perm3412) (klElem klPolyS4 perm3412)
      (fun x => toPoly_klPolyS4P x _)]
    have h := toPoly_eq_of_getD (charS4_22P (fun x => klPolyS4P x perm3412))
      [0, 1, 2, 1] (by decide)
    rw [h]; simp [toPoly]; ring
  · rw [← toPoly_charS4_211P
      (fun x => klPolyS4P x perm3412) (klElem klPolyS4 perm3412)
      (fun x => toPoly_klPolyS4P x _)]
    have h := toPoly_eq_of_getD (charS4_211P (fun x => klPolyS4P x perm3412))
      [] (by decide)
    rw [h]; simp [toPoly]
  · rw [← toPoly_signCharP listS4 listS4_nodup listS4_length
      (fun x => klPolyS4P x perm3412) (klElem klPolyS4 perm3412)
      (fun x => toPoly_klPolyS4P x _)]
    have h := toPoly_eq_of_getD (signCharP listS4 (fun x => klPolyS4P x perm3412))
      [] (by decide)
    rw [h]; simp [toPoly]

private lemma part6_s4_perm4231 :
    heckeTrivChar 4 (klElem klPolyS4 perm4231) =
      Polynomial.X ^ 5 + 4 * Polynomial.X ^ 4 + 7 * Polynomial.X ^ 3 +
        7 * Polynomial.X ^ 2 + 4 * Polynomial.X + 1 ∧
    heckeStdChar 4 (klElem klPolyS4 perm4231) = Polynomial.X * (Polynomial.X + 1) ^ 3 ∧
    charS4_22 (klElem klPolyS4 perm4231) = 0 ∧
    charS4_211 (klElem klPolyS4 perm4231) = 0 ∧
    heckeSignChar 4 (klElem klPolyS4 perm4231) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← toPoly_trivCharP listS4 listS4_nodup listS4_length
      (fun x => klPolyS4P x perm4231) (klElem klPolyS4 perm4231)
      (fun x => toPoly_klPolyS4P x _)]
    have h := toPoly_eq_of_getD (trivCharP listS4 (fun x => klPolyS4P x perm4231))
      [1, 4, 7, 7, 4, 1] (by decide)
    rw [h]; simp [toPoly]; ring
  · rw [← toPoly_stdCharP listS4 listS4_nodup listS4_length
      (fun x => klPolyS4P x perm4231) (klElem klPolyS4 perm4231)
      (fun x => toPoly_klPolyS4P x _)]
    have h := toPoly_eq_of_getD (stdCharP listS4 (fun x => klPolyS4P x perm4231))
      [0, 1, 3, 3, 1] (by decide)
    rw [h]; simp [toPoly]; ring
  · rw [← toPoly_charS4_22P
      (fun x => klPolyS4P x perm4231) (klElem klPolyS4 perm4231)
      (fun x => toPoly_klPolyS4P x _)]
    have h := toPoly_eq_of_getD (charS4_22P (fun x => klPolyS4P x perm4231))
      [] (by decide)
    rw [h]; simp [toPoly]
  · rw [← toPoly_charS4_211P
      (fun x => klPolyS4P x perm4231) (klElem klPolyS4 perm4231)
      (fun x => toPoly_klPolyS4P x _)]
    have h := toPoly_eq_of_getD (charS4_211P (fun x => klPolyS4P x perm4231))
      [] (by decide)
    rw [h]; simp [toPoly]
  · rw [← toPoly_signCharP listS4 listS4_nodup listS4_length
      (fun x => klPolyS4P x perm4231) (klElem klPolyS4 perm4231)
      (fun x => toPoly_klPolyS4P x _)]
    have h := toPoly_eq_of_getD (signCharP listS4 (fun x => klPolyS4P x perm4231))
      [] (by decide)
    rw [h]; simp [toPoly]

private lemma part6_s4_palindromic :
    ∀ w ∈ ([perm3412, perm4231, longestPerm 4] : List (Equiv.Perm (Fin 4))),
      IsNonnegPalindromic (coxeterLen w) (heckeTrivChar 4 (klElem klPolyS4 w)) ∧
      IsNonnegPalindromic (coxeterLen w) (heckeStdChar 4 (klElem klPolyS4 w)) ∧
      IsNonnegPalindromic (coxeterLen w) (charS4_22 (klElem klPolyS4 w)) ∧
      IsNonnegPalindromic (coxeterLen w) (charS4_211 (klElem klPolyS4 w)) ∧
      IsNonnegPalindromic (coxeterLen w) (heckeSignChar 4 (klElem klPolyS4 w)) := by
  have hall :
      ([perm3412, perm4231, longestPerm 4] : List (Equiv.Perm (Fin 4))).all (fun w =>
        checkNonnegPalindromic (coxeterLenB w) (trivCharP listS4 (fun x => klPolyS4P x w)) &&
        checkNonnegPalindromic (coxeterLenB w) (stdCharP listS4 (fun x => klPolyS4P x w)) &&
        checkNonnegPalindromic (coxeterLenB w) (charS4_22P (fun x => klPolyS4P x w)) &&
        checkNonnegPalindromic (coxeterLenB w) (charS4_211P (fun x => klPolyS4P x w)) &&
        checkNonnegPalindromic (coxeterLenB w) (signCharP listS4 (fun x => klPolyS4P x w))) =
        true := by
    decide
  intro w hw_mem
  have hw := List.all_eq_true.mp hall w hw_mem
  simp only [Bool.and_eq_true] at hw
  rw [← coxeterLenB_eq w,
    ← toPoly_trivCharP listS4 listS4_nodup listS4_length (fun x => klPolyS4P x w)
      (klElem klPolyS4 w) (fun x => toPoly_klPolyS4P x w),
    ← toPoly_stdCharP listS4 listS4_nodup listS4_length (fun x => klPolyS4P x w)
      (klElem klPolyS4 w) (fun x => toPoly_klPolyS4P x w),
    ← toPoly_charS4_22P (fun x => klPolyS4P x w)
      (klElem klPolyS4 w) (fun x => toPoly_klPolyS4P x w),
    ← toPoly_charS4_211P (fun x => klPolyS4P x w)
      (klElem klPolyS4 w) (fun x => toPoly_klPolyS4P x w),
    ← toPoly_signCharP listS4 listS4_nodup listS4_length (fun x => klPolyS4P x w)
      (klElem klPolyS4 w) (fun x => toPoly_klPolyS4P x w)]
  exact ⟨isNonnegPalindromic_of_check _ _ hw.1.1.1.1,
    isNonnegPalindromic_of_check _ _ hw.1.1.1.2,
    isNonnegPalindromic_of_check _ _ hw.1.1.2,
    isNonnegPalindromic_of_check _ _ hw.1.2,
    isNonnegPalindromic_of_check _ _ hw.2⟩

/-! ### Section 9: Main Part 6 Theorem -/

theorem part6_kl_basis_characters :
    (∀ (n : ℕ) (τ : (Equiv.Perm (Fin n) → Polynomial ℤ) → Polynomial ℤ)
      (P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ) (w : Equiv.Perm (Fin n)),
      IsHeckeTrace τ →
      τ (klElem P w) = ∑ x : Equiv.Perm (Fin n), P x w * τ (heckeBasis x)) ∧
    (∀ w : Equiv.Perm (Fin 3),
      IsNonnegPalindromic (coxeterLen w) (heckeTrivChar 3 (klElem klPolyS3 w)) ∧
      IsNonnegPalindromic (coxeterLen w) (heckeStdChar 3 (klElem klPolyS3 w)) ∧
      IsNonnegPalindromic (coxeterLen w) (heckeSignChar 3 (klElem klPolyS3 w))) ∧
    (heckeStdChar 3 (klElem klPolyS3 (simpleRefl ⟨0, by omega⟩ * simpleRefl ⟨1, by omega⟩)) =
        Polynomial.X ∧
      heckeTrivChar 3 (klElem klPolyS3 (longestPerm 3)) =
        Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X + 1 ∧
      heckeStdChar 3 (klElem klPolyS3 (longestPerm 3)) = 0 ∧
      heckeSignChar 3 (klElem klPolyS3 (longestPerm 3)) = 0) ∧
    (heckeTrivChar 4 (klElem klPolyS4 perm3412) = (Polynomial.X + 1) ^ 4 ∧
      heckeStdChar 4 (klElem klPolyS4 perm3412) = 2 * Polynomial.X * (Polynomial.X + 1) ^ 2 ∧
      charS4_22 (klElem klPolyS4 perm3412) = Polynomial.X * (Polynomial.X + 1) ^ 2 ∧
      charS4_211 (klElem klPolyS4 perm3412) = 0 ∧
      heckeSignChar 4 (klElem klPolyS4 perm3412) = 0) ∧
    (heckeTrivChar 4 (klElem klPolyS4 perm4231) =
        Polynomial.X ^ 5 + 4 * Polynomial.X ^ 4 + 7 * Polynomial.X ^ 3 +
          7 * Polynomial.X ^ 2 + 4 * Polynomial.X + 1 ∧
      heckeStdChar 4 (klElem klPolyS4 perm4231) = Polynomial.X * (Polynomial.X + 1) ^ 3 ∧
      charS4_22 (klElem klPolyS4 perm4231) = 0 ∧
      charS4_211 (klElem klPolyS4 perm4231) = 0 ∧
      heckeSignChar 4 (klElem klPolyS4 perm4231) = 0) ∧
    (∀ w ∈ ([perm3412, perm4231, longestPerm 4] : List (Equiv.Perm (Fin 4))),
      IsNonnegPalindromic (coxeterLen w) (heckeTrivChar 4 (klElem klPolyS4 w)) ∧
      IsNonnegPalindromic (coxeterLen w) (heckeStdChar 4 (klElem klPolyS4 w)) ∧
      IsNonnegPalindromic (coxeterLen w) (charS4_22 (klElem klPolyS4 w)) ∧
      IsNonnegPalindromic (coxeterLen w) (charS4_211 (klElem klPolyS4 w)) ∧
      IsNonnegPalindromic (coxeterLen w) (heckeSignChar 4 (klElem klPolyS4 w))) :=
  ⟨part6_trace_expansion, part6_s3_all_palindromic, part6_s3_exact,
    part6_s4_perm3412, part6_s4_perm4231, part6_s4_palindromic⟩

end OMA.S_mo_501070.Part6

end Part6Section

-- ==================== PART 7 ====================
section Part7Section

open scoped BigOperators

namespace OMA.S_mo_501070.Part7

open OMA.S_mo_501070

/-! ### Section 1: Simple Reflections and Coxeter Length (Inversion Number) -/

private lemma simpleRefl_mul_self {n : ℕ} (i : Fin (n - 1)) :
    simpleRefl i * simpleRefl i = 1 := by
  ext x
  simp [simpleRefl]

private lemma simpleRefl_inv {n : ℕ} (i : Fin (n - 1)) :
    (simpleRefl i)⁻¹ = simpleRefl i := by
  rw [inv_eq_iff_mul_eq_one]
  exact simpleRefl_mul_self i

private lemma simpleRefl_comm {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val) :
    simpleRefl i * simpleRefl j = simpleRefl j * simpleRefl i := by
  ext x
  simp only [simpleRefl, Equiv.Perm.coe_mul, Function.comp_apply]
  have h1 : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨j.val, by omega⟩ := by
    intro heq; have := congrArg Fin.val heq; simp at this; omega
  have h2 : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨j.val + 1, by omega⟩ := by
    intro heq; have := congrArg Fin.val heq; simp at this; omega
  have h3 : (⟨i.val + 1, by omega⟩ : Fin n) ≠ ⟨j.val, by omega⟩ := by
    intro heq; have := congrArg Fin.val heq; simp at this; omega
  have h4 : (⟨i.val + 1, by omega⟩ : Fin n) ≠ ⟨j.val + 1, by omega⟩ := by
    intro heq; have := congrArg Fin.val heq; simp at this; omega
  by_cases hx1 : x = ⟨i.val, by omega⟩
  · rw [hx1]; simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
  · by_cases hx2 : x = ⟨i.val + 1, by omega⟩
    · rw [hx2]; simp [Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_of_ne_of_ne h1 h2]
    · by_cases hx3 : x = ⟨j.val, by omega⟩
      · rw [hx3]
        simp [Equiv.swap_apply_of_ne_of_ne h1.symm h3.symm,
          Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm]
      · by_cases hx4 : x = ⟨j.val + 1, by omega⟩
        · rw [hx4]
          simp [Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm,
            Equiv.swap_apply_of_ne_of_ne h1.symm h3.symm]
        · simp [Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hx3 hx4]

private lemma simpleRefl_braid {n : ℕ} (i : ℕ) (h : i + 2 < n) :
    simpleRefl (n := n) ⟨i, by omega⟩ * simpleRefl (n := n) ⟨i + 1, by omega⟩ *
      simpleRefl (n := n) ⟨i, by omega⟩ =
    simpleRefl (n := n) ⟨i + 1, by omega⟩ * simpleRefl (n := n) ⟨i, by omega⟩ *
      simpleRefl (n := n) ⟨i + 1, by omega⟩ := by
  ext x
  simp only [simpleRefl, Equiv.Perm.coe_mul, Function.comp_apply]
  set a : Fin n := ⟨i, by omega⟩
  set b : Fin n := ⟨i + 1, by omega⟩
  set c : Fin n := ⟨i + 2, by omega⟩
  have hab : a ≠ b := by intro heq; have := congrArg Fin.val heq; simp [a, b] at this
  have hac : a ≠ c := by intro heq; have := congrArg Fin.val heq; simp [a, c] at this
  have hbc : b ≠ c := by intro heq; have := congrArg Fin.val heq; simp [b, c] at this
  by_cases hxa : x = a
  · subst hxa
    simp [Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  · by_cases hxb : x = b
    · subst hxb
      simp [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
    · by_cases hxc : x = c
      · subst hxc
        simp [Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
      · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hxb hxc]

private lemma simpleRefl_lt_iff_of_ne {n : ℕ} (i : Fin (n - 1)) (u v : Fin n)
    (h1 : ¬ (u = ⟨i.val, by omega⟩ ∧ v = ⟨i.val + 1, by omega⟩))
    (h2 : ¬ (u = ⟨i.val + 1, by omega⟩ ∧ v = ⟨i.val, by omega⟩)) :
    simpleRefl i u < simpleRefl i v ↔ u < v := by
  simp only [simpleRefl]
  set a : Fin n := ⟨i.val, by omega⟩
  set b : Fin n := ⟨i.val + 1, by omega⟩
  by_cases hua : u = a
  · subst hua
    have hvb : v ≠ b := fun hv => h1 ⟨rfl, hv⟩
    by_cases hva : v = a
    · subst hva; simp
    · simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hva hvb, Fin.lt_def]
      have hva' : v.val ≠ i.val := fun hv => hva (Fin.ext hv)
      have hvb' : v.val ≠ i.val + 1 := fun hv => hvb (Fin.ext hv)
      simp only [a, b]
      omega
  · by_cases hub : u = b
    · subst hub
      have hva : v ≠ a := fun hv => h2 ⟨rfl, hv⟩
      by_cases hvb : v = b
      · subst hvb; simp
      · simp only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hva hvb, Fin.lt_def]
        have hva' : v.val ≠ i.val := fun hv => hva (Fin.ext hv)
        have hvb' : v.val ≠ i.val + 1 := fun hv => hvb (Fin.ext hv)
        simp only [a, b]
        omega
    · rw [Equiv.swap_apply_of_ne_of_ne hua hub]
      by_cases hva : v = a
      · subst hva
        simp only [Equiv.swap_apply_left, Fin.lt_def]
        have hua' : u.val ≠ i.val := fun hu => hua (Fin.ext hu)
        have hub' : u.val ≠ i.val + 1 := fun hu => hub (Fin.ext hu)
        simp only [a, b]
        omega
      · by_cases hvb : v = b
        · subst hvb
          simp only [Equiv.swap_apply_right, Fin.lt_def]
          have hua' : u.val ≠ i.val := fun hu => hua (Fin.ext hu)
          have hub' : u.val ≠ i.val + 1 := fun hu => hub (Fin.ext hu)
          simp only [a, b]
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne hva hvb]

private lemma coxeterLen_simpleRefl_mul_of_lt {n : ℕ} (i : Fin (n - 1)) (w : Equiv.Perm (Fin n))
    (h : w⁻¹ ⟨i.val + 1, by omega⟩ < w⁻¹ ⟨i.val, by omega⟩) :
    coxeterLen (simpleRefl i * w) + 1 = coxeterLen w := by
  set a : Fin n := ⟨i.val, by omega⟩
  set b : Fin n := ⟨i.val + 1, by omega⟩
  set p0 : Fin n × Fin n := (w⁻¹ b, w⁻¹ a)
  set S : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1)
  set S' : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ (simpleRefl i * w) p.2 < (simpleRefl i * w) p.1)
  have hwa : w (w⁻¹ a) = a := w.apply_symm_apply a
  have hwb : w (w⁻¹ b) = b := w.apply_symm_apply b
  have hp0S : p0 ∈ S := by
    simp only [S, p0, Finset.mem_filter, Finset.mem_univ, true_and, hwa, hwb]
    exact ⟨h, by simp [a, b, Fin.lt_def]⟩
  have hp0S' : p0 ∉ S' := by
    intro hmem
    have hmem' : p0.1 < p0.2 ∧ (simpleRefl i * w) p0.2 < (simpleRefl i * w) p0.1 :=
      (Finset.mem_filter.mp hmem).2
    have hlt : simpleRefl i a < simpleRefl i b := by
      simpa only [p0, Equiv.Perm.coe_mul, Function.comp_apply, hwa, hwb] using hmem'.2
    have hlt' : b < a := by
      simpa only [simpleRefl, a, b, Equiv.swap_apply_left, Equiv.swap_apply_right] using hlt
    have hab : a < b := by simp [a, b, Fin.lt_def]
    exact lt_asymm hlt' hab
  have hins : insert p0 S' = S := by
    ext p
    rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Equiv.Perm.coe_mul, Function.comp_apply]
    by_cases hp : p = p0
    · subst hp
      simp only [true_or, true_iff, p0, hwa, hwb]
      exact ⟨h, by simp [a, b, Fin.lt_def]⟩
    · simp only [hp, false_or]
      have hne1 : ¬ (w p.2 = a ∧ w p.1 = b) := by
        rintro ⟨h2, h1⟩
        apply hp
        apply Prod.ext
        · exact (Equiv.eq_symm_apply w).mpr h1
        · exact (Equiv.eq_symm_apply w).mpr h2
      refine and_congr_right fun hlt => ?_
      have hne2 : ¬ (w p.2 = b ∧ w p.1 = a) := by
        rintro ⟨h2, h1⟩
        have h1' : p.1 = w⁻¹ a := (Equiv.eq_symm_apply w).mpr h1
        have h2' : p.2 = w⁻¹ b := (Equiv.eq_symm_apply w).mpr h2
        rw [h1', h2'] at hlt
        exact lt_asymm h hlt
      exact simpleRefl_lt_iff_of_ne i (w p.2) (w p.1) hne1 hne2
  change S'.card + 1 = S.card
  rw [← hins, Finset.card_insert_of_notMem hp0S']

private lemma coxeterLen_simpleRefl_mul_of_gt {n : ℕ} (i : Fin (n - 1)) (w : Equiv.Perm (Fin n))
    (h : w⁻¹ ⟨i.val, by omega⟩ < w⁻¹ ⟨i.val + 1, by omega⟩) :
    coxeterLen (simpleRefl i * w) = coxeterLen w + 1 := by
  have h' : (simpleRefl i * w)⁻¹ ⟨i.val + 1, by omega⟩ < (simpleRefl i * w)⁻¹ ⟨i.val, by omega⟩ := by
    rw [mul_inv_rev, simpleRefl_inv]
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, simpleRefl, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    exact h
  have hlen := coxeterLen_simpleRefl_mul_of_lt i (simpleRefl i * w) h'
  rw [← mul_assoc, simpleRefl_mul_self, one_mul] at hlen
  exact hlen.symm

private lemma coxeterLen_simpleRefl_mul_lt_iff {n : ℕ} (i : Fin (n - 1)) (w : Equiv.Perm (Fin n)) :
    coxeterLen (simpleRefl i * w) < coxeterLen w ↔
      w⁻¹ ⟨i.val + 1, by omega⟩ < w⁻¹ ⟨i.val, by omega⟩ := by
  have hne : w⁻¹ ⟨i.val + 1, by omega⟩ ≠ w⁻¹ ⟨i.val, by omega⟩ := by
    intro h
    have := w⁻¹.injective h
    have := congrArg Fin.val this
    simp at this
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := coxeterLen_simpleRefl_mul_of_lt i w hlt
    exact ⟨fun _ => hlt, fun _ => by omega⟩
  · have h2 := coxeterLen_simpleRefl_mul_of_gt i w hgt
    exact ⟨fun hc => by omega, fun hc => absurd hc (lt_asymm hgt)⟩

private lemma coxeterLen_one {n : ℕ} : coxeterLen (1 : Equiv.Perm (Fin n)) = 0 := by
  unfold coxeterLen
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _
  simp only [Equiv.Perm.coe_one, id_eq, not_and]
  exact fun h1 h2 => lt_asymm h1 h2

private lemma coxeterLen_simpleRefl {n : ℕ} (i : Fin (n - 1)) :
    coxeterLen (simpleRefl i) = 1 := by
  have h := coxeterLen_simpleRefl_mul_of_gt i (1 : Equiv.Perm (Fin n)) (by simp [Fin.lt_def])
  rw [mul_one, coxeterLen_one] at h
  exact h

private lemma firstLeftDescent_one {n : ℕ} : firstLeftDescent (1 : Equiv.Perm (Fin n)) = none := by
  unfold firstLeftDescent
  rw [List.find?_eq_none]
  intro i _
  simp [coxeterLen_one]

private lemma firstLeftDescent_eq_none_iff {n : ℕ} (w : Equiv.Perm (Fin n)) :
    firstLeftDescent w = none ↔ w = 1 := by
  constructor
  · intro hnone
    unfold firstLeftDescent at hnone
    rw [List.find?_eq_none] at hnone
    have hstep : ∀ (k : ℕ) (hk : k + 1 < n),
        w⁻¹ ⟨k, by omega⟩ < w⁻¹ ⟨k + 1, hk⟩ := by
      intro k hk
      have hmem : (⟨k, by omega⟩ : Fin (n - 1)) ∈ List.finRange (n - 1) := List.mem_finRange _
      have hfalse := hnone ⟨k, by omega⟩ hmem
      simp only [decide_eq_true_eq, coxeterLen_simpleRefl_mul_lt_iff] at hfalse
      have hne : w⁻¹ ⟨k, by omega⟩ ≠ w⁻¹ ⟨k + 1, hk⟩ := by
        intro heq
        have := congrArg Fin.val (w⁻¹.injective heq)
        simp at this
      exact lt_of_le_of_ne (not_lt.mp hfalse) hne
    have hmono : ∀ (a b : Fin n), a < b → w⁻¹ a < w⁻¹ b := by
      intro a b hab
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
      induction d generalizing b with
      | zero =>
        have hb : b = ⟨a.val + 1, by omega⟩ := Fin.ext (by omega)
        rw [hb]
        exact hstep a.val (by omega)
      | succ d ih =>
        have hmid : a.val + d + 1 < n := by omega
        have h1 : w⁻¹ a < w⁻¹ ⟨a.val + d + 1, hmid⟩ := ih ⟨a.val + d + 1, hmid⟩ (by simp [Fin.lt_def]) (by simp)
        have h2 : w⁻¹ ⟨a.val + d + 1, hmid⟩ < w⁻¹ b := by
          have hb : b = ⟨a.val + d + 1 + 1, by omega⟩ := Fin.ext (by omega)
          rw [hb]
          exact hstep (a.val + d + 1) (by omega)
        exact lt_trans h1 h2
    have hle : ∀ x : Fin n, x.val ≤ (w⁻¹ x).val := by
      intro ⟨k, hk⟩
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have h1 := ih (by omega)
        have h2 := hmono ⟨k, by omega⟩ ⟨k + 1, hk⟩ (by simp [Fin.lt_def])
        exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 h2)
    have hinv_id : w⁻¹ = 1 := by
      ext x
      apply le_antisymm
      · by_contra hgt
        have hlt : x < w⁻¹ x := not_le.mp hgt
        have hsum_eq : ∑ y : Fin n, (w⁻¹ y).val = ∑ y : Fin n, y.val :=
          Equiv.sum_comp w⁻¹ (fun y : Fin n => y.val)
        have hsum_lt : ∑ y : Fin n, y.val < ∑ y : Fin n, (w⁻¹ y).val :=
          Finset.sum_lt_sum (fun y _ => hle y) ⟨x, Finset.mem_univ x, hlt⟩
        exact lt_irrefl _ (hsum_eq ▸ hsum_lt)
      · exact hle x
    simpa using congrArg Inv.inv hinv_id
  · rintro rfl
    exact firstLeftDescent_one

private lemma firstLeftDescent_some_lt {n : ℕ} {w : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (h : firstLeftDescent w = some i) :
    coxeterLen (simpleRefl i * w) < coxeterLen w := by
  unfold firstLeftDescent at h
  have hdec := List.find?_some h
  exact of_decide_eq_true hdec

private lemma firstLeftDescent_some_min {n : ℕ} {w : Equiv.Perm (Fin n)} {i j : Fin (n - 1)}
    (h : firstLeftDescent w = some j) (hi : coxeterLen (simpleRefl i * w) < coxeterLen w) :
    j.val ≤ i.val := by
  by_contra hgt
  have hlt : i.val < j.val := not_le.mp hgt
  unfold firstLeftDescent at h
  have hfind := List.find?_eq_some_iff_append.mp h
  rcases hfind with ⟨_, xs, ys, hsplit, hnot⟩
  have hi_mem : i ∈ xs := by
    have hidx_i : (List.finRange (n - 1))[i.val]'(by simp) = i := by simp
    have hidx_j : (List.finRange (n - 1))[j.val]'(by simp) = j := by simp
    have hj_len : xs.length = j.val := by
      have hget : (List.finRange (n - 1))[xs.length]'(by rw [hsplit]; simp) = j := by
        simp [hsplit]
      have := congrArg Fin.val hget
      simpa using this
    have hi_lt : i.val < xs.length := by omega
    have hget_i : xs[i.val]'hi_lt = i := by
      have h1 : (List.finRange (n - 1))[i.val]'(by simp) = (xs ++ j :: ys)[i.val]'(by rw [← hsplit]; simp) := by
        simp [hsplit]
      rw [List.getElem_append_left hi_lt] at h1
      rw [hidx_i] at h1
      exact h1.symm
    rw [← hget_i]
    exact List.getElem_mem hi_lt
  have hfalse := hnot i hi_mem
  simp [hi] at hfalse

private lemma firstLeftDescent_simpleRefl {n : ℕ} (i : Fin (n - 1)) :
    firstLeftDescent (simpleRefl i) = some i := by
  have hne : simpleRefl i ≠ 1 := by
    intro h
    have := congrArg coxeterLen h
    rw [coxeterLen_simpleRefl, coxeterLen_one] at this
    omega
  cases h : firstLeftDescent (simpleRefl i) with
  | none => exact absurd ((firstLeftDescent_eq_none_iff _).mp h) hne
  | some j =>
    have hlt := firstLeftDescent_some_lt h
    rw [coxeterLen_simpleRefl_mul_lt_iff, simpleRefl_inv] at hlt
    have hji : j = i := by
      by_contra hne_ji
      have hne_val : j.val ≠ i.val := fun hv => hne_ji (Fin.ext hv)
      have h1 : ¬ ((⟨j.val + 1, by omega⟩ : Fin n) = ⟨i.val, by omega⟩ ∧
                   (⟨j.val, by omega⟩ : Fin n) = ⟨i.val + 1, by omega⟩) := by
        rintro ⟨ha, hb⟩
        have ha' := congrArg Fin.val ha
        have hb' := congrArg Fin.val hb
        simp at ha' hb'
        omega
      have h2 : ¬ ((⟨j.val + 1, by omega⟩ : Fin n) = ⟨i.val + 1, by omega⟩ ∧
                   (⟨j.val, by omega⟩ : Fin n) = ⟨i.val, by omega⟩) := by
        rintro ⟨ha, hb⟩
        have hb' := congrArg Fin.val hb
        simp at hb'
        exact hne_val hb'
      rw [simpleRefl_lt_iff_of_ne i _ _ h1 h2] at hlt
      simp [Fin.lt_def] at hlt
    subst hji
    rfl

/-! ### Section 2: Universal Word-Action Theorem for Hecke Generators -/

private noncomputable def wordAct {n : ℕ} {M : Type*}
    (L : Fin (n - 1) → M → M) (w : Equiv.Perm (Fin n)) (m : M) : M :=
  match _h : firstLeftDescent w with
  | none => m
  | some i => L i (wordAct L (simpleRefl i * w) m)
termination_by coxeterLen w
decreasing_by
  have hmem := List.find?_some _h
  exact of_decide_eq_true hmem

private lemma wordAct_of_none {n : ℕ} {M : Type*} (L : Fin (n - 1) → M → M)
    {w : Equiv.Perm (Fin n)} (h : firstLeftDescent w = none) (m : M) :
    wordAct L w m = m := by
  conv_lhs => unfold wordAct
  split <;> simp_all

private lemma wordAct_one {n : ℕ} {M : Type*} (L : Fin (n - 1) → M → M) (m : M) :
    wordAct L 1 m = m :=
  wordAct_of_none L firstLeftDescent_one m

private lemma wordAct_of_some {n : ℕ} {M : Type*} (L : Fin (n - 1) → M → M)
    {w : Equiv.Perm (Fin n)} {i : Fin (n - 1)} (h : firstLeftDescent w = some i) (m : M) :
    wordAct L w m = L i (wordAct L (simpleRefl i * w) m) := by
  conv_lhs => unfold wordAct
  split <;> simp_all

private lemma wordAct_simpleRefl {n : ℕ} {M : Type*} (L : Fin (n - 1) → M → M)
    (i : Fin (n - 1)) (m : M) :
    wordAct L (simpleRefl i) m = L i m := by
  rw [wordAct_of_some L (firstLeftDescent_simpleRefl i), simpleRefl_mul_self, wordAct_one]

private lemma wordAct_left_mul {n : ℕ} {M : Type*} [AddCommGroup M] [Module (Polynomial ℤ) M]
    (L : Fin (n - 1) → M → M)
    (hadd : ∀ i x y, L i (x + y) = L i x + L i y)
    (hsmul : ∀ i (c : Polynomial ℤ) x, L i (c • x) = c • L i x)
    (hquad : ∀ i x, L i (L i x) = ((Polynomial.X : Polynomial ℤ) - 1) • L i x + (Polynomial.X : Polynomial ℤ) • x)
    (hcomm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → ∀ x, L i (L j x) = L j (L i x))
    (hbraid : ∀ (i : ℕ) (h : i + 2 < n) (x : M),
      L ⟨i, by omega⟩ (L ⟨i + 1, by omega⟩ (L ⟨i, by omega⟩ x)) =
      L ⟨i + 1, by omega⟩ (L ⟨i, by omega⟩ (L ⟨i + 1, by omega⟩ x))) :
    ∀ (k : ℕ) (w : Equiv.Perm (Fin n)), coxeterLen w ≤ k →
      ∀ (i : Fin (n - 1)) (m : M),
        L i (wordAct L w m) =
          if coxeterLen (simpleRefl i * w) < coxeterLen w then
            ((Polynomial.X : Polynomial ℤ) - 1) • wordAct L w m + (Polynomial.X : Polynomial ℤ) • wordAct L (simpleRefl i * w) m
          else
            wordAct L (simpleRefl i * w) m := by
  intro k
  induction k with
  | zero =>
    intro w hlen i m
    have hnone : firstLeftDescent w = none := by
      cases hfd : firstLeftDescent w with
      | none => rfl
      | some j =>
        have hlt := firstLeftDescent_some_lt hfd
        omega
    have hw : w = 1 := (firstLeftDescent_eq_none_iff w).mp hnone
    subst hw
    rw [if_neg (by rw [coxeterLen_one]; omega), mul_one, wordAct_one, wordAct_simpleRefl]
  | succ k ih =>
    intro w hlen i m
    by_cases hdesc : coxeterLen (simpleRefl i * w) < coxeterLen w
    · rw [if_pos hdesc]
      cases hfd : firstLeftDescent w with
      | none =>
        have hw := (firstLeftDescent_eq_none_iff w).mp hfd
        subst hw
        rw [coxeterLen_one] at hdesc
        omega
      | some j =>
        have hj_le : j.val ≤ i.val := firstLeftDescent_some_min hfd hdesc
        have hj_lt : coxeterLen (simpleRefl j * w) < coxeterLen w := firstLeftDescent_some_lt hfd
        have hj_len : coxeterLen (simpleRefl j * w) + 1 = coxeterLen w :=
          coxeterLen_simpleRefl_mul_of_lt j w ((coxeterLen_simpleRefl_mul_lt_iff j w).mp hj_lt)
        by_cases hij : j = i
        · subst hij
          rw [wordAct_of_some L hfd, hquad]
        · have hj_lt_i : j.val < i.val := lt_of_le_of_ne hj_le (fun heq => hij (Fin.ext heq))
          by_cases hdist : j.val + 2 ≤ i.val
          · -- Distant case: j + 2 ≤ i
            have hsw : simpleRefl i * (simpleRefl j * w) = simpleRefl j * (simpleRefl i * w) := by
              rw [← mul_assoc, ← mul_assoc, simpleRefl_comm hdist]
            have hi_w : w⁻¹ ⟨i.val + 1, by omega⟩ < w⁻¹ ⟨i.val, by omega⟩ :=
              (coxeterLen_simpleRefl_mul_lt_iff i w).mp hdesc
            have hj_w : w⁻¹ ⟨j.val + 1, by omega⟩ < w⁻¹ ⟨j.val, by omega⟩ :=
              (coxeterLen_simpleRefl_mul_lt_iff j w).mp hj_lt
            have hswap_j_i0 : simpleRefl j ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ := by
              simp only [simpleRefl]
              refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;>
                (intro heq; have := congrArg Fin.val heq; simp at this; omega)
            have hswap_j_i1 : simpleRefl j ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩ := by
              simp only [simpleRefl]
              refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;>
                (intro heq; have := congrArg Fin.val heq; simp at this; omega)
            have hi_jw : coxeterLen (simpleRefl i * (simpleRefl j * w)) < coxeterLen (simpleRefl j * w) := by
              rw [coxeterLen_simpleRefl_mul_lt_iff, mul_inv_rev, simpleRefl_inv]
              simp only [Equiv.Perm.coe_mul, Function.comp_apply, hswap_j_i0, hswap_j_i1]
              exact hi_w
            have hi_jw_len : coxeterLen (simpleRefl i * (simpleRefl j * w)) + 1 =
                coxeterLen (simpleRefl j * w) :=
              coxeterLen_simpleRefl_mul_of_lt i _ ((coxeterLen_simpleRefl_mul_lt_iff i _).mp hi_jw)
            have hj_ijw_eq : simpleRefl j * (simpleRefl i * (simpleRefl j * w)) = simpleRefl i * w := by
              rw [hsw, ← mul_assoc, simpleRefl_mul_self, one_mul]
            have hj_ijw_gt : ¬ (coxeterLen (simpleRefl j * (simpleRefl i * (simpleRefl j * w))) <
                coxeterLen (simpleRefl i * (simpleRefl j * w))) := by
              rw [hj_ijw_eq]
              have hi_len := coxeterLen_simpleRefl_mul_of_lt i w hi_w
              omega
            have hstep1 := ih (simpleRefl j * w) (by omega) i m
            rw [if_pos hi_jw] at hstep1
            have hstep2 := ih (simpleRefl i * (simpleRefl j * w)) (by omega) j m
            rw [if_neg hj_ijw_gt, hj_ijw_eq] at hstep2
            rw [wordAct_of_some L hfd, ← hcomm j i hdist, hstep1, hadd, hsmul, hsmul, hstep2]
          · -- Adjacent case: i = j + 1
            have hi_eq : i.val = j.val + 1 := by omega
            have hj2 : j.val + 2 < n := by omega
            have hi_fin : i = ⟨j.val + 1, by omega⟩ := Fin.ext hi_eq
            have hj_w : w⁻¹ ⟨j.val + 1, by omega⟩ < w⁻¹ ⟨j.val, by omega⟩ :=
              (coxeterLen_simpleRefl_mul_lt_iff j w).mp hj_lt
            have hi_w : w⁻¹ ⟨j.val + 2, hj2⟩ < w⁻¹ ⟨j.val + 1, by omega⟩ := by
              have htmp := (coxeterLen_simpleRefl_mul_lt_iff i w).mp hdesc
              simpa [hi_eq] using htmp
            set sj := simpleRefl (n := n) ⟨j.val, by omega⟩
            set si := simpleRefl (n := n) ⟨j.val + 1, by omega⟩
            have hsj : simpleRefl j = sj := rfl
            have hsi : simpleRefl i = si := by rw [hi_fin]
            set u := sj * si * sj * w
            have hsu1 : si * (sj * w) = si * sj * w := (mul_assoc _ _ _).symm
            -- Compute lengths along the S_3 diamond:
            -- u -> sj * u -> si * sj * u = sj * w -> sj * si * sj * u = w
            -- u -> si * u -> sj * si * u = si * w -> si * sj * si * u = w
            have hlen_si_sjw : coxeterLen (si * (sj * w)) + 1 = coxeterLen (sj * w) := by
              apply coxeterLen_simpleRefl_mul_of_lt
              rw [mul_inv_rev, simpleRefl_inv]
              simp only [Equiv.Perm.coe_mul, Function.comp_apply, simpleRefl]
              have hne1 : (⟨j.val + 2, hj2⟩ : Fin n) ≠ ⟨j.val, by omega⟩ := by
                intro heq; have := congrArg Fin.val heq; simp at this
              have hne2 : (⟨j.val + 2, hj2⟩ : Fin n) ≠ ⟨j.val + 1, by omega⟩ := by
                intro heq; have := congrArg Fin.val heq; simp at this
              rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_right]
              exact lt_trans hi_w hj_w
            have hlen_u : coxeterLen u + 1 = coxeterLen (si * (sj * w)) := by
              have hu_eq : u = sj * (si * (sj * w)) := by simp [u, mul_assoc]
              rw [hu_eq]
              apply coxeterLen_simpleRefl_mul_of_lt
              rw [mul_inv_rev, mul_inv_rev, simpleRefl_inv, simpleRefl_inv]
              simp only [Equiv.Perm.coe_mul, Function.comp_apply, simpleRefl]
              have hne1 : (⟨j.val, by omega⟩ : Fin n) ≠ ⟨j.val + 1, by omega⟩ := by
                intro heq; have := congrArg Fin.val heq; simp at this
              have hne2 : (⟨j.val, by omega⟩ : Fin n) ≠ ⟨j.val + 2, hj2⟩ := by
                intro heq; have := congrArg Fin.val heq; simp at this
              rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
                Equiv.swap_apply_left]
              have hne3 : (⟨j.val + 2, hj2⟩ : Fin n) ≠ ⟨j.val, by omega⟩ := hne2.symm
              have hne4 : (⟨j.val + 2, hj2⟩ : Fin n) ≠ ⟨j.val + 1, by omega⟩ := by
                intro heq; have := congrArg Fin.val heq; simp at this
              rw [Equiv.swap_apply_of_ne_of_ne hne3 hne4]
              exact hi_w
            have hsju : sj * u = si * (sj * w) := by
              calc sj * u = (sj * sj) * (si * (sj * w)) := by simp only [u, mul_assoc]
                _ = si * (sj * w) := by rw [simpleRefl_mul_self, one_mul]
            have hsisju : si * (sj * u) = sj * w := by
              rw [hsju, ← mul_assoc, simpleRefl_mul_self, one_mul]
            have hsiu_eq : si * u = sj * (si * w) := by
              have hbr := simpleRefl_braid j.val hj2
              calc si * u = si * (sj * si * sj * w) := rfl
                _ = si * (si * sj * si * w) := by rw [hbr]
                _ = (si * si) * (sj * (si * w)) := by simp only [mul_assoc]
                _ = sj * (si * w) := by rw [simpleRefl_mul_self, one_mul]
            have hsjsiu : sj * (si * u) = si * w := by
              rw [hsiu_eq, ← mul_assoc, simpleRefl_mul_self, one_mul]
            have hlen_siw : coxeterLen (si * w) + 1 = coxeterLen w := by
              rw [← hsi]
              exact coxeterLen_simpleRefl_mul_of_lt i w ((coxeterLen_simpleRefl_mul_lt_iff i w).mp hdesc)
            have hlen_siu : coxeterLen (si * u) + 1 = coxeterLen (si * w) := by
              rw [hsiu_eq]
              apply coxeterLen_simpleRefl_mul_of_lt
              rw [mul_inv_rev, simpleRefl_inv]
              simp only [Equiv.Perm.coe_mul, Function.comp_apply, simpleRefl]
              have hne1 : (⟨j.val, by omega⟩ : Fin n) ≠ ⟨j.val + 1, by omega⟩ := by
                intro heq; have := congrArg Fin.val heq; simp at this
              have hne2 : (⟨j.val, by omega⟩ : Fin n) ≠ ⟨j.val + 2, hj2⟩ := by
                intro heq; have := congrArg Fin.val heq; simp at this
              rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
              exact lt_trans hi_w hj_w
            -- Now apply IH on u (length ℓ - 3), sj * u (length ℓ - 2), si * u (length ℓ - 2)
            have hsi_sjw_eq : si * (si * (sj * w)) = sj * w := by
              rw [← mul_assoc, simpleRefl_mul_self, one_mul]
            have h1 := ih u (by omega) ⟨j.val, by omega⟩ m
            change L ⟨j.val, by omega⟩ (wordAct L u m) =
              if coxeterLen (sj * u) < coxeterLen u then _ else wordAct L (sj * u) m at h1
            rw [if_neg (by rw [hsju]; omega), hsju] at h1
            have h2 := ih (si * (sj * w)) (by omega) ⟨j.val + 1, by omega⟩ m
            change L ⟨j.val + 1, by omega⟩ (wordAct L (si * (sj * w)) m) =
              if coxeterLen (si * (si * (sj * w))) < coxeterLen (si * (sj * w)) then _ else
                wordAct L (si * (si * (sj * w))) m at h2
            rw [if_neg (by rw [hsi_sjw_eq]; omega), hsi_sjw_eq] at h2
            have h3 := ih u (by omega) ⟨j.val + 1, by omega⟩ m
            change L ⟨j.val + 1, by omega⟩ (wordAct L u m) =
              if coxeterLen (si * u) < coxeterLen u then _ else wordAct L (si * u) m at h3
            rw [if_neg (by omega)] at h3
            have h4 := ih (si * u) (by omega) ⟨j.val, by omega⟩ m
            change L ⟨j.val, by omega⟩ (wordAct L (si * u) m) =
              if coxeterLen (sj * (si * u)) < coxeterLen (si * u) then _ else
                wordAct L (sj * (si * u)) m at h4
            rw [if_neg (by rw [hsjsiu]; omega), hsjsiu] at h4
            have hbr' : L j (L ⟨j.val + 1, by omega⟩ (L ⟨j.val, by omega⟩ (wordAct L u m))) =
                L ⟨j.val + 1, by omega⟩ (L ⟨j.val, by omega⟩ (L ⟨j.val + 1, by omega⟩ (wordAct L u m))) :=
              hbraid j.val hj2 (wordAct L u m)
            have hword_w : wordAct L w m = L i (wordAct L (simpleRefl i * w) m) := by
              rw [wordAct_of_some L hfd, hsj, ← h2, ← h1, hbr', h3, h4, ← hi_fin, ← hsi]
            rw [hword_w, hquad]
    · -- Non-descent case: coxeterLen (simpleRefl i * w) > coxeterLen w
      rw [if_neg hdesc]
      have hgt : w⁻¹ ⟨i.val, by omega⟩ < w⁻¹ ⟨i.val + 1, by omega⟩ := by
        have hne : w⁻¹ ⟨i.val, by omega⟩ ≠ w⁻¹ ⟨i.val + 1, by omega⟩ := by
          intro heq
          have := congrArg Fin.val (w⁻¹.injective heq)
          simp at this
        exact lt_of_le_of_ne (not_lt.mp (mt (coxeterLen_simpleRefl_mul_lt_iff i w).mpr hdesc)) hne
      have hw1_len : coxeterLen (simpleRefl i * w) = coxeterLen w + 1 :=
        coxeterLen_simpleRefl_mul_of_gt i w hgt
      set w1 := simpleRefl i * w
      have hi_desc_w1 : coxeterLen (simpleRefl i * w1) < coxeterLen w1 := by
        have h1 : simpleRefl i * w1 = w := by
          dsimp only [w1]
          rw [← mul_assoc, simpleRefl_mul_self, one_mul]
        have hlen_w1 : coxeterLen w1 = coxeterLen w + 1 := hw1_len
        rw [h1, hlen_w1]
        omega
      cases hfd1 : firstLeftDescent w1 with
      | none =>
        have hw1 := (firstLeftDescent_eq_none_iff w1).mp hfd1
        rw [hw1, coxeterLen_one] at hi_desc_w1
        omega
      | some j =>
        have hj_le : j.val ≤ i.val := firstLeftDescent_some_min hfd1 hi_desc_w1
        have hj_lt : coxeterLen (simpleRefl j * w1) < coxeterLen w1 := firstLeftDescent_some_lt hfd1
        have hj_len : coxeterLen (simpleRefl j * w1) + 1 = coxeterLen w1 :=
          coxeterLen_simpleRefl_mul_of_lt j w1 ((coxeterLen_simpleRefl_mul_lt_iff j w1).mp hj_lt)
        by_cases hij : j = i
        · subst hij
          rw [wordAct_of_some L hfd1]
          simp only [w1, ← mul_assoc, simpleRefl_mul_self, one_mul]
        · have hj_lt_i : j.val < i.val := lt_of_le_of_ne hj_le (fun heq => hij (Fin.ext heq))
          by_cases hdist : j.val + 2 ≤ i.val
          · -- Distant case: j + 2 ≤ i
            have hswap_i_j0 : simpleRefl i ⟨j.val, by omega⟩ = ⟨j.val, by omega⟩ := by
              simp only [simpleRefl]
              refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;>
                (intro heq; have := congrArg Fin.val heq; simp at this; omega)
            have hswap_i_j1 : simpleRefl i ⟨j.val + 1, by omega⟩ = ⟨j.val + 1, by omega⟩ := by
              simp only [simpleRefl]
              refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;>
                (intro heq; have := congrArg Fin.val heq; simp at this; omega)
            have hj_w : coxeterLen (simpleRefl j * w) < coxeterLen w := by
              have htmp := (coxeterLen_simpleRefl_mul_lt_iff j w1).mp hj_lt
              rw [coxeterLen_simpleRefl_mul_lt_iff]
              rw [mul_inv_rev, simpleRefl_inv] at htmp
              simp only [Equiv.Perm.coe_mul, Function.comp_apply, hswap_i_j0, hswap_i_j1] at htmp
              exact htmp
            have hj_w_len : coxeterLen (simpleRefl j * w) + 1 = coxeterLen w :=
              coxeterLen_simpleRefl_mul_of_lt j w ((coxeterLen_simpleRefl_mul_lt_iff j w).mp hj_w)
            have hcomm_w : simpleRefl j * w1 = simpleRefl i * (simpleRefl j * w) := by
              simp only [w1, ← mul_assoc, simpleRefl_comm hdist]
            have h1 := ih (simpleRefl j * w) (by omega) j m
            rw [if_neg (by rw [← mul_assoc, simpleRefl_mul_self, one_mul]; omega),
              ← mul_assoc, simpleRefl_mul_self, one_mul] at h1
            have h2 := ih (simpleRefl j * w) (by omega) i m
            rw [if_neg (by rw [← hcomm_w]; omega)] at h2
            rw [wordAct_of_some L hfd1, hcomm_w, ← h2, hcomm j i hdist, h1]
          · -- Adjacent case: i = j + 1
            have hi_eq : i.val = j.val + 1 := by omega
            have hj2 : j.val + 2 < n := by omega
            have hi_fin : i = ⟨j.val + 1, by omega⟩ := Fin.ext hi_eq
            set sj := simpleRefl (n := n) ⟨j.val, by omega⟩
            set si := simpleRefl (n := n) ⟨j.val + 1, by omega⟩
            have hsj : simpleRefl j = sj := rfl
            have hsi : simpleRefl i = si := by rw [hi_fin]
            have hj_w1 : w1⁻¹ ⟨j.val + 1, by omega⟩ < w1⁻¹ ⟨j.val, by omega⟩ :=
              (coxeterLen_simpleRefl_mul_lt_iff j w1).mp hj_lt
            have hi_w1 : w1⁻¹ ⟨j.val + 2, hj2⟩ < w1⁻¹ ⟨j.val + 1, by omega⟩ := by
              have htmp := (coxeterLen_simpleRefl_mul_lt_iff i w1).mp hi_desc_w1
              simpa [hi_eq] using htmp
            set u := sj * si * sj * w1
            have hlen_si_sjw1 : coxeterLen (si * (sj * w1)) + 1 = coxeterLen (sj * w1) := by
              apply coxeterLen_simpleRefl_mul_of_lt
              rw [mul_inv_rev, simpleRefl_inv]
              simp only [Equiv.Perm.coe_mul, Function.comp_apply, simpleRefl]
              have hne1 : (⟨j.val + 2, hj2⟩ : Fin n) ≠ ⟨j.val, by omega⟩ := by
                intro heq; have := congrArg Fin.val heq; simp at this
              have hne2 : (⟨j.val + 2, hj2⟩ : Fin n) ≠ ⟨j.val + 1, by omega⟩ := by
                intro heq; have := congrArg Fin.val heq; simp at this
              rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_right]
              exact lt_trans hi_w1 hj_w1
            have hlen_u : coxeterLen u + 1 = coxeterLen (si * (sj * w1)) := by
              have hu_eq : u = sj * (si * (sj * w1)) := by simp [u, mul_assoc]
              rw [hu_eq]
              apply coxeterLen_simpleRefl_mul_of_lt
              rw [mul_inv_rev, mul_inv_rev, simpleRefl_inv, simpleRefl_inv]
              simp only [Equiv.Perm.coe_mul, Function.comp_apply, simpleRefl]
              have hne1 : (⟨j.val, by omega⟩ : Fin n) ≠ ⟨j.val + 1, by omega⟩ := by
                intro heq; have := congrArg Fin.val heq; simp at this
              have hne2 : (⟨j.val, by omega⟩ : Fin n) ≠ ⟨j.val + 2, hj2⟩ := by
                intro heq; have := congrArg Fin.val heq; simp at this
              have hne3 : (⟨j.val + 2, hj2⟩ : Fin n) ≠ ⟨j.val, by omega⟩ := hne2.symm
              have hne4 : (⟨j.val + 2, hj2⟩ : Fin n) ≠ ⟨j.val + 1, by omega⟩ := by
                intro heq; have := congrArg Fin.val heq; simp at this
              rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
                Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne3 hne4]
              exact hi_w1
            have hsju : sj * u = si * (sj * w1) := by
              calc sj * u = (sj * sj) * (si * (sj * w1)) := by simp only [u, mul_assoc]
                _ = si * (sj * w1) := by rw [simpleRefl_mul_self, one_mul]
            have hsisju : si * (sj * u) = sj * w1 := by
              rw [hsju, ← mul_assoc, simpleRefl_mul_self, one_mul]
            have hsiu_eq : si * u = sj * w := by
              have hbr := simpleRefl_braid j.val hj2
              calc si * u = si * (sj * si * sj * w1) := rfl
                _ = si * (si * sj * si * w1) := by rw [hbr]
                _ = (si * si) * (sj * ((si * si) * w)) := by simp only [w1, hsi, mul_assoc]
                _ = sj * w := by rw [simpleRefl_mul_self, one_mul, one_mul]
            have hsjsiu : sj * (si * u) = w := by
              rw [hsiu_eq, ← mul_assoc, simpleRefl_mul_self, one_mul]
            have hlen_siu : coxeterLen (si * u) + 1 = coxeterLen w := by
              rw [hsiu_eq]
              apply coxeterLen_simpleRefl_mul_of_lt
              have htmp : (si * w)⁻¹ ⟨j.val + 2, hj2⟩ < (si * w)⁻¹ ⟨j.val, by omega⟩ := by
                have := lt_trans hi_w1 hj_w1
                simpa only [w1, hsi] using this
              rw [mul_inv_rev, simpleRefl_inv] at htmp
              simp only [Equiv.Perm.coe_mul, Function.comp_apply, simpleRefl] at htmp
              have hne1 : (⟨j.val, by omega⟩ : Fin n) ≠ ⟨j.val + 1, by omega⟩ := by
                intro heq; have := congrArg Fin.val heq; simp at this
              have hne2 : (⟨j.val, by omega⟩ : Fin n) ≠ ⟨j.val + 2, hj2⟩ := by
                intro heq; have := congrArg Fin.val heq; simp at this
              rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne1 hne2] at htmp
              exact htmp
            -- Apply IH on u (length ℓ - 2), sj * u (length ℓ - 1), si * u (length ℓ - 1)
            have hsi_sjw1_eq : si * (si * (sj * w1)) = sj * w1 := by
              rw [← mul_assoc, simpleRefl_mul_self, one_mul]
            have h1 := ih u (by omega) ⟨j.val, by omega⟩ m
            change L ⟨j.val, by omega⟩ (wordAct L u m) =
              if coxeterLen (sj * u) < coxeterLen u then _ else wordAct L (sj * u) m at h1
            rw [if_neg (by rw [hsju]; omega), hsju] at h1
            have h2 := ih (si * (sj * w1)) (by omega) ⟨j.val + 1, by omega⟩ m
            change L ⟨j.val + 1, by omega⟩ (wordAct L (si * (sj * w1)) m) =
              if coxeterLen (si * (si * (sj * w1))) < coxeterLen (si * (sj * w1)) then _ else
                wordAct L (si * (si * (sj * w1))) m at h2
            rw [if_neg (by rw [hsi_sjw1_eq]; omega), hsi_sjw1_eq] at h2
            have h3 := ih u (by omega) ⟨j.val + 1, by omega⟩ m
            change L ⟨j.val + 1, by omega⟩ (wordAct L u m) =
              if coxeterLen (si * u) < coxeterLen u then _ else wordAct L (si * u) m at h3
            rw [if_neg (by omega)] at h3
            have h4 := ih (si * u) (by omega) ⟨j.val, by omega⟩ m
            change L ⟨j.val, by omega⟩ (wordAct L (si * u) m) =
              if coxeterLen (sj * (si * u)) < coxeterLen (si * u) then _ else
                wordAct L (sj * (si * u)) m at h4
            rw [if_neg (by rw [hsjsiu]; omega), hsjsiu] at h4
            have hbr' : L j (L ⟨j.val + 1, by omega⟩ (L ⟨j.val, by omega⟩ (wordAct L u m))) =
                L ⟨j.val + 1, by omega⟩ (L ⟨j.val, by omega⟩ (L ⟨j.val + 1, by omega⟩ (wordAct L u m))) :=
              hbraid j.val hj2 (wordAct L u m)
            rw [wordAct_of_some L hfd1, hsj, ← h2, ← h1, hbr', h3, h4, ← hi_fin]

/-! ### Section 3: Hecke Relations for `heckeLeftGen` and `imLeftGen` -/

private lemma heckeLeftGen_add {n : ℕ} (i : Fin (n - 1))
    (a b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeLeftGen i (a + b) = heckeLeftGen i a + heckeLeftGen i b := by
  funext w
  simp only [heckeLeftGen, Pi.add_apply]
  split_ifs <;> ring

private lemma heckeLeftGen_smul {n : ℕ} (i : Fin (n - 1)) (c : Polynomial ℤ)
    (a : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeLeftGen i (c • a) = c • heckeLeftGen i a := by
  funext w
  simp only [heckeLeftGen, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private lemma heckeLeftGen_quad {n : ℕ} (i : Fin (n - 1))
    (a : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeLeftGen i (heckeLeftGen i a) =
      ((Polynomial.X : Polynomial ℤ) - 1) • heckeLeftGen i a + (Polynomial.X : Polynomial ℤ) • a := by
  funext w
  simp only [heckeLeftGen, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ← mul_assoc, simpleRefl_mul_self, one_mul]
  by_cases h : coxeterLen (simpleRefl i * w) < coxeterLen w
  · have hnot : ¬ (coxeterLen w < coxeterLen (simpleRefl i * w)) := not_lt.mpr (le_of_lt h)
    simp only [if_pos h, if_neg hnot]
    ring
  · have hlt : coxeterLen w < coxeterLen (simpleRefl i * w) := by
      have hne : w⁻¹ ⟨i.val, by omega⟩ ≠ w⁻¹ ⟨i.val + 1, by omega⟩ := by
        intro heq; have := congrArg Fin.val (w⁻¹.injective heq); simp at this
      have hgt : w⁻¹ ⟨i.val, by omega⟩ < w⁻¹ ⟨i.val + 1, by omega⟩ :=
        lt_of_le_of_ne (not_lt.mp (mt (coxeterLen_simpleRefl_mul_lt_iff i w).mpr h)) hne
      have := coxeterLen_simpleRefl_mul_of_gt i w hgt
      omega
    simp only [if_neg h, if_pos hlt]
    ring

private lemma heckeLeftGen_comm {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val)
    (a : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeLeftGen i (heckeLeftGen j a) = heckeLeftGen j (heckeLeftGen i a) := by
  funext w
  have hswap_i_j0 : simpleRefl i ⟨j.val, by omega⟩ = ⟨j.val, by omega⟩ := by
    simp only [simpleRefl]
    refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;>
      (intro heq; have := congrArg Fin.val heq; simp at this; omega)
  have hswap_i_j1 : simpleRefl i ⟨j.val + 1, by omega⟩ = ⟨j.val + 1, by omega⟩ := by
    simp only [simpleRefl]
    refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;>
      (intro heq; have := congrArg Fin.val heq; simp at this; omega)
  have hswap_j_i0 : simpleRefl j ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ := by
    simp only [simpleRefl]
    refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;>
      (intro heq; have := congrArg Fin.val heq; simp at this; omega)
  have hswap_j_i1 : simpleRefl j ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩ := by
    simp only [simpleRefl]
    refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;>
      (intro heq; have := congrArg Fin.val heq; simp at this; omega)
  have hij : coxeterLen (simpleRefl i * (simpleRefl j * w)) < coxeterLen (simpleRefl j * w) ↔
      coxeterLen (simpleRefl i * w) < coxeterLen w := by
    simp only [coxeterLen_simpleRefl_mul_lt_iff, mul_inv_rev, simpleRefl_inv,
      Equiv.Perm.coe_mul, Function.comp_apply, hswap_j_i0, hswap_j_i1]
  have hji : coxeterLen (simpleRefl j * (simpleRefl i * w)) < coxeterLen (simpleRefl i * w) ↔
      coxeterLen (simpleRefl j * w) < coxeterLen w := by
    simp only [coxeterLen_simpleRefl_mul_lt_iff, mul_inv_rev, simpleRefl_inv,
      Equiv.Perm.coe_mul, Function.comp_apply, hswap_i_j0, hswap_i_j1]
  have hsw : simpleRefl j * (simpleRefl i * w) = simpleRefl i * (simpleRefl j * w) := by
    rw [← mul_assoc, ← mul_assoc, simpleRefl_comm h]
  simp only [heckeLeftGen, hij, hji]
  simp only [hsw]
  by_cases hi : coxeterLen (simpleRefl i * w) < coxeterLen w <;>
    by_cases hj : coxeterLen (simpleRefl j * w) < coxeterLen w <;>
    simp [hi, hj] <;> ring

private lemma heckeLeftGen_braid {n : ℕ} (i : ℕ) (h : i + 2 < n)
    (a : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeLeftGen ⟨i, by omega⟩
      (heckeLeftGen ⟨i + 1, by omega⟩ (heckeLeftGen ⟨i, by omega⟩ a)) =
    heckeLeftGen ⟨i + 1, by omega⟩
      (heckeLeftGen ⟨i, by omega⟩ (heckeLeftGen ⟨i + 1, by omega⟩ a)) := by
  funext w
  set si := simpleRefl (n := n) ⟨i, by omega⟩
  set sj := simpleRefl (n := n) ⟨i + 1, by omega⟩
  set u0 : Fin n := w⁻¹ ⟨i, by omega⟩
  set u1 : Fin n := w⁻¹ ⟨i + 1, by omega⟩
  set u2 : Fin n := w⁻¹ ⟨i + 2, h⟩
  have hne01 : u0 ≠ u1 := fun heq => by
    have := congrArg Fin.val (w⁻¹.injective heq); simp at this
  have hne02 : u0 ≠ u2 := fun heq => by
    have := congrArg Fin.val (w⁻¹.injective heq); simp at this
  have hne12 : u1 ≠ u2 := fun heq => by
    have := congrArg Fin.val (w⁻¹.injective heq); simp at this
  have h01 : (⟨i, by omega⟩ : Fin n) ≠ ⟨i + 1, by omega⟩ := by
    intro heq; have := congrArg Fin.val heq; simp at this
  have h02 : (⟨i, by omega⟩ : Fin n) ≠ ⟨i + 2, h⟩ := by
    intro heq; have := congrArg Fin.val heq; simp at this
  have h12 : (⟨i + 1, by omega⟩ : Fin n) ≠ ⟨i + 2, h⟩ := by
    intro heq; have := congrArg Fin.val heq; simp at this
  -- Rewrite all descent conditions in terms of u0, u1, u2
  have d_i : coxeterLen (si * w) < coxeterLen w ↔ u1 < u0 :=
    coxeterLen_simpleRefl_mul_lt_iff ⟨i, by omega⟩ w
  have d_j : coxeterLen (sj * w) < coxeterLen w ↔ u2 < u1 :=
    coxeterLen_simpleRefl_mul_lt_iff ⟨i + 1, by omega⟩ w
  have d_ji : coxeterLen (sj * (si * w)) < coxeterLen (si * w) ↔ u2 < u0 := by
    rw [coxeterLen_simpleRefl_mul_lt_iff, mul_inv_rev, simpleRefl_inv]
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, simpleRefl,
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
    rfl
  have d_ij : coxeterLen (si * (sj * w)) < coxeterLen (sj * w) ↔ u2 < u0 := by
    rw [coxeterLen_simpleRefl_mul_lt_iff, mul_inv_rev, simpleRefl_inv]
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, simpleRefl,
      Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h01 h02]
    rfl
  have d_iji : coxeterLen (si * (sj * (si * w))) < coxeterLen (sj * (si * w)) ↔ u2 < u1 := by
    rw [coxeterLen_simpleRefl_mul_lt_iff, mul_inv_rev, mul_inv_rev, simpleRefl_inv, simpleRefl_inv]
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, simpleRefl,
      Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
    rfl
  have d_jij : coxeterLen (sj * (si * (sj * w))) < coxeterLen (si * (sj * w)) ↔ u1 < u0 := by
    rw [coxeterLen_simpleRefl_mul_lt_iff, mul_inv_rev, mul_inv_rev, simpleRefl_inv, simpleRefl_inv]
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, simpleRefl,
      Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
    rfl
  have hbr : si * (sj * (si * w)) = sj * (si * (sj * w)) := by
    have := simpleRefl_braid i h
    simp only [← mul_assoc]
    exact congrArg (· * w) this
  have hsi2 : si * (si * w) = w := by rw [← mul_assoc, simpleRefl_mul_self, one_mul]
  have hsj2 : sj * (sj * w) = w := by rw [← mul_assoc, simpleRefl_mul_self, one_mul]
  have hsi_sji : coxeterLen (si * (si * w)) < coxeterLen (si * w) ↔ u0 < u1 := by
    rw [hsi2]
    have h1 := coxeterLen_simpleRefl_mul_lt_iff ⟨i, by omega⟩ (si * w)
    rw [← mul_assoc, simpleRefl_mul_self, one_mul, mul_inv_rev, simpleRefl_inv] at h1
    simpa [si, simpleRefl, u0, u1, Equiv.swap_apply_left, Equiv.swap_apply_right] using h1
  have hsj_sij : coxeterLen (sj * (sj * w)) < coxeterLen (sj * w) ↔ u1 < u2 := by
    rw [hsj2]
    have h1 := coxeterLen_simpleRefl_mul_lt_iff ⟨i + 1, by omega⟩ (sj * w)
    rw [← mul_assoc, simpleRefl_mul_self, one_mul, mul_inv_rev, simpleRefl_inv] at h1
    simpa [sj, simpleRefl, u1, u2, Equiv.swap_apply_left, Equiv.swap_apply_right] using h1
  have hsi_def : simpleRefl (n := n) ⟨i, by omega⟩ = si := rfl
  have hsj_def : simpleRefl (n := n) ⟨i + 1, by omega⟩ = sj := rfl
  simp only [heckeLeftGen, hsi_def, hsj_def]
  simp only [d_i, d_j, d_ji, d_ij, d_iji, d_jij, hsi_sji, hsj_sij]
  simp only [hsi2, hsj2, hbr]
  rcases lt_or_gt_of_ne hne01 with hlt01 | hgt01 <;>
    rcases lt_or_gt_of_ne hne12 with hlt12 | hgt12
  · have hlt02 : u0 < u2 := lt_trans hlt01 hlt12
    simp only [if_neg (not_lt.mpr (le_of_lt hlt01)), if_neg (not_lt.mpr (le_of_lt hlt12)),
      if_neg (not_lt.mpr (le_of_lt hlt02))]
  · rcases lt_or_gt_of_ne hne02 with hlt02 | hgt02
    · simp only [if_pos hgt12, if_neg (not_lt.mpr (le_of_lt hlt01)),
        if_neg (not_lt.mpr (le_of_lt hlt02))]
      ring
    · simp only [if_pos hgt12, if_pos hgt02, if_pos hlt01,
        if_neg (not_lt.mpr (le_of_lt hlt01)), if_neg (not_lt.mpr (le_of_lt hgt12))]
      ring
  · rcases lt_or_gt_of_ne hne02 with hlt02 | hgt02
    · simp only [if_pos hgt01, if_neg (not_lt.mpr (le_of_lt hlt12)),
        if_neg (not_lt.mpr (le_of_lt hlt02))]
      ring
    · simp only [if_pos hgt01, if_pos hgt02, if_pos hlt12,
        if_neg (not_lt.mpr (le_of_lt hlt12)), if_neg (not_lt.mpr (le_of_lt hgt01))]
      ring
  · have hgt02 : u2 < u0 := lt_trans hgt12 hgt01
    simp only [if_pos hgt01, if_pos hgt12, if_pos hgt02,
      if_neg (not_lt.mpr (le_of_lt hgt01)), if_neg (not_lt.mpr (le_of_lt hgt12))]
    ring

private lemma imLeftGen_eq {n : ℕ} (i : Fin (n - 1))
    (a : Equiv.Perm (Fin n) → Polynomial ℤ) :
    imLeftGen i a = ((Polynomial.X : Polynomial ℤ) - 1) • a - heckeLeftGen i a := by
  funext w
  rfl

private lemma imLeftGen_add {n : ℕ} (i : Fin (n - 1))
    (a b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    imLeftGen i (a + b) = imLeftGen i a + imLeftGen i b := by
  rw [imLeftGen_eq, imLeftGen_eq, imLeftGen_eq, smul_add, heckeLeftGen_add]
  funext w
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma imLeftGen_smul {n : ℕ} (i : Fin (n - 1)) (c : Polynomial ℤ)
    (a : Equiv.Perm (Fin n) → Polynomial ℤ) :
    imLeftGen i (c • a) = c • imLeftGen i a := by
  rw [imLeftGen_eq, imLeftGen_eq, heckeLeftGen_smul, smul_sub, smul_comm]

private lemma imLeftGen_quad {n : ℕ} (i : Fin (n - 1))
    (a : Equiv.Perm (Fin n) → Polynomial ℤ) :
    imLeftGen i (imLeftGen i a) =
      ((Polynomial.X : Polynomial ℤ) - 1) • imLeftGen i a + (Polynomial.X : Polynomial ℤ) • a := by
  have hq := heckeLeftGen_quad i a
  funext w
  have hqw := congrFun hq w
  simp only [imLeftGen, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hqw ⊢
  have hneg : heckeLeftGen i (-heckeLeftGen i a) = -heckeLeftGen i (heckeLeftGen i a) := by
    have := heckeLeftGen_smul i (-1) (heckeLeftGen i a)
    simpa using this
  have hsub : heckeLeftGen i (imLeftGen i a) w =
      (Polynomial.X - 1) * heckeLeftGen i a w - heckeLeftGen i (heckeLeftGen i a) w := by
    have heq : imLeftGen i a = ((Polynomial.X : Polynomial ℤ) - 1) • a + (-heckeLeftGen i a) := by
      funext x; simp [imLeftGen, sub_eq_add_neg]
    rw [heq, heckeLeftGen_add, heckeLeftGen_smul, hneg]
    simp [sub_eq_add_neg]
  rw [hsub, hqw]
  ring

private lemma imLeftGen_comm {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val)
    (a : Equiv.Perm (Fin n) → Polynomial ℤ) :
    imLeftGen i (imLeftGen j a) = imLeftGen j (imLeftGen i a) := by
  have hsub : ∀ (k : Fin (n - 1)) (u v : Equiv.Perm (Fin n) → Polynomial ℤ),
      heckeLeftGen k (u - v) = heckeLeftGen k u - heckeLeftGen k v := by
    intro k u v
    have hneg : heckeLeftGen k (-v) = -heckeLeftGen k v := by
      simpa using heckeLeftGen_smul k (-1) v
    rw [sub_eq_add_neg, heckeLeftGen_add, hneg, ← sub_eq_add_neg]
  rw [imLeftGen_eq, imLeftGen_eq, imLeftGen_eq, imLeftGen_eq,
    smul_sub, smul_sub, hsub, hsub, heckeLeftGen_smul, heckeLeftGen_smul, heckeLeftGen_comm h]
  funext w
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma imLeftGen_braid {n : ℕ} (i : ℕ) (h : i + 2 < n)
    (a : Equiv.Perm (Fin n) → Polynomial ℤ) :
    imLeftGen ⟨i, by omega⟩
      (imLeftGen ⟨i + 1, by omega⟩ (imLeftGen ⟨i, by omega⟩ a)) =
    imLeftGen ⟨i + 1, by omega⟩
      (imLeftGen ⟨i, by omega⟩ (imLeftGen ⟨i + 1, by omega⟩ a)) := by
  set L1 := heckeLeftGen (n := n) ⟨i, by omega⟩
  set L2 := heckeLeftGen (n := n) ⟨i + 1, by omega⟩
  have hsub : ∀ (k : Fin (n - 1)) (u v : Equiv.Perm (Fin n) → Polynomial ℤ),
      heckeLeftGen k (u - v) = heckeLeftGen k u - heckeLeftGen k v := by
    intro k u v
    have hneg : heckeLeftGen k (-v) = -heckeLeftGen k v := by
      simpa using heckeLeftGen_smul k (-1) v
    rw [sub_eq_add_neg, heckeLeftGen_add, hneg, ← sub_eq_add_neg]
  have hq1 := heckeLeftGen_quad (n := n) ⟨i, by omega⟩ a
  have hq2 := heckeLeftGen_quad (n := n) ⟨i + 1, by omega⟩ a
  have hbr := heckeLeftGen_braid i h a
  change imLeftGen ⟨i, by omega⟩ (imLeftGen ⟨i + 1, by omega⟩ (imLeftGen ⟨i, by omega⟩ a)) =
    imLeftGen ⟨i + 1, by omega⟩ (imLeftGen ⟨i, by omega⟩ (imLeftGen ⟨i + 1, by omega⟩ a))
  simp only [imLeftGen_eq, smul_sub, hsub, heckeLeftGen_smul]
  funext w
  have hq1w := congrFun hq1 w
  have hq2w := congrFun hq2 w
  have hbrw := congrFun hbr w
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hq1w hq2w hbrw ⊢
  rw [hq1w, hq2w, hbrw]
  ring

/-! ### Section 4: `heckeLeftAction`, `imLeftAction`, and Iwahori–Matsumoto Properties -/

private lemma heckeLeftAction_of_none {n : ℕ} {x : Equiv.Perm (Fin n)}
    (h : firstLeftDescent x = none) (b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeLeftAction x b = b := by
  conv_lhs => unfold heckeLeftAction
  split <;> simp_all

private lemma heckeLeftAction_of_some {n : ℕ} {x : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (h : firstLeftDescent x = some i) (b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeLeftAction x b = heckeLeftGen i (heckeLeftAction (simpleRefl i * x) b) := by
  conv_lhs => unfold heckeLeftAction
  split <;> simp_all

private lemma imLeftAction_of_none {n : ℕ} {x : Equiv.Perm (Fin n)}
    (h : firstLeftDescent x = none) (b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    imLeftAction x b = b := by
  conv_lhs => unfold imLeftAction
  split <;> simp_all

private lemma imLeftAction_of_some {n : ℕ} {x : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (h : firstLeftDescent x = some i) (b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    imLeftAction x b = imLeftGen i (imLeftAction (simpleRefl i * x) b) := by
  conv_lhs => unfold imLeftAction
  split <;> simp_all

private lemma heckeLeftAction_eq_wordAct {n : ℕ} (x : Equiv.Perm (Fin n))
    (b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeLeftAction x b = wordAct heckeLeftGen x b := by
  suffices ∀ (k : ℕ) (x : Equiv.Perm (Fin n)), coxeterLen x ≤ k →
      heckeLeftAction x b = wordAct heckeLeftGen x b from this (coxeterLen x) x le_rfl
  intro k
  induction k with
  | zero =>
    intro x hx
    have hnone : firstLeftDescent x = none := by
      cases h : firstLeftDescent x with
      | none => rfl
      | some i => have := firstLeftDescent_some_lt h; omega
    rw [heckeLeftAction_of_none hnone, wordAct_of_none _ hnone]
  | succ k ih =>
    intro x hx
    cases h : firstLeftDescent x with
    | none =>
      rw [heckeLeftAction_of_none h, wordAct_of_none _ h]
    | some i =>
      have hlt := firstLeftDescent_some_lt h
      rw [heckeLeftAction_of_some h, wordAct_of_some _ h, ih (simpleRefl i * x) (by omega)]

private lemma imLeftAction_eq_wordAct {n : ℕ} (x : Equiv.Perm (Fin n))
    (b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    imLeftAction x b = wordAct imLeftGen x b := by
  suffices ∀ (k : ℕ) (x : Equiv.Perm (Fin n)), coxeterLen x ≤ k →
      imLeftAction x b = wordAct imLeftGen x b from this (coxeterLen x) x le_rfl
  intro k
  induction k with
  | zero =>
    intro x hx
    have hnone : firstLeftDescent x = none := by
      cases h : firstLeftDescent x with
      | none => rfl
      | some i => have := firstLeftDescent_some_lt h; omega
    rw [imLeftAction_of_none hnone, wordAct_of_none _ hnone]
  | succ k ih =>
    intro x hx
    cases h : firstLeftDescent x with
    | none =>
      rw [imLeftAction_of_none h, wordAct_of_none _ h]
    | some i =>
      have hlt := firstLeftDescent_some_lt h
      rw [imLeftAction_of_some h, wordAct_of_some _ h, ih (simpleRefl i * x) (by omega)]

private lemma heckeLeftGen_heckeLeftAction {n : ℕ} (i : Fin (n - 1)) (x : Equiv.Perm (Fin n))
    (b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeLeftGen i (heckeLeftAction x b) =
      if coxeterLen (simpleRefl i * x) < coxeterLen x then
        ((Polynomial.X : Polynomial ℤ) - 1) • heckeLeftAction x b +
          (Polynomial.X : Polynomial ℤ) • heckeLeftAction (simpleRefl i * x) b
      else
        heckeLeftAction (simpleRefl i * x) b := by
  simp only [heckeLeftAction_eq_wordAct]
  exact wordAct_left_mul heckeLeftGen heckeLeftGen_add heckeLeftGen_smul
    heckeLeftGen_quad (fun a b h => heckeLeftGen_comm h) heckeLeftGen_braid
    (coxeterLen x) x le_rfl i b

private lemma imLeftGen_imLeftAction {n : ℕ} (i : Fin (n - 1)) (x : Equiv.Perm (Fin n))
    (b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    imLeftGen i (imLeftAction x b) =
      if coxeterLen (simpleRefl i * x) < coxeterLen x then
        ((Polynomial.X : Polynomial ℤ) - 1) • imLeftAction x b +
          (Polynomial.X : Polynomial ℤ) • imLeftAction (simpleRefl i * x) b
      else
        imLeftAction (simpleRefl i * x) b := by
  simp only [imLeftAction_eq_wordAct]
  exact wordAct_left_mul imLeftGen imLeftGen_add imLeftGen_smul
    imLeftGen_quad (fun a b h => imLeftGen_comm h) imLeftGen_braid
    (coxeterLen x) x le_rfl i b

private lemma heckeLeftGen_heckeBasis {n : ℕ} (i : Fin (n - 1)) (w : Equiv.Perm (Fin n)) :
    heckeLeftGen i (heckeBasis w) =
      if coxeterLen (simpleRefl i * w) < coxeterLen w then
        ((Polynomial.X : Polynomial ℤ) - 1) • heckeBasis w + (Polynomial.X : Polynomial ℤ) • heckeBasis (simpleRefl i * w)
      else
        heckeBasis (simpleRefl i * w) := by
  funext z
  simp only [heckeLeftGen, heckeBasis]
  by_cases h : coxeterLen (simpleRefl i * w) < coxeterLen w
  · rw [if_pos h]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, heckeBasis]
    by_cases hz1 : z = w
    · subst hz1
      rw [if_pos h]
      have hne : simpleRefl i * z ≠ z := by
        intro heq
        have := congrArg coxeterLen heq
        omega
      simp [hne, Ne.symm hne]
    · by_cases hz2 : z = simpleRefl i * w
      · subst hz2
        have hnot : ¬ (coxeterLen (simpleRefl i * (simpleRefl i * w)) < coxeterLen (simpleRefl i * w)) := by
          rw [← mul_assoc, simpleRefl_mul_self, one_mul]
          omega
        rw [if_neg hnot, ← mul_assoc, simpleRefl_mul_self, one_mul]
        simp [hz1]
      · have hsw_ne : simpleRefl i * z ≠ w := by
          intro heq
          apply hz2
          rw [← heq, ← mul_assoc, simpleRefl_mul_self, one_mul]
        split_ifs <;> simp only [mul_zero, add_zero]
  · rw [if_neg h]
    simp only [heckeBasis]
    by_cases hz : z = simpleRefl i * w
    · subst hz
      have hlt : coxeterLen (simpleRefl i * (simpleRefl i * w)) < coxeterLen (simpleRefl i * w) := by
        rw [← mul_assoc, simpleRefl_mul_self, one_mul]
        have hne : w⁻¹ ⟨i.val, by omega⟩ ≠ w⁻¹ ⟨i.val + 1, by omega⟩ := by
          intro heq; have := congrArg Fin.val (w⁻¹.injective heq); simp at this
        have hgt : w⁻¹ ⟨i.val, by omega⟩ < w⁻¹ ⟨i.val + 1, by omega⟩ :=
          lt_of_le_of_ne (not_lt.mp (mt (coxeterLen_simpleRefl_mul_lt_iff i w).mpr h)) hne
        have := coxeterLen_simpleRefl_mul_of_gt i w hgt
        omega
      rw [if_pos hlt, ← mul_assoc, simpleRefl_mul_self, one_mul]
      have hne : simpleRefl i * w ≠ w := by
        intro heq
        rw [← mul_assoc, simpleRefl_mul_self, one_mul] at hlt
        rw [heq] at hlt
        exact lt_irrefl _ hlt
      simp [hne]
    · have hsw_ne : simpleRefl i * z ≠ w := by
        intro heq
        apply hz
        rw [← heq, ← mul_assoc, simpleRefl_mul_self, one_mul]
      by_cases hzw : z = w
      · subst hzw
        rw [if_neg h]
        simp [hz, hsw_ne]
      · split_ifs
        · simp only [mul_zero, add_zero]
        · simp only [mul_zero]

private lemma heckeLeftAction_heckeBasis_one {n : ℕ} (x : Equiv.Perm (Fin n)) :
    heckeLeftAction x (heckeBasis 1) = heckeBasis x := by
  suffices ∀ (k : ℕ) (x : Equiv.Perm (Fin n)), coxeterLen x ≤ k →
      heckeLeftAction x (heckeBasis 1) = heckeBasis x from this (coxeterLen x) x le_rfl
  intro k
  induction k with
  | zero =>
    intro x hx
    have hnone : firstLeftDescent x = none := by
      cases h : firstLeftDescent x with
      | none => rfl
      | some i => have := firstLeftDescent_some_lt h; omega
    have h1 := (firstLeftDescent_eq_none_iff x).mp hnone
    subst h1
    rw [heckeLeftAction_eq_wordAct, wordAct_one]
  | succ k ih =>
    intro x hx
    cases h : firstLeftDescent x with
    | none =>
      have h1 := (firstLeftDescent_eq_none_iff x).mp h
      subst h1
      rw [heckeLeftAction_eq_wordAct, wordAct_one]
    | some i =>
      have hlt := firstLeftDescent_some_lt h
      rw [heckeLeftAction_eq_wordAct, wordAct_of_some _ h, ← heckeLeftAction_eq_wordAct,
        ih (simpleRefl i * x) (by omega), heckeLeftGen_heckeBasis,
        if_neg (by rw [← mul_assoc, simpleRefl_mul_self, one_mul]; omega),
        ← mul_assoc, simpleRefl_mul_self, one_mul]

private lemma heckeMul_heckeBasis_left {n : ℕ} (x : Equiv.Perm (Fin n))
    (b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeMul (heckeBasis x) b = heckeLeftAction x b := by
  funext z
  simp only [heckeMul, heckeBasis]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ x) h

private lemma heckeMul_one_left {n : ℕ} (b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeMul (heckeBasis 1) b = b := by
  rw [heckeMul_heckeBasis_left, heckeLeftAction_eq_wordAct, wordAct_one]

private lemma heckeMul_add_left {n : ℕ} (a₁ a₂ b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeMul (a₁ + a₂) b = heckeMul a₁ b + heckeMul a₂ b := by
  funext z
  simp only [heckeMul, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma heckeMul_smul_left {n : ℕ} (c : Polynomial ℤ)
    (a b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeMul (c • a) b = c • heckeMul a b := by
  funext z
  simp only [heckeMul, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

private lemma heckeMul_sub_left {n : ℕ} (a₁ a₂ b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeMul (a₁ - a₂) b = heckeMul a₁ b - heckeMul a₂ b := by
  funext z
  simp only [heckeMul, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma heckeMul_heckeLeftGen_left {n : ℕ} (i : Fin (n - 1))
    (a b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeMul (heckeLeftGen i a) b = heckeLeftGen i (heckeMul a b) := by
  have hdecomp : a = ∑ x : Equiv.Perm (Fin n), a x • heckeBasis x := by
    funext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, heckeBasis]
    rw [Finset.sum_eq_single z]
    · simp
    · intro y _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ z) h
  have hlin_L : ∀ s : Finset (Equiv.Perm (Fin n)),
      heckeLeftGen i (∑ x ∈ s, a x • heckeBasis x) =
        ∑ x ∈ s, a x • heckeLeftGen i (heckeBasis x) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · funext z; simp [heckeLeftGen]
    · intro x s hx ih
      rw [Finset.sum_insert hx, Finset.sum_insert hx, heckeLeftGen_add, heckeLeftGen_smul, ih]
  have hlin_M : ∀ (s : Finset (Equiv.Perm (Fin n))) (f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ),
      heckeMul (∑ x ∈ s, f x) b = ∑ x ∈ s, heckeMul (f x) b := by
    intro s f
    refine Finset.induction_on s ?_ ?_
    · funext z; simp [heckeMul]
    · intro x s hx ih
      rw [Finset.sum_insert hx, Finset.sum_insert hx, heckeMul_add_left, ih]
  have hlin_L2 : ∀ (s : Finset (Equiv.Perm (Fin n))) (f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ),
      heckeLeftGen i (∑ x ∈ s, f x) = ∑ x ∈ s, heckeLeftGen i (f x) := by
    intro s f
    refine Finset.induction_on s ?_ ?_
    · funext z; simp [heckeLeftGen]
    · intro x s hx ih
      rw [Finset.sum_insert hx, Finset.sum_insert hx, heckeLeftGen_add, ih]
  conv_lhs => rw [hdecomp, hlin_L, hlin_M]
  conv_rhs => rw [hdecomp, hlin_M, hlin_L2]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [heckeMul_smul_left, heckeMul_smul_left, heckeLeftGen_smul]
  congr 1
  rw [heckeLeftGen_heckeBasis, heckeMul_heckeBasis_left, heckeLeftGen_heckeLeftAction]
  split_ifs
  · rw [heckeMul_add_left, heckeMul_smul_left, heckeMul_smul_left,
      heckeMul_heckeBasis_left, heckeMul_heckeBasis_left]
  · rw [heckeMul_heckeBasis_left]

private lemma heckeMul_imLeftGen_left {n : ℕ} (i : Fin (n - 1))
    (a b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeMul (imLeftGen i a) b = imLeftGen i (heckeMul a b) := by
  rw [imLeftGen_eq, imLeftGen_eq, heckeMul_sub_left, heckeMul_smul_left,
    heckeMul_heckeLeftGen_left]

private lemma heckeMul_imLeftAction_left {n : ℕ} (x : Equiv.Perm (Fin n))
    (b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeMul (imLeftAction x (heckeBasis 1)) b = imLeftAction x b := by
  suffices ∀ (k : ℕ) (x : Equiv.Perm (Fin n)), coxeterLen x ≤ k →
      heckeMul (imLeftAction x (heckeBasis 1)) b = imLeftAction x b from this (coxeterLen x) x le_rfl
  intro k
  induction k with
  | zero =>
    intro x hx
    have hnone : firstLeftDescent x = none := by
      cases h : firstLeftDescent x with
      | none => rfl
      | some i => have := firstLeftDescent_some_lt h; omega
    have h1 := (firstLeftDescent_eq_none_iff x).mp hnone
    subst h1
    rw [imLeftAction_eq_wordAct, imLeftAction_eq_wordAct, wordAct_one, wordAct_one, heckeMul_one_left]
  | succ k ih =>
    intro x hx
    cases h : firstLeftDescent x with
    | none =>
      have h1 := (firstLeftDescent_eq_none_iff x).mp h
      subst h1
      rw [imLeftAction_eq_wordAct, imLeftAction_eq_wordAct, wordAct_one, wordAct_one, heckeMul_one_left]
    | some i =>
      have hlt := firstLeftDescent_some_lt h
      rw [imLeftAction_eq_wordAct, wordAct_of_some _ h, ← imLeftAction_eq_wordAct,
        heckeMul_imLeftGen_left, ih (simpleRefl i * x) (by omega),
        imLeftAction_eq_wordAct, ← wordAct_of_some imLeftGen h, ← imLeftAction_eq_wordAct]

private lemma im_heckeBasis {n : ℕ} (x : Equiv.Perm (Fin n)) :
    iwahoriMatsumoto (heckeBasis x) = imLeftAction x (heckeBasis 1) := by
  funext z
  simp only [iwahoriMatsumoto, heckeBasis]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ x) h

private lemma im_add {n : ℕ} (a b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    iwahoriMatsumoto (a + b) = iwahoriMatsumoto a + iwahoriMatsumoto b := by
  funext z
  simp only [iwahoriMatsumoto, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma im_smul {n : ℕ} (c : Polynomial ℤ) (a : Equiv.Perm (Fin n) → Polynomial ℤ) :
    iwahoriMatsumoto (c • a) = c • iwahoriMatsumoto a := by
  funext z
  simp only [iwahoriMatsumoto, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

private lemma im_sub {n : ℕ} (a b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    iwahoriMatsumoto (a - b) = iwahoriMatsumoto a - iwahoriMatsumoto b := by
  funext z
  simp only [iwahoriMatsumoto, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma im_heckeBasis_simpleRefl {n : ℕ} (i : Fin (n - 1)) :
    iwahoriMatsumoto (heckeBasis (simpleRefl i)) =
      fun w => (Polynomial.X - 1) * heckeBasis 1 w - heckeBasis (simpleRefl i) w := by
  rw [im_heckeBasis, imLeftAction_eq_wordAct, wordAct_simpleRefl, imLeftGen_eq,
    heckeLeftGen_heckeBasis, if_neg (by rw [coxeterLen_one]; omega), mul_one]
  rfl

private lemma im_heckeLeftGen {n : ℕ} (i : Fin (n - 1))
    (a : Equiv.Perm (Fin n) → Polynomial ℤ) :
    iwahoriMatsumoto (heckeLeftGen i a) = imLeftGen i (iwahoriMatsumoto a) := by
  have hdecomp : a = ∑ x : Equiv.Perm (Fin n), a x • heckeBasis x := by
    funext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, heckeBasis]
    rw [Finset.sum_eq_single z]
    · simp
    · intro y _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ z) h
  have hlin_L : ∀ s : Finset (Equiv.Perm (Fin n)),
      heckeLeftGen i (∑ x ∈ s, a x • heckeBasis x) =
        ∑ x ∈ s, a x • heckeLeftGen i (heckeBasis x) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · funext z; simp [heckeLeftGen]
    · intro x s hx ih
      rw [Finset.sum_insert hx, Finset.sum_insert hx, heckeLeftGen_add, heckeLeftGen_smul, ih]
  have hlin_IM : ∀ (s : Finset (Equiv.Perm (Fin n))) (f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ),
      iwahoriMatsumoto (∑ x ∈ s, f x) = ∑ x ∈ s, iwahoriMatsumoto (f x) := by
    intro s f
    refine Finset.induction_on s ?_ ?_
    · funext z; simp [iwahoriMatsumoto]
    · intro x s hx ih
      rw [Finset.sum_insert hx, Finset.sum_insert hx, im_add, ih]
  have hlin_I : ∀ (s : Finset (Equiv.Perm (Fin n))) (f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ),
      imLeftGen i (∑ x ∈ s, f x) = ∑ x ∈ s, imLeftGen i (f x) := by
    intro s f
    refine Finset.induction_on s ?_ ?_
    · funext z; simp [imLeftGen, heckeLeftGen]
    · intro x s hx ih
      rw [Finset.sum_insert hx, Finset.sum_insert hx, imLeftGen_add, ih]
  conv_lhs => rw [hdecomp, hlin_L, hlin_IM]
  conv_rhs => rw [hdecomp, hlin_IM, hlin_I]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [im_smul, im_smul, imLeftGen_smul]
  congr 1
  rw [heckeLeftGen_heckeBasis, im_heckeBasis, imLeftGen_imLeftAction]
  split_ifs
  · rw [im_add, im_smul, im_smul, im_heckeBasis, im_heckeBasis]
  · rw [im_heckeBasis]

private lemma im_heckeLeftAction {n : ℕ} (x : Equiv.Perm (Fin n))
    (b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    iwahoriMatsumoto (heckeLeftAction x b) = imLeftAction x (iwahoriMatsumoto b) := by
  suffices ∀ (k : ℕ) (x : Equiv.Perm (Fin n)), coxeterLen x ≤ k →
      iwahoriMatsumoto (heckeLeftAction x b) = imLeftAction x (iwahoriMatsumoto b)
    from this (coxeterLen x) x le_rfl
  intro k
  induction k with
  | zero =>
    intro x hx
    have hnone : firstLeftDescent x = none := by
      cases h : firstLeftDescent x with
      | none => rfl
      | some i => have := firstLeftDescent_some_lt h; omega
    have h1 := (firstLeftDescent_eq_none_iff x).mp hnone
    subst h1
    rw [heckeLeftAction_eq_wordAct, imLeftAction_eq_wordAct, wordAct_one, wordAct_one]
  | succ k ih =>
    intro x hx
    cases h : firstLeftDescent x with
    | none =>
      have h1 := (firstLeftDescent_eq_none_iff x).mp h
      subst h1
      rw [heckeLeftAction_eq_wordAct, imLeftAction_eq_wordAct, wordAct_one, wordAct_one]
    | some i =>
      have hlt := firstLeftDescent_some_lt h
      rw [heckeLeftAction_eq_wordAct, wordAct_of_some _ h, ← heckeLeftAction_eq_wordAct,
        im_heckeLeftGen, ih (simpleRefl i * x) (by omega),
        imLeftAction_eq_wordAct, ← wordAct_of_some imLeftGen h, ← imLeftAction_eq_wordAct]

private lemma im_heckeMul {n : ℕ} (a b : Equiv.Perm (Fin n) → Polynomial ℤ) :
    iwahoriMatsumoto (heckeMul a b) = heckeMul (iwahoriMatsumoto a) (iwahoriMatsumoto b) := by
  have hmul_sum : heckeMul a b = ∑ x : Equiv.Perm (Fin n), a x • heckeLeftAction x b := by
    funext z; simp [heckeMul]
  have him_sum : iwahoriMatsumoto a = ∑ x : Equiv.Perm (Fin n), a x • imLeftAction x (heckeBasis 1) := by
    funext z; simp [iwahoriMatsumoto]
  have hlin_IM : ∀ (s : Finset (Equiv.Perm (Fin n))) (f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ),
      iwahoriMatsumoto (∑ x ∈ s, f x) = ∑ x ∈ s, iwahoriMatsumoto (f x) := by
    intro s f
    refine Finset.induction_on s ?_ ?_
    · funext z; simp [iwahoriMatsumoto]
    · intro x s hx ih
      rw [Finset.sum_insert hx, Finset.sum_insert hx, im_add, ih]
  have hlin_M : ∀ (s : Finset (Equiv.Perm (Fin n))) (f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ),
      heckeMul (∑ x ∈ s, f x) (iwahoriMatsumoto b) = ∑ x ∈ s, heckeMul (f x) (iwahoriMatsumoto b) := by
    intro s f
    refine Finset.induction_on s ?_ ?_
    · funext z; simp [heckeMul]
    · intro x s hx ih
      rw [Finset.sum_insert hx, Finset.sum_insert hx, heckeMul_add_left, ih]
  rw [hmul_sum, hlin_IM, him_sum, hlin_M]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [im_smul, heckeMul_smul_left, im_heckeLeftAction, heckeMul_imLeftAction_left]

private lemma im_imLeftGen {n : ℕ} (i : Fin (n - 1))
    (a : Equiv.Perm (Fin n) → Polynomial ℤ) :
    iwahoriMatsumoto (imLeftGen i a) = heckeLeftGen i (iwahoriMatsumoto a) := by
  rw [imLeftGen_eq, im_sub, im_smul, im_heckeLeftGen, imLeftGen_eq]
  funext w
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma im_imLeftAction_one {n : ℕ} (x : Equiv.Perm (Fin n)) :
    iwahoriMatsumoto (imLeftAction x (heckeBasis 1)) = heckeBasis x := by
  suffices ∀ (k : ℕ) (x : Equiv.Perm (Fin n)), coxeterLen x ≤ k →
      iwahoriMatsumoto (imLeftAction x (heckeBasis 1)) = heckeLeftAction x (heckeBasis 1) by
    rw [this (coxeterLen x) x le_rfl, heckeLeftAction_heckeBasis_one]
  intro k
  induction k with
  | zero =>
    intro x hx
    have hnone : firstLeftDescent x = none := by
      cases h : firstLeftDescent x with
      | none => rfl
      | some i => have := firstLeftDescent_some_lt h; omega
    have h1 := (firstLeftDescent_eq_none_iff x).mp hnone
    subst h1
    rw [imLeftAction_eq_wordAct, heckeLeftAction_eq_wordAct, wordAct_one, wordAct_one,
      im_heckeBasis, imLeftAction_eq_wordAct, wordAct_one]
  | succ k ih =>
    intro x hx
    cases h : firstLeftDescent x with
    | none =>
      have h1 := (firstLeftDescent_eq_none_iff x).mp h
      subst h1
      rw [imLeftAction_eq_wordAct, heckeLeftAction_eq_wordAct, wordAct_one, wordAct_one,
        im_heckeBasis, imLeftAction_eq_wordAct, wordAct_one]
    | some i =>
      have hlt := firstLeftDescent_some_lt h
      rw [imLeftAction_eq_wordAct, wordAct_of_some _ h, ← imLeftAction_eq_wordAct,
        im_imLeftGen, ih (simpleRefl i * x) (by omega),
        heckeLeftAction_eq_wordAct, ← wordAct_of_some heckeLeftGen h, ← heckeLeftAction_eq_wordAct]

private lemma im_involutive {n : ℕ} (a : Equiv.Perm (Fin n) → Polynomial ℤ) :
    iwahoriMatsumoto (iwahoriMatsumoto a) = a := by
  have him_sum : iwahoriMatsumoto a = ∑ x : Equiv.Perm (Fin n), a x • imLeftAction x (heckeBasis 1) := by
    funext z; simp [iwahoriMatsumoto]
  have hlin_IM : ∀ (s : Finset (Equiv.Perm (Fin n))) (f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ),
      iwahoriMatsumoto (∑ x ∈ s, f x) = ∑ x ∈ s, iwahoriMatsumoto (f x) := by
    intro s f
    refine Finset.induction_on s ?_ ?_
    · funext z; simp [iwahoriMatsumoto]
    · intro x s hx ih
      rw [Finset.sum_insert hx, Finset.sum_insert hx, im_add, ih]
  rw [him_sum, hlin_IM]
  funext z
  simp only [Finset.sum_apply]
  have hterm : ∀ x : Equiv.Perm (Fin n),
      iwahoriMatsumoto (a x • imLeftAction x (heckeBasis 1)) z = a x * heckeBasis x z := by
    intro x
    rw [im_smul, im_imLeftAction_one]
    rfl
  simp_rw [hterm, heckeBasis]
  rw [Finset.sum_eq_single z]
  · simp
  · intro y _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ z) h

/-! ### Section 5: Trivial & Sign Character Duality Under `iwahoriMatsumoto` -/

private lemma heckeTrivChar_heckeLeftGen {n : ℕ} (i : Fin (n - 1))
    (a : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeTrivChar n (heckeLeftGen i a) = Polynomial.X * heckeTrivChar n a := by
  unfold heckeTrivChar
  rw [Finset.mul_sum]
  have hsplit :
      ∑ w : Equiv.Perm (Fin n), heckeLeftGen i a w * Polynomial.X ^ coxeterLen w =
      (∑ w : Equiv.Perm (Fin n),
        (if coxeterLen (simpleRefl i * w) < coxeterLen w then
          a (simpleRefl i * w) * Polynomial.X ^ coxeterLen w
        else
          Polynomial.X * a (simpleRefl i * w) * Polynomial.X ^ coxeterLen w)) +
      (∑ w : Equiv.Perm (Fin n),
        if coxeterLen (simpleRefl i * w) < coxeterLen w then
          (Polynomial.X - 1) * a w * Polynomial.X ^ coxeterLen w
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [heckeLeftGen]
    split_ifs <;> ring
  rw [hsplit]
  have hreindex :
      (∑ w : Equiv.Perm (Fin n),
        if coxeterLen (simpleRefl i * w) < coxeterLen w then
          a (simpleRefl i * w) * Polynomial.X ^ coxeterLen w
        else
          Polynomial.X * a (simpleRefl i * w) * Polynomial.X ^ coxeterLen w) =
      ∑ w : Equiv.Perm (Fin n),
        if coxeterLen (simpleRefl i * w) < coxeterLen w then
          Polynomial.X * a w * Polynomial.X ^ (coxeterLen (simpleRefl i * w))
        else
          a w * Polynomial.X ^ (coxeterLen w + 1) := by
    refine Fintype.sum_equiv (Equiv.mulLeft (simpleRefl i)) _ _ fun w => ?_
    simp only [Equiv.coe_mulLeft, ← mul_assoc, simpleRefl_mul_self, one_mul]
    by_cases h : coxeterLen (simpleRefl i * w) < coxeterLen w
    · have hnot : ¬ (coxeterLen w < coxeterLen (simpleRefl i * w)) := not_lt.mpr (le_of_lt h)
      have hlen := coxeterLen_simpleRefl_mul_of_lt i w ((coxeterLen_simpleRefl_mul_lt_iff i w).mp h)
      rw [if_pos h, if_neg hnot, hlen]
    · have hgt : w⁻¹ ⟨i.val, by omega⟩ < w⁻¹ ⟨i.val + 1, by omega⟩ := by
        have hne : w⁻¹ ⟨i.val, by omega⟩ ≠ w⁻¹ ⟨i.val + 1, by omega⟩ := by
          intro heq; have := congrArg Fin.val (w⁻¹.injective heq); simp at this
        exact lt_of_le_of_ne (not_lt.mp (mt (coxeterLen_simpleRefl_mul_lt_iff i w).mpr h)) hne
      have hlen := coxeterLen_simpleRefl_mul_of_gt i w hgt
      rw [if_neg h, if_pos (by omega)]
  rw [hreindex, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : coxeterLen (simpleRefl i * w) < coxeterLen w
  · have hlen := coxeterLen_simpleRefl_mul_of_lt i w ((coxeterLen_simpleRefl_mul_lt_iff i w).mp h)
    rw [if_pos h, if_pos h, ← hlen, pow_succ]
    ring
  · rw [if_neg h, if_neg h, pow_succ]
    ring

private lemma heckeTrivChar_imLeftGen {n : ℕ} (i : Fin (n - 1))
    (a : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeTrivChar n (imLeftGen i a) = (-1 : Polynomial ℤ) * heckeTrivChar n a := by
  have h1 : heckeTrivChar n (imLeftGen i a) =
      (Polynomial.X - 1) * heckeTrivChar n a - heckeTrivChar n (heckeLeftGen i a) := by
    simp only [heckeTrivChar, imLeftGen, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  rw [h1, heckeTrivChar_heckeLeftGen]
  ring

private lemma heckeTrivChar_imLeftAction_one {n : ℕ} (x : Equiv.Perm (Fin n)) :
    heckeTrivChar n (imLeftAction x (heckeBasis 1)) = (-1 : Polynomial ℤ) ^ coxeterLen x := by
  suffices ∀ (k : ℕ) (x : Equiv.Perm (Fin n)), coxeterLen x ≤ k →
      heckeTrivChar n (imLeftAction x (heckeBasis 1)) = (-1 : Polynomial ℤ) ^ coxeterLen x
    from this (coxeterLen x) x le_rfl
  intro k
  induction k with
  | zero =>
    intro x hx
    have hnone : firstLeftDescent x = none := by
      cases h : firstLeftDescent x with
      | none => rfl
      | some i => have := firstLeftDescent_some_lt h; omega
    have h1 := (firstLeftDescent_eq_none_iff x).mp hnone
    subst h1
    rw [imLeftAction_eq_wordAct, wordAct_one, coxeterLen_one, pow_zero]
    unfold heckeTrivChar
    rw [Finset.sum_eq_single 1]
    · simp [heckeBasis, coxeterLen_one]
    · intro y _ hne; simp [heckeBasis, hne]
    · intro h; exact absurd (Finset.mem_univ 1) h
  | succ k ih =>
    intro x hx
    cases h : firstLeftDescent x with
    | none =>
      have h1 := (firstLeftDescent_eq_none_iff x).mp h
      subst h1
      rw [imLeftAction_eq_wordAct, wordAct_one, coxeterLen_one, pow_zero]
      unfold heckeTrivChar
      rw [Finset.sum_eq_single 1]
      · simp [heckeBasis, coxeterLen_one]
      · intro y _ hne; simp [heckeBasis, hne]
      · intro h; exact absurd (Finset.mem_univ 1) h
    | some i =>
      have hlt := firstLeftDescent_some_lt h
      have hlen := coxeterLen_simpleRefl_mul_of_lt i x ((coxeterLen_simpleRefl_mul_lt_iff i x).mp hlt)
      rw [imLeftAction_eq_wordAct, wordAct_of_some _ h, ← imLeftAction_eq_wordAct,
        heckeTrivChar_imLeftGen, ih (simpleRefl i * x) (by omega), ← hlen, pow_succ']

private lemma heckeTrivChar_im {n : ℕ} (a : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeTrivChar n (iwahoriMatsumoto a) = heckeSignChar n a := by
  unfold heckeTrivChar heckeSignChar iwahoriMatsumoto
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hpull :
      ∑ w : Equiv.Perm (Fin n), a x * imLeftAction x (heckeBasis 1) w * Polynomial.X ^ coxeterLen w =
      a x * heckeTrivChar n (imLeftAction x (heckeBasis 1)) := by
    unfold heckeTrivChar
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => by ring
  rw [hpull, heckeTrivChar_imLeftAction_one]

private lemma heckeSignChar_im {n : ℕ} (a : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeSignChar n (iwahoriMatsumoto a) = heckeTrivChar n a := by
  rw [← heckeTrivChar_im, im_involutive]

private lemma heckeSignChar_heckeLeftGen {n : ℕ} (i : Fin (n - 1))
    (a : Equiv.Perm (Fin n) → Polynomial ℤ) :
    heckeSignChar n (heckeLeftGen i a) = (-1 : Polynomial ℤ) * heckeSignChar n a := by
  rw [← heckeTrivChar_im, im_heckeLeftGen, heckeTrivChar_imLeftGen, heckeTrivChar_im]

/-! ### Section 6: Matrix Representations (`qPermGen`, `genS4_22`) and `S_4` Duality -/

private lemma evalGenWord_of_none {n d : ℕ}
    (G : Fin (n - 1) → Matrix (Fin d) (Fin d) (Polynomial ℤ))
    {w : Equiv.Perm (Fin n)} (h : firstLeftDescent w = none) :
    evalGenWord G w = 1 := by
  conv_lhs => unfold evalGenWord
  split <;> simp_all

private lemma evalGenWord_of_some {n d : ℕ}
    (G : Fin (n - 1) → Matrix (Fin d) (Fin d) (Polynomial ℤ))
    {w : Equiv.Perm (Fin n)} {i : Fin (n - 1)} (h : firstLeftDescent w = some i) :
    evalGenWord G w = G i * evalGenWord G (simpleRefl i * w) := by
  conv_lhs => unfold evalGenWord
  split <;> simp_all

private lemma evalGenWord_eq_wordAct {n d : ℕ}
    (G : Fin (n - 1) → Matrix (Fin d) (Fin d) (Polynomial ℤ)) (w : Equiv.Perm (Fin n)) :
    evalGenWord G w = wordAct (fun i M => G i * M) w 1 := by
  suffices ∀ (k : ℕ) (w : Equiv.Perm (Fin n)), coxeterLen w ≤ k →
      evalGenWord G w = wordAct (fun i M => G i * M) w 1 from this (coxeterLen w) w le_rfl
  intro k
  induction k with
  | zero =>
    intro w hw
    have hnone : firstLeftDescent w = none := by
      cases h : firstLeftDescent w with
      | none => rfl
      | some i => have := firstLeftDescent_some_lt h; omega
    rw [evalGenWord_of_none G hnone, wordAct_of_none _ hnone]
  | succ k ih =>
    intro w hw
    cases h : firstLeftDescent w with
    | none =>
      rw [evalGenWord_of_none G h, wordAct_of_none _ h]
    | some i =>
      have hlt := firstLeftDescent_some_lt h
      rw [evalGenWord_of_some G h, wordAct_of_some _ h, ih (simpleRefl i * w) (by omega)]

private lemma evalGenRep_heckeLeftGen {n d : ℕ}
    (G : Fin (n - 1) → Matrix (Fin d) (Fin d) (Polynomial ℤ))
    (hquad : ∀ i, G i * G i = ((Polynomial.X : Polynomial ℤ) - 1) • G i + (Polynomial.X : Polynomial ℤ) • 1)
    (hcomm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → G i * G j = G j * G i)
    (hbraid : ∀ (i : ℕ) (h : i + 2 < n),
      G ⟨i, by omega⟩ * G ⟨i + 1, by omega⟩ * G ⟨i, by omega⟩ =
      G ⟨i + 1, by omega⟩ * G ⟨i, by omega⟩ * G ⟨i + 1, by omega⟩)
    (i : Fin (n - 1)) (a : Equiv.Perm (Fin n) → Polynomial ℤ) :
    evalGenRep G (heckeLeftGen i a) = G i * evalGenRep G a := by
  have hword : ∀ w : Equiv.Perm (Fin n),
      G i * evalGenWord G w =
        if coxeterLen (simpleRefl i * w) < coxeterLen w then
          ((Polynomial.X : Polynomial ℤ) - 1) • evalGenWord G w + (Polynomial.X : Polynomial ℤ) • evalGenWord G (simpleRefl i * w)
        else
          evalGenWord G (simpleRefl i * w) := by
    intro w
    simp only [evalGenWord_eq_wordAct]
    exact wordAct_left_mul (fun j M => G j * M)
      (fun j x y => mul_add (G j) x y)
      (fun j c x => Matrix.mul_smul (G j) c x)
      (fun j x => by rw [← Matrix.mul_assoc, hquad j, add_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul])
      (fun j k hjk x => by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcomm j k hjk])
      (fun j hj x => by
        simp only [← Matrix.mul_assoc]
        rw [hbraid j hj])
      (coxeterLen w) w le_rfl i 1
  unfold evalGenRep
  rw [Matrix.mul_sum]
  have hsplit :
      ∑ w : Equiv.Perm (Fin n), heckeLeftGen i a w • evalGenWord G w =
      (∑ w : Equiv.Perm (Fin n),
        if coxeterLen (simpleRefl i * w) < coxeterLen w then
          a (simpleRefl i * w) • evalGenWord G w
        else
          (Polynomial.X * a (simpleRefl i * w)) • evalGenWord G w) +
      (∑ w : Equiv.Perm (Fin n),
        if coxeterLen (simpleRefl i * w) < coxeterLen w then
          ((Polynomial.X - 1) * a w) • evalGenWord G w
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [heckeLeftGen]
    split_ifs
    · rw [add_smul]
    · simp
  rw [hsplit]
  have hreindex :
      (∑ w : Equiv.Perm (Fin n),
        if coxeterLen (simpleRefl i * w) < coxeterLen w then
          a (simpleRefl i * w) • evalGenWord G w
        else
          (Polynomial.X * a (simpleRefl i * w)) • evalGenWord G w) =
      ∑ w : Equiv.Perm (Fin n),
        if coxeterLen (simpleRefl i * w) < coxeterLen w then
          (Polynomial.X * a w) • evalGenWord G (simpleRefl i * w)
        else
          a w • evalGenWord G (simpleRefl i * w) := by
    refine Fintype.sum_equiv (Equiv.mulLeft (simpleRefl i)) _ _ fun w => ?_
    simp only [Equiv.coe_mulLeft, ← mul_assoc, simpleRefl_mul_self, one_mul]
    by_cases h : coxeterLen (simpleRefl i * w) < coxeterLen w
    · have hnot : ¬ (coxeterLen w < coxeterLen (simpleRefl i * w)) := not_lt.mpr (le_of_lt h)
      rw [if_pos h, if_neg hnot]
    · have hgt : w⁻¹ ⟨i.val, by omega⟩ < w⁻¹ ⟨i.val + 1, by omega⟩ := by
        have hne : w⁻¹ ⟨i.val, by omega⟩ ≠ w⁻¹ ⟨i.val + 1, by omega⟩ := by
          intro heq; have := congrArg Fin.val (w⁻¹.injective heq); simp at this
        exact lt_of_le_of_ne (not_lt.mp (mt (coxeterLen_simpleRefl_mul_lt_iff i w).mpr h)) hne
      have hlen := coxeterLen_simpleRefl_mul_of_gt i w hgt
      rw [if_neg h, if_pos (by omega)]
  rw [hreindex, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Matrix.mul_smul, hword w]
  by_cases h : coxeterLen (simpleRefl i * w) < coxeterLen w
  · rw [if_pos h, if_pos h, if_pos h, smul_add, smul_smul, smul_smul, mul_comm (a w), mul_comm (a w),
      add_comm]
  · rw [if_neg h, if_neg h, if_neg h, add_zero]

private lemma evalGenRep_imLeftGen {n d : ℕ}
    (G : Fin (n - 1) → Matrix (Fin d) (Fin d) (Polynomial ℤ))
    (hquad : ∀ i, G i * G i = ((Polynomial.X : Polynomial ℤ) - 1) • G i + (Polynomial.X : Polynomial ℤ) • 1)
    (hcomm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → G i * G j = G j * G i)
    (hbraid : ∀ (i : ℕ) (h : i + 2 < n),
      G ⟨i, by omega⟩ * G ⟨i + 1, by omega⟩ * G ⟨i, by omega⟩ =
      G ⟨i + 1, by omega⟩ * G ⟨i, by omega⟩ * G ⟨i + 1, by omega⟩)
    (i : Fin (n - 1)) (a : Equiv.Perm (Fin n) → Polynomial ℤ) :
    evalGenRep G (imLeftGen i a) =
      (((Polynomial.X : Polynomial ℤ) - 1) • (1 : Matrix (Fin d) (Fin d) (Polynomial ℤ)) - G i) * evalGenRep G a := by
  have h1 : evalGenRep G (imLeftGen i a) =
      ((Polynomial.X : Polynomial ℤ) - 1) • evalGenRep G a - evalGenRep G (heckeLeftGen i a) := by
    simp only [evalGenRep, imLeftGen, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [sub_smul, smul_smul]
  rw [h1, evalGenRep_heckeLeftGen G hquad hcomm hbraid i a, sub_mul, Matrix.smul_mul, one_mul]

private lemma evalGenRep_im {n d : ℕ}
    (G : Fin (n - 1) → Matrix (Fin d) (Fin d) (Polynomial ℤ))
    (hquad : ∀ i, G i * G i = ((Polynomial.X : Polynomial ℤ) - 1) • G i + (Polynomial.X : Polynomial ℤ) • 1)
    (hcomm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → G i * G j = G j * G i)
    (hbraid : ∀ (i : ℕ) (h : i + 2 < n),
      G ⟨i, by omega⟩ * G ⟨i + 1, by omega⟩ * G ⟨i, by omega⟩ =
      G ⟨i + 1, by omega⟩ * G ⟨i, by omega⟩ * G ⟨i + 1, by omega⟩)
    (a : Equiv.Perm (Fin n) → Polynomial ℤ) :
    evalGenRep G (iwahoriMatsumoto a) =
      evalGenRep (fun i => ((Polynomial.X : Polynomial ℤ) - 1) • (1 : Matrix (Fin d) (Fin d) (Polynomial ℤ)) - G i) a := by
  set G' : Fin (n - 1) → Matrix (Fin d) (Fin d) (Polynomial ℤ) :=
    fun i => ((Polynomial.X : Polynomial ℤ) - 1) • (1 : Matrix (Fin d) (Fin d) (Polynomial ℤ)) - G i
  have hbasis : ∀ x : Equiv.Perm (Fin n),
      evalGenRep G (imLeftAction x (heckeBasis 1)) = evalGenWord G' x := by
    suffices ∀ (k : ℕ) (x : Equiv.Perm (Fin n)), coxeterLen x ≤ k →
        evalGenRep G (imLeftAction x (heckeBasis 1)) = evalGenWord G' x
      from fun x => this (coxeterLen x) x le_rfl
    intro k
    induction k with
    | zero =>
      intro x hx
      have hnone : firstLeftDescent x = none := by
        cases h : firstLeftDescent x with
        | none => rfl
        | some i => have := firstLeftDescent_some_lt h; omega
      have h1 := (firstLeftDescent_eq_none_iff x).mp hnone
      subst h1
      rw [imLeftAction_eq_wordAct, wordAct_one, evalGenWord_eq_wordAct, wordAct_one]
      unfold evalGenRep
      rw [Finset.sum_eq_single 1]
      · simp [heckeBasis, evalGenWord_eq_wordAct, wordAct_one]
      · intro y _ hne; simp [heckeBasis, hne]
      · intro h; exact absurd (Finset.mem_univ 1) h
    | succ k ih =>
      intro x hx
      cases h : firstLeftDescent x with
      | none =>
        have h1 := (firstLeftDescent_eq_none_iff x).mp h
        subst h1
        rw [imLeftAction_eq_wordAct, wordAct_one, evalGenWord_eq_wordAct, wordAct_one]
        unfold evalGenRep
        rw [Finset.sum_eq_single 1]
        · simp [heckeBasis, evalGenWord_eq_wordAct, wordAct_one]
        · intro y _ hne; simp [heckeBasis, hne]
        · intro h; exact absurd (Finset.mem_univ 1) h
      | some i =>
        have hlt := firstLeftDescent_some_lt h
        rw [imLeftAction_eq_wordAct, wordAct_of_some _ h, ← imLeftAction_eq_wordAct,
          evalGenRep_imLeftGen G hquad hcomm hbraid i, ih (simpleRefl i * x) (by omega),
          ← evalGenWord_of_some G' h]
  unfold evalGenRep iwahoriMatsumoto
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← hbasis x]
  unfold evalGenRep
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [smul_smul]

private lemma qPermGen_quad {n : ℕ} (i : Fin (n - 1)) :
    qPermGen i * qPermGen i = ((Polynomial.X : Polynomial ℤ) - 1) • qPermGen i + (Polynomial.X : Polynomial ℤ) • 1 := by
  apply Matrix.ext
  intro r c
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  set a : Fin n := ⟨i.val, by omega⟩
  set b : Fin n := ⟨i.val + 1, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a, b] at this
  have hsum : ∑ k : Fin n, qPermGen i r k * qPermGen i k c =
      if r = a then qPermGen i r b * qPermGen i b c
      else if r = b then qPermGen i r a * qPermGen i a c + qPermGen i r b * qPermGen i b c
      else qPermGen i r r * qPermGen i r c := by
    by_cases hra : r = a
    · subst hra
      rw [if_pos rfl, Finset.sum_eq_single b]
      · intro k _ hkb
        have h0 : qPermGen i a k = 0 := by
          simp only [qPermGen]
          have hk1 : k.val ≠ i.val + 1 := fun hk => hkb (Fin.ext hk)
          have hka : a ≠ k → True := fun _ => trivial
          by_cases hka' : k = a
          · subst hka'; simp [a]
          · have hk0 : k.val ≠ i.val := fun hk => hka' (Fin.ext hk)
            simp [a, hk0, hk1, Ne.symm hka']
        rw [h0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ b) h
    · by_cases hrb : r = b
      · subst hrb
        rw [if_neg hab.symm, if_pos rfl]
        have hsub : ∑ k : Fin n, qPermGen i b k * qPermGen i k c =
            ∑ k ∈ ({a, b} : Finset (Fin n)), qPermGen i b k * qPermGen i k c := by
          symm
          refine Finset.sum_subset (fun _ _ => Finset.mem_univ _) fun k _ hnot => ?_
          have hka : k ≠ a := fun h => hnot (by simp [h])
          have hkb : k ≠ b := fun h => hnot (by simp [h])
          have hk0 : k.val ≠ i.val := fun hk => hka (Fin.ext hk)
          have hk1 : k.val ≠ i.val + 1 := fun hk => hkb (Fin.ext hk)
          have h0 : qPermGen i b k = 0 := by
            simp [qPermGen, b, hk0, hk1, Ne.symm hkb]
          rw [h0, zero_mul]
        rw [hsub, Finset.sum_pair hab]
      · rw [if_neg hra, if_neg hrb, Finset.sum_eq_single r]
        · intro k _ hkr
          have hr0 : r.val ≠ i.val := fun hr => hra (Fin.ext hr)
          have hr1 : r.val ≠ i.val + 1 := fun hr => hrb (Fin.ext hr)
          have h0 : qPermGen i r k = 0 := by
            simp [qPermGen, hr0, hr1, Ne.symm hkr]
          rw [h0, zero_mul]
        · intro h; exact absurd (Finset.mem_univ r) h
  rw [hsum]
  by_cases hra : r = a
  · subst hra
    by_cases hca : c = a
    · subst hca; simp [qPermGen, a, b]
    · by_cases hcb : c = b
      · subst hcb; simp [qPermGen, a, b, hab]; ring
      · have hc0 : c.val ≠ i.val := fun hc => hca (Fin.ext hc)
        have hc1 : c.val ≠ i.val + 1 := fun hc => hcb (Fin.ext hc)
        simp [qPermGen, a, b, hc0, hc1, Ne.symm hca, Ne.symm hcb]
  · by_cases hrb : r = b
    · subst hrb
      by_cases hca : c = a
      · subst hca; simp [qPermGen, a, b, hab.symm]
      · by_cases hcb : c = b
        · subst hcb; simp [qPermGen, a, b]; ring
        · have hc0 : c.val ≠ i.val := fun hc => hca (Fin.ext hc)
          have hc1 : c.val ≠ i.val + 1 := fun hc => hcb (Fin.ext hc)
          simp [qPermGen, a, b, hc0, hc1, Ne.symm hca, Ne.symm hcb]
    · have hr0 : r.val ≠ i.val := fun hr => hra (Fin.ext hr)
      have hr1 : r.val ≠ i.val + 1 := fun hr => hrb (Fin.ext hr)
      by_cases hrc : r = c
      · rw [← hrc]; simp [qPermGen, hra, hrb, hr0, hr1]; ring
      · simp [qPermGen, hra, hrb, hr0, hr1, hrc]

private lemma qPermGen_comm {n : ℕ} (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    qPermGen i * qPermGen j = qPermGen j * qPermGen i := by
  apply Matrix.ext
  intro r c
  simp only [Matrix.mul_apply]
  set ai : Fin n := ⟨i.val, by omega⟩
  set bi : Fin n := ⟨i.val + 1, by omega⟩
  set aj : Fin n := ⟨j.val, by omega⟩
  set bj : Fin n := ⟨j.val + 1, by omega⟩
  have hrow : ∀ (m : Fin (n - 1)) (x y : Fin n),
      x.val ≠ m.val → x.val ≠ m.val + 1 →
      qPermGen m x y = if x = y then Polynomial.X else 0 := by
    intro m x y hx0 hx1
    simp [qPermGen, hx0, hx1]
  have hcol : ∀ (m : Fin (n - 1)) (x y : Fin n),
      y.val ≠ m.val → y.val ≠ m.val + 1 →
      qPermGen m x y = if x = y then Polynomial.X else 0 := by
    intro m x y hy0 hy1
    simp [qPermGen, hy0, hy1]
  by_cases hri : r.val = i.val ∨ r.val = i.val + 1
  · have hrj0 : r.val ≠ j.val := by omega
    have hrj1 : r.val ≠ j.val + 1 := by omega
    have hRHS : ∑ k : Fin n, qPermGen j r k * qPermGen i k c = Polynomial.X * qPermGen i r c := by
      rw [Finset.sum_eq_single r]
      · rw [hrow j r r hrj0 hrj1, if_pos rfl]
      · intro k _ hkr; rw [hrow j r k hrj0 hrj1, if_neg (Ne.symm hkr), zero_mul]
      · intro hm; exact absurd (Finset.mem_univ r) hm
    have hLHS : ∑ k : Fin n, qPermGen i r k * qPermGen j k c = qPermGen i r c * Polynomial.X := by
      have hsub : ∑ k : Fin n, qPermGen i r k * qPermGen j k c =
          ∑ k ∈ ({ai, bi} : Finset (Fin n)), qPermGen i r k * qPermGen j k c := by
        symm
        refine Finset.sum_subset (fun _ _ => Finset.mem_univ _) fun k _ hnot => ?_
        have hk0 : k.val ≠ i.val := fun hk => hnot (by have : k = ai := Fin.ext hk; simp [this])
        have hk1 : k.val ≠ i.val + 1 := fun hk => hnot (by have : k = bi := Fin.ext hk; simp [this])
        have hkr : r ≠ k := by intro heq; subst heq; omega
        rw [hcol i r k hk0 hk1, if_neg hkr, zero_mul]
      rw [hsub]
      have hterm : ∀ k ∈ ({ai, bi} : Finset (Fin n)),
          qPermGen i r k * qPermGen j k c = qPermGen i r k * (if k = c then Polynomial.X else 0) := by
        intro k hk
        have hkj : k.val = i.val ∨ k.val = i.val + 1 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> simp [ai, bi]
        rw [hrow j k c (by omega) (by omega)]
      rw [Finset.sum_congr rfl hterm]
      by_cases hci : c ∈ ({ai, bi} : Finset (Fin n))
      · rw [Finset.sum_eq_single c]
        · simp
        · intro k _ hkc; simp [hkc]
        · intro hm; exact absurd hci hm
      · have hc0 : c.val ≠ i.val := fun hc => hci (by have : c = ai := Fin.ext hc; simp [this])
        have hc1 : c.val ≠ i.val + 1 := fun hc => hci (by have : c = bi := Fin.ext hc; simp [this])
        have hrc : r ≠ c := by intro heq; subst heq; omega
        rw [hcol i r c hc0 hc1, if_neg hrc, zero_mul]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkc : k ≠ c := fun heq => hci (heq ▸ hk)
        simp [hkc]
    rw [hLHS, hRHS, mul_comm]
  · have hri0 : r.val ≠ i.val := fun hr => hri (Or.inl hr)
    have hri1 : r.val ≠ i.val + 1 := fun hr => hri (Or.inr hr)
    have hLHS : ∑ k : Fin n, qPermGen i r k * qPermGen j k c = Polynomial.X * qPermGen j r c := by
      rw [Finset.sum_eq_single r]
      · rw [hrow i r r hri0 hri1, if_pos rfl]
      · intro k _ hkr; rw [hrow i r k hri0 hri1, if_neg (Ne.symm hkr), zero_mul]
      · intro hm; exact absurd (Finset.mem_univ r) hm
    have hRHS : ∑ k : Fin n, qPermGen j r k * qPermGen i k c = qPermGen j r c * Polynomial.X := by
      by_cases hrj : r.val = j.val ∨ r.val = j.val + 1
      · have hsub : ∑ k : Fin n, qPermGen j r k * qPermGen i k c =
            ∑ k ∈ ({aj, bj} : Finset (Fin n)), qPermGen j r k * qPermGen i k c := by
          symm
          refine Finset.sum_subset (fun _ _ => Finset.mem_univ _) fun k _ hnot => ?_
          have hk0 : k.val ≠ j.val := fun hk => hnot (by have : k = aj := Fin.ext hk; simp [this])
          have hk1 : k.val ≠ j.val + 1 := fun hk => hnot (by have : k = bj := Fin.ext hk; simp [this])
          have hkr : r ≠ k := by intro heq; subst heq; omega
          rw [hcol j r k hk0 hk1, if_neg hkr, zero_mul]
        rw [hsub]
        have hterm : ∀ k ∈ ({aj, bj} : Finset (Fin n)),
            qPermGen j r k * qPermGen i k c = qPermGen j r k * (if k = c then Polynomial.X else 0) := by
          intro k hk
          have hki : k.val = j.val ∨ k.val = j.val + 1 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl <;> simp [aj, bj]
          rw [hrow i k c (by omega) (by omega)]
        rw [Finset.sum_congr rfl hterm]
        by_cases hcj : c ∈ ({aj, bj} : Finset (Fin n))
        · rw [Finset.sum_eq_single c]
          · simp
          · intro k _ hkc; simp [hkc]
          · intro hm; exact absurd hcj hm
        · have hc0 : c.val ≠ j.val := fun hc => hcj (by have : c = aj := Fin.ext hc; simp [this])
          have hc1 : c.val ≠ j.val + 1 := fun hc => hcj (by have : c = bj := Fin.ext hc; simp [this])
          have hrc : r ≠ c := by intro heq; subst heq; omega
          rw [hcol j r c hc0 hc1, if_neg hrc, zero_mul]
          refine Finset.sum_eq_zero fun k hk => ?_
          have hkc : k ≠ c := fun heq => hcj (heq ▸ hk)
          simp [hkc]
      · have hrj0 : r.val ≠ j.val := fun hr => hrj (Or.inl hr)
        have hrj1 : r.val ≠ j.val + 1 := fun hr => hrj (Or.inr hr)
        rw [Finset.sum_eq_single r]
        · rw [hrow j r r hrj0 hrj1, if_pos rfl, hrow i r c hri0 hri1, hrow j r c hrj0 hrj1]
          split_ifs <;> ring
        · intro k _ hkr; rw [hrow j r k hrj0 hrj1, if_neg (Ne.symm hkr), zero_mul]
        · intro hm; exact absurd (Finset.mem_univ r) hm
    rw [hLHS, hRHS, mul_comm]

private lemma qPermGen_braid {n : ℕ} (i : ℕ) (h : i + 2 < n) :
    qPermGen (n := n) ⟨i, by omega⟩ * qPermGen (n := n) ⟨i + 1, by omega⟩ *
      qPermGen (n := n) ⟨i, by omega⟩ =
    qPermGen (n := n) ⟨i + 1, by omega⟩ * qPermGen (n := n) ⟨i, by omega⟩ *
      qPermGen (n := n) ⟨i + 1, by omega⟩ := by
  set a : Fin n := ⟨i, by omega⟩
  set b : Fin n := ⟨i + 1, by omega⟩
  set c0 : Fin n := ⟨i + 2, h⟩
  set A := qPermGen (n := n) ⟨i, by omega⟩
  set B := qPermGen (n := n) ⟨i + 1, by omega⟩
  have hab : a ≠ b := by intro heq; have := congrArg Fin.val heq; simp [a, b] at this
  have hac : a ≠ c0 := by intro heq; have := congrArg Fin.val heq; simp [a, c0] at this
  have hbc : b ≠ c0 := by intro heq; have := congrArg Fin.val heq; simp [b, c0] at this
  have hA_out : ∀ r k : Fin n, r ≠ a → r ≠ b → A r k = if r = k then Polynomial.X else 0 := by
    intro r k hra hrb
    have hr0 : r.val ≠ i := fun hr => hra (Fin.ext hr)
    have hr1 : r.val ≠ i + 1 := fun hr => hrb (Fin.ext hr)
    simp [A, qPermGen, hr0, hr1]
  have hB_out : ∀ r k : Fin n, r ≠ b → r ≠ c0 → B r k = if r = k then Polynomial.X else 0 := by
    intro r k hrb hrc
    have hr1 : r.val ≠ i + 1 := fun hr => hrb (Fin.ext hr)
    have hr2 : r.val ≠ i + 2 := fun hr => hrc (Fin.ext hr)
    simp [B, qPermGen, hr1, hr2]
  have hA_in : ∀ r k : Fin n, r ∈ ({a, b, c0} : Finset (Fin n)) →
      k ∉ ({a, b, c0} : Finset (Fin n)) → A r k = 0 := by
    intro r k hr hk
    have hk0 : k.val ≠ i := fun h0 => hk (by have : k = a := Fin.ext h0; simp [this])
    have hk1 : k.val ≠ i + 1 := fun h1 => hk (by have : k = b := Fin.ext h1; simp [this])
    have hrk : r ≠ k := fun heq => hk (heq ▸ hr)
    simp [A, qPermGen, hk0, hk1, hrk]
  have hB_in : ∀ r k : Fin n, r ∈ ({a, b, c0} : Finset (Fin n)) →
      k ∉ ({a, b, c0} : Finset (Fin n)) → B r k = 0 := by
    intro r k hr hk
    have hk1 : k.val ≠ i + 1 := fun h1 => hk (by have : k = b := Fin.ext h1; simp [this])
    have hk2 : k.val ≠ i + 2 := fun h2 => hk (by have : k = c0 := Fin.ext h2; simp [this])
    have hrk : r ≠ k := fun heq => hk (heq ▸ hr)
    simp [B, qPermGen, hk1, hk2, hrk]
  have hsum3 : ∀ (M N : Matrix (Fin n) (Fin n) (Polynomial ℤ)) (r c : Fin n),
      (∀ k ∉ ({a, b, c0} : Finset (Fin n)), M r k = 0) →
      (M * N) r c = M r a * N a c + M r b * N b c + M r c0 * N c0 c := by
    intro M N r c h0
    rw [Matrix.mul_apply]
    have hsub : ∑ k : Fin n, M r k * N k c =
        ∑ k ∈ ({a, b, c0} : Finset (Fin n)), M r k * N k c := by
      symm
      refine Finset.sum_subset (fun _ _ => Finset.mem_univ _) fun k _ hk => by rw [h0 k hk, zero_mul]
    rw [hsub, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton]
    ring
  apply Matrix.ext
  intro r c
  by_cases hr : r ∈ ({a, b, c0} : Finset (Fin n))
  · have hAB_out : ∀ k ∉ ({a, b, c0} : Finset (Fin n)), (A * B) r k = 0 := by
      intro k hk
      rw [hsum3 A B r k (hA_in r · hr)]
      rw [hB_in a k (by simp) hk, hB_in b k (by simp) hk, hB_in c0 k (by simp) hk]
      ring
    have hBA_out : ∀ k ∉ ({a, b, c0} : Finset (Fin n)), (B * A) r k = 0 := by
      intro k hk
      rw [hsum3 B A r k (hB_in r · hr)]
      rw [hA_in a k (by simp) hk, hA_in b k (by simp) hk, hA_in c0 k (by simp) hk]
      ring
    rw [hsum3 (A * B) A r c hAB_out, hsum3 (B * A) B r c hBA_out]
    rw [hsum3 A B r a (hA_in r · hr), hsum3 A B r b (hA_in r · hr), hsum3 A B r c0 (hA_in r · hr)]
    rw [hsum3 B A r a (hB_in r · hr), hsum3 B A r b (hB_in r · hr), hsum3 B A r c0 (hB_in r · hr)]
    by_cases hc : c ∈ ({a, b, c0} : Finset (Fin n))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hr hc
      have h112 : i + 1 + 1 = i + 2 := by omega
      have hA_aa : A a a = 0 := by simp [A, qPermGen, a]
      have hA_ab : A a b = Polynomial.X := by simp [A, qPermGen, a, b]
      have hA_ac : A a c0 = 0 := by simp [A, qPermGen, a, c0, hac]
      have hA_ba : A b a = 1 := by simp [A, qPermGen, a, b]
      have hA_bb : A b b = Polynomial.X - 1 := by simp [A, qPermGen, b]
      have hA_bc : A b c0 = 0 := by simp [A, qPermGen, b, c0, hbc]
      have hA_ca : A c0 a = 0 := by simp [A, qPermGen, a, c0, hac.symm]
      have hA_cb : A c0 b = 0 := by simp [A, qPermGen, b, c0, hbc.symm]
      have hA_cc : A c0 c0 = Polynomial.X := by simp [A, qPermGen, c0]
      have hB_aa : B a a = Polynomial.X := by simp [B, qPermGen, a, h112]
      have hB_ab : B a b = 0 := by simp [B, qPermGen, a, b, hab, h112]
      have hB_ac : B a c0 = 0 := by simp [B, qPermGen, a, c0, hac, h112]
      have hB_ba : B b a = 0 := by simp [B, qPermGen, a, b, hab.symm, h112]
      have hB_bb : B b b = 0 := by simp [B, qPermGen, b]
      have hB_bc : B b c0 = Polynomial.X := by simp [B, qPermGen, b, c0, h112]
      have hB_ca : B c0 a = 0 := by simp [B, qPermGen, a, c0, hac.symm, h112]
      have hB_cb : B c0 b = 1 := by simp [B, qPermGen, b, c0, h112]
      have hB_cc : B c0 c0 = Polynomial.X - 1 := by simp [B, qPermGen, c0, h112]
      rcases hr with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
        simp only [hA_aa, hA_ab, hA_ac, hA_ba, hA_bb, hA_bc, hA_ca, hA_cb, hA_cc,
          hB_aa, hB_ab, hB_ac, hB_ba, hB_bb, hB_bc, hB_ca, hB_cb, hB_cc] <;> ring
    · rw [hA_in a c (by simp) hc, hA_in b c (by simp) hc, hA_in c0 c (by simp) hc,
        hB_in a c (by simp) hc, hB_in b c (by simp) hc, hB_in c0 c (by simp) hc]
      ring
  · have hra : r ≠ a := fun h0 => hr (by simp [h0])
    have hrb : r ≠ b := fun h0 => hr (by simp [h0])
    have hrc : r ≠ c0 := fun h0 => hr (by simp [h0])
    have hrowM : ∀ (M : Matrix (Fin n) (Fin n) (Polynomial ℤ)),
        (A * M) r c = Polynomial.X * M r c := by
      intro M
      rw [Matrix.mul_apply, Finset.sum_eq_single r]
      · rw [hA_out r r hra hrb, if_pos rfl]
      · intro k _ hkr; rw [hA_out r k hra hrb, if_neg (Ne.symm hkr), zero_mul]
      · intro hm; exact absurd (Finset.mem_univ r) hm
    have hrowN : ∀ (M : Matrix (Fin n) (Fin n) (Polynomial ℤ)),
        (B * M) r c = Polynomial.X * M r c := by
      intro M
      rw [Matrix.mul_apply, Finset.sum_eq_single r]
      · rw [hB_out r r hrb hrc, if_pos rfl]
      · intro k _ hkr; rw [hB_out r k hrb hrc, if_neg (Ne.symm hkr), zero_mul]
      · intro hm; exact absurd (Finset.mem_univ r) hm
    rw [Matrix.mul_assoc, hrowM, hrowN, hA_out r c hra hrb,
      Matrix.mul_assoc, hrowN, hrowM, hB_out r c hrb hrc]

private lemma heckeStdChar_4_im (a : Equiv.Perm (Fin 4) → Polynomial ℤ) :
    heckeStdChar 4 (iwahoriMatsumoto a) = charS4_211 a := by
  unfold heckeStdChar charS4_211 qPermRep repS4_imPerm
  rw [evalGenRep_im (qPermGen (n := 4)) qPermGen_quad qPermGen_comm qPermGen_braid a,
    heckeTrivChar_im]

private lemma genS4_22_quad (i : Fin 3) :
    genS4_22 i * genS4_22 i = ((Polynomial.X : Polynomial ℤ) - 1) • genS4_22 i + (Polynomial.X : Polynomial ℤ) • 1 := by
  fin_cases i <;> apply Matrix.ext <;> intro r c <;>
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fin.sum_univ_two] <;>
    fin_cases r <;> fin_cases c <;>
    simp [genS4_22] <;> ring

private lemma genS4_22_comm (i j : Fin 3) (h : i.val + 2 ≤ j.val) :
    genS4_22 i * genS4_22 j = genS4_22 j * genS4_22 i := by
  fin_cases i <;> fin_cases j <;> simp [genS4_22] at h ⊢

private lemma genS4_22_braid (i : ℕ) (h : i + 2 < 4) :
    genS4_22 ⟨i, by omega⟩ * genS4_22 ⟨i + 1, by omega⟩ * genS4_22 ⟨i, by omega⟩ =
    genS4_22 ⟨i + 1, by omega⟩ * genS4_22 ⟨i, by omega⟩ * genS4_22 ⟨i + 1, by omega⟩ := by
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl <;> apply Matrix.ext <;> intro r c <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two] <;>
    fin_cases r <;> fin_cases c <;>
    simp [genS4_22]

private lemma charS4_22_im (a : Equiv.Perm (Fin 4) → Polynomial ℤ) :
    charS4_22 (iwahoriMatsumoto a) = charS4_22 a := by
  let P : Matrix (Fin 2) (Fin 2) (Polynomial ℤ) :=
    fun r c =>
      match r.val, c.val with
      | 0, 0 => -Polynomial.X
      | 0, 1 => -Polynomial.X * (Polynomial.X + 1)
      | 1, 0 => Polynomial.X + 1
      | _, _ => Polynomial.X
  let Padj : Matrix (Fin 2) (Fin 2) (Polynomial ℤ) :=
    fun r c =>
      match r.val, c.val with
      | 0, 0 => Polynomial.X
      | 0, 1 => Polynomial.X * (Polynomial.X + 1)
      | 1, 0 => -(Polynomial.X + 1)
      | _, _ => -Polynomial.X
  let detP : Polynomial ℤ := Polynomial.X * (Polynomial.X ^ 2 + Polynomial.X + 1)
  have hP_Padj : P * Padj = detP • 1 := by
    apply Matrix.ext
    intro r c
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two]
    fin_cases r <;> fin_cases c <;> simp [P, Padj, detP] <;> ring
  have hPadj_P : Padj * P = detP • 1 := by
    apply Matrix.ext
    intro r c
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two]
    fin_cases r <;> fin_cases c <;> simp [P, Padj, detP] <;> ring
  have hintertwine_gen : ∀ i : Fin 3,
      (((Polynomial.X : Polynomial ℤ) - 1) • (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) - genS4_22 i) * P =
        P * genS4_22 i := by
    intro i
    fin_cases i <;> apply Matrix.ext <;> intro r c <;>
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fin.sum_univ_two] <;>
      fin_cases r <;> fin_cases c <;> simp [P, genS4_22] <;> ring
  set G' : Fin 3 → Matrix (Fin 2) (Fin 2) (Polynomial ℤ) :=
    fun i => ((Polynomial.X : Polynomial ℤ) - 1) • (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) - genS4_22 i
  have hintertwine_word : ∀ w : Equiv.Perm (Fin 4),
      evalGenWord G' w * P = P * evalGenWord genS4_22 w := by
    suffices ∀ (k : ℕ) (w : Equiv.Perm (Fin 4)), coxeterLen w ≤ k →
        evalGenWord G' w * P = P * evalGenWord genS4_22 w
      from fun w => this (coxeterLen w) w le_rfl
    intro k
    induction k with
    | zero =>
      intro w hw
      have hnone : firstLeftDescent w = none := by
        cases h : firstLeftDescent w with
        | none => rfl
        | some i => have := firstLeftDescent_some_lt h; omega
      rw [evalGenWord_of_none G' hnone, evalGenWord_of_none genS4_22 hnone, one_mul, mul_one]
    | succ k ih =>
      intro w hw
      cases h : firstLeftDescent w with
      | none =>
        rw [evalGenWord_of_none G' h, evalGenWord_of_none genS4_22 h, one_mul, mul_one]
      | some i =>
        have hlt := firstLeftDescent_some_lt h
        rw [evalGenWord_of_some G' h, evalGenWord_of_some genS4_22 h]
        rw [Matrix.mul_assoc, ih (simpleRefl i * w) (by omega),
          ← Matrix.mul_assoc, hintertwine_gen i, Matrix.mul_assoc]
  have hintertwine : repS4_22 (iwahoriMatsumoto a) * P = P * repS4_22 a := by
    unfold repS4_22
    rw [@evalGenRep_im 4 2 genS4_22 genS4_22_quad genS4_22_comm genS4_22_braid a]
    unfold evalGenRep
    rw [Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, hintertwine_word w]
  have htr : detP * charS4_22 (iwahoriMatsumoto a) = detP * charS4_22 a := by
    unfold charS4_22
    calc
      detP * Matrix.trace (repS4_22 (iwahoriMatsumoto a))
          = Matrix.trace ((detP • (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℤ))) *
              repS4_22 (iwahoriMatsumoto a)) := by
            rw [Matrix.smul_mul, one_mul, Matrix.trace_smul, smul_eq_mul]
      _ = Matrix.trace ((P * Padj) * repS4_22 (iwahoriMatsumoto a)) := by rw [hP_Padj]
      _ = Matrix.trace (Padj * (repS4_22 (iwahoriMatsumoto a) * P)) := by
            rw [Matrix.mul_assoc, Matrix.trace_mul_comm P, Matrix.mul_assoc]
      _ = Matrix.trace (Padj * (P * repS4_22 a)) := by rw [hintertwine]
      _ = Matrix.trace ((Padj * P) * repS4_22 a) := by rw [Matrix.mul_assoc]
      _ = detP * Matrix.trace (repS4_22 a) := by
            rw [hPadj_P, Matrix.smul_mul, one_mul, Matrix.trace_smul, smul_eq_mul]
  have hdet_ne : detP ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : Polynomial ℤ => p.coeff 1) h0
    simp only [detP, mul_add, mul_one, Polynomial.coeff_add, Polynomial.coeff_zero] at hcoeff
    have h1 : (Polynomial.X * Polynomial.X ^ 2 : Polynomial ℤ).coeff 1 = 0 := by
      rw [show (Polynomial.X * Polynomial.X ^ 2 : Polynomial ℤ) = Polynomial.X ^ 3 by ring,
        Polynomial.coeff_X_pow]
      decide
    have h2 : (Polynomial.X * Polynomial.X : Polynomial ℤ).coeff 1 = 0 := by
      rw [show (Polynomial.X * Polynomial.X : Polynomial ℤ) = Polynomial.X ^ 2 by ring,
        Polynomial.coeff_X_pow]
      decide
    have h3 : (Polynomial.X : Polynomial ℤ).coeff 1 = 1 := Polynomial.coeff_X_one
    rw [h1, h2, h3] at hcoeff
    omega
  exact mul_left_cancel₀ hdet_ne htr

/-! ### Section 7: All-`n` Longest-Element Kazhdan–Lusztig Theorem -/

private lemma heckeLeftGen_klLongest {n : ℕ} (i : Fin (n - 1)) :
    heckeLeftGen i (klLongest n) = fun _ => Polynomial.X := by
  funext w
  simp only [heckeLeftGen, klLongest]
  split_ifs <;> ring

private lemma heckeLeftAction_klLongest {n : ℕ} (x : Equiv.Perm (Fin n)) :
    heckeLeftAction x (klLongest n) = fun _ => Polynomial.X ^ coxeterLen x := by
  suffices ∀ (k : ℕ) (x : Equiv.Perm (Fin n)), coxeterLen x ≤ k →
      heckeLeftAction x (klLongest n) = fun _ => Polynomial.X ^ coxeterLen x
    from this (coxeterLen x) x le_rfl
  intro k
  induction k with
  | zero =>
    intro x hx
    have hnone : firstLeftDescent x = none := by
      cases h : firstLeftDescent x with
      | none => rfl
      | some i => have := firstLeftDescent_some_lt h; omega
    have h1 := (firstLeftDescent_eq_none_iff x).mp hnone
    subst h1
    rw [heckeLeftAction_eq_wordAct, wordAct_one, coxeterLen_one, pow_zero]
    rfl
  | succ k ih =>
    intro x hx
    cases h : firstLeftDescent x with
    | none =>
      have h1 := (firstLeftDescent_eq_none_iff x).mp h
      subst h1
      rw [heckeLeftAction_eq_wordAct, wordAct_one, coxeterLen_one, pow_zero]
      rfl
    | some i =>
      have hlt := firstLeftDescent_some_lt h
      have hlen := coxeterLen_simpleRefl_mul_of_lt i x ((coxeterLen_simpleRefl_mul_lt_iff i x).mp hlt)
      rw [heckeLeftAction_eq_wordAct, wordAct_of_some _ h, ← heckeLeftAction_eq_wordAct,
        ih (simpleRefl i * x) (by omega)]
      have hsmul : (fun _ : Equiv.Perm (Fin n) => Polynomial.X ^ coxeterLen (simpleRefl i * x)) =
          ((Polynomial.X : Polynomial ℤ) ^ coxeterLen (simpleRefl i * x)) • klLongest n := by
        funext w; simp [klLongest]
      rw [hsmul, heckeLeftGen_smul, heckeLeftGen_klLongest]
      funext w
      simp only [Pi.smul_apply, smul_eq_mul, ← hlen, pow_succ]

private lemma heckeMul_simpleRefl_klLongest {n : ℕ} (i : Fin (n - 1)) :
    heckeMul (heckeBasis (simpleRefl i)) (klLongest n) =
      fun w => Polynomial.X * klLongest n w := by
  rw [heckeMul_heckeBasis_left, heckeLeftAction_klLongest, coxeterLen_simpleRefl, pow_one]
  funext w
  simp [klLongest]

private lemma heckeMul_klLongest_klLongest (n : ℕ) :
    heckeMul (klLongest n) (klLongest n) =
      fun w => (∑ x : Equiv.Perm (Fin n), Polynomial.X ^ coxeterLen x) * klLongest n w := by
  funext w
  simp only [heckeMul, heckeLeftAction_klLongest, klLongest, one_mul, mul_one]

private lemma heckeTrivChar_klLongest (n : ℕ) :
    heckeTrivChar n (klLongest n) = ∑ x : Equiv.Perm (Fin n), Polynomial.X ^ coxeterLen x := by
  simp [heckeTrivChar, klLongest]

private lemma heckeSignChar_klLongest_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    heckeSignChar n (klLongest n) = 0 := by
  let i0 : Fin (n - 1) := ⟨0, by omega⟩
  have h1 := heckeSignChar_heckeLeftGen i0 (klLongest n)
  rw [heckeLeftGen_klLongest] at h1
  have h2 : heckeSignChar n (fun _ => Polynomial.X) = Polynomial.X * heckeSignChar n (klLongest n) := by
    unfold heckeSignChar
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => by simp [klLongest]
  rw [h2] at h1
  have hzero : (Polynomial.X + 1) * heckeSignChar n (klLongest n) = 0 := by
    calc (Polynomial.X + 1) * heckeSignChar n (klLongest n)
        = Polynomial.X * heckeSignChar n (klLongest n) -
            (-1 : Polynomial ℤ) * heckeSignChar n (klLongest n) := by ring
      _ = 0 := sub_eq_zero.mpr h1
  have hne : (Polynomial.X + 1 : Polynomial ℤ) ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff 0) h0
    simp [Polynomial.coeff_X_zero] at hc
  exact (mul_eq_zero.mp hzero).resolve_left hne

private lemma qPermGen_row_sum {n : ℕ} (i : Fin (n - 1)) (r : Fin n) :
    ∑ c : Fin n, qPermGen i r c = Polynomial.X := by
  set a : Fin n := ⟨i.val, by omega⟩
  set b : Fin n := ⟨i.val + 1, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a, b] at this
  by_cases hra : r = a
  · subst hra
    rw [Finset.sum_eq_single b]
    · simp [qPermGen, a, b]
    · intro c _ hcb
      have hc1 : c.val ≠ i.val + 1 := fun h1 => hcb (Fin.ext h1)
      by_cases hca : c = a
      · subst hca; simp [qPermGen, a]
      · have hc0 : c.val ≠ i.val := fun h0 => hca (Fin.ext h0)
        simp [qPermGen, a, hc0, hc1, Ne.symm hca]
    · intro hm; exact absurd (Finset.mem_univ b) hm
  · by_cases hrb : r = b
    · subst hrb
      have hsub : ∑ c : Fin n, qPermGen i b c =
          ∑ c ∈ ({a, b} : Finset (Fin n)), qPermGen i b c := by
        symm
        refine Finset.sum_subset (fun _ _ => Finset.mem_univ _) fun c _ hnot => ?_
        have hca : c ≠ a := fun h => hnot (by simp [h])
        have hcb : c ≠ b := fun h => hnot (by simp [h])
        have hc0 : c.val ≠ i.val := fun h0 => hca (Fin.ext h0)
        have hc1 : c.val ≠ i.val + 1 := fun h1 => hcb (Fin.ext h1)
        simp [qPermGen, b, hc0, hc1, Ne.symm hcb]
      rw [hsub, Finset.sum_pair hab]
      simp [qPermGen, a, b]
    · have hr0 : r.val ≠ i.val := fun h0 => hra (Fin.ext h0)
      have hr1 : r.val ≠ i.val + 1 := fun h1 => hrb (Fin.ext h1)
      rw [Finset.sum_eq_single r]
      · simp [qPermGen, hr0, hr1]
      · intro c _ hcr; simp [qPermGen, hr0, hr1, Ne.symm hcr]
      · intro hm; exact absurd (Finset.mem_univ r) hm

private lemma evalGenWord_qPermGen_row_sum {n : ℕ} (w : Equiv.Perm (Fin n)) (r : Fin n) :
    ∑ c : Fin n, evalGenWord (qPermGen (n := n)) w r c = Polynomial.X ^ coxeterLen w := by
  suffices ∀ (k : ℕ) (w : Equiv.Perm (Fin n)), coxeterLen w ≤ k →
      ∀ r : Fin n, ∑ c : Fin n, evalGenWord (qPermGen (n := n)) w r c = Polynomial.X ^ coxeterLen w
    from this (coxeterLen w) w le_rfl r
  intro k
  induction k with
  | zero =>
    intro w hw r
    have hnone : firstLeftDescent w = none := by
      cases h : firstLeftDescent w with
      | none => rfl
      | some i => have := firstLeftDescent_some_lt h; omega
    have h1 := (firstLeftDescent_eq_none_iff w).mp hnone
    subst h1
    rw [evalGenWord_eq_wordAct, wordAct_one, coxeterLen_one, pow_zero]
    rw [Finset.sum_eq_single r]
    · simp
    · intro c _ hcr; simp [Ne.symm hcr]
    · intro hm; exact absurd (Finset.mem_univ r) hm
  | succ k ih =>
    intro w hw r
    cases h : firstLeftDescent w with
    | none =>
      have h1 := (firstLeftDescent_eq_none_iff w).mp h
      subst h1
      rw [evalGenWord_eq_wordAct, wordAct_one, coxeterLen_one, pow_zero]
      rw [Finset.sum_eq_single r]
      · simp
      · intro c _ hcr; simp [Ne.symm hcr]
      · intro hm; exact absurd (Finset.mem_univ r) hm
    | some i =>
      have hlt := firstLeftDescent_some_lt h
      have hlen := coxeterLen_simpleRefl_mul_of_lt i w ((coxeterLen_simpleRefl_mul_lt_iff i w).mp hlt)
      rw [evalGenWord_of_some _ h]
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      have hinner : ∀ j : Fin n,
          ∑ c : Fin n, qPermGen i r j * evalGenWord (qPermGen (n := n)) (simpleRefl i * w) j c =
          qPermGen i r j * Polynomial.X ^ coxeterLen (simpleRefl i * w) := by
        intro j
        rw [← Finset.mul_sum, ih (simpleRefl i * w) (by omega) j]
      simp_rw [hinner, ← Finset.sum_mul, qPermGen_row_sum, ← hlen, pow_succ']

private lemma heckeStdChar_klLongest_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    heckeStdChar n (klLongest n) = 0 := by
  set S : Matrix (Fin n) (Fin n) (Polynomial ℤ) := qPermRep n (klLongest n)
  have heig : ∀ i : Fin (n - 1), qPermGen i * S = (Polynomial.X : Polynomial ℤ) • S := by
    intro i
    have h1 := evalGenRep_heckeLeftGen (qPermGen (n := n))
      qPermGen_quad qPermGen_comm qPermGen_braid i (klLongest n)
    rw [heckeLeftGen_klLongest] at h1
    have h2 : evalGenRep (qPermGen (n := n)) (fun _ => Polynomial.X) = (Polynomial.X : Polynomial ℤ) • S := by
      simp only [S, qPermRep, evalGenRep, Finset.smul_sum, klLongest, one_smul]
    exact h1.symm.trans h2
  have hrow_eq_step : ∀ (i : Fin (n - 1)) (j : Fin n),
      S ⟨i.val, by omega⟩ j = S ⟨i.val + 1, by omega⟩ j := by
    intro i j
    have hij := congrFun (congrFun (heig i) ⟨i.val + 1, by omega⟩) j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hij
    set a : Fin n := ⟨i.val, by omega⟩
    set b : Fin n := ⟨i.val + 1, by omega⟩
    have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a, b] at this
    have hsub : ∑ k : Fin n, qPermGen i b k * S k j =
        ∑ k ∈ ({a, b} : Finset (Fin n)), qPermGen i b k * S k j := by
      symm
      refine Finset.sum_subset (fun _ _ => Finset.mem_univ _) fun k _ hnot => ?_
      have hka : k ≠ a := fun h => hnot (by simp [h])
      have hkb : k ≠ b := fun h => hnot (by simp [h])
      have hk0 : k.val ≠ i.val := fun h0 => hka (Fin.ext h0)
      have hk1 : k.val ≠ i.val + 1 := fun h1 => hkb (Fin.ext h1)
      simp [qPermGen, b, hk0, hk1, Ne.symm hkb]
    rw [hsub, Finset.sum_pair hab] at hij
    simp only [qPermGen, a, b, and_self, ite_true, ite_false, one_mul,
      show ¬ (i.val + 1 = i.val) by omega, false_and] at hij
    have hdiff : S a j - S b j = 0 := by
      calc S a j - S b j = (S a j + (Polynomial.X - 1) * S b j) - Polynomial.X * S b j := by ring
        _ = 0 := sub_eq_zero.mpr hij
    exact sub_eq_zero.mp hdiff
  have hrow_eq : ∀ (r j : Fin n), S r j = S ⟨0, by omega⟩ j := by
    intro ⟨k, hk⟩ j
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← hrow_eq_step ⟨k, by omega⟩ j, ih (by omega)]
  have htr : Matrix.trace S = ∑ j : Fin n, S ⟨0, by omega⟩ j := by
    unfold Matrix.trace Matrix.diag
    refine Finset.sum_congr rfl fun j _ => hrow_eq j j
  have hrow_sum : ∑ j : Fin n, S ⟨0, by omega⟩ j = heckeTrivChar n (klLongest n) := by
    simp only [S, qPermRep, evalGenRep, klLongest, one_smul, Matrix.sum_apply, heckeTrivChar, one_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => evalGenWord_qPermGen_row_sum w ⟨0, by omega⟩
  unfold heckeStdChar
  rw [htr, hrow_sum, sub_self]

/-! ### Section 8: Public Export -/

theorem part7_iwahori_matsumoto_and_longest_kl :
    (∀ n : ℕ,
      (∀ i : Fin (n - 1),
        iwahoriMatsumoto (heckeBasis (simpleRefl i)) =
          fun w => (Polynomial.X - 1) * heckeBasis 1 w - heckeBasis (simpleRefl i) w) ∧
      (∀ a : Equiv.Perm (Fin n) → Polynomial ℤ,
        iwahoriMatsumoto (iwahoriMatsumoto a) = a) ∧
      (∀ a b : Equiv.Perm (Fin n) → Polynomial ℤ,
        iwahoriMatsumoto (heckeMul a b) = heckeMul (iwahoriMatsumoto a) (iwahoriMatsumoto b)) ∧
      (∀ a : Equiv.Perm (Fin n) → Polynomial ℤ,
        heckeTrivChar n (iwahoriMatsumoto a) = heckeSignChar n a ∧
        heckeSignChar n (iwahoriMatsumoto a) = heckeTrivChar n a)) ∧
    (∀ a : Equiv.Perm (Fin 4) → Polynomial ℤ,
      heckeStdChar 4 (iwahoriMatsumoto a) = charS4_211 a ∧
      charS4_22 (iwahoriMatsumoto a) = charS4_22 a) ∧
    (∀ n : ℕ,
      (∀ i : Fin (n - 1),
        heckeMul (heckeBasis (simpleRefl i)) (klLongest n) =
          fun w => Polynomial.X * klLongest n w) ∧
      (heckeMul (klLongest n) (klLongest n) =
        fun w => (∑ x : Equiv.Perm (Fin n), Polynomial.X ^ coxeterLen x) * klLongest n w) ∧
      heckeTrivChar n (klLongest n) = ∑ x : Equiv.Perm (Fin n), Polynomial.X ^ coxeterLen x ∧
      (2 ≤ n → heckeSignChar n (klLongest n) = 0 ∧ heckeStdChar n (klLongest n) = 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact ⟨im_heckeBasis_simpleRefl, im_involutive, im_heckeMul,
      fun a => ⟨heckeTrivChar_im a, heckeSignChar_im a⟩⟩
  · intro a
    exact ⟨heckeStdChar_4_im a, charS4_22_im a⟩
  · intro n
    exact ⟨heckeMul_simpleRefl_klLongest, heckeMul_klLongest_klLongest n,
      heckeTrivChar_klLongest n,
      fun hn => ⟨heckeSignChar_klLongest_eq_zero hn, heckeStdChar_klLongest_eq_zero hn⟩⟩

end OMA.S_mo_501070.Part7

end Part7Section


theorem OMA.solution : type_of% @OMA.S_mo_501070.main :=
  ⟨OMA.S_mo_501070.Part1.part1_hecke_algebra_structure,
   OMA.S_mo_501070.Part2.part2_starkey_geck_pfeiffer_trace,
   OMA.S_mo_501070.Part3.part3_all_n_hecke_lifts,
   OMA.S_mo_501070.Part4.part4_ram_q_murnaghan_nakayama,
   OMA.S_mo_501070.Part5.part5_s3_s4_character_tables,
   OMA.S_mo_501070.Part6.part6_kl_basis_characters,
   OMA.S_mo_501070.Part7.part7_iwahori_matsumoto_and_longest_kl⟩
