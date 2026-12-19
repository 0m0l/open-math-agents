import OMAStatements.S_oeis_a005777

-- Problem: A005777: Rook polynomials.
-- Credit: @agi2029

namespace OMA.P_oeis_a005777

open Matrix PowerSeries

-- === Section 1: Small values directly from the definition ===

private lemma a_0 : OMA.S_oeis_a005777.a 0 = 0 := rfl
private lemma a_1 : OMA.S_oeis_a005777.a 1 = 1 := by decide +kernel
private lemma a_2 : OMA.S_oeis_a005777.a 2 = 4 := by decide +kernel
private lemma a_3 : OMA.S_oeis_a005777.a 3 = 18 := by decide +kernel
private lemma a_4 : OMA.S_oeis_a005777.a 4 = 96 := by decide +kernel

-- === Section 2: Modular arithmetic helpers and cyclic offset bijection for N = n + 5 ===

private lemma mod_eq_sub_of_lt_two_mul {x N : ℕ} (hx : x < 2 * N) :
    x % N = if x < N then x else x - N := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have hlt : x - N < N := by omega
    rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt h), Nat.mod_eq_of_lt hlt]

private lemma add_mod_diff_eq {n : ℕ} (a b : Fin (n + 5)) :
    a + ⟨(b.val + (n + 5) - a.val) % (n + 5), Nat.mod_lt _ (by omega)⟩ = b := by
  have hsub :
      (⟨(b.val + (n + 5) - a.val) % (n + 5), Nat.mod_lt _ (by omega)⟩ : Fin (n + 5)) = b - a := by
    apply Fin.ext
    have ha := a.isLt
    change (b.val + (n + 5) - a.val) % (n + 5) = ((n + 5 - a.val) + b.val) % (n + 5)
    congr 1
    omega
  rw [hsub]
  abel

private lemma diff_add_eq {n : ℕ} (a : Fin (n + 5)) (k : ℕ) (hk : k < n + 5) :
    ((a + ⟨k, hk⟩).val + (n + 5) - a.val) % (n + 5) = k := by
  let b := a + (⟨k, hk⟩ : Fin (n + 5))
  have ha := a.isLt
  have hsub : (b - a).val = (b.val + (n + 5) - a.val) % (n + 5) := by
    rw [Fin.val_sub, Nat.add_sub_assoc ha.le, Nat.add_comm (n + 5 - a.val) b.val]
  change (b.val + (n + 5) - a.val) % (n + 5) = k
  rw [← hsub]
  have hb : b - a = (⟨k, hk⟩ : Fin (n + 5)) := by dsimp [b]; abel
  exact congrArg Fin.val hb

private lemma mod_diff_pos_of_ne {n : ℕ} {a b : Fin (n + 5)} (hab : a ≠ b) :
    0 < (b.val + (n + 5) - a.val) % (n + 5) := by
  have ha := a.isLt
  have hb := b.isLt
  have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
  rw [mod_eq_sub_of_lt_two_mul (by omega)]
  split_ifs <;> omega

private abbrev ValidS (n : ℕ) : Finset (Finset (Fin (n + 5) × Fin (n + 5))) :=
  ((OMA.S_oeis_a005777.board (n + 5)).powersetCard (n + 4)).filter
    OMA.S_oeis_a005777.IsRookPlacement

private abbrev ValidOffsets (n : ℕ) : Type :=
  { d : Fin (n + 4) → Fin 4 //
      ∀ i j : Fin (n + 4),
        (i.val + (d i).val) % (n + 5) = (j.val + (d j).val) % (n + 5) → i = j }

private def rowOf {n : ℕ} (r : Fin (n + 5)) (i : Fin (n + 4)) : Fin (n + 5) :=
  r + ⟨i.val + 1, by omega⟩

private def colOf {n : ℕ} (r : Fin (n + 5)) (d : Fin (n + 4) → Fin 4)
    (i : Fin (n + 4)) : Fin (n + 5) :=
  rowOf r i + ⟨(d i).val, by omega⟩

private def placementOf {n : ℕ} (r : Fin (n + 5)) (d : Fin (n + 4) → Fin 4) :
    Finset (Fin (n + 5) × Fin (n + 5)) :=
  Finset.univ.image fun i : Fin (n + 4) => (rowOf r i, colOf r d i)

private lemma rowOf_injective {n : ℕ} (r : Fin (n + 5)) :
    Function.Injective (rowOf r) := by
  intro i j hij
  have h := add_left_cancel hij
  have hv : i.val + 1 = j.val + 1 := congrArg Fin.val h
  exact Fin.ext (by omega)

private lemma rowOf_ne {n : ℕ} (r : Fin (n + 5)) (i : Fin (n + 4)) :
    rowOf r i ≠ r := by
  intro h
  have h0 : (⟨i.val + 1, by omega⟩ : Fin (n + 5)) = 0 := by
    apply add_left_cancel (a := r)
    simp [rowOf] at h
  have hv : i.val + 1 = 0 := congrArg Fin.val h0
  omega

private lemma colOf_eq_shift {n : ℕ} (r : Fin (n + 5)) (d : Fin (n + 4) → Fin 4)
    (i : Fin (n + 4)) :
    colOf r d i =
      (r + ⟨1, by omega⟩) +
        ⟨(i.val + (d i).val) % (n + 5), Nat.mod_lt _ (by omega)⟩ := by
  apply Fin.ext
  change ((r.val + (i.val + 1)) % (n + 5) + (d i).val) % (n + 5) =
    ((r.val + 1) % (n + 5) + (i.val + (d i).val) % (n + 5)) % (n + 5)
  rw [← Nat.add_mod (r.val + 1), Nat.add_mod ((r.val + (i.val + 1)) % (n + 5)),
    Nat.mod_mod, ← Nat.add_mod]
  congr 1
  omega

private lemma colOf_injective {n : ℕ} (r : Fin (n + 5)) (d : ValidOffsets n) :
    Function.Injective (colOf r d.1) := by
  intro i j hij
  rw [colOf_eq_shift, colOf_eq_shift] at hij
  have h := add_left_cancel hij
  exact d.2 i j (congrArg Fin.val h)

private lemma placementOf_mem_validS {n : ℕ} (r : Fin (n + 5)) (d : ValidOffsets n) :
    placementOf r d.1 ∈ ValidS n := by
  rw [ValidS, Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    rw [OMA.S_oeis_a005777.board, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    change ((colOf r d.1 i).val + (n + 5) - (rowOf r i).val) % (n + 5) < 4
    rw [colOf, diff_add_eq (rowOf r i) (d.1 i).val (by omega)]
    exact (d.1 i).isLt
  · have hinj : Function.Injective fun i : Fin (n + 4) => (rowOf r i, colOf r d.1 i) :=
      fun i j hij => rowOf_injective r (congrArg Prod.fst hij)
    rw [placementOf, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  · constructor
    · intro p hp q hq hpq
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
      have hij : i = j := rowOf_injective r hpq
      subst hij
      rfl
    · intro p hp q hq hpq
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
      have hij : i = j := colOf_injective r d hpq
      subst hij
      rfl

private def fromPair (n : ℕ) :
    Fin (n + 5) × ValidOffsets n → { S // S ∈ ValidS n } :=
  fun p => ⟨placementOf p.1 p.2.1, placementOf_mem_validS p.1 p.2⟩

private lemma fromPair_injective (n : ℕ) : Function.Injective (fromPair n) := by
  rintro ⟨r1, d1⟩ ⟨r2, d2⟩ h
  have hS : placementOf r1 d1.1 = placementOf r2 d2.1 := congrArg Subtype.val h
  have hr : r1 = r2 := by
    by_contra hne
    have hpos := mod_diff_pos_of_ne (Ne.symm hne)
    have hlt : (r1.val + (n + 5) - r2.val) % (n + 5) < n + 5 := Nat.mod_lt _ (by omega)
    let i : Fin (n + 4) := ⟨(r1.val + (n + 5) - r2.val) % (n + 5) - 1, by omega⟩
    have hrow : rowOf r2 i = r1 := by
      have hi : (⟨i.val + 1, by omega⟩ : Fin (n + 5)) =
          ⟨(r1.val + (n + 5) - r2.val) % (n + 5), hlt⟩ := by
        apply Fin.ext
        change ((r1.val + (n + 5) - r2.val) % (n + 5) - 1) + 1 =
          (r1.val + (n + 5) - r2.val) % (n + 5)
        omega
      rw [rowOf, hi, add_mod_diff_eq]
    have hmem : (r1, colOf r2 d2.1 i) ∈ placementOf r1 d1.1 := by
      rw [hS, ← hrow]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    exact rowOf_ne r1 j (congrArg Prod.fst hj)
  subst hr
  refine Prod.ext rfl ?_
  apply Subtype.ext
  funext i
  have hmem : (rowOf r1 i, colOf r1 d1.1 i) ∈ placementOf r1 d2.1 := by
    rw [← hS]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
  have hij : j = i := rowOf_injective r1 (congrArg Prod.fst hj)
  subst hij
  have hcol : colOf r1 d2.1 j = colOf r1 d1.1 j := congrArg Prod.snd hj
  have hdiff := add_left_cancel hcol
  exact Fin.ext (congrArg Fin.val hdiff).symm

private lemma fromPair_surjective (n : ℕ) : Function.Surjective (fromPair n) := by
  rintro ⟨S, hS⟩
  have hS' := hS
  rw [ValidS, Finset.mem_filter, Finset.mem_powersetCard] at hS'
  rcases hS' with ⟨⟨hsub, hcard⟩, hrook⟩
  let rows : Finset (Fin (n + 5)) := S.image Prod.fst
  have hrows_card : rows.card = n + 4 := by
    rw [Finset.card_image_of_injOn]
    · exact hcard
    · intro p hp q hq hpq
      exact hrook.1 p hp q hq hpq
  have hex_miss : ∃ r : Fin (n + 5), r ∉ rows := by
    by_contra hall
    push Not at hall
    have huniv : rows = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    have h5 : rows.card = n + 5 := by rw [huniv, Finset.card_fin]
    omega
  rcases hex_miss with ⟨r, hr_not_mem⟩
  have hrows_eq : rows = Finset.univ.erase r := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩
      intro hxr
      exact hr_not_mem (hxr ▸ hx)
    · rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin, hrows_card]
      omega
  have hex : ∀ i : Fin (n + 4), ∃ c : Fin (n + 5), (rowOf r i, c) ∈ S := by
    intro i
    have hmem : rowOf r i ∈ rows := by
      rw [hrows_eq]
      exact Finset.mem_erase.mpr ⟨rowOf_ne r i, Finset.mem_univ _⟩
    rcases Finset.mem_image.mp hmem with ⟨p, hpS, hp1⟩
    exact ⟨p.2, by rwa [← hp1]⟩
  choose c hc using hex
  have hc_lt : ∀ i : Fin (n + 4),
      ((c i).val + (n + 5) - (rowOf r i).val) % (n + 5) < 4 := by
    intro i
    have hb := hsub (hc i)
    rw [OMA.S_oeis_a005777.board, Finset.mem_filter] at hb
    exact hb.2
  let dFun : Fin (n + 4) → Fin 4 :=
    fun i => ⟨((c i).val + (n + 5) - (rowOf r i).val) % (n + 5), hc_lt i⟩
  have hcol_eq : ∀ i : Fin (n + 4), colOf r dFun i = c i := by
    intro i
    exact add_mod_diff_eq (rowOf r i) (c i)
  have hd_inj : ∀ i j : Fin (n + 4),
      (i.val + (dFun i).val) % (n + 5) = (j.val + (dFun j).val) % (n + 5) → i = j := by
    intro i j hij
    have hcij : c i = c j := by
      rw [← hcol_eq i, ← hcol_eq j, colOf_eq_shift, colOf_eq_shift]
      congr 1
      exact Fin.ext hij
    have hpq := hrook.2 (rowOf r i, c i) (hc i) (rowOf r j, c j) (hc j) hcij
    exact rowOf_injective r (congrArg Prod.fst hpq)
  refine ⟨(r, ⟨dFun, hd_inj⟩), ?_⟩
  apply Subtype.ext
  change placementOf r dFun = S
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    rw [hcol_eq i]
    exact hc i
  · have hinj : Function.Injective fun i : Fin (n + 4) => (rowOf r i, colOf r dFun i) :=
      fun i j hij => rowOf_injective r (congrArg Prod.fst hij)
    rw [placementOf, Finset.card_image_of_injective _ hinj, Finset.card_fin, hcard]

private lemma a_succ5_eq (n : ℕ) :
    OMA.S_oeis_a005777.a (n + 5) = (n + 5) * Fintype.card (ValidOffsets n) := by
  have hbij : Function.Bijective (fromPair n) :=
    ⟨fromPair_injective n, fromPair_surjective n⟩
  have hcard := Fintype.card_of_bijective hbij
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at hcard
  exact hcard.symm

-- === Section 3: Local-clash and wrap-mask characterization ===

private def mask3 (b0 b1 b2 : Bool) : Fin 8 :=
  ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0), by
    cases b0 <;> cases b1 <;> cases b2 <;> decide⟩

private def mask2 (b0 b1 : Bool) : Fin 4 :=
  ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0), by
    cases b0 <;> cases b1 <;> decide⟩

private def bit3 (s : Fin 8) (j : Fin 3) : Bool :=
  match j with
  | ⟨0, _⟩ => s.val % 2 == 1
  | ⟨1, _⟩ => (s.val / 2) % 2 == 1
  | ⟨2, _⟩ => (s.val / 4) % 2 == 1

private def bit2 (w : Fin 4) (j : Fin 2) : Bool :=
  match j with
  | ⟨0, _⟩ => w.val % 2 == 1
  | ⟨1, _⟩ => (w.val / 2) % 2 == 1

private lemma bit3_mask3 (b0 b1 b2 : Bool) :
    bit3 (mask3 b0 b1 b2) 0 = b0 ∧
    bit3 (mask3 b0 b1 b2) 1 = b1 ∧
    bit3 (mask3 b0 b1 b2) 2 = b2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

private lemma bit2_mask2 (b0 b1 : Bool) :
    bit2 (mask2 b0 b1) 0 = b0 ∧
    bit2 (mask2 b0 b1) 1 = b1 := by
  cases b0 <;> cases b1 <;> decide

private def stepAllowed (s : Fin 8) (d0 : Fin 4) : Bool :=
  match d0 with
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => !bit3 s 0
  | ⟨2, _⟩ => !bit3 s 1
  | ⟨3, _⟩ => !bit3 s 2

private def stepNext (s : Fin 8) (d0 : Fin 4) : Fin 8 :=
  mask3 (d0.val == 0) (d0.val == 1 || bit3 s 0) (d0.val == 2 || bit3 s 1)

private def okBool (w : Fin 4) (s : Fin 8) : Bool :=
  !(bit2 w 0 && bit3 s 0) && !(bit2 w 1 && bit3 s 1)

private def NoLocalClash {k : ℕ} (d : Fin k → Fin 4) : Prop :=
  ∀ i j : Fin k, i.val + (d i).val = j.val + (d j).val → i = j

private instance {k : ℕ} (d : Fin k → Fin 4) : Decidable (NoLocalClash d) := by
  unfold NoLocalClash
  infer_instance

private def hasVal {k : ℕ} (d : Fin k → Fin 4) (v : ℕ) : Bool :=
  decide (∃ i : Fin k, i.val + (d i).val = v)

private lemma hasVal_eq_true {k : ℕ} (d : Fin k → Fin 4) (v : ℕ) :
    hasVal d v = true ↔ ∃ i : Fin k, i.val + (d i).val = v :=
  decide_eq_true_iff

private lemma hasVal_eq_false {k : ℕ} (d : Fin k → Fin 4) (v : ℕ) :
    hasVal d v = false ↔ ¬ ∃ i : Fin k, i.val + (d i).val = v :=
  decide_eq_false_iff_not

private def used012 {k : ℕ} (d : Fin k → Fin 4) : Fin 8 :=
  mask3 (hasVal d 0) (hasVal d 1) (hasVal d 2)

private def wrapMask {t : ℕ} (d : Fin (t + 2) → Fin 4) : Fin 4 :=
  mask2 (hasVal d (t + 3)) (hasVal d (t + 4))

private lemma validOffsets_iff (n : ℕ) (d : Fin (n + 4) → Fin 4) :
    (∀ i j : Fin (n + 4),
        (i.val + (d i).val) % (n + 5) = (j.val + (d j).val) % (n + 5) → i = j) ↔
      NoLocalClash d ∧ okBool (wrapMask (t := n + 2) d) (used012 d) = true := by
  have hb2 := bit2_mask2 (hasVal d (n + 5)) (hasVal d (n + 6))
  have hb3 := bit3_mask3 (hasVal d 0) (hasVal d 1) (hasVal d 2)
  have hok : okBool (wrapMask (t := n + 2) d) (used012 d) = true ↔
      (¬ (hasVal d (n + 5) = true ∧ hasVal d 0 = true)) ∧
      (¬ (hasVal d (n + 6) = true ∧ hasVal d 1 = true)) := by
    simp only [okBool, wrapMask, used012, hb2.1, hb2.2, hb3.1, hb3.2,
      Bool.and_eq_true, Bool.not_eq_true']
    cases hasVal d (n + 5) <;> cases hasVal d 0 <;>
      cases hasVal d (n + 6) <;> cases hasVal d 1 <;> decide
  rw [hok]
  constructor
  · intro hinj
    refine ⟨?_, ⟨?_, ?_⟩⟩
    · intro i j hij
      exact hinj i j (congrArg (· % (n + 5)) hij)
    · rintro ⟨h5, h0⟩
      rcases (hasVal_eq_true d (n + 5)).mp h5 with ⟨i, hi⟩
      rcases (hasVal_eq_true d 0).mp h0 with ⟨j, hj⟩
      have hmod : (i.val + (d i).val) % (n + 5) = (j.val + (d j).val) % (n + 5) := by
        rw [hi, hj, Nat.mod_self, Nat.zero_mod]
      have hij := hinj i j hmod
      subst hij
      omega
    · rintro ⟨h6, h1⟩
      rcases (hasVal_eq_true d (n + 6)).mp h6 with ⟨i, hi⟩
      rcases (hasVal_eq_true d 1).mp h1 with ⟨j, hj⟩
      have hmod : (i.val + (d i).val) % (n + 5) = (j.val + (d j).val) % (n + 5) := by
        rw [hi, hj, show n + 6 = 1 + (n + 5) by omega, Nat.add_mod_right]
      have hij := hinj i j hmod
      subst hij
      omega
  · rintro ⟨hloc, hno0, hno1⟩ i j hmod
    have hi_lt : i.val + (d i).val < 2 * (n + 5) := by
      have := i.isLt; have := (d i).isLt; omega
    have hj_lt : j.val + (d j).val < 2 * (n + 5) := by
      have := j.isLt; have := (d j).isLt; omega
    have hi_le : i.val + (d i).val ≤ n + 6 := by
      have := i.isLt; have := (d i).isLt; omega
    have hj_le : j.val + (d j).val ≤ n + 6 := by
      have := j.isLt; have := (d j).isLt; omega
    rw [mod_eq_sub_of_lt_two_mul hi_lt, mod_eq_sub_of_lt_two_mul hj_lt] at hmod
    split_ifs at hmod with hi hj hj
    · exact hloc i j hmod
    · exfalso
      have hcases : j.val + (d j).val = n + 5 ∨ j.val + (d j).val = n + 6 := by omega
      rcases hcases with hj5 | hj6
      · exact hno0 ⟨(hasVal_eq_true d (n + 5)).mpr ⟨j, hj5⟩,
                    (hasVal_eq_true d 0).mpr ⟨i, by omega⟩⟩
      · exact hno1 ⟨(hasVal_eq_true d (n + 6)).mpr ⟨j, hj6⟩,
                    (hasVal_eq_true d 1).mpr ⟨i, by omega⟩⟩
    · exfalso
      have hcases : i.val + (d i).val = n + 5 ∨ i.val + (d i).val = n + 6 := by omega
      rcases hcases with hi5 | hi6
      · exact hno0 ⟨(hasVal_eq_true d (n + 5)).mpr ⟨i, hi5⟩,
                    (hasVal_eq_true d 0).mpr ⟨j, by omega⟩⟩
      · exact hno1 ⟨(hasVal_eq_true d (n + 6)).mpr ⟨i, hi6⟩,
                    (hasVal_eq_true d 1).mpr ⟨j, by omega⟩⟩
    · exact hloc i j (by omega)

-- === Section 4: Fin.cons transfer matrix and exact sliding-window induction ===

private def M_cons : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of ![
    ![1, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 1, 0, 0, 0],
    ![1, 1, 0, 0, 1, 0, 0, 0],
    ![0, 1, 0, 0, 0, 1, 0, 0],
    ![1, 0, 1, 0, 1, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 1, 0],
    ![0, 1, 1, 1, 0, 1, 1, 0],
    ![0, 0, 0, 1, 0, 0, 0, 1]
  ]

private def baseVec : Fin 4 → Fin 8 → ℤ
  | ⟨0, _⟩ => ![0, 0, 0, 1, 0, 1, 2, 0]
  | ⟨1, _⟩ => ![0, 1, 2, 0, 2, 0, 0, 0]
  | ⟨2, _⟩ => ![0, 1, 1, 0, 1, 0, 0, 0]
  | ⟨3, _⟩ => ![1, 0, 0, 0, 0, 0, 0, 0]

private def okVec : Fin 4 → Fin 8 → ℤ
  | ⟨0, _⟩ => ![1, 1, 1, 1, 1, 1, 1, 1]
  | ⟨1, _⟩ => ![1, 0, 1, 0, 1, 0, 1, 0]
  | ⟨2, _⟩ => ![1, 1, 0, 0, 1, 1, 0, 0]
  | ⟨3, _⟩ => ![1, 0, 0, 0, 1, 0, 0, 0]

private lemma M_cons_eq (ns s : Fin 8) :
    M_cons ns s =
      ∑ d0 : Fin 4, if stepAllowed s d0 && (stepNext s d0 == ns) then (1 : ℤ) else 0 := by
  fin_cases ns <;> fin_cases s <;> decide +kernel

private lemma okVec_eq (w : Fin 4) (s : Fin 8) :
    okVec w s = if okBool w s then 1 else 0 := by
  revert w s
  decide

private lemma hasVal_cons {k : ℕ} (d0 : Fin 4) (d : Fin k → Fin 4) (v : ℕ) :
    hasVal (Fin.cons d0 d) v = true ↔
      d0.val = v ∨ (0 < v ∧ hasVal d (v - 1) = true) := by
  rw [hasVal_eq_true, hasVal_eq_true, Fin.exists_fin_succ]
  simp only [Fin.val_zero, zero_add, Fin.cons_zero, Fin.val_succ, Fin.cons_succ]
  constructor
  · rintro (h | ⟨j, hj⟩)
    · exact Or.inl h
    · exact Or.inr ⟨by omega, j, by omega⟩
  · rintro (h | ⟨hv, j, hj⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, by omega⟩

private lemma hasVal_cons_bool {k : ℕ} (d0 : Fin 4) (d : Fin k → Fin 4) (v : ℕ) :
    hasVal (Fin.cons d0 d) v =
      ((d0.val == v) || (decide (0 < v) && hasVal d (v - 1))) := by
  apply Bool.eq_iff_iff.mpr
  rw [hasVal_cons]
  simp

private lemma wrapMask_cons {t : ℕ} (d0 : Fin 4) (d : Fin (t + 2) → Fin 4) :
    wrapMask (t := t + 1) (Fin.cons d0 d) = wrapMask (t := t) d := by
  have hd0 := d0.isLt
  have h1 : hasVal (Fin.cons d0 d) (t + 4) = hasVal d (t + 3) := by
    apply Bool.eq_iff_iff.mpr
    rw [hasVal_cons]
    have hne : d0.val ≠ t + 4 := by omega
    have hpos : 0 < t + 4 := by omega
    have hsub : t + 4 - 1 = t + 3 := by omega
    simp [hne, hpos, hsub]
  have h2 : hasVal (Fin.cons d0 d) (t + 5) = hasVal d (t + 4) := by
    apply Bool.eq_iff_iff.mpr
    rw [hasVal_cons]
    have hne : d0.val ≠ t + 5 := by omega
    have hpos : 0 < t + 5 := by omega
    have hsub : t + 5 - 1 = t + 4 := by omega
    simp [hne, hpos, hsub]
  simp only [wrapMask, show t + 1 + 3 = t + 4 by omega,
    show t + 1 + 4 = t + 5 by omega, h1, h2]

private lemma used012_cons {k : ℕ} (d0 : Fin 4) (d : Fin k → Fin 4) :
    used012 (Fin.cons d0 d) = stepNext (used012 d) d0 := by
  have hb3 := bit3_mask3 (hasVal d 0) (hasVal d 1) (hasVal d 2)
  have h0 : hasVal (Fin.cons d0 d) 0 = (d0.val == 0) := by
    rw [hasVal_cons_bool]; simp
  have h1 : hasVal (Fin.cons d0 d) 1 = ((d0.val == 1) || hasVal d 0) := by
    rw [hasVal_cons_bool]; simp
  have h2 : hasVal (Fin.cons d0 d) 2 = ((d0.val == 2) || hasVal d 1) := by
    rw [hasVal_cons_bool]; simp
  simp only [used012, stepNext, hb3.1, hb3.2.1, h0, h1, h2]

private lemma noLocalClash_cons {k : ℕ} (d0 : Fin 4) (d : Fin k → Fin 4) :
    NoLocalClash (Fin.cons d0 d) ↔
      NoLocalClash d ∧ stepAllowed (used012 d) d0 = true := by
  have hb3 := bit3_mask3 (hasVal d 0) (hasVal d 1) (hasVal d 2)
  have hstep : stepAllowed (used012 d) d0 = true ↔
      ∀ j : Fin k, d0.val ≠ j.val + 1 + (d j).val := by
    rcases d0 with ⟨v, hv⟩
    interval_cases v
    · simp only [stepAllowed, true_iff]
      intro j; omega
    · simp only [stepAllowed, used012, hb3.1, Bool.not_eq_true', hasVal_eq_false]
      constructor
      · intro h j hj; exact h ⟨j, by omega⟩
      · rintro h ⟨j, hj⟩; exact h j (by omega)
    · simp only [stepAllowed, used012, hb3.2.1, Bool.not_eq_true', hasVal_eq_false]
      constructor
      · intro h j hj; exact h ⟨j, by omega⟩
      · rintro h ⟨j, hj⟩; exact h j (by omega)
    · simp only [stepAllowed, used012, hb3.2.2, Bool.not_eq_true', hasVal_eq_false]
      constructor
      · intro h j hj; exact h ⟨j, by omega⟩
      · rintro h ⟨j, hj⟩; exact h j (by omega)
  rw [hstep]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hsucc := h i.succ j.succ
        (by simp only [Fin.val_succ, Fin.cons_succ]; omega)
      exact Fin.succ_injective _ hsucc
    · intro j hj
      have h0 := h 0 j.succ
        (by simp only [Fin.val_zero, zero_add, Fin.cons_zero, Fin.val_succ, Fin.cons_succ]; omega)
      exact Fin.succ_ne_zero j h0.symm
  · rintro ⟨hd, hall⟩ i j
    refine Fin.cases ?_ ?_ i
    · refine Fin.cases ?_ ?_ j
      · intro _; rfl
      · intro j' h'
        exfalso
        exact hall j'
          (by simp only [Fin.val_zero, zero_add, Fin.cons_zero, Fin.val_succ, Fin.cons_succ] at h'; omega)
    · intro i'
      refine Fin.cases ?_ ?_ j
      · intro h'
        exfalso
        exact hall i'
          (by simp only [Fin.val_zero, zero_add, Fin.cons_zero, Fin.val_succ, Fin.cons_succ] at h'; omega)
      · intro j' h'
        congr 1
        apply hd i' j'
        simp only [Fin.val_succ, Fin.cons_succ] at h'
        omega

private def stateSet (t : ℕ) (w : Fin 4) (s : Fin 8) : Finset (Fin (t + 2) → Fin 4) :=
  Finset.univ.filter fun d =>
    NoLocalClash d ∧ wrapMask d = w ∧ used012 d = s

private def countVec (t : ℕ) (w : Fin 4) (s : Fin 8) : ℤ :=
  ((stateSet t w s).card : ℤ)

private def consEquiv (k : ℕ) :
    (Fin 4 × (Fin k → Fin 4)) ≃ (Fin (k + 1) → Fin 4) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv p := Prod.ext (by simp) (by funext j; simp [Fin.tail])
  right_inv f := by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; simp [Fin.tail]

private def pairEquiv : (Fin 4 × Fin 4) ≃ (Fin 2 → Fin 4) where
  toFun p := Fin.cons p.1 (Fin.cons p.2 Fin.elim0)
  invFun f := (f 0, f 1)
  left_inv p := Prod.ext (by simp) (by simp)
  right_inv f := by
    funext i
    fin_cases i <;> simp

private def basePairOk (w : Fin 4) (s : Fin 8) (p : Fin 4 × Fin 4) : Bool :=
  (p.1.val != 1 + p.2.val) &&
    (mask2 ((p.1.val == 3) || (1 + p.2.val == 3)) (1 + p.2.val == 4) == w) &&
    (mask3 (p.1.val == 0) ((p.1.val == 1) || (p.2.val == 0))
      ((p.1.val == 2) || (p.2.val == 1)) == s)

private lemma basePair_card_eq (w : Fin 4) (s : Fin 8) :
    (((Finset.univ : Finset (Fin 4 × Fin 4)).filter fun p => basePairOk w s p = true).card : ℤ) =
      baseVec w s := by
  revert w s
  decide

private lemma mem_stateSet_zero_iff (w : Fin 4) (s : Fin 8) (p : Fin 4 × Fin 4) :
    pairEquiv p ∈ stateSet 0 w s ↔ basePairOk w s p = true := by
  have hhas : ∀ v : ℕ, hasVal (pairEquiv p) v = ((p.1.val == v) || (1 + p.2.val == v)) := by
    intro v
    apply Bool.eq_iff_iff.mpr
    rw [hasVal_eq_true]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · simp [pairEquiv] at hi; simp [hi]
      · simp [pairEquiv] at hi; simp [show 1 + p.2.val = v by omega]
    · intro h
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h1 | h2
      · exact ⟨0, by simp [pairEquiv, h1]⟩
      · exact ⟨1, by simp [pairEquiv]; omega⟩
  have hloc : NoLocalClash (pairEquiv p) ↔ p.1.val ≠ 1 + p.2.val := by
    constructor
    · intro h heq
      have h01 := h 0 1 (by simp [pairEquiv, heq])
      exact absurd h01 (by decide)
    · intro hne i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exfalso; simp [pairEquiv] at hij; exact hne hij
      · exfalso; simp [pairEquiv] at hij; exact hne hij.symm
      · rfl
  have hp1 := p.1.isLt
  have hwrap : wrapMask (t := 0) (pairEquiv p) =
      mask2 ((p.1.val == 3) || (1 + p.2.val == 3)) (1 + p.2.val == 4) := by
    simp only [wrapMask, hhas 3, hhas 4]
    have h4 : (p.1.val == 4) = false := by
      simp [show p.1.val ≠ 4 by omega]
    simp [h4]
  have hused : used012 (pairEquiv p) =
      mask3 (p.1.val == 0) ((p.1.val == 1) || (p.2.val == 0))
        ((p.1.val == 2) || (p.2.val == 1)) := by
    simp only [used012, hhas 0, hhas 1, hhas 2]
    have h0 : (1 + p.2.val == 0) = false := by simp
    have h1 : (1 + p.2.val == 1) = (p.2.val == 0) := by
      apply Bool.eq_iff_iff.mpr; simp
    have h2 : (1 + p.2.val == 2) = (p.2.val == 1) := by
      apply Bool.eq_iff_iff.mpr; simp; omega
    simp [h0, h1, h2]
  simp only [stateSet, Finset.mem_filter, Finset.mem_univ, true_and,
    hloc, hwrap, hused, basePairOk, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, and_assoc]

private lemma countVec_zero (w : Fin 4) : countVec 0 w = baseVec w := by
  funext s
  rw [← basePair_card_eq w s, countVec, stateSet]
  rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  refine (Fintype.sum_equiv pairEquiv _ _ fun p => ?_).symm
  have hiff := mem_stateSet_zero_iff w s p
  simp only [stateSet, Finset.mem_filter, Finset.mem_univ, true_and] at hiff
  exact if_congr hiff.symm rfl rfl

private lemma countVec_succ (t : ℕ) (w : Fin 4) :
    countVec (t + 1) w = M_cons.mulVec (countVec t w) := by
  funext ns
  rw [countVec, stateSet, Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [← Fintype.sum_equiv (consEquiv (t + 2))
    (fun p => if Fin.cons p.1 p.2 ∈ stateSet (t + 1) w ns then (1 : ℤ) else 0)
    (fun f => if NoLocalClash f ∧ wrapMask f = w ∧ used012 f = ns then (1 : ℤ) else 0)]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hstep :
        ∀ d : Fin (t + 2) → Fin 4,
          (∑ d0 : Fin 4, if Fin.cons d0 d ∈ stateSet (t + 1) w ns then (1 : ℤ) else 0) =
          ∑ s : Fin 8,
            (if d ∈ stateSet t w s then (1 : ℤ) else 0) *
              (∑ d0 : Fin 4, if stepAllowed s d0 && (stepNext s d0 == ns) then (1 : ℤ) else 0) := by
      intro d
      have hite :
          (∑ s : Fin 8,
              (if d ∈ stateSet t w s then (1 : ℤ) else 0) *
                (∑ d0 : Fin 4, if stepAllowed s d0 && (stepNext s d0 == ns) then (1 : ℤ) else 0)) =
          (if NoLocalClash d ∧ wrapMask d = w then (1 : ℤ) else 0) *
            (∑ d0 : Fin 4,
              if stepAllowed (used012 d) d0 && (stepNext (used012 d) d0 == ns)
              then (1 : ℤ) else 0) := by
        have hsplit : ∀ s : Fin 8,
            (if d ∈ stateSet t w s then (1 : ℤ) else 0) =
              if used012 d = s then (if NoLocalClash d ∧ wrapMask d = w then (1 : ℤ) else 0) else 0 := by
          intro s
          simp only [stateSet, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs <;> tauto
        simp only [hsplit, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [hite, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d0 _
      simp only [stateSet, Finset.mem_filter, Finset.mem_univ, true_and,
        noLocalClash_cons, wrapMask_cons, used012_cons, Bool.and_eq_true, beq_iff_eq]
      split_ifs <;> simp_all
    simp_rw [hstep]
    rw [Finset.sum_comm]
    change _ = ∑ s : Fin 8, M_cons ns s * countVec t w s
    apply Finset.sum_congr rfl
    intro s _
    rw [← Finset.sum_mul, M_cons_eq ns s, mul_comm, countVec, stateSet, Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.mem_filter,
      Finset.mem_univ, true_and]
  · intro p
    simp only [consEquiv, Equiv.coe_fn_mk, stateSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact if_congr Iff.rfl rfl rfl

private lemma countVec_eq (t : ℕ) (w : Fin 4) :
    countVec t w = (M_cons ^ t).mulVec (baseVec w) := by
  induction t with
  | zero =>
    simp [countVec_zero]
  | succ t ih =>
    rw [countVec_succ, ih, Matrix.mulVec_mulVec, ← pow_succ']

private def tmCount (n : ℕ) : ℤ :=
  ∑ w : Fin 4, dotProduct (okVec w) ((M_cons ^ (n + 2)).mulVec (baseVec w))

private lemma card_validOffsets_eq_tmCount (n : ℕ) :
    (Fintype.card (ValidOffsets n) : ℤ) = tmCount n := by
  rw [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hinner :
      ∀ d : Fin (n + 4) → Fin 4,
        (if ∀ i j : Fin (n + 4),
              (i.val + (d i).val) % (n + 5) = (j.val + (d j).val) % (n + 5) → i = j
         then (1 : ℤ) else 0) =
        ∑ w : Fin 4, ∑ s : Fin 8,
          okVec w s * (if d ∈ stateSet (n + 2) w s then (1 : ℤ) else 0) := by
    intro d
    have hinner_s : ∀ w : Fin 4,
        (∑ s : Fin 8, okVec w s * (if d ∈ stateSet (n + 2) w s then (1 : ℤ) else 0)) =
        if wrapMask (t := n + 2) d = w then
          okVec w (used012 d) * (if NoLocalClash d then (1 : ℤ) else 0)
        else 0 := by
      intro w
      by_cases hw : wrapMask (t := n + 2) d = w
      · subst hw
        have hsplit : ∀ s : Fin 8,
            okVec (wrapMask (t := n + 2) d) s *
              (if d ∈ stateSet (n + 2) (wrapMask (t := n + 2) d) s then (1 : ℤ) else 0) =
            if used012 d = s then
              okVec (wrapMask (t := n + 2) d) s * (if NoLocalClash d then (1 : ℤ) else 0)
            else 0 := by
          intro s
          simp only [stateSet, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs <;> simp_all
        simp only [hsplit, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      · simp only [hw, ite_false]
        apply Finset.sum_eq_zero
        intro s _
        have hnot : d ∉ stateSet (n + 2) w s := by
          simp only [stateSet, Finset.mem_filter, Finset.mem_univ, true_and]
          intro h; exact hw h.2.1
        simp [hnot]
    simp only [hinner_s, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [okVec_eq, validOffsets_iff]
    split_ifs <;> simp_all
  simp_rw [hinner]
  rw [Finset.sum_comm, tmCount]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_comm, ← countVec_eq (n + 2) w]
  change _ = ∑ s : Fin 8, okVec w s * countVec (n + 2) w s
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.mul_sum, countVec, stateSet, Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.mem_filter,
    Finset.mem_univ, true_and]

-- === Section 5: Sequence b, vector annihilation certificates, and 7th-order recurrence ===

private def b : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 6
  | 4 => 24
  | n + 5 => tmCount n

private lemma a_eq_mul_b (m : ℕ) :
    (OMA.S_oeis_a005777.a m : ℤ) = (m : ℤ) * b m := by
  match m with
  | 0 => simp [a_0, b]
  | 1 => simp [a_1, b]
  | 2 => simp [a_2, b]
  | 3 => simp [a_3, b]
  | 4 => simp [a_4, b]
  | n + 5 =>
    rw [a_succ5_eq, b, Nat.cast_mul, card_validOffsets_eq_tmCount]

private lemma b_5 : b 5 = 53 := by decide
private lemma b_6 : b 6 = 112 := by decide
private lemma b_7 : b 7 = 231 := by decide
private lemma b_8 : b 8 = 472 := by decide
private lemma b_9 : b 9 = 953 := by decide
private lemma b_10 : b 10 = 1908 := by decide
private lemma b_11 : b 11 = 3795 := by decide

private def certVec (w : Fin 4) : Fin 8 → ℤ :=
  (M_cons ^ 7).mulVec (baseVec w)
  - (3 : ℤ) • (M_cons ^ 6).mulVec (baseVec w)
  + (M_cons ^ 5).mulVec (baseVec w)
  + (M_cons ^ 4).mulVec (baseVec w)
  + (3 : ℤ) • (M_cons ^ 3).mulVec (baseVec w)
  - (M_cons ^ 2).mulVec (baseVec w)
  - (M_cons ^ 1).mulVec (baseVec w)
  - (M_cons ^ 0).mulVec (baseVec w)

private lemma M_cons_mulVec_certVec (w : Fin 4) :
    M_cons.mulVec (certVec w) = certVec w := by
  revert w
  decide

private lemma dotProduct_okVec_certVec (w : Fin 4) :
    dotProduct (okVec w) (certVec w) = 0 := by
  revert w
  decide

private lemma M_cons_pow_mulVec_certVec (r : ℕ) (w : Fin 4) :
    (M_cons ^ r).mulVec (certVec w) = certVec w := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, M_cons_mulVec_certVec]

private lemma b_rec (k : ℕ) :
    b (k + 12) - 3 * b (k + 11) + b (k + 10) + b (k + 9) +
      3 * b (k + 8) - b (k + 7) - b (k + 6) - b (k + 5) = 0 := by
  change tmCount (k + 7) - 3 * tmCount (k + 6) + tmCount (k + 5) + tmCount (k + 4) +
    3 * tmCount (k + 3) - tmCount (k + 2) - tmCount (k + 1) - tmCount k = 0
  simp only [tmCount, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro w _
  have hvec :
      (M_cons ^ (k + 9)).mulVec (baseVec w)
        - (3 : ℤ) • (M_cons ^ (k + 8)).mulVec (baseVec w)
        + (M_cons ^ (k + 7)).mulVec (baseVec w)
        + (M_cons ^ (k + 6)).mulVec (baseVec w)
        + (3 : ℤ) • (M_cons ^ (k + 5)).mulVec (baseVec w)
        - (M_cons ^ (k + 4)).mulVec (baseVec w)
        - (M_cons ^ (k + 3)).mulVec (baseVec w)
        - (M_cons ^ (k + 2)).mulVec (baseVec w) =
      (M_cons ^ (k + 2)).mulVec (certVec w) := by
    simp only [certVec, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, ← pow_add]
  have hdot := congrArg (dotProduct (okVec w)) hvec
  rw [M_cons_pow_mulVec_certVec, dotProduct_okVec_certVec] at hdot
  simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hdot
  simpa only [show k + 7 + 2 = k + 9 by omega, show k + 6 + 2 = k + 8 by omega,
    show k + 5 + 2 = k + 7 by omega, show k + 4 + 2 = k + 6 by omega,
    show k + 3 + 2 = k + 5 by omega, show k + 2 + 2 = k + 4 by omega,
    show k + 1 + 2 = k + 3 by omega] using hdot

-- === Section 6: PowerSeries proof via PowerSeries.derivative ===

private noncomputable def B : PowerSeries ℤ := PowerSeries.mk b
private noncomputable def uP : PowerSeries ℤ := 1 - X
private noncomputable def vP : PowerSeries ℤ := 1 - X - X ^ 2 - X ^ 3
private noncomputable def RP : PowerSeries ℤ :=
  X - X ^ 2 + X ^ 3 + 9 * X ^ 4 - 8 * X ^ 5 - 12 * X ^ 6 - 13 * X ^ 7 +
    7 * X ^ 8 + 7 * X ^ 9 + 5 * X ^ 10

private lemma B_mul_q_expand :
    B * (uP * vP ^ 2) =
      B * X ^ 0 - C 3 * (B * X ^ 1) + B * X ^ 2 + B * X ^ 3 +
        C 3 * (B * X ^ 4) - B * X ^ 5 - B * X ^ 6 - B * X ^ 7 := by
  unfold uP vP
  simp only [map_ofNat]
  ring

private lemma RP_expand :
    RP =
      1 * X ^ 1 - 1 * X ^ 2 + 1 * X ^ 3 + C 9 * (1 * X ^ 4) - C 8 * (1 * X ^ 5) -
        C 12 * (1 * X ^ 6) - C 13 * (1 * X ^ 7) + C 7 * (1 * X ^ 8) +
        C 7 * (1 * X ^ 9) + C 5 * (1 * X ^ 10) := by
  unfold RP
  simp only [map_ofNat, one_mul, pow_one]

private lemma coeff_B_mul_X_pow_of_le {j m : ℕ} (h : j ≤ m) :
    coeff m (B * X ^ j) = b (m - j) := by
  rw [coeff_mul_X_pow', if_pos h, B, coeff_mk]

private lemma coeff_one_mul_X_pow_eq_zero {j m : ℕ} (h : j < m) :
    coeff m ((1 : PowerSeries ℤ) * X ^ j) = 0 := by
  rw [coeff_mul_X_pow', if_pos (Nat.le_of_lt h), coeff_one]
  split_ifs <;> omega

private lemma coeff_RP_ge_12 (k : ℕ) : coeff (k + 12) RP = 0 := by
  rw [RP_expand]
  simp only [map_add, map_sub, coeff_C_mul,
    coeff_one_mul_X_pow_eq_zero (show 1 < k + 12 by omega),
    coeff_one_mul_X_pow_eq_zero (show 2 < k + 12 by omega),
    coeff_one_mul_X_pow_eq_zero (show 3 < k + 12 by omega),
    coeff_one_mul_X_pow_eq_zero (show 4 < k + 12 by omega),
    coeff_one_mul_X_pow_eq_zero (show 5 < k + 12 by omega),
    coeff_one_mul_X_pow_eq_zero (show 6 < k + 12 by omega),
    coeff_one_mul_X_pow_eq_zero (show 7 < k + 12 by omega),
    coeff_one_mul_X_pow_eq_zero (show 8 < k + 12 by omega),
    coeff_one_mul_X_pow_eq_zero (show 9 < k + 12 by omega),
    coeff_one_mul_X_pow_eq_zero (show 10 < k + 12 by omega)]
  ring

private lemma B_mul_q_eq_RP : B * (uP * vP ^ 2) = RP := by
  ext m
  by_cases hm : m < 12
  · rw [B_mul_q_expand, RP_expand]
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', B, coeff_mk, coeff_one]
    have hb0 : b 0 = 0 := rfl
    have hb1 : b 1 = 1 := rfl
    have hb2 : b 2 = 2 := rfl
    have hb3 : b 3 = 6 := rfl
    have hb4 : b 4 = 24 := rfl
    interval_cases m <;> norm_num [hb0, hb1, hb2, hb3, hb4, b_5, b_6, b_7, b_8, b_9, b_10, b_11]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hm)
    rw [coeff_RP_ge_12, B_mul_q_expand]
    simp only [map_add, map_sub, coeff_C_mul,
      coeff_B_mul_X_pow_of_le (show 0 ≤ k + 12 by omega),
      coeff_B_mul_X_pow_of_le (show 1 ≤ k + 12 by omega),
      coeff_B_mul_X_pow_of_le (show 2 ≤ k + 12 by omega),
      coeff_B_mul_X_pow_of_le (show 3 ≤ k + 12 by omega),
      coeff_B_mul_X_pow_of_le (show 4 ≤ k + 12 by omega),
      coeff_B_mul_X_pow_of_le (show 5 ≤ k + 12 by omega),
      coeff_B_mul_X_pow_of_le (show 6 ≤ k + 12 by omega),
      coeff_B_mul_X_pow_of_le (show 7 ≤ k + 12 by omega),
      show k + 12 - 0 = k + 12 by omega, show k + 12 - 1 = k + 11 by omega,
      show k + 12 - 2 = k + 10 by omega, show k + 12 - 3 = k + 9 by omega,
      show k + 12 - 4 = k + 8 by omega, show k + 12 - 5 = k + 7 by omega,
      show k + 12 - 6 = k + 6 by omega, show k + 12 - 7 = k + 5 by omega]
    exact b_rec k

private lemma A_eq_X_mul_deriv_B :
    PowerSeries.mk (fun m : ℕ => (OMA.S_oeis_a005777.a m : ℤ)) = X * d⁄dX ℤ B := by
  ext m
  cases m with
  | zero =>
    rw [coeff_mk, coeff_zero_X_mul, a_0]
    rfl
  | succ m =>
    rw [coeff_mk, coeff_succ_X_mul, coeff_derivative, B, coeff_mk, a_eq_mul_b]
    push_cast
    ring

private lemma deriv_mul (f g : PowerSeries ℤ) :
    d⁄dX ℤ (f * g) = f * d⁄dX ℤ g + g * d⁄dX ℤ f := by
  simp only [Derivation.leibniz, smul_eq_mul]

private lemma deriv_C_mul (c : ℤ) (f : PowerSeries ℤ) :
    d⁄dX ℤ (C c * f) = C c * d⁄dX ℤ f := by
  rw [deriv_mul, derivative_C, mul_zero, add_zero]

private lemma deriv_X_pow : ∀ k : ℕ,
    d⁄dX ℤ ((X : PowerSeries ℤ) ^ k) = (k : PowerSeries ℤ) * X ^ (k - 1)
  | 0 => by simp
  | 1 => by simp [derivative_X]
  | k + 2 => by
    rw [pow_succ, deriv_mul, deriv_X_pow (k + 1), derivative_X]
    simp only [Nat.add_sub_cancel]
    push_cast
    ring

private lemma deriv_uP : d⁄dX ℤ uP = -1 := by
  unfold uP
  rw [map_sub, derivative_one, derivative_X]
  ring

private lemma deriv_vP : d⁄dX ℤ vP = -1 - 2 * X - 3 * X ^ 2 := by
  unfold vP
  simp only [map_sub, derivative_one, derivative_X, deriv_X_pow]
  simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one]
  ring

private lemma deriv_RP :
    d⁄dX ℤ RP =
      1 - 2 * X + 3 * X ^ 2 + 36 * X ^ 3 - 40 * X ^ 4 - 72 * X ^ 5 - 91 * X ^ 6 +
        56 * X ^ 7 + 63 * X ^ 8 + 50 * X ^ 9 := by
  have hRP : RP =
      X - X ^ 2 + X ^ 3 + C 9 * X ^ 4 - C 8 * X ^ 5 - C 12 * X ^ 6 - C 13 * X ^ 7 +
        C 7 * X ^ 8 + C 7 * X ^ 9 + C 5 * X ^ 10 := by
    unfold RP
    simp only [map_ofNat]
  rw [hRP]
  simp only [map_add, map_sub, deriv_C_mul, derivative_X, deriv_X_pow]
  simp only [map_ofNat, Nat.reduceSub, Nat.cast_ofNat, pow_one]
  ring

private theorem main_proof :
    (PowerSeries.mk (fun n : ℕ => (OMA.S_oeis_a005777.a n : ℤ)) -
        (X + 4 * X ^ 2 - 15 * X ^ 3)) *
      ((1 - X) ^ 2 * (1 - X - X ^ 2 - X ^ 3) ^ 3) =
      X ^ 3 * (33 - 69 * X + 16 * X ^ 2 - 14 * X ^ 3 + 82 * X ^ 4 - 8 * X ^ 5 -
        20 * X ^ 6 - 38 * X ^ 7 + 9 * X ^ 8 + 9 * X ^ 9 + 8 * X ^ 10) := by
  have hderiv := congrArg (d⁄dX ℤ) B_mul_q_eq_RP
  have hq : d⁄dX ℤ (uP * vP ^ 2) =
      d⁄dX ℤ uP * vP ^ 2 + 2 * uP * vP * d⁄dX ℤ vP := by
    rw [sq, deriv_mul, deriv_mul]
    ring
  rw [deriv_mul, hq] at hderiv
  have hmul := congrArg (fun f => X * uP * vP * f) hderiv
  have hlhs :
      X * uP * vP * (B * (d⁄dX ℤ uP * vP ^ 2 + 2 * uP * vP * d⁄dX ℤ vP) +
        uP * vP ^ 2 * d⁄dX ℤ B) =
      (X * d⁄dX ℤ B) * (uP ^ 2 * vP ^ 3) +
        X * (B * (uP * vP ^ 2)) * (d⁄dX ℤ uP * vP + 2 * uP * d⁄dX ℤ vP) := by
    ring
  rw [hlhs, ← A_eq_X_mul_deriv_B, B_mul_q_eq_RP, deriv_uP, deriv_vP, deriv_RP] at hmul
  have hsplit :
      (PowerSeries.mk (fun n : ℕ => (OMA.S_oeis_a005777.a n : ℤ)) -
          (X + 4 * X ^ 2 - 15 * X ^ 3)) * (uP ^ 2 * vP ^ 3) =
        (PowerSeries.mk (fun n : ℕ => (OMA.S_oeis_a005777.a n : ℤ)) * (uP ^ 2 * vP ^ 3) +
          X * RP * ((-1) * vP + 2 * uP * (-1 - 2 * X - 3 * X ^ 2))) -
        X * RP * ((-1) * vP + 2 * uP * (-1 - 2 * X - 3 * X ^ 2)) -
        (X + 4 * X ^ 2 - 15 * X ^ 3) * (uP ^ 2 * vP ^ 3) := by
    ring
  change (PowerSeries.mk (fun n : ℕ => (OMA.S_oeis_a005777.a n : ℤ)) -
      (X + 4 * X ^ 2 - 15 * X ^ 3)) * (uP ^ 2 * vP ^ 3) = _
  rw [hsplit, hmul]
  unfold uP vP RP
  ring

end OMA.P_oeis_a005777

theorem OMA.solution : type_of% @OMA.S_oeis_a005777.main := by
  exact OMA.P_oeis_a005777.main_proof

