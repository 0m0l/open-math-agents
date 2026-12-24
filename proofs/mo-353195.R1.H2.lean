import OMAReductions.R_mo_353195_R1

/-
# Chain property of the Bruhat order in arbitrary Coxeter groups

We prove `OMA.R_mo_353195_R1.H2`: in any Coxeter system `(W, S)`, if `a ≤ a'` in the Bruhat order
and `ℓ(a) < ℓ(a')`, then there exists `w` with `a ≤ w ≤ a'` and `ℓ(w) = ℓ(a) + 1`.

The proof proceeds in three self-contained steps:
1. **Strong Exchange Condition**: Using the signed conjugation representation
   `Φ : W →* Equiv.Perm (W × Bool)` constructed via `CoxeterSystem.lift`, we show that whenever
   `t` is a reflection with `ℓ(w * t) < ℓ(w)` and `ω` is any word with `cs.wordProd ω = w`, `t` belongs to
   `cs.rightInvSeq ω` and therefore `w * t = cs.wordProd (ω.eraseIdx j)` for some `j < ω.length`.
2. **One-step & Global Lifting Property**: For any single Bruhat step `x → y` and simple generator
   `s_i`, either `x * s_i = y` or `ℓ(x * s_i) < ℓ(y * s_i)` (so `x * s_i → y * s_i` is a Bruhat
   step). Consequently both `minS cs i x = min{x, x * s_i}` and `maxS cs i x = max{x, x * s_i}`
   are monotone for `BruhatLE`.
3. **Chain Property**: Direct induction on `ℓ(a')` using `minS_mono` and `maxS_mono`.
-/

namespace OMA.BruhatChain

open OMA.S_mo_353195 OMA.R_mo_353195_R1 CoxeterSystem

section Coxeter

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)


private noncomputable def stepPerm (i : B) : Equiv.Perm (W × Bool) := by
  classical
  exact
    { toFun := fun p => (cs.simple i * p.1 * cs.simple i, xor (decide (p.1 = cs.simple i)) p.2)
      invFun := fun p => (cs.simple i * p.1 * cs.simple i, xor (decide (p.1 = cs.simple i)) p.2)
      left_inv := fun ⟨t, b⟩ => by
        have h1 : cs.simple i * (cs.simple i * t * cs.simple i) * cs.simple i = t := by
          have hs := cs.simple_mul_simple_self i
          calc cs.simple i * (cs.simple i * t * cs.simple i) * cs.simple i
              = (cs.simple i * cs.simple i) * t * (cs.simple i * cs.simple i) := by group
            _ = 1 * t * 1 := by rw [hs]
            _ = t := by group
        have h2 : (cs.simple i * t * cs.simple i = cs.simple i) ↔ (t = cs.simple i) := by
          constructor
          · intro h
            calc t = cs.simple i * (cs.simple i * t * cs.simple i) * cs.simple i := h1.symm
              _ = cs.simple i * cs.simple i * cs.simple i := by rw [h]
              _ = cs.simple i := by rw [cs.simple_mul_simple_self, one_mul]
          · intro h; rw [h, cs.simple_mul_simple_self, one_mul]
        ext
        · exact h1
        · dsimp only
          rw [decide_eq_decide.mpr h2]
          cases decide (t = cs.simple i) <;> cases b <;> rfl
      right_inv := fun ⟨t, b⟩ => by
        have h1 : cs.simple i * (cs.simple i * t * cs.simple i) * cs.simple i = t := by
          have hs := cs.simple_mul_simple_self i
          calc cs.simple i * (cs.simple i * t * cs.simple i) * cs.simple i
              = (cs.simple i * cs.simple i) * t * (cs.simple i * cs.simple i) := by group
            _ = 1 * t * 1 := by rw [hs]
            _ = t := by group
        have h2 : (cs.simple i * t * cs.simple i = cs.simple i) ↔ (t = cs.simple i) := by
          constructor
          · intro h
            calc t = cs.simple i * (cs.simple i * t * cs.simple i) * cs.simple i := h1.symm
              _ = cs.simple i * cs.simple i * cs.simple i := by rw [h]
              _ = cs.simple i := by rw [cs.simple_mul_simple_self, one_mul]
          · intro h; rw [h, cs.simple_mul_simple_self, one_mul]
        ext
        · exact h1
        · dsimp only
          rw [decide_eq_decide.mpr h2]
          cases decide (t = cs.simple i) <;> cases b <;> rfl }

private noncomputable def xorList (L : List W) (t : W) : Bool := by
  classical
  exact L.foldr (fun r acc => xor (decide (r = t)) acc) false

private lemma xorList_nil (t : W) : xorList ([] : List W) t = false := rfl

private lemma xorList_cons (r : W) (L : List W) (t : W) :
    xorList (r :: L) t = xor (@decide (r = t) (Classical.propDecidable _)) (xorList L t) := rfl

private lemma xorList_append (L1 L2 : List W) (t : W) :
    xorList (L1 ++ L2) t = xor (xorList L1 t) (xorList L2 t) := by
  induction L1 with
  | nil => simp [xorList]
  | cons r rest ih =>
    simp only [List.cons_append, xorList_cons, ih]
    cases (@decide (r = t) (Classical.propDecidable _)) <;> cases xorList rest t <;>
      cases xorList L2 t <;> rfl

private lemma xorList_self_append (L : List W) (t : W) :
    xorList (L ++ L) t = false := by
  rw [xorList_append]
  cases xorList L t <;> rfl

private lemma xorList_reverse (L : List W) (t : W) :
    xorList L.reverse t = xorList L t := by
  induction L with
  | nil => rfl
  | cons r rest ih =>
    rw [List.reverse_cons, xorList_append, ih, xorList_cons]
    simp only [xorList_cons, xorList_nil]
    cases (@decide (r = t) (Classical.propDecidable _)) <;> cases xorList rest t <;> rfl

private lemma mem_of_xorList_eq_true {L : List W} {t : W} (h : xorList L t = true) : t ∈ L := by
  classical
  induction L with
  | nil => simp [xorList] at h
  | cons r rest ih =>
    rw [xorList_cons] at h
    by_cases hrt : r = t
    · subst hrt; exact List.mem_cons_self ..
    · have hd : @decide (r = t) (Classical.propDecidable _) = false :=
        @decide_eq_false (r = t) (Classical.propDecidable _) hrt
      rw [hd, Bool.false_xor] at h
      exact List.mem_cons_of_mem r (ih h)

private lemma rightInvSeq_cons (i : B) (ω : List B) :
    cs.rightInvSeq (i :: ω) = ((cs.wordProd ω)⁻¹ * cs.simple i * cs.wordProd ω) :: cs.rightInvSeq ω := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    cases j with
    | zero =>
      rw [cs.getElem_rightInvSeq (i :: ω) 0 (by simp)]
      simp
    | succ j =>
      rw [cs.getElem_rightInvSeq (i :: ω) (j + 1) (by simpa using hj1)]
      simp only [List.getElem_cons_succ, List.drop_succ_cons]
      rw [cs.getElem_rightInvSeq ω j (by simpa using hj1)]
      simp

private lemma wordPerm_apply (ω : List B) (t : W) (b : Bool) :
    ((ω.map (stepPerm cs)).prod) (t, b) =
      (cs.wordProd ω * t * (cs.wordProd ω)⁻¹, xor (xorList (cs.rightInvSeq ω) t) b) := by
  induction ω with
  | nil =>
    simp [xorList]
  | cons i rest ih =>
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih]
    dsimp only [stepPerm, Equiv.coe_fn_mk]
    rw [cs.wordProd_cons, rightInvSeq_cons, xorList_cons]
    have h1 : cs.simple i * (cs.wordProd rest * t * (cs.wordProd rest)⁻¹) * cs.simple i =
        (cs.simple i * cs.wordProd rest) * t * (cs.simple i * cs.wordProd rest)⁻¹ := by
      simp [mul_assoc, cs.inv_simple]
    have hiff : (cs.wordProd rest * t * (cs.wordProd rest)⁻¹ = cs.simple i) ↔ ((cs.wordProd rest)⁻¹ * cs.simple i * cs.wordProd rest = t) := by
      constructor
      · intro h
        calc (cs.wordProd rest)⁻¹ * cs.simple i * cs.wordProd rest
            = (cs.wordProd rest)⁻¹ * (cs.wordProd rest * t * (cs.wordProd rest)⁻¹) * cs.wordProd rest := by rw [h]
          _ = t := by group
      · intro h
        calc cs.wordProd rest * t * (cs.wordProd rest)⁻¹
            = cs.wordProd rest * ((cs.wordProd rest)⁻¹ * cs.simple i * cs.wordProd rest) * (cs.wordProd rest)⁻¹ := by rw [h]
          _ = cs.simple i := by group
    ext
    · exact h1
    · dsimp only
      have hd : @decide (cs.wordProd rest * t * (cs.wordProd rest)⁻¹ = cs.simple i) (Classical.propDecidable _) =
          @decide ((cs.wordProd rest)⁻¹ * cs.simple i * cs.wordProd rest = t) (Classical.propDecidable _) :=
        decide_eq_decide.mpr hiff
      rw [hd]
      cases (@decide ((cs.wordProd rest)⁻¹ * cs.simple i * cs.wordProd rest = t) (Classical.propDecidable _)) <;>
        cases xorList (cs.rightInvSeq rest) t <;> cases b <;> rfl

private lemma alternatingWord_two_mul_prod (i j : B) (m : ℕ) :
    ((alternatingWord i j (2 * m)).map (stepPerm cs)).prod =
      (stepPerm cs i * stepPerm cs j) ^ m := by
  induction m with
  | zero => simp [alternatingWord]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
      alternatingWord_succ', alternatingWord_succ']
    have he1 : ¬ Even (2 * m + 1) := by
      rw [Nat.not_even_iff_odd]; exact ⟨m, by omega⟩
    have he2 : Even (2 * m) := ⟨m, by omega⟩
    simp only [he1, he2, ↓reduceIte, List.map_cons, List.prod_cons, ih, pow_succ', mul_assoc]

private lemma alternatingWord_wordProd_even (i j : B) (m : ℕ) :
    cs.wordProd (alternatingWord i j (2 * m)) = (cs.simple i * cs.simple j) ^ m := by
  induction m with
  | zero => simp [alternatingWord]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
      alternatingWord_succ', alternatingWord_succ']
    have he1 : ¬ Even (2 * m + 1) := by
      rw [Nat.not_even_iff_odd]; exact ⟨m, by omega⟩
    have he2 : Even (2 * m) := ⟨m, by omega⟩
    simp only [he1, he2, ↓reduceIte, cs.wordProd_cons, ih, pow_succ', mul_assoc]

private lemma alternatingWord_wordProd_odd (i j : B) (k : ℕ) :
    cs.wordProd (alternatingWord i j (2 * k + 1)) = (cs.simple j * cs.simple i) ^ k * cs.simple j := by
  rw [alternatingWord_succ, cs.wordProd_concat, alternatingWord_wordProd_even]

private lemma stepPerm_isLiftable : M.IsLiftable (stepPerm cs) := by
  intro i j
  set m := M i j
  rw [← alternatingWord_two_mul_prod cs i j m]
  ext ⟨t, b⟩
  · rw [wordPerm_apply]
    simp only [Equiv.Perm.one_apply, alternatingWord_wordProd_even]
    have hpow : (cs.simple i * cs.simple j) ^ m = 1 := cs.simple_mul_simple_pow i j
    rw [hpow, one_mul, inv_one, mul_one]
  · rw [wordPerm_apply]
    simp only [Equiv.Perm.one_apply]
    have hxor : xorList (cs.rightInvSeq (alternatingWord i j (2 * m))) t = false := by
      set ω := alternatingWord i j (2 * m)
      have hrev_eq : ω.reverse = alternatingWord j i (2 * m) := by
        apply List.ext_getElem
        · simp [ω]
        · intro k hk1 hk2
          rw [List.getElem_reverse]
          have hlen : ω.length = 2 * m := length_alternatingWord i j (2 * m)
          have hk2m : k < 2 * m := by simpa [ω] using hk2
          have hidx : ω.length - 1 - k < 2 * m := by omega
          rw [getElem_alternatingWord i j (2 * m) (ω.length - 1 - k) hidx,
            getElem_alternatingWord j i (2 * m) k hk2m]
          have hpar : Even (2 * m + (ω.length - 1 - k)) ↔ ¬ Even (2 * m + k) := by
            rw [hlen]
            have : (2 * m + (2 * m - 1 - k)) + (2 * m + k) = 6 * m - 1 := by omega
            have hmpos : 0 < m := by omega
            constructor
            · rintro ⟨a, ha⟩ ⟨b, hb⟩; omega
            · intro hne
              rw [Nat.not_even_iff_odd] at hne
              rcases hne with ⟨b, hb⟩
              exact ⟨3 * m - 1 - b, by omega⟩
          by_cases he : Even (2 * m + k)
          · simp [he, hpar.not_left.mpr he]
          · simp [he, hpar.mpr he]
      have hris : cs.rightInvSeq ω = (cs.leftInvSeq (alternatingWord j i (2 * m))).reverse := by
        rw [← hrev_eq]
        have := cs.leftInvSeq_reverse ω
        simpa using congrArg List.reverse this.symm
      rw [hris, xorList_reverse]
      set L := cs.leftInvSeq (alternatingWord j i (2 * m))
      have hLlen : L.length = 2 * m := by simp [L]
      have hLsplit : L = L.take m ++ L.take m := by
        apply List.ext_getElem
        · simp [hLlen]; omega
        · intro k hk1 hk2
          by_cases hkm : k < m
          · rw [List.getElem_append_left (by simp [hLlen]; omega), List.getElem_take]
          · have hkm' : k - m < m := by simp [hLlen] at hk1; omega
            rw [List.getElem_append_right (by simp [hLlen]; omega), List.getElem_take]
            have hidx : k - (L.take m).length = k - m := by simp [hLlen]; omega
            simp only [hidx]
            have h1 := cs.getElem_leftInvSeq_alternatingWord j i m k (by omega)
            have h2 := cs.getElem_leftInvSeq_alternatingWord j i m (k - m) (by omega)
            rw [h1, h2, alternatingWord_wordProd_odd, alternatingWord_wordProd_odd]
            have hk_eq : k = (k - m) + m := by omega
            have hpow_ji : (cs.simple j * cs.simple i) ^ m = 1 := by
              rw [show m = M j i from M.symmetric i j]
              exact cs.simple_mul_simple_pow j i
            nth_rw 1 [hk_eq]
            rw [pow_add, hpow_ji, mul_one]
      rw [hLsplit, xorList_self_append]
    rw [hxor, Bool.false_xor]

private noncomputable def signedAction : W →* Equiv.Perm (W × Bool) :=
  cs.lift ⟨stepPerm cs, stepPerm_isLiftable cs⟩

private lemma signedAction_wordProd (ω : List B) :
    signedAction cs (cs.wordProd ω) = (ω.map (stepPerm cs)).prod := by
  induction ω with
  | nil => simp [signedAction]
  | cons i rest ih =>
    rw [cs.wordProd_cons, map_mul, ih, List.map_cons, List.prod_cons]
    congr 1
    exact cs.lift_apply_simple (stepPerm_isLiftable cs) i

private lemma signedAction_apply (w t : W) (b : Bool) :
    signedAction cs w (t, b) = (w * t * w⁻¹, xor (signedAction cs w (t, false)).2 b) := by
  rcases cs.exists_isReduced w with ⟨ω, -, rfl⟩
  rw [signedAction_wordProd, wordPerm_apply, wordPerm_apply, Bool.xor_false]

private lemma signedAction_refl_flip {t : W} (ht : cs.IsReflection t) :
    (signedAction cs t (t, false)).2 = true := by
  rcases ht with ⟨u, i, rfl⟩
  have h1 : signedAction cs u⁻¹ (u * cs.simple i * u⁻¹, false) =
      (cs.simple i, (signedAction cs u⁻¹ (u * cs.simple i * u⁻¹, false)).2) := by
    rw [signedAction_apply]
    ext
    · group
    · simp
  set b0 := (signedAction cs u⁻¹ (u * cs.simple i * u⁻¹, false)).2 with hb0_def
  have hcancel : (signedAction cs u (cs.simple i, b0)).2 = false := by
    have : signedAction cs u (signedAction cs u⁻¹ (u * cs.simple i * u⁻¹, false)) =
        (u * cs.simple i * u⁻¹, false) := by
      rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
    rw [h1] at this
    exact congrArg Prod.snd this
  have hstep : signedAction cs (cs.simple i) (cs.simple i, b0) = (cs.simple i, !b0) := by
    have hsi : signedAction cs (cs.simple i) = stepPerm cs i :=
      cs.lift_apply_simple (stepPerm_isLiftable cs) i
    rw [hsi]
    dsimp only [stepPerm, Equiv.coe_fn_mk]
    ext
    · rw [cs.simple_mul_simple_self, one_mul]
    · simp
  have htot : signedAction cs (u * cs.simple i * u⁻¹) (u * cs.simple i * u⁻¹, false) =
      signedAction cs u (cs.simple i, !b0) := by
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h1, hstep]
  rw [htot, signedAction_apply]
  rw [signedAction_apply] at hcancel
  dsimp only at hcancel ⊢
  revert hcancel; cases (signedAction cs u (cs.simple i, false)).2 <;> cases b0 <;> decide

private lemma strong_exchange {w t : W} (ht : cs.IsReflection t) (hlt : cs.length (w * t) < cs.length w)
    (ω : List B) (hω : w = cs.wordProd ω) :
    ∃ j < ω.length, w * t = cs.wordProd (ω.eraseIdx j) := by
  have hflip_wt : (signedAction cs (w * t) (t, false)).2 =
      !(signedAction cs w (t, false)).2 := by
    rw [map_mul, Equiv.Perm.mul_apply]
    have htt : signedAction cs t (t, false) = (t, true) := by
      rw [signedAction_apply, signedAction_refl_flip cs ht]
      ext
      · rw [ht.inv, ht.mul_self, one_mul]
      · rfl
    rw [htt, signedAction_apply]
    simp
  have hmem : t ∈ cs.rightInvSeq ω := by
    by_contra hnot
    have hxor_false : xorList (cs.rightInvSeq ω) t = false := by
      cases hval : xorList (cs.rightInvSeq ω) t
      · rfl
      · exact absurd (mem_of_xorList_eq_true hval) hnot
    have hfw : (signedAction cs w (t, false)).2 = false := by
      rw [hω, signedAction_wordProd, wordPerm_apply, hxor_false, Bool.xor_false]
    have hfwt : (signedAction cs (w * t) (t, false)).2 = true := by
      rw [hflip_wt, hfw]; rfl
    rcases cs.exists_isReduced (w * t) with ⟨η, hηred, hηeq⟩
    have hxor_eta : xorList (cs.rightInvSeq η) t = true := by
      rw [hηeq, signedAction_wordProd, wordPerm_apply, Bool.xor_false] at hfwt
      exact hfwt
    have ht_in_eta : t ∈ cs.rightInvSeq η := mem_of_xorList_eq_true hxor_eta
    have hinv := cs.isRightInversion_of_mem_rightInvSeq hηred ht_in_eta
    rw [← hηeq] at hinv
    have hlt2 : cs.length (w * t * t) < cs.length (w * t) := hinv.2
    rw [mul_assoc, ht.mul_self, mul_one] at hlt2
    omega
  rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, hget⟩
  have hjlen : j < ω.length := by simpa using hj
  refine ⟨j, hjlen, ?_⟩
  rw [hω, ← hget]
  have hd : (cs.rightInvSeq ω).getD j 1 = (cs.rightInvSeq ω)[j]'hj := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rw [← hd]
  exact cs.wordProd_mul_getD_rightInvSeq ω j

/- ### Part 2: One-step and global Lifting Property via `minS` / `maxS` -/

private lemma bruhat_step {x y t : W} (ht : cs.IsReflection t)
    (heq : y = x * t) (hlt : cs.length x < cs.length y) : BruhatLE cs x y :=
  Relation.ReflTransGen.single ⟨t, ht, heq, hlt⟩

private lemma one_step_lifting {x y : W} (i : B)
    (hstep : ∃ t : W, cs.IsReflection t ∧ y = x * t ∧ cs.length x < cs.length y) :
    x * cs.simple i = y ∨ cs.length (x * cs.simple i) < cs.length (y * cs.simple i) := by
  rcases hstep with ⟨t, ht, rfl, hlt⟩
  by_cases hlt' : cs.length (x * cs.simple i) < cs.length (x * t * cs.simple i)
  · exact Or.inr hlt'
  · left
    have h1 := cs.length_mul_simple x i
    have h2 := cs.length_mul_simple (x * t) i
    have hpar : cs.length (x * t) % 2 ≠ cs.length x % 2 := by
      rw [cs.length_mul_mod_two]
      rcases ht.odd_length with ⟨k, hk⟩
      omega
    have hlen_y : cs.length (x * t) = cs.length x + 1 := by omega
    have hlen_xs : cs.length (x * cs.simple i) = cs.length x + 1 := by omega
    have hlen_ys : cs.length (x * t * cs.simple i) = cs.length x := by omega
    rcases cs.exists_isReduced (x * t * cs.simple i) with ⟨ω', hω'red, hω'eq⟩
    have hω_eq : x * t = cs.wordProd (ω'.concat i) := by
      rw [cs.wordProd_concat, ← hω'eq, mul_assoc, cs.simple_mul_simple_self, mul_one]
    have hlt_inv : cs.length (x * t * t) < cs.length (x * t) := by
      rw [mul_assoc, ht.mul_self, mul_one]; exact hlt
    obtain ⟨j, hj, herase⟩ := strong_exchange cs ht hlt_inv (ω'.concat i) hω_eq
    rw [mul_assoc, ht.mul_self, mul_one] at herase
    have hlen_concat : (ω'.concat i).length = ω'.length + 1 := by simp
    by_cases hjlast : j = ω'.length
    · subst hjlast
      have her : (ω'.concat i).eraseIdx ω'.length = ω' := by
        rw [List.concat_eq_append, List.eraseIdx_append_of_length_le (le_refl _)]
        simp
      rw [her, ← hω'eq] at herase
      calc x * cs.simple i = x * t * cs.simple i * cs.simple i := congrArg (· * cs.simple i) herase
        _ = x * t := by rw [mul_assoc, cs.simple_mul_simple_self, mul_one]
    · have hjlt : j < ω'.length := by omega
      have her : (ω'.concat i).eraseIdx j = (ω'.eraseIdx j).concat i := by
        rw [List.concat_eq_append, List.concat_eq_append,
          List.eraseIdx_append_of_lt_length hjlt]
      rw [her, cs.wordProd_concat] at herase
      have hxs : x * cs.simple i = cs.wordProd (ω'.eraseIdx j) := by
        rw [herase, mul_assoc, cs.simple_mul_simple_self, mul_one]
      have hlen_xs_le : cs.length (x * cs.simple i) ≤ (ω'.eraseIdx j).length := by
        rw [hxs]; exact cs.length_wordProd_le _
      have hlen_er : (ω'.eraseIdx j).length + 1 = ω'.length :=
        List.length_eraseIdx_add_one hjlt
      have hω'len : ω'.length = cs.length x := by
        rw [← hω'red.eq, ← hω'eq, hlen_ys]
      omega

private noncomputable def minS (i : B) (x : W) : W :=
  if cs.length (x * cs.simple i) < cs.length x then x * cs.simple i else x

private noncomputable def maxS (i : B) (x : W) : W :=
  if cs.length (x * cs.simple i) < cs.length x then x else x * cs.simple i

private lemma minS_mono (i : B) {u w : W} (h : BruhatLE cs u w) :
    BruhatLE cs (minS cs i u) (minS cs i w) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail x y _ hstep ih =>
    refine Relation.ReflTransGen.trans ih ?_
    rcases one_step_lifting cs i hstep with heq | hlt_s
    · have hlt_x : cs.length x < cs.length (x * cs.simple i) := by
        rcases hstep with ⟨t, -, rfl, hlt⟩; rwa [heq]
      have hlt_y : cs.length (y * cs.simple i) < cs.length y := by
        rw [← heq, mul_assoc, cs.simple_mul_simple_self, mul_one]; exact hlt_x
      have hm1 : minS cs i x = x := if_neg (by omega)
      have hm2 : minS cs i y = x := by
        unfold minS
        rw [if_pos hlt_y, ← heq, mul_assoc, cs.simple_mul_simple_self, mul_one]
      rw [hm1, hm2]
    · rcases hstep with ⟨t, ht, rfl, hlt⟩
      have hts : cs.IsReflection (cs.simple i * t * cs.simple i) := by
        have := ht.conj (cs.simple i); rwa [cs.inv_simple] at this
      have hconj_eq : x * t * cs.simple i = x * cs.simple i * (cs.simple i * t * cs.simple i) := by
        calc x * t * cs.simple i
            = x * (cs.simple i * cs.simple i) * t * cs.simple i := by
              rw [cs.simple_mul_simple_self, mul_one]
          _ = x * cs.simple i * (cs.simple i * t * cs.simple i) := by group
      have hstep_s : BruhatLE cs (x * cs.simple i) (x * t * cs.simple i) :=
        bruhat_step cs hts hconj_eq hlt_s
      have hstep_orig : BruhatLE cs x (x * t) := bruhat_step cs ht rfl hlt
      unfold minS
      split_ifs with hx hy hy'
      · exact hstep_s
      · have hxs_x : BruhatLE cs (x * cs.simple i) x :=
          bruhat_step cs (cs.isReflection_simple i)
            (by rw [mul_assoc, cs.simple_mul_simple_self, mul_one]) hx
        exact Relation.ReflTransGen.trans hxs_x hstep_orig
      · have hx_xs : cs.length x < cs.length (x * cs.simple i) := by
          have := cs.length_mul_simple x i; omega
        have hstep_xs : BruhatLE cs x (x * cs.simple i) :=
          bruhat_step cs (cs.isReflection_simple i) rfl hx_xs
        exact Relation.ReflTransGen.trans hstep_xs hstep_s
      · exact hstep_orig

private lemma maxS_mono (i : B) {u w : W} (h : BruhatLE cs u w) :
    BruhatLE cs (maxS cs i u) (maxS cs i w) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail x y _ hstep ih =>
    refine Relation.ReflTransGen.trans ih ?_
    rcases one_step_lifting cs i hstep with heq | hlt_s
    · have hlt_x : cs.length x < cs.length (x * cs.simple i) := by
        rcases hstep with ⟨t, -, rfl, hlt⟩; rwa [heq]
      have hlt_y : cs.length (y * cs.simple i) < cs.length y := by
        rw [← heq, mul_assoc, cs.simple_mul_simple_self, mul_one]; exact hlt_x
      have hm1 : maxS cs i x = y := by unfold maxS; rw [if_neg (by omega), heq]
      have hm2 : maxS cs i y = y := if_pos hlt_y
      rw [hm1, hm2]
    · rcases hstep with ⟨t, ht, rfl, hlt⟩
      have hts : cs.IsReflection (cs.simple i * t * cs.simple i) := by
        have := ht.conj (cs.simple i); rwa [cs.inv_simple] at this
      have hconj_eq : x * t * cs.simple i = x * cs.simple i * (cs.simple i * t * cs.simple i) := by
        calc x * t * cs.simple i
            = x * (cs.simple i * cs.simple i) * t * cs.simple i := by
              rw [cs.simple_mul_simple_self, mul_one]
          _ = x * cs.simple i * (cs.simple i * t * cs.simple i) := by group
      have hstep_s : BruhatLE cs (x * cs.simple i) (x * t * cs.simple i) :=
        bruhat_step cs hts hconj_eq hlt_s
      have hstep_orig : BruhatLE cs x (x * t) := bruhat_step cs ht rfl hlt
      unfold maxS
      split_ifs with hx hy hy'
      · exact hstep_orig
      · have hy_ys : cs.length (x * t) < cs.length (x * t * cs.simple i) := by
          have := cs.length_mul_simple (x * t) i; omega
        exact Relation.ReflTransGen.trans hstep_orig
          (bruhat_step cs (cs.isReflection_simple i) rfl hy_ys)
      · have hys_y : BruhatLE cs (x * t * cs.simple i) (x * t) :=
          bruhat_step cs (cs.isReflection_simple i)
            (by rw [mul_assoc, cs.simple_mul_simple_self, mul_one]) hy'
        exact Relation.ReflTransGen.trans hstep_s hys_y
      · exact hstep_s

/- ### Part 3: Chain property of the Bruhat order -/

theorem bruhat_chain_property : ∀ (n : ℕ) (a a' : W), cs.length a' = n →
    BruhatLE cs a a' → cs.length a < cs.length a' →
    ∃ w : W, BruhatLE cs a w ∧ BruhatLE cs w a' ∧ cs.length w = cs.length a + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a a' ha' hle hlt
    have ha'ne : a' ≠ 1 := by
      intro h1; subst h1; simp at hlt
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one ha'ne
    have hdesc_a' : cs.length (a' * cs.simple i) < cs.length a' := hi
    have hlen_a's : cs.length (a' * cs.simple i) + 1 = cs.length a' := (cs.isRightDescent_iff).mp hi
    by_cases ha_desc : cs.length (a * cs.simple i) < cs.length a
    · have hlen_as : cs.length (a * cs.simple i) + 1 = cs.length a := (cs.isRightDescent_iff).mp ha_desc
      have hle_s : BruhatLE cs (a * cs.simple i) (a' * cs.simple i) := by
        have hm := minS_mono cs i hle
        unfold minS at hm
        rwa [if_pos ha_desc, if_pos hdesc_a'] at hm
      obtain ⟨w', haw', hw'a', hlen_w'⟩ :=
        ih (cs.length (a' * cs.simple i)) (by omega) (a * cs.simple i) (a' * cs.simple i) rfl hle_s (by omega)
      by_cases hw'_desc : cs.length (w' * cs.simple i) < cs.length w'
      · have ha_le_w' : BruhatLE cs a w' := by
          have hm := maxS_mono cs i haw'
          have hnot_as : ¬ cs.length (a * cs.simple i * cs.simple i) < cs.length (a * cs.simple i) := by
            rw [mul_assoc, cs.simple_mul_simple_self, mul_one]; omega
          unfold maxS at hm
          rw [if_neg hnot_as, if_pos hw'_desc, mul_assoc, cs.simple_mul_simple_self, mul_one] at hm
          exact hm
        have ha_eq_w' : a = w' := eq_of_le_of_length_eq cs ha_le_w' (by omega)
        subst ha_eq_w'
        have hlt_next : cs.length a < cs.length (a' * cs.simple i) := by
          have hle_len := len_mono cs hw'a'
          by_contra hnot
          have heq_len : cs.length a = cs.length (a' * cs.simple i) := by omega
          have heq : a = a' * cs.simple i := eq_of_le_of_length_eq cs hw'a' heq_len
          rw [heq, mul_assoc, cs.simple_mul_simple_self, mul_one] at ha_desc
          omega
        obtain ⟨w, haw, hwa's, hlen_w⟩ :=
          ih (cs.length (a' * cs.simple i)) (by omega) a (a' * cs.simple i) rfl hw'a' hlt_next
        have ha's_le : BruhatLE cs (a' * cs.simple i) a' :=
          bruhat_step cs (cs.isReflection_simple i)
            (by rw [mul_assoc, cs.simple_mul_simple_self, mul_one]) hdesc_a'
        exact ⟨w, haw, Relation.ReflTransGen.trans hwa's ha's_le, hlen_w⟩
      · have hlen_w's : cs.length (w' * cs.simple i) = cs.length w' + 1 := (cs.not_isRightDescent_iff).mp hw'_desc
        have ha_le_w's : BruhatLE cs a (w' * cs.simple i) := by
          have hm := maxS_mono cs i haw'
          have hnot_as : ¬ cs.length (a * cs.simple i * cs.simple i) < cs.length (a * cs.simple i) := by
            rw [mul_assoc, cs.simple_mul_simple_self, mul_one]; omega
          unfold maxS at hm
          rw [if_neg hnot_as, if_neg hw'_desc, mul_assoc, cs.simple_mul_simple_self, mul_one] at hm
          exact hm
        have hw's_le_a' : BruhatLE cs (w' * cs.simple i) a' := by
          have hm := maxS_mono cs i hw'a'
          have hnot_a's : ¬ cs.length (a' * cs.simple i * cs.simple i) < cs.length (a' * cs.simple i) := by
            rw [mul_assoc, cs.simple_mul_simple_self, mul_one]; omega
          unfold maxS at hm
          rw [if_neg hw'_desc, if_neg hnot_a's, mul_assoc, cs.simple_mul_simple_self, mul_one] at hm
          exact hm
        exact ⟨w' * cs.simple i, ha_le_w's, hw's_le_a', by omega⟩
    · have hlen_as : cs.length (a * cs.simple i) = cs.length a + 1 := (cs.not_isRightDescent_iff).mp ha_desc
      have has_le_a' : BruhatLE cs (a * cs.simple i) a' := by
        have hm := maxS_mono cs i hle
        unfold maxS at hm
        rwa [if_neg ha_desc, if_pos hdesc_a'] at hm
      have ha_le_as : BruhatLE cs a (a * cs.simple i) :=
        bruhat_step cs (cs.isReflection_simple i) rfl (by omega)
      exact ⟨a * cs.simple i, ha_le_as, has_le_a', hlen_as⟩

end Coxeter

end OMA.BruhatChain

theorem OMA.solution : OMA.R_mo_353195_R1.H2 := by
  intro B M W _ cs a a' hle hlt
  exact OMA.BruhatChain.bruhat_chain_property cs (cs.length a') a a' rfl hle hlt
