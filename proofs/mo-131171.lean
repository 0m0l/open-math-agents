import OMAStatements.S_mo_131171

open OMA.S_mo_131171

namespace OMA.P_mo_131171

/- The strong exchange and subword arguments are adapted from the merged
   Left to Solve proof of MO 310619. -/

section StrongExchange

variable {S W : Type} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)

private noncomputable def permSimple (i : S) : Equiv.Perm (W × ZMod 2) := by
  classical
  exact
    { toFun := fun p => (cs.simple i * p.1 * cs.simple i, p.2 + if p.1 = cs.simple i then 1 else 0)
      invFun := fun p => (cs.simple i * p.1 * cs.simple i, p.2 + if p.1 = cs.simple i then 1 else 0)
      left_inv := fun ⟨t, e⟩ => by
        have h1 : cs.simple i * (cs.simple i * t * cs.simple i) * cs.simple i = t := by
          simp [mul_assoc]
        have h2 : (cs.simple i * t * cs.simple i = cs.simple i) ↔ t = cs.simple i := by
          constructor
          · intro h
            calc t = cs.simple i * (cs.simple i * t * cs.simple i) * cs.simple i := h1.symm
              _ = cs.simple i * cs.simple i * cs.simple i := by rw [h]
              _ = cs.simple i := by simp
          · rintro rfl
            simp
        ext
        · exact h1
        · simp only [h2, add_assoc]
          split_ifs <;> simp [CharTwo.add_self_eq_zero]
      right_inv := fun ⟨t, e⟩ => by
        have h1 : cs.simple i * (cs.simple i * t * cs.simple i) * cs.simple i = t := by
          simp [mul_assoc]
        have h2 : (cs.simple i * t * cs.simple i = cs.simple i) ↔ t = cs.simple i := by
          constructor
          · intro h
            calc t = cs.simple i * (cs.simple i * t * cs.simple i) * cs.simple i := h1.symm
              _ = cs.simple i * cs.simple i * cs.simple i := by rw [h]
              _ = cs.simple i := by simp
          · rintro rfl
            simp
        ext
        · exact h1
        · simp only [h2, add_assoc]
          split_ifs <;> simp [CharTwo.add_self_eq_zero] }

private noncomputable def permWord : List S → Equiv.Perm (W × ZMod 2)
  | [] => 1
  | i :: ω => permSimple cs i * permWord ω

private lemma permWord_apply [DecidableEq W] (ω : List S) (t : W) (e : ZMod 2) :
    permWord cs ω (t, e) =
      (cs.wordProd ω * t * (cs.wordProd ω)⁻¹, e + ((cs.rightInvSeq ω).count t : ZMod 2)) := by
  induction ω generalizing t e with
  | nil =>
    simp [permWord, CoxeterSystem.wordProd_nil, CoxeterSystem.rightInvSeq_nil]
  | cons i ω ih =>
    simp only [permWord, Equiv.Perm.coe_mul, Function.comp_apply, ih, permSimple,
      Equiv.coe_fn_mk, CoxeterSystem.wordProd_cons, CoxeterSystem.rightInvSeq,
      List.count_cons, mul_inv_rev, CoxeterSystem.inv_simple]
    have hconj : cs.wordProd ω * t * (cs.wordProd ω)⁻¹ = cs.simple i ↔
        t = (cs.wordProd ω)⁻¹ * cs.simple i * cs.wordProd ω := by
      constructor
      · intro h
        calc t = (cs.wordProd ω)⁻¹ * (cs.wordProd ω * t * (cs.wordProd ω)⁻¹) * cs.wordProd ω := by
              group
          _ = (cs.wordProd ω)⁻¹ * cs.simple i * cs.wordProd ω := by rw [h]
      · rintro rfl
        group
    ext
    · group
    · simp only [beq_iff_eq, eq_comm (a := (cs.wordProd ω)⁻¹ * cs.simple i * cs.wordProd ω),
        ← hconj]
      split_ifs <;> push_cast <;> ring

private lemma alternatingWord_two_mul_add_one (i j : S) (m k : ℕ) :
    cs.wordProd (CoxeterSystem.alternatingWord i j (2 * (k + m) + 1)) =
      cs.wordProd (CoxeterSystem.alternatingWord i j (2 * k + 1)) *
        (cs.simple i * cs.simple j) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 2 * (k + (m + 1)) + 1 = (2 * (k + m) + 1) + 1 + 1 := by omega
    rw [h1, CoxeterSystem.alternatingWord_succ, CoxeterSystem.wordProd_concat,
      CoxeterSystem.alternatingWord_succ, CoxeterSystem.wordProd_concat]
    rw [ih, pow_succ]
    simp only [mul_assoc]

private lemma permSimple_pow_eq_permWord (i j : S) (m : ℕ) :
    (permSimple cs i * permSimple cs j) ^ m =
      permWord cs (CoxeterSystem.alternatingWord i j (2 * m)) := by
  induction m with
  | zero =>
    simp [permWord, CoxeterSystem.alternatingWord]
  | succ m ih =>
    have h1 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [pow_succ', ih, h1, CoxeterSystem.alternatingWord_succ',
      CoxeterSystem.alternatingWord_succ']
    have hev : Even (2 * m) := even_two_mul m
    have hodd : ¬ Even (2 * m + 1) := by
      rw [Nat.even_add_one]
      exact not_not.mpr hev
    simp only [hodd, hev, ↓reduceIte, permWord, mul_assoc]

private lemma wordProd_alternatingWord_two_mul (i j : S) (m : ℕ) :
    cs.wordProd (CoxeterSystem.alternatingWord i j (2 * m)) = (cs.simple i * cs.simple j) ^ m := by
  induction m with
  | zero => simp [CoxeterSystem.alternatingWord]
  | succ m ih =>
    have h1 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h1, CoxeterSystem.alternatingWord_succ', CoxeterSystem.alternatingWord_succ']
    have hev : Even (2 * m) := even_two_mul m
    have hodd : ¬ Even (2 * m + 1) := by
      rw [Nat.even_add_one]
      exact not_not.mpr hev
    simp only [hodd, hev, ↓reduceIte, CoxeterSystem.wordProd_cons, ih, pow_succ', mul_assoc]

private lemma reverse_alternatingWord_two_mul (i j : S) (m : ℕ) :
    (CoxeterSystem.alternatingWord i j (2 * m)).reverse =
      CoxeterSystem.alternatingWord j i (2 * m) := by
  induction m with
  | zero => simp [CoxeterSystem.alternatingWord]
  | succ m ih =>
    have h1 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h1]
    have hev : Even (2 * m) := even_two_mul m
    have hodd : ¬ Even (2 * m + 1) := by
      rw [Nat.even_add_one]
      exact not_not.mpr hev
    rw [CoxeterSystem.alternatingWord_succ', CoxeterSystem.alternatingWord_succ']
    simp only [hodd, hev, ↓reduceIte, List.reverse_cons, ih]
    rw [CoxeterSystem.alternatingWord_succ, CoxeterSystem.alternatingWord_succ]
    simp [List.concat_eq_append, List.append_assoc]

private lemma isLiftable_permSimple : CoxeterMatrix.IsLiftable M (permSimple cs) := by
  classical
  intro i j
  rw [permSimple_pow_eq_permWord]
  apply Equiv.Perm.ext
  rintro ⟨t, e⟩
  apply Prod.ext
  · simp only [permWord_apply, wordProd_alternatingWord_two_mul,
      cs.simple_mul_simple_pow, one_mul, inv_one, mul_one, Equiv.Perm.one_apply]
  · simp only [permWord_apply, Equiv.Perm.one_apply]
    set m := M i j
    set ω := CoxeterSystem.alternatingWord i j (2 * m)
    have hrev : cs.rightInvSeq ω = (cs.leftInvSeq (CoxeterSystem.alternatingWord j i (2 * m))).reverse := by
      rw [← reverse_alternatingWord_two_mul i j m, ← cs.rightInvSeq_reverse, List.reverse_reverse]
    set L := cs.leftInvSeq (CoxeterSystem.alternatingWord j i (2 * m))
    have hLlen : L.length = 2 * m := by
      simp [L, cs.length_leftInvSeq, CoxeterSystem.length_alternatingWord]
    have hsplit : L.take m = L.drop m := by
      apply List.ext_getElem
      · simp [hLlen]; omega
      · intro k hk1 hk2
        have hk : k < m := by simp [hLlen] at hk1; omega
        rw [List.getElem_take, List.getElem_drop]
        have hlt1 : k < 2 * m := by omega
        have hlt2 : m + k < 2 * m := by omega
        have h1 := cs.getElem_leftInvSeq_alternatingWord j i m k hlt1
        have h2 := cs.getElem_leftInvSeq_alternatingWord j i m (m + k) hlt2
        dsimp only [L]
        rw [h1, h2]
        have hcomm : m + k = k + m := Nat.add_comm m k
        rw [hcomm, alternatingWord_two_mul_add_one cs i j m k]
        dsimp only [m]
        rw [cs.simple_mul_simple_pow, mul_one]
    have hcount : L.count t = 2 * (L.take m).count t := by
      conv_lhs => rw [← List.take_append_drop m L, ← hsplit, List.count_append]
      omega
    have hrcount : (cs.rightInvSeq ω).count t = 2 * (L.take m).count t := by
      rw [hrev, List.count_reverse, hcount]
    rw [hrcount]
    have htwo : (2 : ZMod 2) = 0 := rfl
    push_cast
    simp [htwo]

private noncomputable def invAction : W →* Equiv.Perm (W × ZMod 2) :=
  cs.lift ⟨permSimple cs, isLiftable_permSimple cs⟩

private lemma invAction_simple (i : S) : invAction cs (cs.simple i) = permSimple cs i :=
  cs.lift_apply_simple (isLiftable_permSimple cs) i

private lemma invAction_wordProd (ω : List S) :
    invAction cs (cs.wordProd ω) = permWord cs ω := by
  induction ω with
  | nil => simp [permWord, CoxeterSystem.wordProd_nil]
  | cons i ω ih =>
    simp [permWord, CoxeterSystem.wordProd_cons, map_mul, invAction_simple, ih]

private lemma invAction_fst (w t : W) (e : ZMod 2) :
    (invAction cs w (t, e)).1 = w * t * w⁻¹ := by
  classical
  obtain ⟨ω, _, rfl⟩ := cs.exists_isReduced w
  rw [invAction_wordProd, permWord_apply]

private lemma invAction_snd_add (w t : W) (e : ZMod 2) :
    (invAction cs w (t, e)).2 = e + (invAction cs w (t, 0)).2 := by
  classical
  obtain ⟨ω, _, rfl⟩ := cs.exists_isReduced w
  simp [invAction_wordProd, permWord_apply]

private lemma invAction_wordProd_snd [DecidableEq W] (ω : List S) (t : W) :
    (invAction cs (cs.wordProd ω) (t, 0)).2 = ((cs.rightInvSeq ω).count t : ZMod 2) := by
  simp [invAction_wordProd, permWord_apply]

private lemma invAction_reflection {t : W} (ht : cs.IsReflection t) :
    invAction cs t (t, 0) = (t, 1) := by
  rcases ht with ⟨w, i, rfl⟩
  have h1 : invAction cs (w⁻¹) (w * cs.simple i * w⁻¹, 0) =
      (cs.simple i, (invAction cs (w⁻¹) (w * cs.simple i * w⁻¹, 0)).2) := by
    ext
    · rw [invAction_fst]; group
    · rfl
  set c := (invAction cs (w⁻¹) (w * cs.simple i * w⁻¹, 0)).2
  have h2 : invAction cs w (cs.simple i, c) = (w * cs.simple i * w⁻¹, 0) := by
    calc invAction cs w (cs.simple i, c)
        = invAction cs w (invAction cs w⁻¹ (w * cs.simple i * w⁻¹, 0)) := by rw [← h1]
      _ = (invAction cs w * invAction cs w⁻¹) (w * cs.simple i * w⁻¹, 0) := rfl
      _ = invAction cs (w * w⁻¹) (w * cs.simple i * w⁻¹, 0) := by rw [← map_mul]
      _ = (w * cs.simple i * w⁻¹, 0) := by simp
  have h3 : (invAction cs w (cs.simple i, 0)).2 + c = 0 := by
    have := congrArg Prod.snd h2
    rw [invAction_snd_add] at this
    simpa [add_comm] using this
  have hstep : invAction cs (w * cs.simple i * w⁻¹) (w * cs.simple i * w⁻¹, 0) =
      invAction cs w (invAction cs (cs.simple i) (invAction cs w⁻¹ (w * cs.simple i * w⁻¹, 0))) := by
    simp [map_mul, Equiv.Perm.coe_mul]
  rw [hstep, h1, invAction_simple]
  have hsim : permSimple cs i (cs.simple i, c) = (cs.simple i, c + 1) := by
    simp [permSimple, mul_assoc]
  rw [hsim]
  ext
  · rw [invAction_fst]
  · rw [invAction_snd_add]
    calc c + 1 + (invAction cs w (cs.simple i, 0)).2
        = ((invAction cs w (cs.simple i, 0)).2 + c) + 1 := by ring
      _ = 1 := by rw [h3, zero_add]

private lemma isRightInversion_of_invAction_eq_one {w t : W}
    (h : (invAction cs w (t, 0)).2 = 1) : cs.IsRightInversion w t := by
  classical
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  rw [invAction_wordProd_snd] at h
  have hne : (cs.rightInvSeq ω).count t ≠ 0 := by
    intro h0
    rw [h0] at h
    simp at h
  have hmem : t ∈ cs.rightInvSeq ω := List.count_pos_iff.mp (Nat.pos_of_ne_zero hne)
  exact cs.isRightInversion_of_mem_rightInvSeq hω hmem

private lemma invAction_eq_one_iff_isRightInversion {w t : W} (ht : cs.IsReflection t) :
    (invAction cs w (t, 0)).2 = 1 ↔ cs.IsRightInversion w t := by
  constructor
  · exact isRightInversion_of_invAction_eq_one cs
  · intro hinv
    by_contra hne
    have h0 : (invAction cs w (t, 0)).2 = 0 := by
      generalize hx : (invAction cs w (t, 0)).2 = x at hne ⊢
      fin_cases x
      · rfl
      · exact absurd rfl hne
    have hwt : (invAction cs (w * t) (t, 0)).2 = 1 := by
      rw [map_mul, Equiv.Perm.coe_mul, Function.comp_apply, invAction_reflection cs ht,
        invAction_snd_add, h0, add_zero]
    have hinv2 : cs.IsRightInversion (w * t) t := isRightInversion_of_invAction_eq_one cs hwt
    have hlt1 : cs.length (w * t) < cs.length w := hinv.2
    have hlt2 : cs.length (w * t * t) < cs.length (w * t) := hinv2.2
    rw [mul_assoc, ht.mul_self, mul_one] at hlt2
    omega

lemma strong_exchange_right {ω : List S} {t : W}
    (h : cs.IsRightInversion (cs.wordProd ω) t) :
    ∃ j < ω.length, cs.wordProd (ω.eraseIdx j) = cs.wordProd ω * t := by
  classical
  have h1 : (invAction cs (cs.wordProd ω) (t, 0)).2 = 1 :=
    (invAction_eq_one_iff_isRightInversion cs h.1).mpr h
  rw [invAction_wordProd_snd] at h1
  have hne : (cs.rightInvSeq ω).count t ≠ 0 := by
    intro h0
    rw [h0] at h1
    simp at h1
  have hmem : t ∈ cs.rightInvSeq ω := List.count_pos_iff.mp (Nat.pos_of_ne_zero hne)
  rw [List.mem_iff_getElem] at hmem
  rcases hmem with ⟨j, hj, hget⟩
  have hj' : j < ω.length := by simpa [cs.length_rightInvSeq] using hj
  refine ⟨j, hj', ?_⟩
  have hgd : (cs.rightInvSeq ω).getD j 1 = t := by
    rw [List.getD_eq_getElem (cs.rightInvSeq ω) 1 hj, hget]
  rw [← hgd, cs.wordProd_mul_getD_rightInvSeq]

lemma deletion_exists_isReduced_sublist (ω : List S) :
    ∃ a : List S, cs.IsReduced a ∧ a.Sublist ω ∧ cs.wordProd a = cs.wordProd ω := by
  induction hn : ω.length using Nat.strong_induction_on generalizing ω with
  | h n ih =>
    by_cases hred : cs.IsReduced ω
    · exact ⟨ω, hred, List.Sublist.refl ω, rfl⟩
    · have hlt : cs.length (cs.wordProd ω) < ω.length :=
        lt_of_le_of_ne (cs.length_wordProd_le ω) hred
      have hex : ∃ k < ω.length, ¬ cs.IsReduced (ω.take (k + 1)) ∧ cs.IsReduced (ω.take k) := by
        have hnot : ∃ k ≤ ω.length, ¬ cs.IsReduced (ω.take k) :=
          ⟨ω.length, le_rfl, by simpa using hred⟩
        classical
        let k0 := Nat.find hnot
        have hk0_spec : k0 ≤ ω.length ∧ ¬ cs.IsReduced (ω.take k0) := Nat.find_spec hnot
        have hk0_pos : 0 < k0 := by
          by_contra h0
          have hk0_zero : k0 = 0 := by omega
          apply hk0_spec.2
          simp [hk0_zero, CoxeterSystem.IsReduced]
        refine ⟨k0 - 1, by omega, ?_, ?_⟩
        · have hk0_eq : k0 - 1 + 1 = k0 := by omega
          rw [hk0_eq]
          exact hk0_spec.2
        · have hmin := Nat.find_min hnot (show k0 - 1 < k0 by omega)
          push Not at hmin
          exact hmin (by omega)
      rcases hex with ⟨k, hk, hnotred, hredk⟩
      set p := ω.take k
      set i := ω[k]'hk
      have htake : ω.take (k + 1) = p ++ [i] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk]
        simp [p, i]
      have hdesc : cs.IsRightDescent (cs.wordProd p) i := by
        rw [CoxeterSystem.IsRightDescent]
        have hlenp : cs.length (cs.wordProd p) = k := by
          rw [hredk.eq, List.length_take_of_le (le_of_lt hk)]
        have hle : cs.length (cs.wordProd (p ++ [i])) ≤ k + 1 := by
          calc cs.length (cs.wordProd (p ++ [i])) ≤ (p ++ [i]).length := cs.length_wordProd_le _
            _ = k + 1 := by simp [p, List.length_take_of_le (le_of_lt hk)]
        have hne : cs.length (cs.wordProd (p ++ [i])) ≠ k + 1 := by
          intro heq
          apply hnotred
          rw [htake, CoxeterSystem.IsReduced, heq]
          simp [p, List.length_take_of_le (le_of_lt hk)]
        rw [cs.wordProd_append, cs.wordProd_singleton] at hle hne
        have hstep := cs.length_mul_simple (cs.wordProd p) i
        omega
      have hinv : cs.IsRightInversion (cs.wordProd p) (cs.simple i) :=
        (cs.isRightInversion_simple_iff_isRightDescent _ _).mpr hdesc
      obtain ⟨j, hj, hj_eq⟩ := strong_exchange_right cs hinv
      set ω' := p.eraseIdx j ++ ω.drop (k + 1)
      have hprod' : cs.wordProd ω' = cs.wordProd ω := by
        calc cs.wordProd ω'
            = cs.wordProd (p.eraseIdx j) * cs.wordProd (ω.drop (k + 1)) := cs.wordProd_append _ _
          _ = (cs.wordProd p * cs.simple i) * cs.wordProd (ω.drop (k + 1)) := by rw [hj_eq]
          _ = cs.wordProd (ω.take (k + 1)) * cs.wordProd (ω.drop (k + 1)) := by
                rw [htake, cs.wordProd_append, cs.wordProd_singleton]
          _ = cs.wordProd (ω.take (k + 1) ++ ω.drop (k + 1)) := (cs.wordProd_append _ _).symm
          _ = cs.wordProd ω := by rw [List.take_append_drop]
      have hsub' : ω'.Sublist ω := by
        have h1 : (p.eraseIdx j).Sublist p := List.eraseIdx_sublist p j
        have h2 : p.Sublist (ω.take (k + 1)) := by
          rw [htake]
          exact List.sublist_append_left p [i]
        have h3 : (p.eraseIdx j ++ ω.drop (k + 1)).Sublist (ω.take (k + 1) ++ ω.drop (k + 1)) :=
          List.Sublist.append (h1.trans h2) (List.Sublist.refl _)
        rwa [List.take_append_drop] at h3
      have hlen' : ω'.length < n := by
        rw [← hn]
        simp only [ω', List.length_append, List.length_eraseIdx_of_lt hj,
          List.length_drop, p, List.length_take_of_le (le_of_lt hk)]
        omega
      obtain ⟨a, ha_red, ha_sub, ha_prod⟩ := ih ω'.length hlen' ω' rfl
      exact ⟨a, ha_red, ha_sub.trans hsub', ha_prod.trans hprod'⟩

lemma exists_isReduced_concat_of_isRightDescent {w : W} {i : S} (h : cs.IsRightDescent w i) :
    ∃ b : List S, cs.IsReduced (b ++ [i]) ∧ cs.wordProd (b ++ [i]) = w := by
  obtain ⟨b, hb_red, hb_eq⟩ := cs.exists_isReduced (w * cs.simple i)
  refine ⟨b, ?_, ?_⟩
  · rw [CoxeterSystem.IsReduced, cs.wordProd_append, cs.wordProd_singleton, ← hb_eq,
      mul_assoc, cs.simple_mul_simple_self, mul_one, List.length_append, List.length_singleton]
    have hlen : cs.length (w * cs.simple i) + 1 = cs.length w := cs.isRightDescent_iff.mp h
    have hb_len : cs.length (w * cs.simple i) = b.length := by rw [hb_eq]; exact hb_red.eq
    omega
  · rw [cs.wordProd_append, cs.wordProd_singleton, ← hb_eq, mul_assoc,
      cs.simple_mul_simple_self, mul_one]

lemma isReduced_append_left {a b : List S} (h : cs.IsReduced (a ++ b)) : cs.IsReduced a := by
  have := h.take a.length
  simpa using this


end StrongExchange

section BruhatOrder

variable {S W : Type} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)

private def BruhatStep (u v : W) : Prop :=
  ∃ t : W, cs.IsReflection t ∧ v = u * t ∧ cs.length u < cs.length v

private def BruhatGraph : W → W → Prop :=
  Relation.ReflTransGen (BruhatStep cs)

private lemma exists_isReduced_sublist_of_bruhatStep {u v : W} (h : BruhatStep cs u v)
    {b : List S} (hbv : cs.wordProd b = v) :
    ∃ a : List S, cs.IsReduced a ∧ a.Sublist b ∧ cs.wordProd a = u := by
  rcases h with ⟨t, ht, rfl, hlt⟩
  have hinv : cs.IsRightInversion (cs.wordProd b) t := by
    rw [hbv]
    refine ⟨ht, ?_⟩
    rw [mul_assoc, ht.mul_self, mul_one]
    exact hlt
  obtain ⟨j, hj, hjeq⟩ := strong_exchange_right cs hinv
  obtain ⟨a, ha_red, ha_sub, ha_prod⟩ := deletion_exists_isReduced_sublist cs (b.eraseIdx j)
  refine ⟨a, ha_red, ha_sub.trans (List.eraseIdx_sublist b j), ?_⟩
  rw [ha_prod, hjeq, hbv, mul_assoc, ht.mul_self, mul_one]

private lemma exists_isReduced_sublist_of_bruhatGraph {u v : W} (h : BruhatGraph cs u v)
    {b : List S} (hb : cs.IsReduced b) (hbv : cs.wordProd b = v) :
    ∃ a : List S, cs.IsReduced a ∧ a.Sublist b ∧ cs.wordProd a = u := by
  induction h generalizing b with
  | refl => exact ⟨b, hb, List.Sublist.refl b, hbv⟩
  | tail _ hstep ih =>
    obtain ⟨c, hc_red, hc_sub, hc_prod⟩ := exists_isReduced_sublist_of_bruhatStep cs hstep hbv
    obtain ⟨a, ha_red, ha_sub, ha_prod⟩ := ih hc_red hc_prod
    exact ⟨a, ha_red, ha_sub.trans hc_sub, ha_prod⟩

private lemma bruhatGraph_mul_simple_of_not_isRightDescent {u v : W} {i : S}
    (h : BruhatGraph cs u v) (hv : ¬ cs.IsRightDescent v i) :
    BruhatGraph cs (u * cs.simple i) (v * cs.simple i) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | head hstep hrest ih =>
    rename_i u w
    rcases hstep with ⟨t, ht, rfl, hlt⟩
    by_cases hw : cs.IsRightDescent (u * t) i
    · obtain ⟨c, hc_red, hc_eq⟩ := exists_isReduced_concat_of_isRightDescent cs hw
      have hinv : cs.IsRightInversion (cs.wordProd (c ++ [i])) t := by
        rw [hc_eq]
        refine ⟨ht, ?_⟩
        rw [mul_assoc, ht.mul_self, mul_one]
        exact hlt
      obtain ⟨j, hj, hjeq⟩ := strong_exchange_right cs hinv
      have hcw : cs.wordProd c = u * t * cs.simple i := by
        rw [← hc_eq, cs.wordProd_append, cs.wordProd_singleton, mul_assoc,
          cs.simple_mul_simple_self, mul_one]
      have hj_le : j ≤ c.length := by simp at hj; omega
      have hstep_v : BruhatStep cs v (v * cs.simple i) :=
        ⟨cs.simple i, cs.isReflection_simple i, rfl, by
          have := cs.not_isRightDescent_iff.mp hv; omega⟩
      have hstep_w : BruhatStep cs (u * t * cs.simple i) (u * t) :=
        ⟨cs.simple i, cs.isReflection_simple i, by simp [mul_assoc], hw⟩
      rcases lt_or_eq_of_le hj_le with hj_lt | rfl
      · rw [List.eraseIdx_append_of_lt_length hj_lt, cs.wordProd_append,
          cs.wordProd_singleton, hc_eq, mul_assoc, ht.mul_self, mul_one] at hjeq
        have husi : u * cs.simple i = cs.wordProd (c.eraseIdx j) := by
          calc u * cs.simple i = (cs.wordProd (c.eraseIdx j) * cs.simple i) * cs.simple i := by
                rw [hjeq]
            _ = cs.wordProd (c.eraseIdx j) := by rw [mul_assoc, cs.simple_mul_simple_self, mul_one]
        have hcred : cs.IsReduced c := isReduced_append_left cs hc_red
        have hinv_c : cs.IsRightInversion (cs.wordProd c) ((cs.rightInvSeq c).getD j 1) := by
          apply cs.isRightInversion_of_mem_rightInvSeq hcred
          rw [List.getD_eq_getElem (cs.rightInvSeq c) 1 (by simpa [cs.length_rightInvSeq] using hj_lt)]
          exact List.getElem_mem _
        have hstep_u : BruhatStep cs (u * cs.simple i) (u * t * cs.simple i) := by
          refine ⟨(cs.rightInvSeq c).getD j 1, hinv_c.1, ?_, ?_⟩
          · rw [husi, ← cs.wordProd_mul_getD_rightInvSeq c j, hcw,
              mul_assoc (u * t * cs.simple i), hinv_c.1.mul_self, mul_one]
          · rw [husi, ← hcw, ← cs.wordProd_mul_getD_rightInvSeq c j]
            exact hinv_c.2
        exact (Relation.ReflTransGen.single hstep_u).trans
          ((Relation.ReflTransGen.single hstep_w).trans
            (hrest.trans (Relation.ReflTransGen.single hstep_v)))
      · have her : (c ++ [i]).eraseIdx c.length = c := by
          rw [List.eraseIdx_append_of_length_le le_rfl]; simp
        rw [her, hc_eq, mul_assoc, ht.mul_self, mul_one] at hjeq
        have husi : u * cs.simple i = u * t := by
          calc u * cs.simple i = cs.wordProd c * cs.simple i := by rw [← hjeq]
            _ = u * t * cs.simple i * cs.simple i := by rw [hcw]
            _ = u * t := by rw [mul_assoc, cs.simple_mul_simple_self, mul_one]
        rw [husi]
        exact hrest.trans (Relation.ReflTransGen.single hstep_v)
    · have hlen_w : cs.length (u * t * cs.simple i) = cs.length (u * t) + 1 :=
        cs.not_isRightDescent_iff.mp hw
      have hlen_u : cs.length (u * cs.simple i) ≤ cs.length u + 1 := by
        calc cs.length (u * cs.simple i)
            ≤ cs.length u + cs.length (cs.simple i) := cs.length_mul_le _ _
          _ = cs.length u + 1 := by rw [cs.length_simple]
      have hstep' : BruhatStep cs (u * cs.simple i) (u * t * cs.simple i) := by
        refine ⟨cs.simple i * t * cs.simple i, ?_, ?_, by omega⟩
        · have := ht.conj (cs.simple i)
          simpa [cs.inv_simple] using this
        · group
          simp [mul_assoc]
      exact Relation.ReflTransGen.head hstep' ih

private lemma bruhatGraph_of_sublist {a b : List S} (hb : cs.IsReduced b) (hsub : a.Sublist b) :
    BruhatGraph cs (cs.wordProd a) (cs.wordProd b) := by
  induction b using List.reverseRecOn generalizing a with
  | nil =>
    have ha : a = [] := List.eq_nil_of_sublist_nil hsub
    rw [ha]
    exact Relation.ReflTransGen.refl
  | append_singleton b i ih =>
    have hbred : cs.IsReduced b := isReduced_append_left cs hb
    have hnotdesc : ¬ cs.IsRightDescent (cs.wordProd b) i := by
      rw [cs.not_isRightDescent_iff]
      have h1 : cs.length (cs.wordProd (b ++ [i])) = (b ++ [i]).length := hb.eq
      rw [cs.wordProd_append, cs.wordProd_singleton, List.length_append, List.length_singleton] at h1
      rw [h1, hbred.eq]
    have hstep_b : BruhatStep cs (cs.wordProd b) (cs.wordProd (b ++ [i])) := by
      refine ⟨cs.simple i, cs.isReflection_simple i, ?_, ?_⟩
      · rw [cs.wordProd_append, cs.wordProd_singleton]
      · rw [cs.wordProd_append, cs.wordProd_singleton, cs.not_isRightDescent_iff.mp hnotdesc]
        omega
    rcases List.sublist_append_iff.mp hsub with ⟨a₁, a₂, rfl, h1, h2⟩
    have ha2 : a₂ = [] ∨ a₂ = [i] := by
      cases a₂ with
      | nil => left; rfl
      | cons x xs =>
        have hlen := h2.length_le
        have hxs : xs = [] := by
          cases xs with
          | nil => rfl
          | cons _ _ => simp at hlen
        subst hxs
        have hx : x ∈ [i] := h2.subset (by simp)
        simp at hx
        right; rw [hx]
    rcases ha2 with rfl | rfl
    · simp only [List.append_nil]
      exact (ih hbred h1).trans (Relation.ReflTransGen.single hstep_b)
    · rw [cs.wordProd_append, cs.wordProd_singleton, cs.wordProd_append, cs.wordProd_singleton]
      exact bruhatGraph_mul_simple_of_not_isRightDescent cs (ih hbred h1) hnotdesc

lemma bruhatLE_iff_bruhatGraph {u v : W} : BruhatLE cs u v ↔ BruhatGraph cs u v := by
  constructor
  · rintro ⟨a, b, _, hb, rfl, rfl, hsub⟩
    exact bruhatGraph_of_sublist cs hb hsub
  · intro h
    obtain ⟨b, hb, hbv⟩ := cs.exists_isReduced v
    obtain ⟨a, ha, hsub, hau⟩ := exists_isReduced_sublist_of_bruhatGraph cs h hb hbv.symm
    exact ⟨a, b, ha, hb, hau, hbv.symm, hsub⟩

lemma bruhatLE_of_sublist {a b : List S} (hb : cs.IsReduced b) (hsub : a.Sublist b) :
    BruhatLE cs (cs.wordProd a) (cs.wordProd b) := by
  rw [bruhatLE_iff_bruhatGraph]
  exact bruhatGraph_of_sublist cs hb hsub

lemma exists_isReduced_sublist_of_bruhatLE {u v : W} (h : BruhatLE cs u v)
    {b : List S} (hb : cs.IsReduced b) (hbv : cs.wordProd b = v) :
    ∃ a : List S, cs.IsReduced a ∧ a.Sublist b ∧ cs.wordProd a = u :=
  exists_isReduced_sublist_of_bruhatGraph cs ((bruhatLE_iff_bruhatGraph cs).mp h) hb hbv

private lemma mem_labels_iff {w : W} {word : List S} (hred : cs.IsReduced word) :
    w ∈ labels cs word ↔ BruhatLE cs w (cs.wordProd word) := by
  constructor
  · intro hw
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw
    exact bruhatLE_of_sublist cs hred (List.mem_sublists.mp ha)
  · intro hw
    obtain ⟨a, _, ha, hprod⟩ :=
      exists_isReduced_sublist_of_bruhatLE cs hw hred rfl
    exact List.mem_map.mpr ⟨a, List.mem_sublists.mpr ha, hprod⟩

end BruhatOrder

section Cells

open DoubleCoset SemidirectProduct

variable {G L W : Type} [Group G] [CommGroup L] [Group W]
variable {ρ : W →* MulAut L} {I K N : Subgroup G}

private lemma mem_cell_iff {H : Subgroup G} {g x : G} :
    (x : G ⧸ H) ∈ cell H g ↔ x ∈ doubleCoset g H H := by
  constructor
  · rintro ⟨y, hy, heq⟩
    obtain ⟨a, ha, b, hb, hy⟩ := mem_doubleCoset.mp hy
    have hyx : y⁻¹ * x ∈ H := QuotientGroup.eq.mp heq
    refine mem_doubleCoset.mpr ⟨a, ha, b * (y⁻¹ * x), H.mul_mem hb hyx, ?_⟩
    calc
      x = y * (y⁻¹ * x) := by group
      _ = (a * g * b) * (y⁻¹ * x) := congrArg (fun z => z * (y⁻¹ * x)) hy
      _ = a * g * (b * (y⁻¹ * x)) := mul_assoc _ _ _
  · intro hx
    exact ⟨x, hx, rfl⟩

variable (hIK : I ≤ K)
variable (π : N →* SemidirectProduct L W ρ)
variable (r : SemidirectProduct L W ρ → N) (hr : ∀ x, π (r x) = x)
variable (hker : π.ker ≤ I.comap N.subtype)
variable (hK : ∀ v : W, (r (inr v) : G) ∈ K)

include hIK π hr hker hK in
private lemma cartanCoset_of_orbit {w : SemidirectProduct L W ρ} {μ : L} {v : W}
    (hw : w.left = ρ v μ) :
    doubleCoset (r w : G) K K = doubleCoset (r (inl μ) : G) K K := by
  let a := r (inr v)
  let b := r (inr (v⁻¹ * w.right))
  let prod : N := a * r (inl μ) * b
  have hwfactor : inr v * inl μ * inr (v⁻¹ * w.right) = w := by
    ext
    · simpa using hw.symm
    · simp [mul_assoc]
  have hprod : π prod = w := by
    simpa only [prod, a, b, map_mul, hr] using hwfactor
  have hk : (r w * prod⁻¹ : N) ∈ π.ker := by
    change π (r w * prod⁻¹) = 1
    rw [map_mul, map_inv, hr, hprod, mul_inv_cancel]
  have hd : ((r w * prod⁻¹ : N) : G) ∈ K := hIK (hker hk)
  apply doubleCoset_eq_of_mem
  refine mem_doubleCoset.mpr
    ⟨((r w * prod⁻¹ : N) : G) * (a : G), K.mul_mem hd (hK v),
      (b : G), hK (v⁻¹ * w.right), ?_⟩
  change (r w : G) = ((r w : G) * ((a : G) * (r (inl μ) : G) * (b : G))⁻¹ *
    (a : G)) * (r (inl μ) : G) * (b : G)
  group

include π hr hker hK in
private lemma projection_mem_iff (D : Set L)
    (hD : ∀ μ : L, ∃ ν ∈ D, ∃ v : W, μ = ρ v ν)
    (hCartan : Set.InjOn (fun μ : L => doubleCoset (r (inl μ) : G) K K) D)
    {lam : L} (hLam : lam ∈ D)
    {w : SemidirectProduct L W ρ} {q : G ⧸ I} (hq : q ∈ cell I (r w : G)) :
    projection hIK q ∈ cell K (r (inl lam) : G) ↔ ∃ v : W, w.left = ρ v lam := by
  obtain ⟨x, hx, rfl⟩ := hq
  change (x : G ⧸ K) ∈ cell K (r (inl lam) : G) ↔ ∃ v : W, w.left = ρ v lam
  rw [mem_cell_iff]
  have hxK : x ∈ doubleCoset (r w : G) K K := by
    obtain ⟨a, ha, b, hb, h⟩ := mem_doubleCoset.mp hx
    exact mem_doubleCoset.mpr ⟨a, hIK ha, b, hIK hb, h⟩
  constructor
  · intro hxLam
    obtain ⟨ν, hν, v, hv⟩ := hD w.left
    have hw := cartanCoset_of_orbit hIK π r hr hker hK hv
    have hEq : doubleCoset (r w : G) K K = doubleCoset (r (inl lam) : G) K K :=
      (doubleCoset_eq_of_mem hxK).symm.trans (doubleCoset_eq_of_mem hxLam)
    have hνLam : ν = lam := hCartan hν hLam (hw.symm.trans hEq)
    exact ⟨v, hνLam ▸ hv⟩
  · rintro ⟨v, hv⟩
    rw [← cartanCoset_of_orbit hIK π r hr hker hK hv]
    exact hxK

end Cells

end OMA.P_mo_131171

open OMA.P_mo_131171 in
theorem OMA.solution : type_of% @OMA.S_mo_131171.main := by
  intro G _ L W _ _ _ S M ρ cs I K N hIK π r hr hker hK D hD hCartan
    flagTopology lam hLam hClosure word hred hword
  have hlabels (w) : BruhatLE cs w (SemidirectProduct.inl lam) ↔ w ∈ labels cs word := by
    rw [← hword]
    exact (mem_labels_iff cs hred).symm
  refine ⟨Set.ext hlabels, ?_⟩
  rw [hClosure]
  ext q
  constructor
  · rintro ⟨⟨w, hw, hq⟩, hp⟩
    exact ⟨w, (hlabels w).mp hw,
      (projection_mem_iff hIK π r hr hker hK D hD hCartan hLam hq).mp hp, hq⟩
  · rintro ⟨w, hw, hv, hq⟩
    exact ⟨⟨w, (hlabels w).mpr hw, hq⟩,
      (projection_mem_iff hIK π r hr hker hK D hD hCartan hLam hq).mpr hv⟩
