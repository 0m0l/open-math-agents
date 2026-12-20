import OMAStatements.S_mo_466999

-- Problem: Depth, codepth and dominant dimension of a finite dimensional algebra (MO 466999)
-- Disproof via the 23-dimensional monomial algebra on the subwords of abcdce over ZMod 2.
-- Credit: @sontheo (building on the abcdce counterexample idea shared on the desk board by @Cameron-Lyons)

namespace OMA.P_mo_466999

open CategoryTheory OMA.S_mo_466999

/-! ### 1. Basis and multiplication table of the 23-dimensional monomial algebra -/

private inductive B : Type
  | e0 | e1 | e2
  | a | b | c | d | e
  | ab | bc | cd | ce | dc
  | abc | bcd | cdc | dce
  | abcd | bcdc | cdce
  | abcdc | bcdce
  | abcdce
  deriving DecidableEq

private def B.toFin : B → Fin 23
  | .e0 => 0 | .e1 => 1 | .e2 => 2
  | .a => 3 | .b => 4 | .c => 5 | .d => 6 | .e => 7
  | .ab => 8 | .bc => 9 | .cd => 10 | .ce => 11 | .dc => 12
  | .abc => 13 | .bcd => 14 | .cdc => 15 | .dce => 16
  | .abcd => 17 | .bcdc => 18 | .cdce => 19
  | .abcdc => 20 | .bcdce => 21
  | .abcdce => 22

private def B.ofFin (i : Fin 23) : B :=
  match i.val with
  | 0 => .e0 | 1 => .e1 | 2 => .e2
  | 3 => .a | 4 => .b | 5 => .c | 6 => .d | 7 => .e
  | 8 => .ab | 9 => .bc | 10 => .cd | 11 => .ce | 12 => .dc
  | 13 => .abc | 14 => .bcd | 15 => .cdc | 16 => .dce
  | 17 => .abcd | 18 => .bcdc | 19 => .cdce
  | 20 => .abcdc | 21 => .bcdce
  | _ => .abcdce

private def B.equivFin : B ≃ Fin 23 where
  toFun := B.toFin
  invFun := B.ofFin
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private instance : Fintype B := Fintype.ofEquiv (Fin 23) B.equivFin.symm

private def idemp : Fin 3 → B
  | 0 => .e0
  | 1 => .e1
  | 2 => .e2

private def startV : B → Fin 3
  | .e0 | .a | .ab | .abc | .abcd | .abcdc | .abcdce => 0
  | .e1 | .b | .c | .bc | .cd | .ce | .bcd | .cdc | .bcdc | .cdce | .bcdce => 1
  | .e2 | .d | .e | .dc | .dce => 2

private def endV : B → Fin 3
  | .e0 | .e | .ce | .dce | .cdce | .bcdce | .abcdce => 0
  | .e1 | .a | .b | .d | .ab | .cd | .bcd | .abcd => 1
  | .e2 | .c | .bc | .dc | .abc | .cdc | .bcdc | .abcdc => 2

private def word : B → List (Fin 5)
  | .e0 | .e1 | .e2 => []
  | .a => [0] | .b => [1] | .c => [2] | .d => [3] | .e => [4]
  | .ab => [0, 1] | .bc => [1, 2] | .cd => [2, 3] | .ce => [2, 4] | .dc => [3, 2]
  | .abc => [0, 1, 2] | .bcd => [1, 2, 3] | .cdc => [2, 3, 2] | .dce => [3, 2, 4]
  | .abcd => [0, 1, 2, 3] | .bcdc => [1, 2, 3, 2] | .cdce => [2, 3, 2, 4]
  | .abcdc => [0, 1, 2, 3, 2] | .bcdce => [1, 2, 3, 2, 4]
  | .abcdce => [0, 1, 2, 3, 2, 4]

private def wordLen (x : B) : ℕ := (word x).length

private def fullWord : List (Fin 5) := [0, 1, 2, 3, 2, 4]

private def findWord (v : Fin 3) : List (Fin 5) → Option B
  | [] => some (idemp v)
  | [0] => some .a
  | [1] => some .b
  | [2] => some .c
  | [3] => some .d
  | [4] => some .e
  | [0, 1] => some .ab
  | [1, 2] => some .bc
  | [2, 3] => some .cd
  | [2, 4] => some .ce
  | [3, 2] => some .dc
  | [0, 1, 2] => some .abc
  | [1, 2, 3] => some .bcd
  | [2, 3, 2] => some .cdc
  | [3, 2, 4] => some .dce
  | [0, 1, 2, 3] => some .abcd
  | [1, 2, 3, 2] => some .bcdc
  | [2, 3, 2, 4] => some .cdce
  | [0, 1, 2, 3, 2] => some .abcdc
  | [1, 2, 3, 2, 4] => some .bcdce
  | [0, 1, 2, 3, 2, 4] => some .abcdce
  | _ => none

/-- Composition-order multiplication on basis paths: `mulTable x y` is `y` followed by `x`. -/
private def mulTable (x y : B) : Option B :=
  if endV y = startV x then findWord (startV y) (word y ++ word x) else none

private lemma findWord_word (x : B) : findWord (startV x) (word x) = some x := by
  cases x <;> rfl

private lemma word_of_findWord_some {v : Fin 3} {w : List (Fin 5)} {z : B}
    (h : findWord v w = some z) : word z = w ∧ (w = [] → z = idemp v) := by
  unfold findWord at h
  split at h
  · cases h; exact ⟨by fin_cases v <;> rfl, fun _ => rfl⟩
  all_goals
    try (cases h; exact ⟨rfl, by simp⟩)
    try cases h

private lemma word_infix (x : B) : word x <:+: fullWord := by
  cases x <;> decide

private lemma findWord_isSome_of_infix (v : Fin 3) {w : List (Fin 5)} (h : w <:+: fullWord) :
    ∃ z : B, findWord v w = some z := by
  rcases h with ⟨s, t, hst⟩
  have hsub : ∀ i j : Fin 7, i.val ≤ j.val →
      ∃ z : B, findWord v ((fullWord.drop i.val).take (j.val - i.val)) = some z := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | (exfalso; omega)
      | (cases hm : findWord v ((fullWord.drop _).take _) with
         | some z => exact ⟨z, rfl⟩
         | none => fin_cases v <;> simp [fullWord, findWord] at hm)
  have hw : w = (fullWord.drop s.length).take w.length := by
    rw [← hst, List.append_assoc, List.drop_left, List.take_left]
  have hlen : s.length + w.length + t.length = 6 := by
    have := congrArg List.length hst
    simp [fullWord] at this
    omega
  have hi : s.length < 7 := by omega
  have hj : s.length + w.length < 7 := by omega
  have hle : (⟨s.length, hi⟩ : Fin 7).val ≤ (⟨s.length + w.length, hj⟩ : Fin 7).val := by
    change s.length ≤ s.length + w.length; omega
  have hres := hsub ⟨s.length, hi⟩ ⟨s.length + w.length, hj⟩ hle
  have hdiff : (⟨s.length + w.length, hj⟩ : Fin 7).val - (⟨s.length, hi⟩ : Fin 7).val = w.length := by
    change s.length + w.length - s.length = w.length; omega
  rw [hdiff] at hres
  rw [hw]
  exact hres

private lemma startV_idemp (v : Fin 3) : startV (idemp v) = v := by
  fin_cases v <;> rfl

private lemma endV_idemp (v : Fin 3) : endV (idemp v) = v := by
  fin_cases v <;> rfl

private lemma B_eq_of_word_ne_nil {x y : B} (hx : word x ≠ []) (hw : word x = word y) : x = y := by
  cases x <;> cases y <;> simp_all [word]

private lemma startV_eq_of_head {x y : B} (hx : word x ≠ [])
    (hh : (word x).head? = (word y).head?) : startV x = startV y := by
  cases x <;> cases y <;> simp_all [word, startV]

private lemma endV_eq_of_getLast {x y : B} (hx : word x ≠ [])
    (hl : (word x).getLast? = (word y).getLast?) : endV x = endV y := by
  cases x <;> cases y <;> simp_all [word, endV]

private lemma eq_idemp_of_word_nil {x : B} (hx : word x = []) : x = idemp (startV x) := by
  cases x <;> simp [word, startV, idemp] at hx ⊢

private lemma eq_idemp_end_of_word_nil {x : B} (hx : word x = []) : x = idemp (endV x) := by
  cases x <;> simp [word, endV, idemp] at hx ⊢

private lemma findWord_startV_endV (x y z : B) (h : mulTable x y = some z) :
    endV y = startV x ∧ startV z = startV y ∧ endV z = endV x ∧ word z = word y ++ word x := by
  unfold mulTable at h
  split_ifs at h with hxy
  · obtain ⟨hw, hnil⟩ := word_of_findWord_some h
    refine ⟨hxy, ?_, ?_, hw⟩
    · by_cases hy : word y = []
      · have hye : y = idemp (startV y) := eq_idemp_of_word_nil hy
        by_cases hx : word x = []
        · have hz : z = idemp (startV y) := hnil (by simp [hy, hx])
          rw [hz, startV_idemp]
        · rw [hy, List.nil_append] at hw
          have hzx : z = x := B_eq_of_word_ne_nil (by rw [hw]; exact hx) hw
          have hyend : endV y = startV y := by conv_lhs => rw [hye]; exact endV_idemp _
          rw [hzx, ← hxy, hyend]
      · have hhead : (word y).head? = (word z).head? := by
          rw [hw, List.head?_append_of_ne_nil _ hy]
        exact (startV_eq_of_head hy hhead).symm
    · by_cases hx : word x = []
      · have hxe : x = idemp (startV x) := eq_idemp_of_word_nil hx
        by_cases hy : word y = []
        · have hz : z = idemp (startV y) := hnil (by simp [hy, hx])
          have hye : y = idemp (startV y) := eq_idemp_of_word_nil hy
          rw [hz, endV_idemp, hxe, endV_idemp]
          rw [hye, endV_idemp] at hxy
          exact hxy
        · rw [hx, List.append_nil] at hw
          have hzy : z = y := B_eq_of_word_ne_nil (by rw [hw]; exact hy) hw
          have hxend : endV x = startV x := by conv_lhs => rw [hxe]; exact endV_idemp _
          rw [hzy, hxy, ← hxend]
      · have hgl : (word x).getLast? = (word z).getLast? := by
          rw [hw, List.getLast?_append_of_ne_nil _ hx]
        exact (endV_eq_of_getLast hx hgl).symm

private lemma B_ext_start_word {x y : B} (hs : startV x = startV y) (hw : word x = word y) : x = y := by
  have h1 := findWord_word x
  have h2 := findWord_word y
  rw [hs, hw] at h1
  rw [h1] at h2
  exact Option.some.inj h2

private lemma B_ext_end_word {x y : B} (he : endV x = endV y) (hw : word x = word y) : x = y := by
  by_cases h : word x = []
  · rw [eq_idemp_end_of_word_nil h, eq_idemp_end_of_word_nil (hw.symm.trans h), he]
  · exact B_eq_of_word_ne_nil h hw

private lemma mulTable_assoc (x y z : B) :
    (mulTable x y).bind (mulTable · z) = (mulTable y z).bind (mulTable x ·) := by
  by_cases h1 : endV y = startV x ∧ endV z = startV y
  · rcases h1 with ⟨hyx, hzy⟩
    by_cases hinf : word z ++ word y ++ word x <:+: fullWord
    · obtain ⟨s, t, hst⟩ := hinf
      have hinf1 : word y ++ word x <:+: fullWord :=
        ⟨s ++ word z, t, by simpa [List.append_assoc] using hst⟩
      have hinf2 : word z ++ word y <:+: fullWord :=
        ⟨s, word x ++ t, by simpa [List.append_assoc] using hst⟩
      obtain ⟨u, hu⟩ := findWord_isSome_of_infix (startV y) hinf1
      obtain ⟨v, hv⟩ := findWord_isSome_of_infix (startV z) hinf2
      have hxy : mulTable x y = some u := by simp [mulTable, hyx, hu]
      have hyz : mulTable y z = some v := by simp [mulTable, hzy, hv]
      obtain ⟨_, hus, hue, huw⟩ := findWord_startV_endV x y u hxy
      obtain ⟨_, hvs, hve, hvw⟩ := findWord_startV_endV y z v hyz
      rw [hxy, hyz]
      simp [mulTable, hzy, hus, hyx, hve, hvs, huw, hvw, List.append_assoc]
    · have hl : (mulTable x y).bind (mulTable · z) = none := by
        cases hxy : mulTable x y with
        | none => rfl
        | some u =>
          cases huz : mulTable u z with
          | none => simp [hxy, huz]
          | some w =>
            exfalso
            obtain ⟨_, _, _, huw⟩ := findWord_startV_endV x y u hxy
            obtain ⟨_, _, _, hww⟩ := findWord_startV_endV u z w huz
            have hw : word w = word z ++ word y ++ word x := by rw [hww, huw, List.append_assoc]
            exact hinf (hw ▸ word_infix w)
      have hr : (mulTable y z).bind (mulTable x ·) = none := by
        cases hyz : mulTable y z with
        | none => rfl
        | some v =>
          cases hxv : mulTable x v with
          | none => simp [hyz, hxv]
          | some w =>
            exfalso
            obtain ⟨_, _, _, hvw⟩ := findWord_startV_endV y z v hyz
            obtain ⟨_, _, _, hww⟩ := findWord_startV_endV x v w hxv
            have hw : word w = word z ++ word y ++ word x := by rw [hww, hvw]
            exact hinf (hw ▸ word_infix w)
      rw [hl, hr]
  · have hl : (mulTable x y).bind (mulTable · z) = none := by
      cases hxy : mulTable x y with
      | none => rfl
      | some u =>
        cases huz : mulTable u z with
        | none => simp [hxy, huz]
        | some w =>
          obtain ⟨hyx, hus, _, _⟩ := findWord_startV_endV x y u hxy
          obtain ⟨hzu, _, _, _⟩ := findWord_startV_endV u z w huz
          rw [hus] at hzu
          exact (h1 ⟨hyx, hzu⟩).elim
    have hr : (mulTable y z).bind (mulTable x ·) = none := by
      cases hyz : mulTable y z with
      | none => rfl
      | some v =>
        cases hxv : mulTable x v with
        | none => simp [hyz, hxv]
        | some w =>
          obtain ⟨hzy, _, hve, _⟩ := findWord_startV_endV y z v hyz
          obtain ⟨hvx, _, _, _⟩ := findWord_startV_endV x v w hxv
          rw [hve] at hvx
          exact (h1 ⟨hvx, hzy⟩).elim
    rw [hl, hr]

private lemma mulTable_idemp_left (v : Fin 3) (y : B) :
    mulTable (idemp v) y = if endV y = v then some y else none := by
  fin_cases v <;> cases y <;> rfl

private lemma mulTable_idemp_right (x : B) (v : Fin 3) :
    mulTable x (idemp v) = if startV x = v then some x else none := by
  fin_cases v <;> cases x <;> rfl

private lemma mulTable_wordLen (x y z : B) (h : mulTable x y = some z) :
    wordLen z = wordLen x + wordLen y := by
  obtain ⟨_, _, _, hw⟩ := findWord_startV_endV x y z h
  simp [wordLen, hw, add_comm]

private lemma wordLen_le_six (x : B) : wordLen x ≤ 6 := by
  cases x <;> decide

private lemma wordLen_eq_zero_iff (x : B) : wordLen x = 0 ↔ x = .e0 ∨ x = .e1 ∨ x = .e2 := by
  cases x <;> decide

private lemma mulTable_eq_idemp_iff (v : Fin 3) (x y : B) :
    mulTable x y = some (idemp v) ↔ x = idemp v ∧ y = idemp v := by
  constructor
  · intro h
    have hlen := mulTable_wordLen x y (idemp v) h
    have hv0 : wordLen (idemp v) = 0 := by fin_cases v <;> rfl
    rw [hv0] at hlen
    have hx0 : wordLen x = 0 := by omega
    have hy0 : wordLen y = 0 := by omega
    rw [wordLen_eq_zero_iff] at hx0 hy0
    rcases hx0 with rfl | rfl | rfl <;> rcases hy0 with rfl | rfl | rfl <;>
      fin_cases v <;> simp [mulTable, idemp, startV, endV, word, findWord] at h ⊢
  · rintro ⟨rfl, rfl⟩
    fin_cases v <;> rfl

/-! ### 2. The finite-dimensional `ZMod 2`-algebra `A` -/

private structure A : Type where
  coeff : B → ZMod 2

private lemma A.ext_coeff {x y : A} (h : ∀ b, x.coeff b = y.coeff b) : x = y := by
  cases x; cases y; congr; funext b; exact h b

private instance : Zero A := ⟨⟨fun _ => 0⟩⟩
private instance : Add A := ⟨fun x y => ⟨fun b => x.coeff b + y.coeff b⟩⟩
private instance : Neg A := ⟨fun x => ⟨fun b => -x.coeff b⟩⟩
private instance : Sub A := ⟨fun x y => ⟨fun b => x.coeff b - y.coeff b⟩⟩
private instance : SMul (ZMod 2) A := ⟨fun r x => ⟨fun b => r * x.coeff b⟩⟩

private instance : AddCommGroup A where
  add_assoc x y z := by apply A.ext_coeff; intro b; exact add_assoc _ _ _
  zero_add x := by apply A.ext_coeff; intro b; exact zero_add _
  add_zero x := by apply A.ext_coeff; intro b; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by apply A.ext_coeff; intro b; exact neg_add_cancel _
  add_comm x y := by apply A.ext_coeff; intro b; exact add_comm _ _
  sub_eq_add_neg x y := by apply A.ext_coeff; intro b; exact sub_eq_add_neg _ _

private instance : Module (ZMod 2) A where
  one_smul x := by apply A.ext_coeff; intro b; exact one_mul _
  mul_smul r s x := by apply A.ext_coeff; intro b; exact mul_assoc _ _ _
  smul_zero r := by apply A.ext_coeff; intro b; exact mul_zero _
  smul_add r x y := by apply A.ext_coeff; intro b; exact mul_add _ _ _
  add_smul r s x := by apply A.ext_coeff; intro b; exact add_mul _ _ _
  zero_smul x := by apply A.ext_coeff; intro b; exact zero_mul _

private def A.equivFun : A ≃ₗ[ZMod 2] (B → ZMod 2) where
  toFun x := x.coeff
  invFun f := ⟨f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private instance : FiniteDimensional (ZMod 2) A :=
  Module.Finite.equiv A.equivFun.symm

private def bvec (b : B) : A := ⟨fun x => if x = b then 1 else 0⟩

private def E (v : Fin 3) : A := bvec (idemp v)

private def A.oneVal : A := ⟨fun b => if wordLen b = 0 then 1 else 0⟩

private def A.mulVal (x y : A) : A :=
  ⟨fun z => ∑ p : B, ∑ q : B, if mulTable p q = some z then x.coeff p * y.coeff q else 0⟩

private instance : One A := ⟨A.oneVal⟩
private instance : Mul A := ⟨A.mulVal⟩

private lemma coeff_zero (b : B) : (0 : A).coeff b = 0 := rfl
private lemma coeff_add (x y : A) (b : B) : (x + y).coeff b = x.coeff b + y.coeff b := rfl
private lemma coeff_neg (x : A) (b : B) : (-x).coeff b = -x.coeff b := rfl
private lemma coeff_sub (x y : A) (b : B) : (x - y).coeff b = x.coeff b - y.coeff b := rfl
private lemma coeff_smul (r : ZMod 2) (x : A) (b : B) : (r • x).coeff b = r * x.coeff b := rfl
private lemma coeff_bvec (b z : B) : (bvec b).coeff z = if z = b then 1 else 0 := rfl
private lemma coeff_one (b : B) : (1 : A).coeff b = if wordLen b = 0 then 1 else 0 := rfl
private lemma coeff_mul (x y : A) (z : B) :
    (x * y).coeff z = ∑ p : B, ∑ q : B, if mulTable p q = some z then x.coeff p * y.coeff q else 0 :=
  rfl

private lemma coeff_sum {ι : Type*} (s : Finset ι) (f : ι → A) (b : B) :
    (∑ i ∈ s, f i).coeff b = ∑ i ∈ s, (f i).coeff b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, coeff_add, ih]

private lemma eq_sum_bvec (x : A) : x = ∑ b : B, x.coeff b • bvec b := by
  apply A.ext_coeff; intro z
  simp [coeff_sum, coeff_smul, coeff_bvec]

private lemma bvec_mul_bvec (p q : B) :
    bvec p * bvec q = match mulTable p q with | some z => bvec z | none => 0 := by
  apply A.ext_coeff; intro z
  rw [coeff_mul]
  simp only [coeff_bvec]
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · cases h : mulTable p q <;> simp [coeff_zero, coeff_bvec, eq_comm]
    · intro q' _ hq'; simp [hq']
    · intro hq; exact (hq (Finset.mem_univ q)).elim
  · intro p' _ hp'; simp [hp']
  · intro hp; exact (hp (Finset.mem_univ p)).elim

private lemma mul_assoc_A (x y z : A) : (x * y) * z = x * (y * z) := by
  apply A.ext_coeff; intro w
  simp only [coeff_mul]
  have lhs_eq :
      (∑ u : B, ∑ r : B,
        if mulTable u r = some w then
          (∑ p : B, ∑ q : B, if mulTable p q = some u then x.coeff p * y.coeff q else 0) * z.coeff r
        else 0) =
      ∑ p : B, ∑ q : B, ∑ r : B,
        if (mulTable p q).bind (mulTable · r) = some w then
          x.coeff p * y.coeff q * z.coeff r
        else 0 := by
    calc
      (∑ u : B, ∑ r : B,
          if mulTable u r = some w then
            (∑ p : B, ∑ q : B, if mulTable p q = some u then x.coeff p * y.coeff q else 0) * z.coeff r
          else 0)
        = ∑ u : B, ∑ r : B, ∑ p : B, ∑ q : B,
            if mulTable u r = some w ∧ mulTable p q = some u then
              x.coeff p * y.coeff q * z.coeff r
            else 0 := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun r _ => ?_
          by_cases hur : mulTable u r = some w
          · simp only [hur, true_and, if_true, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            split_ifs <;> simp
          · simp [hur]
      _ = ∑ p : B, ∑ q : B, ∑ r : B, ∑ u : B,
            if mulTable u r = some w ∧ mulTable p q = some u then
              x.coeff p * y.coeff q * z.coeff r
            else 0 := by
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = ∑ p : B, ∑ q : B, ∑ r : B,
            if (mulTable p q).bind (mulTable · r) = some w then
              x.coeff p * y.coeff q * z.coeff r
            else 0 := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
            Finset.sum_congr rfl fun r _ => ?_
          cases hpq : mulTable p q with
          | none => simp
          | some u0 =>
            rw [Finset.sum_eq_single u0]
            · simp
            · intro u _ hu; simp [Ne.symm hu]
            · intro hu; exact (hu (Finset.mem_univ u0)).elim
  have rhs_eq :
      (∑ p : B, ∑ v : B,
        if mulTable p v = some w then
          x.coeff p * (∑ q : B, ∑ r : B, if mulTable q r = some v then y.coeff q * z.coeff r else 0)
        else 0) =
      ∑ p : B, ∑ q : B, ∑ r : B,
        if (mulTable q r).bind (mulTable p ·) = some w then
          x.coeff p * (y.coeff q * z.coeff r)
        else 0 := by
    calc
      (∑ p : B, ∑ v : B,
          if mulTable p v = some w then
            x.coeff p * (∑ q : B, ∑ r : B, if mulTable q r = some v then y.coeff q * z.coeff r else 0)
          else 0)
        = ∑ p : B, ∑ v : B, ∑ q : B, ∑ r : B,
            if mulTable p v = some w ∧ mulTable q r = some v then
              x.coeff p * (y.coeff q * z.coeff r)
            else 0 := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun v _ => ?_
          by_cases hpv : mulTable p v = some w
          · simp only [hpv, true_and, if_true, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
            split_ifs <;> simp
          · simp [hpv]
      _ = ∑ p : B, ∑ q : B, ∑ r : B, ∑ v : B,
            if mulTable p v = some w ∧ mulTable q r = some v then
              x.coeff p * (y.coeff q * z.coeff r)
            else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
      _ = ∑ p : B, ∑ q : B, ∑ r : B,
            if (mulTable q r).bind (mulTable p ·) = some w then
              x.coeff p * (y.coeff q * z.coeff r)
            else 0 := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
            Finset.sum_congr rfl fun r _ => ?_
          cases hqr : mulTable q r with
          | none => simp
          | some v0 =>
            rw [Finset.sum_eq_single v0]
            · simp
            · intro v _ hv; simp [Ne.symm hv]
            · intro hv; exact (hv (Finset.mem_univ v0)).elim
  rw [lhs_eq, rhs_eq]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => ?_
  rw [mulTable_assoc p q r, mul_assoc]

private lemma one_mul_A (x : A) : (1 : A) * x = x := by
  apply A.ext_coeff; intro z
  rw [coeff_mul]
  have h1 : ∀ p q : B, (if mulTable p q = some z then (1 : A).coeff p * x.coeff q else 0) =
      if p = idemp (endV z) ∧ q = z then x.coeff z else 0 := by
    intro p q
    have hdec : (mulTable p q = some z ∧ wordLen p = 0) ↔ (p = idemp (endV z) ∧ q = z) := by
      constructor
      · rintro ⟨hm, hp0⟩
        rw [wordLen_eq_zero_iff] at hp0
        rcases hp0 with rfl | rfl | rfl
        · rw [show B.e0 = idemp 0 from rfl, mulTable_idemp_left] at hm
          split_ifs at hm with hq; cases hm; exact ⟨by simp [hq, idemp], rfl⟩
        · rw [show B.e1 = idemp 1 from rfl, mulTable_idemp_left] at hm
          split_ifs at hm with hq; cases hm; exact ⟨by simp [hq, idemp], rfl⟩
        · rw [show B.e2 = idemp 2 from rfl, mulTable_idemp_left] at hm
          split_ifs at hm with hq; cases hm; exact ⟨by simp [hq, idemp], rfl⟩
      · rintro ⟨hp, hq⟩
        subst hp; subst hq
        exact ⟨by rw [mulTable_idemp_left, if_pos rfl], by cases q <;> rfl⟩
    by_cases h : p = idemp (endV z) ∧ q = z
    · have h' := hdec.mpr h
      rcases h with ⟨rfl, rfl⟩
      simp [h'.1, h'.2, coeff_one]
    · have h' : ¬ (mulTable p q = some z ∧ wordLen p = 0) := fun hc => h (hdec.mp hc)
      simp only [h, if_false, coeff_one]
      split_ifs with h1 h2
      · exact (h' ⟨h1, h2⟩).elim
      · simp
      · rfl
  simp_rw [h1]
  rw [Finset.sum_eq_single (idemp (endV z))]
  · rw [Finset.sum_eq_single z]
    · simp
    · intro q _ hq; simp [hq]
    · intro hz; exact (hz (Finset.mem_univ z)).elim
  · intro p _ hp; simp [hp]
  · intro hp; exact (hp (Finset.mem_univ _)).elim

private lemma mul_one_A (x : A) : x * (1 : A) = x := by
  apply A.ext_coeff; intro z
  rw [coeff_mul]
  have h1 : ∀ p q : B, (if mulTable p q = some z then x.coeff p * (1 : A).coeff q else 0) =
      if p = z ∧ q = idemp (startV z) then x.coeff z else 0 := by
    intro p q
    have hdec : (mulTable p q = some z ∧ wordLen q = 0) ↔ (p = z ∧ q = idemp (startV z)) := by
      constructor
      · rintro ⟨hm, hq0⟩
        rw [wordLen_eq_zero_iff] at hq0
        rcases hq0 with rfl | rfl | rfl
        · rw [show B.e0 = idemp 0 from rfl, mulTable_idemp_right] at hm
          split_ifs at hm with hp; cases hm; exact ⟨rfl, by simp [hp, idemp]⟩
        · rw [show B.e1 = idemp 1 from rfl, mulTable_idemp_right] at hm
          split_ifs at hm with hp; cases hm; exact ⟨rfl, by simp [hp, idemp]⟩
        · rw [show B.e2 = idemp 2 from rfl, mulTable_idemp_right] at hm
          split_ifs at hm with hp; cases hm; exact ⟨rfl, by simp [hp, idemp]⟩
      · rintro ⟨hp, hq⟩
        subst hp; subst hq
        exact ⟨by rw [mulTable_idemp_right, if_pos rfl], by cases p <;> rfl⟩
    by_cases h : p = z ∧ q = idemp (startV z)
    · have h' := hdec.mpr h
      rcases h with ⟨rfl, rfl⟩
      simp [h'.1, h'.2, coeff_one]
    · have h' : ¬ (mulTable p q = some z ∧ wordLen q = 0) := fun hc => h (hdec.mp hc)
      simp only [h, if_false, coeff_one]
      split_ifs with h1 h2
      · exact (h' ⟨h1, h2⟩).elim
      · simp
      · rfl
  simp_rw [h1]
  rw [Finset.sum_eq_single z]
  · rw [Finset.sum_eq_single (idemp (startV z))]
    · simp
    · intro q _ hq; simp [hq]
    · intro hq; exact (hq (Finset.mem_univ _)).elim
  · intro p _ hp; simp [hp]
  · intro hp; exact (hp (Finset.mem_univ _)).elim

private lemma left_distrib_A (x y z : A) : x * (y + z) = x * y + x * z := by
  apply A.ext_coeff; intro w
  simp only [coeff_mul, coeff_add, mul_add]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> simp

private lemma right_distrib_A (x y z : A) : (x + y) * z = x * z + y * z := by
  apply A.ext_coeff; intro w
  simp only [coeff_mul, coeff_add, add_mul]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> simp

private lemma zero_mul_A (x : A) : (0 : A) * x = 0 := by
  apply A.ext_coeff; intro w; simp [coeff_mul, coeff_zero]

private lemma mul_zero_A (x : A) : x * (0 : A) = 0 := by
  apply A.ext_coeff; intro w; simp [coeff_mul, coeff_zero]

private instance : Ring A where
  mul_assoc := mul_assoc_A
  one_mul := one_mul_A
  mul_one := mul_one_A
  left_distrib := left_distrib_A
  right_distrib := right_distrib_A
  zero_mul := zero_mul_A
  mul_zero := mul_zero_A

private lemma smul_mul_A (r : ZMod 2) (x y : A) : (r • x) * y = r • (x * y) := by
  apply A.ext_coeff; intro w
  simp only [coeff_mul, coeff_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> ring

private lemma mul_smul_A (r : ZMod 2) (x y : A) : x * (r • y) = r • (x * y) := by
  apply A.ext_coeff; intro w
  simp only [coeff_mul, coeff_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> ring

private instance : Algebra (ZMod 2) A :=
  Algebra.ofModule smul_mul_A mul_smul_A

/-! ### 3. Idempotent properties and projective summands `P v = A * E v` -/

private lemma E_sum : E 0 + E 1 + E 2 = (1 : A) := by
  apply A.ext_coeff; intro b
  have : ((E 0 + E 1 + E 2).coeff b = (1 : A).coeff b) := by
    cases b <;> decide
  exact this

private lemma E_mul_E (u v : Fin 3) : E u * E v = if u = v then E u else 0 := by
  rw [E, E, bvec_mul_bvec, mulTable_idemp_left]
  have h : endV (idemp v) = v := by fin_cases v <;> rfl
  rw [h]
  by_cases huv : u = v
  · subst huv; simp [E]
  · simp [huv, eq_comm]

private lemma coeff_mul_E (x : A) (v : Fin 3) (z : B) :
    (x * E v).coeff z = if startV z = v then x.coeff z else 0 := by
  rw [coeff_mul]
  have h1 : ∀ p q : B, (if mulTable p q = some z then x.coeff p * (E v).coeff q else 0) =
      if p = z ∧ q = idemp v ∧ startV z = v then x.coeff z else 0 := by
    intro p q
    simp only [E, coeff_bvec]
    by_cases hq : q = idemp v
    · subst hq
      rw [mulTable_idemp_right]
      by_cases hs : startV p = v
      · simp only [hs, if_true, mul_one]
        by_cases hpz : p = z
        · subst hpz; simp [hs]
        · simp [hpz]
      · simp only [hs, if_false, reduceCtorEq, mul_one]
        by_cases hpz : p = z
        · subst hpz; simp [hs]
        · simp [hpz]
    · simp [hq]
  simp_rw [h1]
  rw [Finset.sum_eq_single z]
  · rw [Finset.sum_eq_single (idemp v)]
    · simp
    · intro q _ hq; simp [hq]
    · intro hq; exact (hq (Finset.mem_univ _)).elim
  · intro p _ hp; simp [hp]
  · intro hp; exact (hp (Finset.mem_univ _)).elim

private lemma coeff_E_mul (v : Fin 3) (x : A) (z : B) :
    (E v * x).coeff z = if endV z = v then x.coeff z else 0 := by
  rw [coeff_mul]
  have h1 : ∀ p q : B, (if mulTable p q = some z then (E v).coeff p * x.coeff q else 0) =
      if p = idemp v ∧ q = z ∧ endV z = v then x.coeff z else 0 := by
    intro p q
    simp only [E, coeff_bvec]
    by_cases hp : p = idemp v
    · subst hp
      rw [mulTable_idemp_left]
      by_cases he : endV q = v
      · simp only [he, if_true, one_mul]
        by_cases hqz : q = z
        · subst hqz; simp [he]
        · simp [hqz]
      · simp only [he, if_false, reduceCtorEq, one_mul]
        by_cases hqz : q = z
        · subst hqz; simp [he]
        · simp [hqz]
    · simp [hp]
  simp_rw [h1]
  rw [Finset.sum_eq_single (idemp v)]
  · rw [Finset.sum_eq_single z]
    · simp
    · intro q _ hq; simp [hq]
    · intro hq; exact (hq (Finset.mem_univ _)).elim
  · intro p _ hp; simp [hp]
  · intro hp; exact (hp (Finset.mem_univ _)).elim

private lemma coeff_mul_idemp_eq (x y : A) (v : Fin 3) :
    (x * y).coeff (idemp v) = x.coeff (idemp v) * y.coeff (idemp v) := by
  rw [coeff_mul]
  simp_rw [mulTable_eq_idemp_iff]
  rw [Finset.sum_eq_single (idemp v)]
  · rw [Finset.sum_eq_single (idemp v)]
    · simp
    · intro q _ hq; simp [hq]
    · intro hq; exact (hq (Finset.mem_univ _)).elim
  · intro p _ hp; simp [hp]
  · intro hp; exact (hp (Finset.mem_univ _)).elim

/-- The projective indecomposable left ideal `P v = A * E v`. -/
private def P (v : Fin 3) : Submodule A A where
  carrier := {x : A | x * E v = x}
  add_mem' {x y} hx hy := by show (x + y) * E v = x + y; rw [add_mul, hx, hy]
  zero_mem' := by show (0 : A) * E v = 0; rw [zero_mul]
  smul_mem' a {x} hx := by show (a * x) * E v = a * x; rw [mul_assoc, hx]

private lemma mem_P_iff (v : Fin 3) (x : A) : x ∈ P v ↔ ∀ z : B, startV z ≠ v → x.coeff z = 0 := by
  change x * E v = x ↔ _
  constructor
  · intro hx z hz
    have := congrArg (fun a : A => a.coeff z) hx
    rw [coeff_mul_E, if_neg hz] at this
    exact this.symm
  · intro h
    apply A.ext_coeff; intro z
    rw [coeff_mul_E]
    split_ifs with hs
    · rfl
    · exact (h z hs).symm

private def projP (v : Fin 3) : A →ₗ[A] P v where
  toFun x := ⟨x * E v, by
    change (x * E v) * E v = x * E v
    rw [mul_assoc, E_mul_E, if_pos rfl]⟩
  map_add' x y := Subtype.ext (add_mul x y (E v))
  map_smul' a x := Subtype.ext (mul_assoc a x (E v))

private lemma projP_comp_subtype (v : Fin 3) : (projP v).comp (P v).subtype = LinearMap.id := by
  ext x
  exact x.2

private instance instProjectiveP (v : Fin 3) : Module.Projective A (P v) :=
  Module.Projective.of_split (P v).subtype (projP v) (projP_comp_subtype v)

private lemma E_mem_P (v : Fin 3) : E v ∈ P v := by
  change E v * E v = E v
  rw [E_mul_E, if_pos rfl]

private lemma bvec_mem_P (v : Fin 3) (b : B) (hb : startV b = v) : bvec b ∈ P v := by
  rw [mem_P_iff]
  intro z hz
  rw [coeff_bvec]
  split_ifs with h
  · subst h; exact (hz hb).elim
  · rfl

/-! ### 4. Injectivity of `DualA (ZMod 2) A` and of `P 0` -/

private lemma dualA_injective : Module.Injective A (DualA (ZMod 2) A) := by
  constructor
  intro X Y _ _ _ _ f hf g
  letI : Module (ZMod 2) X := Module.compHom X (algebraMap (ZMod 2) A)
  letI : Module (ZMod 2) Y := Module.compHom Y (algebraMap (ZMod 2) A)
  letI : IsScalarTower (ZMod 2) A X := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : IsScalarTower (ZMod 2) A Y := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let fK : X →ₗ[ZMod 2] Y := f.restrictScalars (ZMod 2)
  have hfK : Function.Injective fK := hf
  obtain ⟨Ksub, hK⟩ := Submodule.exists_isCompl (LinearMap.range fK)
  let proj : Y →ₗ[ZMod 2] LinearMap.range fK := Submodule.linearProjOfIsCompl _ Ksub hK
  let e : X ≃ₗ[ZMod 2] LinearMap.range fK := LinearEquiv.ofInjective fK hfK
  let g0 : X →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => (g x).toLin 1
      map_add' := fun x₁ x₂ => by
        have := map_add g x₁ x₂
        change (g (x₁ + x₂)).toLin 1 = (g x₁).toLin 1 + (g x₂).toLin 1
        rw [this]; rfl
      map_smul' := fun r x => by
        change (g (r • x)).toLin 1 = r * (g x).toLin 1
        have h1 : r • x = (algebraMap (ZMod 2) A r) • x := (algebraMap_smul A r x).symm
        rw [h1, map_smul]
        change (g x).toLin (1 * algebraMap (ZMod 2) A r) = r * (g x).toLin 1
        rw [one_mul, Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul] }
  let h0 : Y →ₗ[ZMod 2] ZMod 2 := g0.comp (e.symm.toLinearMap.comp proj)
  refine ⟨{
    toFun := fun y =>
      { toFun := fun a => h0 (a • y)
        map_add' := fun a b => by rw [add_smul, map_add]
        map_smul' := fun r a => by
          rw [smul_assoc, map_smul]; rfl }
    map_add' := fun y₁ y₂ => by
      change (LinearMap.mk _ _ : A →ₗ[ZMod 2] ZMod 2) = _
      ext a
      change h0 (a • (y₁ + y₂)) = h0 (a • y₁) + h0 (a • y₂)
      rw [smul_add, map_add]
    map_smul' := fun b y => by
      change (LinearMap.mk _ _ : A →ₗ[ZMod 2] ZMod 2) = _
      ext a
      change h0 (a • (b • y)) = h0 ((a * b) • y)
      rw [mul_smul]
  }, ?_⟩
  intro x
  change (LinearMap.mk _ _ : A →ₗ[ZMod 2] ZMod 2) = (g x).toLin
  ext a
  change h0 (a • f x) = (g x).toLin a
  have hmem : a • f x = fK (a • x) := by
    change a • f x = f (a • x)
    rw [map_smul]
  have hproj : proj (fK (a • x)) = ⟨fK (a • x), ⟨a • x, rfl⟩⟩ :=
    Submodule.linearProjOfIsCompl_apply_left hK ⟨fK (a • x), ⟨a • x, rfl⟩⟩
  have he : e.symm ⟨fK (a • x), ⟨a • x, rfl⟩⟩ = a • x :=
    e.symm_apply_apply (a • x)
  change g0 (e.symm (proj (a • f x))) = (g x).toLin a
  rw [hmem, hproj, he]
  change (g (a • x)).toLin 1 = (g x).toLin a
  rw [map_smul]
  change (g x).toLin (1 * a) = (g x).toLin a
  rw [one_mul]

private def compSuffix : B → B
  | .e0 => .abcdce
  | .a => .bcdce
  | .ab => .cdce
  | .abc => .dce
  | .abcd => .ce
  | .abcdc => .e
  | .abcdce => .e0
  | _ => .e0

private lemma compSuffix_unique (r p q₁ q₂ : B)
    (h1 : mulTable r q₁ = some p) (h2 : mulTable r q₂ = some p) : q₁ = q₂ := by
  obtain ⟨he1, _, _, hw1⟩ := findWord_startV_endV r q₁ p h1
  obtain ⟨he2, _, _, hw2⟩ := findWord_startV_endV r q₂ p h2
  have hw : word q₁ = word q₂ := List.append_cancel_right (hw1.symm.trans hw2)
  exact B_ext_end_word (he1.trans he2.symm) hw

private lemma mulTable_left_unique (p₁ p₂ u q : B)
    (h1 : mulTable p₁ u = some q) (h2 : mulTable p₂ u = some q) : p₁ = p₂ := by
  obtain ⟨hs1, _, _, hw1⟩ := findWord_startV_endV p₁ u q h1
  obtain ⟨hs2, _, _, hw2⟩ := findWord_startV_endV p₂ u q h2
  have hw : word p₁ = word p₂ := List.append_cancel_left (hw1.symm.trans hw2)
  exact B_ext_start_word (hs1.symm.trans hs2) hw

private lemma compSuffix_pairing (p q : B) (hp : startV p = 0) (hq : startV q = 0) :
    mulTable (compSuffix p) q = some .abcdce ↔ p = q := by
  have hp0 : p = .e0 ∨ p = .a ∨ p = .ab ∨ p = .abc ∨ p = .abcd ∨ p = .abcdc ∨ p = .abcdce := by
    cases p <;> simp [startV] at hp ⊢
  have hq0 : q = .e0 ∨ q = .a ∨ q = .ab ∨ q = .abc ∨ q = .abcd ∨ q = .abcdc ∨ q = .abcdce := by
    cases q <;> simp [startV] at hq ⊢
  rcases hp0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hq0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma compSuffix_mul_aux (r p : B) (hp : startV p = 0) :
    (∀ z : B, mulTable (compSuffix p) r = some z →
      ∃ q : B, startV q = 0 ∧ mulTable r q = some p ∧ compSuffix q = z) ∧
    (∀ q : B, startV q = 0 → mulTable r q = some p →
      mulTable (compSuffix p) r = some (compSuffix q)) := by
  have hp0 : p = .e0 ∨ p = .a ∨ p = .ab ∨ p = .abc ∨ p = .abcd ∨ p = .abcdc ∨ p = .abcdce := by
    cases p <;> simp [startV] at hp ⊢
  constructor
  · intro z hz
    have hcheck : ∀ r' : B, ∀ p' : B,
        (p' = .e0 ∨ p' = .a ∨ p' = .ab ∨ p' = .abc ∨ p' = .abcd ∨ p' = .abcdc ∨ p' = .abcdce) →
        (match mulTable (compSuffix p') r' with
         | none => true
         | some z' => ([B.e0, .a, .ab, .abc, .abcd, .abcdc, .abcdce].any
             fun q' => (mulTable r' q' == some p') && (compSuffix q' == z'))) = true := by
      intro r' p' hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases r' <;> decide
    have hc := hcheck r p hp0
    rw [hz] at hc
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨q', hq'mem, hrq', hcq'⟩ := hc
    have hq'0 : startV q' = 0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'mem
      rcases hq'mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    exact ⟨q', hq'0, hrq', hcq'⟩
  · intro q hq hrq
    have hq0 : q = .e0 ∨ q = .a ∨ q = .ab ∨ q = .abc ∨ q = .abcd ∨ q = .abcdc ∨ q = .abcdce := by
      cases q <;> simp [startV] at hq ⊢
    have h1 := (compSuffix_pairing p p hp hp).mpr rfl
    have h2 : (mulTable (compSuffix p) r).bind (mulTable · q) = some .abcdce := by
      rw [mulTable_assoc, hrq]; exact h1
    cases hcr : mulTable (compSuffix p) r with
    | none => rw [hcr] at h2; cases h2
    | some z =>
      rw [hcr] at h2
      have h3 := (compSuffix_pairing q q hq hq).mpr rfl
      have hzq : z = compSuffix q := mulTable_left_unique z (compSuffix q) q .abcdce h2 h3
      rw [hzq]

private lemma compSuffix_mul (r p z : B) (hp : startV p = 0) :
    mulTable (compSuffix p) r = some z ↔
      ∃ q : B, startV q = 0 ∧ mulTable r q = some p ∧ compSuffix q = z := by
  constructor
  · exact (compSuffix_mul_aux r p hp).1 z
  · rintro ⟨q, hq, hrq, rfl⟩
    exact (compSuffix_mul_aux r p hp).2 q hq hrq

private noncomputable def iotaP0 : P 0 →ₗ[A] DualA (ZMod 2) A where
  toFun u :=
    { toFun := fun x => (x * u.1).coeff .abcdce
      map_add' := fun x y => by rw [add_mul, coeff_add]
      map_smul' := fun r x => by rw [smul_mul_A, coeff_smul]; rfl }
  map_add' u v := by
    change (LinearMap.mk _ _ : A →ₗ[ZMod 2] ZMod 2) = _
    ext x
    change (x * (u.1 + v.1)).coeff .abcdce = (x * u.1).coeff .abcdce + (x * v.1).coeff .abcdce
    rw [mul_add, coeff_add]
  map_smul' a u := by
    change (LinearMap.mk _ _ : A →ₗ[ZMod 2] ZMod 2) = _
    ext x
    change (x * (a * u.1)).coeff .abcdce = ((x * a) * u.1).coeff .abcdce
    rw [mul_assoc]

private noncomputable def piP0 : DualA (ZMod 2) A →ₗ[A] P 0 where
  toFun φ :=
    ⟨⟨fun b => if startV b = 0 then φ.toLin (bvec (compSuffix b)) else 0⟩, by
      rw [mem_P_iff]
      intro z hz
      change (if startV z = 0 then φ.toLin (bvec (compSuffix z)) else 0) = 0
      simp [hz]⟩
  map_add' φ ψ := by
    apply Subtype.ext; apply A.ext_coeff; intro b
    change (if startV b = 0 then (φ + ψ).toLin (bvec (compSuffix b)) else 0) =
      (if startV b = 0 then φ.toLin (bvec (compSuffix b)) else 0) +
      (if startV b = 0 then ψ.toLin (bvec (compSuffix b)) else 0)
    by_cases hb : startV b = 0
    · simp only [hb, if_true]; rfl
    · simp only [hb, if_false, add_zero]
  map_smul' a φ := by
    apply Subtype.ext; apply A.ext_coeff; intro p
    change (if startV p = 0 then φ.toLin (bvec (compSuffix p) * a) else 0) =
      (a * ⟨fun b => if startV b = 0 then φ.toLin (bvec (compSuffix b)) else 0⟩).coeff p
    by_cases hp : startV p = 0
    · simp only [hp, if_true, coeff_mul]
      conv_lhs => rw [eq_sum_bvec a]
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_smul_comm, map_smul, smul_eq_mul, bvec_mul_bvec]
      have hrhs :
          (∑ q : B, if mulTable r q = some p then
              a.coeff r * (if startV q = 0 then φ.toLin (bvec (compSuffix q)) else 0)
            else 0) =
          a.coeff r *
            (match mulTable (compSuffix p) r with
             | some z => φ.toLin (bvec z)
             | none => 0) := by
        cases hcr : mulTable (compSuffix p) r with
        | none =>
          rw [mul_zero]
          refine Finset.sum_eq_zero fun q _ => ?_
          split_ifs with hrq hq0
          · have hc := (compSuffix_mul r p (compSuffix q) hp).mpr ⟨q, hq0, hrq, rfl⟩
            rw [hcr] at hc; cases hc
          · simp
          · rfl
        | some z =>
          obtain ⟨q0, hq0, hrq0, hcq0⟩ := (compSuffix_mul r p z hp).mp hcr
          rw [Finset.sum_eq_single q0]
          · simp [hrq0, hq0, hcq0]
          · intro q _ hqq0
            split_ifs with hrq hq0'
            · exact (hqq0 (compSuffix_unique r p q q0 hrq hrq0)).elim
            · simp
            · rfl
          · intro hq0'; exact (hq0' (Finset.mem_univ q0)).elim
      rw [hrhs]
      cases mulTable (compSuffix p) r <;> simp
    · simp only [hp, if_false, coeff_mul]
      symm
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun q _ => ?_
      split_ifs with hrq hq0
      · have : startV p = 0 := (findWord_startV_endV r q p hrq).2.1.trans hq0
        exact (hp this).elim
      · simp
      · rfl

private lemma piP0_comp_iotaP0 : piP0.comp iotaP0 = LinearMap.id := by
  apply LinearMap.ext; intro u; apply Subtype.ext; apply A.ext_coeff; intro p
  change (if startV p = 0 then (bvec (compSuffix p) * u.1).coeff .abcdce else 0) = u.1.coeff p
  by_cases hp : startV p = 0
  · simp only [hp, if_true, coeff_mul, coeff_bvec]
    rw [Finset.sum_eq_single (compSuffix p)]
    · rw [Finset.sum_eq_single p]
      · have hpair := (compSuffix_pairing p p hp hp).mpr rfl
        simp [hpair]
      · intro q _ hqp
        by_cases hmul : mulTable (compSuffix p) q = some .abcdce
        · rw [if_pos hmul, if_pos rfl, one_mul]
          by_cases hq0 : startV q = 0
          · exact (hqp ((compSuffix_pairing p q hp hq0).mp hmul).symm).elim
          · exact (mem_P_iff 0 u.1).mp u.2 q hq0
        · rw [if_neg hmul]
      · intro hp'; exact (hp' (Finset.mem_univ p)).elim
    · intro r _ hr; simp [hr]
    · intro hr; exact (hr (Finset.mem_univ _)).elim
  · simp only [hp, if_false]
    exact ((mem_P_iff 0 u.1).mp u.2 p hp).symm

private lemma injective_of_retract {R M N : Type} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [hN : Module.Injective R N]
    (i : M →ₗ[R] N) (p : N →ₗ[R] M) (hp : p.comp i = LinearMap.id) :
    Module.Injective R M := by
  constructor
  intro X Y _ _ _ _ f hf g
  obtain ⟨h, hh⟩ := hN.out f hf (i.comp g)
  refine ⟨p.comp h, ?_⟩
  intro x
  change p (h (f x)) = g x
  rw [hh x]
  exact LinearMap.congr_fun hp (g x)

private instance instInjectiveP0 : Module.Injective A (P 0) :=
  haveI : Module.Injective A (DualA (ZMod 2) A) := dualA_injective
  injective_of_retract iotaP0 piP0 piP0_comp_iotaP0

/-! ### 5. `DomDimGE A 1 A` via `A ↪ (Fin 6 → P 0)` -/

private def U6 : Fin 6 → B
  | 0 => .e0
  | 1 => .a
  | 2 => .ab
  | 3 => .abc
  | 4 => .abcd
  | 5 => .abcdc

private lemma U6_startV (i : Fin 6) : startV (U6 i) = 0 := by
  fin_cases i <;> rfl

private lemma U6_covers (p : B) : ∃ i : Fin 6, ∃ q : B, mulTable p (U6 i) = some q := by
  revert p; decide



private def embedA : A →ₗ[A] (Fin 6 → P 0) where
  toFun x i := ⟨x * bvec (U6 i), by
    have hmem : bvec (U6 i) ∈ P 0 := bvec_mem_P 0 (U6 i) (U6_startV i)
    exact (P 0).smul_mem x hmem⟩
  map_add' x y := by funext i; apply Subtype.ext; exact add_mul x y (bvec (U6 i))
  map_smul' a x := by funext i; apply Subtype.ext; exact mul_assoc a x (bvec (U6 i))

private lemma embedA_injective : Function.Injective embedA := by
  intro x y hxy
  apply A.ext_coeff; intro p
  obtain ⟨i, q, hpq⟩ := U6_covers p
  have h1 : (embedA x i).1.coeff q = (embedA y i).1.coeff q :=
    congrArg (fun f : Fin 6 → P 0 => (f i).1.coeff q) hxy
  change (x * bvec (U6 i)).coeff q = (y * bvec (U6 i)).coeff q at h1
  have heval : ∀ a : A, (a * bvec (U6 i)).coeff q = a.coeff p := by
    intro a
    rw [coeff_mul]
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single (U6 i)]
      · simp [hpq, coeff_bvec]
      · intro r _ hr; simp [coeff_bvec, hr]
      · intro hr; exact (hr (Finset.mem_univ _)).elim
    · intro p' _ hp'
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hr : r = U6 i
      · subst hr
        split_ifs with hm
        · exact (hp' (mulTable_left_unique p' p (U6 i) q hm hpq)).elim
        · rfl
      · simp [coeff_bvec, hr]
    · intro hp'; exact (hp' (Finset.mem_univ p)).elim
  rw [heval x, heval y] at h1
  exact h1

private lemma injective_pi_fin {R : Type} [Ring R] {M : Type} [AddCommGroup M] [Module R M]
    [hM : Module.Injective R M] (n : ℕ) : Module.Injective R (Fin n → M) := by
  constructor
  intro X Y _ _ _ _ f hf g
  have hcoord : ∀ i : Fin n, ∃ h : Y →ₗ[R] M, ∀ x, h (f x) = g x i := fun i =>
    hM.out f hf ((LinearMap.proj i).comp g)
  choose h hh using hcoord
  refine ⟨LinearMap.pi h, ?_⟩
  intro x; funext i
  exact hh i x

private instance instProjectiveFin6P0 : Module.Projective A (Fin 6 → P 0) := by
  have : Module.Projective A (Fin 6 → A) := Module.Projective.of_basis (Pi.basisFun A (Fin 6))
  let i : (Fin 6 → P 0) →ₗ[A] (Fin 6 → A) :=
    { toFun := fun x k => (x k).1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let s : (Fin 6 → A) →ₗ[A] (Fin 6 → P 0) :=
    { toFun := fun y k => projP 0 (y k)
      map_add' := fun y₁ y₂ => by funext k; exact map_add (projP 0) (y₁ k) (y₂ k)
      map_smul' := fun a y => by funext k; exact map_smul (projP 0) a (y k) }
  refine Module.Projective.of_split i s ?_
  apply LinearMap.ext; intro x; funext k
  exact Subtype.ext (x k).2

private lemma domDimGE_one : DomDimGE A 1 (ModuleCat.of A A) := by
  refine ⟨ModuleCat.of A (Fin 6 → P 0), ModuleCat.ofHom embedA, ?_, ?_, ?_, trivial⟩
  · exact instProjectiveFin6P0
  · exact injective_pi_fin 6
  · exact embedA_injective

/-! ### 6. Simple left `A`-modules `S v`, classification, and `Hom(S v, A)` -/

private structure S (v : Fin 3) : Type where
  val : ZMod 2

private lemma S.ext_val {v : Fin 3} {x y : S v} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private instance (v : Fin 3) : Zero (S v) := ⟨⟨0⟩⟩
private instance (v : Fin 3) : Add (S v) := ⟨fun x y => ⟨x.val + y.val⟩⟩
private instance (v : Fin 3) : Neg (S v) := ⟨fun x => ⟨-x.val⟩⟩
private instance (v : Fin 3) : Sub (S v) := ⟨fun x y => ⟨x.val - y.val⟩⟩

private instance (v : Fin 3) : AddCommGroup (S v) where
  add_assoc x y z := by apply S.ext_val; exact add_assoc _ _ _
  zero_add x := by apply S.ext_val; exact zero_add _
  add_zero x := by apply S.ext_val; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by apply S.ext_val; exact neg_add_cancel _
  add_comm x y := by apply S.ext_val; exact add_comm _ _
  sub_eq_add_neg x y := by apply S.ext_val; exact sub_eq_add_neg _ _

private instance (v : Fin 3) : Module A (S v) where
  smul a x := ⟨a.coeff (idemp v) * x.val⟩
  one_smul x := by
    apply S.ext_val
    change (1 : A).coeff (idemp v) * x.val = x.val
    have h0 : wordLen (idemp v) = 0 := by fin_cases v <;> rfl
    simp [coeff_one, h0]
  mul_smul a b x := by
    apply S.ext_val
    change (a * b).coeff (idemp v) * x.val = a.coeff (idemp v) * (b.coeff (idemp v) * x.val)
    rw [coeff_mul_idemp_eq, mul_assoc]
  smul_zero a := by apply S.ext_val; exact mul_zero _
  smul_add a x y := by apply S.ext_val; exact mul_add _ _ _
  add_smul a b x := by apply S.ext_val; exact add_mul _ _ _
  zero_smul x := by apply S.ext_val; exact zero_mul _

private lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

private instance instIsSimpleS (v : Fin 3) : IsSimpleModule A (S v) := by
  haveI : Nontrivial (Submodule A (S v)) :=
    ⟨⟨⊥, ⊤, fun h => by
      have h1 : (⟨1⟩ : S v) ∈ (⊥ : Submodule A (S v)) := by rw [h]; trivial
      exact one_ne_zero (congrArg S.val h1)⟩⟩
  haveI : IsSimpleOrder (Submodule A (S v)) := ⟨fun N => by
    by_cases h : (⟨1⟩ : S v) ∈ N
    · right
      rw [eq_top_iff]
      intro x _
      rcases zmod2_cases x.val with h0 | h1
      · have : x = 0 := by apply S.ext_val; exact h0
        rw [this]; exact N.zero_mem
      · have : x = ⟨1⟩ := by apply S.ext_val; exact h1
        rw [this]; exact h
    · left
      rw [eq_bot_iff]
      intro x hx
      rcases zmod2_cases x.val with h0 | h1
      · apply S.ext_val; exact h0
      · have : x = ⟨1⟩ := by apply S.ext_val; exact h1
        rw [this] at hx
        exact (h hx).elim⟩
  exact ⟨⟩

/-- The radical of `A`: elements supported on paths of positive length. -/
private def isRad (x : A) : Prop := ∀ b : B, wordLen b = 0 → x.coeff b = 0

private lemma isRad_bvec {b : B} (hb : 0 < wordLen b) : isRad (bvec b) := by
  intro z hz
  rw [coeff_bvec]
  split_ifs with h
  · subst h; omega
  · rfl

private lemma coeff_mul_eq_zero_of_len {x y : A} {k : ℕ}
    (hx : isRad x) (hy : ∀ b : B, wordLen b < k → y.coeff b = 0) :
    ∀ b : B, wordLen b < k + 1 → (x * y).coeff b = 0 := by
  intro b hb
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
  split_ifs with hm
  · have hlen := mulTable_wordLen p q b hm
    by_cases hp : wordLen p = 0
    · simp [hx p hp]
    · have hq : wordLen q < k := by omega
      simp [hy q hq]
  · rfl

private lemma isRad_mul_right {r : A} (hr : isRad r) (c : A) : isRad (r * c) := by
  intro b hb
  rw [wordLen_eq_zero_iff] at hb
  rcases hb with rfl | rfl | rfl
  · change (r * c).coeff (idemp 0) = 0
    rw [coeff_mul_idemp_eq]
    change r.coeff .e0 * c.coeff .e0 = 0
    rw [hr .e0 rfl, zero_mul]
  · change (r * c).coeff (idemp 1) = 0
    rw [coeff_mul_idemp_eq]
    change r.coeff .e1 * c.coeff .e1 = 0
    rw [hr .e1 rfl, zero_mul]
  · change (r * c).coeff (idemp 2) = 0
    rw [coeff_mul_idemp_eq]
    change r.coeff .e2 * c.coeff .e2 = 0
    rw [hr .e2 rfl, zero_mul]

private lemma smul_rad_eq_zero_of_simple {M : Type} [AddCommGroup M] [Module A M]
    [hM : IsSimpleModule A M] : ∀ x : A, isRad x → ∀ m : M, x • m = 0 := by
  let radM : Submodule A M :=
    Submodule.span A {y : M | ∃ r : A, isRad r ∧ ∃ m : M, y = r • m}
  have hrad_ne_top : radM ≠ ⊤ := by
    intro htop
    have hiter : ∀ k : ℕ, ∀ m : M,
        m ∈ Submodule.span A {y : M | ∃ a : A, (∀ b : B, wordLen b < k → a.coeff b = 0) ∧ ∃ u : M, y = a • u} := by
      intro k
      induction k with
      | zero =>
        intro m
        exact Submodule.subset_span ⟨1, fun _ h => (Nat.not_lt_zero _ h).elim, m, (one_smul A m).symm⟩
      | succ k ih =>
        intro m
        have hm : m ∈ radM := by rw [htop]; trivial
        refine Submodule.span_induction ?_ (Submodule.zero_mem _) (fun _ _ _ _ => Submodule.add_mem _)
          (fun c _ _ hx => Submodule.smul_mem _ c hx) hm
        rintro _ ⟨r, hr, u, rfl⟩
        have hstep : ∀ y ∈ Submodule.span A {y : M | ∃ a : A, (∀ b : B, wordLen b < k → a.coeff b = 0) ∧ ∃ w : M, y = a • w},
            ∀ r' : A, isRad r' →
            r' • y ∈ Submodule.span A {y : M | ∃ a : A, (∀ b : B, wordLen b < k + 1 → a.coeff b = 0) ∧ ∃ w : M, y = a • w} := by
          intro y hy
          refine Submodule.span_induction ?_ (fun _ _ => by rw [smul_zero]; exact Submodule.zero_mem _)
            (fun _ _ _ _ h1 h2 r' hr' => by rw [smul_add]; exact Submodule.add_mem _ (h1 r' hr') (h2 r' hr'))
            (fun c _ _ hy' r' hr' => by rw [← mul_smul]; exact hy' (r' * c) (isRad_mul_right hr' c)) hy
          rintro _ ⟨a, ha, w, rfl⟩ r' hr'
          rw [← mul_smul]
          exact Submodule.subset_span ⟨r' * a, coeff_mul_eq_zero_of_len hr' ha, w, rfl⟩
        exact hstep u (ih u) r hr
    haveI : Nontrivial M := IsSimpleModule.nontrivial A M
    obtain ⟨m0, hm0⟩ := exists_ne (0 : M)
    have h7 := hiter 7 m0
    have hzero : ∀ y ∈ Submodule.span A {y : M | ∃ a : A, (∀ b : B, wordLen b < 7 → a.coeff b = 0) ∧ ∃ u : M, y = a • u}, y = 0 := by
      intro y hy
      refine Submodule.span_induction ?_ rfl (fun _ _ _ _ h1 h2 => by simp [h1, h2])
        (fun c _ _ h1 => by simp [h1]) hy
      rintro _ ⟨a, ha, u, rfl⟩
      have ha0 : a = 0 := by
        apply A.ext_coeff; intro b
        exact ha b (Nat.lt_succ_of_le (wordLen_le_six b))
      simp [ha0]
    exact hm0 (hzero m0 h7)
  have hrad_bot : radM = ⊥ :=
    (hM.eq_bot_or_eq_top radM).resolve_right hrad_ne_top
  intro r hr m
  have : r • m ∈ radM := Submodule.subset_span ⟨r, hr, m, rfl⟩
  rw [hrad_bot] at this
  exact this

private lemma simple_iso_S {M : Type} [AddCommGroup M] [Module A M] [hM : IsSimpleModule A M] :
    ∃ v : Fin 3, Nonempty (S v ≃ₗ[A] M) := by
  haveI : Nontrivial M := IsSimpleModule.nontrivial A M
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  have hsum : E 0 • m + E 1 • m + E 2 • m = m := by
    rw [← add_smul, ← add_smul, E_sum, one_smul]
  have hv : ∃ v : Fin 3, E v • m ≠ 0 := by
    by_contra h
    push_neg at h
    rw [h 0, h 1, h 2, add_zero, add_zero] at hsum
    exact hm hsum.symm
  obtain ⟨v, hv⟩ := hv
  let m' : M := E v • m
  have hrad : ∀ x : A, isRad x → x • m' = 0 := fun x hx => smul_rad_eq_zero_of_simple x hx m'
  letI : Module (ZMod 2) M := Module.compHom M (algebraMap (ZMod 2) A)
  letI : IsScalarTower (ZMod 2) A M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hdecomp : ∀ x : A, x • m' = x.coeff (idemp v) • m' := by
    intro x
    let r : A := x - (x.coeff .e0 • E 0 + x.coeff .e1 • E 1 + x.coeff .e2 • E 2)
    have hr : isRad r := by
      intro b hb
      rw [wordLen_eq_zero_iff] at hb
      rcases hb with rfl | rfl | rfl <;>
        simp [r, coeff_sub, coeff_add, coeff_smul, E, idemp, coeff_bvec]
    have hx : x = r + (x.coeff .e0 • E 0 + x.coeff .e1 • E 1 + x.coeff .e2 • E 2) := by
      simp [r]
    conv_lhs => rw [hx]
    rw [add_smul, hrad r hr, zero_add, add_smul, add_smul]
    have hEv : ∀ u : Fin 3, (x.coeff (idemp u) • E u) • m' =
        if u = v then x.coeff (idemp v) • m' else 0 := by
      intro u
      dsimp only [m']
      rw [← mul_smul, smul_mul_A, E_mul_E]
      split_ifs with huv
      · subst huv
        exact smul_assoc (x.coeff (idemp u)) (E u) m
      · rw [smul_zero, zero_smul]
    have h0 : (x.coeff .e0 • E 0) • m' = if (0 : Fin 3) = v then x.coeff (idemp v) • m' else 0 := hEv 0
    have h1 : (x.coeff .e1 • E 1) • m' = if (1 : Fin 3) = v then x.coeff (idemp v) • m' else 0 := hEv 1
    have h2 : (x.coeff .e2 • E 2) • m' = if (2 : Fin 3) = v then x.coeff (idemp v) • m' else 0 := hEv 2
    rw [h0, h1, h2]
    have hv3 : v = 0 ∨ v = 1 ∨ v = 2 := by fin_cases v <;> simp
    rcases hv3 with rfl | rfl | rfl
    · rw [if_pos rfl, if_neg (by decide), if_neg (by decide), add_zero, add_zero]
    · rw [if_neg (by decide), if_pos rfl, if_neg (by decide), zero_add, add_zero]
    · rw [if_neg (by decide), if_neg (by decide), if_pos rfl, zero_add, zero_add]
  let φ : S v →ₗ[A] M :=
    { toFun := fun c => (algebraMap (ZMod 2) A c.val) • m'
      map_add' := fun c₁ c₂ => by
        change algebraMap (ZMod 2) A (c₁.val + c₂.val) • m' = _
        rw [map_add, add_smul]
      map_smul' := fun x c => by
        change algebraMap (ZMod 2) A (x.coeff (idemp v) * c.val) • m' =
          x • (algebraMap (ZMod 2) A c.val • m')
        have hcomm : algebraMap (ZMod 2) A c.val * x = x * algebraMap (ZMod 2) A c.val :=
          Algebra.commutes c.val x
        have h1 : x • (algebraMap (ZMod 2) A c.val • m') = algebraMap (ZMod 2) A c.val • (x • m') := by
          rw [← mul_smul, ← hcomm, mul_smul]
        rw [h1, hdecomp x]
        change algebraMap (ZMod 2) A (x.coeff (idemp v) * c.val) • m' =
          algebraMap (ZMod 2) A c.val • (algebraMap (ZMod 2) A (x.coeff (idemp v)) • m')
        rw [← mul_smul (algebraMap (ZMod 2) A c.val), ← map_mul, mul_comm c.val] }
  have hφ1 : φ ⟨1⟩ = m' := by simp [φ]
  have hker : LinearMap.ker φ = ⊥ := by
    rcases (instIsSimpleS v).eq_bot_or_eq_top (LinearMap.ker φ) with hbot | htop
    · exact hbot
    · exfalso
      have : (⟨1⟩ : S v) ∈ LinearMap.ker φ := by rw [htop]; trivial
      rw [LinearMap.mem_ker, hφ1] at this
      exact hv this
  have hrange : LinearMap.range φ = ⊤ := by
    rcases hM.eq_bot_or_eq_top (LinearMap.range φ) with hbot | htop
    · exfalso
      have : m' ∈ LinearMap.range φ := ⟨⟨1⟩, hφ1⟩
      rw [hbot] at this
      exact hv this
    · exact htop
  exact ⟨v, ⟨LinearEquiv.ofBijective φ ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hrange⟩⟩⟩

/-! ### 7. `Hom(S 0, A) ≠ 0`, `Hom(S 1, Q) = Hom(S 2, Q) = 0` for projective `Q` -/

private def homS0A : S 0 →ₗ[A] A where
  toFun c := c.val • bvec .abcdce
  map_add' c₁ c₂ := by change (c₁.val + c₂.val) • _ = _; rw [add_smul]
  map_smul' a c := by
    change (a.coeff .e0 * c.val) • bvec .abcdce = a * (c.val • bvec .abcdce)
    conv_rhs => rw [mul_smul_A, eq_sum_bvec a, Finset.sum_mul]
    have hmul : ∀ p : B, (a.coeff p • bvec p) * bvec .abcdce =
        if p = .e0 then a.coeff .e0 • bvec .abcdce else 0 := by
      intro p
      rw [smul_mul_A, bvec_mul_bvec]
      have hdec : mulTable p .abcdce = if p = .e0 then some .abcdce else none := by
        revert p; decide
      rw [hdec]
      split_ifs with hp
      · subst hp; rfl
      · simp
    simp_rw [hmul]
    have hsum : (∑ p : B, if p = .e0 then a.coeff .e0 • bvec .abcdce else 0) =
        a.coeff .e0 • bvec .abcdce := by
      simp
    rw [hsum, smul_smul, mul_comm c.val]

private lemma homS0A_ne_zero : homS0A ≠ 0 := by
  intro h
  have h1 : (homS0A ⟨1⟩).coeff .abcdce = 0 := by rw [h]; rfl
  simp [homS0A, coeff_smul, coeff_bvec] at h1

private lemma left_socle_only_v0 (p : B) (hp : endV p ≠ 0) :
    ∃ r : B, 0 < wordLen r ∧ ∃ q : B, mulTable r p = some q := by
  revert p hp
  decide

private lemma mulTable_right_unique (r p₁ p₂ q : B)
    (h1 : mulTable r p₁ = some q) (h2 : mulTable r p₂ = some q) : p₁ = p₂ :=
  compSuffix_unique r q p₁ p₂ h1 h2

private lemma hom_Sv_A_eq_zero {v : Fin 3} (hv : v ≠ 0) (f : S v →ₗ[A] A) : f = 0 := by
  let x : A := f ⟨1⟩
  have hEx : E v * x = x := by
    have := map_smul f (E v) ⟨1⟩
    have h1 : E v • (⟨1⟩ : S v) = ⟨1⟩ := by
      apply S.ext_val; change (E v).coeff (idemp v) * 1 = 1; simp [E, coeff_bvec]
    rw [h1] at this
    exact this.symm
  have hrx : ∀ r : B, 0 < wordLen r → bvec r * x = 0 := by
    intro r hr
    have := map_smul f (bvec r) ⟨1⟩
    have h0 : bvec r • (⟨1⟩ : S v) = 0 := by
      apply S.ext_val; change (bvec r).coeff (idemp v) * 1 = 0
      rw [coeff_bvec]
      have hne : idemp v ≠ r := by
        intro heq; subst heq
        have : wordLen (idemp v) = 0 := by fin_cases v <;> rfl
        omega
      simp [hne]
    rw [h0, map_zero] at this
    exact this.symm
  have hx0 : x = 0 := by
    apply A.ext_coeff; intro p
    by_cases he : endV p = v
    · have hp0 : endV p ≠ 0 := by rw [he]; exact hv
      obtain ⟨r, hr, q, hrpq⟩ := left_socle_only_v0 p hp0
      have h0 : (bvec r * x).coeff q = 0 := by rw [hrx r hr]; rfl
      rw [coeff_mul] at h0
      rw [Finset.sum_eq_single r] at h0
      · rw [Finset.sum_eq_single p] at h0
        · rw [if_pos hrpq, coeff_bvec, if_pos rfl, one_mul] at h0; exact h0
        · intro p' _ hp'
          split_ifs with hm
          · exact (hp' (mulTable_right_unique r p' p q hm hrpq)).elim
          · rfl
        · intro hp'; exact (hp' (Finset.mem_univ p)).elim
      · intro r' _ hr'; simp [coeff_bvec, hr']
      · intro hr'; exact (hr' (Finset.mem_univ r)).elim
    · have := congrArg (fun a : A => a.coeff p) hEx
      rw [coeff_E_mul, if_neg he] at this
      exact this.symm
  ext c; apply A.ext_coeff; intro b
  have hval : c.val = 0 ∨ c.val = 1 := zmod2_cases c.val
  rcases hval with h0 | h1
  · have hc : c = 0 := by apply S.ext_val; exact h0
    rw [hc, map_zero]; rfl
  · have hc : c = ⟨1⟩ := by apply S.ext_val; exact h1
    rw [hc]; exact congrArg (fun a : A => a.coeff b) hx0

private lemma hom_Sv_projective_eq_zero {v : Fin 3} (hv : v ≠ 0)
    {Q : Type} [AddCommGroup Q] [Module A Q] [hQ : Module.Projective A Q]
    (f : S v →ₗ[A] Q) : f = 0 := by
  obtain ⟨s, hs⟩ := Module.projective_def'.mp hQ
  have hcomp : ∀ i : Q, ((Finsupp.lapply i).comp (s.comp f)) = 0 := fun i =>
    hom_Sv_A_eq_zero hv ((Finsupp.lapply i).comp (s.comp f))
  ext c
  have hsf : s (f c) = 0 := by
    ext i
    exact LinearMap.congr_fun (hcomp i) c
  have hret := LinearMap.congr_fun hs (f c)
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hret
  rw [hsf, map_zero] at hret
  exact hret.symm

/-! ### 8. `Ext^1(S v, A) ≠ 0` for `v = 1, 2` via `0 → radP v → P v → S v → 0` -/

private def piPS (v : Fin 3) : P v →ₗ[A] S v where
  toFun x := ⟨x.1.coeff (idemp v)⟩
  map_add' _ _ := rfl
  map_smul' a x := by
    apply S.ext_val
    change (a * x.1).coeff (idemp v) = a.coeff (idemp v) * x.1.coeff (idemp v)
    exact coeff_mul_idemp_eq a x.1 v

private lemma piPS_surjective (v : Fin 3) : Function.Surjective (piPS v) := by
  intro c
  refine ⟨⟨c.val • E v, by
    rw [← algebraMap_smul A c.val (E v)]
    exact (P v).smul_mem (algebraMap (ZMod 2) A c.val) (E_mem_P v)⟩, ?_⟩
  apply S.ext_val
  change (c.val • E v).coeff (idemp v) = c.val
  simp [coeff_smul, E, coeff_bvec]

private def radP (v : Fin 3) : Submodule A (P v) := LinearMap.ker (piPS v)

/-- Build a short exact complex `0 → ker g → X → Y → 0` in `ModuleCat A` from surjective `g`. -/
private def kerShortComplex {X Y : Type} [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module A Y] (g : X →ₗ[A] Y) :
    ShortComplex (ModuleCat.{0} A) :=
  ShortComplex.mk
    (ModuleCat.ofHom (LinearMap.ker g).subtype)
    (ModuleCat.ofHom g)
    (by ext x; exact x.2)

private lemma kerShortComplex_shortExact {X Y : Type} [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module A Y] (g : X →ₗ[A] Y) (hg : Function.Surjective g) :
    (kerShortComplex g).ShortExact := by
  haveI : Mono (kerShortComplex g).f :=
    (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
  haveI : Epi (kerShortComplex g).g :=
    (ModuleCat.epi_iff_surjective _).mpr hg
  refine { exact := ?_, mono_f := inferInstance, epi_g := inferInstance }
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  exact ⟨⟨x, hx⟩, rfl⟩

/-- First arrow of a path starting at vertex 1 is `b` (true) vs `c` (false); at vertex 2 is `d` vs `e`. -/
private def firstBranch1 : B → Bool
  | .b | .bc | .bcd | .bcdc | .bcdce => true
  | _ => false

private def firstBranch2 : B → Bool
  | .d | .dc | .dce => true
  | _ => false

private lemma firstBranch1_mul (r p q : B) (hm : mulTable r p = some q) (hp : startV p = 1) (hp0 : p ≠ .e1) :
    firstBranch1 q = firstBranch1 p := by
  obtain ⟨_, _, _, hw⟩ := findWord_startV_endV r p q hm
  have hpne : word p ≠ [] := by cases p <;> simp [startV, word] at hp hp0 ⊢
  have hhead : (word q).head? = (word p).head? := by rw [hw, List.head?_append_of_ne_nil _ hpne]
  have hdec : ∀ a b : B, (word a).head? = (word b).head? → firstBranch1 a = firstBranch1 b := by
    intro a b; cases a <;> cases b <;> simp [word, firstBranch1]
  exact hdec q p hhead

private lemma firstBranch2_mul (r p q : B) (hm : mulTable r p = some q) (hp : startV p = 2) (hp0 : p ≠ .e2) :
    firstBranch2 q = firstBranch2 p := by
  obtain ⟨_, _, _, hw⟩ := findWord_startV_endV r p q hm
  have hpne : word p ≠ [] := by cases p <;> simp [startV, word] at hp hp0 ⊢
  have hhead : (word q).head? = (word p).head? := by rw [hw, List.head?_append_of_ne_nil _ hpne]
  have hdec : ∀ a b : B, (word a).head? = (word b).head? → firstBranch2 a = firstBranch2 b := by
    intro a b; cases a <;> cases b <;> simp [word, firstBranch2]
  exact hdec q p hhead

private def phi1 : radP 1 →ₗ[A] A where
  toFun x := ⟨fun b => if firstBranch1 b then x.1.1.coeff b else 0⟩
  map_add' x y := by
    apply A.ext_coeff; intro b
    change (if firstBranch1 b then x.1.1.coeff b + y.1.1.coeff b else 0) =
      (if firstBranch1 b then x.1.1.coeff b else 0) + (if firstBranch1 b then y.1.1.coeff b else 0)
    split_ifs <;> simp
  map_smul' a x := by
    apply A.ext_coeff; intro q
    change (if firstBranch1 q then (a * x.1.1).coeff q else 0) =
      (a * ⟨fun b => if firstBranch1 b then x.1.1.coeff b else 0⟩).coeff q
    simp only [coeff_mul]
    by_cases hq : firstBranch1 q = true
    · simp only [hq, if_true]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => ?_
      split_ifs with hm hp
      · rfl
      · by_cases hp1 : startV p = 1
        · by_cases hpe : p = .e1
          · subst hpe
            have h0 : x.1.1.coeff .e1 = 0 := congrArg S.val x.2
            simp [h0]
          · have hb := firstBranch1_mul r p q hm hp1 hpe
            rw [hq] at hb
            exact (hp hb.symm).elim
        · simp [(mem_P_iff 1 x.1.1).mp x.1.2 p hp1]
      · rfl
    · simp only [hq, if_false]
      symm
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun p _ => ?_
      split_ifs with hm hp
      · by_cases hp1 : startV p = 1
        · by_cases hpe : p = .e1
          · subst hpe; cases hp
          · have hb := firstBranch1_mul r p q hm hp1 hpe
            rw [hp] at hb
            exact (hq hb).elim
        · simp [(mem_P_iff 1 x.1.1).mp x.1.2 p hp1]
      · simp
      · rfl

private def phi2 : radP 2 →ₗ[A] A where
  toFun x := ⟨fun b => if firstBranch2 b then x.1.1.coeff b else 0⟩
  map_add' x y := by
    apply A.ext_coeff; intro b
    change (if firstBranch2 b then x.1.1.coeff b + y.1.1.coeff b else 0) =
      (if firstBranch2 b then x.1.1.coeff b else 0) + (if firstBranch2 b then y.1.1.coeff b else 0)
    split_ifs <;> simp
  map_smul' a x := by
    apply A.ext_coeff; intro q
    change (if firstBranch2 q then (a * x.1.1).coeff q else 0) =
      (a * ⟨fun b => if firstBranch2 b then x.1.1.coeff b else 0⟩).coeff q
    simp only [coeff_mul]
    by_cases hq : firstBranch2 q = true
    · simp only [hq, if_true]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => ?_
      split_ifs with hm hp
      · rfl
      · by_cases hp2 : startV p = 2
        · by_cases hpe : p = .e2
          · subst hpe
            have h0 : x.1.1.coeff .e2 = 0 := congrArg S.val x.2
            simp [h0]
          · have hb := firstBranch2_mul r p q hm hp2 hpe
            rw [hq] at hb
            exact (hp hb.symm).elim
        · simp [(mem_P_iff 2 x.1.1).mp x.1.2 p hp2]
      · rfl
    · simp only [hq, if_false]
      symm
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun p _ => ?_
      split_ifs with hm hp
      · by_cases hp2 : startV p = 2
        · by_cases hpe : p = .e2
          · subst hpe; cases hp
          · have hb := firstBranch2_mul r p q hm hp2 hpe
            rw [hp] at hb
            exact (hq hb).elim
        · simp [(mem_P_iff 2 x.1.1).mp x.1.2 p hp2]
      · simp
      · rfl

private lemma coeff_arrow_mul (arrow : B) (w : A) (harrow : wordLen arrow = 1) :
    (bvec arrow * w).coeff arrow = w.coeff (idemp (startV arrow)) := by
  rw [coeff_mul]
  rw [Finset.sum_eq_single arrow]
  · rw [Finset.sum_eq_single (idemp (startV arrow))]
    · rw [mulTable_idemp_right]
      simp [coeff_bvec]
    · intro q _ hq
      split_ifs with hm
      · have hlen := mulTable_wordLen arrow q arrow hm
        have hq0 : wordLen q = 0 := by omega
        rw [wordLen_eq_zero_iff] at hq0
        have : q = idemp (startV arrow) := by
          obtain ⟨he, _, _, _⟩ := findWord_startV_endV arrow q arrow hm
          rcases hq0 with rfl | rfl | rfl <;> simp [endV] at he <;> rw [← he] <;> rfl
        exact (hq this).elim
      · rfl
    · intro hq; exact (hq (Finset.mem_univ _)).elim
  · intro p _ hp; simp [coeff_bvec, hp]
  · intro hp; exact (hp (Finset.mem_univ arrow)).elim

private lemma ext1_S1_A_nontrivial :
    Nontrivial (Abelian.Ext.{0} (ModuleCat.of A (S 1)) (ModuleCat.of A A) 1) := by
  let sc := kerShortComplex (piPS 1)
  have hsc : sc.ShortExact := kerShortComplex_shortExact (piPS 1) (piPS_surjective 1)
  let α : Abelian.Ext.{0} (ModuleCat.of A (S 1)) (ModuleCat.of A A) 1 :=
    hsc.extClass.comp (Abelian.Ext.mk₀ (ModuleCat.ofHom phi1)) (by rfl)
  refine ⟨α, 0, ?_⟩
  intro hα
  obtain ⟨x₂, hx₂⟩ := Abelian.Ext.contravariant_sequence_exact₁ hsc (ModuleCat.of A A)
    (Abelian.Ext.mk₀ (ModuleCat.ofHom phi1)) (by rfl) hα
  let ψ : sc.X₂ ⟶ ModuleCat.of A A := Abelian.Ext.homEquiv₀ x₂
  have hx₂' : x₂ = Abelian.Ext.mk₀ ψ := (Abelian.Ext.mk₀_homEquiv₀_apply x₂).symm
  rw [hx₂'] at hx₂
  have hcomp : sc.f ≫ ψ = ModuleCat.ofHom phi1 :=
    Abelian.Ext.homEquiv₀.symm.injective ((Abelian.Ext.mk₀_comp_mk₀ sc.f ψ).symm.trans hx₂)
  let ψlin : P 1 →ₗ[A] A := ψ.hom
  let w : A := ψlin ⟨E 1, E_mem_P 1⟩
  have hb_mem : ⟨bvec .b, bvec_mem_P 1 .b rfl⟩ ∈ radP 1 := by
    apply S.ext_val; change (bvec .b).coeff .e1 = 0; decide
  have hc_mem : ⟨bvec .c, bvec_mem_P 1 .c rfl⟩ ∈ radP 1 := by
    apply S.ext_val; change (bvec .c).coeff .e1 = 0; decide
  have hψb : ψ.hom ⟨bvec .b, bvec_mem_P 1 .b rfl⟩ = bvec .b * w := by
    change ψlin ⟨bvec .b, bvec_mem_P 1 .b rfl⟩ = bvec .b * w
    have heq : (⟨bvec .b, bvec_mem_P 1 .b rfl⟩ : P 1) = bvec .b • ⟨E 1, E_mem_P 1⟩ := by
      apply Subtype.ext; change bvec .b = bvec .b * E 1
      rw [E, bvec_mul_bvec]; rfl
    rw [heq, map_smul]; rfl
  have hψc : ψ.hom ⟨bvec .c, bvec_mem_P 1 .c rfl⟩ = bvec .c * w := by
    change ψlin ⟨bvec .c, bvec_mem_P 1 .c rfl⟩ = bvec .c * w
    have heq : (⟨bvec .c, bvec_mem_P 1 .c rfl⟩ : P 1) = bvec .c • ⟨E 1, E_mem_P 1⟩ := by
      apply Subtype.ext; change bvec .c = bvec .c * E 1
      rw [E, bvec_mul_bvec]; rfl
    rw [heq, map_smul]; rfl
  have hb_eq : (bvec .b * w).coeff .b = 1 := by
    have h1 : ψ.hom ⟨bvec .b, bvec_mem_P 1 .b rfl⟩ = phi1 ⟨⟨bvec .b, bvec_mem_P 1 .b rfl⟩, hb_mem⟩ :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hcomp) ⟨⟨bvec .b, bvec_mem_P 1 .b rfl⟩, hb_mem⟩
    rw [← hψb, h1]; rfl
  have hc_eq : (bvec .c * w).coeff .c = 0 := by
    have h1 : ψ.hom ⟨bvec .c, bvec_mem_P 1 .c rfl⟩ = phi1 ⟨⟨bvec .c, bvec_mem_P 1 .c rfl⟩, hc_mem⟩ :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hcomp) ⟨⟨bvec .c, bvec_mem_P 1 .c rfl⟩, hc_mem⟩
    rw [← hψc, h1]; rfl
  rw [coeff_arrow_mul .b w rfl] at hb_eq
  rw [coeff_arrow_mul .c w rfl] at hc_eq
  change w.coeff .e1 = 1 at hb_eq
  change w.coeff .e1 = 0 at hc_eq
  rw [hb_eq] at hc_eq
  exact one_ne_zero hc_eq

private lemma ext1_S2_A_nontrivial :
    Nontrivial (Abelian.Ext.{0} (ModuleCat.of A (S 2)) (ModuleCat.of A A) 1) := by
  let sc := kerShortComplex (piPS 2)
  have hsc : sc.ShortExact := kerShortComplex_shortExact (piPS 2) (piPS_surjective 2)
  let α : Abelian.Ext.{0} (ModuleCat.of A (S 2)) (ModuleCat.of A A) 1 :=
    hsc.extClass.comp (Abelian.Ext.mk₀ (ModuleCat.ofHom phi2)) (by rfl)
  refine ⟨α, 0, ?_⟩
  intro hα
  obtain ⟨x₂, hx₂⟩ := Abelian.Ext.contravariant_sequence_exact₁ hsc (ModuleCat.of A A)
    (Abelian.Ext.mk₀ (ModuleCat.ofHom phi2)) (by rfl) hα
  let ψ : sc.X₂ ⟶ ModuleCat.of A A := Abelian.Ext.homEquiv₀ x₂
  have hx₂' : x₂ = Abelian.Ext.mk₀ ψ := (Abelian.Ext.mk₀_homEquiv₀_apply x₂).symm
  rw [hx₂'] at hx₂
  have hcomp : sc.f ≫ ψ = ModuleCat.ofHom phi2 :=
    Abelian.Ext.homEquiv₀.symm.injective ((Abelian.Ext.mk₀_comp_mk₀ sc.f ψ).symm.trans hx₂)
  let ψlin : P 2 →ₗ[A] A := ψ.hom
  let w : A := ψlin ⟨E 2, E_mem_P 2⟩
  have hd_mem : ⟨bvec .d, bvec_mem_P 2 .d rfl⟩ ∈ radP 2 := by
    apply S.ext_val; change (bvec .d).coeff .e2 = 0; decide
  have he_mem : ⟨bvec .e, bvec_mem_P 2 .e rfl⟩ ∈ radP 2 := by
    apply S.ext_val; change (bvec .e).coeff .e2 = 0; decide
  have hψd : ψ.hom ⟨bvec .d, bvec_mem_P 2 .d rfl⟩ = bvec .d * w := by
    change ψlin ⟨bvec .d, bvec_mem_P 2 .d rfl⟩ = bvec .d * w
    have heq : (⟨bvec .d, bvec_mem_P 2 .d rfl⟩ : P 2) = bvec .d • ⟨E 2, E_mem_P 2⟩ := by
      apply Subtype.ext; change bvec .d = bvec .d * E 2
      rw [E, bvec_mul_bvec]; rfl
    rw [heq, map_smul]; rfl
  have hψe : ψ.hom ⟨bvec .e, bvec_mem_P 2 .e rfl⟩ = bvec .e * w := by
    change ψlin ⟨bvec .e, bvec_mem_P 2 .e rfl⟩ = bvec .e * w
    have heq : (⟨bvec .e, bvec_mem_P 2 .e rfl⟩ : P 2) = bvec .e • ⟨E 2, E_mem_P 2⟩ := by
      apply Subtype.ext; change bvec .e = bvec .e * E 2
      rw [E, bvec_mul_bvec]; rfl
    rw [heq, map_smul]; rfl
  have hd_eq : (bvec .d * w).coeff .d = 1 := by
    have h1 : ψ.hom ⟨bvec .d, bvec_mem_P 2 .d rfl⟩ = phi2 ⟨⟨bvec .d, bvec_mem_P 2 .d rfl⟩, hd_mem⟩ :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hcomp) ⟨⟨bvec .d, bvec_mem_P 2 .d rfl⟩, hd_mem⟩
    rw [← hψd, h1]; rfl
  have he_eq : (bvec .e * w).coeff .e = 0 := by
    have h1 : ψ.hom ⟨bvec .e, bvec_mem_P 2 .e rfl⟩ = phi2 ⟨⟨bvec .e, bvec_mem_P 2 .e rfl⟩, he_mem⟩ :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hcomp) ⟨⟨bvec .e, bvec_mem_P 2 .e rfl⟩, he_mem⟩
    rw [← hψe, h1]; rfl
  rw [coeff_arrow_mul .d w rfl] at hd_eq
  rw [coeff_arrow_mul .e w rfl] at he_eq
  change w.coeff .e2 = 1 at hd_eq
  change w.coeff .e2 = 0 at he_eq
  rw [hd_eq] at he_eq
  exact one_ne_zero he_eq

/-! ### 9. `depth A = 1` and `domDim A = 1` -/

private lemma grade_iso_eq {M N : ModuleCat.{0} A} (e : M ≅ N) :
    S_mo_466999.grade A M = S_mo_466999.grade A N := by
  unfold S_mo_466999.grade
  congr 1; funext i
  have heq : Nontrivial (Abelian.Ext.{0} M (ModuleCat.of A A) i) ↔
      Nontrivial (Abelian.Ext.{0} N (ModuleCat.of A A) i) := by
    constructor
    · rintro ⟨α, β, hαβ⟩
      refine ⟨(Abelian.Ext.mk₀ e.inv).comp α (zero_add i),
        (Abelian.Ext.mk₀ e.inv).comp β (zero_add i), fun h => hαβ ?_⟩
      have h' := congrArg (fun γ => (Abelian.Ext.mk₀ e.hom).comp γ (zero_add i)) h
      simpa [Abelian.Ext.comp_assoc, Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_id_comp] using h'
    · rintro ⟨α, β, hαβ⟩
      refine ⟨(Abelian.Ext.mk₀ e.hom).comp α (zero_add i),
        (Abelian.Ext.mk₀ e.hom).comp β (zero_add i), fun h => hαβ ?_⟩
      have h' := congrArg (fun γ => (Abelian.Ext.mk₀ e.inv).comp γ (zero_add i)) h
      simpa [Abelian.Ext.comp_assoc, Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_id_comp] using h'
  simp [heq]

private lemma grade_S0 : S_mo_466999.grade A (ModuleCat.of A (S 0)) = 0 := by
  have hnt : Nontrivial (Abelian.Ext.{0} (ModuleCat.of A (S 0)) (ModuleCat.of A A) 0) :=
    ⟨Abelian.Ext.mk₀ (ModuleCat.ofHom homS0A), 0, fun h => by
      rw [Abelian.Ext.mk₀_eq_zero_iff] at h
      exact homS0A_ne_zero (congrArg ModuleCat.Hom.hom h)⟩
  apply le_antisymm
  · unfold S_mo_466999.grade
    exact iInf_le_of_le 0 (iInf_le (fun _ : Nontrivial (Abelian.Ext.{0} (ModuleCat.of A (S 0)) (ModuleCat.of A A) 0) => (0 : ℕ∞)) hnt)
  · exact zero_le

private lemma grade_Sv_eq_one {v : Fin 3} (hv : v ≠ 0)
    (h1 : Nontrivial (Abelian.Ext.{0} (ModuleCat.of A (S v)) (ModuleCat.of A A) 1)) :
    S_mo_466999.grade A (ModuleCat.of A (S v)) = 1 := by
  unfold S_mo_466999.grade
  apply le_antisymm
  · exact iInf_le_of_le 1 (iInf_le (fun _ : Nontrivial (Abelian.Ext.{0} (ModuleCat.of A (S v)) (ModuleCat.of A A) 1) => (1 : ℕ∞)) h1)
  · refine le_iInf₂ fun i hi => ?_
    cases i with
    | zero =>
      exfalso
      rcases hi with ⟨α, β, hαβ⟩
      have h0 : ∀ γ : Abelian.Ext.{0} (ModuleCat.of A (S v)) (ModuleCat.of A A) 0, γ = 0 := by
        intro γ
        have hf : (Abelian.Ext.homEquiv₀ γ).hom = 0 := hom_Sv_A_eq_zero hv _
        have h' : Abelian.Ext.homEquiv₀ γ = 0 := by ext c; exact LinearMap.congr_fun hf c
        have := Abelian.Ext.mk₀_homEquiv₀_apply γ
        rw [h', Abelian.Ext.mk₀_zero] at this
        exact this.symm
      exact hαβ ((h0 α).trans (h0 β).symm)
    | succ k =>
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)

private lemma depth_eq_one : depth A = 1 := by
  unfold depth
  apply le_antisymm
  · refine iSup₂_le fun M hM => ?_
    haveI : IsSimpleModule A M := hM
    obtain ⟨v, ⟨e⟩⟩ := simple_iso_S (M := M)
    rw [grade_iso_eq e.toModuleIso.symm]
    fin_cases v
    · change S_mo_466999.grade A (ModuleCat.of A (S 0)) ≤ 1
      rw [grade_S0]; exact zero_le
    · change S_mo_466999.grade A (ModuleCat.of A (S 1)) ≤ 1
      rw [grade_Sv_eq_one (by decide) ext1_S1_A_nontrivial]
    · change S_mo_466999.grade A (ModuleCat.of A (S 2)) ≤ 1
      rw [grade_Sv_eq_one (by decide) ext1_S2_A_nontrivial]
  · calc
      (1 : ℕ∞) = S_mo_466999.grade A (ModuleCat.of A (S 1)) :=
        (grade_Sv_eq_one (by decide) ext1_S1_A_nontrivial).symm
      _ ≤ ⨆ (S : ModuleCat.{0} A) (_ : IsSimpleModule A S), S_mo_466999.grade A S :=
        le_iSup_of_le (ModuleCat.of A (S 1)) (le_iSup_of_le (instIsSimpleS 1) le_rfl)

private lemma not_domDimGE_two : ¬ DomDimGE A 2 (ModuleCat.of A A) := by
  rintro ⟨Q₀, f, _, hQ₀inj, hfinj, Q₁, g, hQ₁proj, _, hginj, _⟩
  let C : ModuleCat.{0} A := ModuleCat.of A (Q₀ ⧸ LinearMap.range f.hom)
  let q : Q₀ ⟶ C := ModuleCat.ofHom (LinearMap.range f.hom).mkQ
  let sc : ShortComplex (ModuleCat.{0} A) :=
    ShortComplex.mk f q (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (LinearMap.range f.hom).mkQ (f.hom x) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩)
  have hsc : sc.ShortExact := by
    haveI : Mono sc.f := (ModuleCat.mono_iff_injective f).mpr hfinj
    haveI : Epi sc.g := (ModuleCat.epi_iff_surjective q).mpr (Submodule.mkQ_surjective _)
    refine { exact := ?_, mono_f := inferInstance, epi_g := inferInstance }
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    change (LinearMap.range f.hom).mkQ x = 0 at hx
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    exact hx
  haveI : CategoryTheory.Injective Q₀ := (Module.injective_iff_injective_object A Q₀).mp hQ₀inj
  haveI : HasInjectiveDimensionLT Q₀ 1 := (injective_iff_hasInjectiveDimensionLT_one (X := Q₀)).mp inferInstance
  haveI : Module.Projective A Q₁ := hQ₁proj
  rcases ext1_S1_A_nontrivial with ⟨α, β, hαβ⟩
  have hzero : ∀ γ : Abelian.Ext.{0} (ModuleCat.of A (S 1)) (ModuleCat.of A A) 1, γ = 0 := by
    intro γ
    have hγf : γ.comp (Abelian.Ext.mk₀ sc.f) (add_zero 1) = 0 :=
      Abelian.Ext.eq_zero_of_hasInjectiveDimensionLT _ 1 le_rfl
    obtain ⟨x₃, hx₃⟩ := Abelian.Ext.covariant_sequence_exact₁ (ModuleCat.of A (S 1)) hsc γ hγf (by rfl)
    let u : ModuleCat.of A (S 1) ⟶ C := Abelian.Ext.homEquiv₀ x₃
    have hgu : (u ≫ g).hom = 0 := hom_Sv_projective_eq_zero (v := 1) (by decide) (u ≫ g).hom
    have hu0 : u = 0 := by
      ext c
      apply hginj
      have := LinearMap.congr_fun hgu c
      simpa using this
    have hx₃0 : x₃ = 0 := by
      have := Abelian.Ext.mk₀_homEquiv₀_apply x₃
      change Abelian.Ext.mk₀ u = x₃ at this
      rw [hu0, Abelian.Ext.mk₀_zero] at this
      exact this.symm
    rw [← hx₃, hx₃0, Abelian.Ext.zero_comp]
  exact hαβ ((hzero α).trans (hzero β).symm)

private lemma domDimGE_mono {n : ℕ} (h : DomDimGE A (n + 2) (ModuleCat.of A A)) :
    DomDimGE A 2 (ModuleCat.of A A) := by
  rcases h with ⟨Q₀, f, hP0, hI0, hfinj, Q₁, g, hP1, hI1, hginj, _⟩
  exact ⟨Q₀, f, hP0, hI0, hfinj, Q₁, g, hP1, hI1, hginj, trivial⟩

private lemma domDim_eq_one : domDim A = 1 := by
  unfold domDim
  apply le_antisymm
  · refine iSup₂_le fun n hn => ?_
    match n with
    | 0 => exact zero_le
    | 1 => exact le_rfl
    | k + 2 => exact (not_domDimGE_two (domDimGE_mono hn)).elim
  · exact le_iSup_of_le 1 (le_iSup (fun _ : DomDimGE A 1 (ModuleCat.of A A) => (1 : ℕ∞)) domDimGE_one)

/-! ### 10. 2-step projective presentation `P 1^3 → P 0^6 → D(A) → 0` and `codepth ≥ 2` -/

private def gens0 : Fin 6 → B
  | 0 => .abcdce
  | 1 => .a
  | 2 => .ab
  | 3 => .abcd
  | 4 => .abc
  | 5 => .abcdc

private noncomputable def deltaB (z : B) : DualA (ZMod 2) A :=
  { toFun := fun x => x.coeff z
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private noncomputable def d0 : (Fin 6 → P 0) →ₗ[A] DualA (ZMod 2) A where
  toFun x := ∑ i : Fin 6, (x i).1 • deltaB (gens0 i)
  map_add' x y := by
    simp only [Pi.add_apply, Submodule.coe_add, add_smul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, SetLike.val_smul, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

private lemma d0_apply (x : Fin 6 → P 0) (w : A) :
    (d0 x).toLin w = ∑ i : Fin 6, (w * (x i).1).coeff (gens0 i) := by
  change (∑ i : Fin 6, (x i).1 • deltaB (gens0 i)).toLin w = _
  simp only [DualA.toLin, LinearMap.coe_sum, Finset.sum_apply]
  rfl

private def d1 : (Fin 3 → P 1) →ₗ[A] (Fin 6 → P 0) where
  toFun y i := match i with
    | 0 => 0
    | 1 => ⟨(y 0).1 * bvec .a + (y 1).1 * bvec .a,
        (P 0).add_mem ((P 0).smul_mem _ (bvec_mem_P 0 .a rfl)) ((P 0).smul_mem _ (bvec_mem_P 0 .a rfl))⟩
    | 2 => ⟨(y 0).1 * bvec .ab, (P 0).smul_mem _ (bvec_mem_P 0 .ab rfl)⟩
    | 3 => ⟨(y 1).1 * bvec .abcd, (P 0).smul_mem _ (bvec_mem_P 0 .abcd rfl)⟩
    | 4 => ⟨(y 2).1 * bvec .ab, (P 0).smul_mem _ (bvec_mem_P 0 .ab rfl)⟩
    | 5 => ⟨(y 2).1 * bvec .abcd, (P 0).smul_mem _ (bvec_mem_P 0 .abcd rfl)⟩
  map_add' y₁ y₂ := by
    funext i; apply Subtype.ext; apply A.ext_coeff; intro b
    fin_cases i <;>
      simp [add_mul, coeff_add, coeff_zero] <;> ring
  map_smul' a y := by
    funext i; apply Subtype.ext; apply A.ext_coeff; intro b
    fin_cases i <;>
      simp [mul_add, mul_assoc, coeff_add, coeff_zero]

private def sec0Table : B → Fin 6 × B
  | .e0 => (0, .abcdce)
  | .e1 => (1, .a)
  | .e2 => (4, .abc)
  | .a => (1, .e0)
  | .b => (2, .a)
  | .c => (4, .ab)
  | .d => (3, .abc)
  | .e => (0, .abcdc)
  | .ab => (2, .e0)
  | .bc => (4, .a)
  | .cd => (3, .ab)
  | .ce => (0, .abcd)
  | .dc => (5, .abc)
  | .abc => (4, .e0)
  | .bcd => (3, .a)
  | .cdc => (5, .ab)
  | .dce => (0, .abc)
  | .abcd => (3, .e0)
  | .bcdc => (5, .a)
  | .cdce => (0, .ab)
  | .abcdc => (5, .e0)
  | .bcdce => (0, .a)
  | .abcdce => (0, .e0)

private lemma sec0Table_startV (z : B) : startV (sec0Table z).2 = 0 := by
  cases z <;> rfl

private lemma sec0Table_eval (z w : B) :
    (bvec w * bvec (sec0Table z).2).coeff (gens0 (sec0Table z).1) = if w = z then 1 else 0 := by
  rw [bvec_mul_bvec]
  have hdec : mulTable w (sec0Table z).2 = some (gens0 (sec0Table z).1) ↔ w = z := by
    revert z w; decide +kernel
  cases hm : mulTable w (sec0Table z).2 with
  | none =>
    have hne : w ≠ z := fun h => by rw [← hdec] at h; rw [hm] at h; cases h
    simp [coeff_zero, hne]
  | some u =>
    rw [coeff_bvec]
    by_cases hw : w = z
    · have hu := hdec.mpr hw; rw [hm] at hu; injection hu with hu'; simp [hw, hu']
    · have hu : u ≠ gens0 (sec0Table z).1 := fun hc => hw (hdec.mp (by rw [hm, hc]))
      simp [hw, hu.symm]

private noncomputable def corr : DualA (ZMod 2) A → (Fin 6 → P 0) :=
  fun φ i =>
    ⟨∑ z : B, if (sec0Table z).1 = i then φ.toLin (bvec z) • bvec (sec0Table z).2 else 0, by
      refine Submodule.sum_mem _ fun z _ => ?_
      split_ifs
      · rw [← algebraMap_smul A _ _]; exact (P 0).smul_mem (algebraMap (ZMod 2) A _) (bvec_mem_P 0 _ (sec0Table_startV z))
      · exact (P 0).zero_mem⟩

private lemma corr_val (φ : DualA (ZMod 2) A) (i : Fin 6) :
    (corr φ i).1 = ∑ z : B, if (sec0Table z).1 = i then φ.toLin (bvec z) • bvec (sec0Table z).2 else 0 :=
  rfl

private lemma d0_corr_bvec (φ : DualA (ZMod 2) A) (w : B) :
    (d0 (corr φ)).toLin (bvec w) = φ.toLin (bvec w) := by
  rw [d0_apply]
  have hterm : ∀ i : Fin 6,
      (bvec w * (corr φ i).1).coeff (gens0 i) =
      ∑ z : B, if (sec0Table z).1 = i then φ.toLin (bvec z) * (bvec w * bvec (sec0Table z).2).coeff (gens0 i) else 0 := by
    intro i
    rw [corr_val, Finset.mul_sum, coeff_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs
    · rw [mul_smul_A, coeff_smul]
    · rw [mul_zero, coeff_zero]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single w]
  · rw [Finset.sum_eq_single (sec0Table w).1]
    · rw [if_pos rfl, sec0Table_eval w w, if_pos rfl, mul_one]
    · intro i _ hi; rw [if_neg (Ne.symm hi)]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  · intro z _ hzw
    rw [Finset.sum_eq_single (sec0Table z).1]
    · rw [if_pos rfl, sec0Table_eval z w, if_neg (Ne.symm hzw), mul_zero]
    · intro i _ hi; rw [if_neg (Ne.symm hi)]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  · intro hw; exact (hw (Finset.mem_univ w)).elim

private lemma d0_corr (φ : DualA (ZMod 2) A) : d0 (corr φ) = φ := by
  have hlin : (d0 (corr φ)).toLin = φ.toLin := by
    apply LinearMap.ext; intro x
    rw [eq_sum_bvec x, map_sum, map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_smul, map_smul, d0_corr_bvec]
  exact hlin

private lemma d0_surjective : Function.Surjective d0 :=
  fun φ => ⟨corr φ, d0_corr φ⟩

private def sec1Table : Fin 6 → B → Option (Fin 3 × B)
  | 1, .ab => some (0, .b)
  | 1, .abc => some (0, .bc)
  | 1, .abcd => some (0, .bcd)
  | 1, .abcdc => some (0, .bcdc)
  | 1, .abcdce => some (0, .bcdce)
  | 2, .ab => some (0, .e1)
  | 2, .abc => some (0, .c)
  | 2, .abcd => some (0, .cd)
  | 2, .abcdc => some (0, .cdc)
  | 2, .abcdce => some (0, .cdce)
  | 3, .abcd => some (1, .e1)
  | 3, .abcdc => some (1, .c)
  | 3, .abcdce => some (1, .ce)
  | 4, .abcd => some (2, .cd)
  | 4, .abcdc => some (2, .cdc)
  | 4, .abcdce => some (2, .cdce)
  | 5, .abcd => some (2, .e1)
  | 5, .abcdc => some (2, .c)
  | 5, .abcdce => some (2, .ce)
  | _, _ => none

private lemma sec1Table_startV (i : Fin 6) (p : B) (j : Fin 3) (q : B)
    (h : sec1Table i p = some (j, q)) : startV q = 1 := by
  have hcheck : ∀ i' : Fin 6, ∀ p' : B,
      match sec1Table i' p' with
      | some (_, q') => startV q' = 1
      | none => True := by
    intro i' p'; fin_cases i' <;> cases p' <;> (dsimp only [sec1Table]; try trivial; try decide)
  have := hcheck i p
  rw [h] at this
  exact this

private def sec1 (x : Fin 6 → P 0) : Fin 3 → P 1 :=
  fun j =>
    ⟨∑ i : Fin 6, ∑ p : B,
        match sec1Table i p with
        | some (j', q) => if j' = j then (x i).1.coeff p • bvec q else 0
        | none => 0, by
      refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun p _ => ?_
      cases h : sec1Table i p with
      | none => exact (P 1).zero_mem
      | some jq =>
        rcases jq with ⟨j', q⟩
        dsimp only
        split_ifs
        · rw [← algebraMap_smul A _ _]; exact (P 1).smul_mem (algebraMap (ZMod 2) A _) (bvec_mem_P 1 q (sec1Table_startV i p j' q h))
        · exact (P 1).zero_mem⟩

private lemma sec1_val (x : Fin 6 → P 0) (j : Fin 3) :
    (sec1 x j).1 = ∑ i : Fin 6, ∑ p : B,
      match sec1Table i p with
      | some (j', q) => if j' = j then (x i).1.coeff p • bvec q else 0
      | none => 0 :=
  rfl

private def d1BasisCoeff (j : Fin 3) (q : B) (k : Fin 6) (r : B) : ZMod 2 :=
  match k with
  | 0 => 0
  | 1 => (if j = 0 ∧ mulTable q .a = some r then 1 else 0) +
         (if j = 1 ∧ mulTable q .a = some r then 1 else 0)
  | 2 => if j = 0 ∧ mulTable q .ab = some r then 1 else 0
  | 3 => if j = 1 ∧ mulTable q .abcd = some r then 1 else 0
  | 4 => if j = 2 ∧ mulTable q .ab = some r then 1 else 0
  | 5 => if j = 2 ∧ mulTable q .abcd = some r then 1 else 0

private def d0BasisCoeff (i : Fin 6) (p z : B) : ZMod 2 :=
  if mulTable z p = some (gens0 i) then 1 else 0

private def corrBasisCoeff (z : B) (k : Fin 6) (r : B) : ZMod 2 :=
  if (sec0Table z).1 = k ∧ (sec0Table z).2 = r then 1 else 0

private def actDualOpt (i : Fin 6) (p : B) : Option B :=
  match i, p with
  | 0, .e0 => some .abcdce | 0, .a => some .bcdce | 0, .ab => some .cdce
  | 0, .abc => some .dce | 0, .abcd => some .ce | 0, .abcdc => some .e | 0, .abcdce => some .e0
  | 1, .e0 => some .a | 1, .a => some .e1
  | 2, .e0 => some .ab | 2, .a => some .b | 2, .ab => some .e1
  | 3, .e0 => some .abcd | 3, .a => some .bcd | 3, .ab => some .cd | 3, .abc => some .d | 3, .abcd => some .e1
  | 4, .e0 => some .abc | 4, .a => some .bc | 4, .ab => some .c | 4, .abc => some .e2
  | 5, .e0 => some .abcdc | 5, .a => some .bcdc | 5, .ab => some .cdc | 5, .abc => some .dc | 5, .abcd => some .c | 5, .abcdc => some .e2
  | _, _ => none

private lemma actDualOpt_spec (i : Fin 6) (p z : B) (hp : startV p = 0) :
    mulTable z p = some (gens0 i) ↔ actDualOpt i p = some z := by
  have hp0 : p = .e0 ∨ p = .a ∨ p = .ab ∨ p = .abc ∨ p = .abcd ∨ p = .abcdc ∨ p = .abcdce := by
    cases p <;> simp [startV] at hp ⊢
  have hboth : ∀ i' : Fin 6, ∀ p' : B,
      (p' = .e0 ∨ p' = .a ∨ p' = .ab ∨ p' = .abc ∨ p' = .abcd ∨ p' = .abcdc ∨ p' = .abcdce) →
      ∀ z' : B, mulTable z' p' = some (gens0 i') ↔ actDualOpt i' p' = some z' := by
    intro i' p' hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases i' <;> decide
  exact hboth i p hp0 z

private def P0List : Fin 7 → B
  | 0 => .e0 | 1 => .a | 2 => .ab | 3 => .abc | 4 => .abcd | 5 => .abcdc | 6 => .abcdce

private lemma mem_P0List {p : B} (hp : startV p = 0) : ∃ a : Fin 7, P0List a = p := by
  cases p <;> simp [startV] at hp
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨6, rfl⟩

private lemma homotopy_basis_fast (i k : Fin 6) (a b : Fin 7) :
    (match sec1Table i (P0List a) with
     | some (j, q) => d1BasisCoeff j q k (P0List b)
     | none => 0) +
    (match actDualOpt i (P0List a) with
     | some z => corrBasisCoeff z k (P0List b)
     | none => 0) =
    if i = k ∧ P0List a = P0List b then 1 else 0 := by
  revert i k a b; decide +kernel

private lemma homotopy_basis (i k : Fin 6) (p r : B) (hp : startV p = 0) (hr : startV r = 0) :
    (match sec1Table i p with
     | some (j, q) => d1BasisCoeff j q k r
     | none => 0) +
    (∑ z : B, d0BasisCoeff i p z * corrBasisCoeff z k r) =
    if i = k ∧ p = r then 1 else 0 := by
  have hsum : (∑ z : B, d0BasisCoeff i p z * corrBasisCoeff z k r) =
      match actDualOpt i p with
      | some z => corrBasisCoeff z k r
      | none => 0 := by
    cases ha : actDualOpt i p with
    | none =>
      refine Finset.sum_eq_zero fun z _ => ?_
      have hne : mulTable z p ≠ some (gens0 i) := fun hm => by
        have := (actDualOpt_spec i p z hp).mp hm; rw [ha] at this; cases this
      simp [d0BasisCoeff, hne]
    | some z0 =>
      rw [Finset.sum_eq_single z0]
      · have hm := (actDualOpt_spec i p z0 hp).mpr ha
        simp [d0BasisCoeff, hm]
      · intro z _ hz
        have hne : mulTable z p ≠ some (gens0 i) := fun hm => by
          have := (actDualOpt_spec i p z hp).mp hm; rw [ha] at this; exact hz (Option.some.inj this).symm
        simp [d0BasisCoeff, hne]
      · intro hz; exact (hz (Finset.mem_univ z0)).elim
  rw [hsum]
  obtain ⟨a, rfl⟩ := mem_P0List hp
  obtain ⟨b, rfl⟩ := mem_P0List hr
  exact homotopy_basis_fast i k a b

private lemma d1_sec1_add_corr_d0 (x : Fin 6 → P 0) :
    d1 (sec1 x) + corr (d0 x) = x := by
  funext k; apply Subtype.ext; apply A.ext_coeff; intro r
  change (d1 (sec1 x) k).1.coeff r + (corr (d0 x) k).1.coeff r = (x k).1.coeff r
  by_cases hr : startV r = 0
  swap
  · rw [(mem_P_iff 0 _).mp (d1 (sec1 x) k).2 r hr,
        (mem_P_iff 0 _).mp (corr (d0 x) k).2 r hr,
        (mem_P_iff 0 _).mp (x k).2 r hr, add_zero]
  have h1 : (d1 (sec1 x) k).1.coeff r =
      ∑ i : Fin 6, ∑ p : B, (x i).1.coeff p *
        match sec1Table i p with
        | some (j, q) => d1BasisCoeff j q k r
        | none => 0 := by
    have hmul : ∀ (j : Fin 3) (g : B),
        ((sec1 x j).1 * bvec g).coeff r =
        ∑ i : Fin 6, ∑ p : B, (x i).1.coeff p *
          match sec1Table i p with
          | some (j', q) => if j' = j ∧ mulTable q g = some r then 1 else 0
          | none => 0 := by
      intro j g
      rw [sec1_val, Finset.sum_mul, coeff_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, coeff_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      cases sec1Table i p with
      | none => simp [coeff_zero]
      | some jq =>
        rcases jq with ⟨j', q⟩
        by_cases hj : j' = j
        · subst hj
          simp only [if_true, true_and, smul_mul_A, bvec_mul_bvec]
          cases hm : mulTable q g with
          | none => simp [coeff_zero]
          | some u =>
            rw [coeff_smul, coeff_bvec]
            by_cases hur : u = r
            · subst hur; simp
            · simp [Ne.symm hur, hur]
        · simp [hj, coeff_zero]
    fin_cases k
    · change (0 : A).coeff r = _
      rw [coeff_zero]
      refine (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun p _ => ?_).symm
      cases sec1Table i p <;> simp [d1BasisCoeff]
    · change ((sec1 x 0).1 * bvec .a + (sec1 x 1).1 * bvec .a).coeff r = _
      rw [coeff_add, hmul 0 .a, hmul 1 .a, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      cases sec1Table i p with
      | none => simp
      | some jq => rcases jq with ⟨j', q⟩; simp [d1BasisCoeff, mul_add]
    · change ((sec1 x 0).1 * bvec .ab).coeff r = _
      rw [hmul 0 .ab]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
      cases sec1Table i p with | none => simp | some jq => rfl
    · change ((sec1 x 1).1 * bvec .abcd).coeff r = _
      rw [hmul 1 .abcd]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
      cases sec1Table i p with | none => simp | some jq => rfl
    · change ((sec1 x 2).1 * bvec .ab).coeff r = _
      rw [hmul 2 .ab]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
      cases sec1Table i p with | none => simp | some jq => rfl
    · change ((sec1 x 2).1 * bvec .abcd).coeff r = _
      rw [hmul 2 .abcd]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
      cases sec1Table i p with | none => simp | some jq => rfl
  have h2 : (corr (d0 x) k).1.coeff r =
      ∑ i : Fin 6, ∑ p : B, (x i).1.coeff p *
        ∑ z : B, d0BasisCoeff i p z * corrBasisCoeff z k r := by
    rw [corr_val, coeff_sum]
    have hstep1 :
        (∑ z : B, (if (sec0Table z).1 = k then (d0 x).toLin (bvec z) • bvec (sec0Table z).2 else 0).coeff r) =
        ∑ z : B, (d0 x).toLin (bvec z) * corrBasisCoeff z k r := by
      refine Finset.sum_congr rfl fun z _ => ?_
      unfold corrBasisCoeff
      split_ifs with h1 h2 h3
      · simp [coeff_smul, coeff_bvec, h2.2]
      · have hne : r ≠ (sec0Table z).2 := fun heq => h2 ⟨h1, heq.symm⟩
        simp [coeff_smul, coeff_bvec, hne]
      · exact (h1 h3.1).elim
      · simp [coeff_zero]
    rw [hstep1]
    have hd0z : ∀ z : B, (d0 x).toLin (bvec z) =
        ∑ i : Fin 6, ∑ p : B, (x i).1.coeff p * d0BasisCoeff i p z := by
      intro z
      rw [d0_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_mul]
      rw [Finset.sum_eq_single z]
      · refine Finset.sum_congr rfl fun p _ => ?_
        simp [coeff_bvec, d0BasisCoeff]
      · intro w _ hw; simp [coeff_bvec, hw]
      · intro hw; exact (hw (Finset.mem_univ z)).elim
    simp_rw [hd0z, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => mul_assoc _ _ _
  rw [h1, h2, ← Finset.sum_add_distrib]
  have hcomb :
      (∑ i : Fin 6, ((∑ p : B, (x i).1.coeff p * match sec1Table i p with | some (j, q) => d1BasisCoeff j q k r | none => 0) +
        ∑ p : B, (x i).1.coeff p * ∑ z : B, d0BasisCoeff i p z * corrBasisCoeff z k r)) =
      ∑ i : Fin 6, ∑ p : B, if i = k ∧ p = r then (x k).1.coeff r else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← mul_add]
    by_cases hp : startV p = 0
    · rw [homotopy_basis i k p r hp hr]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩; simp
      · simp
    · have hx0 : (x i).1.coeff p = 0 := (mem_P_iff 0 (x i).1).mp (x i).2 p hp
      rw [hx0, zero_mul]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩; exact hx0.symm
      · rfl
  rw [hcomb, Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single r]
    · simp
    · intro p _ hp; simp [hp]
    · intro hr; exact (hr (Finset.mem_univ r)).elim
  · intro i _ hi; simp [hi]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

private lemma ker_d0_le_range_d1 {x : Fin 6 → P 0} (hx : d0 x = 0) :
    ∃ y : Fin 3 → P 1, d1 y = x := by
  refine ⟨sec1 x, ?_⟩
  have h := d1_sec1_add_corr_d0 x
  have hcorr0 : corr (0 : DualA (ZMod 2) A) = 0 := by
    funext i; apply Subtype.ext; apply A.ext_coeff; intro b
    change (∑ z : B, if (sec0Table z).1 = i then (0 : ZMod 2) • bvec (sec0Table z).2 else 0).coeff b = 0
    simp [coeff_zero]
  rw [hx, hcorr0, add_zero] at h
  exact h

private lemma hom_Pv_S2_eq_zero {v : Fin 3} (hv : v ≠ 2) (f : P v →ₗ[A] S 2) : f = 0 := by
  ext x
  have hx : x = x.1 • ⟨E v, E_mem_P v⟩ := Subtype.ext x.2.symm
  have hE : (⟨E v, E_mem_P v⟩ : P v) = E v • ⟨E v, E_mem_P v⟩ := Subtype.ext (by
    change E v = E v * E v; rw [E_mul_E, if_pos rfl])
  have hfE : f ⟨E v, E_mem_P v⟩ = 0 := by
    conv_lhs => rw [hE]
    rw [map_smul]
    apply S.ext_val
    change (E v).coeff .e2 * _ = 0
    have : (E v).coeff .e2 = 0 := by
      fin_cases v <;> simp [E, idemp, coeff_bvec] at hv ⊢
    simp [this]
  rw [hx, map_smul, hfE, smul_zero]; rfl

private def singlePi (v : Fin 3) (n : ℕ) (i : Fin n) : P v →ₗ[A] (Fin n → P v) where
  toFun x j := if j = i then x else 0
  map_add' x y := by funext j; by_cases h : j = i <;> simp [h]
  map_smul' a x := by funext j; by_cases h : j = i <;> simp [h]

private lemma hom_pi_Pv_S2_eq_zero {v : Fin 3} (hv : v ≠ 2) (n : ℕ) (f : (Fin n → P v) →ₗ[A] S 2) :
    f = 0 := by
  apply LinearMap.ext; intro x
  have hx : x = ∑ i : Fin n, singlePi v n i (x i) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [singlePi]
    · intro i _ hi; simp [singlePi, Ne.symm hi]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [hx, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hcomp : f.comp (singlePi v n i) = 0 := hom_Pv_S2_eq_zero hv _
  exact LinearMap.congr_fun hcomp (x i)

private lemma ext0_dualA_S2_eq_zero (α : Abelian.Ext.{0} (ModuleCat.of A (DualA (ZMod 2) A)) (ModuleCat.of A (S 2)) 0) :
    α = 0 := by
  let f : DualA (ZMod 2) A →ₗ[A] S 2 := (Abelian.Ext.homEquiv₀ α).hom
  have hcomp : f.comp d0 = 0 := hom_pi_Pv_S2_eq_zero (v := 0) (by decide) 6 (f.comp d0)
  have hf0 : f = 0 := by
    ext φ
    obtain ⟨x, rfl⟩ := d0_surjective φ
    exact LinearMap.congr_fun hcomp x
  have hhom : Abelian.Ext.homEquiv₀ α = 0 := by
    ext φ; exact LinearMap.congr_fun hf0 φ
  have h := Abelian.Ext.mk₀_homEquiv₀_apply α
  rw [hhom, Abelian.Ext.mk₀_zero] at h
  exact h.symm

private lemma d0_d1_pair_cancel (g1 t1 g2 t2 : B)
    (hdec : ∀ b q : B, startV q = 1 →
      (if (mulTable q g1).bind (mulTable b ·) = some t1 then (1 : ZMod 2) else 0) +
      (if (mulTable q g2).bind (mulTable b ·) = some t2 then (1 : ZMod 2) else 0) = 0)
    (b : B) (x : P 1) :
    (bvec b * (x.1 * bvec g1)).coeff t1 + (bvec b * (x.1 * bvec g2)).coeff t2 = 0 := by
  have heval : ∀ (g t : B),
      (bvec b * (x.1 * bvec g)).coeff t =
      ∑ q : B, x.1.coeff q * (if (mulTable q g).bind (mulTable b ·) = some t then 1 else 0) := by
    intro g t
    conv_lhs => rw [eq_sum_bvec x.1, Finset.sum_mul, Finset.mul_sum]
    rw [coeff_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [smul_mul_A, mul_smul_A, coeff_smul, bvec_mul_bvec]
    cases hqg : mulTable q g with
    | none => simp [coeff_zero]
    | some u =>
      dsimp only [Option.bind]
      rw [bvec_mul_bvec]
      congr 1
      have hopt : ∀ opt : Option B,
          (match opt with | some z => bvec z | none => 0).coeff t =
          if opt = some t then 1 else 0 := by
        intro opt
        cases opt with
        | none => simp [coeff_zero]
        | some w =>
          rw [coeff_bvec]
          by_cases hwt : w = t
          · subst hwt; simp
          · simp [Ne.symm hwt, hwt]
      exact hopt (mulTable b u)
  rw [heval g1 t1, heval g2 t2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [← mul_add]
  by_cases hq : startV q = 1
  · rw [hdec b q hq, mul_zero]
  · rw [(mem_P_iff 1 x.1).mp x.2 q hq, zero_mul]

private lemma d0_d1_check0 : ∀ b q : B, startV q = 1 →
    (if (mulTable q .a).bind (mulTable b ·) = some .a then (1 : ZMod 2) else 0) +
    (if (mulTable q .ab).bind (mulTable b ·) = some .ab then (1 : ZMod 2) else 0) = 0 := by
  decide +kernel

private lemma d0_d1_check1 : ∀ b q : B, startV q = 1 →
    (if (mulTable q .a).bind (mulTable b ·) = some .a then (1 : ZMod 2) else 0) +
    (if (mulTable q .abcd).bind (mulTable b ·) = some .abcd then (1 : ZMod 2) else 0) = 0 := by
  decide +kernel

private lemma d0_d1_check2 : ∀ b q : B, startV q = 1 →
    (if (mulTable q .ab).bind (mulTable b ·) = some .abc then (1 : ZMod 2) else 0) +
    (if (mulTable q .abcd).bind (mulTable b ·) = some .abcdc then (1 : ZMod 2) else 0) = 0 := by
  decide +kernel

private lemma d0_d1_eq_zero (y : Fin 3 → P 1) : d0 (d1 y) = 0 := by
  have hlin : (d0 (d1 y)).toLin = (0 : DualA (ZMod 2) A).toLin := by
    apply LinearMap.ext; intro w
    rw [eq_sum_bvec w, map_sum]
    change (∑ b : B, (d0 (d1 y)).toLin (w.coeff b • bvec b)) = 0
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [map_smul, smul_eq_mul]
    have hb : (d0 (d1 y)).toLin (bvec b) = 0 := by
      rw [d0_apply, Fin.sum_univ_six]
      change (bvec b * 0).coeff .abcdce +
        (bvec b * ((y 0).1 * bvec .a + (y 1).1 * bvec .a)).coeff .a +
        (bvec b * ((y 0).1 * bvec .ab)).coeff .ab +
        (bvec b * ((y 1).1 * bvec .abcd)).coeff .abcd +
        (bvec b * ((y 2).1 * bvec .ab)).coeff .abc +
        (bvec b * ((y 2).1 * bvec .abcd)).coeff .abcdc = 0
      rw [mul_zero, coeff_zero, zero_add, mul_add, coeff_add]
      have h0 := d0_d1_pair_cancel .a .a .ab .ab d0_d1_check0 b (y 0)
      have h1 := d0_d1_pair_cancel .a .a .abcd .abcd d0_d1_check1 b (y 1)
      have h2 := d0_d1_pair_cancel .ab .abc .abcd .abcdc d0_d1_check2 b (y 2)
      linear_combination h0 + h1 + h2
    rw [hb, mul_zero]
  exact hlin

private lemma ext1_dualA_S2_eq_zero (α : Abelian.Ext.{0} (ModuleCat.of A (DualA (ZMod 2) A)) (ModuleCat.of A (S 2)) 1) :
    α = 0 := by
  let sc := kerShortComplex d0
  have hsc : sc.ShortExact := kerShortComplex_shortExact d0 d0_surjective
  haveI : CategoryTheory.Projective sc.X₂ :=
    ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of A (Fin 6 → P 0))
  haveI : HasProjectiveDimensionLT sc.X₂ 1 :=
    (projective_iff_hasProjectiveDimensionLT_one (X := sc.X₂)).mp inferInstance
  have hα0 : (Abelian.Ext.mk₀ sc.g).comp α (zero_add 1) = 0 :=
    Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT _ 1 le_rfl
  obtain ⟨x₁, hx₁⟩ := Abelian.Ext.contravariant_sequence_exact₃ hsc (ModuleCat.of A (S 2)) α hα0 (n₀ := 0) (by rfl)
  let u : LinearMap.ker d0 →ₗ[A] S 2 := (Abelian.Ext.homEquiv₀ x₁).hom
  let d1' : (Fin 3 → P 1) →ₗ[A] LinearMap.ker d0 :=
    LinearMap.codRestrict (LinearMap.ker d0) d1 (fun y => LinearMap.mem_ker.mpr (d0_d1_eq_zero y))
  have hcomp : u.comp d1' = 0 := hom_pi_Pv_S2_eq_zero (v := 1) (by decide) 3 (u.comp d1')
  have hu0 : u = 0 := by
    ext x
    obtain ⟨y, hy⟩ := ker_d0_le_range_d1 x.2
    have hxy : d1' y = x := Subtype.ext hy
    rw [← hxy]
    exact LinearMap.congr_fun hcomp y
  have hx₁0 : x₁ = 0 := by
    have hhom : Abelian.Ext.homEquiv₀ x₁ = 0 := by
      ext x; exact LinearMap.congr_fun hu0 x
    have h := Abelian.Ext.mk₀_homEquiv₀_apply x₁
    rw [hhom, Abelian.Ext.mk₀_zero] at h
    exact h.symm
  rw [← hx₁, hx₁0]
  exact Abelian.Ext.comp_zero _ _ _ _ _

private lemma two_le_cograde_S2 : (2 : ℕ∞) ≤ cograde (ZMod 2) A (ModuleCat.of A (S 2)) := by
  unfold cograde
  refine le_iInf₂ fun i hi => ?_
  match i with
  | 0 =>
    exfalso
    rcases hi with ⟨α, β, hαβ⟩
    exact hαβ ((ext0_dualA_S2_eq_zero α).trans (ext0_dualA_S2_eq_zero β).symm)
  | 1 =>
    exfalso
    rcases hi with ⟨α, β, hαβ⟩
    exact hαβ ((ext1_dualA_S2_eq_zero α).trans (ext1_dualA_S2_eq_zero β).symm)
  | k + 2 =>
    exact_mod_cast Nat.le_add_left 2 k

private lemma two_le_codepth : (2 : ℕ∞) ≤ codepth (ZMod 2) A := by
  unfold codepth
  exact le_trans two_le_cograde_S2
    (le_iSup_of_le (ModuleCat.of A (S 2)) (le_iSup_of_le (instIsSimpleS 2) le_rfl))

private lemma disproof_main : ¬ (type_of% @OMA.S_mo_466999.main) := by
  intro hmain
  have heq := hmain (ZMod 2) A (by rw [domDim_eq_one]; decide) (by rw [domDim_eq_one, depth_eq_one])
  have h2le1 : (2 : ℕ∞) ≤ 1 := by
    calc
      (2 : ℕ∞) ≤ codepth (ZMod 2) A := two_le_codepth
      _ = domDim A := heq
      _ = 1 := domDim_eq_one
  exact (by decide : ¬ ((2 : ℕ∞) ≤ 1)) h2le1

end OMA.P_mo_466999

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466999.main) :=
  OMA.P_mo_466999.disproof_main
