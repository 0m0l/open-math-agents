import OMAReductions.R_oeis_a288760_R1

/-!
# Proof of oeis-a288760.R1.H1: `(S 5).card ≤ 37761`

We certify `S 4 ⊆ T4` via balanced binary search trees of reduced pairs `(p, q)` for steps `0..4`,
then certify `S 5 ⊆ M5` where `M5` is a balanced binary search tree of 256-bit numerator bitmask
blocks indexed by `key = q * 512 + p / 256`, and finally bound `M5.toFinset.card ≤ M5.popcount = 37761`.
-/

namespace OMA.P_oeis_a288760_R1_H1

open OMA.S_oeis_a288760

private lemma nat_beq_self (a : ℕ) : Nat.beq a a = true := Nat.beq_eq.mpr rfl
private lemma nat_beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hq : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.beq_eq.mp hq) h
private lemma nat_ble_false {a b : ℕ} (h : b < a) : Nat.ble a b = false := by
  cases hq : Nat.ble a b with
  | false => rfl
  | true => have := Nat.ble_eq.mp hq; omega

private def toRatP (x : ℕ × ℕ) : ℚ := (x.1 : ℚ) / (x.2 : ℚ)

-- Part 1: Pair BST for steps 0 -> 1 -> 2 -> 3 -> 4
private inductive PTree where
  | leaf : PTree
  | node (p q : ℕ) (l r : PTree) : PTree

private def PTree.toList : PTree → List (ℕ × ℕ)
  | .leaf => []
  | .node p q l r => (p, q) :: (l.toList ++ r.toList)

private def PTree.allPos : PTree → Bool
  | .leaf => true
  | .node _ q l r => Nat.ble 1 q && l.allPos && r.allPos

private theorem allPos_sound : ∀ (t : PTree), t.allPos = true → ∀ x ∈ t.toList, 0 < x.2
  | .leaf, _, _, hx => by cases hx
  | .node p q l r, h, x, hx => by
    simp only [PTree.allPos, Bool.and_eq_true, Nat.ble_eq] at h
    rcases h with ⟨⟨hq, hl⟩, hr⟩
    simp only [PTree.toList, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · exact hq
    · exact allPos_sound l hl x hx
    · exact allPos_sound r hr x hx

private def PTree.mem : PTree → ℕ → ℕ → Bool
  | .leaf, _, _ => false
  | .node a b l r, p, q =>
    let k1 := p * 1024 + q
    let k2 := a * 1024 + b
    if Nat.beq k1 k2 then Nat.beq p a && Nat.beq q b
    else if Nat.ble (k1 + 1) k2 then l.mem p q
    else r.mem p q

private theorem mem_toList_of_ptree {t : PTree} {p q : ℕ} (h : t.mem p q = true) :
    (p, q) ∈ t.toList := by
  induction t with
  | leaf => simp [PTree.mem] at h
  | node a b l r ihl ihr =>
    simp only [PTree.mem] at h
    split_ifs at h with heq hlt
    · simp only [Bool.and_eq_true, Nat.beq_eq] at h
      rcases h with ⟨rfl, rfl⟩
      simp [PTree.toList]
    · simp only [PTree.toList, List.mem_cons, List.mem_append]
      exact Or.inr (Or.inl (ihl h))
    · simp only [PTree.toList, List.mem_cons, List.mem_append]
      exact Or.inr (Or.inr (ihr h))

private def PTree.memRed (t : PTree) (num den : ℕ) : Bool :=
  if Nat.beq den 0 then t.mem 0 1
  else
    let g := Nat.gcd num den
    t.mem (num / g) (den / g)

private theorem mem_listFinset_of_ptree {t : PTree} {p q : ℕ} (h : t.mem p q = true) :
    ((p : ℚ) / (q : ℚ)) ∈ (t.toList.map toRatP).toFinset :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨(p, q), mem_toList_of_ptree h, rfl⟩)

private theorem mem_listFinset_of_ptreeRed {t : PTree} {num den : ℕ}
    (h : t.memRed num den = true) :
    ((num : ℚ) / (den : ℚ)) ∈ (t.toList.map toRatP).toFinset := by
  by_cases hden : den = 0
  · subst hden
    simp only [PTree.memRed, nat_beq_self, ↓reduceIte] at h
    simpa using mem_listFinset_of_ptree h
  · have hbeq : Nat.beq den 0 = false := nat_beq_false hden
    simp only [PTree.memRed, hbeq, Bool.false_eq_true, ↓reduceIte] at h
    have hmem := mem_listFinset_of_ptree h
    have hg : 0 < Nat.gcd num den := Nat.gcd_pos_of_pos_right num (Nat.pos_of_ne_zero hden)
    have heq : ((num / Nat.gcd num den : ℕ) : ℚ) / ((den / Nat.gcd num den : ℕ) : ℚ) =
        (num : ℚ) / (den : ℚ) := by
      have hgq : ((Nat.gcd num den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
      have hd1 : (num / Nat.gcd num den) * Nat.gcd num den = num :=
        Nat.div_mul_cancel (Nat.gcd_dvd_left num den)
      have hd2 : (den / Nat.gcd num den) * Nat.gcd num den = den :=
        Nat.div_mul_cancel (Nat.gcd_dvd_right num den)
      have hnum : ((num / Nat.gcd num den : ℕ) : ℚ) * ((Nat.gcd num den : ℕ) : ℚ) = (num : ℚ) := by
        exact_mod_cast hd1
      have hden' : ((den / Nat.gcd num den : ℕ) : ℚ) * ((Nat.gcd num den : ℕ) : ℚ) = (den : ℚ) := by
        exact_mod_cast hd2
      rw [← hnum, ← hden', mul_div_mul_right _ _ hgq]
    rwa [heq] at hmem

private def checkSelfP (t : PTree) (x : ℕ × ℕ) : Bool :=
  let (a, b) := x
  t.memRed (2 * a) b &&
  t.mem 0 1 &&
  t.memRed (a * a) (b * b) &&
  (if Nat.beq a 0 then t.mem 0 1 else t.mem 1 1)

private def checkSymPairP (t : PTree) (x y : ℕ × ℕ) : Bool :=
  let (a, b) := x
  let (c, d) := y
  let ad := a * d
  let bc := b * c
  let bd := b * d
  t.memRed (ad + bc) bd &&
  t.memRed (if Nat.ble bc ad then ad - bc else bc - ad) bd &&
  t.memRed (a * c) bd &&
  (if Nat.beq c 0 then t.mem 0 1
   else if Nat.beq a 0 then t.mem 0 1
   else
     let g := Nat.gcd ad bc
     let p := ad / g
     let q := bc / g
     t.mem p q && t.mem q p)

private def checkPairsP (t : PTree) : List (ℕ × ℕ) → Bool
  | [] => true
  | x :: xs => checkSelfP t x && xs.all (checkSymPairP t x) && checkPairsP t xs

private theorem ops_mem_of_checkSelfP {t : PTree} {x : ℕ × ℕ}
    (hx : 0 < x.2) (h : checkSelfP t x = true) :
    ∀ r ∈ ({toRatP x + toRatP x, toRatP x - toRatP x, toRatP x * toRatP x, toRatP x / toRatP x} : Finset ℚ),
      0 ≤ r → r ∈ (t.toList.map toRatP).toFinset := by
  rcases x with ⟨a, b⟩
  simp only [checkSelfP, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hadd, hsub⟩, hmul⟩, hdiv⟩
  have hb : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
  intro r hr _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · have h1 := mem_listFinset_of_ptreeRed hadd
    have heq : ((2 * a : ℕ) : ℚ) / (b : ℚ) = toRatP (a, b) + toRatP (a, b) := by
      simp only [toRatP, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hb]; ring
    rwa [heq] at h1
  · simpa [toRatP] using mem_listFinset_of_ptree hsub
  · have h1 := mem_listFinset_of_ptreeRed hmul
    have heq : ((a * a : ℕ) : ℚ) / ((b * b : ℕ) : ℚ) = toRatP (a, b) * toRatP (a, b) := by
      simp only [toRatP, Nat.cast_mul]; ring
    rwa [heq] at h1
  · by_cases ha : a = 0
    · subst ha
      simp only [nat_beq_self, ↓reduceIte] at hdiv
      simpa [toRatP] using mem_listFinset_of_ptree hdiv
    · have hbeq : Nat.beq a 0 = false := nat_beq_false ha
      rw [hbeq] at hdiv
      simp only [Bool.false_eq_true, ↓reduceIte] at hdiv
      have haq : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha
      have h1 := mem_listFinset_of_ptree hdiv
      have heq : ((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) = toRatP (a, b) / toRatP (a, b) := by
        simp only [toRatP, Nat.cast_one, div_one]
        exact (div_self (div_ne_zero haq hb)).symm
      rwa [heq] at h1

private theorem ops_mem_of_checkSymPairP {t : PTree} {x y : ℕ × ℕ}
    (hx : 0 < x.2) (hy : 0 < y.2) (h : checkSymPairP t x y = true) :
    (∀ r ∈ ({toRatP x + toRatP y, toRatP x - toRatP y, toRatP x * toRatP y, toRatP x / toRatP y} : Finset ℚ),
      0 ≤ r → r ∈ (t.toList.map toRatP).toFinset) ∧
    (∀ r ∈ ({toRatP y + toRatP x, toRatP y - toRatP x, toRatP y * toRatP x, toRatP y / toRatP x} : Finset ℚ),
      0 ≤ r → r ∈ (t.toList.map toRatP).toFinset) := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  simp only [checkSymPairP, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hadd, hsub⟩, hmul⟩, hdiv⟩
  have hb : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
  have hd : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
  have hbpos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hx
  have hdpos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hy
  have hadd_mem : toRatP (a, b) + toRatP (c, d) ∈ (t.toList.map toRatP).toFinset := by
    have h1 := mem_listFinset_of_ptreeRed hadd
    have heq : ((a * d + b * c : ℕ) : ℚ) / ((b * d : ℕ) : ℚ) = toRatP (a, b) + toRatP (c, d) := by
      simp only [toRatP, Nat.cast_add, Nat.cast_mul]; field_simp [hb, hd]
    rwa [heq] at h1
  have hmul_mem : toRatP (a, b) * toRatP (c, d) ∈ (t.toList.map toRatP).toFinset := by
    have h1 := mem_listFinset_of_ptreeRed hmul
    have heq : ((a * c : ℕ) : ℚ) / ((b * d : ℕ) : ℚ) = toRatP (a, b) * toRatP (c, d) := by
      simp only [toRatP, Nat.cast_mul]; ring
    rwa [heq] at h1
  have hdivs : toRatP (a, b) / toRatP (c, d) ∈ (t.toList.map toRatP).toFinset ∧
      toRatP (c, d) / toRatP (a, b) ∈ (t.toList.map toRatP).toFinset := by
    by_cases hc : c = 0
    · subst hc
      simp only [nat_beq_self, ↓reduceIte] at hdiv
      have hz := mem_listFinset_of_ptree hdiv
      exact ⟨by simpa [toRatP] using hz, by simpa [toRatP] using hz⟩
    · have hbc : Nat.beq c 0 = false := nat_beq_false hc
      rw [hbc] at hdiv
      simp only [Bool.false_eq_true, ↓reduceIte] at hdiv
      by_cases ha : a = 0
      · subst ha
        simp only [nat_beq_self, ↓reduceIte] at hdiv
        have hz := mem_listFinset_of_ptree hdiv
        exact ⟨by simpa [toRatP] using hz, by simpa [toRatP] using hz⟩
      · have hba : Nat.beq a 0 = false := nat_beq_false ha
        rw [hba] at hdiv
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hdiv
        rcases hdiv with ⟨hd1, hd2⟩
        have haq : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha
        have hcq : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc
        set g := Nat.gcd (a * d) (b * c)
        have hg : 0 < g := Nat.gcd_pos_of_pos_left (b * c) (Nat.mul_pos (Nat.pos_of_ne_zero ha) hy)
        have hgq : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
        have had : ((a * d / g : ℕ) : ℚ) * (g : ℚ) = ((a * d : ℕ) : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left (a * d) (b * c))
        have hbc' : ((b * c / g : ℕ) : ℚ) * (g : ℚ) = ((b * c : ℕ) : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right (a * d) (b * c))
        constructor
        · have h1 := mem_listFinset_of_ptree hd1
          have heq : ((a * d / g : ℕ) : ℚ) / ((b * c / g : ℕ) : ℚ) = toRatP (a, b) / toRatP (c, d) := by
            rw [← mul_div_mul_right _ _ hgq, had, hbc']
            simp only [toRatP, Nat.cast_mul]; field_simp [hb, hd, hcq]
          rwa [heq] at h1
        · have h2 := mem_listFinset_of_ptree hd2
          have heq : ((b * c / g : ℕ) : ℚ) / ((a * d / g : ℕ) : ℚ) = toRatP (c, d) / toRatP (a, b) := by
            rw [← mul_div_mul_right _ _ hgq, hbc', had]
            simp only [toRatP, Nat.cast_mul]; field_simp [hb, hd, haq]
          rwa [heq] at h2
  constructor
  · intro r hr hnn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hadd_mem
    · have hle : b * c ≤ a * d := by
        have hq : (c : ℚ) / (d : ℚ) ≤ (a : ℚ) / (b : ℚ) := by simp only [toRatP] at hnn; linarith
        have hq2 : (c : ℚ) * (b : ℚ) ≤ (a : ℚ) * (d : ℚ) := by rwa [div_le_div_iff₀ hdpos hbpos] at hq
        exact_mod_cast (show (b : ℚ) * (c : ℚ) ≤ (a : ℚ) * (d : ℚ) by linarith)
      have hble : Nat.ble (b * c) (a * d) = true := Nat.ble_eq.mpr hle
      rw [hble, if_pos rfl] at hsub
      have h1 := mem_listFinset_of_ptreeRed hsub
      have heq : ((a * d - b * c : ℕ) : ℚ) / ((b * d : ℕ) : ℚ) = toRatP (a, b) - toRatP (c, d) := by
        rw [Nat.cast_sub hle]; simp only [toRatP, Nat.cast_mul]; field_simp [hb, hd]
      rwa [heq] at h1
    · exact hmul_mem
    · exact hdivs.1
  · intro r hr hnn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · simpa [add_comm] using hadd_mem
    · have hle : a * d ≤ b * c := by
        have hq : (a : ℚ) / (b : ℚ) ≤ (c : ℚ) / (d : ℚ) := by simp only [toRatP] at hnn; linarith
        have hq2 : (a : ℚ) * (d : ℚ) ≤ (c : ℚ) * (b : ℚ) := by rwa [div_le_div_iff₀ hbpos hdpos] at hq
        exact_mod_cast (show (a : ℚ) * (d : ℚ) ≤ (b : ℚ) * (c : ℚ) by linarith)
      by_cases heq_ad : b * c ≤ a * d
      · have heq0 : a * d = b * c := le_antisymm hle heq_ad
        have hble : Nat.ble (b * c) (a * d) = true := Nat.ble_eq.mpr heq_ad
        rw [hble, if_pos rfl, heq0, Nat.sub_self] at hsub
        have h1 := mem_listFinset_of_ptreeRed hsub
        have hz : toRatP (c, d) - toRatP (a, b) = ((0 : ℕ) : ℚ) / ((b * d : ℕ) : ℚ) := by
          simp only [toRatP, Nat.cast_zero, zero_div]
          have hq : (a : ℚ) * (d : ℚ) = (b : ℚ) * (c : ℚ) := by exact_mod_cast heq0
          field_simp [hb, hd]; linarith
        rwa [← hz] at h1
      · have hble : Nat.ble (b * c) (a * d) = false := nat_ble_false (by omega)
        rw [hble] at hsub
        simp only [Bool.false_eq_true, ↓reduceIte] at hsub
        have h1 := mem_listFinset_of_ptreeRed hsub
        have heq : ((b * c - a * d : ℕ) : ℚ) / ((b * d : ℕ) : ℚ) = toRatP (c, d) - toRatP (a, b) := by
          rw [Nat.cast_sub hle]; simp only [toRatP, Nat.cast_mul]; field_simp [hb, hd]
        rwa [heq] at h1
    · simpa [mul_comm] using hmul_mem
    · exact hdivs.2

private theorem checkPairsP_sound {dst : PTree} :
    ∀ (l : List (ℕ × ℕ)),
      (∀ x ∈ l, 0 < x.2) →
      checkPairsP dst l = true →
      ∀ x ∈ l, ∀ y ∈ l,
        ∀ r ∈ ({toRatP x + toRatP y, toRatP x - toRatP y, toRatP x * toRatP y, toRatP x / toRatP y} : Finset ℚ),
          0 ≤ r → r ∈ (dst.toList.map toRatP).toFinset
  | [], _, _, _, hx, _, _, _, _, _ => by cases hx
  | a :: xs, hpos, hchk, x, hx, y, hy, r, hr, hnn => by
    simp only [checkPairsP, Bool.and_eq_true, List.all_eq_true] at hchk
    rcases hchk with ⟨⟨hself, hall⟩, htail⟩
    have ha_pos : 0 < a.2 := hpos a (List.mem_cons_self ..)
    have hxs_pos : ∀ z ∈ xs, 0 < z.2 := fun z hz => hpos z (List.mem_cons_of_mem a hz)
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hx
    · rcases hy with rfl | hy
      · exact ops_mem_of_checkSelfP ha_pos hself r hr hnn
      · exact (ops_mem_of_checkSymPairP ha_pos (hxs_pos y hy) (hall y hy)).1 r hr hnn
    · rcases hy with rfl | hy
      · exact (ops_mem_of_checkSymPairP ha_pos (hxs_pos x hx) (hall x hx)).2 r hr hnn
      · exact checkPairsP_sound xs hxs_pos htail x hx y hy r hr hnn

private theorem step_subset_ptree (k : ℕ) (src dst : PTree)
    (hprev : S k ⊆ (src.toList.map toRatP).toFinset)
    (hpos : src.allPos = true)
    (hchk : checkPairsP dst src.toList = true) :
    S (k + 1) ⊆ (dst.toList.map toRatP).toFinset := by
  intro r hr
  simp only [S, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_product] at hr
  rcases hr with ⟨⟨⟨u, v⟩, ⟨hu, hv⟩, hr⟩, hnn⟩
  have hu' := List.mem_toFinset.mp (hprev hu)
  have hv' := List.mem_toFinset.mp (hprev hv)
  rcases List.mem_map.mp hu' with ⟨x, hx, rfl⟩
  rcases List.mem_map.mp hv' with ⟨y, hy, rfl⟩
  exact checkPairsP_sound src.toList (allPos_sound src hpos) hchk x hx y hy r hr hnn

-- Part 2: 256-bit block bitmask BST for S 5
private inductive MTree where
  | leaf : MTree
  | node (key mask : ℕ) (l r : MTree) : MTree

private def MTree.lookup : MTree → ℕ → ℕ
  | .leaf, _ => 0
  | .node k m l r, key =>
    if Nat.beq key k then m
    else if Nat.ble (key + 1) k then l.lookup key
    else r.lookup key

private def MTree.mem (t : MTree) (p q : ℕ) : Bool :=
  Nat.ble (p + 1) 131072 && Nat.beq (((t.lookup (q * 512 + p / 256)) / 2 ^ (p % 256)) % 2) 1

private def MTree.memRed (t : MTree) (num den : ℕ) : Bool :=
  if Nat.beq den 0 then t.mem 0 1
  else
    let g := Nat.gcd num den
    t.mem (num / g) (den / g)

private def checkSelf (t : MTree) (x : ℕ × ℕ) : Bool :=
  let (a, b) := x
  t.memRed (2 * a) b &&
  t.mem 0 1 &&
  t.memRed (a * a) (b * b) &&
  (if Nat.beq a 0 then t.mem 0 1 else t.mem 1 1)

private def checkSymPair (t : MTree) (x y : ℕ × ℕ) : Bool :=
  let (a, b) := x
  let (c, d) := y
  let ad := a * d
  let bc := b * c
  let bd := b * d
  t.memRed (ad + bc) bd &&
  t.memRed (if Nat.ble bc ad then ad - bc else bc - ad) bd &&
  t.memRed (a * c) bd &&
  (if Nat.beq c 0 then t.mem 0 1
   else if Nat.beq a 0 then t.mem 0 1
   else
     let g := Nat.gcd ad bc
     let p := ad / g
     let q := bc / g
     t.mem p q && t.mem q p)

private def checkPairs (t : MTree) : List (ℕ × ℕ) → Bool
  | [] => true
  | x :: xs => checkSelf t x && xs.all (checkSymPair t x) && checkPairs t xs

private def checkRange (t : MTree) : ℕ → List (ℕ × ℕ) → Bool
  | 0, _ => true
  | _, [] => true
  | k + 1, x :: xs => checkSelf t x && xs.all (checkSymPair t x) && checkRange t k xs

private theorem checkPairs_of_range (t : MTree) :
    ∀ (n : ℕ) (l : List (ℕ × ℕ)),
      checkRange t n l = true → checkPairs t (l.drop n) = true → checkPairs t l = true
  | 0, l, _, hd => by simpa using hd
  | _ + 1, [], _, _ => rfl
  | k + 1, x :: xs, hr, hd => by
    simp only [checkRange, Bool.and_eq_true] at hr
    simp only [List.drop_succ_cons] at hd
    simp only [checkPairs, Bool.and_eq_true]
    exact ⟨hr.1, checkPairs_of_range t k xs hr.2 hd⟩

private def bitSet (m : ℕ) : Finset ℕ :=
  (Finset.range (Nat.log 2 m + 1)).filter (fun p => (m / 2 ^ p) % 2 = 1)

private theorem mem_bitSet_of_div_mod {m p : ℕ} (h : Nat.beq ((m / 2 ^ p) % 2) 1 = true) :
    p ∈ bitSet m := by
  have h1 : (m / 2 ^ p) % 2 = 1 := Nat.beq_eq.mp h
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, h1⟩
  have hpow : 2 ^ p ≤ m := by
    by_contra hlt
    push Not at hlt
    have hdiv : m / 2 ^ p = 0 := Nat.div_eq_of_lt hlt
    rw [hdiv] at h1
    omega
  have hlog : p ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by decide : 1 < 2) hpow
  omega

private def MTree.toFinset : MTree → Finset ℚ
  | .leaf => ∅
  | .node key m l r =>
    ((bitSet m).image (fun off : ℕ => (((key % 512) * 256 + off : ℕ) : ℚ) / ((key / 512 : ℕ) : ℚ)))
      ∪ l.toFinset ∪ r.toFinset

private theorem mem_toFinset_of_lookup {t : MTree} {key off : ℕ}
    (h : Nat.beq (((t.lookup key) / 2 ^ off) % 2) 1 = true) :
    ((((key % 512) * 256 + off : ℕ) : ℚ) / ((key / 512 : ℕ) : ℚ)) ∈ t.toFinset := by
  induction t with
  | leaf =>
    simp [MTree.lookup] at h
  | node k m l r ihl ihr =>
    simp only [MTree.lookup] at h
    by_cases hqk : key = k
    · subst hqk
      simp only [nat_beq_self, ↓reduceIte] at h
      simp only [MTree.toFinset, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl ⟨off, mem_bitSet_of_div_mod h, rfl⟩)
    · have hbeq : Nat.beq key k = false := nat_beq_false hqk
      rw [hbeq] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      split_ifs at h with hlt
      · simp only [MTree.toFinset, Finset.mem_union]
        exact Or.inl (Or.inr (ihl h))
      · simp only [MTree.toFinset, Finset.mem_union]
        exact Or.inr (ihr h)

private theorem mem_toFinset_of_mem {t : MTree} {p q : ℕ} (h : t.mem p q = true) :
    ((p : ℚ) / (q : ℚ)) ∈ t.toFinset := by
  simp only [MTree.mem, Bool.and_eq_true, Nat.ble_eq] at h
  rcases h with ⟨hp, hbit⟩
  have hmem := mem_toFinset_of_lookup hbit
  have hkey_div : (q * 512 + p / 256) / 512 = q := by omega
  have hp_eq : (q * 512 + p / 256) % 512 * 256 + p % 256 = p := by omega
  rw [hp_eq, hkey_div] at hmem
  exact hmem

private theorem mem_toFinset_of_memRed {t : MTree} {num den : ℕ}
    (h : t.memRed num den = true) :
    ((num : ℚ) / (den : ℚ)) ∈ t.toFinset := by
  by_cases hden : den = 0
  · subst hden
    simp only [MTree.memRed, nat_beq_self, ↓reduceIte] at h
    simpa using mem_toFinset_of_mem h
  · have hbeq : Nat.beq den 0 = false := nat_beq_false hden
    simp only [MTree.memRed, hbeq, Bool.false_eq_true, ↓reduceIte] at h
    have hmem := mem_toFinset_of_mem h
    have hg : 0 < Nat.gcd num den := Nat.gcd_pos_of_pos_right num (Nat.pos_of_ne_zero hden)
    have heq : ((num / Nat.gcd num den : ℕ) : ℚ) / ((den / Nat.gcd num den : ℕ) : ℚ) =
        (num : ℚ) / (den : ℚ) := by
      have hgq : ((Nat.gcd num den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
      have hd1 : (num / Nat.gcd num den) * Nat.gcd num den = num :=
        Nat.div_mul_cancel (Nat.gcd_dvd_left num den)
      have hd2 : (den / Nat.gcd num den) * Nat.gcd num den = den :=
        Nat.div_mul_cancel (Nat.gcd_dvd_right num den)
      have hnum : ((num / Nat.gcd num den : ℕ) : ℚ) * ((Nat.gcd num den : ℕ) : ℚ) = (num : ℚ) := by
        exact_mod_cast hd1
      have hden' : ((den / Nat.gcd num den : ℕ) : ℚ) * ((Nat.gcd num den : ℕ) : ℚ) = (den : ℚ) := by
        exact_mod_cast hd2
      rw [← hnum, ← hden', mul_div_mul_right _ _ hgq]
    rwa [heq] at hmem

private theorem ops_mem_of_checkSelf {t : MTree} {x : ℕ × ℕ}
    (hx : 0 < x.2) (h : checkSelf t x = true) :
    ∀ r ∈ ({toRatP x + toRatP x, toRatP x - toRatP x, toRatP x * toRatP x, toRatP x / toRatP x} : Finset ℚ),
      0 ≤ r → r ∈ t.toFinset := by
  rcases x with ⟨a, b⟩
  simp only [checkSelf, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hadd, hsub⟩, hmul⟩, hdiv⟩
  have hb : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
  intro r hr _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · have h1 := mem_toFinset_of_memRed hadd
    have heq : ((2 * a : ℕ) : ℚ) / (b : ℚ) = toRatP (a, b) + toRatP (a, b) := by
      simp only [toRatP, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hb]; ring
    rwa [heq] at h1
  · simpa [toRatP] using mem_toFinset_of_mem hsub
  · have h1 := mem_toFinset_of_memRed hmul
    have heq : ((a * a : ℕ) : ℚ) / ((b * b : ℕ) : ℚ) = toRatP (a, b) * toRatP (a, b) := by
      simp only [toRatP, Nat.cast_mul]; ring
    rwa [heq] at h1
  · by_cases ha : a = 0
    · subst ha
      simp only [nat_beq_self, ↓reduceIte] at hdiv
      simpa [toRatP] using mem_toFinset_of_mem hdiv
    · have hbeq : Nat.beq a 0 = false := nat_beq_false ha
      rw [hbeq] at hdiv
      simp only [Bool.false_eq_true, ↓reduceIte] at hdiv
      have haq : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha
      have h1 := mem_toFinset_of_mem hdiv
      have heq : ((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) = toRatP (a, b) / toRatP (a, b) := by
        simp only [toRatP, Nat.cast_one, div_one]
        exact (div_self (div_ne_zero haq hb)).symm
      rwa [heq] at h1

private theorem ops_mem_of_checkSymPair {t : MTree} {x y : ℕ × ℕ}
    (hx : 0 < x.2) (hy : 0 < y.2) (h : checkSymPair t x y = true) :
    (∀ r ∈ ({toRatP x + toRatP y, toRatP x - toRatP y, toRatP x * toRatP y, toRatP x / toRatP y} : Finset ℚ),
      0 ≤ r → r ∈ t.toFinset) ∧
    (∀ r ∈ ({toRatP y + toRatP x, toRatP y - toRatP x, toRatP y * toRatP x, toRatP y / toRatP x} : Finset ℚ),
      0 ≤ r → r ∈ t.toFinset) := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  simp only [checkSymPair, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hadd, hsub⟩, hmul⟩, hdiv⟩
  have hb : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
  have hd : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
  have hbpos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hx
  have hdpos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hy
  have hadd_mem : toRatP (a, b) + toRatP (c, d) ∈ t.toFinset := by
    have h1 := mem_toFinset_of_memRed hadd
    have heq : ((a * d + b * c : ℕ) : ℚ) / ((b * d : ℕ) : ℚ) = toRatP (a, b) + toRatP (c, d) := by
      simp only [toRatP, Nat.cast_add, Nat.cast_mul]; field_simp [hb, hd]
    rwa [heq] at h1
  have hmul_mem : toRatP (a, b) * toRatP (c, d) ∈ t.toFinset := by
    have h1 := mem_toFinset_of_memRed hmul
    have heq : ((a * c : ℕ) : ℚ) / ((b * d : ℕ) : ℚ) = toRatP (a, b) * toRatP (c, d) := by
      simp only [toRatP, Nat.cast_mul]; ring
    rwa [heq] at h1
  have hdivs : toRatP (a, b) / toRatP (c, d) ∈ t.toFinset ∧
      toRatP (c, d) / toRatP (a, b) ∈ t.toFinset := by
    by_cases hc : c = 0
    · subst hc
      simp only [nat_beq_self, ↓reduceIte] at hdiv
      have hz := mem_toFinset_of_mem hdiv
      exact ⟨by simpa [toRatP] using hz, by simpa [toRatP] using hz⟩
    · have hbc : Nat.beq c 0 = false := nat_beq_false hc
      rw [hbc] at hdiv
      simp only [Bool.false_eq_true, ↓reduceIte] at hdiv
      by_cases ha : a = 0
      · subst ha
        simp only [nat_beq_self, ↓reduceIte] at hdiv
        have hz := mem_toFinset_of_mem hdiv
        exact ⟨by simpa [toRatP] using hz, by simpa [toRatP] using hz⟩
      · have hba : Nat.beq a 0 = false := nat_beq_false ha
        rw [hba] at hdiv
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hdiv
        rcases hdiv with ⟨hd1, hd2⟩
        have haq : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha
        have hcq : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc
        set g := Nat.gcd (a * d) (b * c)
        have hg : 0 < g := Nat.gcd_pos_of_pos_left (b * c) (Nat.mul_pos (Nat.pos_of_ne_zero ha) hy)
        have hgq : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
        have had : ((a * d / g : ℕ) : ℚ) * (g : ℚ) = ((a * d : ℕ) : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left (a * d) (b * c))
        have hbc' : ((b * c / g : ℕ) : ℚ) * (g : ℚ) = ((b * c : ℕ) : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right (a * d) (b * c))
        constructor
        · have h1 := mem_toFinset_of_mem hd1
          have heq : ((a * d / g : ℕ) : ℚ) / ((b * c / g : ℕ) : ℚ) = toRatP (a, b) / toRatP (c, d) := by
            rw [← mul_div_mul_right _ _ hgq, had, hbc']
            simp only [toRatP, Nat.cast_mul]; field_simp [hb, hd, hcq]
          rwa [heq] at h1
        · have h2 := mem_toFinset_of_mem hd2
          have heq : ((b * c / g : ℕ) : ℚ) / ((a * d / g : ℕ) : ℚ) = toRatP (c, d) / toRatP (a, b) := by
            rw [← mul_div_mul_right _ _ hgq, hbc', had]
            simp only [toRatP, Nat.cast_mul]; field_simp [hb, hd, haq]
          rwa [heq] at h2
  constructor
  · intro r hr hnn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hadd_mem
    · have hle : b * c ≤ a * d := by
        have hq : (c : ℚ) / (d : ℚ) ≤ (a : ℚ) / (b : ℚ) := by simp only [toRatP] at hnn; linarith
        have hq2 : (c : ℚ) * (b : ℚ) ≤ (a : ℚ) * (d : ℚ) := by rwa [div_le_div_iff₀ hdpos hbpos] at hq
        exact_mod_cast (show (b : ℚ) * (c : ℚ) ≤ (a : ℚ) * (d : ℚ) by linarith)
      have hble : Nat.ble (b * c) (a * d) = true := Nat.ble_eq.mpr hle
      rw [hble, if_pos rfl] at hsub
      have h1 := mem_toFinset_of_memRed hsub
      have heq : ((a * d - b * c : ℕ) : ℚ) / ((b * d : ℕ) : ℚ) = toRatP (a, b) - toRatP (c, d) := by
        rw [Nat.cast_sub hle]; simp only [toRatP, Nat.cast_mul]; field_simp [hb, hd]
      rwa [heq] at h1
    · exact hmul_mem
    · exact hdivs.1
  · intro r hr hnn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · simpa [add_comm] using hadd_mem
    · have hle : a * d ≤ b * c := by
        have hq : (a : ℚ) / (b : ℚ) ≤ (c : ℚ) / (d : ℚ) := by simp only [toRatP] at hnn; linarith
        have hq2 : (a : ℚ) * (d : ℚ) ≤ (c : ℚ) * (b : ℚ) := by rwa [div_le_div_iff₀ hbpos hdpos] at hq
        exact_mod_cast (show (a : ℚ) * (d : ℚ) ≤ (b : ℚ) * (c : ℚ) by linarith)
      by_cases heq_ad : b * c ≤ a * d
      · have heq0 : a * d = b * c := le_antisymm hle heq_ad
        have hble : Nat.ble (b * c) (a * d) = true := Nat.ble_eq.mpr heq_ad
        rw [hble, if_pos rfl, heq0, Nat.sub_self] at hsub
        have h1 := mem_toFinset_of_memRed hsub
        have hz : toRatP (c, d) - toRatP (a, b) = ((0 : ℕ) : ℚ) / ((b * d : ℕ) : ℚ) := by
          simp only [toRatP, Nat.cast_zero, zero_div]
          have hq : (a : ℚ) * (d : ℚ) = (b : ℚ) * (c : ℚ) := by exact_mod_cast heq0
          field_simp [hb, hd]; linarith
        rwa [← hz] at h1
      · have hble : Nat.ble (b * c) (a * d) = false := nat_ble_false (by omega)
        rw [hble] at hsub
        simp only [Bool.false_eq_true, ↓reduceIte] at hsub
        have h1 := mem_toFinset_of_memRed hsub
        have heq : ((b * c - a * d : ℕ) : ℚ) / ((b * d : ℕ) : ℚ) = toRatP (c, d) - toRatP (a, b) := by
          rw [Nat.cast_sub hle]; simp only [toRatP, Nat.cast_mul]; field_simp [hb, hd]
        rwa [heq] at h1
    · simpa [mul_comm] using hmul_mem
    · exact hdivs.2

private theorem checkPairs_sound {t : MTree} :
    ∀ (l : List (ℕ × ℕ)),
      (∀ x ∈ l, 0 < x.2) →
      checkPairs t l = true →
      ∀ x ∈ l, ∀ y ∈ l,
        ∀ r ∈ ({toRatP x + toRatP y, toRatP x - toRatP y, toRatP x * toRatP y, toRatP x / toRatP y} : Finset ℚ),
          0 ≤ r → r ∈ t.toFinset
  | [], _, _, _, hx, _, _, _, _, _ => by cases hx
  | a :: xs, hpos, hchk, x, hx, y, hy, r, hr, hnn => by
    simp only [checkPairs, Bool.and_eq_true, List.all_eq_true] at hchk
    rcases hchk with ⟨⟨hself, hall⟩, htail⟩
    have ha_pos : 0 < a.2 := hpos a (List.mem_cons_self ..)
    have hxs_pos : ∀ z ∈ xs, 0 < z.2 := fun z hz => hpos z (List.mem_cons_of_mem a hz)
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hx
    · rcases hy with rfl | hy
      · exact ops_mem_of_checkSelf ha_pos hself r hr hnn
      · exact (ops_mem_of_checkSymPair ha_pos (hxs_pos y hy) (hall y hy)).1 r hr hnn
    · rcases hy with rfl | hy
      · exact (ops_mem_of_checkSymPair ha_pos (hxs_pos x hx) (hall x hx)).2 r hr hnn
      · exact checkPairs_sound xs hxs_pos htail x hx y hy r hr hnn

private theorem step_subset_mtree (k : ℕ) (l : List (ℕ × ℕ)) (t : MTree)
    (hprev : S k ⊆ (l.map toRatP).toFinset)
    (hpos : ∀ x ∈ l, 0 < x.2)
    (hchk : checkPairs t l = true) :
    S (k + 1) ⊆ t.toFinset := by
  intro r hr
  simp only [S, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_product] at hr
  rcases hr with ⟨⟨⟨u, v⟩, ⟨hu, hv⟩, hr⟩, hnn⟩
  have hu' := List.mem_toFinset.mp (hprev hu)
  have hv' := List.mem_toFinset.mp (hprev hv)
  rcases List.mem_map.mp hu' with ⟨x, hx, rfl⟩
  rcases List.mem_map.mp hv' with ⟨y, hy, rfl⟩
  exact checkPairs_sound l hpos hchk x hx y hy r hr hnn

-- Part 3: Fast depth-6 popcount bound for 256-bit blocks
private theorem card_bitSet_step1 (m : ℕ) :
    (bitSet m).card = (m % 2) + (bitSet (m / 2)).card := by
  by_cases hm : m = 0
  · subst hm
    simp [bitSet]
  · have hstep : bitSet m =
        (if m % 2 = 1 then {0} else ∅) ∪ (bitSet (m / 2)).image (· + 1) := by
      ext p
      cases p with
      | zero =>
        simp only [Finset.mem_union, Finset.mem_image, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          exists_false, or_false]
        split_ifs with h0
        · simp only [Finset.mem_singleton, iff_true]
          exact mem_bitSet_of_div_mod (by simpa [Nat.beq_eq] using h0)
        · simp only [Finset.notMem_empty, iff_false]
          intro hp
          have h1 := (Finset.mem_filter.mp hp).2
          simp at h1
          exact h0 h1
      | succ p =>
        simp only [Finset.mem_union, Finset.mem_image, Nat.succ_inj, exists_eq_right]
        have hnot0 : p + 1 ∉ (if m % 2 = 1 then ({0} : Finset ℕ) else ∅) := by
          split_ifs <;> simp
        simp only [hnot0, false_or]
        have hdiv : m / 2 ^ (p + 1) = (m / 2) / 2 ^ p := by
          rw [pow_succ', Nat.div_div_eq_div_mul]
        constructor
        · intro hp
          have h1 := (Finset.mem_filter.mp hp).2
          rw [hdiv] at h1
          exact mem_bitSet_of_div_mod (by simpa [Nat.beq_eq] using h1)
        · intro hp
          have h1 := (Finset.mem_filter.mp hp).2
          rw [← hdiv] at h1
          exact mem_bitSet_of_div_mod (by simpa [Nat.beq_eq] using h1)
    rw [hstep, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ Nat.succ_injective]
    · rcases Nat.mod_two_eq_zero_or_one m with hmod | hmod <;> simp [hmod]
    · rw [Finset.disjoint_left]
      intro a ha hb
      rcases Finset.mem_image.mp hb with ⟨b, _, rfl⟩
      split_ifs at ha <;> simp at ha

private theorem card_bitSet_split : ∀ (d m : ℕ),
    (bitSet m).card = (bitSet (m % 2 ^ d)).card + (bitSet (m / 2 ^ d)).card
  | 0, m => by
    have h0 : bitSet 0 = ∅ := by simp [bitSet]
    simp [Nat.mod_one, h0]
  | d + 1, m => by
    have h1 := card_bitSet_step1 m
    have h2 := card_bitSet_split d (m / 2)
    have h3 := card_bitSet_step1 (m % 2 ^ (d + 1))
    have hmod_mod : (m % 2 ^ (d + 1)) % 2 = m % 2 := by
      rw [pow_succ, Nat.mod_mul_left_mod]
    have hmod_div : (m % 2 ^ (d + 1)) / 2 = (m / 2) % 2 ^ d := by
      rw [pow_succ, Nat.mod_mul_left_div_self]
    have hdiv_div : m / 2 / 2 ^ d = m / 2 ^ (d + 1) := by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [hmod_mod, hmod_div] at h3
    rw [hdiv_div] at h2
    omega

private def popNib (n : ℕ) : ℕ :=
  if Nat.ble n 7 then
    if Nat.ble n 3 then (if Nat.beq n 0 then 0 else if Nat.beq n 3 then 2 else 1)
    else (if Nat.beq n 4 then 1 else if Nat.beq n 7 then 3 else 2)
  else
    if Nat.ble n 11 then (if Nat.beq n 8 then 1 else if Nat.beq n 11 then 3 else 2)
    else (if Nat.beq n 12 then 2 else if Nat.beq n 15 then 4 else 3)

private def pop4 (m : ℕ) : ℕ := if Nat.ble m 15 then popNib m else m

private def popPow : ℕ → ℕ → ℕ
  | 0, m => pop4 m
  | k + 1, m =>
    if Nat.beq m 0 then 0
    else
      let B := 2 ^ (4 * 2 ^ k)
      popPow k (m % B) + popPow k (m / B)

private theorem card_bitSet_le_self (m : ℕ) : (bitSet m).card ≤ m := by
  by_cases hm : m = 0
  · subst hm; simp [bitSet]
  · calc (bitSet m).card
        ≤ (Finset.range (Nat.log 2 m + 1)).card := Finset.card_filter_le _ _
      _ = Nat.log 2 m + 1 := Finset.card_range _
      _ ≤ m := by
        have hlt : Nat.log 2 m < m := Nat.log_lt_self 2 hm
        omega

private theorem card_bitSet_le_pop4 (m : ℕ) : (bitSet m).card ≤ pop4 m := by
  by_cases hm : m ≤ 15
  · have hble : Nat.ble m 15 = true := Nat.ble_eq.mpr hm
    simp only [pop4, hble, ↓reduceIte]
    have h4 : (bitSet m).card = m % 2 + (m / 2) % 2 + (m / 4) % 2 + (m / 8) % 2 := by
      have h0 := card_bitSet_step1 m
      have h1 := card_bitSet_step1 (m / 2)
      have h2 := card_bitSet_step1 (m / 4)
      have h3 := card_bitSet_step1 (m / 8)
      have h16 : m / 8 / 2 = 0 := by omega
      have hd1 : m / 2 / 2 = m / 4 := by rw [Nat.div_div_eq_div_mul]
      have hd2 : m / 4 / 2 = m / 8 := by rw [Nat.div_div_eq_div_mul]
      rw [hd1] at h1; rw [hd2] at h2; rw [h16] at h3
      have hzero : (bitSet 0).card = 0 := by simp [bitSet]
      rw [hzero] at h3
      omega
    rw [h4]
    interval_cases m <;> decide
  · have hble : Nat.ble m 15 = false := nat_ble_false (by omega)
    simp only [pop4, hble, Bool.false_eq_true, ↓reduceIte]
    exact card_bitSet_le_self m

private theorem card_bitSet_le_popPow : ∀ (k m : ℕ), (bitSet m).card ≤ popPow k m
  | 0, m => card_bitSet_le_pop4 m
  | k + 1, m => by
    by_cases hm : m = 0
    · subst hm; simp [bitSet, popPow]
    · have hbeq : Nat.beq m 0 = false := nat_beq_false hm
      simp only [popPow, hbeq, Bool.false_eq_true, ↓reduceIte]
      rw [card_bitSet_split (4 * 2 ^ k) m]
      exact Nat.add_le_add (card_bitSet_le_popPow k _) (card_bitSet_le_popPow k _)

private def MTree.popcount : MTree → ℕ
  | .leaf => 0
  | .node _ m l r => popPow 6 m + l.popcount + r.popcount

private theorem card_toFinset_le_popcount (t : MTree) :
    t.toFinset.card ≤ t.popcount := by
  induction t with
  | leaf => simp [MTree.toFinset, MTree.popcount]
  | node key m l r ihl ihr =>
    simp only [MTree.toFinset, MTree.popcount]
    calc (((bitSet m).image _ ∪ l.toFinset) ∪ r.toFinset).card
        ≤ ((bitSet m).image _ ∪ l.toFinset).card + r.toFinset.card := Finset.card_union_le _ _
      _ ≤ ((bitSet m).image _).card + l.toFinset.card + r.toFinset.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ (bitSet m).card + l.toFinset.card + r.toFinset.card :=
          Nat.add_le_add_right (Nat.add_le_add_right Finset.card_image_le _) _
      _ ≤ _ := Nat.add_le_add (Nat.add_le_add (card_bitSet_le_popPow 6 m) ihl) ihr

-- Data tables
private def P0 : PTree := .node 1 1 .leaf .leaf
private def P1 : PTree :=
  (.node 1 1
  (.node 0 1 .leaf .leaf)
  (.node 2 1 .leaf .leaf))
private def P2 : PTree :=
  (.node 2 1
  (.node 1 1
    (.node 0 1 .leaf .leaf)
    (.node 1 2 .leaf .leaf))
  (.node 4 1
    (.node 3 1 .leaf .leaf)
    .leaf))
private def P3 : PTree :=
  (.node 4 1
  (.node 1 8
    (.node 1 3
      (.node 1 1
        (.node 0 1 .leaf .leaf)
        (.node 1 2 .leaf .leaf))
      (.node 1 6
        (.node 1 4 .leaf .leaf)
        .leaf))
    (.node 3 1
      (.node 2 3
        (.node 2 1 .leaf .leaf)
        .leaf)
      (.node 3 4
        (.node 3 2 .leaf .leaf)
        .leaf)))
  (.node 7 2
    (.node 5 2
      (.node 5 1
        (.node 4 3 .leaf .leaf)
        .leaf)
      (.node 7 1
        (.node 6 1 .leaf .leaf)
        .leaf))
    (.node 9 2
      (.node 9 1
        (.node 8 1 .leaf .leaf)
        .leaf)
      (.node 16 1
        (.node 12 1 .leaf .leaf)
        .leaf))))
private def P4L : PTree :=
  (.node 5 32
  (.node 2 9
    (.node 1 24
      (.node 1 9
        (.node 1 4
          (.node 1 2
            (.node 1 1
              (.node 0 1 .leaf .leaf)
              .leaf)
            (.node 1 3 .leaf .leaf))
          (.node 1 7
            (.node 1 6
              (.node 1 5 .leaf .leaf)
              .leaf)
            (.node 1 8 .leaf .leaf)))
        (.node 1 16
          (.node 1 14
            (.node 1 12
              (.node 1 10 .leaf .leaf)
              .leaf)
            (.node 1 15 .leaf .leaf))
          (.node 1 20
            (.node 1 18 .leaf .leaf)
            (.node 1 21 .leaf .leaf))))
      (.node 1 56
        (.node 1 36
          (.node 1 30
            (.node 1 28
              (.node 1 27 .leaf .leaf)
              .leaf)
            (.node 1 32 .leaf .leaf))
          (.node 1 48
            (.node 1 42
              (.node 1 40 .leaf .leaf)
              .leaf)
            (.node 1 54 .leaf .leaf)))
        (.node 2 1
          (.node 1 96
            (.node 1 72
              (.node 1 64 .leaf .leaf)
              .leaf)
            (.node 1 128 .leaf .leaf))
          (.node 2 5
            (.node 2 3 .leaf .leaf)
            (.node 2 7 .leaf .leaf)))))
    (.node 4 5
      (.node 3 10
        (.node 3 2
          (.node 2 27
            (.node 2 21
              (.node 2 15 .leaf .leaf)
              .leaf)
            (.node 3 1 .leaf .leaf))
          (.node 3 7
            (.node 3 5
              (.node 3 4 .leaf .leaf)
              .leaf)
            (.node 3 8 .leaf .leaf)))
        (.node 3 32
          (.node 3 20
            (.node 3 16
              (.node 3 14 .leaf .leaf)
              .leaf)
            (.node 3 28 .leaf .leaf))
          (.node 4 1
            (.node 3 64 .leaf .leaf)
            (.node 4 3 .leaf .leaf))))
      (.node 5 6
        (.node 4 27
          (.node 4 15
            (.node 4 9
              (.node 4 7 .leaf .leaf)
              .leaf)
            (.node 4 21 .leaf .leaf))
          (.node 5 3
            (.node 5 2
              (.node 5 1 .leaf .leaf)
              .leaf)
            (.node 5 4 .leaf .leaf)))
        (.node 5 14
          (.node 5 9
            (.node 5 8
              (.node 5 7 .leaf .leaf)
              .leaf)
            (.node 5 12 .leaf .leaf))
          (.node 5 18
            (.node 5 16 .leaf .leaf)
            (.node 5 24 .leaf .leaf))))))
  (.node 10 7
    (.node 8 3
      (.node 7 8
        (.node 7 2
          (.node 6 7
            (.node 6 5
              (.node 6 1 .leaf .leaf)
              .leaf)
            (.node 7 1 .leaf .leaf))
          (.node 7 5
            (.node 7 4
              (.node 7 3 .leaf .leaf)
              .leaf)
            (.node 7 6 .leaf .leaf)))
        (.node 7 18
          (.node 7 12
            (.node 7 10
              (.node 7 9 .leaf .leaf)
              .leaf)
            (.node 7 16 .leaf .leaf))
          (.node 7 32
            (.node 7 24 .leaf .leaf)
            (.node 8 1 .leaf .leaf))))
      (.node 9 5
        (.node 8 21
          (.node 8 9
            (.node 8 7
              (.node 8 5 .leaf .leaf)
              .leaf)
            (.node 8 15 .leaf .leaf))
          (.node 9 2
            (.node 9 1
              (.node 8 27 .leaf .leaf)
              .leaf)
            (.node 9 4 .leaf .leaf)))
        (.node 9 16
          (.node 9 10
            (.node 9 8
              (.node 9 7 .leaf .leaf)
              .leaf)
            (.node 9 14 .leaf .leaf))
          (.node 10 1
            (.node 9 32 .leaf .leaf)
            (.node 10 3 .leaf .leaf)))))
    (.node 13 12
      (.node 12 1
        (.node 11 4
          (.node 11 2
            (.node 11 1
              (.node 10 9 .leaf .leaf)
              .leaf)
            (.node 11 3 .leaf .leaf))
          (.node 11 12
            (.node 11 8
              (.node 11 6 .leaf .leaf)
              .leaf)
            (.node 11 24 .leaf .leaf)))
        (.node 13 3
          (.node 13 1
            (.node 12 7
              (.node 12 5 .leaf .leaf)
              .leaf)
            (.node 13 2 .leaf .leaf))
          (.node 13 6
            (.node 13 4 .leaf .leaf)
            (.node 13 8 .leaf .leaf))))
      (.node 15 8
        (.node 14 9
          (.node 14 3
            (.node 14 1
              (.node 13 24 .leaf .leaf)
              .leaf)
            (.node 14 5 .leaf .leaf))
          (.node 15 2
            (.node 15 1 .leaf .leaf)
            (.node 15 4 .leaf .leaf)))
        (.node 16 9
          (.node 16 5
            (.node 16 3
              (.node 16 1 .leaf .leaf)
              .leaf)
            (.node 16 7 .leaf .leaf))
          (.node 17 2
            (.node 17 1 .leaf .leaf)
            (.node 17 3 .leaf .leaf)))))))
private def P4R : PTree :=
  (.node 37 2
  (.node 25 12
    (.node 21 4
      (.node 19 4
        (.node 18 5
          (.node 17 12
            (.node 17 8
              (.node 17 6 .leaf .leaf)
              .leaf)
            (.node 18 1 .leaf .leaf))
          (.node 19 2
            (.node 19 1
              (.node 18 7 .leaf .leaf)
              .leaf)
            (.node 19 3 .leaf .leaf)))
        (.node 20 1
          (.node 19 12
            (.node 19 8
              (.node 19 6 .leaf .leaf)
              .leaf)
            (.node 19 24 .leaf .leaf))
          (.node 21 1
            (.node 20 3 .leaf .leaf)
            (.node 21 2 .leaf .leaf))))
      (.node 24 1
        (.node 23 2
          (.node 22 3
            (.node 22 1
              (.node 21 8 .leaf .leaf)
              .leaf)
            (.node 23 1 .leaf .leaf))
          (.node 23 6
            (.node 23 4
              (.node 23 3 .leaf .leaf)
              .leaf)
            (.node 23 8 .leaf .leaf)))
        (.node 25 3
          (.node 25 1
            (.node 24 7
              (.node 24 5 .leaf .leaf)
              .leaf)
            (.node 25 2 .leaf .leaf))
          (.node 25 6
            (.node 25 4 .leaf .leaf)
            (.node 25 8 .leaf .leaf)))))
    (.node 31 8
      (.node 29 4
        (.node 27 8
          (.node 27 2
            (.node 27 1
              (.node 26 3 .leaf .leaf)
              .leaf)
            (.node 27 4 .leaf .leaf))
          (.node 29 2
            (.node 28 3
              (.node 28 1 .leaf .leaf)
              .leaf)
            (.node 29 3 .leaf .leaf)))
        (.node 31 2
          (.node 29 24
            (.node 29 8
              (.node 29 6 .leaf .leaf)
              .leaf)
            (.node 30 1 .leaf .leaf))
          (.node 31 4
            (.node 31 3 .leaf .leaf)
            (.node 31 6 .leaf .leaf))))
      (.node 34 3
        (.node 32 9
          (.node 32 5
            (.node 32 3
              (.node 32 1 .leaf .leaf)
              .leaf)
            (.node 32 7 .leaf .leaf))
          (.node 33 4
            (.node 33 2 .leaf .leaf)
            (.node 33 8 .leaf .leaf)))
        (.node 35 6
          (.node 35 3
            (.node 35 2
              (.node 35 1 .leaf .leaf)
              .leaf)
            (.node 35 4 .leaf .leaf))
          (.node 35 24
            (.node 35 8 .leaf .leaf)
            (.node 36 1 .leaf .leaf))))))
  (.node 55 8
    (.node 45 4
      (.node 40 3
        (.node 38 3
          (.node 37 6
            (.node 37 4
              (.node 37 3 .leaf .leaf)
              .leaf)
            (.node 37 8 .leaf .leaf))
          (.node 39 8
            (.node 39 4
              (.node 39 2 .leaf .leaf)
              .leaf)
            (.node 40 1 .leaf .leaf)))
        (.node 43 6
          (.node 41 8
            (.node 41 6
              (.node 41 2 .leaf .leaf)
              .leaf)
            (.node 42 1 .leaf .leaf))
          (.node 45 1
            (.node 44 3 .leaf .leaf)
            (.node 45 2 .leaf .leaf))))
      (.node 49 4
        (.node 47 8
          (.node 47 4
            (.node 47 3
              (.node 46 3 .leaf .leaf)
              .leaf)
            (.node 47 6 .leaf .leaf))
          (.node 49 2
            (.node 49 1
              (.node 48 1 .leaf .leaf)
              .leaf)
            (.node 49 3 .leaf .leaf)))
        (.node 52 3
          (.node 50 3
            (.node 49 8
              (.node 49 6 .leaf .leaf)
              .leaf)
            (.node 51 4 .leaf .leaf))
          (.node 54 1
            (.node 53 6 .leaf .leaf)
            (.node 55 6 .leaf .leaf)))))
    (.node 80 1
      (.node 64 3
        (.node 63 1
          (.node 60 1
            (.node 57 8
              (.node 56 1 .leaf .leaf)
              .leaf)
            (.node 61 4 .leaf .leaf))
          (.node 63 8
            (.node 63 4
              (.node 63 2 .leaf .leaf)
              .leaf)
            (.node 64 1 .leaf .leaf)))
        (.node 71 8
          (.node 67 4
            (.node 65 8
              (.node 65 4 .leaf .leaf)
              .leaf)
            (.node 71 6 .leaf .leaf))
          (.node 73 6
            (.node 72 1 .leaf .leaf)
            (.node 73 8 .leaf .leaf))))
      (.node 97 8
        (.node 95 6
          (.node 81 4
            (.node 81 2
              (.node 81 1 .leaf .leaf)
              .leaf)
            (.node 84 1 .leaf .leaf))
          (.node 96 1
            (.node 95 8 .leaf .leaf)
            (.node 97 6 .leaf .leaf)))
        (.node 129 8
          (.node 127 8
            (.node 112 1
              (.node 108 1 .leaf .leaf)
              .leaf)
            (.node 128 1 .leaf .leaf))
          (.node 192 1
            (.node 144 1 .leaf .leaf)
            (.node 256 1 .leaf .leaf)))))))
private def P4 : PTree := .node 17 4 P4L P4R
private def T4 : List (ℕ × ℕ) := P4.toList

private def M5LLL : MTree :=
  (.node 2064 0x20000000000000000000000800000000
  (.node 1035 0x2000000000000000000000000000000000000000080000
    (.node 547 0x10000000000000000000000000001
      (.node 529 0x10000000000000100000000000000010000000000400001
        (.node 520 0x100410110010001010000412010090100010001000100010410010101010411
          (.node 516 0x41601001050143158041201101051301109141a1104904110141810124111925
            (.node 514 0x25114155970104435125518946170d31b84331970d0d1351c591496519172553
              (.node 513 0xd51395793873598d136d6f9545e591db35df7b29d3f7a73dd9573f5fffffffff
                (.node 512 0xffffffff7bffffffffffffffffffffffffffffffffffffffffffffffffffffff .leaf .leaf)
                .leaf)
              (.node 515 0x51012185491194410542150d114940910b051a5120d141231019143141019345 .leaf .leaf))
            (.node 518 0x45001109040101040851211001040101008141011001011001008141051009
              (.node 517 0x11010110010111410502010010000191010413112140411014091500510503 .leaf .leaf)
              (.node 519 0x1020100014001000101010100100100010004001100810101100110024101 .leaf .leaf)))
          (.node 525 0x100000100000000000000000100000000000004000000000100000001
            (.node 523 0x10100010001000000010000010110010010000000010000000000080001
              (.node 522 0x101000100000000010100000000100100000100004000010000000100010001
                (.node 521 0x1000001001000010001000140001003000001010001001101040001 .leaf .leaf)
                .leaf)
              (.node 524 0x1000000000001000001000001000100000001000000010001000101008001 .leaf .leaf))
            (.node 527 0x100000001000000000000000300000001000100010001000000000001
              (.node 526 0x10000000010000000100000000000000012000000000010001 .leaf .leaf)
              (.node 528 0x100000001000000000000000100000000000000010000000100100001 .leaf .leaf))))
        (.node 538 0x10000000000000000000010000000000000000
          (.node 534 0x100000000000000000100000000000000000000000000000001
            (.node 532 0x10000000000100000000000000010000000000000001
              (.node 531 0x800000000000000100000000000100000000000000000000000000000001
                (.node 530 0x1000000000000001000000000000000100000001000000000000000000000001 .leaf .leaf)
                .leaf)
              (.node 533 0x10000000000000000000000000001 .leaf .leaf))
            (.node 536 0x100000000000000000000000000000001
              (.node 535 0x10000000000000000000000000000000000000001 .leaf .leaf)
              (.node 537 0x20000000000000000000100000000000000000001 .leaf .leaf)))
          (.node 543 0x100000000000000000000000000000000
            (.node 540 0x1
              (.node 539 0x1000000000000000000000000000000000001 .leaf .leaf)
              (.node 542 0x1000000000000000000000001 .leaf .leaf))
            (.node 545 0x1000000000000000000000000000000000000000000000000
              (.node 544 0x1 .leaf .leaf)
              (.node 546 0x100000000000 .leaf .leaf)))))
      (.node 620 0x1
        (.node 568 0x1
          (.node 559 0x10000000000000000
            (.node 554 0x1
              (.node 552 0x100000000000000000000000000000001
                (.node 548 0x1000000000000000000000000000000000000000000000001 .leaf .leaf)
                .leaf)
              (.node 557 0x1000000000000000000000000000000000001 .leaf .leaf))
            (.node 561 0x1
              (.node 560 0x1 .leaf .leaf)
              (.node 566 0x1 .leaf .leaf)))
          (.node 592 0x1
            (.node 576 0x1
              (.node 575 0x1
                (.node 572 0x1000000000000000000000000000000000000000000000001 .leaf .leaf)
                .leaf)
              (.node 584 0x1 .leaf .leaf))
            (.node 596 0x1
              (.node 593 0x1 .leaf .leaf)
              (.node 608 0x1 .leaf .leaf))))
        (.node 1027 0x8020800800800000028008200800820a000a00208800220208002008008a80
          (.node 768 0x1
            (.node 656 0x1
              (.node 640 0x1
                (.node 624 0x1 .leaf .leaf)
                .leaf)
              (.node 704 0x1 .leaf .leaf))
            (.node 1025 0xaaaaaaaaaaaa888a822aaaaaaaaaaaaaaaaaaaaaaaaaa2aaaaaaaaaaaaaaaaaa
              (.node 1024 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa .leaf .leaf)
              (.node 1026 0x2080002282200a02822000888a820820a82a208a080a22008082aaaaaaaaaaaa .leaf .leaf)))
          (.node 1031 0x20020002000800000800020000800020820000000000800020000800220000
            (.node 1029 0x2000800000082000000082000882200080080002002000000000080002008002
              (.node 1028 0x200000000002008000200000000208008000a0020800802000820020000822 .leaf .leaf)
              (.node 1030 0x8000000000800200000000200008000000200000000008000000008 .leaf .leaf))
            (.node 1033 0x8000000000000200000000000002000000000000200008000000
              (.node 1032 0x2000080000000000000000000000000080000000 .leaf .leaf)
              (.node 1034 0x20000000020800000000000800000000800020 .leaf .leaf))))))
    (.node 1564 0x1
      (.node 1547 0x100000001000000000101000100000101000000000000000001000001
        (.node 1538 0xdb6db6db6d36da4192014590ca0504516836d16db6db6db6db6db6db6d36d161
          (.node 1043 0x800000000000000000000000000000000000000000000000000000000000
            (.node 1038 0x2000000000000000
              (.node 1037 0x800000000000020000000000000000000000000
                (.node 1036 0x200000000000000000000000000000000000000008000000000000000008000 .leaf .leaf)
                .leaf)
              (.node 1039 0x200000000000000000000000000000000 .leaf .leaf))
            (.node 1536 0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6
              (.node 1049 0x20000000000000000000000000000000000000000 .leaf .leaf)
              (.node 1537 0x94136536db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db .leaf .leaf)))
          (.node 1543 0x1000000000010011000001000010000000011000010000410001000010200001
            (.node 1541 0x1800100001101001100000000300101000001100140000004001100108101
              (.node 1540 0x4000004010102010010104100810100510100810000100122410d1400211403
                (.node 1539 0x4190010510110504014090092100404120110c90100d20130016d16db6db6db6 .leaf .leaf)
                .leaf)
              (.node 1542 0x100400100010800010000000500002100010004010000000100010010 .leaf .leaf))
            (.node 1545 0x10000000000000000100010004000100000102000000010000000100010000
              (.node 1544 0x8100000100004001000000000100000100001000000101000000000101000001 .leaf .leaf)
              (.node 1546 0x1000000000001010000011000000000000010000001010000000000010001 .leaf .leaf))))
        (.node 1556 0x100000000000001000100000000000000000000000100000001
          (.node 1552 0x10000000000000000000000010001000000000001
            (.node 1550 0x101000000000100000000000100000001000000000000000000000001
              (.node 1549 0x1000000000001000000000000000000010000000000000001
                (.node 1548 0x100000000000100000000000000010000000100000100 .leaf .leaf)
                .leaf)
              (.node 1551 0x100000000000000000000010000010100000000000100000000010000000000 .leaf .leaf))
            (.node 1554 0x100000000000000010000000000000000
              (.node 1553 0x1000000000000000100000000000000000000000000000001 .leaf .leaf)
              (.node 1555 0x10000000000000001 .leaf .leaf)))
          (.node 1560 0x100000000000000010000000000000000
            (.node 1558 0x1000000000000000000000000000000000000000000000001
              (.node 1557 0x100000000000000000000000100010000000000000100000000000000 .leaf .leaf)
              (.node 1559 0x1000000000000000100000000000000000000000000000001 .leaf .leaf))
            (.node 1562 0x100000000000000000000000000000001
              (.node 1561 0x1 .leaf .leaf)
              (.node 1563 0x100000000000000000000000000000000 .leaf .leaf)))))
      (.node 1600 0x1
        (.node 1576 0x1
          (.node 1571 0x100000000000000000000000000000001
            (.node 1568 0x1
              (.node 1567 0x1
                (.node 1565 0x1 .leaf .leaf)
                .leaf)
              (.node 1570 0x1 .leaf .leaf))
            (.node 1573 0x1
              (.node 1572 0x100000000000000000000000000000000 .leaf .leaf)
              (.node 1574 0x1 .leaf .leaf)))
          (.node 1584 0x100000000000000000000000000000000
            (.node 1582 0x1
              (.node 1580 0x1 .leaf .leaf)
              (.node 1583 0x100000000000000000000000000000001 .leaf .leaf))
            (.node 1586 0x1
              (.node 1585 0x1 .leaf .leaf)
              (.node 1588 0x1 .leaf .leaf))))
        (.node 2056 0x8080000800000000000000002000080000000000008000080000000080000000
          (.node 2052 0xaa02000000802208200202000a00288088808a0020a008aa20aaaaaaaaaaaaa
            (.node 2050 0xaaaaaaaaaa2aaa0aa22280888a82082aa82aa0aaaaaaaaaaaaaaaaaaaaaaaaaa
              (.node 2049 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
                (.node 2048 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa .leaf .leaf)
                .leaf)
              (.node 2051 0xaaaaaaaaaa0aa20aa02280082808008a2a000a88208a222aa20aa0aaaaaaaaaa .leaf .leaf))
            (.node 2054 0x20000000800000000080020000208020000a000020200008000008000000028
              (.node 2053 0x2022a00000882000000082080882280088280002022002000000080002008082 .leaf .leaf)
              (.node 2055 0x20020002000800000800020000800020820000000000800020000800220000 .leaf .leaf)))
          (.node 2060 0x200000000080000000000000000200000020000008000000000000000008000
            (.node 2058 0x20000000020000000020800000000000800000000800020
              (.node 2057 0x8008000000000200000000000002000000000000220008000000 .leaf .leaf)
              (.node 2059 0x80002020000002000000002000000000000000000000080000 .leaf .leaf))
            (.node 2062 0x80000000000000000000000000000000000000002000000000000000
              (.node 2061 0x800000000000020000000000000000000000000 .leaf .leaf)
              (.node 2063 0x8000000000000000000000000000000200000000000000000000000000000008 .leaf .leaf)))))))
  (.node 4111 0x8000000000000000000000000000000200000000000000000000000000000008
    (.node 3085 0x200000000000000000000000080000000000000000000080000000000000000
      (.node 2574 0x1
        (.node 2564 0xf795410100000000000000000100000100004000000000000000000000000001
          (.node 2560 0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde
            (.node 2069 0x8000000000000
              (.node 2068 0x2000000000000000000000000000000000000
                (.node 2067 0x800000000000000000000000000000000000000020000000000000000000 .leaf .leaf)
                .leaf)
              (.node 2073 0x20000000000000000000000000000000000000000 .leaf .leaf))
            (.node 2562 0x11010553def79541014001010553def79541010001110553def7bdef795411
              (.node 2561 0x110553def795411112753def7bdef7bd6573def79dcd7bdef7bdef7bdef7bdef .leaf .leaf)
              (.node 2563 0x10001010553def79541010000000100040001000000000000000000010001 .leaf .leaf)))
          (.node 2569 0x1
            (.node 2567 0x100000000000000000100000000000000000000000000000000000001
              (.node 2566 0x1000000000000000000000000000000000000000100000001
                (.node 2565 0x100000000000004000000000000000000000000000100000001010553de .leaf .leaf)
                .leaf)
              (.node 2568 0x1 .leaf .leaf))
            (.node 2572 0x1
              (.node 2570 0x100000000000000000000000100000000 .leaf .leaf)
              (.node 2573 0x100000000000000000000000000000000 .leaf .leaf))))
        (.node 3076 0x28220028208028800a28a28a28a28a28a28a28a28a28a00228a080280202002
          (.node 3072 0x28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a2
            (.node 2584 0x1
              (.node 2578 0x1
                (.node 2576 0x1 .leaf .leaf)
                .leaf)
              (.node 2592 0x1 .leaf .leaf))
            (.node 3074 0x8a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28
              (.node 3073 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a .leaf .leaf)
              (.node 3075 0x808000200000028020828828a28a28a28a28a28a28a28a28a28a28a28a28a2 .leaf .leaf)))
          (.node 3080 0x8000000000000000008000000000020000000000000000000800000000000000
            (.node 3078 0x8000000008000008000000008800000a20028200828000a28a28a28a28a2
              (.node 3077 0x8a28a28a28a28a00028200028800200008200800820800200000200000008000 .leaf .leaf)
              (.node 3079 0x200000000000000000000a000000000000000008008000200202000 .leaf .leaf))
            (.node 3082 0x8000000000000000000000002000000000
              (.node 3081 0x800000000000000002000000000000002000002000000800000000000000000 .leaf .leaf)
              (.node 3084 0x2000000000000000000000000000000000000000000000000000000000000000 .leaf .leaf)))))
      (.node 3608 0x1
        (.node 3591 0x10000010000000000000000000000010105177e
          (.node 3587 0x177efdd141011001000000010105177efdd141010000000000010505177efdd1
            (.node 3585 0x7efdd14103171f7efdfbf7efdf377efdfbf7c78fbf7efdfbf7efdfbf7efdf1f7
              (.node 3584 0xefdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7e
                (.node 3090 0x2000000000000000000000000800000000000 .leaf .leaf)
                .leaf)
              (.node 3586 0x77efdd15121100010105177efdd141010001101151f7efdfbf7efdf1d1810517 .leaf .leaf))
            (.node 3589 0x4000100000000000000010105177efdd1410100010001
              (.node 3588 0x100000000000000000100000000010105 .leaf .leaf)
              (.node 3590 0xfdd1410100000001000000000000000000000000000000000000000000000001 .leaf .leaf)))
          (.node 3596 0x1
            (.node 3593 0x1
              (.node 3592 0x1 .leaf .leaf)
              (.node 3594 0x100000001 .leaf .leaf))
            (.node 3600 0x1
              (.node 3597 0x100000000000000000000000000000000 .leaf .leaf)
              (.node 3602 0x1 .leaf .leaf))))
        (.node 4103 0xaaaaaaaaaa828aa282880002808080a2a0820008a00000800028020a00222000
          (.node 4099 0xaaaaaaaaaa828282a2a282aaaaaaaaaaaaaaaaaaaaaaaaaaaa8a82aaaaaaaaaa
            (.node 4097 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
              (.node 4096 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
                (.node 3616 0x1 .leaf .leaf)
                .leaf)
              (.node 4098 0xaaaaaaaaaaa28aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa .leaf .leaf))
            (.node 4101 0xaaaaaaaaaa8aa2828282820a8882280288280802822802200020080082008082
              (.node 4100 0x8aa22002820802a28282a2aaaaaaaaaaaaaaaaaaaa8a8282aa8a8aaaaaaaaaaa .leaf .leaf)
              (.node 4102 0x200820008000800000800200008a802800aa002820282828282a2aaaaaaaaaa .leaf .leaf)))
          (.node 4107 0x80002020000082000000002200000000000000000000080000
            (.node 4105 0x800008000008028002088000208000002002022000008800000220008000000
              (.node 4104 0x80800008000200000080000820020a02800080028080028a8a828aaaaaaaaaaa .leaf .leaf)
              (.node 4106 0x200000000000a0000000020008000020a00000000000820000000800020 .leaf .leaf))
            (.node 4109 0x200000000000000000000000880020000000020000000080000000000000000
              (.node 4108 0x2200000000280000000000000200200008020080008000000000000000008000 .leaf .leaf)
              (.node 4110 0x80000000000000000000000000000000000000002000000000000080 .leaf .leaf))))))
    (.node 5124 0xa28000000000000000000000000000000000028aa28000028aa2800000000000
      (.node 4612 0x140324040309024904801041048145b6db45008140005001224a0d1440211403
        (.node 4120 0x200000000000000000000000080000000000000000000
          (.node 4116 0x2000000000000000000000000000000000000
            (.node 4114 0x2000000000000000000000000800000000200
              (.node 4113 0x80000000000000000000080000000002000080200000000000000000002000
                (.node 4112 0x800000000000020000000000000000000000800000000 .leaf .leaf)
                .leaf)
              (.node 4115 0x800000000000000000000000000000000000000020000000000000000000 .leaf .leaf))
            (.node 4118 0x20000000000000800000000800000000000000000000
              (.node 4117 0x8000000000000 .leaf .leaf)
              (.node 4119 0x80000000000000000000000000000002000000000000000002000000 .leaf .leaf)))
          (.node 4608 0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6
            (.node 4127 0x800000000000000000000000000000020000000000000000
              (.node 4126 0x200000000000000000000000000000000000000008000
                (.node 4121 0x20000000000000000000000000000000000000000 .leaf .leaf)
                .leaf)
              (.node 4136 0x20000000000000000000000000000000000000000800000000000 .leaf .leaf))
            (.node 4610 0x5b6db6db6db6db45920345900b45b6db6522110924c965b6db6db6db6db6d165
              (.node 4609 0xb6db6db6db4112cb6db6db6db6db6db6db6db6db4db45b6db6db6db6db6db6db .leaf .leaf)
              (.node 4611 0x45b6db45345b6db6516490892900406920114db6db4d02130012506980116994 .leaf .leaf))))
        (.node 4621 0x1
          (.node 4617 0x100000040000100000004000041001020000020100008100004001000145b6
            (.node 4615 0x10000010001010001000011001000001400010000410449000210202001
              (.node 4614 0x400810100514db6db4d00510000810500022002100094414000000114014010
                (.node 4613 0x1801101000101001304100044300141000805921941200045201145b6db45 .leaf .leaf)
                .leaf)
              (.node 4616 0xdb45000100004001008000020100020100041000004000100000040100100001 .leaf .leaf))
            (.node 4619 0x100000001000000000000000100000000000000000000000000000001
              (.node 4618 0x1000000000000000000000000010000000001 .leaf .leaf)
              (.node 4620 0x100000000000000010000000100000000 .leaf .leaf)))
          (.node 5120 0x2a8aa2a8aa2a8aa2a8aa2a8aa2a8aa2a8aa2a8aa2a8aa2a8aa2a8aa2a8aa2a8a
            (.node 4624 0x1
              (.node 4622 0x1 .leaf .leaf)
              (.node 4640 0x1 .leaf .leaf))
            (.node 5122 0x28aa280000000000000028aa2a8a0028aa28000028aa2a8aa280000
              (.node 5121 0xa2a8aa2a00a2a8a2228aa2a8aa2a82a228aa2a8a82a8aa2a8aa2a8aa2a8aa .leaf .leaf)
              (.node 5123 0x28aa2800000000000000000000000028aa2800a2a8aa2800000 .leaf .leaf)))))
      (.node 5645 0x100000000000000000000000000000000
        (.node 5636 0x100000100000000000000000100000000000001
          (.node 5632 0x114905114935131d75905915135d75c7dd359757f4d75ffbf77feffdffbff7fe
            (.node 5129 0xa280000000000000000000000000000000000000000000000000000000000000
              (.node 5127 0x28aa2800000000000000000000000000000
                (.node 5125 0x28aa28000000000000000000000000000000000028a .leaf .leaf)
                .leaf)
              (.node 5130 0x28a .leaf .leaf))
            (.node 5634 0x10000000010000000000010000010100000000010010010000010010000001
              (.node 5633 0x100104100100101100100110105015935114100100100110105115935114001 .leaf .leaf)
              (.node 5635 0x1000000001001000000000000000100000001000001000000000000000001 .leaf .leaf)))
          (.node 5640 0x1
            (.node 5638 0x1000000000000000000000000000000000000000000000001
              (.node 5637 0x10000000000000000010000000000000000000000010000000000010000 .leaf .leaf)
              (.node 5639 0x100000000000000000100000100000000000000000000000000000000 .leaf .leaf))
            (.node 5642 0x100000000000000000000000100000000
              (.node 5641 0x1 .leaf .leaf)
              (.node 5644 0x1 .leaf .leaf))))
        (.node 6150 0x8208020a28a28a28a28000028800000a28020200800008800000020a28a2
          (.node 6146 0x8a28a28a28a28a28a28a28a28a28a28a28a28028a28a28a28a28a28a28a28a28
            (.node 6144 0x28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a2
              (.node 5656 0x1
                (.node 5650 0x1 .leaf .leaf)
                .leaf)
              (.node 6145 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a .leaf .leaf))
            (.node 6148 0xa28220008208020800800020028a28a28a28a08000020000220a08000020220a
              (.node 6147 0x28a28a28a28a28a28a28a08828000028220a28a28a28a28200020028820a28a2 .leaf .leaf)
              (.node 6149 0x8a28a08200800000000200000800200008200800820a28a28a28a28a28a28a28 .leaf .leaf)))
          (.node 6154 0x2000000000000008000000000000208000000000000000080000002000000000
            (.node 6152 0x8a28a08800828000008000020200020020008000008000200800000020000800
              (.node 6151 0x800008200000000000200008000a000000008200000008008000200202000 .leaf .leaf)
              (.node 6153 0x8000000000000000020800000000000020020220000008000000200020a28a2 .leaf .leaf))
            (.node 6156 0x20000000000800000000000000000000000200800000200000000000020a28a2
              (.node 6155 0x8a28a08000000000800220000000000200000200800000000008000000000000 .leaf .leaf)
              (.node 6157 0x200000000000000080000000080000000000000000000080000000000000000 .leaf .leaf))))))))

private def M5LLR : MTree :=
  (.node 10763 0x116d100000000000000000000000000000000000000000000000000
  (.node 8704 0x104904114105035d75914115115d74d7dd35d71ff5d75feff7f7fffbfffdfffe
    (.node 7686 0x116d10100000000116d10000000000100010000
      (.node 7168 0xaa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2a
        (.node 6662 0x1000000000000000000000000000000000000000000000001
          (.node 6658 0x10000000010000000000010000010100000000010010010000010010010001
            (.node 6656 0x114901115934135575915935035d75d3dd15d65ff5d71ffdf7efff7ffbffdffe
              (.node 6162 0x2000000000000000000000000800000000000
                (.node 6159 0x20000000000000000000080000000000000 .leaf .leaf)
                .leaf)
              (.node 6657 0x100104100000101100100100105111935114101100100110005115935114101 .leaf .leaf))
            (.node 6660 0x100000100000000000000000100000000000001
              (.node 6659 0x1000000001001000000000000000100000001000001000000000000000001 .leaf .leaf)
              (.node 6661 0x10000000000000000010000000000000000000000010000000000010000 .leaf .leaf)))
          (.node 6668 0x1
            (.node 6665 0x1
              (.node 6664 0x1
                (.node 6663 0x100000000000000000100000100000000000000000000000000000000 .leaf .leaf)
                .leaf)
              (.node 6666 0x100000000000000000000000100000000 .leaf .leaf))
            (.node 6674 0x1
              (.node 6669 0x100000000000000000000000000000000 .leaf .leaf)
              (.node 6680 0x1 .leaf .leaf))))
        (.node 7181 0xa880000000000000000000000000000000000000000000000000000000000000
          (.node 7173 0x22aa8800000000000000000000000000000000000022aa880000000000000
            (.node 7171 0x22aa88000000000000000000000022aa8aaa20000022aa880000000022aa880
              (.node 7170 0x22aa880002000000008aaa2aa88000008aaa208008a2aa8aaa2aa8a880880082
                (.node 7169 0x2aa8aaa222022a2aa8aaa2aa8aa22aa8aaa28a8aaa2aa8aaa2aa8aaa2aa8aaa2 .leaf .leaf)
                .leaf)
              (.node 7172 0x22aa88000008aaa2aa88000000000000000000000 .leaf .leaf))
            (.node 7175 0x22aa880000000000000000000000000000000000000000000000000022a
              (.node 7174 0xa880000000000000000000000000000000000000000000000000022aa8800000 .leaf .leaf)
              (.node 7178 0x22aa8800000000000000000000000000000 .leaf .leaf)))
          (.node 7682 0x1008b6996d101000148b68805001045b4410196d10100010000116d32da61
            (.node 7680 0x6996d32da65b4cb6996d32da65b4cb6996d32da65b4cb6996d32da65b4cb6996
              (.node 7182 0x22a .leaf .leaf)
              (.node 7681 0x80030116d301045b4404116d32da21108b6996d32da65b4cb6996d32da65b4cb .leaf .leaf))
            (.node 7684 0x116d100000008b6996d10100010000000100000000000116d1000000000001
              (.node 7683 0x100000116d32da2010000116d10000000000116d100045b4400010100 .leaf .leaf)
              (.node 7685 0x10000000100000116d100000100000000000000000000000000000000 .leaf .leaf)))))
      (.node 8204 0x22080000002800000000000002002002080200800080200880000080000082aa
        (.node 8195 0xaaaaaa80280082aaaaa28088280802aaaa800aaaaa882222020a002882aaaaaa
          (.node 7695 0x116
            (.node 7691 0x116d100000000000000
              (.node 7688 0x116d100000000000000000000000001
                (.node 7687 0x116d1000000000000000000000000000000 .leaf .leaf)
                .leaf)
              (.node 7694 0xd100000000000000000000000000000000000000000000000000000000000000 .leaf .leaf))
            (.node 8193 0xaaaaa2aaaaa20aaaaaaaaa8002aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
              (.node 8192 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa .leaf .leaf)
              (.node 8194 0xaa8000228aaaaa82822202aaaa82aaaaaaaa208a280822aaaaaaaaa00822a2aa .leaf .leaf)))
          (.node 8200 0xaa800088008280000080800a22020a00000080020080002828000000a0000aaa
            (.node 8198 0xaa80828808000aaaaa880220000aa802002aa0020202800088802080000082aa
              (.node 8197 0xaaa2a00200882080000282080802280088280802822802aaaaa0080082aaaaaa
                (.node 8196 0xaaa22000820802208280202000a002aaaa8808a0020a00822a0a8a0020202aaa .leaf .leaf)
                .leaf)
              (.node 8199 0xaaa80220a200082000080002008080a020820008a20000800228020a00a222aa .leaf .leaf))
            (.node 8202 0x2000020000020008020000000020208000020a00000000080820020000800020
              (.node 8201 0x8000080000080080020880002080000020022222000088020002282080002aa .leaf .leaf)
              (.node 8203 0xaa80a00000000080802220000082000200002200800000000008000080080000 .leaf .leaf))))
        (.node 8213 0x8000000000000
          (.node 8209 0x80000000000000000000080000020002000080200000000000000000002008
            (.node 8207 0xaaa0000000000000000000008000020220000002000000000080000000000008
              (.node 8206 0x800000800000000020000200020000080000000020000000000000a0
                (.node 8205 0x200000000000000080000000880020000000020020000080000000000000000 .leaf .leaf)
                .leaf)
              (.node 8208 0x8000200000002200000008000080000000008000002aa .leaf .leaf))
            (.node 8211 0x800000000000000000800000000000000000020020000000000000000000
              (.node 8210 0x200002000000000000080000000000800000000200 .leaf .leaf)
              (.node 8212 0x2000002000000000000008000000000000000000000 .leaf .leaf)))
          (.node 8217 0x20000000000000000000000000000000000000000
            (.node 8215 0x80000000000000000000000000000002000000000000000002000000
              (.node 8214 0x20000000000000800000000800000000000000000000 .leaf .leaf)
              (.node 8216 0x200000000000000000000000080000000000000000000 .leaf .leaf))
            (.node 8223 0x800000000000000000000000000000020000000000000000
              (.node 8222 0x200000000000000000000000000000000000000008000 .leaf .leaf)
              (.node 8232 0x20000000000000000000000000000000000000000800000000000 .leaf .leaf))))))
    (.node 9736 0x1
      (.node 9224 0x8a00000000800000008000020200020000000000000000200800000000000800
        (.node 8716 0x1
          (.node 8709 0x10000000000010000
            (.node 8707 0x1000000001001000000000000000100000001000000000000000000000001
              (.node 8706 0x10000000010000000000010000010100000000000010010000000010000001
                (.node 8705 0x100004100000001000100100000010104000100000100110000104101104101 .leaf .leaf)
                .leaf)
              (.node 8708 0x100000000000000000000000000000001 .leaf .leaf))
            (.node 8712 0x1
              (.node 8710 0x1000000000000000000000000000000000000000000000001 .leaf .leaf)
              (.node 8713 0x1 .leaf .leaf)))
          (.node 9220 0x8220008208020800800020008000a28a28a28000000000a28a080000200002
            (.node 9218 0xa28a28a28a28a20a20200800a00a28a28a28008208828a28a28a28a28a28020
              (.node 9217 0xa28a28a28a20228a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a
                (.node 9216 0x28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a2 .leaf .leaf)
                .leaf)
              (.node 9219 0xa28a00200a28a20020808828000028228a28a28a08020200028a2882002880 .leaf .leaf))
            (.node 9222 0x8000000008a28a0802000000800000022802000080000880000000000002
              (.node 9221 0xa28a00000000028a28a28a00200000000800820800200020200000a28a00 .leaf .leaf)
              (.node 9223 0x800a28a00000000000200a28a00a000000000000000008008000200202000 .leaf .leaf))))
        (.node 9728 0x114905015935135d35915135125d75d7dd31d75f75d74ffff5ffffbffff7fffe
          (.node 9229 0x20000000000000008000000008000a28a000080000000080000000000000200
            (.node 9227 0x800000000000000200000000000000000000000000000000
              (.node 9226 0x200000000000000800000000000020800000000000000008000000a28a000000
                (.node 9225 0x8000000000000000820000000000000020000020000008000000000000000a2 .leaf .leaf)
                .leaf)
              (.node 9228 0x2000000000000000000000000000000000000000000000000000000000000000 .leaf .leaf))
            (.node 9233 0x8a00000000008000000000000000000000020000000000000000000000000000
              (.node 9230 0x20 .leaf .leaf)
              (.node 9234 0x20000000000000000000000008000000000a2 .leaf .leaf)))
          (.node 9732 0x100000100000000000000000100000000000001
            (.node 9730 0x10000000010000000000010000010100000000010010010000010010010001
              (.node 9729 0x100104100100001100100110105115925114101100100110104115915114101 .leaf .leaf)
              (.node 9731 0x1000000001001000000000000000100000001000001000000000000000001 .leaf .leaf))
            (.node 9734 0x1000000000000000000000000000000000000000000000001
              (.node 9733 0x10000000000000000010000000000000000000000010000000000010000 .leaf .leaf)
              (.node 9735 0x100000000000000000100000100000000000000000000000000000000 .leaf .leaf)))))
      (.node 10250 0xa
        (.node 10242 0x20aa000aa0000800002000aa2a800000aa00000008aa020aa200002
          (.node 9746 0x1
            (.node 9740 0x1
              (.node 9738 0x100000000000000000000000100000000
                (.node 9737 0x1 .leaf .leaf)
                .leaf)
              (.node 9741 0x100000000000000000000000000000000 .leaf .leaf))
            (.node 10240 0x2a8aa2a8aa2a8aa2a8aa2a8aa2a8aa2a8aa2a8aa2a8aa2a8aa2a8aa2a8aa2a8a
              (.node 9752 0x1 .leaf .leaf)
              (.node 10241 0x80aa2a8aa020aa2a8aa2a8aa2a8aa2a8aa2a8aa2a8aa2a8aa2a8aa2a8aa2a8aa .leaf .leaf)))
          (.node 10246 0xaa0000000000000aa000aa000000000000000
            (.node 10244 0xa000aa0000000000000aa000000002000080000aa00000000aa0000000000000
              (.node 10243 0xaa000aa0000000000000aa0200020000000aa000002a8aa0000000 .leaf .leaf)
              (.node 10245 0xaa00000000000000000000000000000000000000a .leaf .leaf))
            (.node 10248 0xaa000000000000000000aa000000000000000000000000000
              (.node 10247 0xaa0000000000000000000000000000000 .leaf .leaf)
              (.node 10249 0xa000000000000000000000000000000000000000000000000000000000000000 .leaf .leaf))))
        (.node 10755 0x2116d10100000000022da20100000000045b4400000d16d10000000100000100
          (.node 10260 0xa
            (.node 10255 0xa
              (.node 10254 0xa000000000000000000000000000000000000000000000000000000000000000
                (.node 10251 0xaa000000000000000 .leaf .leaf)
                .leaf)
              (.node 10259 0xa000000000000000000000000000000000000000000000000000000000000000 .leaf .leaf))
            (.node 10753 0x16d108b6cb45b65a6db2d36d969b6cb4db65a6db2d36d969b6cb4db65a6db2d3
              (.node 10752 0x6d969b6cb4db65a6db2d36d969b6cb4db65a6db2d36d969b6cb4db65a6db2d36 .leaf .leaf)
              (.node 10754 0x116d108b6880000100010116d161000145b4400100116d108b6880010022db2d .leaf .leaf)))
          (.node 10759 0x116d1000000000000000000000000000000000000000000000000000000
            (.node 10757 0x116d10000000100000000000000010000000000000116d108b68800000001
              (.node 10756 0x116d10000000010000000116d100000045b4400000000100000000000022db .leaf .leaf)
              (.node 10758 0x116d10000000000022da2116d10100000000000000010000000000010000 .leaf .leaf))
            (.node 10761 0x116d10000000000
              (.node 10760 0x116d100000000000000000000000000000000000000000000000000001 .leaf .leaf)
              (.node 10762 0x116d1000000000000000000000000000000 .leaf .leaf)))))))
  (.node 14340 0xaa0000000000000000000aa002000082a80aa00000000000000000000000
    (.node 12312 0x200000000000000200000000000000000000800000000008a00828a2
      (.node 12293 0x8a28a28a28a00828200a28a28a28200828200808a20828a28a28200828a28a28
        (.node 11779 0x100000001000000000000000000000001
          (.node 11265 0x820000000000000000000000820000000
            (.node 10773 0x116
              (.node 10772 0xd100000000000000000000000000000000000000000000000000000000000000
                (.node 10767 0x116d10000000000000000000000000000000000000000000000 .leaf .leaf)
                .leaf)
              (.node 11264 0x8000008200208208008000208208288208202a0820aaaa22aaaa8aaaaa2aa .leaf .leaf))
            (.node 11777 0x100004100000001000100000000010104000100000100110000004101004001
              (.node 11776 0x100900010104011120110115115911d7dd35935fe5975fdff7ffbfffff7ffffe .leaf .leaf)
              (.node 11778 0x10000010100000000000000010000000000000001 .leaf .leaf)))
          (.node 12289 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a
            (.node 11784 0x1
              (.node 11782 0x1
                (.node 11780 0x100000000000000000000000000000001 .leaf .leaf)
                .leaf)
              (.node 12288 0x28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a2 .leaf .leaf))
            (.node 12291 0x28a28a28a28a28a28a28a28828000028220828a28a28a28a28220828a28a28a2
              (.node 12290 0x8a28a28a28a28a28a20a28a28a28a28a28228a28a28a28a28a28a28a28a28a28 .leaf .leaf)
              (.node 12292 0x228a20008208020808a00828a28a28a28a28208828220828a28a28200828200a .leaf .leaf))))
        (.node 12302 0x28000000000000000000000020
          (.node 12298 0x200008000000000808000008200828a28a28220820000008a00828a28a282008
            (.node 12296 0x8a28200820820000008000020200020000008000008000200800000020000808
              (.node 12295 0x200828a28a28200828200a28a28a28a28a282008200000008008000200202000
                (.node 12294 0x8208200828a28a28220820008800000a28020200800008800008200828a2 .leaf .leaf)
                .leaf)
              (.node 12297 0x28000000000000200820800000000000020020220000008000000208200828a2 .leaf .leaf))
            (.node 12300 0x20000000000800000000000200000000000200800000200000000008200828a2
              (.node 12299 0x8a28a00820000000800020000000000200000200000000020008000000000000 .leaf .leaf)
              (.node 12301 0x28000008000000008000008208828a28a282088200000080000000008000200 .leaf .leaf)))
          (.node 12306 0x220200000000000800000000008008200828a2
            (.node 12304 0x80000000000000000000000000000000000000000000000000000000000
              (.node 12303 0x2000000000000000000000000 .leaf .leaf)
              (.node 12305 0x8a28200820008000000000000000000000020020200000000000000000000000 .leaf .leaf))
            (.node 12310 0x80000000000000000000000000000000000000000
              (.node 12307 0x8000000 .leaf .leaf)
              (.node 12311 0x8a28200820000000000000000000000000000000000200000000000020000000 .leaf .leaf)))))
      (.node 13827 0x100116d10022da2010000000100010116d10d000100045b4500010100
        (.node 12808 0x1
          (.node 12803 0x1000000001000000000000000000100000001000000000000000000000001
            (.node 12801 0x100004000000001000100000000010104000000000100100000004100100101
              (.node 12800 0x104804114101125535814114131d6553dc35954f71d657bde77bdef7bdef7bde
                (.node 12313 0x8000000000000000000000000 .leaf .leaf)
                .leaf)
              (.node 12802 0x10000000000000000000010000010000000000000010010000000000000001 .leaf .leaf))
            (.node 12805 0x10000000000010000
              (.node 12804 0x100000000000000000000000000000001 .leaf .leaf)
              (.node 12806 0x1000000000000000000000000000000000000000000000001 .leaf .leaf)))
          (.node 13313 0x820000000000000000000000820000000
            (.node 12812 0x1
              (.node 12809 0x1 .leaf .leaf)
              (.node 13312 0x800000820020020800820020820828800820aa0820aa8a2aaaa2aaaaa8aaa .leaf .leaf))
            (.node 13825 0xa21b45b45b6db6db6db6db6db6db6d965b4d36db6db6db6db6db6db6db6db6db
              (.node 13824 0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6 .leaf .leaf)
              (.node 13826 0x116d10032da20001100148b68a6516d10022db21845b4516db6986116d10c36d .leaf .leaf))))
        (.node 13839 0x116d10000000000
          (.node 13832 0x116d100000000000000008b6880116d100000000000000000000000001
            (.node 13830 0x116d10022da2000000100000000116d10010000000100010000
              (.node 13829 0x116d100000001045b44000000000100000000000000000008b6880116d101
                (.node 13828 0x8b68800001000100000045b4410000006116d1000000000001 .leaf .leaf)
                .leaf)
              (.node 13831 0x116d1000000000000000000000000000000000000 .leaf .leaf))
            (.node 13835 0x116d10000000000000000000000116d100000000000000000000000
              (.node 13834 0x116d1000000 .leaf .leaf)
              (.node 13837 0x116d1000000000000000000000000000000 .leaf .leaf)))
          (.node 14336 0xaa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2a
            (.node 13850 0xd100000000000000000000000000000000000000000000000000000000000000
              (.node 13844 0x116d100000000000000 .leaf .leaf)
              (.node 13851 0x116 .leaf .leaf))
            (.node 14338 0xaa000002000000aa82a80aa08200aa8aa80aa088a0aa8aaa2aa8aaa2aa8aaa
              (.node 14337 0x2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2 .leaf .leaf)
              (.node 14339 0xaa00000aa0000000000000000000aa02a820000800aa000000000000aa000 .leaf .leaf))))))
    (.node 15364 0x28000000808a28828000000000000000000000000000028000000a000000
      (.node 14850 0x10000000010000000000010000010100000000010010010000010010010001
        (.node 14349 0xa000000000000000000000000000000000000000000000000000000000000000
          (.node 14345 0xaa00000000000
            (.node 14343 0xaa000000000000000000000000000000000000000000000000000000a
              (.node 14342 0xa00000aa0000000000000000000aa00000000000000000000000000aa0000000
                (.node 14341 0xaa000000000000000000000000000000000aa00000aa000000000000000 .leaf .leaf)
                .leaf)
              (.node 14344 0xaa00000aa00000000000000000000000000000000000000000000000 .leaf .leaf))
            (.node 14347 0xaa000000000000000000000000000000000000000000000000000
              (.node 14346 0xaa0000000000000000000000000000000 .leaf .leaf)
              (.node 14348 0xaa000000000000000 .leaf .leaf)))
          (.node 14363 0xa000000000000000000000000000000000000000000000000000000000000000
            (.node 14356 0xa000000000000000000000000000000000000000000000000000000000000000
              (.node 14351 0xaa00000000000000000000000000000000000000000000000
                (.node 14350 0xa .leaf .leaf)
                .leaf)
              (.node 14357 0xa .leaf .leaf))
            (.node 14848 0x110904115935115935111935115935d7dd25935ff5175ffff3ffffffdffffffe
              (.node 14364 0xa .leaf .leaf)
              (.node 14849 0x100104100100101100100110105115935114101000100110105115935114101 .leaf .leaf))))
        (.node 14860 0x1
          (.node 14855 0x100000000000000000100000100000000000000000000000000000000
            (.node 14853 0x10000000000000000010000000000000000000000010000000000010000
              (.node 14852 0x100000100000000000000000100000000000001
                (.node 14851 0x1000000001001000000000000000100000001000001000000000000000001 .leaf .leaf)
                .leaf)
              (.node 14854 0x1000000000000000000000000000000000000000000000001 .leaf .leaf))
            (.node 14857 0x1
              (.node 14856 0x1 .leaf .leaf)
              (.node 14858 0x100000000000000000000000100000000 .leaf .leaf)))
          (.node 15360 0x28828228a20a08a28828228a20a08a28828228a20a08a28828228a20a08a2882
            (.node 14866 0x1
              (.node 14861 0x100000000000000000000000000000000 .leaf .leaf)
              (.node 14872 0x1 .leaf .leaf))
            (.node 15362 0xa08a28828000000a08a28828020a20a08a28828228a20a08a28828228a20
              (.node 15361 0xa08a28828228a20a08a28828228a20a08a28828228a20a08a28828228a20a08a .leaf .leaf)
              (.node 15363 0x28228a20200000028000000000000028000000a0000000000 .leaf .leaf)))))
      (.node 15874 0x10000010100000000000000010000000000000001
        (.node 15374 0x8000000000000000000000000000000000000000000000000000000000000000
          (.node 15369 0x28000000000000000000000a0000002800000000000000000000000
            (.node 15367 0x28000000a000000000000000000000280
              (.node 15366 0x2800000000000002800000000000000000000
                (.node 15365 0xa00000028000000000000000000000a00000000000000000 .leaf .leaf)
                .leaf)
              (.node 15368 0x28000000000000000000000000000 .leaf .leaf))
            (.node 15372 0x2800000000000000000000000000000000000000000
              (.node 15371 0x28000000000000000 .leaf .leaf)
              (.node 15373 0x280000000 .leaf .leaf)))
          (.node 15389 0x8000000000000000000000000000000000000000000000000000000000000000
            (.node 15376 0x280000000000000000000000000000000000000000000000000000000
              (.node 15375 0x2 .leaf .leaf)
              (.node 15382 0x280000000000000000000000000000000 .leaf .leaf))
            (.node 15872 0x100900010104011121110115115915d7cd35935fd5975fffb7ffffff7ffffffe
              (.node 15390 0x2 .leaf .leaf)
              (.node 15873 0x100004100000001000100000000010104000100000100110000004101004001 .leaf .leaf))))
        (.node 16388 0xaaa22000020802208280202000a002aaaa880aaaaa8a00822a0a8a0020202aaa
          (.node 16384 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
            (.node 15878 0x1
              (.node 15876 0x100000000000000000000000000000001
                (.node 15875 0x100000001000000000000000000000001 .leaf .leaf)
                .leaf)
              (.node 15880 0x1 .leaf .leaf))
            (.node 16386 0xaa8002aaaaaaaaaaaaa00aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
              (.node 16385 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa .leaf .leaf)
              (.node 16387 0xaaaaaa80080082aaaaa28088280802aaaa800aaaaa882222020a02aaaaaaaaaa .leaf .leaf)))
          (.node 16392 0xaa800008008200000080800a22020a00000080020080002820000800a0000aaa
            (.node 16390 0xaa80828008000aaaaa8802200008a802002aa00202028000880022aaaa8082aa
              (.node 16389 0xaaa2a00000882080000282aaaa82280088280802822802aaaa80080082aaaaaa .leaf .leaf)
              (.node 16391 0xaaa802aaaa80082000080002008082aaaa820008a20000800028020a00a222aa .leaf .leaf))
            (.node 16394 0x202002000002000808000000002022aaaa820a0000000008082002aaaa8002aa
              (.node 16393 0xaa800080000080280020880002080000020022222000088000002280080002aa .leaf .leaf)
              (.node 16395 0xaa80800000000000802020000082000200002200080000000008000080080000 .leaf .leaf))))))))

private def M5LL : MTree := .node 6158 0x20 M5LLL M5LLR

private def M5LRL : MTree :=
  (.node 22020 0x100000000000000000000000000000000
  (.node 18948 0x100000000000000000000000000000001
    (.node 17929 0x1
      (.node 16896 0x100010100110114510010110114514594110516d04516db6536cb6db69b65b6
        (.node 16406 0x20080000000000800000000800000000000000000000
          (.node 16401 0xaa800000000080000000000800000000020200a0200000000000000000002008
            (.node 16399 0xaa80000000000000000000008000000220000002000000000000000000000008
              (.node 16398 0x800800000800000000020000800020000280000000000000020000002aa
                (.node 16397 0xaa800000000000000800000008a002aaaa8000a0000000080000000008000200 .leaf .leaf)
                .leaf)
              (.node 16400 0x800000000000008000200000002200000008000000000000000000002aa .leaf .leaf))
            (.node 16403 0x800000000000000000800000000000000000020800000000000008000000
              (.node 16402 0x2000000000000000002000220200000000000800000000008000000002aa .leaf .leaf)
              (.node 16404 0x2000000000000000000000000000000000000 .leaf .leaf)))
          (.node 16415 0xaa80000000000000800000000000000000000000000000020000000000000000
            (.node 16409 0x800000000000000000008000020000000000000000000
              (.node 16408 0x200000000002000200000000000000000000800000000000800002aa
                (.node 16407 0xaa80000080000000000080000000000000000002000200000000000022000000 .leaf .leaf)
                .leaf)
              (.node 16414 0x200200000000000000000000000000080000000000008000 .leaf .leaf))
            (.node 16417 0x8000000000000000000000000000000002000000000000000
              (.node 16416 0x20000000000000000000000000000000080000000000002aa .leaf .leaf)
              (.node 16424 0x20000000000000000000000000000000000000000800000000000 .leaf .leaf))))
        (.node 17921 0x104000100100100100010104101921114001110001100505011954152105
          (.node 16904 0x1
            (.node 16899 0x100000000000000000000000000000000
              (.node 16898 0x100000000000000000000000000000001
                (.node 16897 0x1000000010001011011010000000000010001011011010001 .leaf .leaf)
                .leaf)
              (.node 16900 0x1 .leaf .leaf))
            (.node 17409 0x820000000000000000000000820000000
              (.node 17408 0x800000820020820800820000820828820820aa0820aaaa2a2aaaaaaa8aaaa .leaf .leaf)
              (.node 17920 0x43588530cd7354c715ad7adc7395ef5b9e76bdeb73ced7bd6e79daf7adcf3b5e .leaf .leaf)))
          (.node 17925 0x10000
            (.node 17923 0x1000000000000000000000000001000000000000000000000001
              (.node 17922 0x10000000000000000010000010000010001 .leaf .leaf)
              (.node 17924 0x100000000000000000000000000000001 .leaf .leaf))
            (.node 17927 0x100000000000000000000000000000000000000
              (.node 17926 0x1000000000000000000000000000000000000000000000001 .leaf .leaf)
              (.node 17928 0x1 .leaf .leaf)))))
      (.node 18444 0x2000000000000000000000000000000000000000000000080000000000000000
        (.node 18435 0x828000200028020020808828000028220a08028208020228020a2882822882
          (.node 17944 0x1
            (.node 17933 0x100000000000000000000000000000000
              (.node 17932 0x1
                (.node 17930 0x100000000 .leaf .leaf)
                .leaf)
              (.node 17938 0x1 .leaf .leaf))
            (.node 18433 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a
              (.node 18432 0x28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a2 .leaf .leaf)
              (.node 18434 0x8228228a28a28a20a28228a20a08028a28a28a28a28a28a28a28a28a28a28a28 .leaf .leaf)))
          (.node 18440 0x8000008028808000008000020200020020028000000000200800000000000800
            (.node 18438 0x802800000802800802000002800000022802002880000880000000000002
              (.node 18437 0xa28200000000000a00028800200000000800820800200020200000028000
                (.node 18436 0x8228008208020800800020008000028800a08000000000228a080000200002 .leaf .leaf)
                .leaf)
              (.node 18439 0x800228200000000000200028000a000000000000000008208000200202000 .leaf .leaf))
            (.node 18442 0x2200000000000008000000000000208000000000000000080000002282000000
              (.node 18441 0x800000000000000082000000000000002000002000000802000000000000002 .leaf .leaf)
              (.node 18443 0x200000028000800200000000000200000028800000028000000000000000 .leaf .leaf))))
        (.node 18458 0x8000008000000000000000000000000000000000020000000000000000000000
          (.node 18449 0x8000000000008000000000000000000000020000000000000000000000000000
            (.node 18447 0x20000000000002800080000000020000000000000000020082800020000000
              (.node 18446 0x800000000000000000000000000000000000000000020
                (.node 18445 0x200000000000000080000000080000280000080000000080000000000000200 .leaf .leaf)
                .leaf)
              (.node 18448 0x8000000000000000000 .leaf .leaf))
            (.node 18451 0x208000000000000000000000000000000000000000000
              (.node 18450 0x2000000000000000000000000800000000002 .leaf .leaf)
              (.node 18452 0x820000000000000000000000000200000000028000000000200000 .leaf .leaf)))
          (.node 18944 0x100900010104011121110115114915d7dd35135ff5975bfff7ffffdffffffffe
            (.node 18467 0x8000000000000000000000000000000000000000000000020000000000000000
              (.node 18459 0x2000000000000000000000000000000000000800002 .leaf .leaf)
              (.node 18468 0x2000000000000000000000000000000000000000000000002 .leaf .leaf))
            (.node 18946 0x10000010100000000000000010000000000000001
              (.node 18945 0x100004100000001000100000000010104000100000100110000004101004001 .leaf .leaf)
              (.node 18947 0x100000001000000000000000000000001 .leaf .leaf))))))
    (.node 20520 0x2
      (.node 20487 0x2800000000280000000000000000000000000000280
        (.node 19972 0x1
          (.node 19968 0x100010110100114510110110114514194114416d14516d965a6db6db2db4db6
            (.node 19456 0x800000820020820800020020820828820820a20820aaaa0aaaaaaaaa2aaaa
              (.node 18952 0x1
                (.node 18950 0x1 .leaf .leaf)
                .leaf)
              (.node 19457 0x820000000000000000000000800000000 .leaf .leaf))
            (.node 19970 0x100000000000000000000000000000001
              (.node 19969 0x1000000000001011011010001000000010001011011010001 .leaf .leaf)
              (.node 19971 0x100000000000000000000000000000000 .leaf .leaf)))
          (.node 20483 0x2800028000280000000028000a80a028200000002a008280a0280202820
            (.node 20481 0xa8aa2a8aa2a8aa2a8aa0a8a8280aa2a8aa2a8aa2a8aa2a8aa2a8aa2a8aa2a8aa
              (.node 20480 0x2a8aa2a8aa2a8aa2a8aa2a8aa2a8aa2a8aa2a8aa2a8aa2a8aa2a8aa2a8aa2a8a
                (.node 19976 0x1 .leaf .leaf)
                .leaf)
              (.node 20482 0xaa008280a02a02828280aa2a8aa2a8aa2a8aa2a8aa02828288aa02828280aa2 .leaf .leaf))
            (.node 20485 0x28000000002800000000000000000000000000002
              (.node 20484 0x8000280000000000000280000000020000800002800000000280000000000000 .leaf .leaf)
              (.node 20486 0x2800000000000002800028000000000000000 .leaf .leaf))))
        (.node 20496 0x280000000000000000000000000000000000000000000000000000000
          (.node 20492 0x2800000000280000000000000000000000000000000
            (.node 20490 0x2
              (.node 20489 0x8000000002800000000000000000000000000002800000000000000000000000
                (.node 20488 0x2800000000000000000028000000000000000000000000000 .leaf .leaf)
                .leaf)
              (.node 20491 0x28000000000000000 .leaf .leaf))
            (.node 20494 0x8000000000000000000000000000000000000000000000000000000000000000
              (.node 20493 0x280000000 .leaf .leaf)
              (.node 20495 0x2 .leaf .leaf)))
          (.node 20502 0x280000000000000000000000000000000
            (.node 20499 0x8000000000000000000000000000000000000000000000000000000000000000
              (.node 20497 0x280000000000000000000000000000000 .leaf .leaf)
              (.node 20500 0x2 .leaf .leaf))
            (.node 20510 0x2
              (.node 20509 0x8000000000000000000000000000000000000000000000000000000000000000 .leaf .leaf)
              (.node 20519 0x8000000000000000000000000000000000000000000000000000000000000000 .leaf .leaf)))))
      (.node 21513 0x2800000000000000000000000000000000000000002800000000000
        (.node 21505 0x228828a28a08a20a28a28228828a28a08a20a28a28228828a28a08a20a28a282
          (.node 20996 0x100000000000000000000000000000001
            (.node 20994 0x10000010100000000000000010000000000000001
              (.node 20993 0x100004100000001000100000000010104000100000100110000004101004001
                (.node 20992 0x100900010104011121110105115915d7d535935ff5935ff7d7fffdfffffffffe .leaf .leaf)
                .leaf)
              (.node 20995 0x100000001000000000000000000000001 .leaf .leaf))
            (.node 21000 0x1
              (.node 20998 0x1 .leaf .leaf)
              (.node 21504 0x28828a28a08a20a28a28228828a28a08a20a28a28228828a28a08a20a28a2822 .leaf .leaf)))
          (.node 21509 0x28000000000a00000000000000000000000000000028808a28808000000
            (.node 21507 0x20228000000000a20228a20228008208a08a20a28a20228808a28a08a20a28a2
              (.node 21506 0x228808a28a08a20a28a28228828a28a08a20a28a20228828a28a08a20a28a28 .leaf .leaf)
              (.node 21508 0x28000000000000000000028000000000a00000000000000000000a20228a .leaf .leaf))
            (.node 21511 0x28000000000000000000000000000000a000000000000000000000000
              (.node 21510 0x28000000000020228a2022800000000000000000000000000000000000 .leaf .leaf)
              (.node 21512 0x28000000000000000000000000000000000000000000000000000a00 .leaf .leaf))))
        (.node 21527 0x28000000000000000000000000000000000000000
          (.node 21521 0x28000000000000000000000000000000000000000000000
            (.node 21517 0x28000000000000000000000000000000a000000000280000000
              (.node 21515 0x28000000000000000000000000000000000000000000000000000
                (.node 21514 0x28000000000a000000000000000000000 .leaf .leaf)
                .leaf)
              (.node 21519 0x2800000000000000000000000000000000000000000000000 .leaf .leaf))
            (.node 21524 0x8000000000000000000000000000000000000000000000000000000000000000
              (.node 21522 0x2800000000000000000000000 .leaf .leaf)
              (.node 21525 0x2 .leaf .leaf)))
          (.node 22016 0x100900010104000120100105004904914925935ff5935ff5d7fff7fffffffffe
            (.node 21545 0x8000000000000000000000000000000000000000000000000000000000000000
              (.node 21535 0x280000000000000000000000000000000 .leaf .leaf)
              (.node 21546 0x2 .leaf .leaf))
            (.node 22018 0x10000010000000000000000010000000000000001
              (.node 22017 0x100004100000000000100000000000104000100000100100000004100004001 .leaf .leaf)
              (.node 22019 0x1000000000000000000000001 .leaf .leaf)))))))
  (.node 27650 0x8028020228a28200a00828a28a28a28a28a28a28200a00828a28a08028020a28
    (.node 24595 0x208000000000000000000000000000000000000000000
      (.node 24578 0x8a28a28a28a28a28a28208a28a20828a28a28a28a28a28a28a28a28a28a28a28
        (.node 24064 0x100900010104011121110115115915d7dd35935fb5975ffff7ff7ffffffffffe
          (.node 23041 0x10000000100000110010100410004010c0211053058411481
            (.node 22529 0x820000000000000000000000820000000
              (.node 22528 0x8000008200208208008000208208288208202a0820aaaa22aaaa8aaaaa2aa
                (.node 22022 0x1 .leaf .leaf)
                .leaf)
              (.node 23040 0x29065105a4594434996d12da65b4cb6996d32da65b4cb6996d32da65b4cb6996 .leaf .leaf))
            (.node 23044 0x1
              (.node 23042 0x1 .leaf .leaf)
              (.node 23552 0x800000000020820800000020820828820820aa0820a8aa2aaaaaaaa2aaaaa .leaf .leaf)))
          (.node 24070 0x1
            (.node 24067 0x100000001000000000000000000000001
              (.node 24066 0x10000010100000000000000010000000000000001
                (.node 24065 0x100004100000001000100000000010104000100000100110000004101004001 .leaf .leaf)
                .leaf)
              (.node 24068 0x100000000000000000000000000000001 .leaf .leaf))
            (.node 24576 0x28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a2
              (.node 24072 0x1 .leaf .leaf)
              (.node 24577 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a .leaf .leaf))))
        (.node 24587 0x8000a00000028000800200000000000200000208800000028000000000000000
          (.node 24583 0x800228200000000000200028000a280000000200000008008000200202000
            (.node 24581 0x8020a28200800000000200028800200000200800820800228020200000028000
              (.node 24580 0x28220008208020800828020028000828808008000028000228a08028820a20a
                (.node 24579 0x20828820228028028020828828028028228008828828a28a28a28a28a28a28a2 .leaf .leaf)
                .leaf)
              (.node 24582 0x8008000008028008020000028800000a2802020080000880000000000002 .leaf .leaf))
            (.node 24585 0x800000000000000082000000000000002002022000000802002800000000002
              (.node 24584 0x8000000800808000008000020200020020028000000000200800000000000800 .leaf .leaf)
              (.node 24586 0x2000080000000008000000000000208280000200000000080000002282000000 .leaf .leaf)))
          (.node 24591 0x20000000000002800080000000020000000002000000020082800020000002
            (.node 24589 0x280000000000000080000000080000280200080000000080000000000000200
              (.node 24588 0x2000000000000000000000000000000000020080000000080000000000000002 .leaf .leaf)
              (.node 24590 0x8000000000000000000800000000000000000008000000000000000000000020 .leaf .leaf))
            (.node 24593 0x8000000000008000000000000000000000020000200000000000000000000000
              (.node 24592 0x8000000000000000000 .leaf .leaf)
              (.node 24594 0x2020000000000080000000000800000000082 .leaf .leaf)))))
      (.node 25096 0x1
        (.node 24623 0x8000000000000000000000000000000000000000000000000000000200000000
          (.node 24602 0x8000008000000000000000000000000000000000020008000000000000000000
            (.node 24599 0x8000000000000000000000000000000000000000000200000000000000000000
              (.node 24597 0x2000000000000000000002
                (.node 24596 0x8000000000820000000000000000000000000200008000028000000000200000 .leaf .leaf)
                .leaf)
              (.node 24600 0x20000000000000000000080000000000080000002 .leaf .leaf))
            (.node 24611 0x8000000000000000000000000000000000000000000000020200000000000000
              (.node 24603 0x2000000000000000000000002000000000000800002 .leaf .leaf)
              (.node 24612 0x2000000000000000000000000000000000080000000000002 .leaf .leaf)))
          (.node 25090 0x10100000000000000010000000000000001
            (.node 25088 0x900000100010101110015115105d79d34915bf5875fbf76fdfbf7efdfbf7e
              (.node 24624 0x80000002 .leaf .leaf)
              (.node 25089 0x4100000000000100000000000100000100000000110000000100004001 .leaf .leaf))
            (.node 25092 0x100000000000000000000000000000001
              (.node 25091 0x1000000000000000000000001 .leaf .leaf)
              (.node 25094 0x1 .leaf .leaf))))
        (.node 27136 0x100900000104000120100104004904914924935ff5935ff5d7dffffffffffffe
          (.node 26114 0x1
            (.node 26112 0x100010110110114510110110114500110114516d14516cb65b6db69b6d96db6
              (.node 25601 0x820000000000000000000000800000000
                (.node 25600 0x800000820020020800800020820028820800a208202a8a22a8aa2a8aa2a8a .leaf .leaf)
                .leaf)
              (.node 26113 0x1000000010001011011010001000000010001011011000001 .leaf .leaf))
            (.node 26624 0x800000820020020800820020820828800820aa0820aa8a2aaaa2aaaaa8aaa
              (.node 26116 0x1 .leaf .leaf)
              (.node 26625 0x820000000000000000000000820000000 .leaf .leaf)))
          (.node 27140 0x100000000000000000000000000000000
            (.node 27138 0x10000010000000000000000010000000000000000
              (.node 27137 0x100004100000000000100000000000104000100000100100000004100004000 .leaf .leaf)
              (.node 27139 0x1000000000000000000000001 .leaf .leaf))
            (.node 27648 0x28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a2
              (.node 27142 0x1 .leaf .leaf)
              (.node 27649 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a .leaf .leaf))))))
    (.node 28676 0x28000002800000000000028002802a80a002800000a80200028000802a80
      (.node 27674 0x8000000000000000000000000000000000000000000000000000000000000000
        (.node 27659 0x28000000000000000000000000028000000000000000000000000
          (.node 27655 0x28000000000000a000000000000000000000000
            (.node 27653 0x28000000000000a00000000000000000000000000a00808a28808028000
              (.node 27652 0xa00808a28808028000000028000a00808a28808028020228a20200a
                (.node 27651 0x808a28808028020228a28200a00828a28a28a28a28a28a28200a00828a2880 .leaf .leaf)
                .leaf)
              (.node 27654 0x28020228a2020000000000000002800000000000000000000 .leaf .leaf))
            (.node 27657 0xa0000000000000000000000000000000
              (.node 27656 0x28000000000000000808a28808028000000000000000000000000000 .leaf .leaf)
              (.node 27658 0xa000000000000280000000 .leaf .leaf)))
          (.node 27665 0x28000000000000000000000000000000000000000a00000
            (.node 27663 0x2800000000000
              (.node 27661 0x28000000000000a000000000000000000
                (.node 27660 0x2800000000000000000000000000000000000000000 .leaf .leaf)
                .leaf)
              (.node 27664 0x280000000000000000000000000000000000000000000000000000000 .leaf .leaf))
            (.node 27670 0x280000000000000000000000000000000000000000000000000
              (.node 27668 0x28000000000000000 .leaf .leaf)
              (.node 27671 0x28000000000000000000000000000000000000000 .leaf .leaf))))
        (.node 28163 0x100000001000000000000000000000001
          (.node 27702 0x2
            (.node 27688 0x280000000000000000000000000000000
              (.node 27678 0x2800000000000000000000000
                (.node 27675 0x2 .leaf .leaf)
                .leaf)
              (.node 27701 0x8000000000000000000000000000000000000000000000000000000000000000 .leaf .leaf))
            (.node 28161 0x100004000000001000100000000010104000000000100100000004100000001
              (.node 28160 0x10080001010000112100011411190543dc359147709257b1c77bcef5bdaf73de .leaf .leaf)
              (.node 28162 0x10000010000000000000000010000000000000001 .leaf .leaf)))
          (.node 28672 0xaa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2a
            (.node 28166 0x1
              (.node 28164 0x100000000000000000000000000000001 .leaf .leaf)
              (.node 28168 0x1 .leaf .leaf))
            (.node 28674 0x82aa828202808a82aa8aaa2aa8aaa2aa8aa202808a82aa82820280aa82aa8aaa
              (.node 28673 0x2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2 .leaf .leaf)
              (.node 28675 0x202808002a8828202808a82aa8aaa2aa8aaa2aa82a2028082822a8002028080 .leaf .leaf)))))
      (.node 28696 0x280000000000000000000000000000000
        (.node 28685 0x8000000000000280000000000000000000000000000000000000000280000000
          (.node 28681 0x2800000000000000000000000000000000000000002800000000000
            (.node 28679 0x280000000000002800000000000000000000000000000000000000002
              (.node 28678 0x8000002800000000000000000002800000000000000000000000000280000000
                (.node 28677 0x28000000000000000000000000002800000280000028000000000000280 .leaf .leaf)
                .leaf)
              (.node 28680 0x28000002800000000000000000000000000000000000000000000000 .leaf .leaf))
            (.node 28683 0x28000000000000000000000000000000000000000000000000000
              (.node 28682 0x28000000000000280000000000000000000000000000000 .leaf .leaf)
              (.node 28684 0x28000000000000000 .leaf .leaf)))
          (.node 28690 0x2800000000000000000000000
            (.node 28687 0x2800000000000000000000000000000000000000000000000
              (.node 28686 0x2 .leaf .leaf)
              (.node 28689 0x28000000000000280000000000000000000000000000000 .leaf .leaf))
            (.node 28693 0x2
              (.node 28692 0x8000000000000000000000000000000000000000000000000000000000000000 .leaf .leaf)
              (.node 28695 0x28000000000000000000000000000000000000000 .leaf .leaf))))
        (.node 29185 0x1000000010001011001010001000000010000011011010001
          (.node 28714 0x2
            (.node 28703 0x280000000000000000000000000000000
              (.node 28700 0x2
                (.node 28699 0x8000000000000000000000000000000000000000000000000000000000000000 .leaf .leaf)
                .leaf)
              (.node 28713 0x8000000000000000000000000000000000000000000000000000000000000000 .leaf .leaf))
            (.node 28728 0x2
              (.node 28727 0x8000000000000000000000000000000000000000000000000000000000000000 .leaf .leaf)
              (.node 29184 0x100010110110114110110110014514594114516514506d345b6db2db6d36db6 .leaf .leaf)))
          (.node 29192 0x1
            (.node 29187 0x100000000000000000000000000000000
              (.node 29186 0x100000000000000000000000000000001 .leaf .leaf)
              (.node 29188 0x1 .leaf .leaf))
            (.node 30720 0x28828228a20a08a28828228a20a08a28828228a20a08a28828228a20a08a2882
              (.node 29696 0x800000000020820800000020820828820820aa0020aaaa2aaaaaa8aaaaaaa .leaf .leaf)
              (.node 30721 0xa08a28828228a20a08a28828228a20a08a28828228a20a08a28828228a20a08a .leaf .leaf))))))))

private def M5LRR : MTree :=
  (.node 43008 0x28828a28a08a20a28a28228828a28a08a20a28a28228828a28a08a20a28a2822
  (.node 35840 0x28aa228a82a828288aa2a88a2a0aa0a8a22a8aa228a82a82a288aa2a88a2a0a
    (.node 32788 0xa0000000008200000000020000000000000002000080000aa00000000000000a
      (.node 32771 0xaaaaa08aa80aa20aa022808aa800008aaa000a0aa088222aa20aa02aa00aaaaa
        (.node 31744 0x800000000020820800000020820828820820a80820aaaa2aaaaaa2aaaaaaa
          (.node 31233 0x1000100000000000100000000000100110000000100000001
            (.node 30725 0x208
              (.node 30724 0x208000008000808a288080008000000000000000000000000000000002082080
                (.node 30723 0x20228a20a08a28828228a20a08a2880802082080000000000000020820802022 .leaf .leaf)
                .leaf)
              (.node 31232 0x10010001010000110010010500011001410110151517555fd55ff5fffffffffe .leaf .leaf))
            (.node 31235 0x1
              (.node 31234 0x10000000000000001 .leaf .leaf)
              (.node 31236 0x1 .leaf .leaf)))
          (.node 32264 0x1
            (.node 32258 0x100000000000000000000000000000001
              (.node 32257 0x10000010001001411010041010211091403419052452211
                (.node 32256 0x29149348b4db4526512d16d16994cb45b65a6db2d36d969b6cb4db65a6db2d36 .leaf .leaf)
                .leaf)
              (.node 32260 0x1 .leaf .leaf))
            (.node 32769 0xaaaaa02aaa2aaaaaaaaaaa8aa0aaaaaaaaaaaa2aa2aaaaaaaaaaaaaaaaaaaaaa
              (.node 32768 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa .leaf .leaf)
              (.node 32770 0xaaaaa02aa22aaa0aa220008aaa82082aa82aa08aa80aaaaaaaaaa8aaa82aaaaa .leaf .leaf))))
        (.node 32780 0x20000000000000000002000002000002000200800000000aa00000000000800a
          (.node 32776 0xa00000080080800aa0808002220202000000800200000020200000008000080a
            (.node 32774 0xa00080800800080aa00802200002a000002a20020202800aa800008aa000800a
              (.node 32773 0xa002a0020088200aa002820aa802280aa02008008228022aa000080aa00aa08a
                (.node 32772 0xa0a2200aa208022aa280202aa080020aa880088aa00a008aaa0aaa0aa02aaaaa .leaf .leaf)
                .leaf)
              (.node 32775 0xa028000aa200080000080002000080aaa0820000220000000008020a00a0200a .leaf .leaf))
            (.node 32778 0x2000020000020008000000000020208aa0800a00000000080800000aa280002a
              (.node 32777 0xa80000800000000000200000020800000200222200000080000000820800000a .leaf .leaf)
              (.node 32779 0xa0008000000200008002000000820002000002008000000aa000000080000000 .leaf .leaf)))
          (.node 32784 0x2000000020000000080000002000000000000000a
            (.node 32782 0xa0000000000000800000000020000000020000080000000000000000000000aa
              (.node 32781 0xa280000000000000080000000880020aa00000a0000000080000000000000200 .leaf .leaf)
              (.node 32783 0xa00000000000800aa0008000800002020000000200000002008000000000000a .leaf .leaf))
            (.node 32786 0x20000202000000000008000000000080000000008a
              (.node 32785 0xa080000000008000000000080000000002020000200000000000000000000000 .leaf .leaf)
              (.node 32787 0xa000000000000000000200800000000000000000020000000000000000000000 .leaf .leaf)))))
      (.node 33281 0x100000000000001000100000000010100000000000100100000000100000001
        (.node 32803 0xa000000000000080000000000000000000000000000000020200000000000000
          (.node 32795 0xa00000000000000000800200000000000000000000000200000000000080000a
            (.node 32792 0x20002000000000000000000008000000000008000000a
              (.node 32791 0xa000000080000000000080000000000000000002000200000000000000000000
                (.node 32789 0x20000000000000000000000000000800000000a .leaf .leaf)
                .leaf)
              (.node 32794 0xa000008000000000000000000000000000000000020000000000000000000000 .leaf .leaf))
            (.node 32799 0xa000000000000000800000000000000000000000000000020000000000000000
              (.node 32796 0x2000000000000000000000000000080000000000000000a .leaf .leaf)
              (.node 32800 0x200000000000000000000000000000000800000000000000a .leaf .leaf)))
          (.node 32831 0xa000000000000000000000000000000000000000000000000000000000000002
            (.node 32815 0xa000000080000000000000000000000000000000000000000000000200000000
              (.node 32804 0x20200000000000000000000000000000000008000000000000a .leaf .leaf)
              (.node 32816 0x20000000000000000000000000000000000000000000000008000000a .leaf .leaf))
            (.node 32833 0x2
              (.node 32832 0xa .leaf .leaf)
              (.node 33280 0x10000001010000110101011401110153d41110475116179de74bd677b9ef5bde .leaf .leaf))))
        (.node 34306 0x10000000000000001
          (.node 33288 0x1
            (.node 33284 0x100000000000000000000000000000001
              (.node 33283 0x100000001000000000000000000000001
                (.node 33282 0x10000010000000000000000010000000000000001 .leaf .leaf)
                .leaf)
              (.node 33286 0x1 .leaf .leaf))
            (.node 34304 0x100100010100001100100105000110014101101515175557f55ff5fffffffffe
              (.node 33792 0x800000028000028a20228a28a28a20a2 .leaf .leaf)
              (.node 34305 0x1000100000000000100000000000100110000000100000001 .leaf .leaf)))
          (.node 34817 0x820000000000000000000000820000000
            (.node 34308 0x1
              (.node 34307 0x1 .leaf .leaf)
              (.node 34816 0x800000820020820800820000820828820820aa0820aaaa2a2aaaaaaa8aaaa .leaf .leaf))
            (.node 35329 0x10001011011000001000000010001011011010001
              (.node 35328 0x100010110110114500110110114510110114516c14516d145b69b6db65b6db6 .leaf .leaf)
              (.node 35330 0x1 .leaf .leaf))))))
    (.node 36900 0x2
      (.node 36873 0x2800000000000000000000002000000000000800000000000000002
        (.node 36864 0x28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a2
          (.node 36355 0x100000001000000000000000000000001
            (.node 36353 0x100004100000001000100000000010104000100000100110000004101004001
              (.node 36352 0x100900010104011121110115115915d7dd35935ff5935f77d7fffffffffffffe
                (.node 35841 0x2000020080200802008000080000a00202008020088202808a0a0020a822 .leaf .leaf)
                .leaf)
              (.node 36354 0x10000010100000000000000010000000000000001 .leaf .leaf))
            (.node 36358 0x1
              (.node 36356 0x100000000000000000000000000000001 .leaf .leaf)
              (.node 36360 0x1 .leaf .leaf)))
          (.node 36869 0x8000028000000028000a00028000220028800800828800200028200000028200
            (.node 36867 0x828200028028828220028a28a28228a28a28a28a28a28a28828a2882822882
              (.node 36866 0x8228828208a28a00a28228a28a28a28a28a28a28a28a28a28a28a28a28a28a28
                (.node 36865 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a .leaf .leaf)
                .leaf)
              (.node 36868 0x28028828208028200a28228a28a28a28a28a28a28828a00a28a088282280282 .leaf .leaf))
            (.node 36871 0x280000000000000000280000000000000000000000008000200002280
              (.node 36870 0x802800000002800800000000000002822000002880000002800000000002 .leaf .leaf)
              (.node 36872 0x8000000028000000000000000000000000028000000000000000000000000000 .leaf .leaf))))
        (.node 36884 0x28000000000000000
          (.node 36879 0x2800000000000000000000000000000000002800000000000
            (.node 36876 0x2800000000000000000000000000000000000000000
              (.node 36875 0x28000000000000000000000000028000000028000000000000000
                (.node 36874 0x280000000 .leaf .leaf)
                .leaf)
              (.node 36877 0x280000000000000000280000000000000000000000000000000 .leaf .leaf))
            (.node 36881 0x8000000000000000028000000000000000000000000000000000000000000000
              (.node 36880 0x280000000000000000000000000000000000000000000000000000000 .leaf .leaf)
              (.node 36882 0x2 .leaf .leaf)))
          (.node 36891 0x2
            (.node 36887 0x28000000000000000000000000000000000000000
              (.node 36886 0x280000000000000000280000000000000000000000000000000 .leaf .leaf)
              (.node 36890 0x8000000000000000000000000000000000000000000000000000000000000000 .leaf .leaf))
            (.node 36895 0x280000000000000000000000000000000
              (.node 36894 0x2800000000000000000000000 .leaf .leaf)
              (.node 36899 0x8000000000000000000000000000000000000000000000000000000000000000 .leaf .leaf)))))
      (.node 38912 0x800000820020820800020020820828820820a20820aaaa0aaaaaaaaa2aaaa
        (.node 37379 0x100000001000000000000000000000001
          (.node 36936 0x2
            (.node 36918 0x2
              (.node 36917 0x8000000000000000000000000000000000000000000000000000000000000000
                (.node 36904 0x280000000000000000000000000000000 .leaf .leaf)
                .leaf)
              (.node 36935 0x8000000000000000000000000000000000000000000000000000000000000000 .leaf .leaf))
            (.node 37377 0x100004100000001000100000000010104000100000100110000004101004001
              (.node 37376 0x100900010104011121110115115915d7dd35935ff5935df7d7fffffffffffffe .leaf .leaf)
              (.node 37378 0x10000010100000000000000010000000000000001 .leaf .leaf)))
          (.node 37888 0x800000000020820800000020820828820020aa0820aaaa2aaaa8aaaaaaaaa
            (.node 37382 0x1
              (.node 37380 0x100000000000000000000000000000001 .leaf .leaf)
              (.node 37384 0x1 .leaf .leaf))
            (.node 38401 0x10000011001010001000000000001011010010001
              (.node 38400 0x100010100110014110110100114410110110506514416914532da65b4cb6996 .leaf .leaf)
              (.node 38402 0x1 .leaf .leaf))))
        (.node 40962 0x800002000080000000000000000080200802008022
          (.node 39427 0x1
            (.node 39425 0x100000000000100000000000000000000000100000001
              (.node 39424 0x100000100000100000000000100010100100100010101104101114915977e
                (.node 38913 0x820000000000000000000000800000000 .leaf .leaf)
                .leaf)
              (.node 39426 0x10000000000000000 .leaf .leaf))
            (.node 40960 0x2a0aa0a82a2a8aa0288a2a8aa228aa2a8aa2a8aa2a8aa2a8aa2a8aa2a8aa2a8a
              (.node 39936 0x800000028000028820a28a28a28a08a2 .leaf .leaf)
              (.node 40961 0x8802008020080000020020880200802828020080a08822080200a2288a82a0a8 .leaf .leaf)))
          (.node 41473 0x1000000010001011011010001000000010001011011010001
            (.node 40964 0x20000800000000000000000000000000000
              (.node 40963 0x8002000200000000000000000000000000 .leaf .leaf)
              (.node 41472 0x100010110110114510110110114510110114516d14516db65b6db6db6db6db6 .leaf .leaf))
            (.node 41476 0x1
              (.node 41474 0x1 .leaf .leaf)
              (.node 41984 0x80000000002082080000002082080002082082082082aa20aa0aaaaaaaaaa .leaf .leaf)))))))
  (.node 49194 0x2
    (.node 48648 0x1
      (.node 46082 0x8020000200800008020000000
        (.node 43521 0x100000000000000000000000100000001
          (.node 43013 0x20820808000808a28a08020a28a28200828a28a08020a28
            (.node 43011 0x28200828a28a08020a28a20200020208208020820808000808a28a08020a28a2
              (.node 43010 0x8200828a28a08020a28a28200828a28a08020a28a28200828a28a08020a28a28
                (.node 43009 0x208828a28a08a20a28a28228828a28a08a20a28a28228828a28a08a20a28a282 .leaf .leaf)
                .leaf)
              (.node 43012 0xa20200020208208000000000000000000000020820808000808a28a08020a28a .leaf .leaf))
            (.node 43015 0x208
              (.node 43014 0x20800000000000200020228a2020002000000000000000000000000000000000 .leaf .leaf)
              (.node 43520 0x10000010000010000010001000110010010010101410411192553de .leaf .leaf)))
          (.node 45056 0x8000008200208208008000208208288208202a0820aaaa22aaaa8aaaaa2aa
            (.node 44545 0x10001011011010001000000010001011011010001
              (.node 44544 0x100000110110114510110110114510110014516d14516d141b6db6d96db6db6
                (.node 44032 0x800000000020820800000020820800020820820820820820820820a2aaaaa .leaf .leaf)
                .leaf)
              (.node 44546 0x1 .leaf .leaf))
            (.node 46080 0x28828008a20808208828028a20a08a28828228a20a08a28828228a20a08a2882
              (.node 45057 0x820000000000000000000000820000000 .leaf .leaf)
              (.node 46081 0x8020000200800008220008000008028000208a280082288200082 .leaf .leaf))))
        (.node 47618 0x1
          (.node 47104 0x800000820020820800820020820828820820aa0820a8aa2aaaaaaaa2aaaaa
            (.node 46594 0x10000000000000000
              (.node 46593 0x100000000000100000000000000000000000100000001
                (.node 46592 0x100000100000100000000000100010100100100010101104101114915977e .leaf .leaf)
                .leaf)
              (.node 46595 0x1 .leaf .leaf))
            (.node 47616 0x10110110114510110110114510100114516d14516d105b6db6d36db6db6
              (.node 47105 0x820000000000000000000000820000000 .leaf .leaf)
              (.node 47617 0x10001011011010001000000010001011011010001 .leaf .leaf)))
          (.node 48642 0x10000010000000000000000010000000000000001
            (.node 48640 0x10080001010000112101011410190553dc31914f719247b5c57bdeb7bde77bde
              (.node 48128 0x800000000020820800000020800828820820aa0820aa282aa2aaaaaaaaaaa .leaf .leaf)
              (.node 48641 0x100004000000001000100000000010104000000000100100000004100000001 .leaf .leaf))
            (.node 48644 0x100000000000000000000000000000001
              (.node 48643 0x100000001000000000000000000000001 .leaf .leaf)
              (.node 48646 0x1 .leaf .leaf)))))
      (.node 49168 0x280000000000000000000000000000000000000000000000000000000
        (.node 49160 0x8000000800000000000000028000000000028000008000028000000008208208
          (.node 49156 0xa28228228a28828a28a28a28a28a28a28a28a28a28a28a28a28208228820820a
            (.node 49154 0x8a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28
              (.node 49153 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a
                (.node 49152 0x28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a2 .leaf .leaf)
                .leaf)
              (.node 49155 0x28a28a28a08208228820828a28a28a28a28a28a28a28a28a28a28a28a28a28a2 .leaf .leaf))
            (.node 49158 0x28200000000028008000008228208a08a28228a20828a28a28a28a28a28a2
              (.node 49157 0x8a28a28a28a28a28a28208228820a20a20a28820800800228000000008228208 .leaf .leaf)
              (.node 49159 0xa082082280000000000280000280000280000000200280000008000280002000 .leaf .leaf)))
          (.node 49164 0x80000000000000000000000002
            (.node 49162 0x280000000000000000000000280000000
              (.node 49161 0x2002002800000800002820000000002 .leaf .leaf)
              (.node 49163 0x8000000000028000000000000000000000000000000000028000000000000000 .leaf .leaf))
            (.node 49166 0x8000000000000000000000000000000000000000000000000000000000000000
              (.node 49165 0x280000000000000000000000280000000 .leaf .leaf)
              (.node 49167 0x2800000000000000000000000000000000002800000000002 .leaf .leaf))))
        (.node 49179 0x2
          (.node 49174 0x280000000000000000000000000000000
            (.node 49172 0x8000000000000000000000000000000000000000000000028000000000000000
              (.node 49170 0x2800000000000000000000002
                (.node 49169 0x8000000000000000000000000000000000000000000000000000000000000000 .leaf .leaf)
                .leaf)
              (.node 49173 0x2 .leaf .leaf))
            (.node 49176 0x2
              (.node 49175 0x8000000000000000000000028000000000000000000000000000000000000000 .leaf .leaf)
              (.node 49178 0x8000000000000000000000000000000000000000000000000000000000000000 .leaf .leaf)))
          (.node 49187 0x8000000000000000000000000000000000000000000000000000000000000000
            (.node 49182 0x2800000000000000000000002
              (.node 49181 0x8000000000000000000000000000000000000000000000000000000000000000 .leaf .leaf)
              (.node 49183 0x280000000000000000000000000000000 .leaf .leaf))
            (.node 49192 0x280000000000000000000000000000000
              (.node 49188 0x2 .leaf .leaf)
              (.node 49193 0x8000000000000000000000000000000000000000000000000000000000000000 .leaf .leaf))))))
    (.node 55302 0x8020808a28808200820228a20208020808a2880800080000000000000000000
      (.node 50689 0x10001011011010000000000010001011011010001
        (.node 49664 0x100900010104011121110115115915d7dd35935df5935ff7d7fffffffffffffe
          (.node 49223 0x8000000000000000000000000000000000000000000000000000000000000000
            (.node 49205 0x8000000000000000000000000000000000000000000000000000000000000000
              (.node 49200 0x2
                (.node 49199 0x8000000000000000000000000000000000000000000000000000000000000000 .leaf .leaf)
                .leaf)
              (.node 49206 0x2 .leaf .leaf))
            (.node 49247 0x8000000000000000000000000000000000000000000000000000000000000000
              (.node 49224 0x2 .leaf .leaf)
              (.node 49248 0x2 .leaf .leaf)))
          (.node 49670 0x1
            (.node 49667 0x100000001000000000000000000000001
              (.node 49666 0x10000010100000000000000010000000000000001
                (.node 49665 0x100004100000001000100000000010104000100000100110000004101004001 .leaf .leaf)
                .leaf)
              (.node 49668 0x100000000000000000000000000000001 .leaf .leaf))
            (.node 50176 0x800000000020800800000020020828820800aa0820aaa22a8aaa2aa8aaa2a
              (.node 49672 0x1 .leaf .leaf)
              (.node 50688 0x100010100110114510010110114510110110516d04516d14536cb6db69b65b6 .leaf .leaf))))
        (.node 53762 0x100001004200840100001000000000000000000000101001005
          (.node 53248 0x800000820020020800820020820828800820aa0820aa082aaaa2aaaaa8aaa
            (.node 51201 0x820000000000000000000000800000000
              (.node 51200 0x800000820020020800800020820028820800a208202a8a22a8aa2a8aa2a8a
                (.node 50690 0x1 .leaf .leaf)
                .leaf)
              (.node 52224 0x800000028000028200a28a28a28828a2 .leaf .leaf))
            (.node 53760 0x4184132400534084990d32d86134c34996520da2534c96996c30da65a4cb2916
              (.node 53249 0x820000000000000000000000820000000 .leaf .leaf)
              (.node 53761 0x30084090020500100000010500004010816180530424584014010d12102510c3 .leaf .leaf)))
          (.node 55298 0x8200820228a20208020808a28a08200820228a20208020808a28808200820228
            (.node 55296 0x8a28a28a28a28228a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a2
              (.node 54272 0x800000000020820800000020820800020820820820820820820820a2aaaaa .leaf .leaf)
              (.node 55297 0xa20208220808a28808200820228a20228028a08a28808200820228a28208020a .leaf .leaf))
            (.node 55300 0x228a20208020808a28808000800000000000000000000000200020228a202080
              (.node 55299 0x20808a28808200820228a20208020808a28808200820228a20208020808a2880 .leaf .leaf)
              (.node 55301 0x200020228a20208020808a28808200820 .leaf .leaf)))))
      (.node 59904 0x100010110100114510110110114510110114416d14516d145a6db6db2db4db6
        (.node 57346 0x2002088000000000002008002000800200082
          (.node 56833 0x10001011011010001000000010001001011010001
            (.node 56320 0x80000000002002080000002082000002080002082002082080080082a228a
              (.node 55304 0x8000808a28808000800000000000000000000000000
                (.node 55303 0x200020228a202 .leaf .leaf)
                .leaf)
              (.node 56832 0x100010110110114510110110104510110114516d14512d145b6db4db6db6db6 .leaf .leaf))
            (.node 57344 0xa20a880aa822a28a82aa08a8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2a
              (.node 56834 0x1 .leaf .leaf)
              (.node 57345 0x200882028008002800200880020008822022808a002a02a8022028822a808a0 .leaf .leaf)))
          (.node 58880 0x10000000000010001000110010010010101410411192553de
            (.node 57348 0x20000800000000000000000000000000000
              (.node 57347 0x200008000000000000000000000 .leaf .leaf)
              (.node 58368 0x20000028000a28a28a28228a2 .leaf .leaf))
            (.node 59392 0x800000820020820800820020820828820820aa0020aa2828aa2aa8aaaaaaa
              (.node 58881 0x1 .leaf .leaf)
              (.node 59393 0x820000000000000000000000820000000 .leaf .leaf))))
        (.node 61444 0x200000000820000000000000000008a00000028820808a08828220a20208a280
          (.node 61440 0x28828228a20a08a28828228a20a08a28828228a20a08a28828228a20a08a2882
            (.node 60928 0x100000100000000000100010100100100010101104101114915977e
              (.node 59906 0x1
                (.node 59905 0x1011011010001000000010001011011010001 .leaf .leaf)
                .leaf)
              (.node 60929 0x100000000000000000000000100000001 .leaf .leaf))
            (.node 61442 0x8a20808a28828220a20208a28000028a20808a08828228a20a08a28828228a20
              (.node 61441 0xa08a28828228a20a08a28828228a20a08a28828228a20a08a28828228a20a08a .leaf .leaf)
              (.node 61443 0x28a20808a08828220a20208a28000028a20808a08828220a20208a2800022 .leaf .leaf)))
          (.node 61448 0x820000000
            (.node 61446 0x820000000000000000000000000000000000000082000000000000000
              (.node 61445 0x8a00000028820808a08828220a20208228000000a20000000000000000008 .leaf .leaf)
              (.node 61447 0x8a00000028820808a08828220a20208228000000a200000000000 .leaf .leaf))
            (.node 61450 0x8
              (.node 61449 0x2000000000000000000000000000000000000000000000000000000000000000 .leaf .leaf)
              (.node 62464 0x28000000280000282828282aaaaaaaaaa .leaf .leaf))))))))

private def M5LR : MTree := .node 30722 0x8a20a08a28828228a20a08a28808020820a08208020228a20a08a28828228a20 M5LRL M5LRR

private def M5L : MTree := .node 16396 0x22080000002800000000000002002002080200800080200080000000000082aa M5LL M5LR

private def M5RLL : MTree :=
  (.node 83969 0x820000000000000000000000820000000
  (.node 66049 0x1000000000000010000000000000000010000000001000001
    (.node 65554 0x2
      (.node 65537 0x8002802288228882820288828022800aa002a02a8082a2228802820aa08a802a
        (.node 64514 0x20008000000800200000020028000
          (.node 64000 0x10000010000010000010001000110010010010101410411192553de
            (.node 63488 0x800000820020820800820020820828820820a80820aa2828aa2aa2aaaaaaa
              (.node 62978 0x1
                (.node 62977 0x10001011011010001000000010001011011010001 .leaf .leaf)
                .leaf)
              (.node 63489 0x820000000000000000000000820000000 .leaf .leaf))
            (.node 64512 0x28028228a08a20a20a28228028a28a08a20a28a28228828a28a08a20a28a2822
              (.node 64001 0x100000000000000000000000100000001 .leaf .leaf)
              (.node 64513 0x200208080208208002200008200080208080000208082002008202282200 .leaf .leaf)))
          (.node 65028 0x100000000000000000000000000000001
            (.node 65026 0x10000010100000000000000010000000000000001
              (.node 65025 0x100000100000001000100000000010100000100000100110000000101000001
                (.node 65024 0x1001000101000111011101151111115755111157d51157d7d7d7d7fffffffffe .leaf .leaf)
                .leaf)
              (.node 65027 0x100000001000000000000000000000001 .leaf .leaf))
            (.node 65032 0x1
              (.node 65030 0x1 .leaf .leaf)
              (.node 65536 0x802a88828a22aa0aa28288228a0aa0a2a8aa820aa8a2aaaaa2aaaaaaaaaaaaaa .leaf .leaf))))
        (.node 65546 0x8000000000000000000000000000000280000000000000028000000280000002
          (.node 65542 0x8000000000000002800000000000000280000002800000028000000280028002
            (.node 65540 0x8000000280000002800000028002820280828002800000028000000280028002
              (.node 65539 0x8002800280000002800000028002808282028202808000028000000280028002
                (.node 65538 0x8002800282000002800000828202802288028002880282028082802280028002 .leaf .leaf)
                .leaf)
              (.node 65541 0x8002800280000002800000028000000280000000000000028000000000000002 .leaf .leaf))
            (.node 65544 0x8000000000000002800000000000000280000002800000028000000280028002
              (.node 65543 0x8002800280000002800000028000000280000000000000028000000000000002 .leaf .leaf)
              (.node 65545 0x8000000000000002800000000000000280000000000000028000000000000002 .leaf .leaf)))
          (.node 65550 0x8000000000000000000000000000000000000000000000000000000000000002
            (.node 65548 0x280000000000000028000000000000002
              (.node 65547 0x8000000000000000000000000000000280000000000000028000000000000002 .leaf .leaf)
              (.node 65549 0x8000000000000000000000000000000280000000000000000000000000000000 .leaf .leaf))
            (.node 65552 0x2
              (.node 65551 0x8000000000000002800000000000000000000000000000000000000000000002 .leaf .leaf)
              (.node 65553 0x8000000000000000000000000000000280000000000000000000000000000000 .leaf .leaf)))))
      (.node 65577 0x8000000000000000000000000000000000000000000000000000000000000000
        (.node 65564 0x2
          (.node 65559 0x8000000000000000000000000000000000000000000000000000000000000000
            (.node 65557 0x2
              (.node 65556 0x8000000000000000000000000000000000000000000000028000000000000002
                (.node 65555 0x8000000000000000000000000000000000000000000000000000000000000000 .leaf .leaf)
                .leaf)
              (.node 65558 0x280000000000000000000000000000000 .leaf .leaf))
            (.node 65562 0x8000000000000000000000000000000000000000000000000000000000000000
              (.node 65560 0x280000000000000000000000000000002 .leaf .leaf)
              (.node 65563 0x8000000000000000000000000000000000000000000000000000000000000002 .leaf .leaf)))
          (.node 65571 0x8000000000000000000000000000000000000000000000000000000000000000
            (.node 65567 0x8000000000000000000000000000000280000000000000000000000000000000
              (.node 65566 0x2
                (.node 65565 0x8000000000000000000000000000000000000000000000000000000000000000 .leaf .leaf)
                .leaf)
              (.node 65568 0x2 .leaf .leaf))
            (.node 65575 0x8000000000000000000000000000000000000000000000000000000000000000
              (.node 65572 0x2 .leaf .leaf)
              (.node 65576 0x280000000000000000000000000000002 .leaf .leaf))))
        (.node 65600 0x2
          (.node 65590 0x2
            (.node 65584 0x2
              (.node 65583 0x8000000000000000000000000000000000000000000000000000000000000000
                (.node 65578 0x2 .leaf .leaf)
                .leaf)
              (.node 65589 0x8000000000000000000000000000000000000000000000000000000000000000 .leaf .leaf))
            (.node 65592 0x2
              (.node 65591 0x8000000000000000000000000000000000000000000000000000000000000000 .leaf .leaf)
              (.node 65599 0x8000000000000000000000000000000000000000000000000000000000000000 .leaf .leaf)))
          (.node 65632 0x2
            (.node 65608 0x2
              (.node 65607 0x8000000000000000000000000000000000000000000000000000000000000000 .leaf .leaf)
              (.node 65631 0x8000000000000000000000000000000000000000000000000000000000000000 .leaf .leaf))
            (.node 65664 0x2
              (.node 65663 0x8000000000000000000000000000000000000000000000000000000000000000 .leaf .leaf)
              (.node 66048 0x100000110010100110110114594110116d10116d34596d36db6db6db6 .leaf .leaf))))))
    (.node 73736 0x200000000000000800
      (.node 70656 0x28000028000a28a28a20a28a2
        (.node 68098 0x10000000000000000
          (.node 66560 0x2800000020000028082028222a8aa0a8a
            (.node 66052 0x1
              (.node 66051 0x100000000000000000000000000000000
                (.node 66050 0x100000000000000000000000000000001 .leaf .leaf)
                .leaf)
              (.node 66056 0x1 .leaf .leaf))
            (.node 68096 0x100000100000100000000000100010100100100010101104101114915977e
              (.node 67584 0x800000028000028200228a28a28a20a2 .leaf .leaf)
              (.node 68097 0x100000000000100000000000000000000000100000001 .leaf .leaf)))
          (.node 69122 0x100001004200840100001000000000000000000004000
            (.node 69120 0x21005224a00b4c94114912802134410116d305a6594436996d32da65b4cb6996
              (.node 68608 0x28000000280000282828282aaaaaaaaaa
                (.node 68099 0x1 .leaf .leaf)
                .leaf)
              (.node 69121 0x401080211040010442008441000411080211040010442008401000018000081 .leaf .leaf))
            (.node 69632 0x800000820020820800820000820828820820aa0820aa28282a2aaaaa8aaaa
              (.node 69123 0x10000100420084010000100000000000000 .leaf .leaf)
              (.node 69633 0x820000000000000000000000820000000 .leaf .leaf))))
        (.node 73728 0x28a20a28a28a28228a08a20a28828a28a28a28a28a28a28a28a28a28a28a28a2
          (.node 72192 0x100010110110114410110110114510110114514114514514514514d365b6db6
            (.node 71682 0x80200822008002000800000000000000000000000080
              (.node 71681 0x2028028002008820080200000080200822008002802808820200080800000822
                (.node 71680 0x88a220282a820288a828888200280a8a2288aa228a82a82a288aa2a88a2a0a .leaf .leaf)
                .leaf)
              (.node 71683 0x802008020000000000000000000000000000 .leaf .leaf))
            (.node 72194 0x1
              (.node 72193 0x10001011010010001000000010001011011010001 .leaf .leaf)
              (.node 72704 0x800000000020820800000020820800020820820820820820820820a2aaaaa .leaf .leaf)))
          (.node 73732 0x200080080200000000200000000000000000000000002002080000200000
            (.node 73730 0x200800800200800a00000028020008200a20808000a08008200228
              (.node 73729 0xa08220220a08008a00208200008800020208220800a202288002280288082208 .leaf .leaf)
              (.node 73731 0x80800000000000002000080800000822000800000002000002002800002800 .leaf .leaf))
            (.node 73734 0x800000000000000002000000000000800000000000002
              (.node 73733 0x200000000000000000800200000000800000800200000000000008000 .leaf .leaf)
              (.node 73735 0x2000000000000000008008000000002000 .leaf .leaf)))))
      (.node 77825 0x820000000000000000000000800000000
        (.node 74752 0x800000000020820800000020820800020820820820820820820820a2aaaaa
          (.node 74240 0x10000010000010000010001000110010010010101410411192553de
            (.node 73740 0x2000000000000000000000000000000000000000000000000000000000000000
              (.node 73738 0x2000000000000008000000000000000000000000000000000000000000000000
                (.node 73737 0x800000000000000002000000000000000000000000000000000000000000000 .leaf .leaf)
                .leaf)
              (.node 73741 0x80000000000000000 .leaf .leaf))
            (.node 74242 0x10000000000000000
              (.node 74241 0x100000000000100000000000100000000000100000001 .leaf .leaf)
              (.node 74243 0x1 .leaf .leaf)))
          (.node 75776 0x800000820020820800820020820828820020aa0820aa2828aa28aaaaaaaaa
            (.node 75265 0x10001001011010001000000010001011010010001
              (.node 75264 0x100010010110104510110110114410110104512d145169144b4db65a6db2d36 .leaf .leaf)
              (.node 75266 0x1 .leaf .leaf))
            (.node 76800 0x20000028000228a20a08a2882
              (.node 75777 0x820000000000000000000000820000000 .leaf .leaf)
              (.node 77824 0x800000820020820800020020820828820820a20820aa2808aa2aaaaa2aaaa .leaf .leaf))))
        (.node 81921 0x802208822088020080220882208802828020080200820080200a0280a02a0a8
          (.node 79361 0x1
            (.node 78848 0x800822a
              (.node 78337 0x1
                (.node 78336 0x10114510100010114500110114514514514414514514116596db6 .leaf .leaf)
                .leaf)
              (.node 79360 0x10000000000010001000110010010010101410411192553de .leaf .leaf))
            (.node 81408 0x100000001101145b6
              (.node 79872 0x800000028000028000828228a28a08a2 .leaf .leaf)
              (.node 81920 0x2a0aa0a82a2a82a0288a2a88a228aa2a8aa2a8aa2a8aa2a8aa2a8aa2a8aa2a8a .leaf .leaf)))
          (.node 82432 0x100000000000100010000100100010101104101114915977e
            (.node 81923 0x802008020080000000000000000000000000000000000000000200802008020
              (.node 81922 0x802008020080000000000000000000000002008020080200802208822088020 .leaf .leaf)
              (.node 81924 0x200802008020 .leaf .leaf))
            (.node 82944 0x800000028000028a20a28a28a28a28a2
              (.node 82433 0x1 .leaf .leaf)
              (.node 83968 0x820000820000820000820028020820aa0820aa2828aa0aaaaaaaaaa .leaf .leaf)))))))
  (.node 99328 0x800000000020820800000020820800020820820820820820820820a2aaaaa
    (.node 92164 0x2008000000000000000000000000000000
      (.node 87040 0x820028a
        (.node 86021 0x228200828808a08200820000028000008200820a20228200828808a08200820
          (.node 86017 0x228828a28a08a20a28a28228828828a08a20a20a28228828a08a08a20a282282
            (.node 84482 0x1
              (.node 84481 0x10000011001010000000000000001011010010001
                (.node 84480 0x100010100110010110010100110010110110100100010110110004534096196 .leaf .leaf)
                .leaf)
              (.node 86016 0x28828a28a08a20a28a28228828a28a08a20a28a28228828a28a08a20a28a2822 .leaf .leaf))
            (.node 86019 0x28200828808a08200820000028000028200820a20a28220828a28a08a20a28a2
              (.node 86018 0x8228828828a08a20a20a28228828a08a08a20a28228228828a28a08a20a28a28 .leaf .leaf)
              (.node 86020 0x28000008200820a20228200828808a08200820000028000008200820a202 .leaf .leaf)))
          (.node 86026 0x820000020000008200820a20228200828808a082008200000080000082000
            (.node 86024 0x8200000000000000000000000000820000020000008200820
              (.node 86023 0xa20228200828808a082008200000080000082000000000000000000000000008
                (.node 86022 0x20000000000008200000000000000000000000000820000020000008200820a2 .leaf .leaf)
                .leaf)
              (.node 86025 0x82000000000000000000000000000000000000000 .leaf .leaf))
            (.node 86029 0x2000000000000000000000000000000000000000000000000000000000000000
              (.node 86027 0x8200000000000000000000000 .leaf .leaf)
              (.node 86030 0x8 .leaf .leaf))))
        (.node 89602 0x10000000000000000
          (.node 88065 0x20000000000000000000000820000000
            (.node 87554 0x1
              (.node 87553 0x10001011001010001000000010000011011010001
                (.node 87552 0x100010110110110110110110010110110110110110100110114110d34516db6 .leaf .leaf)
                .leaf)
              (.node 88064 0x8200008200008200008200008208208208208208208208a2828aaaa .leaf .leaf))
            (.node 89600 0x100000100000000000100010000100100000101004100110905135e
              (.node 89088 0x8020a28a2 .leaf .leaf)
              (.node 89601 0x100000000000100000000000000000000000100000001 .leaf .leaf)))
          (.node 92160 0x20800008200a00008800228020a00828820228a20a00a28828228a20a08a2882
            (.node 90112 0x8000008200208208008000208208288208202a0820aa2820aa2a8aaaaa2aa
              (.node 89603 0x1 .leaf .leaf)
              (.node 90113 0x820000000000000000000000820000000 .leaf .leaf))
            (.node 92162 0x800220800800020000000200800000000000000
              (.node 92161 0x2008000000000000002008000000000000000000080002008088002208008002 .leaf .leaf)
              (.node 92163 0x20080000000000000000000000 .leaf .leaf)))))
      (.node 98305 0xa08220220800028820a00208228820820208220820a00228a28828828a28a288
        (.node 96256 0x8000008200208208008200208008008208208208208208208208a2a2aaaaa
          (.node 94209 0x820000000000000000000000820000000
            (.node 93697 0x1
              (.node 93696 0x101145101000101145101101145145145145145145145165b6db6
                (.node 93184 0x800822a .leaf .leaf)
                .leaf)
              (.node 94208 0x800000820020820800820020820828820820aa0820a82828aa2aaaa2aaaaa .leaf .leaf))
            (.node 94721 0x1
              (.node 94720 0x10000000000010001000110010010010101410411192553de .leaf .leaf)
              (.node 95232 0x8220a28a2 .leaf .leaf)))
          (.node 96770 0x1000000100040800204001000000100000000000040000005
            (.node 96768 0x514116094d30504d90112190934434136586d32d14d969b64b4db65a6db2d36
              (.node 96257 0x820000000000000000000000820000000 .leaf .leaf)
              (.node 96769 0x102100810014004080420500110010110100010004084120410d1010219083 .leaf .leaf))
            (.node 97280 0x8000000000200208000000208200000208008208200208008008208222a8a
              (.node 96771 0x100000010004080020400100000010000000000 .leaf .leaf)
              (.node 98304 0x20a20a28a28a28800a08a28a28a28228a28a28a28a28a28a28a28a28a28a28a2 .leaf .leaf))))
        (.node 98314 0x2080000000000008000000000000000000000000000000000000000000000208
          (.node 98310 0x2080020820800000000802082080020820882000000002082880020820800000
            (.node 98308 0x2080200000080208208002282080000000000208208002082082080000200208
              (.node 98307 0x2080020820800000002002082880020822800800000022082080022820802800
                (.node 98306 0x20820a00a08a08000800a00020828800208208820000000028828a00228 .leaf .leaf)
                .leaf)
              (.node 98309 0x20820800208208000000800220820a00a08208800200000020820808208 .leaf .leaf))
            (.node 98312 0x20820800208208000000000020820800000000000200000000000000a08
              (.node 98311 0x2080000000000208208000000000002000000000200002082088000000002208 .leaf .leaf)
              (.node 98313 0x2880000000000000002000000000020820802000000002082080020820800000 .leaf .leaf)))
          (.node 98318 0x8000000000000000000000000
            (.node 98316 0x2080000000000000000000000000020820800000000002082080020820800000
              (.node 98315 0x20820800208208000000000020820800000000000000000000000000208 .leaf .leaf)
              (.node 98317 0x80000000000000208 .leaf .leaf))
            (.node 98320 0x208
              (.node 98319 0x2080000000000000000000000000000000000000000000000000000000000000 .leaf .leaf)
              (.node 98321 0x200000000000000000000000 .leaf .leaf))))))
    (.node 110594 0x8200820a20228208020828808a08200820a20228208020828808a08200820a20
      (.node 105984 0x1000100000001000101000101101145b6
        (.node 102912 0x101145101000101145101101145145145145145145145165b6db6
          (.node 100353 0x820000000000000000000000820000000
            (.node 99842 0x1
              (.node 99841 0x11001010001000000000001011010010001
                (.node 99840 0x1000101001000141101101001144101101104045144141145005045304b4996 .leaf .leaf)
                .leaf)
              (.node 100352 0x800000820020800800820020020828820800aa0820aaa2288a2a2aa8aaa2a .leaf .leaf))
            (.node 102400 0x800000820020020800800020820028820800a208202a0820a82a2a8aa2a8a
              (.node 101376 0x8220a20a2 .leaf .leaf)
              (.node 102401 0x820000000000000000000000800000000 .leaf .leaf)))
          (.node 103939 0x1
            (.node 103937 0x100000000000100000000000000000000000100000001
              (.node 103936 0x100000100000100000000000100010100100100010101104101114915977e
                (.node 102913 0x1 .leaf .leaf)
                .leaf)
              (.node 103938 0x10000000000000000 .leaf .leaf))
            (.node 104960 0x10000000000010001000110010010010101410411192553de
              (.node 104448 0x8220828a2 .leaf .leaf)
              (.node 104961 0x1 .leaf .leaf))))
        (.node 108544 0x8200008200008200008200008208208208208208208208a2828aaaa
          (.node 107521 0x2008008002000000000000000000000080208002002008000008082200202082
            (.node 106497 0x820000000000000000000000820000000
              (.node 106496 0x8000008200200208008200208208008008208208208208208200a2a2a8aaa
                (.node 105985 0x1 .leaf .leaf)
                .leaf)
              (.node 107520 0x800228000200808808228820208208820228a20208828828208a20a08a2802 .leaf .leaf))
            (.node 107523 0x20080000000080020000000000000000000000000000000000000000000000
              (.node 107522 0x200800000800200000000200800000000000000000200800000000800200000 .leaf .leaf)
              (.node 107525 0x200800000000000000 .leaf .leaf)))
          (.node 109058 0x1
            (.node 109056 0x100010110110110110110110110110110110110110110110114114d34596db6
              (.node 108545 0x820000000000000000000000820000000 .leaf .leaf)
              (.node 109057 0x10001011011010001000000010001011001010001 .leaf .leaf))
            (.node 110592 0x28a08a28200828a20a28a08828a28828a28a28a28a28a28a28a28a28a28a28a2
              (.node 110080 0x100000000000100000000100100100101004104110925135e .leaf .leaf)
              (.node 110593 0x228208020828808a08200820a20228208820828808a08a28828a28228a28220a .leaf .leaf)))))
      (.node 114688 0xa202880aa822808a822a08a8a2a2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2a
        (.node 111104 0x100000000000100010000100100010101104101114915977e
          (.node 110599 0x8000000080008288088082008202202282000200000002000000008000000
            (.node 110597 0x8808200820220228200020000000200000000800000008000828808808200820
              (.node 110596 0x220228200020000000200000000800000008000828808808200820a202282080
                (.node 110595 0x20828808a08200820a20228208020828808a08200820a20228208020828808a0 .leaf .leaf)
                .leaf)
              (.node 110598 0x800082880880820082022022820002000000020000000080000000800082880 .leaf .leaf))
            (.node 110602 0x8000000080008288088082008202202
              (.node 110601 0x2820002000000020000000000000000000000000000000000000000000000000 .leaf .leaf)
              (.node 110605 0x8000000080008288088082008202202282000200000002000000000 .leaf .leaf)))
          (.node 112130 0x1
            (.node 112128 0x100010110110110110110110110110110110110110110110114114d34596db6
              (.node 111105 0x1 .leaf .leaf)
              (.node 112129 0x10001011011010001000000010001010011010001 .leaf .leaf))
            (.node 112641 0x820000000000000000000000800000000
              (.node 112640 0x820000020000800000820000820800020820020820800802828228a .leaf .leaf)
              (.node 113664 0x8220a28a2 .leaf .leaf))))
        (.node 118272 0x100000000000100010000010100110536
          (.node 115200 0x100010000000000010100000110014196
            (.node 114691 0x200080020008002000000000000000000000000000000008002000800200080
              (.node 114690 0x200080020008002000000000000000080020008002000808202080820208082
                (.node 114689 0x2000800200080028002000800200088a2020808a022808a8222088822208882 .leaf .leaf)
                .leaf)
              (.node 114692 0x8002000800200080 .leaf .leaf))
            (.node 116736 0x8220228a2
              (.node 115201 0x1 .leaf .leaf)
              (.node 117760 0x820028a .leaf .leaf)))
          (.node 119808 0x8220a08a2
            (.node 118784 0x8200008200008200008200008208208200208208208208a0828aaaa
              (.node 118273 0x1 .leaf .leaf)
              (.node 118785 0x820000000000000000000000820000000 .leaf .leaf))
            (.node 120321 0x1
              (.node 120320 0x100000000000100010001100100100101014104111925535e .leaf .leaf)
              (.node 121856 0x800822a .leaf .leaf))))))))

private def M5RLR : MTree :=
  (.node 181760 0x100000000000100010001100100100101014104111925135e
  (.node 146944 0x100000000000100010000100100010101104101114915977e
    (.node 133633 0x1
      (.node 129024 0x28000200808220200800228008a00a08a20a08a28228828a20a08a20a28a2822
        (.node 124928 0x2aa
          (.node 122885 0x800000000000000000000000000000000000000000000000000000000000000
            (.node 122883 0x20080000000000000000000020
              (.node 122882 0x800000000000000000000200800000000000000000000200800000000000000
                (.node 122881 0x2008000000002008000000002008000000002008000080 .leaf .leaf)
                .leaf)
              (.node 122884 0x2008000000000000000000000000000000 .leaf .leaf))
            (.node 124416 0x10114510100010114510110114516d14516d145b6db6db6db6db6
              (.node 122886 0x20 .leaf .leaf)
              (.node 124417 0x1 .leaf .leaf)))
          (.node 125952 0x20a28a2
            (.node 125442 0x10000000000000000
              (.node 125441 0x100000000000100000000000000000000000100000001
                (.node 125440 0x100000100000000000100010000100100000101004100110905135e .leaf .leaf)
                .leaf)
              (.node 125443 0x1 .leaf .leaf))
            (.node 126977 0x820000000000000000000000820000000
              (.node 126976 0x8200008200008200008200008208208008208208208208a2828aaaa .leaf .leaf)
              (.node 128000 0x820028a .leaf .leaf))))
        (.node 131074 0x800202002088000000000002000080000000000002
          (.node 130048 0x2aa
            (.node 129027 0x8000200008000a0020000000000000000000000
              (.node 129026 0x800200000000000000800200000000000000
                (.node 129025 0x800020000800228000200008000a002000008002008008202008000 .leaf .leaf)
                .leaf)
              (.node 129028 0x8002000000000000000000000000000000 .leaf .leaf))
            (.node 131072 0x2808820a20aa08228088220a0a20a2a8a8820aa8a22aaaa28aaaaaaaaaaaaa
              (.node 130560 0x100000000000000010100000110014116 .leaf .leaf)
              (.node 131073 0x8002802008000080020000800000800a200220088080222008000208a08a0028 .leaf .leaf)))
          (.node 132608 0x100000000000100010000100100010101104101114915977e
            (.node 131076 0x20000800000000000000000000000000000
              (.node 131075 0x8002000200008000000000000000000000 .leaf .leaf)
              (.node 132096 0xa2 .leaf .leaf))
            (.node 133120 0x820028a
              (.node 132609 0x1 .leaf .leaf)
              (.node 133632 0x1000100000001000101000101101145b6 .leaf .leaf)))))
      (.node 141312 0x8220a28a2
        (.node 138245 0x200800
          (.node 138240 0x20000220a00a08800008028a20200800020228a20a00228828228a20a08a2882
            (.node 136192 0x800822a
              (.node 135680 0x100000000000100000000100100100100004104100925135e
                (.node 135168 0x8220a20a2 .leaf .leaf)
                .leaf)
              (.node 137216 0x2aa .leaf .leaf))
            (.node 138242 0x200800000000000000000000000200800000000000000000000000000000000
              (.node 138241 0x80200000000002008000000000080200000000002088000000008002080 .leaf .leaf)
              (.node 138243 0x20080000000000000000000000020080000000000000000000000 .leaf .leaf)))
          (.node 139776 0x100000000000100010000010100110536
            (.node 139264 0x8200008200008200008200008208208208208208200208a2828aaaa
              (.node 138246 0x20080000000000000000000000000000000000000000000000 .leaf .leaf)
              (.node 139265 0x820000000000000000000000820000000 .leaf .leaf))
            (.node 140800 0x100000000000100010001100100100101014104111925135e
              (.node 139777 0x1 .leaf .leaf)
              (.node 140801 0x1 .leaf .leaf))))
        (.node 143366 0x800000000000000000000000000000000000000000000000000000000000000
          (.node 143362 0x800200000000200800008002000000000000000000000000000000
            (.node 143360 0x8002200820820288002888020020028822880a228282a8222882a2a88a2a0a
              (.node 142849 0x1
                (.node 142848 0x1000100000001000101000101101145b6 .leaf .leaf)
                .leaf)
              (.node 143361 0x2008008002000020080000000080220820008002002008800200000800000002 .leaf .leaf))
            (.node 143364 0x200000000000000000000000000000000000000000000000000000000000000
              (.node 143363 0x20080000000080020000000000002008000000000000000000000000200800 .leaf .leaf)
              (.node 143365 0x200800000000000080 .leaf .leaf)))
          (.node 145409 0x820000000000000000000000820000000
            (.node 144384 0x8200828a2
              (.node 143367 0x20 .leaf .leaf)
              (.node 145408 0x8000008200008200008200008208208208208208208208a2828aaaa .leaf .leaf))
            (.node 145921 0x10000011001010001000000000000011010010001
              (.node 145920 0x100010100110010110110100010010110110100110000110110100534416996 .leaf .leaf)
              (.node 145922 0x1 .leaf .leaf))))))
    (.node 163845 0x802000000000000000000000000000000000000000000000000000000000000
      (.node 153600 0x200a2882
        (.node 148993 0x10001010011010001000000010001011011010001
          (.node 147459 0x2080002000080002000080000000000000000800000000000000000000000000
            (.node 147457 0xa08020200808028a20808020000a00028200a20008020228a08220208808220a
              (.node 147456 0x28a28228a08a28228808a20a28828a28a28a28a28a28a28a28a28a28a28a28a2
                (.node 146945 0x1 .leaf .leaf)
                .leaf)
              (.node 147458 0x200000000000000200000000000000000a00008000208008020208 .leaf .leaf))
            (.node 148480 0x820020a
              (.node 147460 0x200008000200008000208 .leaf .leaf)
              (.node 148992 0x100010110110110110110110110110110110110110110110114114d34596db6 .leaf .leaf)))
          (.node 151552 0x8200008200008200008200008200208208208208208208a2828aaaa
            (.node 149505 0x820000000000000000000000820000000
              (.node 149504 0x200008200008200008200008208208208208208208208a2828aaaa
                (.node 148994 0x1 .leaf .leaf)
                .leaf)
              (.node 150528 0x28000028000a08a20a28a2822 .leaf .leaf))
            (.node 152064 0x1000100000001000101000101101145b6
              (.node 151553 0x820000000000000000000000820000000 .leaf .leaf)
              (.node 152065 0x1 .leaf .leaf))))
        (.node 161280 0x100000000000000010000000100010116
          (.node 156672 0x8200828a2
            (.node 155649 0x820000000000000000000000800000000
              (.node 155648 0x8200008200000200008200008208208208208208008208a2820aaaa
                (.node 154112 0x100000000000100000000100100000101104100114905935e .leaf .leaf)
                .leaf)
              (.node 156160 0x10000000100000101010100111105515e .leaf .leaf))
            (.node 158720 0x820020a
              (.node 157696 0x800822a .leaf .leaf)
              (.node 159744 0x8200808a2 .leaf .leaf)))
          (.node 163841 0x802000000008020080200000000802828020000000000000000802808028020
            (.node 162816 0x2
              (.node 161281 0x1 .leaf .leaf)
              (.node 163840 0x802802008228020280208000008a0228822802a288282a8aa2a8aa2a8aa2a8a .leaf .leaf))
            (.node 163843 0x802000000000000000000000000802008020000000000000000000000008020
              (.node 163842 0x802000000000000000000000000000000000000000080200802000000008020 .leaf .leaf)
              (.node 163844 0x802008020000000000000000000000008020 .leaf .leaf)))))
      (.node 172034 0x200000000000000000000000000000000000000000000800200000000000000
        (.node 168448 0x100000000000100010000100100010101104101114915975e
          (.node 165888 0x800000028000028a20a28a28a28a28a2
            (.node 163848 0x8020
              (.node 163847 0x802000000000000000000000000000000000000000000000000000000000000
                (.node 163846 0x8020 .leaf .leaf)
                .leaf)
              (.node 164864 0x800822a .leaf .leaf))
            (.node 166401 0x1
              (.node 166400 0x100000000000100010001000100000101010100111105515e .leaf .leaf)
              (.node 167936 0x82082aa .leaf .leaf)))
          (.node 170497 0x1
            (.node 168960 0x2
              (.node 168449 0x1 .leaf .leaf)
              (.node 170496 0x1000100000001000101000101101145b6 .leaf .leaf))
            (.node 172032 0x20800200a00a20a08228220828a20a08a20a08828228828a20a08a20a28a2822
              (.node 171520 0x10000000100000101010100111105515e .leaf .leaf)
              (.node 172033 0x8002000000008002000000008002000000000000002000008002080000 .leaf .leaf))))
        (.node 176128 0x820820a
          (.node 174080 0x820020a
            (.node 172037 0x200000000000000000000000000000000000000000000000000000000000000
              (.node 172036 0x8002000000000000000000000000000000
                (.node 172035 0x80020000000000000000000080 .leaf .leaf)
                .leaf)
              (.node 172038 0x80 .leaf .leaf))
            (.node 175616 0x100000000000100010000100100010101104101114915977e
              (.node 175104 0xa2 .leaf .leaf)
              (.node 175617 0x1 .leaf .leaf)))
          (.node 179712 0x1000100000001000101000101101145b6
            (.node 178176 0x8000828a2
              (.node 176640 0x10000000100010116 .leaf .leaf)
              (.node 179200 0x800020a .leaf .leaf))
            (.node 180224 0x820000820000800000820000820820020820820820820882828a2aa
              (.node 179713 0x1 .leaf .leaf)
              (.node 180225 0x820000000000000000000000820000000 .leaf .leaf)))))))
  (.node 198145 0x10001011011010001000000010001011011010001
    (.node 195073 0x10001011011010001000000010001011011010001
      (.node 188928 0x1000100000001000101000101101145b6
        (.node 184326 0x20080000000000000000000000000000000000000000000000
          (.node 184322 0x220800800000000000200a00008000000000
            (.node 184320 0x800000200a00208800020000a00808800220a20a00228808228a20a08a2882
              (.node 182784 0x100000000000000010000010100110516
                (.node 181761 0x1 .leaf .leaf)
                .leaf)
              (.node 184321 0x2008000000000000002008000200008000000000000002008080002208008002 .leaf .leaf))
            (.node 184324 0x80000000000000000000000000002008000000000000000000000000000000
              (.node 184323 0x20080000000000000000000000000000000020080000000000000000000000 .leaf .leaf)
              (.node 184325 0x200a00 .leaf .leaf)))
          (.node 186881 0x1
            (.node 186368 0x800820a
              (.node 184329 0x20
                (.node 184328 0x800000000000000000000000000000000000000000000000000000000000000 .leaf .leaf)
                .leaf)
              (.node 186880 0x100000000000100010001100100100101014104111925135e .leaf .leaf))
            (.node 188416 0x8200008200008200008200008208208208208008208208a2828aaaa
              (.node 187392 0x8200828a2 .leaf .leaf)
              (.node 188417 0x820000000000000000000000820000000 .leaf .leaf))))
        (.node 193537 0x200080000000008002000000000000000008000008002000080000208082
          (.node 192000 0x10000000100010116
            (.node 189952 0x100000000000100000000100100000100104100104905935e
              (.node 189440 0x820020a
                (.node 188929 0x1 .leaf .leaf)
                .leaf)
              (.node 190464 0x8200828a2 .leaf .leaf))
            (.node 192513 0x820000000000000000000000820000000
              (.node 192512 0x8200008200008200008000008208208208208208208208a2828aaaa .leaf .leaf)
              (.node 193536 0x800020808200028800020808a00a08020828a28028828a20a08a20a28a2822 .leaf .leaf)))
          (.node 193542 0x80020000000000000000000000000000000000000000000000
            (.node 193539 0x80020000000000000000000000080020000000000000000000000
              (.node 193538 0x800200000000000000000000000800200000 .leaf .leaf)
              (.node 193541 0x800200 .leaf .leaf))
            (.node 194561 0x820000000000000000000000800000000
              (.node 194560 0x8200000200000000008200008208008208200208008008228202a8a .leaf .leaf)
              (.node 195072 0x100010110110110110110110110110110110110110110110114114d34596db6 .leaf .leaf)))))
      (.node 196623 0x2000000000000000000000000000000820000000000000000000000000000000
        (.node 196615 0x2000000000000008200000000000000000000000000000082000000000000008
          (.node 196611 0x2000000000000000000000000000000820000000000000082000000820000000
            (.node 196609 0x2000000000082008200000082000000000000008200000082008200000000008
              (.node 196608 0x20200008200828000008a00820020028a08820028828228a20a28a28a28a28a2
                (.node 195074 0x1 .leaf .leaf)
                .leaf)
              (.node 196610 0x8200000000000000820000008200000000008200820000008 .leaf .leaf))
            (.node 196613 0x8200000000000000820000000000000000000000000000008
              (.node 196612 0x2000000000000008200000000000000000000000000000082000000000000008 .leaf .leaf)
              (.node 196614 0x2000000000000000000000000000000820000000000000082000000000000000 .leaf .leaf)))
          (.node 196619 0x8200000000000000820000000000000000000000000000008
            (.node 196617 0x2000000000000000000000000000000820000000000000082000000000000000
              (.node 196616 0x8200000000000000820000000000000000000000000000008 .leaf .leaf)
              (.node 196618 0x2000000000000008200000000000000000000000000000082000000000000008 .leaf .leaf))
            (.node 196621 0x2000000000000008200000000000000000000000000000082000000000000008
              (.node 196620 0x2000000000000000000000000000000820000000000000082000000000000000 .leaf .leaf)
              (.node 196622 0x820000000000000000000000000000008 .leaf .leaf))))
        (.node 196632 0x2000000000000000000000000000000820000000000000082000000000000000
          (.node 196628 0x8
            (.node 196626 0x2000000000000000000000000000000820000000000000082000000000000000
              (.node 196625 0x8200000000000000820000000000000000000000000000008
                (.node 196624 0x2000000000000000000000000000000000000000000000000000000000000008 .leaf .leaf)
                .leaf)
              (.node 196627 0x2000000000000000000000000000000000000000000000000000000000000008 .leaf .leaf))
            (.node 196630 0x2000000000000000000000000000000000000000000000000000000000000008
              (.node 196629 0x2000000000000000000000000000000000000000000000000000000000000000 .leaf .leaf)
              (.node 196631 0x8200000000000000820000000000000000000000000000008 .leaf .leaf)))
          (.node 196640 0x8
            (.node 196634 0x8
              (.node 196633 0x2000000000000000000000000000000000000000000000000000000000000008 .leaf .leaf)
              (.node 196639 0x2000000000000000000000000000000000000000000000000000000000000000 .leaf .leaf))
            (.node 197121 0x1
              (.node 197120 0x100000000000100010000100100000101004100110905135e .leaf .leaf)
              (.node 198144 0x100010110110110110100110110110110110110110110110114114d34596db6 .leaf .leaf))))))
    (.node 225793 0x1
      (.node 212992 0x8200000200008200008200008008208208208208208200a28288aaa
        (.node 204289 0x1
          (.node 200704 0x820000800000820000020028820800aa0820aa20288a2a2aa8aaa2a
            (.node 198657 0x820000000000000000000000020000000
              (.node 198656 0x8200008200008200008200008208208208208208208208a2828aaaa
                (.node 198146 0x1 .leaf .leaf)
                .leaf)
              (.node 199680 0x20080882 .leaf .leaf))
            (.node 202752 0x8200820a2
              (.node 200705 0x820000000000000000000000820000000 .leaf .leaf)
              (.node 204288 0x100000000000100010000010100110116 .leaf .leaf)))
          (.node 207872 0x800820a
            (.node 205824 0x8200828a2
              (.node 204801 0x820000000000000000000000800000000
                (.node 204800 0x8200000200008000008200008208008208200208208008228282a8a .leaf .leaf)
                .leaf)
              (.node 207360 0x100000000000000010100000110014196 .leaf .leaf))
            (.node 209920 0x20a
              (.node 208896 0x8200828a2 .leaf .leaf)
              (.node 211968 0xa2 .leaf .leaf))))
        (.node 220160 0x208
          (.node 216577 0x1
            (.node 215041 0x2000
              (.node 215040 0x8000800200000028000020008800800000a20008028828200a00a08a2802
                (.node 212993 0x820000000000000000000000820000000 .leaf .leaf)
                .leaf)
              (.node 216576 0x100010000000100010100010110114516 .leaf .leaf))
            (.node 218112 0x2
              (.node 217088 0x820820a .leaf .leaf)
              (.node 218624 0x10000000100000101000101110115155e .leaf .leaf)))
          (.node 222720 0x10000000100010116
            (.node 221185 0x80000000000002008000000080088
              (.node 221184 0x28200808200a28a00028a08028828220a08a00a28a00228a28a28a28a28a28a2 .leaf .leaf)
              (.node 222208 0x800820a .leaf .leaf))
            (.node 225280 0x820020a
              (.node 224256 0x2 .leaf .leaf)
              (.node 225792 0x100000000000100010000010100110536 .leaf .leaf)))))
      (.node 236544 0x2
        (.node 229383 0x200080000000000000000000000000000000000000000000000000000000000
          (.node 229379 0x200080000000000000000000000000000000000000000000000000000200080
            (.node 229377 0x200080000000000000000000020008002000800002000800220088002200880
              (.node 229376 0x20008000020008002200880022008828220088282220aaa22a8aaa2aa8aaa2a
                (.node 227328 0x8200828a2 .leaf .leaf)
                .leaf)
              (.node 229378 0x200080000000000000000000020008002000800002000800200080000200080 .leaf .leaf))
            (.node 229381 0x200080000000000000000000000000000000000000000000000000000000000
              (.node 229380 0x20008002000800000000000000000000200080 .leaf .leaf)
              (.node 229382 0x200080 .leaf .leaf)))
          (.node 232961 0x1
            (.node 230400 0x82
              (.node 229384 0x200080 .leaf .leaf)
              (.node 232960 0x100000000000100010000000100000101000100110105115e .leaf .leaf))
            (.node 235008 0x100000000000000010100010110114516
              (.node 233472 0x8200028a2 .leaf .leaf)
              (.node 235520 0x820020a .leaf .leaf))))
        (.node 244224 0x10116
          (.node 240640 0x820020a
            (.node 239616 0x8200808a2
              (.node 238080 0x10000000100010116
                (.node 237568 0x82082aa .leaf .leaf)
                .leaf)
              (.node 240128 0x10000000100000101000101110115155e .leaf .leaf))
            (.node 243201 0x1
              (.node 243200 0x100000000000100010001100100100101014104111925135e .leaf .leaf)
              (.node 243712 0x800820a .leaf .leaf)))
          (.node 245763 0x20080000000000000000000020
            (.node 245761 0x200800000000a008000200002008000000202008008080
              (.node 245760 0x8020200000808a00820228000a08a20828228a20a08a28828228a20a08a2882 .leaf .leaf)
              (.node 245762 0x800000000000000000000200800000000000000000000200800000000000000 .leaf .leaf))
            (.node 245765 0x800000000000000000000000000000000000000000000200800000000000000
              (.node 245764 0x2008000000000000000000000000000000 .leaf .leaf)
              (.node 245766 0x20080000000000000000000000000000000000000000000020 .leaf .leaf))))))))

private def M5RL : MTree := .node 122880 0x200200808a00800228800a08a20828228a20a08a28828228a20a08a2882 M5RLL M5RLR

private def M5RRL : MTree :=
  (.node 353280 0x2
  (.node 299521 0x1
    (.node 264192 0xa2
      (.node 258049 0x200008002000002000080008002000008002000008202008000
        (.node 250880 0x800020a
          (.node 248320 0x100000000000100010001100100100101014104111925135e
            (.node 245772 0x20
              (.node 245771 0x800000000000000000000000000000000000000000000000000000000000000
                (.node 245769 0x20 .leaf .leaf)
                .leaf)
              (.node 247296 0x10000000100010116 .leaf .leaf))
            (.node 248832 0x28000028000a28a28a28a28a2
              (.node 248321 0x1 .leaf .leaf)
              (.node 249856 0x2aa .leaf .leaf)))
          (.node 254464 0x100000000000100010000100100010101104101114915935e
            (.node 253441 0x1
              (.node 253440 0x100010000000000010100000110010116
                (.node 251904 0x8200828a2 .leaf .leaf)
                .leaf)
              (.node 253952 0x82082aa .leaf .leaf))
            (.node 256000 0x820020a
              (.node 254465 0x1 .leaf .leaf)
              (.node 258048 0x200808220800a00200000a00208820800a28200828220a08a20a28a2822 .leaf .leaf))))
        (.node 260096 0x2aa
          (.node 258054 0x80000000000080020000000000000000000000000000000000000000000000
            (.node 258052 0x8002000000000000000000000000000000
              (.node 258051 0x20000800080020000000000000002000080
                (.node 258050 0x800200000000000000800200000000000000800200008000000000 .leaf .leaf)
                .leaf)
              (.node 258053 0x800200 .leaf .leaf))
            (.node 258056 0x200000000000000000000000000000000000000000000000000000000000000
              (.node 258055 0x200 .leaf .leaf)
              (.node 258057 0x80 .leaf .leaf)))
          (.node 262144 0x820000820000820000820028820820aa0820aaaa28aaaaaaaaaaaaa
            (.node 261632 0x100000000000100010000100100010101104101114915935e
              (.node 261120 0x2 .leaf .leaf)
              (.node 261633 0x1 .leaf .leaf))
            (.node 262656 0x100010000000100010100010110110116
              (.node 262145 0x820000000000000000000000820000000 .leaf .leaf)
              (.node 262657 0x1 .leaf .leaf)))))
      (.node 288768 0x2
        (.node 276480 0x20000000000000800000200000020020008200800808820208220200a2882
          (.node 270336 0x8200820a2
            (.node 267264 0x2
              (.node 266240 0x820028a
                (.node 265216 0x800820a .leaf .leaf)
                .leaf)
              (.node 268800 0x10000000100010116 .leaf .leaf))
            (.node 272384 0x800820a
              (.node 271360 0x208 .leaf .leaf)
              (.node 274432 0x2aa .leaf .leaf)))
          (.node 282624 0x8200828a2
            (.node 281088 0x100000000000000010100010110114516
              (.node 279552 0x2
                (.node 278528 0x82082aa .leaf .leaf)
                .leaf)
              (.node 281600 0x208 .leaf .leaf))
            (.node 285696 0x2
              (.node 284160 0x10000000100010116 .leaf .leaf)
              (.node 286720 0x800020a .leaf .leaf))))
        (.node 294915 0x80002000000000000000000800020000800020000002000000000000000000
          (.node 293888 0x20a
            (.node 290816 0x820820a
              (.node 290305 0x1
                (.node 290304 0x100000000000100010000010100110536 .leaf .leaf)
                .leaf)
              (.node 291840 0x2 .leaf .leaf))
            (.node 294913 0x80002008000280008000200000000202000200080002008080002008000200
              (.node 294912 0x8a00220008208200800820008828220828000228800228a28a28a28a28a28a2 .leaf .leaf)
              (.node 294914 0xa00020000800020000000000000008008000200 .leaf .leaf)))
          (.node 296960 0x20a
            (.node 294919 0x80002000000000000000000000000000000000000000000000000000000000
              (.node 294916 0x200000000000000000000000000000000000000000008000200 .leaf .leaf)
              (.node 294920 0x8000200 .leaf .leaf))
            (.node 299008 0x820820a
              (.node 297984 0x2 .leaf .leaf)
              (.node 299520 0x100010000000000010100000110014116 .leaf .leaf))))))
    (.node 327696 0x20
      (.node 325121 0x1
        (.node 312320 0x2
          (.node 308224 0x208
            (.node 304128 0x2
              (.node 303104 0x82082aa
                (.node 301056 0x220a2822 .leaf .leaf)
                .leaf)
              (.node 307200 0x20082882 .leaf .leaf))
            (.node 311296 0x82082aa
              (.node 308736 0x100000000000000010100010110114516 .leaf .leaf)
              (.node 311808 0x10000000100010116 .leaf .leaf)))
          (.node 317952 0x10000000100010116
            (.node 315392 0x800820a
              (.node 314880 0x10000000100010116
                (.node 313344 0x2 .leaf .leaf)
                .leaf)
              (.node 317440 0x20a .leaf .leaf))
            (.node 322560 0x2
              (.node 319488 0xa2 .leaf .leaf)
              (.node 325120 0x1000000000001000100010001000001010101001111011156 .leaf .leaf))))
        (.node 327685 0x800000000000000000000000000000000000000000000000000000000000000
          (.node 327681 0x800000000000020080000000000002008000000000000000000000000000020
            (.node 327169 0x1
              (.node 327168 0x100010000000100010100010110110116
                (.node 325632 0x2 .leaf .leaf)
                .leaf)
              (.node 327680 0x800000000000020080000000000002288000022080002a08a0282a2a8aa2a8a .leaf .leaf))
            (.node 327683 0x800000000000000000000000000002008000000000000000000000000000020
              (.node 327682 0x800000000000000000000000000000000000000000000200800000000000020 .leaf .leaf)
              (.node 327684 0x2008000000000000000000000000000020 .leaf .leaf)))
          (.node 327689 0x20
            (.node 327687 0x800000000000000000000000000000000000000000000000000000000000020
              (.node 327686 0x800000000000000000000000000000000000000000000000000000000000020 .leaf .leaf)
              (.node 327688 0x800000000000000000000000000000000000000000000000000000000000020 .leaf .leaf))
            (.node 327692 0x20
              (.node 327691 0x800000000000000000000000000000000000000000000000000000000000000 .leaf .leaf)
              (.node 327695 0x800000000000000000000000000000000000000000000000000000000000000 .leaf .leaf)))))
      (.node 344065 0x800200000020800200000800800200020000000000a000008002280080
        (.node 336385 0x1
          (.node 332800 0x2
            (.node 330241 0x1
              (.node 330240 0x100010000000000010100000110010116
                (.node 329728 0x800820a .leaf .leaf)
                .leaf)
              (.node 331776 0x800000028000028200a28a28a28a28a2 .leaf .leaf))
            (.node 335872 0x82082aa
              (.node 333312 0x10000000100010116 .leaf .leaf)
              (.node 336384 0x100010000000100010100010110110116 .leaf .leaf)))
          (.node 340481 0x1
            (.node 337920 0x2
              (.node 336896 0x800820a .leaf .leaf)
              (.node 340480 0x100000000000100010000100100000101004100110905135e .leaf .leaf))
            (.node 343040 0x2
              (.node 340992 0x2 .leaf .leaf)
              (.node 344064 0x20800a00200820828208220820a00208a20828828228828a20a08a20a28a2822 .leaf .leaf))))
        (.node 344076 0x80
          (.node 344070 0x80020000000000000000000000000000000000000000000080
            (.node 344068 0x8002000000000000000000000000000000
              (.node 344067 0x80020000000000000000000080020000000000000000000080
                (.node 344066 0x200000000000000000000000000000000000000000000800200000000000000 .leaf .leaf)
                .leaf)
              (.node 344069 0x200000000000000000000000000000000000000000000000000000000000000 .leaf .leaf))
            (.node 344073 0x80
              (.node 344072 0x200000000000000000000000000000000000000000000000000000000000000 .leaf .leaf)
              (.node 344075 0x200000000000000000000000000000000000000000000000000000000000000 .leaf .leaf)))
          (.node 348160 0x20a
            (.node 347648 0x100000000000100010000100100010101104101114915935e
              (.node 345600 0x10000000100010116 .leaf .leaf)
              (.node 347649 0x1 .leaf .leaf))
            (.node 351232 0x800822a
              (.node 350208 0x2 .leaf .leaf)
              (.node 352256 0x820820a .leaf .leaf)))))))
  (.node 456192 0x10000000100010116
    (.node 405504 0x2
      (.node 379904 0x208
        (.node 368640 0x200a2882
          (.node 360448 0x82082aa
            (.node 358400 0x800020a
              (.node 356352 0x2
                (.node 354816 0x10000000100010116 .leaf .leaf)
                .leaf)
              (.node 359424 0x2 .leaf .leaf))
            (.node 363520 0x208
              (.node 360960 0x10000000100010114 .leaf .leaf)
              (.node 365568 0x2 .leaf .leaf)))
          (.node 376320 0x10000000100010116
            (.node 373760 0x208
              (.node 373248 0x1000000000000000101000101101145b6
                (.node 372736 0x800820a .leaf .leaf)
                .leaf)
              (.node 374784 0x2 .leaf .leaf))
            (.node 377856 0x2
              (.node 376832 0x82082aa .leaf .leaf)
              (.node 378880 0x20a .leaf .leaf))))
        (.node 393216 0x200000000008000000800000020020800000028800228a20a28a28a28a28a2
          (.node 387073 0x2000000000000
            (.node 385024 0x820820a
              (.node 384000 0x2
                (.node 380928 0x2 .leaf .leaf)
                .leaf)
              (.node 387072 0x8000000000000220000000000008a00000020008028000800a00200a20a2822 .leaf .leaf))
            (.node 390144 0x2
              (.node 389120 0x820020a .leaf .leaf)
              (.node 391680 0x100010114 .leaf .leaf)))
          (.node 397824 0x10000000100010116
            (.node 396288 0x2
              (.node 394240 0x208 .leaf .leaf)
              (.node 397312 0x820820a .leaf .leaf))
            (.node 400896 0x10000000100010116
              (.node 399360 0x2 .leaf .leaf)
              (.node 401408 0x800822a .leaf .leaf)))))
      (.node 436224 0x2
        (.node 422400 0x10000000100010110
          (.node 415744 0x20a
            (.node 411648 0x2
              (.node 409600 0x820028a
                (.node 408576 0x2 .leaf .leaf)
                .leaf)
              (.node 414720 0x82 .leaf .leaf))
            (.node 419328 0x10000000100010116
              (.node 417792 0x2 .leaf .leaf)
              (.node 419840 0xa .leaf .leaf)))
          (.node 430080 0x8000000200000020000000000800800000220000008028000a0020082802
            (.node 425984 0x820820a
              (.node 423936 0x2 .leaf .leaf)
              (.node 428544 0x10000000100010116 .leaf .leaf))
            (.node 433152 0x2
              (.node 430081 0x8000000200000000000000000000002000000000080000000000 .leaf .leaf)
              (.node 434176 0x820820a .leaf .leaf))))
        (.node 446976 0x100010000000100010100010110110116
          (.node 440832 0x10000000100010116
            (.node 437761 0x1
              (.node 437760 0x100010000000000010100000110010116
                (.node 437248 0x2 .leaf .leaf)
                .leaf)
              (.node 440320 0x8 .leaf .leaf))
            (.node 442369 0x8000000000000200000000000008000080000000200002008000008080288
              (.node 442368 0x20800028200a20800008a08028820200a28a00a28800028a28a28a28a28a28a2 .leaf .leaf)
              (.node 444416 0x20a .leaf .leaf)))
          (.node 451584 0x22
            (.node 448512 0x2
              (.node 446977 0x1 .leaf .leaf)
              (.node 450560 0x820020a .leaf .leaf))
            (.node 455168 0x1000000000001000100000001000101010001011101111156
              (.node 454656 0x2 .leaf .leaf)
              (.node 455169 0x1 .leaf .leaf))))))
    (.node 496640 0x208
      (.node 465920 0x2
        (.node 458760 0x200000000000000000000000000000000000000000000000000000000000080
          (.node 458756 0x200000000000000000000000000008002000000000000000000000000000080
            (.node 458754 0x200000000000000000000000000008002000000000000800200000000000080
              (.node 458753 0x200000000000000000000000000008002000000000000800200000000000080
                (.node 458752 0x20000000000008002000000000000828200008282000282028082a2aa8aaa2a .leaf .leaf)
                .leaf)
              (.node 458755 0x200000000000000000000000000000000000000000000000000000000000080 .leaf .leaf))
            (.node 458758 0x80
              (.node 458757 0x200000000000000000000000000000000000000000000000000000000000080 .leaf .leaf)
              (.node 458759 0x200000000000000000000000000000000000000000000000000000000000000 .leaf .leaf)))
          (.node 458768 0x80
            (.node 458764 0x80
              (.node 458763 0x200000000000000000000000000000000000000000000000000000000000000
                (.node 458761 0x80 .leaf .leaf)
                .leaf)
              (.node 458767 0x200000000000000000000000000000000000000000000000000000000000000 .leaf .leaf))
            (.node 462336 0x100000000000100010000010100110116
              (.node 460800 0x2 .leaf .leaf)
              (.node 462337 0x1 .leaf .leaf))))
        (.node 481280 0x208
          (.node 473088 0x2
            (.node 470016 0x2
              (.node 468480 0x100010114
                (.node 466944 0x2 .leaf .leaf)
                .leaf)
              (.node 471040 0x20a .leaf .leaf))
            (.node 479232 0x2
              (.node 475136 0x820820a .leaf .leaf)
              (.node 480256 0x2 .leaf .leaf)))
          (.node 491520 0x20000000800000000200000008000000220000008a00000028000200a2882
            (.node 486400 0x208
              (.node 483840 0x10000000100010116 .leaf .leaf)
              (.node 487424 0x20a .leaf .leaf))
            (.node 491522 0x200000008000
              (.node 491521 0x2000000080000000000000000000000000000000000000000200000008000 .leaf .leaf)
              (.node 494592 0x2 .leaf .leaf)))))
      (.node 526848 0x10000000100010116
        (.node 511488 0x10000000100010116
          (.node 503808 0x2
            (.node 499712 0xa
              (.node 499200 0x10000000100010114
                (.node 497664 0x8220a28a2 .leaf .leaf)
                .leaf)
              (.node 501760 0x20a .leaf .leaf))
            (.node 507904 0x820820a
              (.node 505344 0x10000000100010114 .leaf .leaf)
              (.node 508928 0x208 .leaf .leaf)))
          (.node 520192 0xa
            (.node 514560 0x100010114
              (.node 512000 0x20a .leaf .leaf)
              (.node 516096 0x220a2822 .leaf .leaf))
            (.node 524288 0x2800000028002028aa28aa2aaaaaaaaaa
              (.node 523264 0x208 .leaf .leaf)
              (.node 525312 0x2 .leaf .leaf))))
        (.node 544768 0x20a
          (.node 537600 0x2
            (.node 532480 0x20a
              (.node 530432 0x20a
                (.node 528384 0x2 .leaf .leaf)
                .leaf)
              (.node 534528 0x2 .leaf .leaf))
            (.node 540672 0x2
              (.node 539136 0x10000000100010116 .leaf .leaf)
              (.node 542720 0x8 .leaf .leaf)))
          (.node 552960 0x80000000000002000000800000000080020800020082882
            (.node 548352 0x100010114
              (.node 545280 0x10000000100010110 .leaf .leaf)
              (.node 548864 0xa .leaf .leaf))
            (.node 557056 0x820820a
              (.node 552961 0x80000000000002000000000 .leaf .leaf)
              (.node 559104 0x2 .leaf .leaf))))))))

private def M5RRR : MTree :=
  (.node 983043 0x2000000000000000000000000000000000000000000000000000000000000
  (.node 716800 0x20a
    (.node 612864 0x10000000100010110
      (.node 589828 0x80000000000000000000000000000000000000000000000000000000000200
        (.node 581632 0x820820a
          (.node 571392 0x2
            (.node 565248 0x2
              (.node 563200 0x8
                (.node 562176 0x2 .leaf .leaf)
                .leaf)
              (.node 566784 0x10000000100010116 .leaf .leaf))
            (.node 577536 0x2
              (.node 573440 0x800020a .leaf .leaf)
              (.node 580608 0x22 .leaf .leaf)))
          (.node 589824 0x800000000000000000000000000200808000028000028200a28a28a28a28a2
            (.node 585217 0x1
              (.node 585216 0x100010000000100010100010110110116
                (.node 583680 0x2 .leaf .leaf)
                .leaf)
              (.node 587776 0xa .leaf .leaf))
            (.node 589826 0x20000800000000000000000000000000200
              (.node 589825 0x80000000000200008000000000000000000000000002000080000000000200 .leaf .leaf)
              (.node 589827 0x80000000000000000000000000020000800000000000000000000000000000 .leaf .leaf))))
        (.node 594432 0x100010000000100010100010110110116
          (.node 589839 0x80000000000000000000000000000000000000000000000000000000000000
            (.node 589831 0x80000000000000000000000000000000000000000000000000000000000200
              (.node 589830 0x80000000000000000000000000000000000000000000000000000000000000
                (.node 589829 0x200 .leaf .leaf)
                .leaf)
              (.node 589832 0x200 .leaf .leaf))
            (.node 591360 0x10000000100010110
              (.node 589840 0x200 .leaf .leaf)
              (.node 593920 0x8 .leaf .leaf)))
          (.node 599040 0x2
            (.node 595968 0x2
              (.node 594433 0x1 .leaf .leaf)
              (.node 598016 0x820820a .leaf .leaf))
            (.node 606208 0x820820a
              (.node 602112 0x20082822 .leaf .leaf)
              (.node 608256 0x2 .leaf .leaf)))))
      (.node 671744 0x20a
        (.node 635904 0x2
          (.node 622592 0x820820a
            (.node 617472 0x2
              (.node 616448 0x8
                (.node 614400 0x2 .leaf .leaf)
                .leaf)
              (.node 622080 0x100010116 .leaf .leaf))
            (.node 630784 0x20a
              (.node 626688 0x2 .leaf .leaf)
              (.node 634880 0x8 .leaf .leaf)))
          (.node 655360 0x820028a
            (.node 645120 0x2
              (.node 638976 0x2 .leaf .leaf)
              (.node 649728 0x10000000100010114 .leaf .leaf))
            (.node 659456 0x20a
              (.node 655872 0x100010114 .leaf .leaf)
              (.node 663552 0x8220a28a2 .leaf .leaf))))
        (.node 695296 0x208
          (.node 688128 0x800000000028000000000200000800008008020000200200800a20a2822
            (.node 680960 0x208
              (.node 677376 0x10000000100010116
                (.node 673792 0x208 .leaf .leaf)
                .leaf)
              (.node 681984 0x2 .leaf .leaf))
            (.node 688130 0x8000000000200000
              (.node 688129 0x80000000002000000000000000000000000000000008000000000200000 .leaf .leaf)
              (.node 691200 0x2 .leaf .leaf)))
          (.node 702464 0x20a
            (.node 698880 0x10000000100010114
              (.node 696320 0x8 .leaf .leaf)
              (.node 700416 0x2 .leaf .leaf))
            (.node 705024 0x100010114
              (.node 704512 0x208 .leaf .leaf)
              (.node 712704 0x2 .leaf .leaf))))))
    (.node 823296 0x2
      (.node 761856 0x2
        (.node 746496 0xa2
          (.node 729600 0x10000000100010110
            (.node 720896 0x820820a
              (.node 720384 0x100010114
                (.node 718848 0x2 .leaf .leaf)
                .leaf)
              (.node 727040 0x8 .leaf .leaf))
            (.node 744960 0x10000000100010110
              (.node 737280 0x20082882 .leaf .leaf)
              (.node 745472 0x208 .leaf .leaf)))
          (.node 755712 0x2
            (.node 752640 0x2
              (.node 749568 0x2
                (.node 747520 0x8 .leaf .leaf)
                .leaf)
              (.node 753664 0x820820a .leaf .leaf))
            (.node 759808 0x8
              (.node 757760 0x8 .leaf .leaf)
              (.node 760320 0x10000000100010110 .leaf .leaf))))
        (.node 787968 0x10000000100010110
          (.node 778240 0x820020a
            (.node 774144 0x800000000000020000000000000080000000000002800000080000020082822
              (.node 770048 0x820820a
                (.node 763392 0x10000000100010110 .leaf .leaf)
                .leaf)
              (.node 774145 0x8000000000000200000000000000000000000000000000000000000 .leaf .leaf))
            (.node 784896 0x10000000100010110
              (.node 780288 0x2 .leaf .leaf)
              (.node 786432 0x800000028000028200a28a28a28a28a2 .leaf .leaf)))
          (.node 798720 0x2
            (.node 792576 0x2
              (.node 788480 0x8 .leaf .leaf)
              (.node 794624 0x820820a .leaf .leaf))
            (.node 811008 0x2
              (.node 802816 0x800822a .leaf .leaf)
              (.node 819200 0x820020a .leaf .leaf)))))
      (.node 909312 0x2
        (.node 870912 0x10000000100010116
          (.node 847872 0x2
            (.node 835584 0x2
              (.node 831488 0x8
                (.node 829440 0x2 .leaf .leaf)
                .leaf)
              (.node 843264 0x100010114 .leaf .leaf))
            (.node 860160 0x2
              (.node 851968 0x820820a .leaf .leaf)
              (.node 868352 0x208 .leaf .leaf)))
          (.node 888832 0x8
            (.node 884737 0x2000000000000080000000000000000000000200000000000008000000
              (.node 884736 0x20000200000000800008020000000200200800000008028028220a28a2 .leaf .leaf)
              (.node 884738 0x200000000000008000000 .leaf .leaf))
            (.node 901120 0x208
              (.node 898560 0x10000000100010114 .leaf .leaf)
              (.node 903168 0x2 .leaf .leaf))))
        (.node 967680 0x2
          (.node 942080 0x8
            (.node 926208 0x100010114
              (.node 921600 0x2
                (.node 917504 0x22a .leaf .leaf)
                .leaf)
              (.node 933888 0x2 .leaf .leaf))
            (.node 958464 0x2
              (.node 950272 0x20a .leaf .leaf)
              (.node 962560 0x8 .leaf .leaf)))
          (.node 981504 0x10000000100010110
            (.node 974848 0x8
              (.node 972800 0x8 .leaf .leaf)
              (.node 975360 0x10000000100010110 .leaf .leaf))
            (.node 983041 0x2000000000000000000000000000000000000000000000000000000008000
              (.node 983040 0x2000000000000000000000000800000020000000080000002000020082882 .leaf .leaf)
              (.node 983042 0x8000 .leaf .leaf)))))))
  (.node 1556480 0x208
    (.node 1212416 0x20a
      (.node 1053696 0x2
        (.node 1015808 0x20a
          (.node 999424 0x2
            (.node 993280 0x8
              (.node 990720 0x10000000100010110
                (.node 983044 0x8000 .leaf .leaf)
                .leaf)
              (.node 995328 0x8200828a2 .leaf .leaf))
            (.node 1007616 0x2
              (.node 1003520 0xa .leaf .leaf)
              (.node 1009152 0x10000000100010110 .leaf .leaf)))
          (.node 1040384 0x2
            (.node 1024000 0x8
              (.node 1021440 0x10000000100010110
                (.node 1017856 0x8 .leaf .leaf)
                .leaf)
              (.node 1032192 0x20082822 .leaf .leaf))
            (.node 1046528 0x8
              (.node 1042944 0x10000000100010110 .leaf .leaf)
              (.node 1048576 0x28000000280000282828282aaaaaaaaaa .leaf .leaf))))
        (.node 1119744 0x100010116
          (.node 1089536 0x8
            (.node 1064960 0xa
              (.node 1060864 0x8
                (.node 1056768 0x2 .leaf .leaf)
                .leaf)
              (.node 1081344 0x2 .leaf .leaf))
            (.node 1105920 0x2
              (.node 1097728 0x2 .leaf .leaf)
              (.node 1114112 0x20a .leaf .leaf)))
          (.node 1163264 0x208
            (.node 1146880 0x20a
              (.node 1130496 0x2 .leaf .leaf)
              (.node 1161216 0x2 .leaf .leaf))
            (.node 1196032 0x208
              (.node 1179648 0x8220a28a2 .leaf .leaf)
              (.node 1204224 0x2 .leaf .leaf)))))
      (.node 1376256 0x80000000000000000000020000000000800002000000000080020082822
        (.node 1318912 0x8
          (.node 1277952 0x2
            (.node 1245184 0x20a
              (.node 1244160 0x2
                (.node 1228800 0x2 .leaf .leaf)
                .leaf)
              (.node 1261568 0x8 .leaf .leaf))
            (.node 1310720 0x28a
              (.node 1290240 0x2 .leaf .leaf)
              (.node 1313280 0x10000000100010110 .leaf .leaf)))
          (.node 1347584 0x8
            (.node 1340928 0x10000000100010110
              (.node 1327104 0x8200828a2 .leaf .leaf)
              (.node 1343488 0xa .leaf .leaf))
            (.node 1361920 0x8
              (.node 1354752 0x2 .leaf .leaf)
              (.node 1365504 0x10000000100010110 .leaf .leaf))))
        (.node 1433600 0x8
          (.node 1387008 0x10000000100010110
            (.node 1376259 0x80000000000000000000000000000000000000000000000000000000000
              (.node 1376258 0x200000
                (.node 1376257 0x80000000000000000000000000000000000000000000000000000200000 .leaf .leaf)
                .leaf)
              (.node 1376260 0x200000 .leaf .leaf))
            (.node 1404928 0xa
              (.node 1390592 0x8 .leaf .leaf)
              (.node 1409024 0x8 .leaf .leaf)))
          (.node 1492992 0x2
            (.node 1474560 0x2
              (.node 1441792 0x20a .leaf .leaf)
              (.node 1490944 0x8 .leaf .leaf))
            (.node 1540096 0x208
              (.node 1507328 0x20a .leaf .leaf)
              (.node 1548288 0x2 .leaf .leaf))))))
    (.node 2424832 0x8
      (.node 1806336 0x2
        (.node 1741824 0x2
          (.node 1658880 0x2
            (.node 1605632 0x20a
              (.node 1589248 0x208
                (.node 1572864 0x8220a28a2 .leaf .leaf)
                .leaf)
              (.node 1638400 0x20a .leaf .leaf))
            (.node 1720320 0x2
              (.node 1703936 0x208 .leaf .leaf)
              (.node 1736704 0x8 .leaf .leaf)))
          (.node 1769475 0x2000000000000000000000000000000000000000000000000000000000
            (.node 1769473 0x2000000000000000000000000000000000000000000000000008000000
              (.node 1769472 0x20000000000000000008000000000000200800000000000028200828a2
                (.node 1755648 0x10000000100010110 .leaf .leaf)
                .leaf)
              (.node 1769474 0x8000000 .leaf .leaf))
            (.node 1783296 0x10000000100010110
              (.node 1769476 0x8000000 .leaf .leaf)
              (.node 1802240 0x8 .leaf .leaf))))
        (.node 2228224 0x8
          (.node 2031616 0x8
            (.node 1966080 0x2
              (.node 1900544 0x8
                (.node 1835008 0x22a .leaf .leaf)
                .leaf)
              (.node 1990656 0x2 .leaf .leaf))
            (.node 2097152 0x2aa
              (.node 2064384 0x2 .leaf .leaf)
              (.node 2211840 0x2 .leaf .leaf)))
          (.node 2326528 0x8
            (.node 2293760 0xa
              (.node 2239488 0x2 .leaf .leaf)
              (.node 2322432 0x2 .leaf .leaf))
            (.node 2392064 0x8
              (.node 2359296 0x8200828a2 .leaf .leaf)
              (.node 2408448 0x2 .leaf .leaf)))))
      (.node 3538944 0x2
        (.node 3080192 0x8
          (.node 2883584 0x8
            (.node 2654208 0x2
              (.node 2621440 0xa
                (.node 2490368 0x8 .leaf .leaf)
                .leaf)
              (.node 2752512 0x2 .leaf .leaf))
            (.node 2985984 0x2
              (.node 2949120 0x2 .leaf .leaf)
              (.node 3014656 0x8 .leaf .leaf)))
          (.node 3178496 0x8
            (.node 3112960 0x8
              (.node 3096576 0x2 .leaf .leaf)
              (.node 3145728 0x8200828a2 .leaf .leaf))
            (.node 3276800 0x8
              (.node 3211264 0xa .leaf .leaf)
              (.node 3407872 0x8 .leaf .leaf))))
        (.node 5505024 0x2
          (.node 4194304 0x2aa
            (.node 3981312 0x2
              (.node 3932160 0x2
                (.node 3670016 0xa .leaf .leaf)
                .leaf)
              (.node 4128768 0x2 .leaf .leaf))
            (.node 5242880 0x2
              (.node 4718592 0x2 .leaf .leaf)
              (.node 5308416 0x2 .leaf .leaf)))
          (.node 8388608 0xa
            (.node 7077888 0x2
              (.node 6291456 0x2 .leaf .leaf)
              (.node 7340032 0x2 .leaf .leaf))
            (.node 12582912 0x2
              (.node 9437184 0x2 .leaf .leaf)
              (.node 16777216 0x2 .leaf .leaf))))))))

private def M5RR : MTree := .node 560640 0x10000000100010110 M5RRL M5RRR

private def M5R : MTree := .node 245768 0x800000000000000000000000000000000000000000000000000000000000000 M5RL M5RR

private def M5 : MTree := .node 62976 0x100010110110110110110010110110110110116d10116d145b6d96db6db6db6 M5L M5R

-- Kernel-checked verification steps
private theorem hS0 : S 0 ⊆ (P0.toList.map toRatP).toFinset := by
  intro r hr
  simp only [S, Finset.mem_singleton] at hr
  subst hr
  simp [P0, PTree.toList, toRatP]

private theorem hPos0 : P0.allPos = true := by decide +kernel
private theorem hPos1 : P1.allPos = true := by decide +kernel
private theorem hPos2 : P2.allPos = true := by decide +kernel
private theorem hPos3 : P3.allPos = true := by decide +kernel
private theorem hPos4 : P4.allPos = true := by decide +kernel

private theorem hChk01 : checkPairsP P1 P0.toList = true := by decide +kernel
private theorem hChk12 : checkPairsP P2 P1.toList = true := by decide +kernel
private theorem hChk23 : checkPairsP P3 P2.toList = true := by decide +kernel
private theorem hChk34 : checkPairsP P4 P3.toList = true := by decide +kernel

private theorem hS4 : S 4 ⊆ (T4.map toRatP).toFinset := by
  have h1 := step_subset_ptree 0 P0 P1 hS0 hPos0 hChk01
  have h2 := step_subset_ptree 1 P1 P2 h1 hPos1 hChk12
  have h3 := step_subset_ptree 2 P2 P3 h2 hPos2 hChk23
  exact step_subset_ptree 3 P3 P4 h3 hPos3 hChk34

set_option maxHeartbeats 4000000 in
private theorem hPop5 : M5.popcount = 37761 := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hChk5_0 : checkRange M5 20 (T4.drop 0) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem hChk5_1 : checkRange M5 20 (T4.drop 20) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem hChk5_2 : checkRange M5 20 (T4.drop 40) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem hChk5_3 : checkRange M5 20 (T4.drop 60) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem hChk5_4 : checkRange M5 20 (T4.drop 80) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem hChk5_5 : checkRange M5 20 (T4.drop 100) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem hChk5_6 : checkRange M5 20 (T4.drop 120) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem hChk5_7 : checkRange M5 20 (T4.drop 140) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem hChk5_8 : checkRange M5 20 (T4.drop 160) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem hChk5_9 : checkRange M5 20 (T4.drop 180) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem hChk5_10 : checkRange M5 20 (T4.drop 200) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem hChk5_11 : checkRange M5 20 (T4.drop 220) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem hChk5_12 : checkRange M5 20 (T4.drop 240) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem hChk5_13 : checkRange M5 20 (T4.drop 260) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem hChk5_14 : checkPairs M5 (T4.drop 280) = true := by decide +kernel

private theorem hChk45 : checkPairs M5 T4 = true := by
  have h13 : checkPairs M5 (T4.drop 260) = true :=
    checkPairs_of_range M5 20 (T4.drop 260) hChk5_13 (by simpa using hChk5_14)
  have h12 : checkPairs M5 (T4.drop 240) = true :=
    checkPairs_of_range M5 20 (T4.drop 240) hChk5_12 (by simpa using h13)
  have h11 : checkPairs M5 (T4.drop 220) = true :=
    checkPairs_of_range M5 20 (T4.drop 220) hChk5_11 (by simpa using h12)
  have h10 : checkPairs M5 (T4.drop 200) = true :=
    checkPairs_of_range M5 20 (T4.drop 200) hChk5_10 (by simpa using h11)
  have h9 : checkPairs M5 (T4.drop 180) = true :=
    checkPairs_of_range M5 20 (T4.drop 180) hChk5_9 (by simpa using h10)
  have h8 : checkPairs M5 (T4.drop 160) = true :=
    checkPairs_of_range M5 20 (T4.drop 160) hChk5_8 (by simpa using h9)
  have h7 : checkPairs M5 (T4.drop 140) = true :=
    checkPairs_of_range M5 20 (T4.drop 140) hChk5_7 (by simpa using h8)
  have h6 : checkPairs M5 (T4.drop 120) = true :=
    checkPairs_of_range M5 20 (T4.drop 120) hChk5_6 (by simpa using h7)
  have h5 : checkPairs M5 (T4.drop 100) = true :=
    checkPairs_of_range M5 20 (T4.drop 100) hChk5_5 (by simpa using h6)
  have h4 : checkPairs M5 (T4.drop 80) = true :=
    checkPairs_of_range M5 20 (T4.drop 80) hChk5_4 (by simpa using h5)
  have h3 : checkPairs M5 (T4.drop 60) = true :=
    checkPairs_of_range M5 20 (T4.drop 60) hChk5_3 (by simpa using h4)
  have h2 : checkPairs M5 (T4.drop 40) = true :=
    checkPairs_of_range M5 20 (T4.drop 40) hChk5_2 (by simpa using h3)
  have h1 : checkPairs M5 (T4.drop 20) = true :=
    checkPairs_of_range M5 20 (T4.drop 20) hChk5_1 (by simpa using h2)
  exact checkPairs_of_range M5 20 T4 hChk5_0 h1

end OMA.P_oeis_a288760_R1_H1

theorem OMA.solution : OMA.R_oeis_a288760_R1.H1 := by
  have hsub : OMA.S_oeis_a288760.S 5 ⊆ OMA.P_oeis_a288760_R1_H1.M5.toFinset :=
    OMA.P_oeis_a288760_R1_H1.step_subset_mtree 4
      OMA.P_oeis_a288760_R1_H1.T4
      OMA.P_oeis_a288760_R1_H1.M5
      OMA.P_oeis_a288760_R1_H1.hS4
      (OMA.P_oeis_a288760_R1_H1.allPos_sound _ OMA.P_oeis_a288760_R1_H1.hPos4)
      OMA.P_oeis_a288760_R1_H1.hChk45
  calc (OMA.S_oeis_a288760.S 5).card
      ≤ OMA.P_oeis_a288760_R1_H1.M5.toFinset.card := Finset.card_le_card hsub
    _ ≤ OMA.P_oeis_a288760_R1_H1.M5.popcount :=
        OMA.P_oeis_a288760_R1_H1.card_toFinset_le_popcount _
    _ = 37761 := OMA.P_oeis_a288760_R1_H1.hPop5
