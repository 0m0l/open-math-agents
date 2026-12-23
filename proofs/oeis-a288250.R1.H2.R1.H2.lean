import OMAReductions.R_oeis_a288250_R1_H2_R1

/-!
# Reflective Lower-Bound Certificate for OEIS A288250 Orders 25 to 28

Proves `OMA.R_oeis_a288250_R1_H2_R1.H2` by providing explicit valid maximal-area
rook polygons for orders 25, 26, 27, and 28 (6, 19, 36, and 61 pairwise
symmetry-inequivalent witnesses respectively) and certifying them through a
verified list-based reflective checker.
-/

namespace OMA.A288250H2

open OMA.S_oeis_a288250 OMA.R_oeis_a288250_R1_H2_R1

private inductive NatBST where
  | leaf
  | node (l : NatBST) (v : ℕ) (r : NatBST)

private def NatBST.memSet (x : ℕ) : NatBST → Prop
  | .leaf => False
  | .node l v r => x = v ∨ l.memSet x ∨ r.memSet x

private def NatBST.Ordered : NatBST → Prop
  | .leaf => True
  | .node l v r =>
      l.Ordered ∧ r.Ordered ∧ (∀ a, l.memSet a → a < v) ∧ (∀ b, r.memSet b → v < b)

private def NatBST.insertCheck (x : ℕ) : NatBST → Option NatBST
  | .leaf => some (.node .leaf x .leaf)
  | .node l v r =>
      if Nat.blt x v then
        match l.insertCheck x with
        | some l' => some (.node l' v r)
        | none => none
      else if Nat.blt v x then
        match r.insertCheck x with
        | some r' => some (.node l v r')
        | none => none
      else none

private def insertAll : List ℕ → NatBST → Option NatBST
  | [], t => some t
  | a :: as, t =>
      match t.insertCheck a with
      | some t' => insertAll as t'
      | none => none

private def isNodupBST (l : List ℕ) : Bool :=
  (insertAll l .leaf).isSome

private def isPermList (n : ℕ) (l : List ℕ) : Bool :=
  Nat.beq l.length n && l.all (fun x => Nat.blt x n) && isNodupBST l

private def rot1 {α : Type} : List α → List α
  | [] => []
  | a :: as => as ++ [a]

private def toPoints (xs ys : List ℕ) : List (ℤ × ℤ) :=
  List.zipWith (fun (x y : ℕ) => ((x : ℤ) + 1, (y : ℤ) + 1)) xs ys

private def toSegs (vs : List (ℤ × ℤ)) : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  List.zipWith (fun a b => (a, b - a)) vs (rot1 vs)

private def twiceAreaList (vs : List (ℤ × ℤ)) : ℕ :=
  (List.zipWith det vs (rot1 vs)).sum.natAbs

private def segOk (n i j : ℕ) (s1 s2 : (ℤ × ℤ) × (ℤ × ℤ)) : Bool :=
  let u := s1.2
  let z := s2.2
  let w := s2.1 - s1.1
  let D := det u z
  !(D == 0) &&
    ((Nat.beq j (i + 1) || (Nat.beq i 0 && Nat.beq (j + 1) n)) ||
     let T := det w z
     let S := det w u
     decide (0 < T * (T - D)) || decide (0 < S * (S - D)))

private def checkSegAgainst (n i : ℕ) (s1 : (ℤ × ℤ) × (ℤ × ℤ)) (j : ℕ) :
    List ((ℤ × ℤ) × (ℤ × ℤ)) → Bool
  | [] => true
  | s2 :: rest => segOk n i j s1 s2 && checkSegAgainst n i s1 (j + 1) rest

private def checkAllSegs (n i : ℕ) : List ((ℤ × ℤ) × (ℤ × ℤ)) → Bool
  | [] => true
  | s1 :: rest => checkSegAgainst n i s1 (i + 1) rest && checkAllSegs n (i + 1) rest

private def checkSample (n targetArea : ℕ) (xs ys : List ℕ) : Bool :=
  isPermList n xs && isPermList n ys &&
  Nat.beq (twiceAreaList (toPoints xs ys)) targetArea &&
  checkAllSegs n 0 (toSegs (toPoints xs ys))

private def symHashList (n : ℕ) (sx sy sw : Bool) (vs : List (ℤ × ℤ)) : ℕ :=
  let w := vs.map (symm n sx sy sw)
  (List.zipWith (fun a b => 2 ^ (ecode n a b % 61)) w (rot1 w)).sum % 2305843009213693951

private def allSyms : List (Bool × Bool × Bool) :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
   (true, false, false), (true, false, true), (true, true, false), (true, true, true)]

private def elemNat (a : ℕ) : List ℕ → Bool
  | [] => false
  | b :: bs => Nat.beq a b || elemNat a bs

private def dedupNat : List ℕ → List ℕ
  | [] => []
  | a :: as => if elemNat a as then dedupNat as else a :: dedupNat as

private def rowOf (n : ℕ) (xs ys : List ℕ) : List ℕ :=
  let vs := toPoints xs ys
  dedupNat (allSyms.map fun t => symHashList n t.1 t.2.1 t.2.2 vs)

private def listEqNat : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a b && listEqNat as bs
  | _, _ => false

private def checkEntry (n targetArea : ℕ) (e : (List ℕ × List ℕ) × List ℕ) : Bool :=
  checkSample n targetArea e.1.1 e.1.2 && listEqNat (rowOf n e.1.1 e.1.2) e.2

private def rowsDisjoint (rows : List (List ℕ)) : Bool :=
  isNodupBST rows.flatten

/- Soundness lemmas -/

private lemma listEqNat_eq_true {l₁ l₂ : List ℕ} (h : listEqNat l₁ l₂ = true) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all [listEqNat]
  | cons a as ih =>
    cases l₂ with
    | nil => simp [listEqNat] at h
    | cons b bs =>
      simp only [listEqNat, Bool.and_eq_true, Nat.beq_eq] at h
      rw [h.1, ih h.2]

private lemma elemNat_eq_true {a : ℕ} {l : List ℕ} : elemNat a l = true ↔ a ∈ l := by
  induction l with
  | nil => simp [elemNat]
  | cons b bs ih =>
    simp only [elemNat, Bool.or_eq_true, Nat.beq_eq, List.mem_cons, ih]

private lemma mem_dedupNat {a : ℕ} {l : List ℕ} : a ∈ dedupNat l ↔ a ∈ l := by
  induction l with
  | nil => simp [dedupNat]
  | cons b bs ih =>
    simp only [dedupNat]
    cases h : elemNat b bs
    · simp [List.mem_cons, ih]
    · have hmem : b ∈ bs := elemNat_eq_true.mp h
      simp only [↓reduceIte, ih, List.mem_cons]
      exact ⟨Or.inr, fun h1 => h1.elim (fun e => e ▸ hmem) id⟩

private lemma insertCheck_sound {x : ℕ} {t t' : NatBST}
    (hord : t.Ordered) (hins : t.insertCheck x = some t') :
    ¬ t.memSet x ∧ t'.Ordered ∧ ∀ y, t'.memSet y ↔ y = x ∨ t.memSet y := by
  induction t generalizing t' with
  | leaf =>
    simp only [NatBST.insertCheck, Option.some.injEq] at hins
    subst hins
    refine ⟨by simp [NatBST.memSet], ?_, ?_⟩
    · simp [NatBST.Ordered, NatBST.memSet]
    · intro y; simp [NatBST.memSet]
  | node l v r ihl ihr =>
    obtain ⟨hol, hor, hlt, hgt⟩ := hord
    simp only [NatBST.insertCheck] at hins
    by_cases h1 : x < v
    · have hb1 : Nat.blt x v = true := Nat.blt_eq.mpr h1
      rw [hb1, if_pos rfl] at hins
      cases hl : l.insertCheck x with
      | none => rw [hl] at hins; cases hins
      | some l' =>
        rw [hl] at hins
        injection hins with ht'
        subst ht'
        obtain ⟨hnl, hol', hml'⟩ := ihl hol hl
        refine ⟨?_, ?_, ?_⟩
        · rintro (rfl | h | h)
          · omega
          · exact hnl h
          · have := hgt x h; omega
        · refine ⟨hol', hor, ?_, hgt⟩
          intro a ha
          rcases (hml' a).mp ha with rfl | hal
          · exact h1
          · exact hlt a hal
        · intro y
          simp only [NatBST.memSet, hml']
          tauto
    · have hb1 : Nat.blt x v = false := by
        cases hc : Nat.blt x v
        · rfl
        · exact (h1 (Nat.blt_eq.mp hc)).elim
      rw [hb1, if_neg (by decide)] at hins
      by_cases h2 : v < x
      · have hb2 : Nat.blt v x = true := Nat.blt_eq.mpr h2
        rw [hb2, if_pos rfl] at hins
        cases hr : r.insertCheck x with
        | none => rw [hr] at hins; cases hins
        | some r' =>
          rw [hr] at hins
          injection hins with ht'
          subst ht'
          obtain ⟨hnr, hor', hmr'⟩ := ihr hor hr
          refine ⟨?_, ?_, ?_⟩
          · rintro (rfl | h | h)
            · omega
            · have := hlt x h; omega
            · exact hnr h
          · refine ⟨hol, hor', hlt, ?_⟩
            intro b hb
            rcases (hmr' b).mp hb with rfl | hbr
            · exact h2
            · exact hgt b hbr
          · intro y
            simp only [NatBST.memSet, hmr']
            tauto
      · have hb2 : Nat.blt v x = false := by
          cases hc : Nat.blt v x
          · rfl
          · exact (h2 (Nat.blt_eq.mp hc)).elim
        rw [hb2, if_neg (by decide)] at hins
        cases hins

private lemma insertAll_nodup {l : List ℕ} {t t' : NatBST}
    (hord : t.Ordered) (hins : insertAll l t = some t') :
    l.Nodup ∧ ∀ x ∈ l, ¬ t.memSet x := by
  induction l generalizing t with
  | nil => exact ⟨List.nodup_nil, fun _ h => by simp at h⟩
  | cons a as ih =>
    simp only [insertAll] at hins
    cases h1 : t.insertCheck a with
    | none => rw [h1] at hins; cases hins
    | some t1 =>
      rw [h1] at hins
      obtain ⟨hna, hot1, hmt1⟩ := insertCheck_sound hord h1
      obtain ⟨hnd, hdisj⟩ := ih hot1 hins
      refine ⟨List.nodup_cons.mpr ⟨fun ha => hdisj a ha ((hmt1 a).mpr (Or.inl rfl)), hnd⟩, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hna
      · intro htx
        exact hdisj x hxs ((hmt1 x).mpr (Or.inr htx))

private lemma isNodupBST_sound {l : List ℕ} (h : isNodupBST l = true) : l.Nodup := by
  simp only [isNodupBST, Option.isSome_iff_exists] at h
  obtain ⟨t', ht'⟩ := h
  exact (insertAll_nodup (by trivial : NatBST.leaf.Ordered) ht').1

private lemma nodup_flatten_pairwise_disjoint {rows : List (List ℕ)}
    (h : rows.flatten.Nodup) : rows.Pairwise (fun a b => ∀ x ∈ a, x ∉ b) := by
  induction rows with
  | nil => exact List.Pairwise.nil
  | cons r rs ih =>
    rw [List.flatten_cons, List.nodup_append] at h
    refine List.pairwise_cons.mpr ⟨?_, ih h.2.1⟩
    intro b hb x hxr hxb
    exact h.2.2 x hxr x (List.mem_flatten.mpr ⟨b, hb, hxb⟩) rfl

private lemma rowsDisjoint_sound {rows : List (List ℕ)}
    (h : rowsDisjoint rows = true) : rows.Pairwise (fun a b => ∀ x ∈ a, x ∉ b) :=
  nodup_flatten_pairwise_disjoint (isNodupBST_sound h)

private lemma isPermList_props {n : ℕ} {l : List ℕ} (h : isPermList n l = true) :
    l.length = n ∧ l.Nodup ∧ ∀ i (hi : i < l.length), l[i] < n := by
  simp only [isPermList, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨hlen, hall⟩, hnd⟩ := h
  refine ⟨hlen, isNodupBST_sound hnd, fun i hi => hall l[i] (List.getElem_mem hi)⟩

private lemma rot1_length {α : Type} (l : List α) : (rot1 l).length = l.length := by
  cases l with
  | nil => rfl
  | cons a as => simp [rot1]

private lemma rot1_getElem {α : Type} {l : List α} {i : ℕ} (hi : i < l.length) :
    (rot1 l)[i]'(by rw [rot1_length]; exact hi) =
      l[(i + 1) % l.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) := by
  cases l with
  | nil => simp at hi
  | cons a as =>
    simp only [rot1, List.length_cons] at hi ⊢
    by_cases hlast : i < as.length
    · rw [List.getElem_append_left hlast]
      have hmod : (i + 1) % (as.length + 1) = i + 1 := Nat.mod_eq_of_lt (by omega)
      simp [hmod]
    · have hieq : i = as.length := by omega
      subst hieq
      rw [List.getElem_append_right (le_refl _)]
      have hmod : (as.length + 1) % (as.length + 1) = 0 := Nat.mod_self _
      simp [hmod]

private lemma sum_fin_eq_list_sum {M : Type} [AddCommMonoid M] {n : ℕ} (l : List M)
    (hlen : l.length = n) (f : Fin n → M) (hf : ∀ i : Fin n, l[i.val]'(by omega) = f i) :
    l.sum = ∑ i : Fin n, f i := by
  have heq : l = List.ofFn f := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      rw [List.getElem_ofFn]
      exact hf ⟨i, by omega⟩
  rw [heq, List.sum_ofFn]

private lemma checkSegAgainst_spec {n i : ℕ} {s1 : (ℤ × ℤ) × (ℤ × ℤ)} {j : ℕ}
    {rest : List ((ℤ × ℤ) × (ℤ × ℤ))}
    (h : checkSegAgainst n i s1 j rest = true) :
    ∀ k (hk : k < rest.length), segOk n i (j + k) s1 rest[k] = true := by
  induction rest generalizing j with
  | nil => intro k hk; simp at hk
  | cons s2 tail ih =>
    simp only [checkSegAgainst, Bool.and_eq_true] at h
    intro k hk
    cases k with
    | zero => simpa using h.1
    | succ k' =>
      have := ih h.2 k' (by simpa using hk)
      simpa [Nat.add_assoc, Nat.add_comm 1 k'] using this

private lemma checkAllSegs_spec {n i : ℕ} {l : List ((ℤ × ℤ) × (ℤ × ℤ))}
    (h : checkAllSegs n i l = true) :
    ∀ a b (ha : a < l.length) (hb : b < l.length), a < b →
      segOk n (i + a) (i + b) l[a] l[b] = true := by
  induction l generalizing i with
  | nil => intro a b ha; simp at ha
  | cons s1 rest ih =>
    simp only [checkAllSegs, Bool.and_eq_true] at h
    intro a b ha hb hab
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b' =>
        have hstep := checkSegAgainst_spec h.1 b' (by simpa using hb)
        simpa [Nat.add_assoc, Nat.add_comm 1 b'] using hstep
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        have hstep := ih h.2 a' b' (by simpa using ha) (by simpa using hb) (by omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 a', Nat.add_comm 1 b'] using hstep

private lemma segOk_sound {n : ℕ} {v : Fin n → ℤ × ℤ} {i j : Fin n}
    (hok : segOk n i.val j.val (v i, v (nextVertex i) - v i) (v j, v (nextVertex j) - v j) = true) :
    let u := v (nextVertex i) - v i
    let z := v (nextVertex j) - v j
    let w := v j - v i
    let D := det u z
    let T := det w z
    let S := det w u
    D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i → 0 < T * (T - D) ∨ 0 < S * (S - D)) := by
  simp only [segOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, Nat.beq_eq, decide_eq_true_eq] at hok
  refine ⟨hok.1, fun hni hnj => ?_⟩
  rcases hok.2 with hbad | hgood
  · exfalso
    rcases hbad with h1 | ⟨h2, h3⟩
    · apply hni
      apply Fin.ext
      change (i.val + 1) % n = j.val
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · apply hnj
      apply Fin.ext
      change (j.val + 1) % n = i.val
      rw [h3, Nat.mod_self, h2]
  · exact hgood

private lemma det_antisymm (a b : ℤ × ℤ) : det a b = -det b a := by
  simp [det]; ring

private lemma det_neg_left (a b : ℤ × ℤ) : det (-a) b = -det a b := by
  simp [det]; ring

private lemma valid_of_lt {n : ℕ} {v : Fin n → ℤ × ℤ}
    (hlt : ∀ i j : Fin n, i.val < j.val →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i → 0 < T * (T - D) ∨ 0 < S * (S - D))) :
    Valid v := by
  rw [valid_integer]
  intro i j hij
  rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with h | h
  · exact hlt i j h
  · obtain ⟨hd, hsep⟩ := hlt j i h
    dsimp only at hd hsep ⊢
    refine ⟨?_, fun hni hnj => ?_⟩
    · rw [det_antisymm]; omega
    · have hsep' := hsep hnj hni
      have hD : det (v (nextVertex i) - v i) (v (nextVertex j) - v j) =
          -det (v (nextVertex j) - v j) (v (nextVertex i) - v i) := det_antisymm _ _
      have hw : v j - v i = -(v i - v j) := by simp
      have hT : det (v j - v i) (v (nextVertex j) - v j) =
          -det (v i - v j) (v (nextVertex j) - v j) := by rw [hw, det_neg_left]
      have hS : det (v j - v i) (v (nextVertex i) - v i) =
          -det (v i - v j) (v (nextVertex i) - v i) := by rw [hw, det_neg_left]
      rw [hD, hT, hS]
      have eq1 : (-det (v i - v j) (v (nextVertex j) - v j)) *
          (-det (v i - v j) (v (nextVertex j) - v j) -
            -det (v (nextVertex j) - v j) (v (nextVertex i) - v i)) =
          det (v i - v j) (v (nextVertex j) - v j) *
          (det (v i - v j) (v (nextVertex j) - v j) -
            det (v (nextVertex j) - v j) (v (nextVertex i) - v i)) := by ring
      have eq2 : (-det (v i - v j) (v (nextVertex i) - v i)) *
          (-det (v i - v j) (v (nextVertex i) - v i) -
            -det (v (nextVertex j) - v j) (v (nextVertex i) - v i)) =
          det (v i - v j) (v (nextVertex i) - v i) *
          (det (v i - v j) (v (nextVertex i) - v i) -
            det (v (nextVertex j) - v j) (v (nextVertex i) - v i)) := by ring
      rw [eq1, eq2]
      exact hsep'.symm

private lemma checkSample_sound {n targetArea : ℕ} {xs ys : List ℕ}
    (hok : checkSample n targetArea xs ys = true) :
    ∃ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      Valid (point p.1 p.2) ∧ twiceArea (point p.1 p.2) = targetArea ∧
      ∀ t : Bool × Bool × Bool,
        let v i := symm n t.1 t.2.1 t.2.2 (point p.1 p.2 i)
        (∑ i : Fin n, 2 ^ (ecode n (v i) (v (nextVertex i)) % 61)) % 2305843009213693951 ∈
          rowOf n xs ys := by
  simp only [checkSample, Bool.and_eq_true, Nat.beq_eq] at hok
  obtain ⟨⟨⟨hpx, hpy⟩, harea⟩, hsegs⟩ := hok
  obtain ⟨hlx, hndx, hlt_x⟩ := isPermList_props hpx
  obtain ⟨hly, hndy, hlt_y⟩ := isPermList_props hpy
  let fx : Fin n → Fin n := fun i => ⟨xs[i.val]'(by omega), hlt_x i.val (by omega)⟩
  let fy : Fin n → Fin n := fun i => ⟨ys[i.val]'(by omega), hlt_y i.val (by omega)⟩
  have hfx_inj : Function.Injective fx := by
    intro i j hij
    have hval : xs[i.val]'(by omega) = xs[j.val]'(by omega) := congrArg Fin.val hij
    have hfin : (⟨i.val, by omega⟩ : Fin xs.length) = ⟨j.val, by omega⟩ :=
      List.nodup_iff_injective_getElem.mp hndx hval
    exact Fin.ext (congrArg (fun k : Fin xs.length => k.val) hfin)
  have hfy_inj : Function.Injective fy := by
    intro i j hij
    have hval : ys[i.val]'(by omega) = ys[j.val]'(by omega) := congrArg Fin.val hij
    have hfin : (⟨i.val, by omega⟩ : Fin ys.length) = ⟨j.val, by omega⟩ :=
      List.nodup_iff_injective_getElem.mp hndy hval
    exact Fin.ext (congrArg (fun k : Fin ys.length => k.val) hfin)
  let px : Equiv.Perm (Fin n) := Equiv.ofBijective fx (Finite.injective_iff_bijective.mp hfx_inj)
  let py : Equiv.Perm (Fin n) := Equiv.ofBijective fy (Finite.injective_iff_bijective.mp hfy_inj)
  let vs := toPoints xs ys
  change twiceAreaList vs = targetArea at harea
  change checkAllSegs n 0 (toSegs vs) = true at hsegs
  have hvs_len : vs.length = n := by simp [vs, toPoints, hlx, hly]
  have hvs_get : ∀ i : Fin n, vs[i.val]'(by omega) = point px py i := by
    intro i
    simp only [vs, toPoints, List.getElem_zipWith, point, px, py, fx, fy, Equiv.ofBijective_apply]
  refine ⟨(px, py), ?_, ?_, ?_⟩
  · apply valid_of_lt
    intro i j hij
    have hspec := checkAllSegs_spec hsegs i.val j.val
      (by simp [toSegs, rot1_length, hvs_len, i.isLt])
      (by simp [toSegs, rot1_length, hvs_len, j.isLt]) hij
    simp only [Nat.zero_add] at hspec
    have hgi : (toSegs vs)[i.val]'(by simp [toSegs, rot1_length, hvs_len, i.isLt]) =
        (point px py i, point px py (nextVertex i) - point px py i) := by
      simp only [toSegs, List.getElem_zipWith]
      rw [rot1_getElem (by omega), hvs_get i]
      have hnv : vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ (by have := i.isLt; omega)) =
          point px py (nextVertex i) := by
        simpa [nextVertex, hvs_len] using hvs_get (nextVertex i)
      rw [hnv]
    have hgj : (toSegs vs)[j.val]'(by simp [toSegs, rot1_length, hvs_len, j.isLt]) =
        (point px py j, point px py (nextVertex j) - point px py j) := by
      simp only [toSegs, List.getElem_zipWith]
      rw [rot1_getElem (by omega), hvs_get j]
      have hnv : vs[(j.val + 1) % vs.length]'(Nat.mod_lt _ (by have := j.isLt; omega)) =
          point px py (nextVertex j) := by
        simpa [nextVertex, hvs_len] using hvs_get (nextVertex j)
      rw [hnv]
    rw [hgi, hgj] at hspec
    exact segOk_sound hspec
  · rw [← harea]
    unfold twiceArea twiceAreaList
    congr 1
    symm
    refine sum_fin_eq_list_sum _ ?_ _ ?_
    · simp [rot1_length, hvs_len]
    · intro i
      simp only [List.getElem_zipWith]
      rw [rot1_getElem (by omega), hvs_get i]
      have hnv : vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ (by have := i.isLt; omega)) =
          point px py (nextVertex i) := by
        simpa [nextVertex, hvs_len] using hvs_get (nextVertex i)
      rw [hnv]
  · intro t
    have ht_mem : t ∈ allSyms := by
      rcases t with ⟨a, b, c⟩
      cases a <;> cases b <;> cases c <;> decide
    have hsum_eq : symHashList n t.1 t.2.1 t.2.2 vs =
        (∑ i : Fin n, 2 ^ (ecode n (symm n t.1 t.2.1 t.2.2 (point px py i))
          (symm n t.1 t.2.1 t.2.2 (point px py (nextVertex i))) % 61)) % 2305843009213693951 := by
      unfold symHashList
      dsimp only
      congr 1
      refine sum_fin_eq_list_sum _ ?_ _ ?_
      · simp [rot1_length, hvs_len]
      · intro i
        simp only [List.getElem_zipWith]
        rw [rot1_getElem (by simp [hvs_len, i.isLt])]
        simp only [List.getElem_map, hvs_get i]
        have hnv : vs[(i.val + 1) % (vs.map (symm n t.1 t.2.1 t.2.2)).length]'(by
            simp [hvs_len]; exact Nat.mod_lt _ (by have := i.isLt; omega)) = point px py (nextVertex i) := by
          simpa [nextVertex, hvs_len] using hvs_get (nextVertex i)
        rw [hnv]
    dsimp only
    rw [← hsum_eq]
    unfold rowOf
    dsimp only
    rw [mem_dedupNat]
    exact List.mem_map.mpr ⟨t, ht_mem, rfl⟩

private lemma checkEntry_sound {n targetArea : ℕ} {e : (List ℕ × List ℕ) × List ℕ}
    (hok : checkEntry n targetArea e = true) :
    ∃ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      Valid (point p.1 p.2) ∧ twiceArea (point p.1 p.2) = targetArea ∧
      ∀ t : Bool × Bool × Bool,
        let v i := symm n t.1 t.2.1 t.2.2 (point p.1 p.2 i)
        (∑ i : Fin n, 2 ^ (ecode n (v i) (v (nextVertex i)) % 61)) % 2305843009213693951 ∈ e.2 := by
  simp only [checkEntry, Bool.and_eq_true] at hok
  have hrow : rowOf n e.1.1 e.1.2 = e.2 := listEqNat_eq_true hok.2
  rw [← hrow]
  exact checkSample_sound hok.1

private lemma checkBatches_sound {n targetCount : ℕ}
    (batches : List (List ((List ℕ × List ℕ) × List ℕ)))
    (hlen : targetCount ≤ (batches.flatten.map Prod.snd).length)
    (hdisj : rowsDisjoint (batches.flatten.map Prod.snd) = true)
    (hall : ∀ b ∈ batches, b.all (checkEntry n (2 * n ^ 2 - 9 * (n - 1))) = true) :
    ∃ rows : List (List ℕ),
      targetCount ≤ rows.length ∧
      rows.Pairwise (fun a b => ∀ x ∈ a, x ∉ b) ∧
      ∀ r ∈ rows, ∃ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        Valid (point p.1 p.2) ∧ twiceArea (point p.1 p.2) = 2 * n ^ 2 - 9 * (n - 1) ∧
        ∀ t : Bool × Bool × Bool,
          let v i := symm n t.1 t.2.1 t.2.2 (point p.1 p.2 i)
          (∑ i : Fin n, 2 ^ (ecode n (v i) (v (nextVertex i)) % 61)) % 2305843009213693951 ∈ r := by
  let rows := batches.flatten.map Prod.snd
  refine ⟨rows, hlen, rowsDisjoint_sound hdisj, ?_⟩
  intro r hr
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
  obtain ⟨b, hb, heb⟩ := List.mem_flatten.mp he
  exact checkEntry_sound ((List.all_eq_true.mp (hall b hb)) e heb)

private def batch_25_0 : List ((List ℕ × List ℕ) × List ℕ) := [
  (([2, 3, 12, 4, 19, 16, 13, 15, 10, 18, 17, 21, 9, 20, 6, 14, 8, 11, 7, 5, 1, 0, 22, 24, 23], [1, 3, 11, 4, 18, 14, 12, 13, 7, 16, 15, 20, 9, 19, 6, 21, 10, 17, 8, 5, 2, 23, 24, 22, 0]), [294777147872055558, 294599739785371978, 297835771610372236, 513516375575790424, 1909602164922450788, 36645732908796224, 352143243469705381, 1153326778394612035]),
  (([2, 3, 17, 10, 15, 19, 12, 21, 14, 8, 9, 16, 6, 11, 7, 20, 18, 5, 13, 4, 1, 0, 22, 24, 23], [1, 3, 16, 6, 13, 18, 7, 21, 15, 10, 11, 19, 8, 12, 9, 20, 17, 5, 14, 4, 2, 23, 24, 22, 0]), [630522649743053846, 636136475415709090, 14447757342736416, 510220722623283981, 624075124986915860, 513484055119974952, 905390832338161392, 653559818892616305]),
  (([2, 3, 17, 10, 15, 19, 12, 21, 8, 9, 16, 6, 11, 7, 14, 20, 18, 5, 13, 4, 1, 0, 22, 24, 23], [1, 3, 16, 6, 13, 18, 7, 21, 10, 11, 19, 8, 12, 9, 15, 20, 17, 5, 14, 4, 2, 23, 24, 22, 0]), [617161384442283030, 618119329469367714, 15274590105698328, 474192475360170249, 624035542585092388, 193763803385614888, 292901283166768904, 649056220339151393]),
  (([2, 5, 9, 12, 19, 10, 17, 18, 20, 14, 21, 13, 6, 16, 7, 8, 15, 4, 11, 3, 1, 0, 22, 24, 23], [1, 6, 9, 11, 17, 4, 14, 15, 18, 13, 21, 12, 7, 16, 8, 10, 19, 5, 20, 3, 2, 23, 24, 22, 0]), [10419947292156587, 1462707965197893934, 905365552478881817, 761972192549339400, 112028347525014562, 617278444336581288, 1236318851974611816, 1518936222131556516]),
  (([2, 5, 12, 19, 10, 17, 18, 20, 14, 21, 13, 9, 6, 16, 7, 8, 15, 4, 11, 3, 1, 0, 22, 24, 23], [1, 6, 11, 17, 4, 14, 15, 18, 13, 21, 12, 9, 7, 16, 8, 10, 19, 5, 20, 3, 2, 23, 24, 22, 0]), [10424620081832747, 1319155729189388686, 869969936714893337, 761690165704984840, 112030507901953282, 329048085398422056, 1236318705949934436, 1523422229506822305]),
  (([2, 5, 16, 8, 15, 9, 20, 12, 19, 21, 11, 17, 10, 6, 14, 18, 13, 4, 7, 3, 1, 0, 22, 24, 23], [1, 6, 13, 8, 14, 9, 19, 4, 17, 20, 11, 18, 10, 7, 16, 21, 15, 5, 12, 3, 2, 23, 24, 22, 0]), [1154074522162384954, 54887891088262214, 1311402139704762536, 1195205772345679976, 181741603998836897, 64893334151431272, 1446795021783269968, 1702937053702914628])
]

private lemma ok_batch_25_0 : batch_25_0.all (checkEntry 25 1034) = true := by decide +kernel

private def batches_25 : List (List ((List ℕ × List ℕ) × List ℕ)) := [batch_25_0]

private lemma disj_25 : rowsDisjoint (batches_25.flatten.map Prod.snd) = true := by decide +kernel

private lemma len_25 : 6 ≤ (batches_25.flatten.map Prod.snd).length := by decide

private lemma case_25 :
    ∃ rows : List (List ℕ),
      6 ≤ rows.length ∧
      rows.Pairwise (fun a b => ∀ x ∈ a, x ∉ b) ∧
      ∀ r ∈ rows, ∃ p : Equiv.Perm (Fin 25) × Equiv.Perm (Fin 25),
        Valid (point p.1 p.2) ∧ twiceArea (point p.1 p.2) = 2 * 25 ^ 2 - 9 * (25 - 1) ∧
        ∀ t : Bool × Bool × Bool,
          let v i := symm 25 t.1 t.2.1 t.2.2 (point p.1 p.2 i)
          (∑ i : Fin 25, 2 ^ (ecode 25 (v i) (v (nextVertex i)) % 61)) % 2305843009213693951 ∈ r := by
  refine checkBatches_sound batches_25 len_25 disj_25 ?_
  intro b hb
  simp only [batches_25, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl
  · exact ok_batch_25_0

private def batch_26_0 : List ((List ℕ × List ℕ) × List ℕ) := [
  (([2, 3, 18, 19, 9, 20, 12, 8, 13, 22, 16, 11, 7, 10, 17, 6, 15, 5, 14, 21, 4, 1, 0, 23, 25, 24], [1, 3, 17, 18, 7, 19, 10, 5, 11, 21, 16, 12, 9, 13, 22, 8, 15, 6, 14, 20, 4, 2, 24, 25, 23, 0]), [180170466346673506, 1155636019861717198, 1306150906149044272, 601514502631041722, 865268941162874308, 15811022640267409, 601249379428361496, 724180474505639937]),
  (([2, 3, 18, 19, 9, 20, 12, 8, 13, 22, 16, 7, 10, 17, 6, 11, 15, 5, 14, 21, 4, 1, 0, 23, 25, 24], [1, 3, 17, 18, 7, 19, 10, 5, 11, 21, 16, 9, 13, 22, 8, 12, 15, 6, 14, 20, 4, 2, 24, 25, 23, 0]), [162156059246994946, 2696924079653071, 1306049476203479120, 1173471653293827002, 793210247614830020, 15942964153024785, 578732480803661096, 721928709049718785]),
  (([2, 3, 16, 4, 21, 19, 12, 18, 13, 17, 22, 6, 9, 20, 8, 15, 10, 11, 7, 14, 5, 1, 0, 23, 25, 24], [1, 3, 15, 4, 20, 17, 11, 16, 7, 14, 21, 6, 10, 22, 9, 18, 12, 13, 8, 19, 5, 2, 24, 25, 23, 0]), [36176552845708392, 356503607488554442, 1621582384615047306, 19213211025318058, 654433878265582982, 1479552588520620136, 1892677895492049032, 612114616025760873]),
  (([2, 3, 18, 15, 21, 16, 9, 17, 13, 22, 12, 11, 20, 8, 19, 5, 14, 7, 10, 6, 4, 1, 0, 23, 25, 24], [1, 3, 17, 13, 20, 14, 6, 15, 10, 21, 12, 11, 19, 8, 18, 5, 22, 9, 16, 7, 4, 2, 24, 25, 23, 0]), [76794294942569771, 1177715527875856988, 38985560150021685, 73184971297718361, 18143606752447018, 11652955481725120, 744837766182388385, 649857349922025477]),
  (([2, 3, 4, 21, 6, 12, 7, 20, 10, 17, 9, 11, 14, 22, 15, 19, 16, 5, 18, 13, 8, 1, 0, 23, 25, 24], [1, 3, 4, 12, 5, 10, 6, 18, 9, 17, 8, 11, 15, 22, 16, 21, 19, 13, 20, 14, 7, 2, 24, 25, 23, 0]), [189296395900424235, 1765508094924296277, 99156194431172777, 888625608020590873, 1191774571339646213, 829276007209927497, 1805978759527416845, 1956992752036364356]),
  (([2, 3, 4, 21, 6, 12, 7, 20, 10, 17, 9, 14, 22, 15, 19, 16, 5, 18, 13, 11, 8, 1, 0, 23, 25, 24], [1, 3, 4, 12, 5, 10, 6, 18, 9, 17, 8, 15, 22, 16, 21, 19, 13, 20, 14, 11, 7, 2, 24, 25, 23, 0]), [54205999256440879, 576700730078531667, 99288105761472681, 892882925633208569, 1443978349495649061, 757218963196233417, 1839751358688412684, 1101273088640958533]),
  (([2, 3, 12, 4, 21, 19, 16, 18, 13, 17, 22, 6, 9, 20, 8, 15, 10, 11, 7, 14, 5, 1, 0, 23, 25, 24], [1, 3, 11, 4, 20, 17, 15, 16, 7, 14, 21, 6, 10, 22, 9, 18, 12, 13, 8, 19, 5, 2, 24, 25, 23, 0]), [2054386220721603623, 356571639636325826, 1045262351416345002, 19142550221341354, 654997927596437894, 1191391335574962280, 739756382026865032, 598604933801591850]),
  (([2, 3, 12, 19, 16, 20, 5, 15, 7, 22, 9, 10, 21, 8, 14, 6, 11, 18, 13, 17, 4, 1, 0, 23, 25, 24], [1, 3, 11, 17, 13, 18, 5, 14, 7, 21, 9, 10, 22, 8, 15, 6, 12, 20, 16, 19, 4, 2, 24, 25, 23, 0]), [1244150477887646178, 72859215634507974, 148993002219056, 180197682286098153, 370990791076614944, 693605079661678757, 331111341229508617, 1169955217204463832])
]

private lemma ok_batch_26_0 : batch_26_0.all (checkEntry 26 1127) = true := by decide +kernel

private def batch_26_1 : List ((List ℕ × List ℕ) × List ℕ) := [
  (([2, 3, 12, 19, 16, 20, 5, 15, 7, 22, 10, 9, 21, 8, 14, 6, 11, 18, 13, 17, 4, 1, 0, 23, 25, 24], [1, 3, 11, 17, 13, 18, 5, 14, 7, 21, 10, 9, 22, 8, 15, 6, 12, 20, 16, 19, 4, 2, 24, 25, 23, 0]), [91228913151257062, 1225780780370897090, 166583040255600, 180180092248061609, 402515988233327392, 662079882504966309, 42810604923554825, 1458255953510417624]),
  (([2, 3, 12, 19, 16, 20, 5, 15, 7, 22, 10, 21, 9, 8, 14, 6, 11, 18, 13, 17, 4, 1, 0, 23, 25, 24], [1, 3, 11, 17, 13, 18, 5, 14, 7, 21, 10, 22, 9, 8, 15, 6, 12, 20, 16, 19, 4, 2, 24, 25, 23, 0]), [1244150418026539302, 1225780780639331910, 161637385416304, 144168337659330217, 123292811319579424, 666583480001630373, 331049777159900161, 881804005889950928]),
  (([2, 3, 17, 9, 7, 20, 10, 21, 15, 22, 5, 16, 8, 12, 4, 13, 11, 14, 19, 18, 6, 1, 0, 23, 25, 24], [1, 3, 12, 7, 6, 20, 9, 21, 16, 22, 8, 17, 10, 13, 4, 14, 11, 15, 19, 18, 5, 2, 24, 25, 23, 0]), [452707706545972500, 1441371792774334650, 433616114708178088, 46628109386548569, 75268192771772448, 2251857553390518280, 1806101781670707980, 705662173396228672]),
  (([2, 3, 16, 5, 15, 7, 19, 8, 21, 12, 22, 11, 14, 13, 9, 4, 17, 10, 18, 20, 6, 1, 0, 23, 25, 24], [1, 3, 9, 4, 13, 6, 17, 7, 21, 11, 22, 14, 16, 15, 12, 8, 18, 10, 19, 20, 5, 2, 24, 25, 23, 0]), [180290368646989209, 44214903279863876, 95701527654268977, 288371840441716782, 436930270291067168, 1235504223597174808, 578469183191683088, 659994126390263824]),
  (([2, 3, 16, 5, 15, 7, 19, 8, 21, 12, 22, 11, 14, 9, 13, 4, 17, 10, 18, 20, 6, 1, 0, 23, 25, 24], [1, 3, 9, 4, 13, 6, 17, 7, 21, 11, 22, 14, 16, 12, 15, 8, 18, 10, 19, 20, 5, 2, 24, 25, 23, 0]), [36315918059490712, 39429832970750020, 95701804679512113, 288380018067836974, 437000638968135972, 1235504225610407964, 578469183258773521, 659923757679116308]),
  (([2, 3, 18, 5, 11, 8, 16, 9, 20, 21, 14, 22, 17, 15, 10, 13, 4, 19, 7, 12, 6, 1, 0, 23, 25, 24], [1, 3, 10, 4, 9, 7, 14, 8, 20, 21, 13, 22, 18, 17, 15, 16, 11, 19, 6, 12, 5, 2, 24, 25, 23, 0]), [198315072921055490, 83084081320054982, 225193181423583936, 225778190256242891, 82248558255941204, 1092039366154398726, 1102372680780504072, 1951413683796373632]),
  (([2, 3, 18, 5, 11, 8, 16, 9, 20, 21, 14, 22, 17, 10, 15, 13, 4, 19, 7, 12, 6, 1, 0, 23, 25, 24], [1, 3, 10, 4, 9, 7, 14, 8, 20, 21, 13, 22, 18, 15, 17, 16, 11, 19, 6, 12, 5, 2, 24, 25, 23, 0]), [198315068617708802, 83066490208243910, 216185982168335040, 225761697514717403, 118277320948721236, 1128068154600203270, 1102381475800308736, 798528428713504896]),
  (([2, 3, 18, 5, 11, 8, 16, 9, 20, 21, 14, 22, 17, 10, 13, 15, 4, 19, 7, 12, 6, 1, 0, 23, 25, 24], [1, 3, 10, 4, 9, 7, 14, 8, 20, 21, 13, 22, 18, 15, 16, 17, 11, 19, 6, 12, 5, 2, 24, 25, 23, 0]), [153279076639003906, 11026488356368580, 225193198594556600, 225774891654250619, 118242170936374864, 1128912579530329094, 1102381475800567816, 798528394353766656])
]

private lemma ok_batch_26_1 : batch_26_1.all (checkEntry 26 1127) = true := by decide +kernel

private def batch_26_2 : List ((List ℕ × List ℕ) × List ℕ) := [
  (([2, 3, 18, 5, 11, 8, 16, 9, 21, 14, 22, 17, 15, 10, 13, 4, 19, 20, 7, 12, 6, 1, 0, 23, 25, 24], [1, 3, 10, 4, 9, 7, 14, 8, 21, 13, 22, 18, 17, 15, 16, 11, 19, 20, 6, 12, 5, 2, 24, 25, 23, 0]), [198317272079560706, 226057976325230794, 225188783378010304, 241597963556700363, 83356865975158356, 948487132257725448, 1100112051587865864, 1949091241434871936]),
  (([2, 3, 18, 5, 11, 8, 16, 9, 21, 14, 22, 17, 10, 15, 13, 4, 19, 20, 7, 12, 6, 1, 0, 23, 25, 24], [1, 3, 10, 4, 9, 7, 14, 8, 21, 13, 22, 18, 15, 17, 16, 11, 19, 20, 6, 12, 5, 2, 24, 25, 23, 0]), [198317267776214018, 226040385213419722, 216181584122761408, 241581470815174875, 119385628667938388, 984515920703529992, 1100120846607670528, 796205986352003200]),
  (([2, 3, 18, 5, 11, 8, 16, 9, 21, 14, 22, 17, 10, 13, 15, 4, 19, 20, 7, 12, 6, 1, 0, 23, 25, 24], [1, 3, 10, 4, 9, 7, 14, 8, 21, 13, 22, 18, 15, 16, 17, 11, 19, 20, 6, 12, 5, 2, 24, 25, 23, 0]), [153281275797509122, 154000383361544392, 225188800548982968, 241594664954708091, 119350478655592016, 985360345633655816, 1100120846607929608, 796205951992264960])
]

private lemma ok_batch_26_2 : batch_26_2.all (checkEntry 26 1127) = true := by decide +kernel

private def batches_26 : List (List ((List ℕ × List ℕ) × List ℕ)) := [batch_26_0, batch_26_1, batch_26_2]

private lemma disj_26 : rowsDisjoint (batches_26.flatten.map Prod.snd) = true := by decide +kernel

private lemma len_26 : 19 ≤ (batches_26.flatten.map Prod.snd).length := by decide

private lemma case_26 :
    ∃ rows : List (List ℕ),
      19 ≤ rows.length ∧
      rows.Pairwise (fun a b => ∀ x ∈ a, x ∉ b) ∧
      ∀ r ∈ rows, ∃ p : Equiv.Perm (Fin 26) × Equiv.Perm (Fin 26),
        Valid (point p.1 p.2) ∧ twiceArea (point p.1 p.2) = 2 * 26 ^ 2 - 9 * (26 - 1) ∧
        ∀ t : Bool × Bool × Bool,
          let v i := symm 26 t.1 t.2.1 t.2.2 (point p.1 p.2 i)
          (∑ i : Fin 26, 2 ^ (ecode 26 (v i) (v (nextVertex i)) % 61)) % 2305843009213693951 ∈ r := by
  refine checkBatches_sound batches_26 len_26 disj_26 ?_
  intro b hb
  simp only [batches_26, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact ok_batch_26_0
  · exact ok_batch_26_1
  · exact ok_batch_26_2

private def batch_27_0 : List ((List ℕ × List ℕ) × List ℕ) := [
  (([2, 3, 22, 17, 21, 14, 20, 23, 5, 7, 15, 16, 10, 18, 9, 19, 12, 8, 11, 6, 13, 4, 1, 0, 24, 26, 25], [1, 3, 21, 12, 19, 6, 17, 22, 5, 8, 15, 16, 11, 20, 10, 23, 14, 9, 13, 7, 18, 4, 2, 25, 26, 24, 0]), [1806399137082640656, 1661838778806632770, 308514212975840041, 65390509979540004, 1495767450880053840, 1342072727919620772, 1910254325931321472, 217729880044382789]),
  (([2, 3, 17, 4, 22, 13, 20, 18, 23, 7, 6, 9, 14, 11, 19, 12, 21, 10, 15, 8, 16, 5, 1, 0, 24, 26, 25], [1, 3, 16, 4, 21, 8, 18, 15, 22, 7, 6, 10, 14, 12, 19, 13, 23, 11, 17, 9, 20, 5, 2, 25, 26, 24, 0]), [1347148931081502866, 1469536941947560078, 370497012191895139, 1172152298195932693, 41669675041163444, 439385810785534998, 1211900425893972488, 1263454868065687616]),
  (([2, 3, 4, 18, 7, 13, 22, 9, 16, 11, 23, 10, 21, 17, 12, 14, 6, 19, 5, 20, 15, 8, 1, 0, 24, 26, 25], [1, 3, 4, 13, 6, 11, 18, 8, 14, 10, 23, 9, 22, 19, 16, 17, 12, 20, 5, 21, 15, 7, 2, 25, 26, 24, 0]), [1209376618572221043, 1414715537460134468, 32724045678905865, 154655195669726402, 108377783554793682, 1659859354237555384, 1604831856871494658, 175816653270563978]),
  (([2, 3, 16, 10, 17, 5, 21, 13, 20, 14, 23, 18, 22, 7, 9, 19, 12, 11, 6, 15, 8, 4, 1, 0, 24, 26, 25], [1, 3, 15, 8, 16, 5, 20, 11, 17, 12, 22, 18, 21, 7, 10, 23, 14, 13, 6, 19, 9, 4, 2, 25, 26, 24, 0]), [183249601143314452, 432717481577394754, 524732616302136066, 1209357800096810115, 1164224791603322389, 468490417179492549, 1032472480726960130, 76175832374648961]),
  (([2, 3, 15, 5, 18, 9, 19, 13, 21, 17, 12, 23, 22, 16, 11, 20, 6, 10, 8, 14, 7, 4, 1, 0, 24, 26, 25], [1, 3, 14, 5, 17, 7, 18, 11, 20, 15, 9, 22, 21, 16, 12, 19, 6, 13, 10, 23, 8, 4, 2, 25, 26, 24, 0]), [1771616751522546773, 1743746286951825417, 610522530146437737, 1355621079909009158, 653062721487247784, 243196809222162977, 1751198904462937632, 46383021054042186]),
  (([2, 3, 15, 5, 18, 9, 19, 13, 21, 17, 12, 23, 22, 11, 16, 20, 6, 10, 8, 14, 7, 4, 1, 0, 24, 26, 25], [1, 3, 14, 5, 17, 7, 18, 11, 20, 15, 9, 22, 21, 12, 16, 19, 6, 13, 10, 23, 8, 4, 2, 25, 26, 24, 0]), [1777246216697021461, 1743746291238273289, 610241604927634025, 1355638672631923458, 689091655676729760, 243196807212829217, 1751198904462969345, 325606195870638154]),
  (([2, 3, 12, 4, 15, 5, 19, 10, 21, 14, 22, 17, 23, 16, 20, 7, 9, 18, 11, 8, 13, 6, 1, 0, 24, 26, 25], [1, 3, 11, 4, 14, 5, 18, 8, 20, 12, 21, 15, 22, 16, 19, 7, 10, 23, 13, 9, 17, 6, 2, 25, 26, 24, 0]), [1193789329888078984, 45045974833892227, 1325186713917790929, 48747967094325795, 1229567728246392979, 870365867559634228, 55033443541618885, 594828188954687604]),
  (([2, 3, 12, 4, 15, 5, 19, 10, 21, 14, 22, 17, 23, 16, 20, 7, 18, 9, 11, 8, 13, 6, 1, 0, 24, 26, 25], [1, 3, 11, 4, 14, 5, 18, 8, 20, 12, 21, 15, 22, 16, 19, 7, 23, 10, 13, 9, 17, 6, 2, 25, 26, 24, 0]), [1229677389418689664, 45468184077732739, 1325184514898729678, 48756763723956755, 1229849203221006355, 869238868141196604, 55033169804562625, 666885782724438132])
]

private lemma ok_batch_27_0 : batch_27_0.all (checkEntry 27 1224) = true := by decide +kernel

private def batch_27_1 : List ((List ℕ × List ℕ) × List ℕ) := [
  (([2, 3, 12, 4, 15, 5, 19, 10, 21, 14, 22, 17, 23, 16, 20, 7, 18, 11, 9, 8, 13, 6, 1, 0, 24, 26, 25], [1, 3, 11, 4, 14, 5, 18, 8, 20, 12, 21, 15, 22, 16, 19, 7, 23, 13, 10, 9, 17, 6, 2, 25, 26, 24, 0]), [1229677389284504584, 45468186241468803, 1325184480538987250, 48616026235471395, 1225345601452443667, 149788827668825404, 55033169804546125, 702914571413514356]),
  (([2, 3, 11, 5, 15, 19, 21, 12, 22, 17, 23, 16, 7, 20, 6, 13, 18, 10, 9, 14, 8, 4, 1, 0, 24, 26, 25], [1, 3, 10, 5, 14, 17, 18, 8, 19, 13, 20, 15, 7, 21, 6, 16, 23, 12, 11, 22, 9, 4, 2, 25, 26, 24, 0]), [649950323878360067, 1946144467010535560, 55171846699180565, 46747674296472194, 585479542948760416, 1459462404736844054, 1472837366850540057, 27313464793377382]),
  (([2, 3, 11, 5, 15, 19, 21, 12, 22, 17, 23, 16, 7, 20, 6, 18, 13, 10, 9, 14, 8, 4, 1, 0, 24, 26, 25], [1, 3, 10, 5, 14, 17, 18, 8, 19, 13, 20, 15, 7, 21, 6, 23, 16, 12, 11, 22, 9, 4, 2, 25, 26, 24, 0]), [649959085611643907, 1937137336476319872, 235315694355030549, 46751522587169354, 585479542948761424, 1459321675838423318, 319914762723676706, 99371058831370758]),
  (([2, 3, 10, 4, 13, 5, 21, 16, 20, 23, 12, 17, 15, 19, 22, 8, 14, 7, 9, 18, 11, 6, 1, 0, 24, 26, 25], [1, 3, 9, 4, 12, 5, 20, 11, 18, 22, 14, 17, 16, 19, 21, 8, 15, 7, 10, 23, 13, 6, 2, 25, 26, 24, 0]), [91524455754441225, 792748582657754649, 28616099029509143, 625186729115304482, 37173427620610452, 298963018678174774, 307107067018379452, 91339185706920224]),
  (([2, 3, 10, 4, 13, 5, 21, 16, 20, 23, 12, 17, 15, 19, 22, 8, 14, 7, 18, 9, 11, 6, 1, 0, 24, 26, 25], [1, 3, 9, 4, 12, 5, 20, 11, 18, 22, 14, 17, 16, 19, 21, 8, 15, 7, 23, 10, 13, 6, 2, 25, 26, 24, 0]), [127412515285051905, 793170791901595161, 28613900010447892, 625195525744935442, 37454902595223828, 297836019259737150, 307106793281323192, 163396779476670752]),
  (([2, 3, 9, 12, 19, 10, 23, 4, 14, 5, 22, 7, 17, 11, 18, 21, 20, 16, 8, 13, 15, 6, 1, 0, 24, 26, 25], [1, 3, 8, 10, 14, 9, 20, 4, 13, 5, 21, 7, 18, 11, 19, 23, 22, 17, 12, 15, 16, 6, 2, 25, 26, 24, 0]), [1729661756209254444, 1343349017689555808, 991988245326990441, 14891806495513137, 37165183410053525, 1014717640563851349, 1676047286000198467, 18739222746237128]),
  (([2, 3, 9, 14, 12, 23, 10, 6, 18, 7, 20, 15, 22, 8, 17, 16, 21, 11, 19, 5, 13, 4, 1, 0, 24, 26, 25], [1, 3, 8, 11, 10, 16, 9, 6, 17, 7, 21, 15, 23, 12, 19, 18, 22, 13, 20, 5, 14, 4, 2, 25, 26, 24, 0]), [612639366969672363, 1913287860454419, 320893184115116824, 239838406921831011, 1203589264276488466, 1896077041984869524, 19320315973356740, 423795976634453953]),
  (([2, 3, 9, 14, 23, 12, 10, 6, 18, 7, 20, 15, 22, 8, 17, 16, 21, 11, 19, 5, 13, 4, 1, 0, 24, 26, 25], [1, 3, 8, 11, 16, 10, 9, 6, 17, 7, 21, 15, 23, 12, 19, 18, 22, 13, 20, 5, 14, 4, 2, 25, 26, 24, 0]), [612639366967542963, 1790142557226003, 1473812489732229912, 235337006049411683, 1167562666247225746, 1896041857612792976, 20446215855031492, 1252458308070625089])
]

private lemma ok_batch_27_1 : batch_27_1.all (checkEntry 27 1224) = true := by decide +kernel

private def batch_27_2 : List ((List ℕ × List ℕ) × List ℕ) := [
  (([2, 3, 12, 18, 19, 10, 22, 17, 23, 21, 13, 20, 5, 16, 6, 14, 11, 15, 8, 9, 7, 4, 1, 0, 24, 26, 25], [1, 3, 11, 16, 17, 7, 20, 9, 22, 19, 12, 18, 5, 15, 6, 21, 14, 23, 10, 13, 8, 4, 2, 25, 26, 24, 0]), [617848023007430801, 1680485944123461704, 299175054883995690, 622852382443963657, 584078753249624664, 883905906170348369, 52099671749312840, 1795458508952053921]),
  (([2, 3, 12, 18, 19, 10, 22, 17, 23, 21, 16, 20, 5, 13, 6, 14, 11, 15, 8, 9, 7, 4, 1, 0, 24, 26, 25], [1, 3, 11, 16, 17, 7, 20, 9, 22, 19, 15, 18, 5, 12, 6, 21, 14, 23, 10, 13, 8, 4, 2, 25, 26, 24, 0]), [671750481181214609, 1680503467589965890, 298964086090936366, 1775773990163579649, 728191735859774040, 883905374131266392, 626304228465852744, 1516235340611463233]),
  (([2, 3, 16, 5, 19, 7, 10, 14, 20, 8, 21, 12, 23, 9, 18, 17, 22, 15, 4, 11, 13, 6, 1, 0, 24, 26, 25], [1, 3, 9, 4, 17, 6, 10, 15, 20, 7, 21, 11, 23, 12, 19, 18, 22, 16, 8, 13, 14, 5, 2, 25, 26, 24, 0]), [37626634450449025, 865558368282608550, 635096911891713026, 122894625505155722, 23736876976343058, 436875608810590424, 812055309803848080, 316243621945283594]),
  (([2, 3, 16, 5, 19, 7, 14, 20, 8, 21, 12, 23, 9, 18, 17, 22, 15, 4, 11, 13, 10, 6, 1, 0, 24, 26, 25], [1, 3, 9, 4, 17, 6, 15, 20, 7, 21, 11, 23, 12, 19, 18, 22, 16, 8, 13, 14, 10, 5, 2, 25, 26, 24, 0]), [622813660720542337, 2018479881483585412, 781463882597452290, 86865829559407242, 22593385017704470, 437157083778916584, 884183272313454736, 311738958776636422]),
  (([2, 3, 16, 5, 19, 8, 22, 12, 23, 9, 18, 17, 4, 21, 15, 20, 7, 10, 14, 11, 13, 6, 1, 0, 24, 26, 25], [1, 3, 9, 4, 17, 7, 22, 11, 23, 12, 19, 18, 8, 21, 16, 20, 6, 10, 15, 13, 14, 5, 2, 25, 26, 24, 0]), [1632914571997442, 730326959314256290, 1354460121060628033, 1811880835444972417, 325409946913738004, 866982818867318896, 163432519286530447, 1613160588657118230]),
  (([2, 3, 16, 5, 19, 8, 22, 12, 23, 9, 18, 17, 4, 21, 15, 20, 7, 14, 11, 13, 10, 6, 1, 0, 24, 26, 25], [1, 3, 9, 4, 17, 7, 22, 11, 23, 12, 19, 18, 8, 21, 16, 20, 6, 15, 13, 14, 10, 5, 2, 25, 26, 24, 0]), [586819940842090754, 1883248472515233152, 1500827091766367297, 1775852039499223937, 324266454955099416, 867264293835645056, 235560481796137103, 1608655925488471058]),
  (([2, 3, 14, 5, 18, 7, 21, 10, 22, 16, 23, 17, 20, 13, 15, 12, 8, 9, 4, 11, 19, 6, 1, 0, 24, 26, 25], [1, 3, 8, 4, 16, 6, 21, 9, 22, 15, 23, 18, 20, 14, 17, 13, 10, 11, 7, 12, 19, 5, 2, 25, 26, 24, 0]), [1189247275166884612, 1747446315988648656, 594193819802048261, 1789496976670655235, 126193857622971546, 433544061747708448, 199848489046778950, 257730135740526864]),
  (([2, 3, 20, 5, 15, 7, 19, 8, 9, 22, 13, 23, 14, 12, 16, 11, 4, 17, 10, 18, 21, 6, 1, 0, 24, 26, 25], [1, 3, 11, 4, 13, 6, 17, 7, 8, 22, 12, 23, 16, 15, 20, 14, 9, 18, 10, 19, 21, 5, 2, 25, 26, 24, 0]), [1164701466309300736, 1851710073979225092, 620461049627677221, 158208799644591776, 1162070313600199058, 180499162417201272, 1631860248924405942, 1207111359588212052])
]

private lemma ok_batch_27_2 : batch_27_2.all (checkEntry 27 1224) = true := by decide +kernel

private def batch_27_3 : List ((List ℕ × List ℕ) × List ℕ) := [
  (([2, 3, 16, 5, 15, 7, 19, 8, 21, 12, 23, 22, 11, 14, 9, 13, 4, 17, 10, 18, 20, 6, 1, 0, 24, 26, 25], [1, 3, 9, 4, 13, 6, 17, 7, 21, 11, 23, 22, 14, 16, 12, 15, 8, 18, 10, 19, 20, 5, 2, 25, 26, 24, 0]), [1191532676690090496, 1783733870509295272, 1183427733053593027, 586695163876345505, 601233386462775697, 1442300076666394816, 1192787872732161202, 1486489285296665682]),
  (([2, 3, 12, 5, 19, 10, 17, 11, 7, 22, 14, 23, 18, 16, 13, 4, 15, 8, 21, 9, 20, 6, 1, 0, 24, 26, 25], [1, 3, 7, 4, 15, 8, 14, 9, 6, 22, 13, 23, 19, 18, 16, 11, 17, 12, 21, 10, 20, 5, 2, 25, 26, 24, 0]), [91453331346449090, 4694233370657170, 879918834138680453, 59855288620225409, 76578722788625184, 1397611286067731088, 1896174056794818072, 1767146641718914688]),
  (([2, 3, 18, 5, 11, 8, 20, 9, 22, 12, 23, 19, 10, 17, 4, 21, 7, 15, 14, 16, 13, 6, 1, 0, 24, 26, 25], [1, 3, 10, 4, 9, 7, 18, 8, 22, 11, 23, 20, 16, 19, 12, 21, 6, 15, 14, 17, 13, 5, 2, 25, 26, 24, 0]), [40825013582198809, 1734849167587092624, 815162529852820851, 192564906364637702, 1153573375770691639, 217445700634492976, 600529068929585488, 631358895507951760]),
  (([2, 3, 18, 5, 10, 17, 12, 23, 8, 20, 7, 14, 22, 11, 4, 13, 16, 9, 15, 19, 21, 6, 1, 0, 24, 26, 25], [1, 3, 10, 4, 8, 11, 9, 15, 7, 20, 6, 14, 23, 16, 12, 17, 19, 13, 18, 21, 22, 5, 2, 25, 26, 24, 0]), [104439482954156195, 1748065778068057360, 156643199758273032, 370807146513172647, 576638092177883732, 370640732003763328, 132757241964005729, 613197381492084804]),
  (([2, 3, 18, 5, 10, 17, 12, 23, 8, 20, 7, 22, 11, 4, 13, 16, 9, 15, 19, 21, 14, 6, 1, 0, 24, 26, 25], [1, 3, 10, 4, 8, 11, 9, 15, 7, 20, 6, 23, 16, 12, 17, 19, 13, 18, 21, 22, 14, 5, 2, 25, 26, 24, 0]), [36744751592114307, 1747502827040896772, 85711505627679252, 514639760104900743, 864763185796268626, 226806470226740336, 204880944138029409, 1793141033620017217]),
  (([2, 3, 18, 5, 10, 20, 7, 23, 8, 14, 22, 13, 4, 15, 12, 11, 9, 16, 19, 17, 21, 6, 1, 0, 24, 26, 25], [1, 3, 10, 4, 8, 15, 6, 21, 7, 14, 23, 16, 11, 17, 13, 12, 9, 18, 20, 19, 22, 5, 2, 25, 26, 24, 0]), [243628275742741570, 2027904337052782616, 678926480755986071, 172364135162471141, 109367081948873554, 2166101722163052704, 1787804021919847200, 603766587875274377]),
  (([2, 3, 18, 5, 10, 20, 7, 23, 8, 14, 22, 13, 4, 15, 11, 12, 9, 16, 19, 17, 21, 6, 1, 0, 24, 26, 25], [1, 3, 10, 4, 8, 15, 6, 21, 7, 14, 23, 16, 11, 17, 12, 13, 9, 18, 20, 19, 22, 5, 2, 25, 26, 24, 0]), [99372367358923842, 2027902687785474072, 102505310871161495, 163356867322995429, 36184137776694098, 4373901012631777, 1787522546708255521, 606018422048689797]),
  (([2, 5, 12, 6, 15, 7, 18, 8, 22, 21, 17, 19, 13, 20, 23, 10, 14, 9, 16, 11, 4, 3, 1, 0, 24, 26, 25], [1, 6, 12, 7, 15, 8, 18, 9, 22, 21, 14, 17, 4, 19, 23, 11, 16, 10, 20, 13, 5, 3, 2, 25, 26, 24, 0]), [1989971083774771328, 1739808480087400529, 1964724079535728201, 1473241181797493266, 361453482598756624, 608270440479900816, 1351299985077439696, 1612765863590027268])
]

private lemma ok_batch_27_3 : batch_27_3.all (checkEntry 27 1224) = true := by decide +kernel

private def batch_27_4 : List ((List ℕ × List ℕ) × List ℕ) := [
  (([2, 5, 12, 6, 15, 7, 18, 8, 21, 17, 19, 13, 20, 23, 22, 10, 14, 9, 16, 11, 4, 3, 1, 0, 24, 26, 25], [1, 6, 12, 7, 15, 8, 18, 9, 21, 14, 17, 4, 19, 23, 22, 11, 16, 10, 20, 13, 5, 3, 2, 25, 26, 24, 0]), [1845996633236029568, 1738717764613468241, 235346220638480073, 887790822291156114, 289114413318312208, 608288101117247632, 1076580424970931344, 1335792287475097860]),
  (([2, 5, 17, 10, 15, 14, 16, 18, 22, 23, 20, 11, 19, 8, 21, 7, 12, 6, 9, 13, 4, 3, 1, 0, 24, 26, 25], [1, 6, 17, 4, 13, 10, 15, 18, 21, 22, 20, 12, 19, 9, 23, 8, 14, 7, 11, 16, 5, 3, 2, 25, 26, 24, 0]), [1947818006038127266, 2164130276082320290, 632074611613458977, 13532897562684440, 796048249512329536, 1157436705883693104, 81841332620692736, 487745652006654273]),
  (([2, 5, 11, 16, 7, 21, 17, 19, 13, 20, 23, 12, 22, 9, 18, 8, 14, 6, 10, 15, 4, 3, 1, 0, 24, 26, 25], [1, 6, 11, 15, 8, 21, 14, 17, 4, 19, 23, 13, 22, 10, 20, 9, 16, 7, 12, 18, 5, 3, 2, 25, 26, 24, 0]), [1779568366749664280, 2020334569131542800, 33269506158834322, 1166539061949115409, 469547019668578600, 1177999776305840402, 1532675372175987234, 1262723134530589696]),
  (([2, 5, 16, 11, 7, 21, 17, 19, 13, 20, 23, 12, 22, 9, 18, 8, 14, 6, 10, 15, 4, 3, 1, 0, 24, 26, 25], [1, 6, 15, 11, 8, 21, 14, 17, 4, 19, 23, 13, 22, 10, 20, 9, 16, 7, 12, 18, 5, 3, 2, 25, 26, 24, 0]), [1779568366750679096, 1732104126407837972, 33339737464054426, 1166538033170230289, 469546470986510624, 1159985412157145360, 1532851292962689568, 1262723134664541192])
]

private lemma ok_batch_27_4 : batch_27_4.all (checkEntry 27 1224) = true := by decide +kernel

private def batches_27 : List (List ((List ℕ × List ℕ) × List ℕ)) := [batch_27_0, batch_27_1, batch_27_2, batch_27_3, batch_27_4]

private lemma disj_27 : rowsDisjoint (batches_27.flatten.map Prod.snd) = true := by decide +kernel

private lemma len_27 : 36 ≤ (batches_27.flatten.map Prod.snd).length := by decide

private lemma case_27 :
    ∃ rows : List (List ℕ),
      36 ≤ rows.length ∧
      rows.Pairwise (fun a b => ∀ x ∈ a, x ∉ b) ∧
      ∀ r ∈ rows, ∃ p : Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27),
        Valid (point p.1 p.2) ∧ twiceArea (point p.1 p.2) = 2 * 27 ^ 2 - 9 * (27 - 1) ∧
        ∀ t : Bool × Bool × Bool,
          let v i := symm 27 t.1 t.2.1 t.2.2 (point p.1 p.2 i)
          (∑ i : Fin 27, 2 ^ (ecode 27 (v i) (v (nextVertex i)) % 61)) % 2305843009213693951 ∈ r := by
  refine checkBatches_sound batches_27 len_27 disj_27 ?_
  intro b hb
  simp only [batches_27, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact ok_batch_27_0
  · exact ok_batch_27_1
  · exact ok_batch_27_2
  · exact ok_batch_27_3
  · exact ok_batch_27_4

private def batch_28_0 : List ((List ℕ × List ℕ) × List ℕ) := [
  (([2, 3, 4, 13, 5, 16, 6, 20, 11, 22, 15, 23, 18, 24, 17, 21, 8, 10, 19, 12, 9, 14, 7, 1, 0, 25, 27, 26], [1, 3, 4, 12, 5, 15, 6, 19, 9, 21, 13, 22, 16, 23, 17, 20, 8, 11, 24, 14, 10, 18, 7, 2, 26, 27, 25, 0]), [1203223092273947921, 1378117991611835721, 437496278036850689, 484179511527673885, 1315065110066980431, 1182802349652060570, 74946132467810848, 1408018257057218898]),
  (([2, 3, 4, 13, 5, 16, 6, 20, 11, 22, 15, 23, 18, 24, 17, 21, 8, 19, 10, 12, 9, 14, 7, 1, 0, 25, 27, 26], [1, 3, 4, 12, 5, 15, 6, 19, 9, 21, 13, 22, 16, 23, 17, 20, 8, 24, 11, 14, 10, 18, 7, 2, 26, 27, 25, 0]), [1194347834414540305, 1364605131145422153, 437214803063810057, 484180611037335577, 1315065110083298891, 1180550618557843868, 72553597380362784, 1408018325775655250]),
  (([2, 3, 4, 15, 7, 18, 10, 20, 11, 22, 13, 23, 16, 24, 19, 12, 17, 6, 21, 9, 14, 8, 5, 1, 0, 25, 27, 26], [1, 3, 4, 11, 6, 16, 9, 18, 10, 22, 12, 23, 15, 24, 20, 17, 19, 13, 21, 8, 14, 7, 5, 2, 26, 27, 25, 0]), [342445168822324519, 1802052953907053714, 1500311937158894080, 1743090427930669475, 1605678098421017808, 12600903791428625, 185326052734066702, 193322732559073540]),
  (([2, 3, 22, 20, 14, 19, 9, 21, 17, 18, 13, 16, 24, 10, 23, 5, 11, 6, 15, 8, 12, 7, 4, 1, 0, 25, 27, 26], [1, 3, 21, 18, 13, 17, 6, 19, 14, 15, 8, 12, 23, 10, 22, 5, 16, 7, 24, 11, 20, 9, 4, 2, 26, 27, 25, 0]), [2268888300561618, 610539158033217761, 1247548883384406947, 450830429411772512, 92636716167546086, 758487401975911824, 80975801662852192, 654574065013790272]),
  (([2, 3, 23, 16, 20, 21, 12, 19, 24, 5, 7, 14, 9, 17, 11, 22, 10, 18, 8, 13, 6, 15, 4, 1, 0, 25, 27, 26], [1, 3, 22, 13, 18, 19, 6, 16, 23, 5, 8, 14, 10, 17, 12, 24, 11, 20, 9, 15, 7, 21, 4, 2, 26, 27, 25, 0]), [402592805914413129, 2113328423172048459, 1442499861936100354, 450491643456694551, 1253132438568347449, 740845096346149413, 207027594859941956, 196226601871847682]),
  (([2, 3, 22, 5, 23, 14, 19, 20, 18, 21, 24, 8, 17, 7, 13, 6, 10, 15, 12, 16, 11, 9, 4, 1, 0, 25, 27, 26], [1, 3, 21, 5, 22, 9, 16, 17, 12, 19, 23, 8, 18, 7, 14, 6, 11, 20, 15, 24, 13, 10, 4, 2, 26, 27, 25, 0]), [335549255246251361, 289371470696686753, 167276036180972550, 586674129059762192, 109231644155800786, 1324166146763168948, 1390373155255969556, 399304759353836097]),
  (([2, 3, 20, 14, 10, 15, 23, 18, 24, 13, 17, 16, 9, 22, 11, 21, 6, 8, 19, 5, 12, 7, 4, 1, 0, 25, 27, 26], [1, 3, 19, 12, 7, 13, 22, 18, 23, 14, 17, 16, 10, 21, 11, 20, 6, 9, 24, 5, 15, 8, 4, 2, 26, 27, 25, 0]), [15495512676144772, 1344409708774049066, 1190137797459056644, 1156902364386481411, 2130783787591844892, 1806084720711360070, 651204577940882471, 2136348620240208064]),
  (([2, 3, 17, 4, 22, 12, 19, 15, 18, 20, 24, 14, 23, 7, 6, 11, 21, 10, 16, 9, 13, 8, 5, 1, 0, 25, 27, 26], [1, 3, 16, 4, 21, 8, 17, 10, 15, 18, 23, 14, 22, 7, 6, 13, 24, 12, 19, 11, 20, 9, 5, 2, 26, 27, 25, 0]), [848944479708137754, 131200341753734223, 1283844917700894892, 504603831158488084, 252906994842996617, 1788194658757985351, 1245793678726320176, 75638707919339843])
]

private lemma ok_batch_28_0 : batch_28_0.all (checkEntry 28 1325) = true := by decide +kernel

private def batch_28_1 : List ((List ℕ × List ℕ) × List ℕ) := [
  (([2, 3, 16, 4, 20, 11, 21, 18, 23, 19, 10, 24, 13, 14, 7, 9, 15, 8, 17, 6, 12, 22, 5, 1, 0, 25, 27, 26], [1, 3, 15, 4, 19, 9, 20, 16, 22, 17, 6, 23, 13, 14, 8, 11, 18, 10, 24, 7, 12, 21, 5, 2, 26, 27, 25, 0]), [1342041602860881, 695830997689828947, 1495378179838583105, 1792790036459273218, 1266655065381672009, 288305333963756040, 507150384792822224, 1235581047487352849]),
  (([2, 3, 16, 4, 20, 11, 21, 18, 23, 19, 10, 24, 14, 7, 9, 15, 8, 17, 6, 12, 13, 22, 5, 1, 0, 25, 27, 26], [1, 3, 15, 4, 19, 9, 20, 16, 22, 17, 6, 23, 14, 8, 11, 18, 10, 24, 7, 12, 13, 21, 5, 2, 26, 27, 25, 0]), [1323899660875761, 695821926718770867, 1531406976522002753, 639842143439078403, 131747959150089289, 324334130575872520, 508276277720203728, 226773631981539345]),
  (([2, 3, 16, 10, 17, 5, 20, 11, 23, 18, 24, 22, 13, 21, 7, 6, 19, 12, 15, 8, 14, 9, 4, 1, 0, 25, 27, 26], [1, 3, 15, 8, 16, 5, 19, 9, 22, 11, 24, 21, 13, 20, 7, 6, 23, 14, 18, 12, 17, 10, 4, 2, 26, 27, 25, 0]), [1338145517468720705, 190996309147733105, 761919317246758990, 549547611669977636, 721993838219117641, 1298216539549555720, 998148287616353536, 469970319621775550]),
  (([2, 3, 16, 4, 19, 10, 21, 14, 22, 13, 24, 18, 23, 12, 17, 20, 6, 7, 11, 9, 15, 8, 5, 1, 0, 25, 27, 26], [1, 3, 15, 4, 18, 8, 20, 12, 21, 10, 23, 16, 22, 13, 17, 19, 6, 7, 14, 11, 24, 9, 5, 2, 26, 27, 25, 0]), [110423579451524869, 102016584465286373, 1243042453928565929, 432421205554805254, 162156817355024421, 1731864032367028596, 1558969535519015112, 510467111697203330]),
  (([2, 3, 16, 4, 19, 9, 22, 18, 23, 17, 24, 21, 14, 13, 10, 12, 20, 6, 15, 8, 11, 7, 5, 1, 0, 25, 27, 26], [1, 3, 15, 4, 18, 7, 21, 16, 22, 9, 24, 20, 14, 13, 11, 12, 19, 6, 23, 10, 17, 8, 5, 2, 26, 27, 25, 0]), [306332818958124865, 308564586398160193, 1337616525301126196, 1009984787140598149, 1244702808914740552, 1192189569462940694, 362980946133566672, 1447209665878050842]),
  (([2, 3, 15, 4, 21, 14, 22, 17, 11, 24, 19, 16, 18, 12, 23, 7, 20, 10, 9, 6, 8, 13, 5, 1, 0, 25, 27, 26], [1, 3, 14, 4, 20, 12, 21, 15, 8, 23, 19, 17, 18, 13, 22, 7, 24, 11, 10, 6, 9, 16, 5, 2, 26, 27, 25, 0]), [81193717227595937, 23834128072110739, 2093682629191684232, 576540637240653712, 1486540513175293336, 1730740089359828418, 414765483023463428, 497632366270939780]),
  (([2, 3, 15, 4, 21, 14, 22, 17, 11, 24, 19, 16, 18, 12, 23, 7, 20, 10, 6, 9, 8, 13, 5, 1, 0, 25, 27, 26], [1, 3, 14, 4, 20, 12, 21, 15, 8, 23, 19, 17, 18, 13, 22, 7, 24, 11, 6, 10, 9, 16, 5, 2, 26, 27, 25, 0]), [153251310724459681, 166823690045289107, 2093647444870058120, 432425449701669136, 1486540650616327064, 1451446543752234434, 414765483040243716, 641835515277017732]),
  (([2, 3, 14, 4, 19, 11, 20, 10, 17, 22, 13, 24, 16, 9, 8, 18, 7, 12, 15, 6, 23, 21, 5, 1, 0, 25, 27, 26], [1, 3, 13, 4, 18, 9, 19, 6, 15, 21, 7, 24, 17, 12, 11, 22, 10, 14, 16, 8, 23, 20, 5, 2, 26, 27, 25, 0]), [180566236801926873, 9094624333926353, 1101737624299131905, 1036439958056868096, 1192522246944724166, 1411034195963827298, 649823677410197842, 365532663240690772])
]

private lemma ok_batch_28_1 : batch_28_1.all (checkEntry 28 1325) = true := by decide +kernel

private def batch_28_2 : List ((List ℕ × List ℕ) × List ℕ) := [
  (([2, 3, 13, 21, 12, 17, 18, 22, 20, 15, 23, 4, 19, 6, 24, 7, 16, 10, 14, 9, 11, 8, 5, 1, 0, 25, 27, 26], [1, 3, 12, 19, 8, 14, 15, 20, 17, 10, 21, 4, 18, 6, 23, 7, 24, 13, 22, 11, 16, 9, 5, 2, 26, 27, 25, 0]), [505083075481847972, 145511869028732195, 1231209498587140113, 1612472487847924000, 1225545176281701833, 1156589722902603077, 1836836506406764742, 1519376653588915732]),
  (([2, 3, 13, 21, 12, 17, 18, 22, 15, 20, 23, 4, 19, 5, 24, 7, 16, 10, 14, 9, 11, 8, 6, 1, 0, 25, 27, 26], [1, 3, 12, 19, 8, 14, 15, 20, 10, 17, 21, 4, 18, 5, 23, 7, 24, 13, 22, 11, 16, 9, 6, 2, 26, 27, 25, 0]), [364336516694059107, 1876011222236376353, 1593749268669992977, 1612469739135967776, 1225615578849774925, 1166014805295375941, 1255876492390319300, 1239115538082588432]),
  (([2, 3, 13, 21, 12, 18, 17, 22, 20, 15, 23, 4, 19, 6, 24, 7, 16, 10, 14, 9, 11, 8, 5, 1, 0, 25, 27, 26], [1, 3, 12, 19, 8, 15, 14, 20, 17, 10, 21, 4, 18, 6, 23, 7, 24, 13, 22, 11, 16, 9, 5, 2, 26, 27, 25, 0]), [505080876456499380, 147763664546958627, 1231211689020461137, 1612470426263638304, 1225542977258479049, 3668226887787845, 1836836523318200514, 1807607029656741524]),
  (([2, 3, 13, 21, 12, 18, 17, 22, 15, 20, 23, 4, 19, 5, 24, 7, 16, 10, 14, 9, 11, 8, 6, 1, 0, 25, 27, 26], [1, 3, 12, 19, 8, 15, 14, 20, 10, 17, 21, 4, 18, 5, 23, 7, 24, 13, 22, 11, 16, 9, 6, 2, 26, 27, 25, 0]), [364334317668710515, 1878263017754602785, 1593751459103314001, 1612467677551682080, 1225613379826552141, 13093309280560709, 1255876509301755072, 1527345914150414224]),
  (([2, 3, 14, 4, 17, 5, 19, 20, 12, 21, 16, 22, 6, 24, 9, 23, 8, 15, 11, 13, 10, 18, 7, 1, 0, 25, 27, 26], [1, 3, 13, 4, 16, 5, 18, 19, 10, 20, 14, 21, 6, 23, 9, 24, 8, 17, 12, 15, 11, 22, 7, 2, 26, 27, 25, 0]), [599486875139394113, 1734945790049756689, 2035596816662663186, 2170952389227221984, 1230047598142998069, 1307196344947084121, 667243454699159560, 390547633374528549]),
  (([2, 3, 14, 4, 17, 5, 19, 20, 12, 21, 16, 22, 6, 24, 9, 23, 8, 15, 11, 13, 18, 10, 7, 1, 0, 25, 27, 26], [1, 3, 13, 4, 16, 5, 18, 19, 10, 20, 14, 21, 6, 23, 9, 24, 8, 17, 12, 15, 22, 11, 7, 2, 26, 27, 25, 0]), [594965820781709889, 1734664332285421073, 2044604015774797858, 2206981254964351968, 1226669898557736501, 1167584756498598297, 667243043456040964, 382103384073208621]),
  (([2, 3, 14, 4, 17, 5, 19, 12, 20, 21, 16, 22, 6, 24, 9, 23, 8, 15, 11, 13, 10, 18, 7, 1, 0, 25, 27, 26], [1, 3, 13, 4, 16, 5, 18, 10, 19, 20, 14, 21, 6, 23, 9, 24, 8, 17, 12, 15, 11, 22, 7, 2, 26, 27, 25, 0]), [23307533388171841, 1734946064928711937, 306214564047360002, 2161945189972743136, 1228921152779503157, 1307196345081301847, 90923439869411336, 382666333959537701]),
  (([2, 3, 14, 4, 17, 5, 19, 12, 20, 21, 16, 22, 6, 24, 9, 23, 8, 15, 11, 13, 18, 10, 7, 1, 0, 25, 27, 26], [1, 3, 13, 4, 16, 5, 18, 10, 19, 20, 14, 21, 6, 23, 9, 24, 8, 17, 12, 15, 22, 11, 7, 2, 26, 27, 25, 0]), [18786479030487617, 1734664607164376321, 315221763159494674, 2197974055709873120, 1225543453194241589, 1167584756632816023, 90923028626292740, 374222084658217773])
]

private lemma ok_batch_28_2 : batch_28_2.all (checkEntry 28 1325) = true := by decide +kernel

private def batch_28_3 : List ((List ℕ × List ℕ) × List ℕ) := [
  (([2, 3, 16, 7, 17, 14, 18, 23, 12, 24, 20, 19, 8, 22, 6, 13, 5, 21, 10, 15, 11, 9, 4, 1, 0, 25, 27, 26], [1, 3, 15, 7, 16, 12, 17, 21, 9, 22, 19, 18, 8, 23, 6, 14, 5, 24, 11, 20, 13, 10, 4, 2, 26, 27, 25, 0]), [148738892783256903, 906382492004061058, 764529762566804500, 1453643305863933452, 237592442365940754, 1175586970452501200, 658243552740798740, 664850217255430305]),
  (([2, 3, 13, 4, 16, 5, 6, 20, 11, 22, 15, 23, 18, 24, 17, 21, 8, 10, 19, 12, 9, 14, 7, 1, 0, 25, 27, 26], [1, 3, 12, 4, 15, 5, 6, 19, 9, 21, 13, 22, 16, 23, 17, 20, 8, 11, 24, 14, 10, 18, 7, 2, 26, 27, 25, 0]), [1455433527628735761, 1504227607335478601, 437601831155197953, 479816922119082267, 1315068408601863886, 1182802351262674198, 1234623027908968992, 257348552331264338]),
  (([2, 3, 13, 4, 16, 5, 6, 20, 11, 22, 15, 23, 18, 24, 17, 21, 8, 19, 10, 12, 9, 14, 7, 1, 0, 25, 27, 26], [1, 3, 12, 4, 15, 5, 6, 19, 9, 21, 13, 22, 16, 23, 17, 20, 8, 24, 11, 14, 10, 18, 7, 2, 26, 27, 25, 0]), [1446558269769328145, 1490714746869065033, 437320356182157321, 479818021628743959, 1315068408618182346, 1180550620168457496, 1232230492821520928, 257348621049700690]),
  (([2, 3, 13, 4, 16, 5, 20, 11, 22, 15, 23, 18, 24, 17, 21, 8, 10, 19, 12, 9, 14, 7, 6, 1, 0, 25, 27, 26], [1, 3, 12, 4, 15, 5, 19, 9, 21, 13, 22, 16, 23, 17, 20, 8, 11, 24, 14, 10, 18, 7, 6, 2, 26, 27, 25, 0]), [1780809795956188433, 531441291696940361, 1594886197900814336, 479676150002569755, 1333083837903496786, 1173796251524279446, 1248134925195420192, 117739162889257298]),
  (([2, 3, 13, 4, 16, 5, 20, 11, 22, 15, 23, 18, 24, 17, 21, 8, 19, 10, 12, 9, 14, 7, 6, 1, 0, 25, 27, 26], [1, 3, 12, 4, 15, 5, 19, 9, 21, 13, 22, 16, 23, 17, 20, 8, 24, 11, 14, 10, 18, 7, 6, 2, 26, 27, 25, 0]), [1771934538096780817, 517928431230526793, 1594604722927773704, 479677249512231447, 1333083837919815246, 1171544520430062744, 1245742390107972128, 117739231607693650]),
  (([2, 3, 10, 16, 12, 15, 18, 19, 22, 20, 24, 11, 23, 17, 4, 21, 6, 14, 8, 13, 9, 7, 5, 1, 0, 25, 27, 26], [1, 3, 9, 14, 7, 12, 16, 17, 19, 18, 23, 11, 22, 15, 4, 20, 6, 21, 10, 24, 13, 8, 5, 2, 26, 27, 25, 0]), [847538859272738497, 347006295003639122, 1021228178641523200, 799589156845146825, 1157463116479745052, 1914698518738647116, 1265934812697622574, 653447500526436608]),
  (([2, 3, 11, 4, 14, 5, 6, 22, 17, 21, 24, 13, 18, 16, 20, 23, 9, 15, 8, 10, 19, 12, 7, 1, 0, 25, 27, 26], [1, 3, 10, 4, 13, 5, 6, 21, 12, 19, 23, 15, 18, 17, 20, 22, 9, 16, 8, 11, 24, 14, 7, 2, 26, 27, 25, 0]), [1459239275089401421, 22842509759698219, 369825701641261197, 721879653617768649, 108096014746527978, 165050931564651825, 847526665948258576, 1842397829560614912]),
  (([2, 3, 11, 4, 14, 5, 6, 22, 17, 21, 24, 13, 18, 16, 20, 23, 9, 15, 8, 19, 10, 12, 7, 1, 0, 25, 27, 26], [1, 3, 10, 4, 13, 5, 6, 21, 12, 19, 23, 15, 18, 17, 20, 22, 9, 16, 8, 24, 11, 14, 7, 2, 26, 27, 25, 0]), [1450364017229993805, 9329649293284651, 369544226668220565, 721880753127430341, 108096014762846438, 162799200470435123, 845134130860810512, 1842397898279051264])
]

private lemma ok_batch_28_3 : batch_28_3.all (checkEntry 28 1325) = true := by decide +kernel

private def batch_28_4 : List ((List ℕ × List ℕ) × List ℕ) := [
  (([2, 3, 11, 4, 14, 5, 22, 17, 21, 24, 13, 18, 16, 20, 23, 9, 15, 8, 10, 19, 12, 7, 6, 1, 0, 25, 27, 26], [1, 3, 10, 4, 13, 5, 21, 12, 19, 23, 15, 18, 17, 20, 22, 9, 16, 8, 11, 24, 14, 7, 6, 2, 26, 27, 25, 0]), [1487377968094287437, 1207280415673570602, 1540620867268202636, 721738778422041801, 108097045538678895, 156044832358933681, 861038555718574352, 693989820169011200]),
  (([2, 3, 11, 4, 14, 5, 22, 17, 21, 24, 13, 18, 16, 20, 23, 9, 15, 8, 19, 10, 12, 7, 6, 1, 0, 25, 27, 26], [1, 3, 10, 4, 13, 5, 21, 12, 19, 23, 15, 18, 17, 20, 22, 9, 16, 8, 24, 11, 14, 7, 6, 2, 26, 27, 25, 0]), [1478502710234879821, 1193767555207157034, 1540339392295162004, 721739877931703493, 108097045554997355, 153793101264716979, 858646020631126288, 693989888887447552]),
  (([2, 7, 22, 19, 12, 18, 16, 20, 14, 21, 24, 11, 23, 9, 17, 8, 13, 6, 15, 4, 5, 10, 3, 1, 0, 25, 27, 26], [1, 8, 22, 17, 11, 16, 13, 18, 5, 20, 24, 12, 23, 10, 19, 9, 15, 7, 21, 4, 6, 14, 3, 2, 26, 27, 25, 0]), [938174810553672715, 1371958524832335042, 472083255865201666, 396590009413149829, 1234549935201027740, 1152994574415902856, 1707850763949592716, 829404942187167812]),
  (([2, 3, 16, 12, 15, 18, 19, 22, 20, 24, 11, 23, 17, 10, 4, 21, 6, 14, 8, 13, 9, 7, 5, 1, 0, 25, 27, 26], [1, 3, 14, 7, 12, 16, 17, 19, 18, 23, 11, 22, 15, 9, 4, 20, 6, 21, 10, 24, 13, 8, 5, 2, 26, 27, 25, 0]), [847257349668247233, 347991457355066642, 1029742796687045120, 1087678799803994793, 1157449922338229276, 2201803544722550860, 1301968042072504366, 649506851120726528]),
  (([2, 3, 5, 15, 21, 16, 9, 24, 20, 13, 23, 4, 19, 22, 8, 17, 7, 18, 12, 14, 11, 10, 6, 1, 0, 25, 27, 26], [1, 3, 4, 13, 18, 14, 8, 24, 21, 16, 23, 9, 20, 22, 7, 17, 6, 19, 12, 15, 11, 10, 5, 2, 26, 27, 25, 0]), [651920362556103313, 5035234995371010, 299557154745504278, 1308643766726366225, 1307287020839814408, 1667616194926173251, 1419347758129774852, 405748317850272457]),
  (([2, 3, 5, 15, 21, 16, 9, 24, 20, 13, 23, 4, 19, 22, 8, 17, 7, 18, 12, 14, 10, 11, 6, 1, 0, 25, 27, 26], [1, 3, 4, 13, 18, 14, 8, 24, 21, 16, 23, 9, 20, 22, 7, 17, 6, 19, 12, 15, 10, 11, 5, 2, 26, 27, 25, 0]), [652069896137478793, 5052689743506434, 299548358652809750, 156848161959253010, 1307287021376685324, 1667686563670346821, 1419339099542814948, 1558670097334960777]),
  (([2, 3, 20, 5, 23, 10, 24, 7, 12, 19, 14, 22, 11, 21, 18, 4, 13, 16, 8, 15, 9, 17, 6, 1, 0, 25, 27, 26], [1, 3, 11, 4, 21, 7, 22, 6, 12, 20, 13, 24, 14, 23, 19, 8, 15, 17, 10, 16, 9, 18, 5, 2, 26, 27, 25, 0]), [1806519807353945545, 906082333021594885, 518521669297393934, 1303071525469771278, 1874632799219471926, 1304233546764125224, 110083413848256514, 230296661893764352]),
  (([2, 3, 5, 18, 12, 7, 16, 9, 20, 10, 22, 13, 24, 23, 19, 4, 17, 14, 21, 8, 11, 15, 6, 1, 0, 25, 27, 26], [1, 3, 4, 15, 10, 6, 14, 8, 18, 9, 22, 12, 24, 23, 20, 13, 19, 17, 21, 7, 11, 16, 5, 2, 26, 27, 25, 0]), [1914345133839584967, 1225277554865641549, 722901241683863556, 486873517833327247, 491073375075313768, 1177445983861482580, 114436639431627848, 73325883097721025])
]

private lemma ok_batch_28_4 : batch_28_4.all (checkEntry 28 1325) = true := by decide +kernel

private def batch_28_5 : List ((List ℕ × List ℕ) × List ℕ) := [
  (([2, 3, 5, 18, 12, 7, 16, 9, 20, 10, 22, 13, 24, 23, 19, 4, 17, 14, 21, 8, 15, 11, 6, 1, 0, 25, 27, 26], [1, 3, 4, 15, 10, 6, 14, 8, 18, 9, 22, 12, 24, 23, 20, 13, 19, 17, 21, 7, 16, 11, 5, 2, 26, 27, 25, 0]), [1914468277262847687, 1225277554866559025, 722901237422970884, 488968087484240527, 491073375075215467, 1177498757198390356, 114432378824101960, 74452057882403009]),
  (([2, 3, 22, 5, 15, 16, 7, 20, 8, 10, 14, 11, 18, 21, 23, 9, 24, 12, 19, 13, 4, 17, 6, 1, 0, 25, 27, 26], [1, 3, 12, 4, 13, 14, 6, 18, 7, 10, 15, 11, 20, 22, 23, 8, 24, 17, 21, 16, 9, 19, 5, 2, 26, 27, 25, 0]), [1158160306535407238, 288264638381436237, 388087111687149800, 1603359979968926080, 1190536445029698570, 360727845058254876, 1482452295212744712, 1303169790174380576]),
  (([2, 3, 22, 5, 15, 16, 7, 20, 8, 18, 21, 23, 9, 24, 12, 19, 13, 4, 17, 10, 14, 11, 6, 1, 0, 25, 27, 26], [1, 3, 12, 4, 13, 14, 6, 18, 7, 20, 22, 23, 8, 24, 17, 21, 16, 9, 19, 10, 15, 11, 5, 2, 26, 27, 25, 0]), [1085698092755328645, 104613778304349, 316020859264110824, 1641629616040841600, 1334616448565697550, 360525534918773788, 329794261079703561, 1406751756970181216]),
  (([2, 3, 22, 5, 13, 20, 10, 16, 11, 24, 21, 14, 17, 4, 19, 12, 23, 9, 8, 18, 7, 15, 6, 1, 0, 25, 27, 26], [1, 3, 12, 4, 11, 16, 9, 14, 10, 24, 22, 19, 20, 13, 21, 17, 23, 8, 7, 18, 6, 15, 5, 2, 26, 27, 25, 0]), [590381729496963405, 1194669124317398177, 1465436974513393954, 780288982841005696, 225279701952992555, 1802146095028110631, 1594747352606134528, 97348680875000322]),
  (([2, 3, 22, 5, 13, 20, 10, 16, 11, 24, 21, 14, 17, 4, 19, 12, 23, 9, 18, 8, 15, 7, 6, 1, 0, 25, 27, 26], [1, 3, 12, 4, 11, 16, 9, 14, 10, 24, 22, 19, 20, 13, 21, 17, 23, 8, 18, 7, 15, 6, 5, 2, 26, 27, 25, 0]), [590380767356950865, 614267756699756705, 1456500143994507616, 779444557894227584, 162510782146467115, 2090376058862961943, 1594738543628275840, 1250252490216719106]),
  (([2, 3, 22, 5, 12, 7, 21, 10, 23, 9, 18, 8, 15, 24, 16, 20, 17, 4, 19, 13, 14, 11, 6, 1, 0, 25, 27, 26], [1, 3, 12, 4, 10, 6, 19, 9, 23, 8, 18, 7, 16, 24, 17, 22, 20, 13, 21, 14, 15, 11, 5, 2, 26, 27, 25, 0]), [734671821988337217, 93191861684032613, 654269781139132928, 743863141846388756, 93453947507999917, 1441365119606127958, 421558670288356485, 402731594537460630]),
  (([2, 3, 22, 5, 11, 7, 21, 9, 18, 8, 10, 14, 23, 12, 24, 16, 15, 20, 17, 4, 19, 13, 6, 1, 0, 25, 27, 26], [1, 3, 12, 4, 9, 6, 19, 8, 18, 7, 10, 15, 23, 11, 24, 17, 16, 22, 20, 13, 21, 14, 5, 2, 26, 27, 25, 0]), [729974793675637843, 38955598751089906, 363787539909780482, 1605658492683849728, 1244120863944347819, 1765559454887213144, 475576473932350724, 1231043267158307858]),
  (([2, 3, 12, 5, 19, 10, 17, 11, 7, 22, 14, 24, 23, 18, 16, 13, 4, 15, 8, 21, 9, 20, 6, 1, 0, 25, 27, 26], [1, 3, 7, 4, 15, 8, 14, 9, 6, 22, 13, 24, 23, 19, 18, 16, 11, 17, 12, 21, 10, 20, 5, 2, 26, 27, 25, 0]), [1190178481028304965, 598221331909106289, 723586412947087896, 1586993268066015292, 6764824967203867, 315891178937845273, 2056494883142664712, 650952394682942756])
]

private lemma ok_batch_28_5 : batch_28_5.all (checkEntry 28 1325) = true := by decide +kernel

private def batch_28_6 : List ((List ℕ × List ℕ) × List ℕ) := [
  (([2, 3, 24, 5, 11, 20, 7, 8, 10, 19, 21, 12, 22, 17, 23, 16, 4, 15, 18, 14, 9, 13, 6, 1, 0, 25, 27, 26], [1, 3, 13, 4, 9, 16, 6, 7, 10, 21, 22, 12, 23, 17, 24, 19, 8, 18, 20, 15, 11, 14, 5, 2, 26, 27, 25, 0]), [586052977722484914, 599154153029198977, 304451554178193474, 2233866584022152714, 1301543256015408274, 1346791934935320732, 291051207739656260, 1235150681486762752]),
  (([2, 4, 19, 5, 8, 16, 9, 20, 10, 23, 18, 22, 14, 21, 24, 12, 11, 15, 7, 13, 6, 17, 3, 1, 0, 25, 27, 26], [1, 4, 18, 5, 9, 16, 10, 20, 11, 23, 14, 21, 6, 19, 24, 13, 12, 17, 8, 15, 7, 22, 3, 2, 26, 27, 25, 0]), [1165619779520779302, 1262200320959367239, 739273831478274729, 1734104466682061985, 693567607657390093, 1809744805871142937, 1894226607021019200, 88999970336425298]),
  (([2, 4, 12, 16, 17, 10, 18, 24, 13, 22, 5, 23, 6, 7, 19, 9, 21, 8, 11, 15, 20, 14, 3, 1, 0, 25, 27, 26], [1, 4, 11, 14, 15, 7, 16, 21, 12, 20, 5, 22, 6, 8, 19, 10, 23, 9, 13, 18, 24, 17, 3, 2, 26, 27, 25, 0]), [1226201300578011052, 328921728709306249, 112766767891617809, 1733922183423081624, 1153246015455635335, 1729410088639910952, 650389304241701168, 149323598285675932]),
  (([2, 4, 12, 16, 10, 17, 24, 18, 13, 22, 5, 23, 6, 7, 19, 9, 21, 8, 11, 20, 15, 14, 3, 1, 0, 25, 27, 26], [1, 4, 11, 14, 7, 15, 21, 16, 12, 20, 5, 22, 6, 8, 19, 10, 23, 9, 13, 24, 18, 17, 3, 2, 26, 27, 25, 0]), [1784602265061132, 770274183155290001, 1734062612270444560, 1754188373156837460, 1153246152876766729, 1657334902683260217, 650389303587455088, 149253229539598542]),
  (([2, 4, 8, 15, 5, 19, 12, 20, 13, 18, 24, 23, 17, 22, 14, 21, 6, 9, 10, 16, 11, 7, 3, 1, 0, 25, 27, 26], [1, 4, 7, 12, 5, 18, 10, 19, 9, 16, 23, 22, 17, 21, 14, 20, 6, 11, 13, 24, 15, 8, 3, 2, 26, 27, 25, 0]), [1444556527130167921, 253342498552821155, 2214698469716942858, 723015287499398277, 10995189446262089, 1307478275995899157, 89518251007609218, 652747927335502248]),
  (([2, 4, 8, 15, 5, 19, 12, 20, 13, 18, 24, 23, 17, 22, 14, 21, 6, 9, 16, 10, 11, 7, 3, 1, 0, 25, 27, 26], [1, 4, 7, 12, 5, 18, 10, 19, 9, 16, 23, 22, 17, 21, 14, 20, 6, 11, 24, 13, 15, 8, 3, 2, 26, 27, 25, 0]), [1444557626641796177, 253346888009397665, 2219193410690244616, 795072915888675717, 10995189848915013, 1307478275870077205, 89518251015489922, 365080226326413736]),
  (([2, 4, 8, 15, 5, 19, 12, 20, 13, 18, 24, 17, 23, 14, 22, 21, 6, 9, 10, 16, 11, 7, 3, 1, 0, 25, 27, 26], [1, 4, 7, 12, 5, 18, 10, 19, 9, 16, 23, 17, 22, 14, 21, 20, 6, 11, 13, 24, 15, 8, 3, 2, 26, 27, 25, 0]), [3404654969932338, 37169725037360515, 1039258966973255691, 723287967993700229, 1342934779307670856, 1343225598071442773, 89519247440249218, 652778163905266148]),
  (([2, 4, 8, 15, 5, 19, 12, 20, 13, 18, 24, 17, 23, 14, 22, 21, 6, 9, 16, 10, 11, 7, 3, 1, 0, 25, 27, 26], [1, 4, 7, 12, 5, 18, 10, 19, 9, 16, 23, 17, 22, 14, 21, 20, 6, 11, 24, 13, 15, 8, 3, 2, 26, 27, 25, 0]), [3405754481560594, 37174114493937025, 1043753907946557449, 795345596382977669, 1342934779710323780, 1343225597945620821, 89519247448129922, 365110462896177636])
]

private lemma ok_batch_28_6 : batch_28_6.all (checkEntry 28 1325) = true := by decide +kernel

private def batch_28_7 : List ((List ℕ × List ℕ) × List ℕ) := [
  (([2, 4, 15, 8, 5, 19, 12, 20, 13, 18, 24, 23, 17, 22, 14, 21, 6, 9, 10, 16, 11, 7, 3, 1, 0, 25, 27, 26], [1, 4, 12, 7, 5, 18, 10, 19, 9, 16, 23, 22, 17, 21, 14, 20, 6, 11, 13, 24, 15, 8, 3, 2, 26, 27, 25, 0]), [1443430077467774577, 252779479880054307, 2214699568691691534, 876137673755729029, 10995189446253929, 1307473880096871701, 161575020413913474, 364519750211240328]),
  (([2, 4, 15, 8, 5, 19, 12, 20, 13, 18, 24, 23, 17, 22, 14, 21, 6, 9, 16, 10, 11, 7, 3, 1, 0, 25, 27, 26], [1, 4, 12, 7, 5, 18, 10, 19, 9, 16, 23, 22, 17, 21, 14, 20, 6, 11, 24, 13, 15, 8, 3, 2, 26, 27, 25, 0]), [1443431176979402833, 252783869336630817, 2219194509664993292, 948195302145006469, 10995189848906853, 1307473879971049749, 161575020421794178, 76852049202151816]),
  (([2, 4, 15, 8, 5, 19, 12, 20, 13, 18, 24, 17, 23, 14, 22, 21, 6, 9, 10, 16, 11, 7, 3, 1, 0, 25, 27, 26], [1, 4, 12, 7, 5, 18, 10, 19, 9, 16, 23, 17, 22, 14, 21, 20, 6, 11, 13, 24, 15, 8, 3, 2, 26, 27, 25, 0]), [2278205307538994, 36606706364593667, 1039260065948004367, 876410354250030981, 1342934779307662696, 1343221202172415317, 161576016846553474, 364549986781004228]),
  (([2, 4, 15, 8, 5, 19, 12, 20, 13, 18, 24, 17, 23, 14, 22, 21, 6, 9, 16, 10, 11, 7, 3, 1, 0, 25, 27, 26], [1, 4, 12, 7, 5, 18, 10, 19, 9, 16, 23, 17, 22, 14, 21, 20, 6, 11, 24, 13, 15, 8, 3, 2, 26, 27, 25, 0]), [2279304819167250, 36611095821170177, 1043755006921306125, 948467982639308421, 1342934779710315620, 1343221202046593365, 161576016854434178, 76882285771915716]),
  (([2, 4, 17, 5, 22, 12, 19, 18, 15, 20, 24, 14, 23, 7, 6, 11, 21, 10, 16, 9, 13, 8, 3, 1, 0, 25, 27, 26], [1, 4, 16, 5, 21, 8, 17, 15, 10, 18, 23, 14, 22, 7, 6, 13, 24, 12, 19, 11, 20, 9, 3, 2, 26, 27, 25, 0]), [776184299904305305, 84615129318303389, 509788730572189884, 648980428031569972, 216877664983899911, 1860580455670416457, 93928255001710608, 97022005555609955])
]

private lemma ok_batch_28_7 : batch_28_7.all (checkEntry 28 1325) = true := by decide +kernel

private def batches_28 : List (List ((List ℕ × List ℕ) × List ℕ)) := [batch_28_0, batch_28_1, batch_28_2, batch_28_3, batch_28_4, batch_28_5, batch_28_6, batch_28_7]

private lemma disj_28 : rowsDisjoint (batches_28.flatten.map Prod.snd) = true := by decide +kernel

private lemma len_28 : 61 ≤ (batches_28.flatten.map Prod.snd).length := by decide

private lemma case_28 :
    ∃ rows : List (List ℕ),
      61 ≤ rows.length ∧
      rows.Pairwise (fun a b => ∀ x ∈ a, x ∉ b) ∧
      ∀ r ∈ rows, ∃ p : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28),
        Valid (point p.1 p.2) ∧ twiceArea (point p.1 p.2) = 2 * 28 ^ 2 - 9 * (28 - 1) ∧
        ∀ t : Bool × Bool × Bool,
          let v i := symm 28 t.1 t.2.1 t.2.2 (point p.1 p.2 i)
          (∑ i : Fin 28, 2 ^ (ecode 28 (v i) (v (nextVertex i)) % 61)) % 2305843009213693951 ∈ r := by
  refine checkBatches_sound batches_28 len_28 disj_28 ?_
  intro b hb
  simp only [batches_28, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_batch_28_0
  · exact ok_batch_28_1
  · exact ok_batch_28_2
  · exact ok_batch_28_3
  · exact ok_batch_28_4
  · exact ok_batch_28_5
  · exact ok_batch_28_6
  · exact ok_batch_28_7

end OMA.A288250H2

theorem OMA.solution : OMA.R_oeis_a288250_R1_H2_R1.H2 := by
  intro n hlo hhi
  interval_cases n
  · exact OMA.A288250H2.case_25
  · exact OMA.A288250H2.case_26
  · exact OMA.A288250H2.case_27
  · exact OMA.A288250H2.case_28
