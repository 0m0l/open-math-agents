import OMAStatements.S_mo_362996

open OMA.S_mo_362996

/-! ### Private Proof Helpers -/

/-! #### Part A: Laurent Polynomial (`LPoly`) Algebra -/

private theorem lpCoeff_foldl_shift (p : LPoly) (k a : Int) :
    p.foldl (fun acc term => if term.1 == k then acc + term.2 else acc) a = a + lpCoeff p k := by
  induction p generalizing a with
  | nil => simp [lpCoeff]
  | cons t ts ih =>
    simp only [List.foldl_cons, lpCoeff]
    by_cases h : (t.1 == k) = true
    · simp only [h, ↓reduceIte]
      rw [ih, ih (a := 0 + t.2)]
      omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [ih, ih (a := 0)]
      omega

private theorem lpCoeff_cons (t : Int × Int) (ts : LPoly) (k : Int) :
    lpCoeff (t :: ts) k = (if t.1 == k then t.2 else 0) + lpCoeff ts k := by
  unfold lpCoeff
  simp only [List.foldl_cons]
  by_cases h : (t.1 == k) = true
  · simp only [h, ↓reduceIte, Int.zero_add]
    exact lpCoeff_foldl_shift ts k t.2
  · simp only [h, Bool.false_eq_true, ↓reduceIte, Int.zero_add]

private theorem lpCoeff_append (p q : LPoly) (k : Int) :
    lpCoeff (p ++ q) k = lpCoeff p k + lpCoeff q k := by
  induction p with
  | nil => simp [lpCoeff]
  | cons t ts ih =>
    simp only [List.cons_append, lpCoeff_cons, ih]
    omega

private theorem lpCoeff_add (p q : LPoly) (k : Int) :
    lpCoeff (lpAdd p q) k = lpCoeff p k + lpCoeff q k :=
  lpCoeff_append p q k

private theorem lpCoeff_zero (k : Int) : lpCoeff lpZero k = 0 := rfl

private theorem lpCoeff_one (k : Int) : lpCoeff lpOne k = if k = 0 then 1 else 0 := by
  unfold lpOne
  rw [lpCoeff_cons]
  have hz : lpCoeff [] k = 0 := rfl
  rw [hz, Int.add_zero]
  by_cases h : k = 0
  · subst h; rfl
  · have hne : ((0 : Int) == k) = false := beq_false_of_ne (Ne.symm h)
    simp [h, hne]

private theorem lpCoeff_monom (e c k : Int) :
    lpCoeff (lpMonom e c) k = if e = k then c else 0 := by
  unfold lpMonom
  rw [lpCoeff_cons]
  have hz : lpCoeff [] k = 0 := rfl
  rw [hz, Int.add_zero]
  by_cases h : e = k
  · subst h; simp
  · have hne : (e == k) = false := beq_false_of_ne h
    simp [h, hne]

private theorem lpCoeff_neg (p : LPoly) (k : Int) :
    lpCoeff (lpNeg p) k = - lpCoeff p k := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    unfold lpNeg at ih ⊢
    simp only [List.map_cons, lpCoeff_cons, ih]
    by_cases h : (t.1 == k) = true
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; omega

private theorem lpCoeff_sub (p q : LPoly) (k : Int) :
    lpCoeff (lpSub p q) k = lpCoeff p k - lpCoeff q k := by
  unfold lpSub
  rw [lpCoeff_add, lpCoeff_neg]
  omega

private theorem lpCoeff_bar (p : LPoly) (k : Int) :
    lpCoeff (lpBar p) k = lpCoeff p (-k) := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    unfold lpBar at ih ⊢
    simp only [List.map_cons, lpCoeff_cons, ih]
    have hiff : ((-t.1 == k) = true) ↔ ((t.1 == -k) = true) := by
      simp only [beq_iff_eq]
      omega
    by_cases h : (-t.1 == k) = true
    · have h' : (t.1 == -k) = true := hiff.mp h
      simp [h, h']
    · have h' : (t.1 == -k) = false := by
        cases hc : (t.1 == -k)
        · rfl
        · exact absurd (hiff.mpr hc) h
      simp [h, h']

private theorem lpCoeff_map_shift (p : LPoly) (e c k : Int) :
    lpCoeff (p.map (fun t => (e + t.1, c * t.2))) k = c * lpCoeff p (k - e) := by
  induction p with
  | nil => simp [lpCoeff]
  | cons t ts ih =>
    simp only [List.map_cons, lpCoeff_cons, ih]
    have hiff : ((e + t.1 == k) = true) ↔ ((t.1 == k - e) = true) := by
      simp only [beq_iff_eq]
      omega
    by_cases h : (e + t.1 == k) = true
    · have h' : (t.1 == k - e) = true := hiff.mp h
      simp only [h, h', ↓reduceIte]
      rw [Int.mul_add]
    · have h' : (t.1 == k - e) = false := by
        cases hc : (t.1 == k - e)
        · rfl
        · exact absurd (hiff.mpr hc) h
      simp only [h, h', Bool.false_eq_true, ↓reduceIte, Int.zero_add]

private theorem lpCoeff_mul_cons_left (t : Int × Int) (ts q : LPoly) (k : Int) :
    lpCoeff (lpMul (t :: ts) q) k = t.2 * lpCoeff q (k - t.1) + lpCoeff (lpMul ts q) k := by
  unfold lpMul
  simp only [List.flatMap_cons, lpCoeff_append, lpCoeff_map_shift]

private theorem lpCoeff_mul_cons_right (p : LPoly) (t : Int × Int) (ts : LPoly) (k : Int) :
    lpCoeff (lpMul p (t :: ts)) k = lpCoeff p (k - t.1) * t.2 + lpCoeff (lpMul p ts) k := by
  induction p with
  | nil => simp [lpMul, lpCoeff]
  | cons u us ih =>
    rw [lpCoeff_mul_cons_left, lpCoeff_mul_cons_left, lpCoeff_cons, lpCoeff_cons, ih]
    have hiff : ((t.1 == k - u.1) = true) ↔ ((u.1 == k - t.1) = true) := by
      simp only [beq_iff_eq]
      omega
    by_cases h : (t.1 == k - u.1) = true
    · have h' : (u.1 == k - t.1) = true := hiff.mp h
      simp only [h, h', ↓reduceIte]
      rw [Int.mul_add, Int.add_mul]
      omega
    · have h' : (u.1 == k - t.1) = false := by
        cases hc : (u.1 == k - t.1)
        · rfl
        · exact absurd (hiff.mpr hc) h
      simp only [h, h', Bool.false_eq_true, ↓reduceIte, Int.zero_add]
      omega

private theorem lpEq_refl (p : LPoly) : lpEq p p := fun _ => rfl
private theorem lpEq_symm {p q : LPoly} (h : lpEq p q) : lpEq q p := fun k => (h k).symm
private theorem lpEq_trans {p q r : LPoly} (h1 : lpEq p q) (h2 : lpEq q r) : lpEq p r :=
  fun k => (h1 k).trans (h2 k)

private theorem lpAdd_congr {p₁ p₂ q₁ q₂ : LPoly} (hp : lpEq p₁ p₂) (hq : lpEq q₁ q₂) :
    lpEq (lpAdd p₁ q₁) (lpAdd p₂ q₂) := fun k => by
  rw [lpCoeff_add, lpCoeff_add, hp k, hq k]

private theorem lpSub_congr {p₁ p₂ q₁ q₂ : LPoly} (hp : lpEq p₁ p₂) (hq : lpEq q₁ q₂) :
    lpEq (lpSub p₁ q₁) (lpSub p₂ q₂) := fun k => by
  rw [lpCoeff_sub, lpCoeff_sub, hp k, hq k]

private theorem lpBar_congr {p q : LPoly} (h : lpEq p q) : lpEq (lpBar p) (lpBar q) := fun k => by
  rw [lpCoeff_bar, lpCoeff_bar, h (-k)]

private theorem lpMul_congr_right (p : LPoly) {q₁ q₂ : LPoly} (hq : lpEq q₁ q₂) :
    lpEq (lpMul p q₁) (lpMul p q₂) := by
  induction p with
  | nil => exact lpEq_refl _
  | cons t ts ih =>
    intro k
    rw [lpCoeff_mul_cons_left, lpCoeff_mul_cons_left, hq (k - t.1), ih k]

private theorem lpMul_comm (p q : LPoly) : lpEq (lpMul p q) (lpMul q p) := by
  induction p with
  | nil =>
    intro k
    simp [lpMul, lpCoeff]
    induction q with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.flatMap_cons, List.nil_append]
      exact ih
  | cons t ts ih =>
    intro k
    rw [lpCoeff_mul_cons_left, lpCoeff_mul_cons_right, ih k, Int.mul_comm]

private theorem lpMul_congr {p₁ p₂ q₁ q₂ : LPoly} (hp : lpEq p₁ p₂) (hq : lpEq q₁ q₂) :
    lpEq (lpMul p₁ q₁) (lpMul p₂ q₂) :=
  lpEq_trans (lpMul_congr_right p₁ hq)
    (lpEq_trans (lpMul_comm p₁ q₂) (lpEq_trans (lpMul_congr_right q₂ hp) (lpMul_comm q₂ p₂)))

private theorem lpMul_add_left (p q r : LPoly) :
    lpEq (lpMul (lpAdd p q) r) (lpAdd (lpMul p r) (lpMul q r)) := by
  intro k
  unfold lpMul lpAdd
  rw [List.flatMap_append, lpCoeff_append]

private theorem lpMul_add_right (p q r : LPoly) :
    lpEq (lpMul p (lpAdd q r)) (lpAdd (lpMul p q) (lpMul p r)) :=
  lpEq_trans (lpMul_comm p (lpAdd q r))
    (lpEq_trans (lpMul_add_left q r p) (lpAdd_congr (lpMul_comm q p) (lpMul_comm r p)))

private theorem lpCoeff_mul_map_shift (q r : LPoly) (e c k : Int) :
    lpCoeff (lpMul (q.map (fun t => (e + t.1, c * t.2))) r) k = c * lpCoeff (lpMul q r) (k - e) := by
  induction q with
  | nil => simp [lpMul, lpCoeff]
  | cons u us ih =>
    simp only [List.map_cons, lpCoeff_mul_cons_left, ih]
    have hsub : k - (e + u.1) = (k - e) - u.1 := by omega
    rw [hsub, Int.mul_add, Int.mul_assoc]

private theorem lpMul_assoc (p q r : LPoly) :
    lpEq (lpMul (lpMul p q) r) (lpMul p (lpMul q r)) := by
  induction p with
  | nil => intro k; rfl
  | cons t ts ih =>
    intro k
    have hsplit : lpMul (t :: ts) q = q.map (fun u => (t.1 + u.1, t.2 * u.2)) ++ lpMul ts q := rfl
    rw [hsplit]
    have hadd := lpMul_add_left (q.map (fun u => (t.1 + u.1, t.2 * u.2))) (lpMul ts q) r k
    unfold lpAdd at hadd
    rw [hadd, lpCoeff_append, lpCoeff_mul_map_shift, lpCoeff_mul_cons_left, ih k]

private theorem lpCoeff_mul_monom (e c : Int) (p : LPoly) (k : Int) :
    lpCoeff (lpMul (lpMonom e c) p) k = c * lpCoeff p (k - e) := by
  unfold lpMonom
  rw [lpCoeff_mul_cons_left]
  have hz : lpCoeff (lpMul [] p) k = 0 := rfl
  rw [hz, Int.add_zero]

private theorem lpMul_one_left (p : LPoly) : lpEq (lpMul lpOne p) p := fun k => by
  have h := lpCoeff_mul_monom 0 1 p k
  dsimp only [lpOne, lpMonom] at h ⊢
  rw [h, Int.one_mul, Int.sub_zero]

private theorem lpMul_one_right (p : LPoly) : lpEq (lpMul p lpOne) p :=
  lpEq_trans (lpMul_comm p lpOne) (lpMul_one_left p)

private theorem lpMul_zero_left (p : LPoly) : lpEq (lpMul lpZero p) lpZero := fun _ => rfl

private theorem lpMul_zero_right (p : LPoly) : lpEq (lpMul p lpZero) lpZero :=
  lpEq_trans (lpMul_comm p lpZero) (lpMul_zero_left p)

private theorem lpCoeff_mul_v_minus_vinv (p : LPoly) (k : Int) :
    lpCoeff (lpMul (lpSub lpV lpVInv) p) k = lpCoeff p (k - 1) - lpCoeff p (k + 1) := by
  have h : lpSub lpV lpVInv = [(1, 1), (-1, -1)] := rfl
  rw [h, lpCoeff_mul_cons_left, lpCoeff_mul_cons_left]
  dsimp only
  have hz : lpCoeff (lpMul [] p) k = 0 := rfl
  rw [hz, Int.add_zero]
  have hk : k - -1 = k + 1 := by omega
  rw [hk, Int.one_mul, Int.neg_mul, Int.one_mul]
  omega

private theorem lpCoeff_mul_v_plus_vinv (p : LPoly) (k : Int) :
    lpCoeff (lpMul (lpAdd lpV lpVInv) p) k = lpCoeff p (k - 1) + lpCoeff p (k + 1) := by
  have h : lpAdd lpV lpVInv = [(1, 1), (-1, 1)] := rfl
  rw [h, lpCoeff_mul_cons_left, lpCoeff_mul_cons_left]
  dsimp only
  have hz : lpCoeff (lpMul [] p) k = 0 := rfl
  rw [hz, Int.add_zero]
  have hk : k - -1 = k + 1 := by omega
  rw [hk, Int.one_mul, Int.one_mul]

private theorem lpBar_add (p q : LPoly) : lpEq (lpBar (lpAdd p q)) (lpAdd (lpBar p) (lpBar q)) :=
  fun k => by rw [lpCoeff_bar, lpCoeff_add, lpCoeff_add, lpCoeff_bar, lpCoeff_bar]

private theorem lpBar_mul (p q : LPoly) : lpEq (lpBar (lpMul p q)) (lpMul (lpBar p) (lpBar q)) := by
  induction p with
  | nil => intro k; rfl
  | cons t ts ih =>
    intro k
    rw [lpCoeff_bar, lpCoeff_mul_cons_left]
    have hbar : lpBar (t :: ts) = (-t.1, t.2) :: lpBar ts := rfl
    rw [hbar, lpCoeff_mul_cons_left, lpCoeff_bar, ← ih k, lpCoeff_bar]
    have hk : -(k - -t.1) = -k - t.1 := by omega
    rw [hk]

private theorem lpBar_monom_zero (c : Int) : lpEq (lpBar (lpMonom 0 c)) (lpMonom 0 c) := fun k => by
  rw [lpCoeff_bar, lpCoeff_monom, lpCoeff_monom]
  by_cases h : k = 0
  · subst h; simp
  · have h1 : (0 : Int) ≠ k := Ne.symm h
    have h2 : (0 : Int) ≠ -k := by omega
    simp [h1, h2]

private theorem lpBar_eq_neg_implies_zero (p : LPoly)
    (hbar : lpEq (lpBar p) p) (hneg : ∀ k : Int, 0 ≤ k → lpCoeff p k = 0) :
    lpEq p lpZero := by
  intro k
  rw [lpCoeff_zero]
  by_cases hk : 0 ≤ k
  · exact hneg k hk
  · have h1 := hbar (-k)
    rw [lpCoeff_bar, Int.neg_neg] at h1
    rw [h1]
    exact hneg (-k) (by omega)

/-! #### Part B: `HeckeElem` & `heckeSum` Algebra -/

private def heckeSub {W : Type} (x y : HeckeElem W) : HeckeElem W :=
  fun w => lpSub (x w) (y w)

private theorem heckeEq_refl {W : Type} (x : HeckeElem W) : heckeEq x x :=
  fun _ => lpEq_refl _

private theorem heckeEq_symm {W : Type} {x y : HeckeElem W} (h : heckeEq x y) : heckeEq y x :=
  fun w => lpEq_symm (h w)

private theorem heckeEq_trans {W : Type} {x y z : HeckeElem W}
    (h1 : heckeEq x y) (h2 : heckeEq y z) : heckeEq x z :=
  fun w => lpEq_trans (h1 w) (h2 w)

private theorem heckeAdd_congr {W : Type} {x₁ x₂ y₁ y₂ : HeckeElem W}
    (hx : heckeEq x₁ x₂) (hy : heckeEq y₁ y₂) : heckeEq (heckeAdd x₁ y₁) (heckeAdd x₂ y₂) :=
  fun w => lpAdd_congr (hx w) (hy w)

private theorem heckeSub_congr {W : Type} {x₁ x₂ y₁ y₂ : HeckeElem W}
    (hx : heckeEq x₁ x₂) (hy : heckeEq y₁ y₂) : heckeEq (heckeSub x₁ y₁) (heckeSub x₂ y₂) :=
  fun w => lpSub_congr (hx w) (hy w)

private theorem heckeScale_congr {W : Type} {p₁ p₂ : LPoly} {x₁ x₂ : HeckeElem W}
    (hp : lpEq p₁ p₂) (hx : heckeEq x₁ x₂) : heckeEq (heckeScale p₁ x₁) (heckeScale p₂ x₂) :=
  fun w => lpMul_congr hp (hx w)

private theorem heckeScale_one {W : Type} (x : HeckeElem W) : heckeEq (heckeScale lpOne x) x :=
  fun w => lpMul_one_left (x w)

private theorem heckeScale_zero {W : Type} (x : HeckeElem W) : heckeEq (heckeScale lpZero x) heckeZero :=
  fun w => lpMul_zero_left (x w)

private theorem heckeScale_heckeZero {W : Type} (p : LPoly) :
    heckeEq (heckeScale (W := W) p heckeZero) heckeZero :=
  fun _ => lpMul_zero_right p

private theorem heckeScale_mul {W : Type} (p q : LPoly) (x : HeckeElem W) :
    heckeEq (heckeScale p (heckeScale q x)) (heckeScale (lpMul p q) x) :=
  fun w => lpEq_symm (lpMul_assoc p q (x w))

private theorem heckeSum_foldl_shift {W : Type} (l : List W) (f : W → HeckeElem W) (a : HeckeElem W) :
    heckeEq (l.foldl (fun acc w => heckeAdd acc (f w)) a)
            (heckeAdd a (l.foldl (fun acc w => heckeAdd acc (f w)) heckeZero)) := by
  induction l generalizing a with
  | nil =>
    intro w k
    simp [heckeAdd, heckeZero, lpCoeff_add, lpCoeff_zero]
  | cons u us ih =>
    simp only [List.foldl_cons]
    have h1 := ih (heckeAdd a (f u))
    have h2 := ih (heckeAdd heckeZero (f u))
    intro w k
    have c1 := h1 w k
    have c2 := h2 w k
    simp only [heckeAdd, heckeZero, lpCoeff_add, lpCoeff_zero] at c1 c2 ⊢
    omega

private theorem heckeSum_foldl_congr {W : Type} (l : List W) (f g : W → HeckeElem W)
    (h : ∀ u ∈ l, heckeEq (f u) (g u)) :
    heckeEq (l.foldl (fun acc w => heckeAdd acc (f w)) heckeZero)
            (l.foldl (fun acc w => heckeAdd acc (g w)) heckeZero) := by
  induction l with
  | nil => exact heckeEq_refl _
  | cons u us ih =>
    simp only [List.foldl_cons]
    have h1 := heckeSum_foldl_shift us f (heckeAdd heckeZero (f u))
    have h2 := heckeSum_foldl_shift us g (heckeAdd heckeZero (g u))
    have hu := h u (by simp)
    have hus := ih (fun v hv => h v (by simp [hv]))
    exact heckeEq_trans h1 (heckeEq_trans (heckeAdd_congr (heckeAdd_congr (heckeEq_refl _) hu) hus) (heckeEq_symm h2))

private theorem heckeSum_congr (W : CoxeterSystem) (f g : W.Carrier → HeckeElem W.Carrier)
    (h : ∀ u, heckeEq (f u) (g u)) :
    heckeEq (heckeSum W f) (heckeSum W g) :=
  heckeSum_foldl_congr W.elems f g (fun u _ => h u)

private theorem heckeSum_foldl_zero {W : Type} (l : List W) (f : W → HeckeElem W)
    (h : ∀ u ∈ l, heckeEq (f u) heckeZero) :
    heckeEq (l.foldl (fun acc w => heckeAdd acc (f w)) heckeZero) heckeZero := by
  induction l with
  | nil => exact heckeEq_refl _
  | cons u us ih =>
    simp only [List.foldl_cons]
    have h1 := heckeSum_foldl_shift us f (heckeAdd heckeZero (f u))
    have hu := h u (by simp)
    have hus := ih (fun v hv => h v (by simp [hv]))
    intro w k
    have c1 := h1 w k
    have cu := hu w k
    have cus := hus w k
    simp only [heckeAdd, heckeZero, lpCoeff_add, lpCoeff_zero] at c1 cu cus ⊢
    omega

private theorem heckeSum_foldl_single {W : Type} (l : List W) (u : W) (f : W → HeckeElem W)
    (hmem : u ∈ l) (hnodup : l.Nodup) (hzero : ∀ w ∈ l, w ≠ u → heckeEq (f w) heckeZero) :
    heckeEq (l.foldl (fun acc w => heckeAdd acc (f w)) heckeZero) (f u) := by
  induction l with
  | nil => cases hmem
  | cons a as ih =>
    simp only [List.foldl_cons]
    have hnd := List.nodup_cons.mp hnodup
    have h1 := heckeSum_foldl_shift as f (heckeAdd heckeZero (f a))
    cases List.mem_cons.mp hmem with
    | inl heq =>
      subst heq
      have has : heckeEq (as.foldl (fun acc w => heckeAdd acc (f w)) heckeZero) heckeZero :=
        heckeSum_foldl_zero as f (fun w hw => hzero w (by simp [hw]) (fun hwa => hnd.1 (hwa ▸ hw)))
      intro w k
      have c1 := h1 w k
      have cas := has w k
      simp only [heckeAdd, heckeZero, lpCoeff_add, lpCoeff_zero] at c1 cas ⊢
      omega
    | inr hmem' =>
      have hne : a ≠ u := fun hau => hnd.1 (hau ▸ hmem')
      have ha : heckeEq (f a) heckeZero := hzero a (by simp) hne
      have has := ih hmem' hnd.2 (fun w hw => hzero w (by simp [hw]))
      intro w k
      have c1 := h1 w k
      have ca := ha w k
      have cas := has w k
      simp only [heckeAdd, heckeZero, lpCoeff_add, lpCoeff_zero] at c1 ca cas ⊢
      omega

private theorem heckeSum_single (W : CoxeterSystem) (u : W.Carrier)
    (f : W.Carrier → HeckeElem W.Carrier) (hzero : ∀ w, w ≠ u → heckeEq (f w) heckeZero) :
    heckeEq (heckeSum W f) (f u) :=
  heckeSum_foldl_single W.elems u f (W.elems_complete u) W.elems_nodup (fun w _ => hzero w)

private theorem heckeSum_pt_zero_foldl {W : Type} (l : List W) (f : W → HeckeElem W)
    (w : W) (k : Int) (hzero : ∀ u ∈ l, lpCoeff (f u w) k = 0) :
    lpCoeff ((l.foldl (fun acc u => heckeAdd acc (f u)) heckeZero) w) k = 0 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldl_cons]
    have hsh := heckeSum_foldl_shift as f (heckeAdd heckeZero (f a)) w k
    have ha := hzero a (by simp)
    have has := ih (fun u hu => hzero u (by simp [hu]))
    simp only [heckeAdd, heckeZero, lpCoeff_add, lpCoeff_zero] at hsh ⊢
    omega

private theorem heckeSum_pt_zero (W : CoxeterSystem) (f : W.Carrier → HeckeElem W.Carrier)
    (w : W.Carrier) (hzero : ∀ u, lpEq (f u w) lpZero) :
    lpEq (heckeSum W f w) lpZero :=
  fun k => heckeSum_pt_zero_foldl W.elems f w k (fun u _ => hzero u k)

private theorem heckeSum_pt_single_coeff (W : CoxeterSystem) (y : W.Carrier)
    (f : W.Carrier → HeckeElem W.Carrier) (w : W.Carrier) (k : Int)
    (hzero : ∀ u, u ≠ y → lpCoeff (f u w) k = 0) :
    lpCoeff (heckeSum W f w) k = lpCoeff (f y w) k := by
  have haux : ∀ (l : List W.Carrier), l.Nodup → y ∈ l →
      lpCoeff ((l.foldl (fun acc u => heckeAdd acc (f u)) heckeZero) w) k = lpCoeff (f y w) k := by
    intro l hnd hmem
    induction l with
    | nil => cases hmem
    | cons a as ih =>
      simp only [List.foldl_cons]
      have hnd' := List.nodup_cons.mp hnd
      have hsh := heckeSum_foldl_shift as f (heckeAdd heckeZero (f a)) w k
      cases List.mem_cons.mp hmem with
      | inl heq =>
        subst heq
        have hr := heckeSum_pt_zero_foldl as f w k (fun u hu => hzero u (fun h => hnd'.1 (h ▸ hu)))
        simp only [heckeAdd, heckeZero, lpCoeff_add, lpCoeff_zero] at hsh ⊢
        omega
      | inr hmem' =>
        have ha := hzero a (fun h => hnd'.1 (h ▸ hmem'))
        have hr := ih hnd'.2 hmem'
        simp only [heckeAdd, heckeZero, lpCoeff_add, lpCoeff_zero] at hsh ⊢
        omega
  exact haux W.elems W.elems_nodup (W.elems_complete y)

private theorem heckeSum_pt_single (W : CoxeterSystem) (y : W.Carrier)
    (f : W.Carrier → HeckeElem W.Carrier) (w : W.Carrier)
    (hzero : ∀ u, u ≠ y → lpEq (f u w) lpZero) :
    lpEq (heckeSum W f w) (f y w) :=
  fun k => heckeSum_pt_single_coeff W y f w k (fun u hu => hzero u hu k)

private theorem heckeSum_foldl_add {W : Type} (l : List W) (f g : W → HeckeElem W) :
    heckeEq (l.foldl (fun acc w => heckeAdd acc (heckeAdd (f w) (g w))) heckeZero)
            (heckeAdd (l.foldl (fun acc w => heckeAdd acc (f w)) heckeZero)
                      (l.foldl (fun acc w => heckeAdd acc (g w)) heckeZero)) := by
  induction l with
  | nil =>
    intro w k
    simp [heckeAdd, heckeZero, lpCoeff_add, lpCoeff_zero]
  | cons u us ih =>
    simp only [List.foldl_cons]
    have h1 := heckeSum_foldl_shift us (fun w => heckeAdd (f w) (g w)) (heckeAdd heckeZero (heckeAdd (f u) (g u)))
    have h2 := heckeSum_foldl_shift us f (heckeAdd heckeZero (f u))
    have h3 := heckeSum_foldl_shift us g (heckeAdd heckeZero (g u))
    intro w k
    have c1 := h1 w k
    have c2 := h2 w k
    have c3 := h3 w k
    have cih := ih w k
    simp only [heckeAdd, heckeZero, lpCoeff_add, lpCoeff_zero] at c1 c2 c3 cih ⊢
    omega

private theorem heckeSum_add (W : CoxeterSystem) (f g : W.Carrier → HeckeElem W.Carrier) :
    heckeEq (heckeSum W (fun u => heckeAdd (f u) (g u))) (heckeAdd (heckeSum W f) (heckeSum W g)) :=
  heckeSum_foldl_add W.elems f g

private theorem heckeSum_foldl_linear {W : Type} (l : List W) (F : HeckeElem W → HeckeElem W)
    (hcongr : ∀ x y, heckeEq x y → heckeEq (F x) (F y))
    (hzero : heckeEq (F heckeZero) heckeZero)
    (hadd : ∀ x y, heckeEq (F (heckeAdd x y)) (heckeAdd (F x) (F y)))
    (f : W → HeckeElem W) :
    heckeEq (F (l.foldl (fun acc w => heckeAdd acc (f w)) heckeZero))
            (l.foldl (fun acc w => heckeAdd acc (F (f w))) heckeZero) := by
  induction l with
  | nil => exact hzero
  | cons u us ih =>
    simp only [List.foldl_cons]
    have h1 := heckeSum_foldl_shift us f (heckeAdd heckeZero (f u))
    have h2 := heckeSum_foldl_shift us (fun w => F (f w)) (heckeAdd heckeZero (F (f u)))
    have hF1 := hcongr _ _ h1
    have hF2 := hadd (heckeAdd heckeZero (f u)) (us.foldl (fun acc w => heckeAdd acc (f w)) heckeZero)
    have hF3 := hadd heckeZero (f u)
    exact heckeEq_trans hF1
      (heckeEq_trans hF2
        (heckeEq_trans (heckeAdd_congr (heckeEq_trans hF3 (heckeAdd_congr hzero (heckeEq_refl _))) ih)
          (heckeEq_symm h2)))

private theorem heckeSum_linear (W : CoxeterSystem) (F : HeckeElem W.Carrier → HeckeElem W.Carrier)
    (hcongr : ∀ x y, heckeEq x y → heckeEq (F x) (F y))
    (hzero : heckeEq (F heckeZero) heckeZero)
    (hadd : ∀ x y, heckeEq (F (heckeAdd x y)) (heckeAdd (F x) (F y)))
    (f : W.Carrier → HeckeElem W.Carrier) :
    heckeEq (F (heckeSum W f)) (heckeSum W (fun u => F (f u))) :=
  heckeSum_foldl_linear W.elems F hcongr hzero hadd f

private theorem heckeSum_scale (W : CoxeterSystem) (p : LPoly) (f : W.Carrier → HeckeElem W.Carrier) :
    heckeEq (heckeScale p (heckeSum W f)) (heckeSum W (fun u => heckeScale p (f u))) :=
  heckeSum_linear W (heckeScale p)
    (fun _ _ h => heckeScale_congr (lpEq_refl p) h)
    (heckeScale_heckeZero p)
    (fun x y w => lpMul_add_right p (x w) (y w))
    f

private theorem heckeSum_basis_decomp (W : CoxeterSystem) (x : HeckeElem W.Carrier) :
    heckeEq (heckeSum W (fun u => heckeScale (x u) (heckeBasis W u))) x := by
  intro w
  let := W.decEq
  have h1 := heckeSum_pt_single W w (fun u => heckeScale (x u) (heckeBasis W u)) w (fun u hne => by
    unfold heckeScale heckeBasis
    have hnw : w ≠ u := Ne.symm hne
    simp only [hnw, ↓reduceIte]
    exact lpMul_zero_right (x u))
  refine lpEq_trans h1 ?_
  unfold heckeScale heckeBasis
  simp only [↓reduceIte]
  exact lpMul_one_right (x w)

/-! #### Part C: Coxeter System Helpers -/

private theorem cox_mul_right_inv (W : CoxeterSystem) (x : W.Carrier) :
    W.mul x (W.inv x) = W.one := by
  have h1 : W.mul (W.inv (W.inv x)) (W.inv x) = W.one := W.mul_left_inv (W.inv x)
  have h2 : W.inv (W.inv x) = x := by
    calc W.inv (W.inv x)
      _ = W.mul (W.inv (W.inv x)) W.one := (W.mul_one _).symm
      _ = W.mul (W.inv (W.inv x)) (W.mul (W.inv x) x) := by rw [W.mul_left_inv]
      _ = W.mul (W.mul (W.inv (W.inv x)) (W.inv x)) x := (W.mul_assoc _ _ _).symm
      _ = W.mul W.one x := by rw [h1]
      _ = x := W.one_mul x
  rw [h2] at h1
  exact h1

private theorem cox_inv_inv (W : CoxeterSystem) (x : W.Carrier) : W.inv (W.inv x) = x := by
  calc W.inv (W.inv x)
    _ = W.mul (W.inv (W.inv x)) W.one := (W.mul_one _).symm
    _ = W.mul (W.inv (W.inv x)) (W.mul (W.inv x) x) := by rw [W.mul_left_inv]
    _ = W.mul (W.mul (W.inv (W.inv x)) (W.inv x)) x := (W.mul_assoc _ _ _).symm
    _ = W.mul W.one x := by rw [W.mul_left_inv]
    _ = x := W.one_mul x

private theorem cox_inv_one (W : CoxeterSystem) : W.inv W.one = W.one := by
  calc W.inv W.one
    _ = W.mul (W.inv W.one) W.one := (W.mul_one _).symm
    _ = W.one := W.mul_left_inv W.one

private theorem cox_inv_mul (W : CoxeterSystem) (x y : W.Carrier) :
    W.inv (W.mul x y) = W.mul (W.inv y) (W.inv x) := by
  calc W.inv (W.mul x y)
    _ = W.mul (W.inv (W.mul x y)) W.one := (W.mul_one _).symm
    _ = W.mul (W.inv (W.mul x y)) (W.mul x (W.inv x)) := by rw [cox_mul_right_inv]
    _ = W.mul (W.inv (W.mul x y)) (W.mul (W.mul x W.one) (W.inv x)) := by rw [W.mul_one]
    _ = W.mul (W.inv (W.mul x y)) (W.mul (W.mul x (W.mul y (W.inv y))) (W.inv x)) := by rw [cox_mul_right_inv]
    _ = W.mul (W.mul (W.inv (W.mul x y)) (W.mul x y)) (W.mul (W.inv y) (W.inv x)) := by
        simp only [W.mul_assoc]
    _ = W.mul W.one (W.mul (W.inv y) (W.inv x)) := by rw [W.mul_left_inv]
    _ = W.mul (W.inv y) (W.inv x) := W.one_mul _

private theorem cox_inv_gen (W : CoxeterSystem) (s : Fin W.rank) :
    W.inv (W.gen s) = W.gen s := by
  calc W.inv (W.gen s)
    _ = W.mul (W.inv (W.gen s)) W.one := (W.mul_one _).symm
    _ = W.mul (W.inv (W.gen s)) (W.mul (W.gen s) (W.gen s)) := by rw [W.gen_sq]
    _ = W.mul (W.mul (W.inv (W.gen s)) (W.gen s)) (W.gen s) := (W.mul_assoc _ _ _).symm
    _ = W.mul W.one (W.gen s) := by rw [W.mul_left_inv]
    _ = W.gen s := W.one_mul _

private theorem cox_mul_gen_cancel_right (W : CoxeterSystem) (w : W.Carrier) (s : Fin W.rank) :
    W.mul (W.mul w (W.gen s)) (W.gen s) = w := by
  rw [W.mul_assoc, W.gen_sq, W.mul_one]

private theorem cox_mul_gen_cancel_left (W : CoxeterSystem) (s : Fin W.rank) (w : W.Carrier) :
    W.mul (W.gen s) (W.mul (W.gen s) w) = w := by
  rw [← W.mul_assoc, W.gen_sq, W.one_mul]

private theorem cox_len_eq_zero_iff (W : CoxeterSystem) (w : W.Carrier) :
    W.len w = 0 ↔ w = W.one := by
  constructor
  · intro h0
    let := W.decEq
    by_cases h : w = W.one
    · exact h
    · obtain ⟨s, hlt⟩ := W.exists_right_descent w h
      omega
  · intro h; subst h; exact W.len_one

private theorem cox_len_gen (W : CoxeterSystem) (s : Fin W.rank) : W.len (W.gen s) = 1 := by
  have h := W.len_mul_gen W.one s
  rw [W.one_mul, W.len_one] at h
  omega

private theorem cox_findRightDescentAux_none (W : CoxeterSystem) (w : W.Carrier) :
    ∀ (k : Nat) (hk : k ≤ W.rank), findRightDescentAux W w k hk = none →
      ∀ s : Fin W.rank, s.val < k → ¬ W.len (W.mul w (W.gen s)) < W.len w
  | 0, _, _, _, hlt => by omega
  | k + 1, hk, hnone, s, hlt => by
    unfold findRightDescentAux at hnone
    by_cases hd : W.len (W.mul w (W.gen ⟨k, hk⟩)) < W.len w
    · simp only [hd, ↓reduceDIte] at hnone
      cases hnone
    · simp only [hd, ↓reduceDIte] at hnone
      by_cases hsk : s.val = k
      · have hseq : s = ⟨k, hk⟩ := Fin.ext hsk
        rw [hseq]; exact hd
      · exact cox_findRightDescentAux_none W w k (Nat.le_of_succ_le hk) hnone s (by omega)

private theorem cox_findRightDescent_none (W : CoxeterSystem) (w : W.Carrier)
    (h : findRightDescent W w = none) : w = W.one := by
  let := W.decEq
  by_cases hw : w = W.one
  · exact hw
  · obtain ⟨s, hlt⟩ := W.exists_right_descent w hw
    exact absurd hlt (cox_findRightDescentAux_none W w W.rank (Nat.le_refl _) h s s.isLt)

private theorem cox_len_inv_le (W : CoxeterSystem) : ∀ n (w : W.Carrier), W.len w = n → W.len (W.inv w) ≤ W.len w
  | 0, w, h0 => by
    have hw := (cox_len_eq_zero_iff W w).mp h0
    subst hw; rw [cox_inv_one]; exact Nat.le_refl _
  | n + 1, w, hn => by
    have hne : w ≠ W.one := by
      intro h; subst h; rw [W.len_one] at hn; omega
    obtain ⟨s, hlt⟩ := W.exists_right_descent w hne
    have hstep := W.len_mul_gen w s
    have hws : W.len (W.mul w (W.gen s)) = n := by omega
    have ih := cox_len_inv_le W n (W.mul w (W.gen s)) hws
    rw [cox_inv_mul, cox_inv_gen] at ih
    have hlg := W.len_gen_mul s (W.inv w)
    omega

private theorem cox_len_inv (W : CoxeterSystem) (w : W.Carrier) : W.len (W.inv w) = W.len w := by
  have h1 := cox_len_inv_le W (W.len w) w rfl
  have h2 := cox_len_inv_le W (W.len (W.inv w)) (W.inv w) rfl
  rw [cox_inv_inv] at h2
  omega

/-! #### Part D: Left/Right Generator Actions, Associativity & Bar-Involution (Humphreys §7.1) -/

private def mulLeftTs (W : CoxeterSystem) (s : Fin W.rank) (x : HeckeElem W.Carrier) : HeckeElem W.Carrier :=
  fun w =>
    let sw := W.mul (W.gen s) w
    if W.len sw < W.len w then
      lpAdd (x sw) (lpMul (lpSub lpV lpVInv) (x w))
    else
      x sw

private def mulLeftTsInv (W : CoxeterSystem) (s : Fin W.rank) (x : HeckeElem W.Carrier) : HeckeElem W.Carrier :=
  fun w =>
    let sw := W.mul (W.gen s) w
    if W.len sw < W.len w then
      x sw
    else
      lpSub (x sw) (lpMul (lpSub lpV lpVInv) (x w))

private def mulRightCs (W : CoxeterSystem) (x : HeckeElem W.Carrier) (s : Fin W.rank) : HeckeElem W.Carrier :=
  heckeAdd (mulRightTs W x s) (heckeScale lpVInv x)

private def mulLeftCs (W : CoxeterSystem) (s : Fin W.rank) (x : HeckeElem W.Carrier) : HeckeElem W.Carrier :=
  heckeAdd (mulLeftTs W s x) (heckeScale lpVInv x)

private theorem mulRightTs_congr (W : CoxeterSystem) {x y : HeckeElem W.Carrier}
    (h : heckeEq x y) (s : Fin W.rank) : heckeEq (mulRightTs W x s) (mulRightTs W y s) := by
  intro w
  dsimp only [mulRightTs]
  split
  · exact lpAdd_congr (h _) (lpMul_congr (lpEq_refl _) (h w))
  · exact h _

private theorem mulRightTs_zero (W : CoxeterSystem) (s : Fin W.rank) :
    heckeEq (mulRightTs W heckeZero s) heckeZero := by
  intro w k
  dsimp only [mulRightTs, heckeZero]
  split
  · rw [lpCoeff_add, lpCoeff_mul_v_minus_vinv]; simp [lpCoeff_zero]
  · rfl

private theorem mulRightTs_add (W : CoxeterSystem) (x y : HeckeElem W.Carrier) (s : Fin W.rank) :
    heckeEq (mulRightTs W (heckeAdd x y) s) (heckeAdd (mulRightTs W x s) (mulRightTs W y s)) := by
  intro w k
  dsimp only [mulRightTs, heckeAdd]
  split
  · simp only [lpCoeff_add, lpCoeff_mul_v_minus_vinv]; omega
  · simp only [lpCoeff_add]

private theorem mulRightTs_scale (W : CoxeterSystem) (p : LPoly) (x : HeckeElem W.Carrier) (s : Fin W.rank) :
    heckeEq (mulRightTs W (heckeScale p x) s) (heckeScale p (mulRightTs W x s)) := by
  intro w
  dsimp only [mulRightTs, heckeScale]
  split
  · exact lpEq_trans (lpAdd_congr (lpEq_refl _)
      (lpEq_trans (lpEq_symm (lpMul_assoc _ p (x w)))
        (lpEq_trans (lpMul_congr (lpMul_comm _ p) (lpEq_refl _)) (lpMul_assoc p _ (x w)))))
      (lpEq_symm (lpMul_add_right p _ _))
  · exact lpEq_refl _

private theorem mulRightTsInv_eq_sub (W : CoxeterSystem) (x : HeckeElem W.Carrier) (s : Fin W.rank) :
    heckeEq (mulRightTsInv W x s) (heckeSub (mulRightTs W x s) (heckeScale (lpSub lpV lpVInv) x)) := by
  intro w k
  dsimp only [mulRightTsInv, mulRightTs, heckeSub, heckeScale]
  split
  · rw [lpCoeff_sub, lpCoeff_add]; omega
  · rw [lpCoeff_sub]

private theorem mulRightTsInv_congr (W : CoxeterSystem) {x y : HeckeElem W.Carrier}
    (h : heckeEq x y) (s : Fin W.rank) : heckeEq (mulRightTsInv W x s) (mulRightTsInv W y s) :=
  heckeEq_trans (mulRightTsInv_eq_sub W x s)
    (heckeEq_trans (heckeSub_congr (mulRightTs_congr W h s) (heckeScale_congr (lpEq_refl _) h))
      (heckeEq_symm (mulRightTsInv_eq_sub W y s)))

private theorem mulRightTsInv_zero (W : CoxeterSystem) (s : Fin W.rank) :
    heckeEq (mulRightTsInv W heckeZero s) heckeZero := by
  intro w k
  dsimp only [mulRightTsInv, heckeZero]
  split
  · rfl
  · rw [lpCoeff_sub, lpCoeff_mul_v_minus_vinv]; simp [lpCoeff_zero]

private theorem mulRightTsInv_add (W : CoxeterSystem) (x y : HeckeElem W.Carrier) (s : Fin W.rank) :
    heckeEq (mulRightTsInv W (heckeAdd x y) s) (heckeAdd (mulRightTsInv W x s) (mulRightTsInv W y s)) := by
  intro w k
  dsimp only [mulRightTsInv, heckeAdd]
  split
  · simp only [lpCoeff_add]
  · simp only [lpCoeff_sub, lpCoeff_add, lpCoeff_mul_v_minus_vinv]; omega

private theorem mulRightTsInv_scale (W : CoxeterSystem) (p : LPoly) (x : HeckeElem W.Carrier) (s : Fin W.rank) :
    heckeEq (mulRightTsInv W (heckeScale p x) s) (heckeScale p (mulRightTsInv W x s)) := by
  intro w k
  have h1 := mulRightTsInv_eq_sub W (heckeScale p x) s w k
  have h2 := mulRightTsInv_eq_sub W x s w k
  have h3 := mulRightTs_scale W p x s w k
  have h4 := lpMul_add_right p (mulRightTs W x s w) (lpNeg (lpMul (lpSub lpV lpVInv) (x w))) k
  have h5 : lpEq (lpMul p (lpSub (mulRightTs W x s w) (lpMul (lpSub lpV lpVInv) (x w))))
                 (lpSub (lpMul p (mulRightTs W x s w)) (lpMul p (lpMul (lpSub lpV lpVInv) (x w)))) := by
    intro j
    have hsd : ∀ a b : LPoly, lpSub a b = lpAdd a (lpNeg b) := fun _ _ => rfl
    rw [hsd (mulRightTs W x s w), hsd (lpMul p (mulRightTs W x s w))]
    rw [lpMul_add_right p _ _ j, lpCoeff_add, lpCoeff_add]
    have hneg : lpCoeff (lpMul p (lpNeg (lpMul (lpSub lpV lpVInv) (x w)))) j =
        - lpCoeff (lpMul p (lpMul (lpSub lpV lpVInv) (x w))) j := by
      have hcomm1 := lpMul_comm p (lpNeg (lpMul (lpSub lpV lpVInv) (x w))) j
      have hcomm2 := lpMul_comm p (lpMul (lpSub lpV lpVInv) (x w)) j
      rw [hcomm1, hcomm2]
      clear h1 h2 h3 h4 hcomm1 hcomm2
      induction (lpMul (lpSub lpV lpVInv) (x w)) with
      | nil => rfl
      | cons t ts ih =>
        unfold lpNeg at ih ⊢
        simp only [List.map_cons, lpCoeff_mul_cons_left, ih]
        rw [Int.neg_mul]; omega
    rw [hneg, lpCoeff_neg]
  have h6 : lpEq (lpMul (lpSub lpV lpVInv) (lpMul p (x w))) (lpMul p (lpMul (lpSub lpV lpVInv) (x w))) :=
    lpEq_trans (lpEq_symm (lpMul_assoc _ p (x w)))
      (lpEq_trans (lpMul_congr (lpMul_comm _ p) (lpEq_refl _)) (lpMul_assoc p _ (x w)))
  have h7 := lpMul_congr_right p (mulRightTsInv_eq_sub W x s w) k
  rw [h1]
  unfold heckeSub heckeScale at h1 h2 h3 h7 ⊢
  rw [lpCoeff_sub, h3, h6 k, h7, h5 k, lpCoeff_sub]

private theorem mulLeftTs_congr (W : CoxeterSystem) (s : Fin W.rank) {x y : HeckeElem W.Carrier}
    (h : heckeEq x y) : heckeEq (mulLeftTs W s x) (mulLeftTs W s y) := by
  intro w
  dsimp only [mulLeftTs]
  split
  · exact lpAdd_congr (h _) (lpMul_congr (lpEq_refl _) (h w))
  · exact h _

private theorem mulLeftTs_zero (W : CoxeterSystem) (s : Fin W.rank) :
    heckeEq (mulLeftTs W s heckeZero) heckeZero := by
  intro w k
  dsimp only [mulLeftTs, heckeZero]
  split
  · rw [lpCoeff_add, lpCoeff_mul_v_minus_vinv]; simp [lpCoeff_zero]
  · rfl

private theorem mulLeftTs_add (W : CoxeterSystem) (s : Fin W.rank) (x y : HeckeElem W.Carrier) :
    heckeEq (mulLeftTs W s (heckeAdd x y)) (heckeAdd (mulLeftTs W s x) (mulLeftTs W s y)) := by
  intro w k
  dsimp only [mulLeftTs, heckeAdd]
  split
  · simp only [lpCoeff_add, lpCoeff_mul_v_minus_vinv]; omega
  · simp only [lpCoeff_add]

private theorem mulLeftTs_scale (W : CoxeterSystem) (s : Fin W.rank) (p : LPoly) (x : HeckeElem W.Carrier) :
    heckeEq (mulLeftTs W s (heckeScale p x)) (heckeScale p (mulLeftTs W s x)) := by
  intro w
  dsimp only [mulLeftTs, heckeScale]
  split
  · exact lpEq_trans (lpAdd_congr (lpEq_refl _)
      (lpEq_trans (lpEq_symm (lpMul_assoc _ p (x w)))
        (lpEq_trans (lpMul_congr (lpMul_comm _ p) (lpEq_refl _)) (lpMul_assoc p _ (x w)))))
      (lpEq_symm (lpMul_add_right p _ _))
  · exact lpEq_refl _

private theorem mulLeftTsInv_eq_sub (W : CoxeterSystem) (s : Fin W.rank) (x : HeckeElem W.Carrier) :
    heckeEq (mulLeftTsInv W s x) (heckeSub (mulLeftTs W s x) (heckeScale (lpSub lpV lpVInv) x)) := by
  intro w k
  dsimp only [mulLeftTsInv, mulLeftTs, heckeSub, heckeScale]
  split
  · rw [lpCoeff_sub, lpCoeff_add]; omega
  · rw [lpCoeff_sub]

private theorem mulLeftTsInv_congr (W : CoxeterSystem) (s : Fin W.rank) {x y : HeckeElem W.Carrier}
    (h : heckeEq x y) : heckeEq (mulLeftTsInv W s x) (mulLeftTsInv W s y) :=
  heckeEq_trans (mulLeftTsInv_eq_sub W s x)
    (heckeEq_trans (heckeSub_congr (mulLeftTs_congr W s h) (heckeScale_congr (lpEq_refl _) h))
      (heckeEq_symm (mulLeftTsInv_eq_sub W s y)))

private theorem mulRightTs_mulRightTsInv (W : CoxeterSystem) (x : HeckeElem W.Carrier) (s : Fin W.rank) :
    heckeEq (mulRightTs W (mulRightTsInv W x s) s) x := by
  intro w k
  dsimp only [mulRightTs, mulRightTsInv]
  have hcancel : W.mul (W.mul w (W.gen s)) (W.gen s) = w := cox_mul_gen_cancel_right W w s
  have hlen := W.len_mul_gen w s
  by_cases hlt : W.len (W.mul w (W.gen s)) < W.len w
  · have hnot : ¬ W.len w < W.len (W.mul w (W.gen s)) := by omega
    simp only [hcancel, hlt, hnot, ↓reduceIte]
    rw [lpCoeff_add, lpCoeff_sub]; omega
  · have hlt2 : W.len w < W.len (W.mul w (W.gen s)) := by omega
    simp only [hcancel, hlt, hlt2, ↓reduceIte]

private theorem mulRightTsInv_mulRightTs (W : CoxeterSystem) (x : HeckeElem W.Carrier) (s : Fin W.rank) :
    heckeEq (mulRightTsInv W (mulRightTs W x s) s) x := by
  intro w k
  dsimp only [mulRightTsInv, mulRightTs]
  have hcancel : W.mul (W.mul w (W.gen s)) (W.gen s) = w := cox_mul_gen_cancel_right W w s
  have hlen := W.len_mul_gen w s
  by_cases hlt : W.len (W.mul w (W.gen s)) < W.len w
  · have hnot : ¬ W.len w < W.len (W.mul w (W.gen s)) := by omega
    simp only [hcancel, hlt, hnot, ↓reduceIte]
  · have hlt2 : W.len w < W.len (W.mul w (W.gen s)) := by omega
    simp only [hcancel, hlt, hlt2, ↓reduceIte]
    rw [lpCoeff_sub, lpCoeff_add]; omega

private theorem mulLeftTs_mulLeftTsInv (W : CoxeterSystem) (s : Fin W.rank) (x : HeckeElem W.Carrier) :
    heckeEq (mulLeftTs W s (mulLeftTsInv W s x)) x := by
  intro w k
  dsimp only [mulLeftTs, mulLeftTsInv]
  have hcancel : W.mul (W.gen s) (W.mul (W.gen s) w) = w := cox_mul_gen_cancel_left W s w
  have hlen := W.len_gen_mul s w
  by_cases hlt : W.len (W.mul (W.gen s) w) < W.len w
  · have hnot : ¬ W.len w < W.len (W.mul (W.gen s) w) := by omega
    simp only [hcancel, hlt, hnot, ↓reduceIte]
    rw [lpCoeff_add, lpCoeff_sub]; omega
  · have hlt2 : W.len w < W.len (W.mul (W.gen s) w) := by omega
    simp only [hcancel, hlt, hlt2, ↓reduceIte]

private theorem mulRightTs_sq (W : CoxeterSystem) (x : HeckeElem W.Carrier) (s : Fin W.rank) :
    heckeEq (mulRightTs W (mulRightTs W x s) s)
            (heckeAdd x (heckeScale (lpSub lpV lpVInv) (mulRightTs W x s))) := by
  intro w k
  have h1 := mulRightTsInv_mulRightTs W x s w k
  have h2 := mulRightTsInv_eq_sub W (mulRightTs W x s) s w k
  dsimp only [heckeSub, heckeAdd, heckeScale] at h2 ⊢
  rw [lpCoeff_sub] at h2
  rw [lpCoeff_add]
  omega

private theorem mulRightTsInv_sq (W : CoxeterSystem) (x : HeckeElem W.Carrier) (s : Fin W.rank) :
    heckeEq (mulRightTsInv W (mulRightTsInv W x s) s)
            (heckeSub x (heckeScale (lpSub lpV lpVInv) (mulRightTsInv W x s))) := by
  intro w k
  have h1 := mulRightTs_mulRightTsInv W x s w k
  have h2 := mulRightTsInv_eq_sub W (mulRightTsInv W x s) s w k
  unfold heckeSub heckeScale at h2 ⊢
  rw [lpCoeff_sub] at h2 ⊢
  omega

private theorem mulLeftTsInv_sq (W : CoxeterSystem) (s : Fin W.rank) (x : HeckeElem W.Carrier) :
    heckeEq (mulLeftTsInv W s (mulLeftTsInv W s x))
            (heckeSub x (heckeScale (lpSub lpV lpVInv) (mulLeftTsInv W s x))) := by
  intro w k
  have h1 := mulLeftTs_mulLeftTsInv W s x w k
  have h2 := mulLeftTsInv_eq_sub W s (mulLeftTsInv W s x) w k
  unfold heckeSub heckeScale at h2 ⊢
  rw [lpCoeff_sub] at h2 ⊢
  omega

private theorem mulRightTs_basis_asc (W : CoxeterSystem) (u : W.Carrier) (s : Fin W.rank)
    (hlt : W.len u < W.len (W.mul u (W.gen s))) :
    heckeEq (mulRightTs W (heckeBasis W u) s) (heckeBasis W (W.mul u (W.gen s))) := by
  let := W.decEq
  intro w k
  unfold mulRightTs heckeBasis
  have hcancel := cox_mul_gen_cancel_right W u s
  by_cases hws : W.len (W.mul w (W.gen s)) < W.len w
  · simp only [hws, ↓reduceIte]
    by_cases hw : w = W.mul u (W.gen s)
    · subst hw
      have hne : W.mul u (W.gen s) ≠ u := by intro h; rw [h] at hlt; omega
      simp only [hcancel, hne, ↓reduceIte, lpCoeff_add, lpCoeff_mul_v_minus_vinv, lpCoeff_zero]
      omega
    · have hne1 : W.mul w (W.gen s) ≠ u := by
        intro h; apply hw; rw [← h, cox_mul_gen_cancel_right]
      by_cases hwu : w = u
      · subst hwu; omega
      · simp only [hne1, hwu, hw, ↓reduceIte, lpCoeff_add, lpCoeff_mul_v_minus_vinv, lpCoeff_zero]
        omega
  · simp only [hws, ↓reduceIte]
    by_cases hw : w = W.mul u (W.gen s)
    · subst hw; rw [hcancel] at hws; omega
    · have hne1 : W.mul w (W.gen s) ≠ u := by
        intro h; apply hw; rw [← h, cox_mul_gen_cancel_right]
      simp only [hne1, hw, ↓reduceIte]

private theorem mulRightTs_basis_desc (W : CoxeterSystem) (u : W.Carrier) (s : Fin W.rank)
    (hlt : W.len (W.mul u (W.gen s)) < W.len u) :
    heckeEq (mulRightTs W (heckeBasis W u) s)
            (heckeAdd (heckeBasis W (W.mul u (W.gen s))) (heckeScale (lpSub lpV lpVInv) (heckeBasis W u))) := by
  have h1 := mulRightTs_basis_asc W (W.mul u (W.gen s)) s (by rw [cox_mul_gen_cancel_right]; exact hlt)
  rw [cox_mul_gen_cancel_right] at h1
  have h2 := mulRightTs_sq W (heckeBasis W (W.mul u (W.gen s))) s
  exact heckeEq_trans (mulRightTs_congr W (heckeEq_symm h1) s)
    (heckeEq_trans h2 (heckeAdd_congr (heckeEq_refl _) (heckeScale_congr (lpEq_refl _) h1)))

private theorem mulLeftTs_basis_asc (W : CoxeterSystem) (s : Fin W.rank) (u : W.Carrier)
    (hlt : W.len u < W.len (W.mul (W.gen s) u)) :
    heckeEq (mulLeftTs W s (heckeBasis W u)) (heckeBasis W (W.mul (W.gen s) u)) := by
  let := W.decEq
  intro w k
  unfold mulLeftTs heckeBasis
  have hcancel := cox_mul_gen_cancel_left W s u
  by_cases hsw : W.len (W.mul (W.gen s) w) < W.len w
  · simp only [hsw, ↓reduceIte]
    by_cases hw : w = W.mul (W.gen s) u
    · subst hw
      have hne : W.mul (W.gen s) u ≠ u := by intro h; rw [h] at hlt; omega
      simp only [hcancel, hne, ↓reduceIte, lpCoeff_add, lpCoeff_mul_v_minus_vinv, lpCoeff_zero]
      omega
    · have hne1 : W.mul (W.gen s) w ≠ u := by
        intro h; apply hw; rw [← h, cox_mul_gen_cancel_left]
      by_cases hwu : w = u
      · subst hwu; omega
      · simp only [hne1, hwu, hw, ↓reduceIte, lpCoeff_add, lpCoeff_mul_v_minus_vinv, lpCoeff_zero]
        omega
  · simp only [hsw, ↓reduceIte]
    by_cases hw : w = W.mul (W.gen s) u
    · subst hw; rw [hcancel] at hsw; omega
    · have hne1 : W.mul (W.gen s) w ≠ u := by
        intro h; apply hw; rw [← h, cox_mul_gen_cancel_left]
      simp only [hne1, hw, ↓reduceIte]

/-- Humphreys §7.1: left and right generator actions commute on `H(W, S)`. -/
private theorem mulLeftTs_mulRightTs_comm (W : CoxeterSystem) (s t : Fin W.rank)
    (x : HeckeElem W.Carrier) :
    heckeEq (mulLeftTs W s (mulRightTs W x t)) (mulRightTs W (mulLeftTs W s x) t) := by
  intro w k
  dsimp only [mulLeftTs, mulRightTs]
  have hassoc : W.mul (W.mul (W.gen s) w) (W.gen t) = W.mul (W.gen s) (W.mul w (W.gen t)) :=
    W.mul_assoc (W.gen s) w (W.gen t)
  have hls := W.len_gen_mul s w
  have hlt := W.len_mul_gen w t
  have hlst1 := W.len_mul_gen (W.mul (W.gen s) w) t
  have hlst2 := W.len_gen_mul s (W.mul w (W.gen t))
  rw [hassoc] at hlst1
  simp only [hassoc]
  by_cases hs : W.len (W.mul (W.gen s) w) < W.len w
  · by_cases ht : W.len (W.mul w (W.gen t)) < W.len w
    · by_cases hst : W.len (W.mul (W.gen s) (W.mul w (W.gen t))) < W.len (W.mul (W.gen s) w)
      · have hst' : W.len (W.mul (W.gen s) (W.mul w (W.gen t))) < W.len (W.mul w (W.gen t)) := by omega
        simp only [hs, ht, hst, hst', ↓reduceIte]
        simp only [lpCoeff_add, lpCoeff_mul_v_minus_vinv]
        omega
      · have heqlen : W.len (W.mul (W.mul (W.gen s) w) (W.gen t)) = W.len w := by rw [hassoc]; omega
        have hex := W.exchange_down s w t (by omega) (by omega) heqlen
        have hst' : ¬ W.len (W.mul (W.gen s) (W.mul w (W.gen t))) < W.len (W.mul w (W.gen t)) := by omega
        simp only [hs, ht, hst, hst', ↓reduceIte]
        rw [hex]
    · have hst1 : ¬ W.len (W.mul (W.gen s) (W.mul w (W.gen t))) < W.len (W.mul (W.gen s) w) := by omega
      have hst2 : W.len (W.mul (W.gen s) (W.mul w (W.gen t))) < W.len (W.mul w (W.gen t)) := by omega
      simp only [hs, ht, hst1, hst2, ↓reduceIte]
  · by_cases ht : W.len (W.mul w (W.gen t)) < W.len w
    · have hst1 : W.len (W.mul (W.gen s) (W.mul w (W.gen t))) < W.len (W.mul (W.gen s) w) := by omega
      have hst2 : ¬ W.len (W.mul (W.gen s) (W.mul w (W.gen t))) < W.len (W.mul w (W.gen t)) := by omega
      simp only [hs, ht, hst1, hst2, ↓reduceIte]
    · by_cases hst : W.len (W.mul (W.gen s) (W.mul w (W.gen t))) < W.len (W.mul (W.gen s) w)
      · have heqlen : W.len (W.mul (W.mul (W.gen s) w) (W.gen t)) = W.len w := by rw [hassoc]; omega
        have hex := W.exchange_up s w t (by omega) (by omega) heqlen
        have hst' : W.len (W.mul (W.gen s) (W.mul w (W.gen t))) < W.len (W.mul w (W.gen t)) := by omega
        simp only [hs, ht, hst, hst', ↓reduceIte]
        rw [hex]
      · have hst' : ¬ W.len (W.mul (W.gen s) (W.mul w (W.gen t))) < W.len (W.mul w (W.gen t)) := by omega
        simp only [hs, ht, hst, hst', ↓reduceIte]

private theorem mulRightT_congr (W : CoxeterSystem) (y : W.Carrier) :
    ∀ {x₁ x₂ : HeckeElem W.Carrier}, heckeEq x₁ x₂ → heckeEq (mulRightT W x₁ y) (mulRightT W x₂ y) := by
  have haux : ∀ n (y : W.Carrier), W.len y = n → ∀ {x₁ x₂}, heckeEq x₁ x₂ →
      heckeEq (mulRightT W x₁ y) (mulRightT W x₂ y) := by
    intro n
    induction n with
    | zero =>
      intro y hy x₁ x₂ hx
      unfold mulRightT
      cases hd : findRightDescent W y with
      | none => exact hx
      | some p => omega
    | succ n ih =>
      intro y hy x₁ x₂ hx
      rw [mulRightT.eq_def, mulRightT.eq_def]
      cases hd : findRightDescent W y with
      | none => exact hx
      | some p =>
        rcases p with ⟨s, hlt⟩
        have hlen := W.len_mul_gen y s
        exact mulRightTs_congr W (ih (W.mul y (W.gen s)) (by omega) hx) s
  exact fun {_ _} h => haux (W.len y) y rfl h

private theorem mulRightT_zero (W : CoxeterSystem) (y : W.Carrier) :
    heckeEq (mulRightT W heckeZero y) heckeZero := by
  have haux : ∀ n (y : W.Carrier), W.len y = n → heckeEq (mulRightT W heckeZero y) heckeZero := by
    intro n
    induction n with
    | zero =>
      intro y hy
      rw [mulRightT.eq_def]
      cases hd : findRightDescent W y with
      | none => exact heckeEq_refl _
      | some p => omega
    | succ n ih =>
      intro y hy
      rw [mulRightT.eq_def]
      cases hd : findRightDescent W y with
      | none => exact heckeEq_refl _
      | some p =>
        rcases p with ⟨s, hlt⟩
        have hlen := W.len_mul_gen y s
        exact heckeEq_trans (mulRightTs_congr W (ih (W.mul y (W.gen s)) (by omega)) s) (mulRightTs_zero W s)
  exact haux (W.len y) y rfl

private theorem mulRightT_add (W : CoxeterSystem) (y : W.Carrier) :
    ∀ x₁ x₂, heckeEq (mulRightT W (heckeAdd x₁ x₂) y) (heckeAdd (mulRightT W x₁ y) (mulRightT W x₂ y)) := by
  have haux : ∀ n (y : W.Carrier), W.len y = n → ∀ x₁ x₂,
      heckeEq (mulRightT W (heckeAdd x₁ x₂) y) (heckeAdd (mulRightT W x₁ y) (mulRightT W x₂ y)) := by
    intro n
    induction n with
    | zero =>
      intro y hy x₁ x₂
      rw [mulRightT.eq_def, mulRightT.eq_def, mulRightT.eq_def]
      cases hd : findRightDescent W y with
      | none => exact heckeEq_refl _
      | some p => omega
    | succ n ih =>
      intro y hy x₁ x₂
      rw [mulRightT.eq_def, mulRightT.eq_def, mulRightT.eq_def]
      cases hd : findRightDescent W y with
      | none => exact heckeEq_refl _
      | some p =>
        rcases p with ⟨s, hlt⟩
        have hlen := W.len_mul_gen y s
        exact heckeEq_trans (mulRightTs_congr W (ih (W.mul y (W.gen s)) (by omega) x₁ x₂) s)
          (mulRightTs_add W _ _ s)
  exact haux (W.len y) y rfl

private theorem mulRightT_scale (W : CoxeterSystem) (p : LPoly) (y : W.Carrier) :
    ∀ x, heckeEq (mulRightT W (heckeScale p x) y) (heckeScale p (mulRightT W x y)) := by
  have haux : ∀ n (y : W.Carrier), W.len y = n → ∀ x,
      heckeEq (mulRightT W (heckeScale p x) y) (heckeScale p (mulRightT W x y)) := by
    intro n
    induction n with
    | zero =>
      intro y hy x
      rw [mulRightT.eq_def, mulRightT.eq_def]
      cases hd : findRightDescent W y with
      | none => exact heckeEq_refl _
      | some p => omega
    | succ n ih =>
      intro y hy x
      rw [mulRightT.eq_def, mulRightT.eq_def]
      cases hd : findRightDescent W y with
      | none => exact heckeEq_refl _
      | some q =>
        rcases q with ⟨s, hlt⟩
        have hlen := W.len_mul_gen y s
        exact heckeEq_trans (mulRightTs_congr W (ih (W.mul y (W.gen s)) (by omega) x) s)
          (mulRightTs_scale W p _ s)
  exact haux (W.len y) y rfl

private theorem mulLeftTs_mulRightT_comm (W : CoxeterSystem) (s : Fin W.rank) (y : W.Carrier) :
    ∀ x, heckeEq (mulLeftTs W s (mulRightT W x y)) (mulRightT W (mulLeftTs W s x) y) := by
  have haux : ∀ n (y : W.Carrier), W.len y = n → ∀ x,
      heckeEq (mulLeftTs W s (mulRightT W x y)) (mulRightT W (mulLeftTs W s x) y) := by
    intro n
    induction n with
    | zero =>
      intro y hy x
      rw [mulRightT.eq_def, mulRightT.eq_def]
      cases hd : findRightDescent W y with
      | none => exact heckeEq_refl _
      | some p => omega
    | succ n ih =>
      intro y hy x
      rw [mulRightT.eq_def, mulRightT.eq_def]
      cases hd : findRightDescent W y with
      | none => exact heckeEq_refl _
      | some p =>
        rcases p with ⟨t, hlt⟩
        have hlen := W.len_mul_gen y t
        exact heckeEq_trans (mulLeftTs_mulRightTs_comm W s t _)
          (mulRightTs_congr W (ih (W.mul y (W.gen t)) (by omega) x) t)
  exact haux (W.len y) y rfl

private theorem mulRightT_one_right (W : CoxeterSystem) (x : HeckeElem W.Carrier) :
    heckeEq (mulRightT W x W.one) x := by
  rw [mulRightT.eq_def]
  cases hd : findRightDescent W W.one with
  | none => exact heckeEq_refl _
  | some p =>
    rcases p with ⟨s, hlt⟩
    rw [W.len_one] at hlt
    omega

private theorem mulRightT_gen_right (W : CoxeterSystem) (x : HeckeElem W.Carrier) (s : Fin W.rank) :
    heckeEq (mulRightT W x (W.gen s)) (mulRightTs W x s) := by
  rw [mulRightT.eq_def]
  cases hd : findRightDescent W (W.gen s) with
  | none =>
    have h1 := cox_findRightDescent_none W (W.gen s) hd
    have hlen := cox_len_gen W s
    rw [h1, W.len_one] at hlen
    omega
  | some p =>
    rcases p with ⟨t, hlt⟩
    have hlen := cox_len_gen W s
    have h0 : W.len (W.mul (W.gen s) (W.gen t)) = 0 := by omega
    have hst : W.mul (W.gen s) (W.gen t) = W.one := (cox_len_eq_zero_iff W _).mp h0
    have heq : W.gen t = W.gen s := by
      calc W.gen t
        _ = W.mul W.one (W.gen t) := (W.one_mul _).symm
        _ = W.mul (W.mul (W.gen s) (W.gen s)) (W.gen t) := by rw [W.gen_sq]
        _ = W.mul (W.gen s) (W.mul (W.gen s) (W.gen t)) := W.mul_assoc _ _ _
        _ = W.mul (W.gen s) W.one := by rw [hst]
        _ = W.gen s := W.mul_one _
    have hts : ∀ (z : HeckeElem W.Carrier), heckeEq (mulRightTs W z t) (mulRightTs W z s) := by
      intro z w; unfold mulRightTs; rw [heq]; exact lpEq_refl _
    exact heckeEq_trans (hts _) (mulRightTs_congr W (by rw [hst]; exact mulRightT_one_right W x) s)

private theorem mulRightT_basis_one (W : CoxeterSystem) (y : W.Carrier) :
    heckeEq (mulRightT W (heckeBasis W W.one) y) (heckeBasis W y) := by
  have haux : ∀ n (y : W.Carrier), W.len y = n →
      heckeEq (mulRightT W (heckeBasis W W.one) y) (heckeBasis W y) := by
    intro n
    induction n with
    | zero =>
      intro y hy
      have hw := (cox_len_eq_zero_iff W y).mp hy
      subst hw; exact mulRightT_one_right W _
    | succ n ih =>
      intro y hy
      rw [mulRightT.eq_def]
      cases hd : findRightDescent W y with
      | none =>
        have hw := cox_findRightDescent_none W y hd
        subst hw; rw [W.len_one] at hy; omega
      | some p =>
        rcases p with ⟨s, hlt⟩
        have hlen := W.len_mul_gen y s
        have h1 := ih (W.mul y (W.gen s)) (by omega)
        have h2 := mulRightTs_basis_asc W (W.mul y (W.gen s)) s
          (by rw [cox_mul_gen_cancel_right]; exact hlt)
        rw [cox_mul_gen_cancel_right] at h2
        exact heckeEq_trans (mulRightTs_congr W h1 s) h2
  exact haux (W.len y) y rfl

/-- Reduced-word independence of `mulRightT`: valid for any right descent `s` of `w`. -/
private theorem mulRightT_mul_gen_desc (W : CoxeterSystem) (x : HeckeElem W.Carrier)
    (w : W.Carrier) (s : Fin W.rank) (hlt : W.len (W.mul w (W.gen s)) < W.len w) :
    heckeEq (mulRightT W x w) (mulRightTs W (mulRightT W x (W.mul w (W.gen s))) s) := by
  have hbasis : ∀ n (u : W.Carrier), W.len u = n →
      heckeEq (mulRightT W (heckeBasis W u) w)
              (mulRightTs W (mulRightT W (heckeBasis W u) (W.mul w (W.gen s))) s) := by
    intro n
    induction n with
    | zero =>
      intro u hu
      have hu1 := (cox_len_eq_zero_iff W u).mp hu
      subst hu1
      have h1 := mulRightT_basis_one W w
      have h2 := mulRightT_basis_one W (W.mul w (W.gen s))
      have h3 := mulRightTs_basis_asc W (W.mul w (W.gen s)) s
        (by rw [cox_mul_gen_cancel_right]; exact hlt)
      rw [cox_mul_gen_cancel_right] at h3
      exact heckeEq_trans h1 (heckeEq_symm (heckeEq_trans (mulRightTs_congr W h2 s) h3))
    | succ n ih =>
      intro u hu
      have hne : u ≠ W.one := by intro h; subst h; rw [W.len_one] at hu; omega
      obtain ⟨t, hlt_t⟩ := W.exists_left_descent u hne
      have hlen_t := W.len_gen_mul t u
      have hTu : heckeEq (mulLeftTs W t (heckeBasis W (W.mul (W.gen t) u))) (heckeBasis W u) := by
        have h := mulLeftTs_basis_asc W t (W.mul (W.gen t) u)
          (by rw [cox_mul_gen_cancel_left]; exact hlt_t)
        rw [cox_mul_gen_cancel_left] at h
        exact h
      have hih := ih (W.mul (W.gen t) u) (by omega)
      -- Chain directly via heckeEq_trans
      exact heckeEq_trans (mulRightT_congr W w (heckeEq_symm hTu))
        (heckeEq_trans (heckeEq_symm (mulLeftTs_mulRightT_comm W t w _))
          (heckeEq_trans (mulLeftTs_congr W t hih)
            (heckeEq_trans (mulLeftTs_mulRightTs_comm W t s _)
              (mulRightTs_congr W
                (heckeEq_trans (mulLeftTs_mulRightT_comm W t (W.mul w (W.gen s)) _)
                  (mulRightT_congr W (W.mul w (W.gen s)) hTu)) s))))
  have hdec := heckeSum_basis_decomp W x
  have hL := heckeEq_trans (mulRightT_congr W w (heckeEq_symm hdec))
    (heckeSum_linear W (fun z => mulRightT W z w)
      (fun _ _ h => mulRightT_congr W w h) (mulRightT_zero W w) (mulRightT_add W w) _)
  have hR1 := heckeEq_trans (mulRightT_congr W (W.mul w (W.gen s)) (heckeEq_symm hdec))
    (heckeSum_linear W (fun z => mulRightT W z (W.mul w (W.gen s)))
      (fun _ _ h => mulRightT_congr W (W.mul w (W.gen s)) h)
      (mulRightT_zero W (W.mul w (W.gen s))) (mulRightT_add W (W.mul w (W.gen s))) _)
  have hR := heckeEq_trans (mulRightTs_congr W hR1 s)
    (heckeSum_linear W (fun z => mulRightTs W z s)
      (fun _ _ h => mulRightTs_congr W h s) (mulRightTs_zero W s) (mulRightTs_add W · · s) _)
  exact heckeEq_trans hL
    (heckeEq_trans (heckeSum_congr W _ _ (fun u =>
      heckeEq_trans (mulRightT_scale W (x u) w (heckeBasis W u))
        (heckeEq_trans (heckeScale_congr (lpEq_refl _) (hbasis (W.len u) u rfl))
          (heckeEq_symm (heckeEq_trans (mulRightTs_congr W (mulRightT_scale W (x u) _ _) s)
            (mulRightTs_scale W (x u) _ s))))))
      (heckeEq_symm hR))

private theorem mulRightT_mul_gen_asc (W : CoxeterSystem) (x : HeckeElem W.Carrier)
    (w : W.Carrier) (s : Fin W.rank) (hlt : W.len w < W.len (W.mul w (W.gen s))) :
    heckeEq (mulRightT W x (W.mul w (W.gen s))) (mulRightTs W (mulRightT W x w) s) := by
  have h := mulRightT_mul_gen_desc W x (W.mul w (W.gen s)) s
    (by rw [cox_mul_gen_cancel_right]; exact hlt)
  rw [cox_mul_gen_cancel_right] at h
  exact h

private theorem heckeMul_congr (W : CoxeterSystem) {x₁ x₂ y₁ y₂ : HeckeElem W.Carrier}
    (hx : heckeEq x₁ x₂) (hy : heckeEq y₁ y₂) :
    heckeEq (heckeMul W x₁ y₁) (heckeMul W x₂ y₂) :=
  heckeSum_congr W _ _ (fun u => heckeScale_congr (hy u) (mulRightT_congr W u hx))

private theorem heckeMul_basis_right (W : CoxeterSystem) (x : HeckeElem W.Carrier) (y : W.Carrier) :
    heckeEq (heckeMul W x (heckeBasis W y)) (mulRightT W x y) := by
  let := W.decEq
  unfold heckeMul
  have hs := heckeSum_single W y (fun u => heckeScale (heckeBasis W y u) (mulRightT W x u))
    (fun u hne => by
      unfold heckeBasis; simp only [hne, ↓reduceIte]; exact heckeScale_zero _)
  refine heckeEq_trans hs ?_
  unfold heckeBasis; simp only [↓reduceIte]
  exact heckeScale_one _

private theorem heckeMul_one_right (W : CoxeterSystem) (x : HeckeElem W.Carrier) :
    heckeEq (heckeMul W x (heckeBasis W W.one)) x :=
  heckeEq_trans (heckeMul_basis_right W x W.one) (mulRightT_one_right W x)

private theorem heckeMul_one_left (W : CoxeterSystem) (y : HeckeElem W.Carrier) :
    heckeEq (heckeMul W (heckeBasis W W.one) y) y := by
  unfold heckeMul
  exact heckeEq_trans (heckeSum_congr W _ _ (fun u => heckeScale_congr (lpEq_refl _) (mulRightT_basis_one W u)))
    (heckeSum_basis_decomp W y)

private theorem heckeMul_zero_right (W : CoxeterSystem) (x : HeckeElem W.Carrier) :
    heckeEq (heckeMul W x heckeZero) heckeZero :=
  heckeSum_foldl_zero W.elems _ (fun _ _ => heckeScale_zero _)

private theorem heckeMul_add_right (W : CoxeterSystem) (x y₁ y₂ : HeckeElem W.Carrier) :
    heckeEq (heckeMul W x (heckeAdd y₁ y₂)) (heckeAdd (heckeMul W x y₁) (heckeMul W x y₂)) := by
  unfold heckeMul
  refine heckeEq_trans ?_ (heckeSum_add W _ _)
  exact heckeSum_congr W _ _ (fun u w => lpMul_add_left (y₁ u) (y₂ u) (mulRightT W x u w))

private theorem heckeMul_scale_right (W : CoxeterSystem) (p : LPoly) (x y : HeckeElem W.Carrier) :
    heckeEq (heckeMul W x (heckeScale p y)) (heckeScale p (heckeMul W x y)) := by
  unfold heckeMul
  exact heckeEq_trans (heckeSum_congr W _ _ (fun u => heckeEq_symm (heckeScale_mul p (y u) _)))
    (heckeEq_symm (heckeSum_scale W p _))

private theorem heckeMul_mulRightTs (W : CoxeterSystem) (x y : HeckeElem W.Carrier) (s : Fin W.rank) :
    heckeEq (heckeMul W x (mulRightTs W y s)) (mulRightTs W (heckeMul W x y) s) := by
  have hbasis : ∀ u : W.Carrier,
      heckeEq (heckeMul W x (mulRightTs W (heckeBasis W u) s))
              (mulRightTs W (heckeMul W x (heckeBasis W u)) s) := by
    intro u
    have hlen := W.len_mul_gen u s
    by_cases hlt : W.len (W.mul u (W.gen s)) < W.len u
    · have h1 := mulRightTs_basis_desc W u s hlt
      have h2 := heckeMul_congr W (heckeEq_refl x) h1
      have h3 := heckeMul_add_right W x (heckeBasis W (W.mul u (W.gen s))) (heckeScale (lpSub lpV lpVInv) (heckeBasis W u))
      have h4 := heckeMul_scale_right W (lpSub lpV lpVInv) x (heckeBasis W u)
      have hL : heckeEq (heckeMul W x (mulRightTs W (heckeBasis W u) s))
          (heckeAdd (mulRightT W x (W.mul u (W.gen s))) (heckeScale (lpSub lpV lpVInv) (mulRightT W x u))) :=
        heckeEq_trans h2 (heckeEq_trans h3
          (heckeAdd_congr (heckeMul_basis_right W x _)
            (heckeEq_trans h4 (heckeScale_congr (lpEq_refl _) (heckeMul_basis_right W x u)))))
      have hdesc := mulRightT_mul_gen_desc W x u s hlt
      have hR : heckeEq (mulRightTs W (heckeMul W x (heckeBasis W u)) s)
          (heckeAdd (mulRightT W x (W.mul u (W.gen s))) (heckeScale (lpSub lpV lpVInv) (mulRightT W x u))) :=
        heckeEq_trans (mulRightTs_congr W (heckeMul_basis_right W x u) s)
          (heckeEq_trans (mulRightTs_congr W hdesc s)
            (heckeEq_trans (mulRightTs_sq W (mulRightT W x (W.mul u (W.gen s))) s)
              (heckeAdd_congr (heckeEq_refl _) (heckeScale_congr (lpEq_refl _) (heckeEq_symm hdesc)))))
      exact heckeEq_trans hL (heckeEq_symm hR)
    · have hasc : W.len u < W.len (W.mul u (W.gen s)) := by omega
      have h1 := mulRightTs_basis_asc W u s hasc
      exact heckeEq_trans (heckeMul_congr W (heckeEq_refl x) h1)
        (heckeEq_trans (heckeMul_basis_right W x (W.mul u (W.gen s)))
          (heckeEq_trans (mulRightT_mul_gen_asc W x u s hasc)
            (mulRightTs_congr W (heckeEq_symm (heckeMul_basis_right W x u)) s)))
  have hdec := heckeSum_basis_decomp W y
  have hL1 := heckeMul_congr W (heckeEq_refl x) (mulRightTs_congr W (heckeEq_symm hdec) s)
  have hL2 := heckeMul_congr W (heckeEq_refl x)
    (heckeSum_linear W (fun z => mulRightTs W z s)
      (fun _ _ h => mulRightTs_congr W h s) (mulRightTs_zero W s) (mulRightTs_add W · · s)
      (fun u => heckeScale (y u) (heckeBasis W u)))
  have hL3 := heckeSum_linear W (fun z => heckeMul W x z)
    (fun _ _ h => heckeMul_congr W (heckeEq_refl x) h) (heckeMul_zero_right W x) (heckeMul_add_right W x)
    (fun u => mulRightTs W (heckeScale (y u) (heckeBasis W u)) s)
  have hR1 := mulRightTs_congr W (heckeMul_congr W (heckeEq_refl x) (heckeEq_symm hdec)) s
  have hR2 := mulRightTs_congr W
    (heckeSum_linear W (fun z => heckeMul W x z)
      (fun _ _ h => heckeMul_congr W (heckeEq_refl x) h) (heckeMul_zero_right W x) (heckeMul_add_right W x)
      (fun u => heckeScale (y u) (heckeBasis W u))) s
  have hR3 := heckeSum_linear W (fun z => mulRightTs W z s)
    (fun _ _ h => mulRightTs_congr W h s) (mulRightTs_zero W s) (mulRightTs_add W · · s)
    (fun u => heckeMul W x (heckeScale (y u) (heckeBasis W u)))
  exact heckeEq_trans hL1 (heckeEq_trans hL2 (heckeEq_trans hL3
    (heckeEq_trans (heckeSum_congr W _ _ (fun u =>
      heckeEq_trans (heckeMul_congr W (heckeEq_refl x) (mulRightTs_scale W (y u) _ s))
        (heckeEq_trans (heckeMul_scale_right W (y u) x _)
          (heckeEq_trans (heckeScale_congr (lpEq_refl _) (hbasis u))
            (heckeEq_symm (heckeEq_trans (mulRightTs_congr W (heckeMul_scale_right W (y u) x _) s)
              (mulRightTs_scale W (y u) _ s)))))))
      (heckeEq_symm (heckeEq_trans hR1 (heckeEq_trans hR2 hR3))))))

private theorem heckeMul_mulRightTsInv (W : CoxeterSystem) (x y : HeckeElem W.Carrier) (s : Fin W.rank) :
    heckeEq (heckeMul W x (mulRightTsInv W y s)) (mulRightTsInv W (heckeMul W x y) s) := by
  have hsub : ∀ z, heckeEq (mulRightTsInv W z s)
      (heckeAdd (mulRightTs W z s) (heckeScale (lpNeg (lpSub lpV lpVInv)) z)) := by
    intro z w k
    have h := mulRightTsInv_eq_sub W z s w k
    dsimp only [heckeSub, heckeAdd, heckeScale] at h ⊢
    rw [h, lpCoeff_sub, lpCoeff_add]
    have hneg : lpCoeff (lpMul (lpNeg (lpSub lpV lpVInv)) (z w)) k =
        - lpCoeff (lpMul (lpSub lpV lpVInv) (z w)) k := by
      rw [lpCoeff_mul_v_minus_vinv]
      have h2 : lpNeg (lpSub lpV lpVInv) = [(1, -1), (-1, 1)] := rfl
      rw [h2, lpCoeff_mul_cons_left, lpCoeff_mul_cons_left]
      dsimp only
      have hz : lpCoeff (lpMul [] (z w)) k = 0 := rfl
      rw [hz, Int.add_zero]
      have hk : k - -1 = k + 1 := by omega
      rw [hk, Int.neg_mul, Int.one_mul, Int.one_mul]; omega
    rw [hneg]; omega
  exact heckeEq_trans (heckeMul_congr W (heckeEq_refl x) (hsub y))
    (heckeEq_trans (heckeMul_add_right W x _ _)
      (heckeEq_trans (heckeAdd_congr (heckeMul_mulRightTs W x y s) (heckeMul_scale_right W _ x y))
        (heckeEq_symm (hsub (heckeMul W x y)))))

private theorem heckeMul_mulRightT (W : CoxeterSystem) (x y : HeckeElem W.Carrier) (z : W.Carrier) :
    heckeEq (heckeMul W x (mulRightT W y z)) (mulRightT W (heckeMul W x y) z) := by
  have haux : ∀ n (z : W.Carrier), W.len z = n →
      heckeEq (heckeMul W x (mulRightT W y z)) (mulRightT W (heckeMul W x y) z) := by
    intro n
    induction n with
    | zero =>
      intro z hz
      have hz1 := (cox_len_eq_zero_iff W z).mp hz
      subst hz1
      exact heckeEq_trans (heckeMul_congr W (heckeEq_refl x) (mulRightT_one_right W y))
        (heckeEq_symm (mulRightT_one_right W (heckeMul W x y)))
    | succ n ih =>
      intro z hz
      have hne : z ≠ W.one := by intro h; subst h; rw [W.len_one] at hz; omega
      obtain ⟨s, hlt⟩ := W.exists_right_descent z hne
      have hlen := W.len_mul_gen z s
      have h1 := mulRightT_mul_gen_desc W y z s hlt
      have h2 := mulRightT_mul_gen_desc W (heckeMul W x y) z s hlt
      exact heckeEq_trans (heckeMul_congr W (heckeEq_refl x) h1)
        (heckeEq_trans (heckeMul_mulRightTs W x _ s)
          (heckeEq_trans (mulRightTs_congr W (ih (W.mul z (W.gen s)) (by omega)) s)
            (heckeEq_symm h2)))
  exact haux (W.len z) z rfl

private theorem heckeMul_assoc (W : CoxeterSystem) (x y z : HeckeElem W.Carrier) :
    heckeEq (heckeMul W (heckeMul W x y) z) (heckeMul W x (heckeMul W y z)) := by
  unfold heckeMul
  have hR := heckeSum_linear W (fun a => heckeMul W x a)
    (fun _ _ h => heckeMul_congr W (heckeEq_refl x) h)
    (heckeMul_zero_right W x) (heckeMul_add_right W x)
    (fun u => heckeScale (z u) (mulRightT W y u))
  exact heckeEq_trans
    (heckeSum_congr W _ _ (fun u =>
      heckeEq_trans (heckeScale_congr (lpEq_refl _) (heckeEq_symm (heckeMul_mulRightT W x y u)))
        (heckeEq_symm (heckeMul_scale_right W (z u) x (mulRightT W y u)))))
    (heckeEq_symm hR)

private theorem heckeMul_gen_right (W : CoxeterSystem) (x : HeckeElem W.Carrier) (s : Fin W.rank) :
    heckeEq (heckeMul W x (heckeBasis W (W.gen s))) (mulRightTs W x s) :=
  heckeEq_trans (heckeMul_basis_right W x (W.gen s)) (mulRightT_gen_right W x s)

private theorem heckeMul_gen_left (W : CoxeterSystem) (s : Fin W.rank) (y : HeckeElem W.Carrier) :
    heckeEq (heckeMul W (heckeBasis W (W.gen s)) y) (mulLeftTs W s y) := by
  have h1 : heckeEq (heckeBasis W (W.gen s)) (mulLeftTs W s (heckeBasis W W.one)) := by
    have h := mulLeftTs_basis_asc W s W.one (by rw [W.mul_one, W.len_one, cox_len_gen]; omega)
    rw [W.mul_one] at h
    exact heckeEq_symm h
  unfold heckeMul
  have hL : heckeEq (heckeSum W (fun u => heckeScale (y u) (mulRightT W (heckeBasis W (W.gen s)) u)))
      (heckeSum W (fun u => heckeScale (y u) (mulLeftTs W s (heckeBasis W u)))) :=
    heckeSum_congr W _ _ (fun u =>
      heckeScale_congr (lpEq_refl _)
        (heckeEq_trans (mulRightT_congr W u h1)
          (heckeEq_trans (heckeEq_symm (mulLeftTs_mulRightT_comm W s u (heckeBasis W W.one)))
            (mulLeftTs_congr W s (mulRightT_basis_one W u)))))
  have hR := heckeSum_linear W (mulLeftTs W s)
    (fun _ _ h => mulLeftTs_congr W s h) (mulLeftTs_zero W s) (mulLeftTs_add W s)
    (fun u => heckeScale (y u) (heckeBasis W u))
  exact heckeEq_trans hL
    (heckeEq_trans (heckeSum_congr W _ _ (fun u => heckeEq_symm (mulLeftTs_scale W s (y u) _)))
      (heckeEq_trans (heckeEq_symm hR) (mulLeftTs_congr W s (heckeSum_basis_decomp W y))))

private theorem barBasis_one (W : CoxeterSystem) :
    heckeEq (barBasis W W.one) (heckeBasis W W.one) := by
  rw [barBasis.eq_def]
  cases hd : findRightDescent W W.one with
  | none => exact heckeEq_refl _
  | some p => rcases p with ⟨s, hlt⟩; rw [W.len_one] at hlt; omega

private theorem heckeMul_barBasis_inv_right (W : CoxeterSystem) :
    ∀ n (w : W.Carrier), W.len w = n →
      heckeEq (heckeMul W (barBasis W w) (heckeBasis W (W.inv w))) (heckeBasis W W.one)
  | 0, w, h0 => by
    have hw := (cox_len_eq_zero_iff W w).mp h0
    subst hw
    rw [cox_inv_one]
    exact heckeEq_trans (heckeMul_congr W (barBasis_one W) (heckeEq_refl _)) (heckeMul_one_right W _)
  | n + 1, w, hn => by
    rw [barBasis.eq_def]
    cases hd : findRightDescent W w with
    | none =>
      have hw := cox_findRightDescent_none W w hd
      subst hw; rw [W.len_one] at hn; omega
    | some p =>
      rcases p with ⟨s, hlt⟩
      have hlen := W.len_mul_gen w s
      have hws : W.len (W.mul w (W.gen s)) = n := by omega
      have hinv : W.inv w = W.mul (W.gen s) (W.inv (W.mul w (W.gen s))) := by
        rw [cox_inv_mul, cox_inv_gen, ← W.mul_assoc, W.gen_sq, W.one_mul]
      have hTinv : heckeEq (heckeBasis W (W.inv w))
          (heckeMul W (heckeBasis W (W.gen s)) (heckeBasis W (W.inv (W.mul w (W.gen s))))) := by
        have hlt_inv : W.len (W.inv (W.mul w (W.gen s))) < W.len (W.mul (W.gen s) (W.inv (W.mul w (W.gen s)))) := by
          rw [← hinv, cox_len_inv, cox_len_inv]; exact hlt
        have h1 := mulLeftTs_basis_asc W s (W.inv (W.mul w (W.gen s))) hlt_inv
        rw [← hinv] at h1
        exact heckeEq_symm (heckeEq_trans (heckeMul_gen_left W s _) h1)
      exact heckeEq_trans (heckeMul_congr W (heckeEq_refl _) hTinv)
        (heckeEq_trans (heckeEq_symm (heckeMul_assoc W _ _ _))
          (heckeEq_trans (heckeMul_congr W (heckeEq_trans (heckeMul_gen_right W _ s)
            (mulRightTs_mulRightTsInv W _ s)) (heckeEq_refl _))
            (heckeMul_barBasis_inv_right W n (W.mul w (W.gen s)) hws)))

private theorem heckeMul_inv_barBasis_left (W : CoxeterSystem) :
    ∀ n (w : W.Carrier), W.len w = n →
      heckeEq (heckeMul W (heckeBasis W (W.inv w)) (barBasis W w)) (heckeBasis W W.one)
  | 0, w, h0 => by
    have hw := (cox_len_eq_zero_iff W w).mp h0
    subst hw
    rw [cox_inv_one]
    exact heckeEq_trans (heckeMul_congr W (heckeEq_refl _) (barBasis_one W)) (heckeMul_one_right W _)
  | n + 1, w, hn => by
    rw [barBasis.eq_def]
    cases hd : findRightDescent W w with
    | none =>
      have hw := cox_findRightDescent_none W w hd
      subst hw; rw [W.len_one] at hn; omega
    | some p =>
      rcases p with ⟨s, hlt⟩
      have hlen := W.len_mul_gen w s
      have hws : W.len (W.mul w (W.gen s)) = n := by omega
      have hinv : W.inv w = W.mul (W.gen s) (W.inv (W.mul w (W.gen s))) := by
        rw [cox_inv_mul, cox_inv_gen, ← W.mul_assoc, W.gen_sq, W.one_mul]
      have hTinv : heckeEq (heckeBasis W (W.inv w))
          (heckeMul W (heckeBasis W (W.gen s)) (heckeBasis W (W.inv (W.mul w (W.gen s))))) := by
        have hlt_inv : W.len (W.inv (W.mul w (W.gen s))) < W.len (W.mul (W.gen s) (W.inv (W.mul w (W.gen s)))) := by
          rw [← hinv, cox_len_inv, cox_len_inv]; exact hlt
        have h1 := mulLeftTs_basis_asc W s (W.inv (W.mul w (W.gen s))) hlt_inv
        rw [← hinv] at h1
        exact heckeEq_symm (heckeEq_trans (heckeMul_gen_left W s _) h1)
      have hTs1 : heckeEq (mulRightTsInv W (heckeBasis W (W.gen s)) s) (heckeBasis W W.one) := by
        have h := mulRightTs_basis_asc W W.one s (by rw [W.one_mul, W.len_one, cox_len_gen]; omega)
        rw [W.one_mul] at h
        exact heckeEq_trans (mulRightTsInv_congr W (heckeEq_symm h) s) (mulRightTsInv_mulRightTs W _ s)
      exact heckeEq_trans (heckeMul_mulRightTsInv W _ _ s)
        (heckeEq_trans (mulRightTsInv_congr W
          (heckeEq_trans (heckeMul_congr W hTinv (heckeEq_refl _))
            (heckeEq_trans (heckeMul_assoc W _ _ _)
              (heckeEq_trans (heckeMul_congr W (heckeEq_refl _) (heckeMul_inv_barBasis_left W n (W.mul w (W.gen s)) hws))
                (heckeMul_one_right W _)))) s)
          hTs1)

private theorem barBasis_mul_gen_desc (W : CoxeterSystem) (w : W.Carrier) (s : Fin W.rank)
    (hlt : W.len (W.mul w (W.gen s)) < W.len w) :
    heckeEq (barBasis W w) (mulRightTsInv W (barBasis W (W.mul w (W.gen s))) s) := by
  let B := mulRightTsInv W (barBasis W (W.mul w (W.gen s))) s
  have hinv : W.inv w = W.mul (W.gen s) (W.inv (W.mul w (W.gen s))) := by
    rw [cox_inv_mul, cox_inv_gen, ← W.mul_assoc, W.gen_sq, W.one_mul]
  have hTinv : heckeEq (heckeBasis W (W.inv w))
      (heckeMul W (heckeBasis W (W.gen s)) (heckeBasis W (W.inv (W.mul w (W.gen s))))) := by
    have hlt_inv : W.len (W.inv (W.mul w (W.gen s))) < W.len (W.mul (W.gen s) (W.inv (W.mul w (W.gen s)))) := by
      rw [← hinv, cox_len_inv, cox_len_inv]; exact hlt
    have h1 := mulLeftTs_basis_asc W s (W.inv (W.mul w (W.gen s))) hlt_inv
    rw [← hinv] at h1
    exact heckeEq_symm (heckeEq_trans (heckeMul_gen_left W s _) h1)
  have hBinv : heckeEq (heckeMul W B (heckeBasis W (W.inv w))) (heckeBasis W W.one) :=
    heckeEq_trans (heckeMul_congr W (heckeEq_refl B) hTinv)
      (heckeEq_trans (heckeEq_symm (heckeMul_assoc W B _ _))
        (heckeEq_trans (heckeMul_congr W (heckeEq_trans (heckeMul_gen_right W B s)
          (mulRightTs_mulRightTsInv W _ s)) (heckeEq_refl _))
          (heckeMul_barBasis_inv_right W (W.len (W.mul w (W.gen s))) (W.mul w (W.gen s)) rfl)))
  exact heckeEq_symm
    (heckeEq_trans (heckeEq_symm (heckeMul_one_right W B))
      (heckeEq_trans (heckeMul_congr W (heckeEq_refl B)
        (heckeEq_symm (heckeMul_inv_barBasis_left W (W.len w) w rfl)))
        (heckeEq_trans (heckeEq_symm (heckeMul_assoc W B _ _))
          (heckeEq_trans (heckeMul_congr W hBinv (heckeEq_refl _))
            (heckeMul_one_left W _)))))

private theorem barBasis_mul_gen_asc (W : CoxeterSystem) (w : W.Carrier) (s : Fin W.rank)
    (hlt : W.len w < W.len (W.mul w (W.gen s))) :
    heckeEq (barBasis W (W.mul w (W.gen s))) (mulRightTsInv W (barBasis W w) s) := by
  have h := barBasis_mul_gen_desc W (W.mul w (W.gen s)) s
    (by rw [cox_mul_gen_cancel_right]; exact hlt)
  rw [cox_mul_gen_cancel_right] at h
  exact h

private theorem barBasis_gen_mul_asc (W : CoxeterSystem) (s : Fin W.rank) (w : W.Carrier)
    (hlt : W.len w < W.len (W.mul (W.gen s) w)) :
    heckeEq (barBasis W (W.mul (W.gen s) w)) (mulLeftTsInv W s (barBasis W w)) := by
  let B := mulLeftTsInv W s (barBasis W w)
  have hinv : W.inv (W.mul (W.gen s) w) = W.mul (W.inv w) (W.gen s) := by
    rw [cox_inv_mul, cox_inv_gen]
  have hTinv : heckeEq (heckeBasis W (W.inv (W.mul (W.gen s) w)))
      (heckeMul W (heckeBasis W (W.inv w)) (heckeBasis W (W.gen s))) := by
    have hlt_inv : W.len (W.inv w) < W.len (W.mul (W.inv w) (W.gen s)) := by
      rw [← hinv, cox_len_inv, cox_len_inv]; exact hlt
    have h1 := mulRightTs_basis_asc W (W.inv w) s hlt_inv
    rw [← hinv] at h1
    exact heckeEq_symm (heckeEq_trans (heckeMul_gen_right W _ s) h1)
  have hinvB : heckeEq (heckeMul W (heckeBasis W (W.inv (W.mul (W.gen s) w))) B) (heckeBasis W W.one) :=
    heckeEq_trans (heckeMul_congr W hTinv (heckeEq_refl B))
      (heckeEq_trans (heckeMul_assoc W _ _ B)
        (heckeEq_trans (heckeMul_congr W (heckeEq_refl _)
          (heckeEq_trans (heckeMul_gen_left W s B) (mulLeftTs_mulLeftTsInv W s _)))
          (heckeMul_inv_barBasis_left W (W.len w) w rfl)))
  exact heckeEq_symm
    (heckeEq_trans (heckeEq_symm (heckeMul_one_left W B))
      (heckeEq_trans (heckeMul_congr W
        (heckeEq_symm (heckeMul_barBasis_inv_right W (W.len (W.mul (W.gen s) w)) (W.mul (W.gen s) w) rfl))
        (heckeEq_refl B))
        (heckeEq_trans (heckeMul_assoc W _ _ B)
          (heckeEq_trans (heckeMul_congr W (heckeEq_refl _) hinvB)
            (heckeMul_one_right W _)))))

private theorem barBasis_gen_mul_desc (W : CoxeterSystem) (s : Fin W.rank) (w : W.Carrier)
    (hlt : W.len (W.mul (W.gen s) w) < W.len w) :
    heckeEq (barBasis W w) (mulLeftTsInv W s (barBasis W (W.mul (W.gen s) w))) := by
  have h := barBasis_gen_mul_asc W s (W.mul (W.gen s) w)
    (by rw [cox_mul_gen_cancel_left]; exact hlt)
  rw [cox_mul_gen_cancel_left] at h
  exact h

private theorem heckeBar_congr (W : CoxeterSystem) {x y : HeckeElem W.Carrier}
    (h : heckeEq x y) : heckeEq (heckeBar W x) (heckeBar W y) :=
  heckeSum_congr W _ _ (fun u => heckeScale_congr (lpBar_congr (h u)) (heckeEq_refl _))

private theorem heckeBar_zero (W : CoxeterSystem) :
    heckeEq (heckeBar W heckeZero) heckeZero :=
  heckeSum_foldl_zero W.elems _ (fun _ _ => heckeScale_zero _)

private theorem heckeBar_add (W : CoxeterSystem) (x y : HeckeElem W.Carrier) :
    heckeEq (heckeBar W (heckeAdd x y)) (heckeAdd (heckeBar W x) (heckeBar W y)) := by
  unfold heckeBar
  refine heckeEq_trans ?_ (heckeSum_add W _ _)
  exact heckeSum_congr W _ _ (fun u =>
    heckeEq_trans (heckeScale_congr (lpBar_add (x u) (y u)) (heckeEq_refl _))
      (fun w => lpMul_add_left _ _ _))

private theorem heckeBar_scale (W : CoxeterSystem) (p : LPoly) (x : HeckeElem W.Carrier) :
    heckeEq (heckeBar W (heckeScale p x)) (heckeScale (lpBar p) (heckeBar W x)) := by
  unfold heckeBar
  exact heckeEq_trans
    (heckeSum_congr W _ _ (fun u =>
      heckeEq_trans (heckeScale_congr (lpBar_mul p (x u)) (heckeEq_refl _))
        (heckeEq_symm (heckeScale_mul (lpBar p) (lpBar (x u)) _))))
    (heckeEq_symm (heckeSum_scale W (lpBar p) _))

private theorem heckeBar_sub (W : CoxeterSystem) (x y : HeckeElem W.Carrier) :
    heckeEq (heckeBar W (heckeSub x y)) (heckeSub (heckeBar W x) (heckeBar W y)) := by
  have hsub : ∀ a b : HeckeElem W.Carrier,
      heckeEq (heckeSub a b) (heckeAdd a (heckeScale (lpMonom 0 (-1)) b)) := by
    intro a b w k
    unfold heckeSub heckeAdd heckeScale
    rw [lpCoeff_sub, lpCoeff_add, lpCoeff_mul_monom]
    have hk : k - 0 = k := by omega
    rw [hk]; omega
  exact heckeEq_trans (heckeBar_congr W (hsub x y))
    (heckeEq_trans (heckeBar_add W x _)
      (heckeEq_trans (heckeAdd_congr (heckeEq_refl _)
        (heckeEq_trans (heckeBar_scale W (lpMonom 0 (-1)) y)
          (heckeScale_congr (lpBar_monom_zero (-1)) (heckeEq_refl _))))
        (heckeEq_symm (hsub (heckeBar W x) (heckeBar W y)))))

private theorem heckeBar_basis (W : CoxeterSystem) (w : W.Carrier) :
    heckeEq (heckeBar W (heckeBasis W w)) (barBasis W w) := by
  let := W.decEq
  unfold heckeBar
  have hs := heckeSum_single W w (fun u => heckeScale (lpBar (heckeBasis W w u)) (barBasis W u))
    (fun u hne => by unfold heckeBasis; simp only [hne, ↓reduceIte]; exact heckeScale_zero _)
  refine heckeEq_trans hs ?_
  unfold heckeBasis; simp only [↓reduceIte]
  exact heckeEq_trans (heckeScale_congr (lpBar_monom_zero 1) (heckeEq_refl _)) (heckeScale_one _)

private theorem heckeBar_mulRightTs (W : CoxeterSystem) (x : HeckeElem W.Carrier) (s : Fin W.rank) :
    heckeEq (heckeBar W (mulRightTs W x s)) (mulRightTsInv W (heckeBar W x) s) := by
  have hbasis : ∀ u : W.Carrier,
      heckeEq (heckeBar W (mulRightTs W (heckeBasis W u) s))
              (mulRightTsInv W (heckeBar W (heckeBasis W u)) s) := by
    intro u
    have hlen := W.len_mul_gen u s
    by_cases hlt : W.len (W.mul u (W.gen s)) < W.len u
    · have h1 := mulRightTs_basis_desc W u s hlt
      have hbar_v : lpEq (lpBar (lpSub lpV lpVInv)) (lpNeg (lpSub lpV lpVInv)) := by
        intro k
        rw [lpCoeff_bar, lpCoeff_neg, lpCoeff_sub, lpCoeff_sub]
        have hv1 : lpCoeff lpV (-k) = lpCoeff lpVInv k := by
          unfold lpV lpVInv
          rw [lpCoeff_cons, lpCoeff_cons]
          have hz : lpCoeff [] (-k) = 0 := rfl
          have hz2 : lpCoeff [] k = 0 := rfl
          rw [hz, hz2, Int.add_zero, Int.add_zero]
          have hiff : ((1 : Int) == -k) = ((-1 : Int) == k) := by
            by_cases h : k = -1
            · subst h; rfl
            · have h1 : ((1 : Int) == -k) = false := beq_false_of_ne (by omega)
              have h2 : ((-1 : Int) == k) = false := beq_false_of_ne (by omega)
              rw [h1, h2]
          rw [hiff]
        have hv2 : lpCoeff lpVInv (-k) = lpCoeff lpV k := by
          unfold lpV lpVInv
          rw [lpCoeff_cons, lpCoeff_cons]
          have hz : lpCoeff [] (-k) = 0 := rfl
          have hz2 : lpCoeff [] k = 0 := rfl
          rw [hz, hz2, Int.add_zero, Int.add_zero]
          have hiff : ((-1 : Int) == -k) = ((1 : Int) == k) := by
            by_cases h : k = 1
            · subst h; rfl
            · have h1 : ((-1 : Int) == -k) = false := beq_false_of_ne (by omega)
              have h2 : ((1 : Int) == k) = false := beq_false_of_ne (by omega)
              rw [h1, h2]
          rw [hiff]
        rw [hv1, hv2]; omega
      have hL : heckeEq (heckeBar W (mulRightTs W (heckeBasis W u) s))
          (heckeSub (barBasis W (W.mul u (W.gen s))) (heckeScale (lpSub lpV lpVInv) (barBasis W u))) := by
        have ha := heckeEq_trans (heckeBar_congr W h1)
          (heckeEq_trans (heckeBar_add W _ _)
            (heckeAdd_congr (heckeBar_basis W _)
              (heckeEq_trans (heckeBar_scale W _ _)
                (heckeScale_congr hbar_v (heckeBar_basis W u)))))
        refine heckeEq_trans ha ?_
        intro w k
        unfold heckeAdd heckeSub heckeScale
        rw [lpCoeff_add, lpCoeff_sub]
        have hneg : lpCoeff (lpMul (lpNeg (lpSub lpV lpVInv)) (barBasis W u w)) k =
            - lpCoeff (lpMul (lpSub lpV lpVInv) (barBasis W u w)) k := by
          rw [lpCoeff_mul_v_minus_vinv]
          have h2 : lpNeg (lpSub lpV lpVInv) = [(1, -1), (-1, 1)] := rfl
          rw [h2, lpCoeff_mul_cons_left, lpCoeff_mul_cons_left]
          dsimp only
          have hz : lpCoeff (lpMul [] (barBasis W u w)) k = 0 := rfl
          rw [hz, Int.add_zero]
          have hk : k - -1 = k + 1 := by omega
          rw [hk, Int.neg_mul, Int.one_mul, Int.one_mul]; omega
        rw [hneg]; omega
      have hdesc := barBasis_mul_gen_desc W u s hlt
      have hR : heckeEq (mulRightTsInv W (heckeBar W (heckeBasis W u)) s)
          (heckeSub (barBasis W (W.mul u (W.gen s))) (heckeScale (lpSub lpV lpVInv) (barBasis W u))) :=
        heckeEq_trans (mulRightTsInv_congr W (heckeBar_basis W u) s)
          (heckeEq_trans (mulRightTsInv_congr W hdesc s)
            (heckeEq_trans (mulRightTsInv_sq W (barBasis W (W.mul u (W.gen s))) s)
              (heckeSub_congr (heckeEq_refl _) (heckeScale_congr (lpEq_refl _) (heckeEq_symm hdesc)))))
      exact heckeEq_trans hL (heckeEq_symm hR)
    · have hasc : W.len u < W.len (W.mul u (W.gen s)) := by omega
      exact heckeEq_trans (heckeBar_congr W (mulRightTs_basis_asc W u s hasc))
        (heckeEq_trans (heckeBar_basis W (W.mul u (W.gen s)))
          (heckeEq_trans (barBasis_mul_gen_asc W u s hasc)
            (mulRightTsInv_congr W (heckeEq_symm (heckeBar_basis W u)) s)))
  have hdec := heckeSum_basis_decomp W x
  have hL1 := heckeBar_congr W (mulRightTs_congr W (heckeEq_symm hdec) s)
  have hL2 := heckeBar_congr W
    (heckeSum_linear W (fun z => mulRightTs W z s)
      (fun _ _ h => mulRightTs_congr W h s) (mulRightTs_zero W s) (mulRightTs_add W · · s)
      (fun u => heckeScale (x u) (heckeBasis W u)))
  have hL3 := heckeSum_linear W (heckeBar W)
    (fun _ _ h => heckeBar_congr W h) (heckeBar_zero W) (heckeBar_add W)
    (fun u => mulRightTs W (heckeScale (x u) (heckeBasis W u)) s)
  have hR1 := mulRightTsInv_congr W (heckeBar_congr W (heckeEq_symm hdec)) s
  have hR2 := mulRightTsInv_congr W
    (heckeSum_linear W (heckeBar W)
      (fun _ _ h => heckeBar_congr W h) (heckeBar_zero W) (heckeBar_add W)
      (fun u => heckeScale (x u) (heckeBasis W u))) s
  have hR3 := heckeSum_linear W (fun z => mulRightTsInv W z s)
    (fun _ _ h => mulRightTsInv_congr W h s) (mulRightTsInv_zero W s) (mulRightTsInv_add W · · s)
    (fun u => heckeBar W (heckeScale (x u) (heckeBasis W u)))
  exact heckeEq_trans hL1 (heckeEq_trans hL2 (heckeEq_trans hL3
    (heckeEq_trans (heckeSum_congr W _ _ (fun u =>
      heckeEq_trans (heckeBar_congr W (mulRightTs_scale W (x u) _ s))
        (heckeEq_trans (heckeBar_scale W (x u) _)
          (heckeEq_trans (heckeScale_congr (lpEq_refl _) (hbasis u))
            (heckeEq_symm (heckeEq_trans (mulRightTsInv_congr W (heckeBar_scale W (x u) _) s)
              (mulRightTsInv_scale W (lpBar (x u)) _ s)))))))
      (heckeEq_symm (heckeEq_trans hR1 (heckeEq_trans hR2 hR3))))))

private theorem mulRightCs_eq_inv (W : CoxeterSystem) (x : HeckeElem W.Carrier) (s : Fin W.rank) :
    heckeEq (mulRightCs W x s) (heckeAdd (mulRightTsInv W x s) (heckeScale lpV x)) := by
  intro w k
  dsimp only [mulRightCs, mulRightTs, mulRightTsInv, heckeAdd, heckeScale]
  split
  · rw [lpCoeff_add, lpCoeff_add, lpCoeff_add, lpCoeff_mul_v_minus_vinv]
    have hv := lpCoeff_mul_monom 1 1 (x w) k
    have hvi := lpCoeff_mul_monom (-1) 1 (x w) k
    dsimp only [lpV, lpVInv, lpMonom] at hv hvi ⊢
    rw [hv, hvi]
    have hk : k - -1 = k + 1 := by omega
    rw [hk, Int.one_mul, Int.one_mul]; omega
  · rw [lpCoeff_add, lpCoeff_add, lpCoeff_sub, lpCoeff_mul_v_minus_vinv]
    have hv := lpCoeff_mul_monom 1 1 (x w) k
    have hvi := lpCoeff_mul_monom (-1) 1 (x w) k
    dsimp only [lpV, lpVInv, lpMonom] at hv hvi ⊢
    rw [hv, hvi]
    have hk : k - -1 = k + 1 := by omega
    rw [hk, Int.one_mul, Int.one_mul]; omega

private theorem heckeBar_mulRightCs (W : CoxeterSystem) (x : HeckeElem W.Carrier) (s : Fin W.rank) :
    heckeEq (heckeBar W (mulRightCs W x s)) (mulRightCs W (heckeBar W x) s) := by
  unfold mulRightCs
  have hbar_vi : lpEq (lpBar lpVInv) lpV := by
    intro k
    rw [lpCoeff_bar]
    have h1 := lpCoeff_monom (-1) 1 (-k)
    have h2 := lpCoeff_monom 1 1 k
    dsimp only [lpVInv, lpV, lpMonom] at h1 h2 ⊢
    rw [h1, h2]
    by_cases hk : k = 1
    · subst hk; simp
    · have ha : (-1 : Int) ≠ -k := by omega
      have hb : (1 : Int) ≠ k := by omega
      simp [ha, hb]
  exact heckeEq_trans (heckeBar_add W (mulRightTs W x s) (heckeScale lpVInv x))
    (heckeEq_trans (heckeAdd_congr (heckeBar_mulRightTs W x s)
      (heckeEq_trans (heckeBar_scale W lpVInv x) (heckeScale_congr hbar_vi (heckeEq_refl _))))
      (heckeEq_symm (mulRightCs_eq_inv W (heckeBar W x) s)))

private theorem mulLeftTsInv_zero (W : CoxeterSystem) (s : Fin W.rank) :
    heckeEq (mulLeftTsInv W s heckeZero) heckeZero := by
  intro w k
  dsimp only [mulLeftTsInv, heckeZero]
  split
  · rfl
  · rw [lpCoeff_sub, lpCoeff_mul_v_minus_vinv]; simp [lpCoeff_zero]

private theorem mulLeftTsInv_add (W : CoxeterSystem) (s : Fin W.rank) (x y : HeckeElem W.Carrier) :
    heckeEq (mulLeftTsInv W s (heckeAdd x y)) (heckeAdd (mulLeftTsInv W s x) (mulLeftTsInv W s y)) := by
  intro w k
  dsimp only [mulLeftTsInv, heckeAdd]
  split
  · simp only [lpCoeff_add]
  · simp only [lpCoeff_sub, lpCoeff_add, lpCoeff_mul_v_minus_vinv]; omega

private theorem mulLeftTsInv_scale (W : CoxeterSystem) (s : Fin W.rank) (p : LPoly) (x : HeckeElem W.Carrier) :
    heckeEq (mulLeftTsInv W s (heckeScale p x)) (heckeScale p (mulLeftTsInv W s x)) := by
  intro w k
  have h1 := mulLeftTsInv_eq_sub W s (heckeScale p x) w k
  have h3 := mulLeftTs_scale W s p x w k
  have h5 : lpEq (lpMul p (lpSub (mulLeftTs W s x w) (lpMul (lpSub lpV lpVInv) (x w))))
                 (lpSub (lpMul p (mulLeftTs W s x w)) (lpMul p (lpMul (lpSub lpV lpVInv) (x w)))) := by
    intro j
    have hsd : ∀ a b : LPoly, lpSub a b = lpAdd a (lpNeg b) := fun _ _ => rfl
    rw [hsd (mulLeftTs W s x w), hsd (lpMul p (mulLeftTs W s x w))]
    rw [lpMul_add_right p _ _ j, lpCoeff_add, lpCoeff_add]
    have hneg : lpCoeff (lpMul p (lpNeg (lpMul (lpSub lpV lpVInv) (x w)))) j =
        - lpCoeff (lpMul p (lpMul (lpSub lpV lpVInv) (x w))) j := by
      have hcomm1 := lpMul_comm p (lpNeg (lpMul (lpSub lpV lpVInv) (x w))) j
      have hcomm2 := lpMul_comm p (lpMul (lpSub lpV lpVInv) (x w)) j
      rw [hcomm1, hcomm2]
      clear h1 h3 hcomm1 hcomm2
      induction (lpMul (lpSub lpV lpVInv) (x w)) with
      | nil => rfl
      | cons t ts ih =>
        unfold lpNeg at ih ⊢
        simp only [List.map_cons, lpCoeff_mul_cons_left, ih]
        rw [Int.neg_mul]; omega
    rw [hneg, lpCoeff_neg]
  have h6 : lpEq (lpMul (lpSub lpV lpVInv) (lpMul p (x w))) (lpMul p (lpMul (lpSub lpV lpVInv) (x w))) :=
    lpEq_trans (lpEq_symm (lpMul_assoc _ p (x w)))
      (lpEq_trans (lpMul_congr (lpMul_comm _ p) (lpEq_refl _)) (lpMul_assoc p _ (x w)))
  have h7 := lpMul_congr_right p (mulLeftTsInv_eq_sub W s x w) k
  rw [h1]
  unfold heckeSub heckeScale at h1 h3 h7 ⊢
  rw [lpCoeff_sub, h3, h6 k, h7, h5 k, lpCoeff_sub]

private theorem mulLeftTs_basis_desc (W : CoxeterSystem) (s : Fin W.rank) (u : W.Carrier)
    (hlt : W.len (W.mul (W.gen s) u) < W.len u) :
    heckeEq (mulLeftTs W s (heckeBasis W u))
            (heckeAdd (heckeBasis W (W.mul (W.gen s) u)) (heckeScale (lpSub lpV lpVInv) (heckeBasis W u))) := by
  have h1 := mulLeftTs_basis_asc W s (W.mul (W.gen s) u) (by rw [cox_mul_gen_cancel_left]; exact hlt)
  rw [cox_mul_gen_cancel_left] at h1
  have hsq : ∀ z, heckeEq (mulLeftTs W s (mulLeftTs W s z))
      (heckeAdd z (heckeScale (lpSub lpV lpVInv) (mulLeftTs W s z))) := by
    intro z w k
    have ha : heckeEq (mulLeftTsInv W s (mulLeftTs W s z)) z := by
      intro v j
      dsimp only [mulLeftTsInv, mulLeftTs]
      have hc := cox_mul_gen_cancel_left W s v
      have hl := W.len_gen_mul s v
      by_cases h : W.len (W.mul (W.gen s) v) < W.len v
      · have hn : ¬ W.len v < W.len (W.mul (W.gen s) v) := by omega
        simp only [hc, h, hn, ↓reduceIte]
      · have h2 : W.len v < W.len (W.mul (W.gen s) v) := by omega
        simp only [hc, h, h2, ↓reduceIte, lpCoeff_sub, lpCoeff_add]; omega
    have hb := mulLeftTsInv_eq_sub W s (mulLeftTs W s z) w k
    have hc := ha w k
    dsimp only [heckeSub, heckeAdd, heckeScale] at hb ⊢
    rw [lpCoeff_sub] at hb
    rw [lpCoeff_add]; omega
  exact heckeEq_trans (mulLeftTs_congr W s (heckeEq_symm h1))
    (heckeEq_trans (hsq (heckeBasis W (W.mul (W.gen s) u)))
      (heckeAdd_congr (heckeEq_refl _) (heckeScale_congr (lpEq_refl _) h1)))

private theorem heckeBar_mulLeftTs (W : CoxeterSystem) (s : Fin W.rank) (x : HeckeElem W.Carrier) :
    heckeEq (heckeBar W (mulLeftTs W s x)) (mulLeftTsInv W s (heckeBar W x)) := by
  have hbasis : ∀ u : W.Carrier,
      heckeEq (heckeBar W (mulLeftTs W s (heckeBasis W u)))
              (mulLeftTsInv W s (heckeBar W (heckeBasis W u))) := by
    intro u
    have hlen := W.len_gen_mul s u
    by_cases hlt : W.len (W.mul (W.gen s) u) < W.len u
    · have h1 := mulLeftTs_basis_desc W s u hlt
      have hbar_v : lpEq (lpBar (lpSub lpV lpVInv)) (lpNeg (lpSub lpV lpVInv)) := by
        intro k
        rw [lpCoeff_bar, lpCoeff_neg, lpCoeff_sub, lpCoeff_sub]
        have hv1 : lpCoeff lpV (-k) = lpCoeff lpVInv k := by
          have ha := lpCoeff_monom 1 1 (-k)
          have hb := lpCoeff_monom (-1) 1 k
          dsimp only [lpV, lpVInv, lpMonom] at ha hb ⊢
          rw [ha, hb]
          by_cases h : k = -1
          · subst h; simp
          · have h1 : (1 : Int) ≠ -k := by omega
            have h2 : (-1 : Int) ≠ k := by omega
            simp [h1, h2]
        have hv2 : lpCoeff lpVInv (-k) = lpCoeff lpV k := by
          have ha := lpCoeff_monom (-1) 1 (-k)
          have hb := lpCoeff_monom 1 1 k
          dsimp only [lpV, lpVInv, lpMonom] at ha hb ⊢
          rw [ha, hb]
          by_cases h : k = 1
          · subst h; simp
          · have h1 : (-1 : Int) ≠ -k := by omega
            have h2 : (1 : Int) ≠ k := by omega
            simp [h1, h2]
        rw [hv1, hv2]; omega
      have hL : heckeEq (heckeBar W (mulLeftTs W s (heckeBasis W u)))
          (heckeSub (barBasis W (W.mul (W.gen s) u)) (heckeScale (lpSub lpV lpVInv) (barBasis W u))) := by
        have ha := heckeEq_trans (heckeBar_congr W h1)
          (heckeEq_trans (heckeBar_add W _ _)
            (heckeAdd_congr (heckeBar_basis W _)
              (heckeEq_trans (heckeBar_scale W _ _)
                (heckeScale_congr hbar_v (heckeBar_basis W u)))))
        refine heckeEq_trans ha ?_
        intro w k
        unfold heckeAdd heckeSub heckeScale
        rw [lpCoeff_add, lpCoeff_sub]
        have hneg : lpCoeff (lpMul (lpNeg (lpSub lpV lpVInv)) (barBasis W u w)) k =
            - lpCoeff (lpMul (lpSub lpV lpVInv) (barBasis W u w)) k := by
          rw [lpCoeff_mul_v_minus_vinv]
          have h2 : lpNeg (lpSub lpV lpVInv) = [(1, -1), (-1, 1)] := rfl
          rw [h2, lpCoeff_mul_cons_left, lpCoeff_mul_cons_left]
          dsimp only
          have hz : lpCoeff (lpMul [] (barBasis W u w)) k = 0 := rfl
          rw [hz, Int.add_zero]
          have hk : k - -1 = k + 1 := by omega
          rw [hk, Int.neg_mul, Int.one_mul, Int.one_mul]; omega
        rw [hneg]; omega
      have hdesc := barBasis_gen_mul_desc W s u hlt
      have hR : heckeEq (mulLeftTsInv W s (heckeBar W (heckeBasis W u)))
          (heckeSub (barBasis W (W.mul (W.gen s) u)) (heckeScale (lpSub lpV lpVInv) (barBasis W u))) :=
        heckeEq_trans (mulLeftTsInv_congr W s (heckeBar_basis W u))
          (heckeEq_trans (mulLeftTsInv_congr W s hdesc)
            (heckeEq_trans (mulLeftTsInv_sq W s (barBasis W (W.mul (W.gen s) u)))
              (heckeSub_congr (heckeEq_refl _) (heckeScale_congr (lpEq_refl _) (heckeEq_symm hdesc)))))
      exact heckeEq_trans hL (heckeEq_symm hR)
    · have hasc : W.len u < W.len (W.mul (W.gen s) u) := by omega
      exact heckeEq_trans (heckeBar_congr W (mulLeftTs_basis_asc W s u hasc))
        (heckeEq_trans (heckeBar_basis W (W.mul (W.gen s) u))
          (heckeEq_trans (barBasis_gen_mul_asc W s u hasc)
            (mulLeftTsInv_congr W s (heckeEq_symm (heckeBar_basis W u)))))
  have hdec := heckeSum_basis_decomp W x
  have hL1 := heckeBar_congr W (mulLeftTs_congr W s (heckeEq_symm hdec))
  have hL2 := heckeBar_congr W
    (heckeSum_linear W (mulLeftTs W s)
      (fun _ _ h => mulLeftTs_congr W s h) (mulLeftTs_zero W s) (mulLeftTs_add W s)
      (fun u => heckeScale (x u) (heckeBasis W u)))
  have hL3 := heckeSum_linear W (heckeBar W)
    (fun _ _ h => heckeBar_congr W h) (heckeBar_zero W) (heckeBar_add W)
    (fun u => mulLeftTs W s (heckeScale (x u) (heckeBasis W u)))
  have hR1 := mulLeftTsInv_congr W s (heckeBar_congr W (heckeEq_symm hdec))
  have hR2 := mulLeftTsInv_congr W s
    (heckeSum_linear W (heckeBar W)
      (fun _ _ h => heckeBar_congr W h) (heckeBar_zero W) (heckeBar_add W)
      (fun u => heckeScale (x u) (heckeBasis W u)))
  have hR3 := heckeSum_linear W (mulLeftTsInv W s)
    (fun _ _ h => mulLeftTsInv_congr W s h) (mulLeftTsInv_zero W s) (mulLeftTsInv_add W s)
    (fun u => heckeBar W (heckeScale (x u) (heckeBasis W u)))
  exact heckeEq_trans hL1 (heckeEq_trans hL2 (heckeEq_trans hL3
    (heckeEq_trans (heckeSum_congr W _ _ (fun u =>
      heckeEq_trans (heckeBar_congr W (mulLeftTs_scale W s (x u) _))
        (heckeEq_trans (heckeBar_scale W (x u) _)
          (heckeEq_trans (heckeScale_congr (lpEq_refl _) (hbasis u))
            (heckeEq_symm (heckeEq_trans (mulLeftTsInv_congr W s (heckeBar_scale W (x u) _))
              (mulLeftTsInv_scale W s (lpBar (x u)) _)))))))
      (heckeEq_symm (heckeEq_trans hR1 (heckeEq_trans hR2 hR3))))))

private theorem mulLeftCs_eq_inv (W : CoxeterSystem) (s : Fin W.rank) (x : HeckeElem W.Carrier) :
    heckeEq (mulLeftCs W s x) (heckeAdd (mulLeftTsInv W s x) (heckeScale lpV x)) := by
  intro w k
  dsimp only [mulLeftCs, mulLeftTs, mulLeftTsInv, heckeAdd, heckeScale]
  split
  · rw [lpCoeff_add, lpCoeff_add, lpCoeff_add, lpCoeff_mul_v_minus_vinv]
    have hv := lpCoeff_mul_monom 1 1 (x w) k
    have hvi := lpCoeff_mul_monom (-1) 1 (x w) k
    dsimp only [lpV, lpVInv, lpMonom] at hv hvi ⊢
    rw [hv, hvi]
    have hk : k - -1 = k + 1 := by omega
    rw [hk, Int.one_mul, Int.one_mul]; omega
  · rw [lpCoeff_add, lpCoeff_add, lpCoeff_sub, lpCoeff_mul_v_minus_vinv]
    have hv := lpCoeff_mul_monom 1 1 (x w) k
    have hvi := lpCoeff_mul_monom (-1) 1 (x w) k
    dsimp only [lpV, lpVInv, lpMonom] at hv hvi ⊢
    rw [hv, hvi]
    have hk : k - -1 = k + 1 := by omega
    rw [hk, Int.one_mul, Int.one_mul]; omega

private theorem heckeBar_mulLeftCs (W : CoxeterSystem) (s : Fin W.rank) (x : HeckeElem W.Carrier) :
    heckeEq (heckeBar W (mulLeftCs W s x)) (mulLeftCs W s (heckeBar W x)) := by
  unfold mulLeftCs
  have hbar_vi : lpEq (lpBar lpVInv) lpV := by
    intro k
    rw [lpCoeff_bar]
    have h1 := lpCoeff_monom (-1) 1 (-k)
    have h2 := lpCoeff_monom 1 1 k
    dsimp only [lpVInv, lpV, lpMonom] at h1 h2 ⊢
    rw [h1, h2]
    by_cases hk : k = 1
    · subst hk; simp
    · have ha : (-1 : Int) ≠ -k := by omega
      have hb : (1 : Int) ≠ k := by omega
      simp [ha, hb]
  exact heckeEq_trans (heckeBar_add W (mulLeftTs W s x) (heckeScale lpVInv x))
    (heckeEq_trans (heckeAdd_congr (heckeBar_mulLeftTs W s x)
      (heckeEq_trans (heckeBar_scale W lpVInv x) (heckeScale_congr hbar_vi (heckeEq_refl _))))
      (heckeEq_symm (mulLeftCs_eq_inv W s (heckeBar W x))))

private theorem barBasis_upper_tri (W : CoxeterSystem) :
    ∀ n (w : W.Carrier), W.len w = n →
      lpEq (barBasis W w w) lpOne ∧
      ∀ y, y ≠ w → W.len w ≤ W.len y → lpEq (barBasis W w y) lpZero
  | 0, w, h0 => by
    have hw := (cox_len_eq_zero_iff W w).mp h0
    subst hw
    let := W.decEq
    refine ⟨?_, ?_⟩
    · have h := barBasis_one W W.one
      unfold heckeBasis at h; simp only [↓reduceIte] at h; exact h
    · intro y hne _
      have h := barBasis_one W y
      unfold heckeBasis at h; simp only [hne, ↓reduceIte] at h; exact h
  | n + 1, w, hn => by
    have hne : w ≠ W.one := by intro h; subst h; rw [W.len_one] at hn; omega
    obtain ⟨s, hlt⟩ := W.exists_right_descent w hne
    have hlen := W.len_mul_gen w s
    have hws : W.len (W.mul w (W.gen s)) = n := by omega
    obtain ⟨ih1, ih2⟩ := barBasis_upper_tri W n (W.mul w (W.gen s)) hws
    have hdesc := barBasis_mul_gen_desc W w s hlt
    refine ⟨?_, ?_⟩
    · have hw := hdesc w
      unfold mulRightTsInv at hw
      simp only [hlt, ↓reduceIte] at hw
      exact lpEq_trans hw ih1
    · intro y hney hle
      have hy := hdesc y
      unfold mulRightTsInv at hy
      have hly := W.len_mul_gen y s
      by_cases hlt_y : W.len (W.mul y (W.gen s)) < W.len y
      · simp only [hlt_y, ↓reduceIte] at hy
        have hne_ys : W.mul y (W.gen s) ≠ W.mul w (W.gen s) := by
          intro h; apply hney
          calc y = W.mul (W.mul y (W.gen s)) (W.gen s) := (cox_mul_gen_cancel_right W y s).symm
            _ = W.mul (W.mul w (W.gen s)) (W.gen s) := by rw [h]
            _ = w := cox_mul_gen_cancel_right W w s
        exact lpEq_trans hy (ih2 (W.mul y (W.gen s)) hne_ys (by omega))
      · simp only [hlt_y, ↓reduceIte] at hy
        have hne_ys : W.mul y (W.gen s) ≠ W.mul w (W.gen s) := by
          intro h; have h1 : W.len (W.mul y (W.gen s)) = W.len y + 1 := by omega
          rw [h] at h1; omega
        have hne_y : y ≠ W.mul w (W.gen s) := by
          intro h; rw [h] at hle; omega
        have h01 := ih2 (W.mul y (W.gen s)) hne_ys (by omega)
        have h02 := ih2 y hne_y (by omega)
        intro k
        rw [hy k, lpCoeff_sub, h01 k, lpCoeff_zero]
        have hm := lpMul_congr_right (lpSub lpV lpVInv) h02 k
        rw [hm, lpMul_zero_right _ k, lpCoeff_zero]
        omega

/-! #### Part E: Kazhdan–Lusztig `C'`-Basis Existence, Uniqueness & Structure Constants -/

private def maxLenOf (W : CoxeterSystem) : Nat :=
  W.elems.foldl (fun m x => Nat.max m (W.len x)) 0

private theorem len_le_maxLen (W : CoxeterSystem) (w : W.Carrier) : W.len w ≤ maxLenOf W := by
  have haux : ∀ (l : List W.Carrier) (m : Nat),
      m ≤ l.foldl (fun acc x => Nat.max acc (W.len x)) m ∧
      ∀ x ∈ l, W.len x ≤ l.foldl (fun acc x => Nat.max acc (W.len x)) m := by
    intro l
    induction l with
    | nil => intro m; exact ⟨Nat.le_refl m, fun _ h => by cases h⟩
    | cons a as ih =>
      intro m
      simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (Nat.max m (W.len a))
      refine ⟨Nat.le_trans (Nat.le_max_left m (W.len a)) h1, ?_⟩
      intro x hx
      cases List.mem_cons.mp hx with
      | inl heq => subst heq; exact Nat.le_trans (Nat.le_max_right m (W.len x)) h1
      | inr hx' => exact h2 x hx'
  exact (haux W.elems 0).2 w (W.elems_complete w)

/-- Single-element uniqueness: any bar-invariant `E` with `E w = 1`, `E y = 0` for `y ≠ w, ℓ(y) ≥ ℓ(w)`,
and strictly negative `v`-powers off-diagonal is uniquely determined. -/
private theorem kl_elem_unique (W : CoxeterSystem) (w : W.Carrier) (E₁ E₂ : HeckeElem W.Carrier)
    (h1_diag : lpEq (E₁ w) lpOne) (h1_neg : ∀ y, y ≠ w → ∀ k : Int, 0 ≤ k → lpCoeff (E₁ y) k = 0)
    (h1_bar : heckeEq (heckeBar W E₁) E₁)
    (h2_diag : lpEq (E₂ w) lpOne) (h2_neg : ∀ y, y ≠ w → ∀ k : Int, 0 ≤ k → lpCoeff (E₂ y) k = 0)
    (h2_bar : heckeEq (heckeBar W E₂) E₂) :
    heckeEq E₁ E₂ := by
  let D : HeckeElem W.Carrier := heckeSub E₁ E₂
  have hD_bar : heckeEq (heckeBar W D) D :=
    heckeEq_trans (heckeBar_sub W E₁ E₂) (heckeSub_congr h1_bar h2_bar)
  have hD_neg : ∀ y (k : Int), 0 ≤ k → lpCoeff (D y) k = 0 := by
    intro y k hk
    unfold D heckeSub
    rw [lpCoeff_sub]
    let := W.decEq
    by_cases hy : y = w
    · subst hy; rw [h1_diag k, h2_diag k]; omega
    · rw [h1_neg y hy k hk, h2_neg y hy k hk]; omega
  have hD_zero : ∀ d (y : W.Carrier), maxLenOf W ≤ W.len y + d → lpEq (D y) lpZero := by
    intro d
    induction d with
    | zero =>
      intro y hy
      have hbar_y : lpEq (D y) (lpBar (D y)) := by
        have h1 := heckeEq_symm hD_bar y
        unfold heckeBar at h1
        have hsingle := heckeSum_pt_single W y (fun u => heckeScale (lpBar (D u)) (barBasis W u)) y
          (fun u hne => by
            have hle : W.len u ≤ W.len y := by have := len_le_maxLen W u; omega
            exact lpEq_trans (lpMul_congr_right _ ((barBasis_upper_tri W (W.len u) u rfl).2 y (Ne.symm hne) hle))
              (lpMul_zero_right _))
        exact lpEq_trans h1 (lpEq_trans hsingle
          (lpEq_trans (lpMul_congr_right _ (barBasis_upper_tri W (W.len y) y rfl).1) (lpMul_one_right _)))
      exact lpBar_eq_neg_implies_zero (D y) (lpEq_symm hbar_y) (hD_neg y)
    | succ d ih =>
      intro y hy
      have hbar_y : lpEq (D y) (lpBar (D y)) := by
        have h1 := heckeEq_symm hD_bar y
        unfold heckeBar at h1
        have hsingle := heckeSum_pt_single W y (fun u => heckeScale (lpBar (D u)) (barBasis W u)) y
          (fun u hne => by
            by_cases hle : W.len u ≤ W.len y
            · exact lpEq_trans (lpMul_congr_right _ ((barBasis_upper_tri W (W.len u) u rfl).2 y (Ne.symm hne) hle))
                (lpMul_zero_right _)
            · have hDu := ih u (by omega)
              have hbar0 : lpEq (lpBar (D u)) lpZero := fun k => by rw [lpCoeff_bar, hDu (-k)]; rfl
              exact lpEq_trans (lpMul_congr hbar0 (lpEq_refl _)) (lpMul_zero_left _))
        exact lpEq_trans h1 (lpEq_trans hsingle
          (lpEq_trans (lpMul_congr_right _ (barBasis_upper_tri W (W.len y) y rfl).1) (lpMul_one_right _)))
      exact lpBar_eq_neg_implies_zero (D y) (lpEq_symm hbar_y) (hD_neg y)
  intro y k
  have hz := hD_zero (maxLenOf W) y (by omega) k
  unfold D heckeSub at hz
  rw [lpCoeff_sub, lpCoeff_zero] at hz
  omega

private theorem kl_basis_unique (W : CoxeterSystem) (C₁ C₂ : W.Carrier → HeckeElem W.Carrier)
    (h1 : IsKLBasis W C₁) (h2 : IsKLBasis W C₂) : ∀ w, heckeEq (C₁ w) (C₂ w) :=
  fun w => kl_elem_unique W w (C₁ w) (C₂ w) (h1.1 w) (h1.2.2.1 w) (h1.2.2.2 w)
    (h2.1 w) (h2.2.2.1 w) (h2.2.2.2 w)

/-- Explicit recursive construction of the Kazhdan–Lusztig `C'`-basis. -/
private def klElem (W : CoxeterSystem) (w : W.Carrier) : HeckeElem W.Carrier :=
  match findRightDescent W w with
  | none => heckeBasis W W.one
  | some ⟨s, hlt⟩ =>
    have : W.len (W.mul w (W.gen s)) < W.len w := hlt
    let base := mulRightCs W (klElem W (W.mul w (W.gen s))) s
    heckeSub base (heckeSum W (fun y =>
      if _ : W.len y < W.len w then
        heckeScale (lpMonom 0 (lpCoeff (base y) 0)) (klElem W y)
      else heckeZero))
termination_by W.len w

private theorem mulRightCs_coord (W : CoxeterSystem) (x : HeckeElem W.Carrier) (s : Fin W.rank)
    (y : W.Carrier) (k : Int) :
    lpCoeff (mulRightCs W x s y) k =
      lpCoeff (x (W.mul y (W.gen s))) k +
      if W.len (W.mul y (W.gen s)) < W.len y then lpCoeff (x y) (k - 1) else lpCoeff (x y) (k + 1) := by
  unfold mulRightCs mulRightTs heckeAdd heckeScale
  by_cases hlt : W.len (W.mul y (W.gen s)) < W.len y
  · simp only [hlt, ↓reduceIte, lpCoeff_add, lpCoeff_mul_v_minus_vinv]
    have hvi := lpCoeff_mul_monom (-1) 1 (x y) k
    dsimp only [lpVInv, lpMonom] at hvi ⊢
    rw [hvi]
    have hk : k - -1 = k + 1 := by omega
    rw [hk, Int.one_mul]; omega
  · simp only [hlt, ↓reduceIte, lpCoeff_add]
    have hvi := lpCoeff_mul_monom (-1) 1 (x y) k
    dsimp only [lpVInv, lpMonom] at hvi ⊢
    rw [hvi]
    have hk : k - -1 = k + 1 := by omega
    rw [hk, Int.one_mul]

/-- Key induction step for KL basis construction (also reused for Part 2). -/
private theorem kl_step_properties (W : CoxeterSystem) (C : W.Carrier → HeckeElem W.Carrier)
    (w : W.Carrier) (s : Fin W.rank) (hlt : W.len (W.mul w (W.gen s)) < W.len w)
    (hC_lt : ∀ u, W.len u < W.len w →
      lpEq (C u u) lpOne ∧
      (∀ y, y ≠ u → W.len u ≤ W.len y → lpEq (C u y) lpZero) ∧
      (∀ y, y ≠ u → ∀ k : Int, 0 ≤ k → lpCoeff (C u y) k = 0) ∧
      heckeEq (heckeBar W (C u)) (C u)) :
    let base := mulRightCs W (C (W.mul w (W.gen s))) s
    let E := heckeSub base (heckeSum W (fun y =>
      if _ : W.len y < W.len w then heckeScale (lpMonom 0 (lpCoeff (base y) 0)) (C y) else heckeZero))
    lpEq (E w) lpOne ∧
    (∀ y, y ≠ w → W.len w ≤ W.len y → lpEq (E y) lpZero) ∧
    (∀ y, y ≠ w → ∀ k : Int, 0 ≤ k → lpCoeff (E y) k = 0) ∧
    heckeEq (heckeBar W E) E := by
  let ws := W.mul w (W.gen s)
  have hlen_w := W.len_mul_gen w s
  have hws_lt : W.len ws < W.len w := hlt
  obtain ⟨hws_diag, hws_tri, hws_neg, hws_bar⟩ := hC_lt ws hws_lt
  let base := mulRightCs W (C ws) s
  let subTerm : W.Carrier → HeckeElem W.Carrier := fun y =>
    if _ : W.len y < W.len w then heckeScale (lpMonom 0 (lpCoeff (base y) 0)) (C y) else heckeZero
  let subSum := heckeSum W subTerm
  let E := heckeSub base subSum
  have hsub_ge : ∀ y, W.len w ≤ W.len y → lpEq (subSum y) lpZero := by
    intro y hle
    exact heckeSum_pt_zero W subTerm y (fun a => by
      dsimp only [subTerm]
      by_cases ha : W.len a < W.len w
      · simp only [ha, ↓reduceDIte]
        have hne : y ≠ a := by intro h; subst h; omega
        exact lpEq_trans (lpMul_congr_right _ ((hC_lt a ha).2.1 y hne (by omega))) (lpMul_zero_right _)
      · simp only [ha, ↓reduceDIte]; exact lpEq_refl _)
  have hsub_lt : ∀ y, W.len y < W.len w → ∀ k : Int, 0 ≤ k →
      lpCoeff (subSum y) k = if k = 0 then lpCoeff (base y) 0 else 0 := by
    intro y hylt k hk
    have hpt := heckeSum_pt_single_coeff W y subTerm y k (fun u hne => by
      dsimp only [subTerm]
      by_cases hu : W.len u < W.len w
      · simp only [hu, ↓reduceDIte]
        unfold heckeScale
        rw [lpCoeff_mul_monom]
        have hk0 : k - 0 = k := by omega
        rw [hk0, (hC_lt u hu).2.2.1 y (Ne.symm hne) k hk, Int.mul_zero]
      · simp only [hu, ↓reduceDIte]; rfl)
    dsimp only [subSum]
    rw [hpt]
    dsimp only [subTerm]
    simp only [hylt, ↓reduceDIte]
    unfold heckeScale
    rw [lpCoeff_mul_monom]
    have hk0 : k - 0 = k := by omega
    rw [hk0, (hC_lt y hylt).1 k, lpCoeff_one]
    by_cases h0 : k = 0
    · simp [h0]
    · simp [h0]
  -- 1. Leading term `E w = 1`
  have hE_diag : lpEq (E w) lpOne := by
    intro k
    unfold E heckeSub
    rw [lpCoeff_sub, hsub_ge w (Nat.le_refl _) k, lpCoeff_zero, Int.sub_zero]
    rw [mulRightCs_coord]
    simp only [hlt, ↓reduceIte]
    have hne : w ≠ ws := by intro h; dsimp only [ws] at h; rw [← h] at hlt; omega
    rw [hws_diag k, hws_tri w hne (by omega) (k - 1), lpCoeff_zero, Int.add_zero]
  -- 2. Upper triangularity `y ≠ w, len w ≤ len y → E y = 0`
  have hE_tri : ∀ y, y ≠ w → W.len w ≤ W.len y → lpEq (E y) lpZero := by
    intro y hney hle k
    unfold E heckeSub
    rw [lpCoeff_sub, hsub_ge y hle k, lpCoeff_zero, Int.sub_zero, mulRightCs_coord]
    have hne_y : y ≠ ws := by intro h; rw [h] at hle; omega
    have hne_ys : W.mul y (W.gen s) ≠ ws := by
      intro h; apply hney
      calc y = W.mul (W.mul y (W.gen s)) (W.gen s) := (cox_mul_gen_cancel_right W y s).symm
        _ = W.mul ws (W.gen s) := by rw [h]
        _ = w := cox_mul_gen_cancel_right W w s
    have hly := W.len_mul_gen y s
    have h1 := hws_tri (W.mul y (W.gen s)) hne_ys (by omega) k
    have h2 := hws_tri y hne_y (by omega)
    rw [h1, lpCoeff_zero, Int.zero_add]
    split
    · rw [h2 (k - 1)]; rfl
    · rw [h2 (k + 1)]; rfl
  -- 3. Strictly negative powers off-diagonal
  have hE_neg : ∀ y, y ≠ w → ∀ k : Int, 0 ≤ k → lpCoeff (E y) k = 0 := by
    intro y hney k hk
    by_cases hle : W.len w ≤ W.len y
    · exact hE_tri y hney hle k
    · have hylt : W.len y < W.len w := by omega
      unfold E heckeSub
      rw [lpCoeff_sub, hsub_lt y hylt k hk]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · simp only [hk0, ↓reduceIte, Int.sub_zero]
        rw [mulRightCs_coord]
        have h1 : lpCoeff (C ws (W.mul y (W.gen s))) k = 0 := by
          let := W.decEq
          by_cases hys : W.mul y (W.gen s) = ws
          · rw [hys, hws_diag k, lpCoeff_one]; simp [hk0]
          · exact hws_neg (W.mul y (W.gen s)) hys k hk
        have h2 : (if W.len (W.mul y (W.gen s)) < W.len y then lpCoeff (C ws y) (k - 1)
                   else lpCoeff (C ws y) (k + 1)) = 0 := by
          let := W.decEq
          by_cases hys : y = ws
          · subst hys
            have hnot : ¬ W.len (W.mul ws (W.gen s)) < W.len ws := by
              have hc : W.mul ws (W.gen s) = w := cox_mul_gen_cancel_right W w s
              rw [hc]; omega
            simp only [hnot, ↓reduceIte]
            rw [hws_diag (k + 1), lpCoeff_one]
            have hk1 : k + 1 ≠ 0 := by omega
            simp [hk1]
          · split
            · exact hws_neg y hys (k - 1) (by omega)
            · exact hws_neg y hys (k + 1) (by omega)
        rw [h1, h2]; omega
  -- 4. Bar-invariance
  have hE_bar : heckeEq (heckeBar W E) E := by
    have hbase_bar : heckeEq (heckeBar W base) base :=
      heckeEq_trans (heckeBar_mulRightCs W (C ws) s) (by
        unfold mulRightCs
        exact heckeAdd_congr (mulRightTs_congr W hws_bar s) (heckeScale_congr (lpEq_refl _) hws_bar))
    have hsub_bar : heckeEq (heckeBar W subSum) subSum :=
      heckeEq_trans (heckeSum_linear W (heckeBar W)
        (fun _ _ h => heckeBar_congr W h) (heckeBar_zero W) (heckeBar_add W) subTerm)
        (heckeSum_congr W _ _ (fun y => by
          dsimp only [subTerm]
          by_cases hy : W.len y < W.len w
          · simp only [hy, ↓reduceDIte]
            exact heckeEq_trans (heckeBar_scale W _ _)
              (heckeScale_congr (lpBar_monom_zero _) (hC_lt y hy).2.2.2)
          · simp only [hy, ↓reduceDIte]; exact heckeBar_zero W))
    exact heckeEq_trans (heckeBar_sub W base subSum) (heckeSub_congr hbase_bar hsub_bar)
  exact ⟨hE_diag, hE_tri, hE_neg, hE_bar⟩

private theorem kl_basis_exists (W : CoxeterSystem) : IsKLBasis W (klElem W) := by
  have haux : ∀ n w, W.len w < n →
      lpEq (klElem W w w) lpOne ∧
      (∀ y, y ≠ w → W.len w ≤ W.len y → lpEq (klElem W w y) lpZero) ∧
      (∀ y, y ≠ w → ∀ k : Int, 0 ≤ k → lpCoeff (klElem W w y) k = 0) ∧
      heckeEq (heckeBar W (klElem W w)) (klElem W w) := by
    intro n
    induction n with
    | zero => intro w hw; omega
    | succ n ih =>
      intro w hw
      rw [klElem.eq_def]
      cases hd : findRightDescent W w with
      | none =>
        have hw1 := cox_findRightDescent_none W w hd
        subst hw1
        let := W.decEq
        refine ⟨?_, ?_, ?_, ?_⟩
        · unfold heckeBasis; simp only [↓reduceIte]; exact lpEq_refl _
        · intro y hne _; unfold heckeBasis; simp only [hne, ↓reduceIte]; exact lpEq_refl _
        · intro y hne k _; unfold heckeBasis; simp only [hne, ↓reduceIte]; rfl
        · exact heckeEq_trans (heckeBar_basis W W.one) (barBasis_one W)
      | some p =>
        rcases p with ⟨s, hlt⟩
        have hstep := kl_step_properties W (klElem W) w s hlt
          (fun u hu => ih u (by omega))
        simpa only [] using hstep
  refine ⟨fun w => (haux (W.len w + 1) w (by omega)).1,
          fun w => (haux (W.len w + 1) w (by omega)).2.1,
          fun w => (haux (W.len w + 1) w (by omega)).2.2.1,
          fun w => (haux (W.len w + 1) w (by omega)).2.2.2⟩

/-- Uniqueness of coefficients in the KL `C'`-basis (by unitriangularity). -/
private theorem kl_basis_linear_indep (W : CoxeterSystem) (C : W.Carrier → HeckeElem W.Carrier)
    (hC : IsKLBasis W C) (p q : W.Carrier → LPoly)
    (heq : heckeEq (heckeSum W (fun z => heckeScale (p z) (C z)))
                   (heckeSum W (fun z => heckeScale (q z) (C z)))) :
    ∀ z, lpEq (p z) (q z) := by
  have haux : ∀ d z, maxLenOf W ≤ W.len z + d → lpEq (p z) (q z) := by
    intro d
    induction d with
    | zero =>
      intro z hz
      have eval_sum : ∀ r : W.Carrier → LPoly,
          lpEq ((heckeSum W (fun u => heckeScale (r u) (C u))) z) (r z) := by
        intro r
        have h1 := heckeSum_pt_single W z (fun u => heckeScale (r u) (C u)) z (fun u hne => by
          have hle : W.len u ≤ W.len z := by have := len_le_maxLen W u; omega
          exact lpEq_trans (lpMul_congr_right _ (hC.2.1 u z (Ne.symm hne) hle)) (lpMul_zero_right _))
        exact lpEq_trans h1 (lpEq_trans (lpMul_congr_right _ (hC.1 z)) (lpMul_one_right _))
      exact lpEq_trans (lpEq_symm (eval_sum p)) (lpEq_trans (heq z) (eval_sum q))
    | succ d ih =>
      intro z hz
      -- Subtract the two sums: `∑ u, (p u - q u) C_u = 0`
      have hdiff : lpEq ((heckeSum W (fun u => heckeScale (lpSub (p u) (q u)) (C u))) z) lpZero := by
        have h1 : heckeEq (heckeSum W (fun u => heckeScale (lpSub (p u) (q u)) (C u)))
            (heckeSub (heckeSum W (fun u => heckeScale (p u) (C u)))
                      (heckeSum W (fun u => heckeScale (q u) (C u)))) := by
          have hsub_f : ∀ (l : List W.Carrier),
              heckeEq (l.foldl (fun acc u => heckeAdd acc (heckeScale (lpSub (p u) (q u)) (C u))) heckeZero)
                      (heckeSub (l.foldl (fun acc u => heckeAdd acc (heckeScale (p u) (C u))) heckeZero)
                                (l.foldl (fun acc u => heckeAdd acc (heckeScale (q u) (C u))) heckeZero)) := by
            intro l
            induction l with
            | nil => intro w k; simp [heckeSub, heckeZero, lpCoeff_sub, lpCoeff_zero]
            | cons a as ihl =>
              simp only [List.foldl_cons]
              have s1 := heckeSum_foldl_shift as (fun u => heckeScale (lpSub (p u) (q u)) (C u))
                (heckeAdd heckeZero (heckeScale (lpSub (p a) (q a)) (C a)))
              have s2 := heckeSum_foldl_shift as (fun u => heckeScale (p u) (C u))
                (heckeAdd heckeZero (heckeScale (p a) (C a)))
              have s3 := heckeSum_foldl_shift as (fun u => heckeScale (q u) (C u))
                (heckeAdd heckeZero (heckeScale (q a) (C a)))
              intro w k
              have hsc : lpCoeff (lpMul (lpSub (p a) (q a)) (C a w)) k =
                  lpCoeff (lpMul (p a) (C a w)) k - lpCoeff (lpMul (q a) (C a w)) k := by
                have hcomm := lpMul_comm (lpSub (p a) (q a)) (C a w) k
                have hcp := lpMul_comm (p a) (C a w) k
                have hcq := lpMul_comm (q a) (C a w) k
                rw [hcomm, hcp, hcq]
                unfold lpSub
                rw [lpMul_add_right _ _ _ k, lpCoeff_add]
                have hneg : lpCoeff (lpMul (C a w) (lpNeg (q a))) k = - lpCoeff (lpMul (C a w) (q a)) k := by
                  have h1 := lpMul_comm (C a w) (lpNeg (q a)) k
                  have h2 := lpMul_comm (C a w) (q a) k
                  rw [h1, h2]
                  clear s1 s2 s3 ihl hcomm hcp hcq h1 h2
                  induction (q a) with
                  | nil => rfl
                  | cons t ts iht =>
                    unfold lpNeg at iht ⊢
                    simp only [List.map_cons, lpCoeff_mul_cons_left, iht]
                    rw [Int.neg_mul]; omega
                rw [hneg]; omega
              have c1 := s1 w k; have c2 := s2 w k; have c3 := s3 w k; have ci := ihl w k
              simp only [heckeSub, heckeAdd, heckeScale, heckeZero, lpCoeff_sub, lpCoeff_add, lpCoeff_zero] at c1 c2 c3 ci ⊢
              omega
          exact hsub_f W.elems
        intro k
        rw [h1 z k]
        unfold heckeSub
        rw [lpCoeff_sub, heq z k, lpCoeff_zero]; omega
      have hterm0 : ∀ u, u ≠ z → lpEq (heckeScale (lpSub (p u) (q u)) (C u) z) lpZero := by
        intro u hne
        by_cases hle : W.len u ≤ W.len z
        · exact lpEq_trans (lpMul_congr_right _ (hC.2.1 u z (Ne.symm hne) hle)) (lpMul_zero_right _)
        · have hu := ih u (by omega)
          have hsub0 : lpEq (lpSub (p u) (q u)) lpZero := fun k => by rw [lpCoeff_sub, hu k, lpCoeff_zero]; omega
          exact lpEq_trans (lpMul_congr hsub0 (lpEq_refl _)) (lpMul_zero_left _)
      have h1 := heckeSum_pt_single W z (fun u => heckeScale (lpSub (p u) (q u)) (C u)) z hterm0
      have hsz := lpEq_trans (lpEq_symm (lpEq_trans h1 (lpEq_trans (lpMul_congr_right _ (hC.1 z)) (lpMul_one_right _)))) hdiff
      intro k
      have c := hsz k
      rw [lpCoeff_sub, lpCoeff_zero] at c
      omega
  exact fun z => haux (maxLenOf W) z (by omega)

/-! #### Part F: Simple Reflection Proportionality (Part 2) & Parabolic Longest Element (Part 3) -/

private theorem kl_gen_eq (W : CoxeterSystem) (C : W.Carrier → HeckeElem W.Carrier)
    (hC : IsKLBasis W C) (s : Fin W.rank) :
    heckeEq (C (W.gen s)) (heckeAdd (heckeBasis W (W.gen s)) (heckeScale lpVInv (heckeBasis W W.one))) := by
  let E := mulRightCs W (heckeBasis W W.one) s
  have hE_eq : heckeEq E (heckeAdd (heckeBasis W (W.gen s)) (heckeScale lpVInv (heckeBasis W W.one))) := by
    unfold E mulRightCs
    have h1 := mulRightTs_basis_asc W W.one s (by rw [W.one_mul, W.len_one, cox_len_gen]; omega)
    rw [W.one_mul] at h1
    exact heckeAdd_congr h1 (heckeEq_refl _)
  have hE_bar : heckeEq (heckeBar W E) E :=
    heckeEq_trans (heckeBar_mulRightCs W (heckeBasis W W.one) s)
      (by
        unfold mulRightCs
        have hb1 := heckeEq_trans (heckeBar_basis W W.one) (barBasis_one W)
        exact heckeAdd_congr (mulRightTs_congr W hb1 s) (heckeScale_congr (lpEq_refl _) hb1))
  let := W.decEq
  have hne_s1 : W.gen s ≠ W.one := by
    intro h; have hl := cox_len_gen W s; rw [h, W.len_one] at hl; omega
  have hE_diag : lpEq (E (W.gen s)) lpOne := by
    intro k
    rw [hE_eq (W.gen s) k]
    unfold heckeAdd heckeScale heckeBasis
    simp only [hne_s1, ↓reduceIte, lpCoeff_add]
    rw [lpMul_zero_right lpVInv k, lpCoeff_zero, Int.add_zero]
  have hE_neg : ∀ y, y ≠ W.gen s → ∀ k : Int, 0 ≤ k → lpCoeff (E y) k = 0 := by
    intro y hne k hk
    rw [hE_eq y k]
    unfold heckeAdd heckeScale heckeBasis
    simp only [hne, ↓reduceIte, lpCoeff_add, lpCoeff_zero, Int.zero_add]
    by_cases hy : y = W.one
    · simp only [hy, ↓reduceIte]
      rw [lpMul_one_right lpVInv k]
      have h1 := lpCoeff_monom (-1) 1 k
      dsimp only [lpVInv, lpMonom] at h1 ⊢
      rw [h1]
      have hne1 : (-1 : Int) ≠ k := by omega
      simp [hne1]
    · simp only [hy, ↓reduceIte, lpMul_zero_right lpVInv k, lpCoeff_zero]
  exact heckeEq_trans (kl_elem_unique W (W.gen s) (C (W.gen s)) E
    (hC.1 (W.gen s)) (hC.2.2.1 (W.gen s)) (hC.2.2.2 (W.gen s))
    hE_diag hE_neg hE_bar) hE_eq

private theorem heckeMul_C_gen_right (W : CoxeterSystem) (C : W.Carrier → HeckeElem W.Carrier)
    (hC : IsKLBasis W C) (x : HeckeElem W.Carrier) (s : Fin W.rank) :
    heckeEq (heckeMul W x (C (W.gen s))) (mulRightCs W x s) := by
  unfold mulRightCs
  exact heckeEq_trans (heckeMul_congr W (heckeEq_refl x) (kl_gen_eq W C hC s))
    (heckeEq_trans (heckeMul_add_right W x _ _)
      (heckeAdd_congr (heckeMul_gen_right W x s)
        (heckeEq_trans (heckeMul_scale_right W lpVInv x _)
          (heckeScale_congr (lpEq_refl _) (heckeMul_one_right W x)))))

private theorem heckeMul_C_gen_left (W : CoxeterSystem) (C : W.Carrier → HeckeElem W.Carrier)
    (hC : IsKLBasis W C) (s : Fin W.rank) (y : HeckeElem W.Carrier) :
    heckeEq (heckeMul W (C (W.gen s)) y) (mulLeftCs W s y) := by
  unfold mulLeftCs
  have hadd_l : ∀ a b, heckeEq (heckeMul W (heckeAdd a b) y) (heckeAdd (heckeMul W a y) (heckeMul W b y)) := by
    intro a b
    unfold heckeMul
    refine heckeEq_trans ?_ (heckeSum_add W _ _)
    exact heckeSum_congr W _ _ (fun u =>
      heckeEq_trans (heckeScale_congr (lpEq_refl _) (mulRightT_add W u a b))
        (fun w => lpMul_add_right (y u) _ _))
  have hsc_l : ∀ p a, heckeEq (heckeMul W (heckeScale p a) y) (heckeScale p (heckeMul W a y)) := by
    intro p a
    unfold heckeMul
    refine heckeEq_trans ?_ (heckeEq_symm (heckeSum_scale W p _))
    exact heckeSum_congr W _ _ (fun u =>
      heckeEq_trans (heckeScale_congr (lpEq_refl _) (mulRightT_scale W p u a))
        (heckeEq_trans (heckeScale_mul (y u) p _)
          (heckeEq_trans (heckeScale_congr (lpMul_comm (y u) p) (heckeEq_refl _))
            (heckeEq_symm (heckeScale_mul p (y u) _)))))
  exact heckeEq_trans (heckeMul_congr W (kl_gen_eq W C hC s) (heckeEq_refl y))
    (heckeEq_trans (hadd_l _ _)
      (heckeAdd_congr (heckeMul_gen_left W s y)
        (heckeEq_trans (hsc_l lpVInv _)
          (heckeScale_congr (lpEq_refl _) (heckeMul_one_left W y)))))

private theorem mulRightCs_mulRightCs (W : CoxeterSystem) (x : HeckeElem W.Carrier) (s : Fin W.rank) :
    heckeEq (mulRightCs W (mulRightCs W x s) s) (heckeScale (lpAdd lpV lpVInv) (mulRightCs W x s)) := by
  intro w k
  rw [mulRightCs_coord]
  unfold heckeScale
  rw [lpCoeff_mul_v_plus_vinv]
  have hcancel := cox_mul_gen_cancel_right W w s
  have hlen := W.len_mul_gen w s
  by_cases hlt : W.len (W.mul w (W.gen s)) < W.len w
  · have hnot : ¬ W.len w < W.len (W.mul w (W.gen s)) := by omega
    simp only [hlt, ↓reduceIte]
    rw [mulRightCs_coord, mulRightCs_coord, mulRightCs_coord]
    simp only [hcancel, hlt, hnot, ↓reduceIte]
    have h2 : k + 1 - 1 = k := by omega
    rw [h2]; omega
  · have hlt2 : W.len w < W.len (W.mul w (W.gen s)) := by omega
    simp only [hlt, ↓reduceIte]
    rw [mulRightCs_coord, mulRightCs_coord, mulRightCs_coord]
    simp only [hcancel, hlt, hlt2, ↓reduceIte]
    have h1 : k - 1 + 1 = k := by omega
    rw [h1]; omega

private theorem mulRightCs_congr (W : CoxeterSystem) {x y : HeckeElem W.Carrier}
    (h : heckeEq x y) (s : Fin W.rank) : heckeEq (mulRightCs W x s) (mulRightCs W y s) :=
  heckeAdd_congr (mulRightTs_congr W h s) (heckeScale_congr (lpEq_refl _) h)

private theorem mulRightCs_zero (W : CoxeterSystem) (s : Fin W.rank) :
    heckeEq (mulRightCs W heckeZero s) heckeZero := by
  intro w k; rw [mulRightCs_coord]; split <;> rfl

private theorem mulRightCs_add (W : CoxeterSystem) (x y : HeckeElem W.Carrier) (s : Fin W.rank) :
    heckeEq (mulRightCs W (heckeAdd x y) s) (heckeAdd (mulRightCs W x s) (mulRightCs W y s)) := by
  intro w k
  rw [mulRightCs_coord]
  dsimp only [heckeAdd]
  rw [lpCoeff_add (mulRightCs W x s w) (mulRightCs W y s w), mulRightCs_coord, mulRightCs_coord]
  split <;> simp only [lpCoeff_add] <;> omega

private theorem mulRightCs_sub (W : CoxeterSystem) (x y : HeckeElem W.Carrier) (s : Fin W.rank) :
    heckeEq (mulRightCs W (heckeSub x y) s) (heckeSub (mulRightCs W x s) (mulRightCs W y s)) := by
  intro w k
  rw [mulRightCs_coord]
  dsimp only [heckeSub]
  rw [lpCoeff_sub (mulRightCs W x s w) (mulRightCs W y s w), mulRightCs_coord, mulRightCs_coord]
  split <;> simp only [lpCoeff_sub] <;> omega

private theorem mulRightCs_scale (W : CoxeterSystem) (p : LPoly) (x : HeckeElem W.Carrier) (s : Fin W.rank) :
    heckeEq (mulRightCs W (heckeScale p x) s) (heckeScale p (mulRightCs W x s)) := by
  unfold mulRightCs
  exact heckeEq_trans (heckeAdd_congr (mulRightTs_scale W p x s)
    (heckeEq_trans (heckeScale_mul lpVInv p x)
      (heckeEq_trans (heckeScale_congr (lpMul_comm lpVInv p) (heckeEq_refl x))
        (heckeEq_symm (heckeScale_mul p lpVInv x)))))
    (fun w => lpEq_symm (lpMul_add_right p _ _))

/-- Part 2: if `w s < w`, then `C'_w · C'_s = (v + v⁻¹) C'_w`. -/
private theorem kl_mulRightCs_desc (W : CoxeterSystem) (C : W.Carrier → HeckeElem W.Carrier)
    (hC : IsKLBasis W C) :
    ∀ n (w : W.Carrier), W.len w < n → ∀ s : Fin W.rank, W.len (W.mul w (W.gen s)) < W.len w →
      heckeEq (mulRightCs W (C w) s) (heckeScale (lpAdd lpV lpVInv) (C w)) := by
  intro n
  induction n with
  | zero => intro w hw; omega
  | succ n ih =>
    intro w hw s hlt
    have hstep := kl_step_properties W C w s hlt
      (fun u _ => ⟨hC.1 u, hC.2.1 u, hC.2.2.1 u, hC.2.2.2 u⟩)
    let base := mulRightCs W (C (W.mul w (W.gen s))) s
    let subTerm : W.Carrier → HeckeElem W.Carrier := fun y =>
      if _ : W.len y < W.len w then heckeScale (lpMonom 0 (lpCoeff (base y) 0)) (C y) else heckeZero
    let E := heckeSub base (heckeSum W subTerm)
    have hCw_E : heckeEq (C w) E :=
      kl_elem_unique W w (C w) E (hC.1 w) (hC.2.2.1 w) (hC.2.2.2 w)
        hstep.1 hstep.2.2.1 hstep.2.2.2
    have hsub_eigen : ∀ y : W.Carrier,
        heckeEq (mulRightCs W (subTerm y) s) (heckeScale (lpAdd lpV lpVInv) (subTerm y)) := by
      intro y
      dsimp only [subTerm]
      by_cases hy : W.len y < W.len w
      · simp only [hy, ↓reduceDIte]
        by_cases hys : W.len (W.mul y (W.gen s)) < W.len y
        · exact heckeEq_trans (mulRightCs_scale W _ (C y) s)
            (heckeEq_trans (heckeScale_congr (lpEq_refl _) (ih y (by omega) s hys))
              (heckeEq_trans (heckeScale_mul _ (lpAdd lpV lpVInv) (C y))
                (heckeEq_trans (heckeScale_congr (lpMul_comm _ _) (heckeEq_refl _))
                  (heckeEq_symm (heckeScale_mul (lpAdd lpV lpVInv) _ (C y))))))
        · -- Show `lpCoeff (base y) 0 = 0` whenever `y s > y` and `len y < len w`
          have hmu0 : lpCoeff (base y) 0 = 0 := by
            unfold base
            rw [mulRightCs_coord]
            simp only [hys, ↓reduceIte]
            have h1 : lpCoeff (C (W.mul w (W.gen s)) (W.mul y (W.gen s))) 0 = 0 := by
              have hne : W.mul y (W.gen s) ≠ W.mul w (W.gen s) := by
                intro h
                have hyw : y = w := by
                  calc y = W.mul (W.mul y (W.gen s)) (W.gen s) := (cox_mul_gen_cancel_right W y s).symm
                    _ = W.mul (W.mul w (W.gen s)) (W.gen s) := by rw [h]
                    _ = w := cox_mul_gen_cancel_right W w s
                rw [hyw] at hy; omega
              exact hC.2.2.1 _ _ hne 0 (by omega)
            have h2 : lpCoeff (C (W.mul w (W.gen s)) y) (0 + 1) = 0 := by
              let := W.decEq
              by_cases hyws : y = W.mul w (W.gen s)
              · rw [hyws]
                have h01 : (0 : Int) + 1 = 1 := rfl
                rw [h01, hC.1 _ 1, lpCoeff_one]; simp
              · exact hC.2.2.1 _ y hyws 1 (by omega)
            rw [h1, h2]; omega
          have hz : heckeEq (heckeScale (lpMonom 0 (lpCoeff (base y) 0)) (C y)) heckeZero := by
            rw [hmu0]
            intro u k
            unfold heckeScale; rw [lpCoeff_mul_monom, Int.zero_mul]; rfl
          exact heckeEq_trans (mulRightCs_congr W hz s)
            (heckeEq_trans (mulRightCs_zero W s)
              (heckeEq_symm (heckeEq_trans (heckeScale_congr (lpEq_refl _) hz) (heckeScale_heckeZero _))))
      · simp only [hy, ↓reduceDIte]
        exact heckeEq_trans (mulRightCs_zero W s) (heckeEq_symm (heckeScale_heckeZero _))
    have hsum_eigen : heckeEq (mulRightCs W (heckeSum W subTerm) s)
        (heckeScale (lpAdd lpV lpVInv) (heckeSum W subTerm)) :=
      heckeEq_trans (heckeSum_linear W (fun z => mulRightCs W z s)
        (fun _ _ h => mulRightCs_congr W h s) (mulRightCs_zero W s) (mulRightCs_add W · · s) subTerm)
        (heckeEq_trans (heckeSum_congr W _ _ hsub_eigen) (heckeEq_symm (heckeSum_scale W _ subTerm)))
    have hE_eigen : heckeEq (mulRightCs W E s) (heckeScale (lpAdd lpV lpVInv) E) := by
      unfold E
      refine heckeEq_trans (mulRightCs_sub W base (heckeSum W subTerm) s) ?_
      refine heckeEq_trans (heckeSub_congr (mulRightCs_mulRightCs W (C (W.mul w (W.gen s))) s) hsum_eigen) ?_
      intro u k
      unfold heckeSub heckeScale
      dsimp only [base]
      rw [lpCoeff_sub, lpCoeff_mul_v_plus_vinv, lpCoeff_mul_v_plus_vinv, lpCoeff_mul_v_plus_vinv,
          lpCoeff_sub, lpCoeff_sub]
      omega
    exact heckeEq_trans (mulRightCs_congr W hCw_E s)
      (heckeEq_trans hE_eigen (heckeScale_congr (lpEq_refl _) (heckeEq_symm hCw_E)))

private def parabolicElem (W : CoxeterSystem) {J : Fin W.rank → Bool} (P : ParabolicSubgroup W J) :
    HeckeElem W.Carrier :=
  fun x => if P.mem x then lpMonom ((W.len x : Int) - (W.len P.wJ : Int)) 1 else lpZero

private theorem parabolicElem_mulRightCs (W : CoxeterSystem) {J : Fin W.rank → Bool}
    (P : ParabolicSubgroup W J) (s : Fin W.rank) (hs : J s = true) :
    heckeEq (mulRightCs W (parabolicElem W P) s)
            (heckeScale (lpAdd lpV lpVInv) (parabolicElem W P)) := by
  intro w k
  rw [mulRightCs_coord]
  unfold heckeScale
  rw [lpCoeff_mul_v_plus_vinv]
  unfold parabolicElem
  by_cases hm : P.mem w = true
  · have hms : P.mem (W.mul w (W.gen s)) = true := P.mul_gen_mem w s hm hs
    simp only [hm, hms, ↓reduceIte, lpCoeff_monom]
    have hlen := W.len_mul_gen w s
    by_cases hlt : W.len (W.mul w (W.gen s)) < W.len w
    · simp only [hlt, ↓reduceIte]
      split <;> split <;> split <;> omega
    · simp only [hlt, ↓reduceIte]
      split <;> split <;> split <;> omega
  · have hms : P.mem (W.mul w (W.gen s)) = false := by
      cases hc : P.mem (W.mul w (W.gen s))
      · rfl
      · have := P.mul_gen_mem (W.mul w (W.gen s)) s hc hs
        rw [cox_mul_gen_cancel_right] at this
        exact absurd this hm
    simp only [hm, hms, Bool.false_eq_true, ↓reduceIte]
    split <;> rfl

private theorem barBasis_parabolic_support (W : CoxeterSystem) {J : Fin W.rank → Bool}
    (P : ParabolicSubgroup W J) :
    ∀ n (u : W.Carrier), W.len u = n → P.mem u = true →
      ∀ x, P.mem x = false → lpEq (barBasis W u x) lpZero
  | 0, u, h0, _, x, hxf => by
    have hu := (cox_len_eq_zero_iff W u).mp h0
    subst hu
    let := W.decEq
    have hne : x ≠ W.one := by intro h; subst h; rw [P.one_mem] at hxf; cases hxf
    have hb := barBasis_one W x
    unfold heckeBasis at hb; simp only [hne, ↓reduceIte] at hb; exact hb
  | n + 1, u, hn, hum, x, hxf => by
    have hne : u ≠ W.one := by intro h; subst h; rw [W.len_one] at hn; omega
    obtain ⟨s, hs, hlt⟩ := P.descent_in_J u hum hne
    have hlen := W.len_mul_gen u s
    have hdesc := barBasis_mul_gen_desc W u s hlt x
    have hums := P.mul_gen_mem u s hum hs
    have hxfs : P.mem (W.mul x (W.gen s)) = false := by
      cases hc : P.mem (W.mul x (W.gen s))
      · rfl
      · have := P.mul_gen_mem (W.mul x (W.gen s)) s hc hs
        rw [cox_mul_gen_cancel_right] at this
        rw [this] at hxf; cases hxf
    have ih1 := barBasis_parabolic_support W P n (W.mul u (W.gen s)) (by omega) hums (W.mul x (W.gen s)) hxfs
    have ih2 := barBasis_parabolic_support W P n (W.mul u (W.gen s)) (by omega) hums x hxf
    unfold mulRightTsInv at hdesc
    by_cases hlt_x : W.len (W.mul x (W.gen s)) < W.len x
    · simp only [hlt_x, ↓reduceIte] at hdesc
      exact lpEq_trans hdesc ih1
    · simp only [hlt_x, ↓reduceIte] at hdesc
      intro k
      rw [hdesc k, lpCoeff_sub, ih1 k, lpCoeff_zero]
      have hm := lpMul_congr_right (lpSub lpV lpVInv) ih2 k
      rw [hm, lpMul_zero_right _ k, lpCoeff_zero]; omega

private theorem parabolic_eigen_unique (W : CoxeterSystem) {J : Fin W.rank → Bool}
    (P : ParabolicSubgroup W J) (h : HeckeElem W.Carrier)
    (heigen : ∀ s, J s = true → heckeEq (mulRightCs W h s) (heckeScale (lpAdd lpV lpVInv) h)) :
    ∀ d (x : W.Carrier), P.mem x = true → W.len P.wJ - W.len x ≤ d →
      lpEq (h x) (lpMul (lpMonom ((W.len x : Int) - (W.len P.wJ : Int)) 1) (h P.wJ)) := by
  intro d
  induction d with
  | zero =>
    intro x hxm hd
    have hxw : x = P.wJ := by
      let := W.decEq
      by_cases heq : x = P.wJ
      · exact heq
      · obtain ⟨s, hs, hlt⟩ := P.ascent_in_J x hxm heq
        have hle := P.len_le_wJ (W.mul x (W.gen s)) (P.mul_gen_mem x s hxm hs)
        omega
    subst hxw
    intro k
    rw [lpCoeff_mul_monom]
    have h0 : (W.len P.wJ : Int) - (W.len P.wJ : Int) = 0 := by omega
    rw [h0, Int.sub_zero, Int.one_mul]
  | succ d ih =>
    intro x hxm hd
    let := W.decEq
    by_cases heq : x = P.wJ
    · subst heq
      intro k
      rw [lpCoeff_mul_monom]
      have h0 : (W.len P.wJ : Int) - (W.len P.wJ : Int) = 0 := by omega
      rw [h0, Int.sub_zero, Int.one_mul]
    · obtain ⟨s, hs, hlt⟩ := P.ascent_in_J x hxm heq
      have hlen := W.len_mul_gen x s
      have hnot : ¬ W.len (W.mul x (W.gen s)) < W.len x := by omega
      have hstep : ∀ k : Int, lpCoeff (h x) k = lpCoeff (h (W.mul x (W.gen s))) (k + 1) := by
        intro k
        have he := heigen s hs x (k + 1)
        rw [mulRightCs_coord] at he
        unfold heckeScale at he
        rw [lpCoeff_mul_v_plus_vinv] at he
        simp only [hnot, ↓reduceIte] at he
        have hk : k + 1 - 1 = k := by omega
        rw [hk] at he; omega
      have hih := ih (W.mul x (W.gen s)) (P.mul_gen_mem x s hxm hs) (by omega)
      intro k
      rw [hstep k, hih (k + 1), lpCoeff_mul_monom, lpCoeff_mul_monom]
      have hexp : k + 1 - ((W.len (W.mul x (W.gen s)) : Int) - (W.len P.wJ : Int)) =
                  k - ((W.len x : Int) - (W.len P.wJ : Int)) := by omega
      rw [hexp]

private theorem kl_parabolic_wJ (W : CoxeterSystem) (C : W.Carrier → HeckeElem W.Carrier)
    (hC : IsKLBasis W C) {J : Fin W.rank → Bool} (P : ParabolicSubgroup W J) :
    heckeEq (C P.wJ) (parabolicElem W P) := by
  let E := parabolicElem W P
  have hbar_eigen : ∀ s, J s = true →
      heckeEq (mulRightCs W (heckeBar W E) s) (heckeScale (lpAdd lpV lpVInv) (heckeBar W E)) := by
    intro s hs
    have hbar_v : lpEq (lpBar (lpAdd lpV lpVInv)) (lpAdd lpV lpVInv) := by
      intro k; rw [lpCoeff_bar, lpCoeff_add, lpCoeff_add]
      have hv1 := lpCoeff_monom 1 1 (-k); have hv2 := lpCoeff_monom (-1) 1 (-k)
      have hw1 := lpCoeff_monom 1 1 k; have hw2 := lpCoeff_monom (-1) 1 k
      dsimp only [lpV, lpVInv, lpMonom] at hv1 hv2 hw1 hw2 ⊢
      rw [hv1, hv2, hw1, hw2]
      by_cases h1 : k = 1
      · subst h1; simp
      · by_cases h2 : k = -1
        · subst h2; simp
        · have a1 : (1 : Int) ≠ -k := by omega
          have a2 : (-1 : Int) ≠ -k := by omega
          have b1 : (1 : Int) ≠ k := by omega
          have b2 : (-1 : Int) ≠ k := by omega
          simp [a1, a2, b1, b2]
    exact heckeEq_trans (heckeEq_symm (heckeBar_mulRightCs W E s))
      (heckeEq_trans (heckeBar_congr W (parabolicElem_mulRightCs W P s hs))
        (heckeEq_trans (heckeBar_scale W _ E) (heckeScale_congr hbar_v (heckeEq_refl _))))
  have hbar_wJ : lpEq (heckeBar W E P.wJ) lpOne := by
    unfold heckeBar
    have hterm0 : ∀ u, u ≠ P.wJ → lpEq (heckeScale (lpBar (E u)) (barBasis W u) P.wJ) lpZero := by
      intro u hne
      by_cases hm : P.mem u = true
      · have hle := P.len_le_wJ u hm
        exact lpEq_trans (lpMul_congr_right _ ((barBasis_upper_tri W (W.len u) u rfl).2 P.wJ (Ne.symm hne) hle))
          (lpMul_zero_right _)
      · have hEu : E u = lpZero := by unfold E parabolicElem; simp [hm]
        rw [hEu]; exact lpMul_zero_left _
    have hEwJ : lpEq (lpBar (E P.wJ)) lpOne := by
      intro k
      unfold E parabolicElem
      simp only [P.wJ_mem, ↓reduceIte]
      have h0 : (W.len P.wJ : Int) - (W.len P.wJ : Int) = 0 := by omega
      rw [h0]; exact lpBar_monom_zero 1 k
    exact lpEq_trans (heckeSum_pt_single W P.wJ (fun u => heckeScale (lpBar (E u)) (barBasis W u)) P.wJ hterm0)
      (lpEq_trans (lpMul_congr hEwJ (barBasis_upper_tri W (W.len P.wJ) P.wJ rfl).1) (lpMul_one_left lpOne))
  have hE_bar : heckeEq (heckeBar W E) E := by
    intro x
    by_cases hxm : P.mem x = true
    · have h1 := parabolic_eigen_unique W P (heckeBar W E) hbar_eigen (W.len P.wJ) x hxm (by omega)
      have h2 := lpEq_trans h1 (lpEq_trans (lpMul_congr_right _ hbar_wJ) (lpMul_one_right _))
      unfold E parabolicElem
      simp only [hxm, ↓reduceIte]
      exact h2
    · have hxf : P.mem x = false := by cases hc : P.mem x <;> simp_all
      unfold E parabolicElem
      simp only [hxf, Bool.false_eq_true, ↓reduceIte]
      unfold heckeBar
      exact heckeSum_pt_zero W (fun u => heckeScale (lpBar (E u)) (barBasis W u)) x (fun a => by
        by_cases ham : P.mem a = true
        · exact lpEq_trans (lpMul_congr_right _ (barBasis_parabolic_support W P (W.len a) a rfl ham x hxf))
            (lpMul_zero_right _)
        · have hEa : E a = lpZero := by unfold E parabolicElem; simp [ham]
          rw [hEa]; exact lpMul_zero_left _)
  have hE_diag : lpEq (E P.wJ) lpOne := by
    intro k; unfold E parabolicElem; simp only [P.wJ_mem, ↓reduceIte, lpCoeff_monom, lpCoeff_one]
    have h0 : (W.len P.wJ : Int) - (W.len P.wJ : Int) = 0 := by omega
    rw [h0]
    by_cases hk : k = 0
    · subst hk; simp
    · have hne : (0 : Int) ≠ k := Ne.symm hk; simp [hk, hne]
  have hE_neg : ∀ y, y ≠ P.wJ → ∀ k : Int, 0 ≤ k → lpCoeff (E y) k = 0 := by
    intro y hne k hk
    unfold E parabolicElem
    by_cases hm : P.mem y = true
    · simp only [hm, ↓reduceIte, lpCoeff_monom]
      obtain ⟨s, hs, hlt⟩ := P.ascent_in_J y hm hne
      have hle := P.len_le_wJ (W.mul y (W.gen s)) (P.mul_gen_mem y s hm hs)
      have hneg : (W.len y : Int) - (W.len P.wJ : Int) ≠ k := by omega
      simp [hneg]
    · simp only [hm]; rfl
  exact kl_elem_unique W P.wJ (C P.wJ) E (hC.1 P.wJ) (hC.2.2.1 P.wJ) (hC.2.2.2 P.wJ)
    hE_diag hE_neg hE_bar

/-- Part 3: for any parabolic subgroup `W_J` and `w` with `J ⊆ R(w)`,
`C'_w · C'_{w_J} = P_{W_J}(v) C'_w`. -/
private theorem kl_mul_parabolic_wJ (W : CoxeterSystem) (C : W.Carrier → HeckeElem W.Carrier)
    (hC : IsKLBasis W C) {J : Fin W.rank → Bool} (P : ParabolicSubgroup W J)
    (w : W.Carrier) (hw : ∀ s, J s = true → W.len (W.mul w (W.gen s)) < W.len w) :
    heckeEq (heckeMul W (C w) (C P.wJ)) (heckeScale (poincarePoly W P) (C w)) := by
  have hTs : ∀ s, J s = true → heckeEq (mulRightTs W (C w) s) (heckeScale lpV (C w)) := by
    intro s hs u k
    have hcs := kl_mulRightCs_desc W C hC (W.len w + 1) w (by omega) s (hw s hs) u k
    dsimp only [mulRightCs, heckeAdd, heckeScale] at hcs ⊢
    rw [lpCoeff_add, lpCoeff_mul_v_plus_vinv] at hcs
    have hv := lpCoeff_mul_monom 1 1 (C w u) k
    have hvi := lpCoeff_mul_monom (-1) 1 (C w u) k
    dsimp only [lpV, lpVInv, lpMonom] at hv hvi hcs ⊢
    rw [hvi] at hcs
    rw [hv]
    have hk : k - -1 = k + 1 := by omega
    rw [hk, Int.one_mul] at hcs
    rw [Int.one_mul]; omega
  have hTx : ∀ n (x : W.Carrier), W.len x = n → P.mem x = true →
      heckeEq (mulRightT W (C w) x) (heckeScale (lpMonom (W.len x : Int) 1) (C w)) := by
    intro n
    induction n with
    | zero =>
      intro x h0 _
      have hx1 := (cox_len_eq_zero_iff W x).mp h0
      subst hx1
      rw [W.len_one]
      exact heckeEq_trans (mulRightT_one_right W (C w)) (heckeEq_symm (heckeScale_one (C w)))
    | succ n ih =>
      intro x hn hxm
      have hne : x ≠ W.one := by intro h; subst h; rw [W.len_one] at hn; omega
      obtain ⟨s, hs, hlt⟩ := P.descent_in_J x hxm hne
      have hlen := W.len_mul_gen x s
      have hdesc := mulRightT_mul_gen_desc W (C w) x s hlt
      have hih := ih (W.mul x (W.gen s)) (by omega) (P.mul_gen_mem x s hxm hs)
      refine heckeEq_trans hdesc (heckeEq_trans (mulRightTs_congr W hih s)
        (heckeEq_trans (mulRightTs_scale W _ (C w) s)
          (heckeEq_trans (heckeScale_congr (lpEq_refl _) (hTs s hs))
            (heckeEq_trans (heckeScale_mul _ lpV (C w)) (heckeScale_congr ?_ (heckeEq_refl _))))))
      intro k
      rw [lpCoeff_mul_monom, lpCoeff_monom]
      have hv := lpCoeff_monom 1 1 (k - (W.len (W.mul x (W.gen s)) : Int))
      dsimp only [lpV, lpMonom] at hv ⊢
      rw [hv]
      by_cases hk : (W.len x : Int) = k
      · have h1 : (1 : Int) = k - (W.len (W.mul x (W.gen s)) : Int) := by omega
        rw [if_pos hk, if_pos h1]; omega
      · have h1 : (1 : Int) ≠ k - (W.len (W.mul x (W.gen s)) : Int) := by omega
        rw [if_neg hk, if_neg h1]; omega
  refine heckeEq_trans (heckeMul_congr W (heckeEq_refl (C w)) (kl_parabolic_wJ W C hC P)) ?_
  unfold heckeMul
  have hterm : ∀ u : W.Carrier,
      heckeEq (heckeScale (parabolicElem W P u) (mulRightT W (C w) u))
              (if P.mem u then heckeScale (lpMonom ((2 * W.len u : Int) - (W.len P.wJ : Int)) 1) (C w) else heckeZero) := by
    intro u
    unfold parabolicElem
    by_cases hm : P.mem u = true
    · simp only [hm, ↓reduceIte]
      refine heckeEq_trans (heckeScale_congr (lpEq_refl _) (hTx (W.len u) u rfl hm))
        (heckeEq_trans (heckeScale_mul _ _ (C w)) (heckeScale_congr ?_ (heckeEq_refl _)))
      intro k
      rw [lpCoeff_mul_monom, lpCoeff_monom, lpCoeff_monom]
      by_cases hk : (2 * (W.len u : Int) - (W.len P.wJ : Int)) = k
      · have h1 : (W.len u : Int) = k - ((W.len u : Int) - (W.len P.wJ : Int)) := by omega
        rw [if_pos hk, if_pos h1]; omega
      · have h1 : (W.len u : Int) ≠ k - ((W.len u : Int) - (W.len P.wJ : Int)) := by omega
        rw [if_neg hk, if_neg h1]; omega
    · simp only [hm]; exact heckeScale_zero _
  refine heckeEq_trans (heckeSum_congr W _ _ hterm) ?_
  -- Relate `heckeSum` of scalar multiples of `C w` to `heckeScale (poincarePoly W P) (C w)`
  have hfold : ∀ (l : List W.Carrier) (acc : LPoly),
      heckeEq (l.foldl (fun a u => heckeAdd a
                  (if P.mem u then heckeScale (lpMonom ((2 * W.len u : Int) - (W.len P.wJ : Int)) 1) (C w) else heckeZero))
                (heckeScale acc (C w)))
              (heckeScale (l.foldl (fun a u =>
                  if P.mem u then lpAdd a (lpMonom ((2 * W.len u : Int) - (W.len P.wJ : Int)) 1) else a) acc)
                (C w)) := by
    intro l
    induction l with
    | nil => intro acc; exact heckeEq_refl _
    | cons a as ih =>
      intro acc
      simp only [List.foldl_cons]
      by_cases hm : P.mem a = true
      · simp only [hm, ↓reduceIte]
        have hstep : heckeEq (heckeAdd (heckeScale acc (C w))
            (heckeScale (lpMonom ((2 * W.len a : Int) - (W.len P.wJ : Int)) 1) (C w)))
            (heckeScale (lpAdd acc (lpMonom ((2 * W.len a : Int) - (W.len P.wJ : Int)) 1)) (C w)) :=
          fun v => lpEq_symm (lpMul_add_left acc _ (C w v))
        have hsh1 := heckeSum_foldl_shift as
          (fun u => if P.mem u then heckeScale (lpMonom ((2 * W.len u : Int) - (W.len P.wJ : Int)) 1) (C w) else heckeZero)
          (heckeAdd (heckeScale acc (C w)) (heckeScale (lpMonom ((2 * W.len a : Int) - (W.len P.wJ : Int)) 1) (C w)))
        have hsh2 := heckeSum_foldl_shift as
          (fun u => if P.mem u then heckeScale (lpMonom ((2 * W.len u : Int) - (W.len P.wJ : Int)) 1) (C w) else heckeZero)
          (heckeScale (lpAdd acc (lpMonom ((2 * W.len a : Int) - (W.len P.wJ : Int)) 1)) (C w))
        exact heckeEq_trans hsh1 (heckeEq_trans (heckeAdd_congr hstep (heckeEq_refl _))
          (heckeEq_trans (heckeEq_symm hsh2) (ih _)))
      · simp only [hm]
        have hstep : heckeEq (heckeAdd (heckeScale acc (C w)) heckeZero) (heckeScale acc (C w)) := by
          intro v k; unfold heckeAdd heckeZero; rw [lpCoeff_add, lpCoeff_zero, Int.add_zero]
        have hsh1 := heckeSum_foldl_shift as
          (fun u => if P.mem u then heckeScale (lpMonom ((2 * W.len u : Int) - (W.len P.wJ : Int)) 1) (C w) else heckeZero)
          (heckeAdd (heckeScale acc (C w)) heckeZero)
        have hsh2 := heckeSum_foldl_shift as
          (fun u => if P.mem u then heckeScale (lpMonom ((2 * W.len u : Int) - (W.len P.wJ : Int)) 1) (C w) else heckeZero)
          (heckeScale acc (C w))
        exact heckeEq_trans hsh1 (heckeEq_trans (heckeAdd_congr hstep (heckeEq_refl _))
          (heckeEq_trans (heckeEq_symm hsh2) (ih acc)))
  have hz : heckeEq (heckeZero : HeckeElem W.Carrier) (heckeScale lpZero (C w)) :=
    heckeEq_symm (heckeScale_zero (C w))
  have hsh1 := heckeSum_foldl_shift W.elems
    (fun u => if P.mem u then heckeScale (lpMonom ((2 * W.len u : Int) - (W.len P.wJ : Int)) 1) (C w) else heckeZero)
    heckeZero
  have hsh2 := heckeSum_foldl_shift W.elems
    (fun u => if P.mem u then heckeScale (lpMonom ((2 * W.len u : Int) - (W.len P.wJ : Int)) 1) (C w) else heckeZero)
    (heckeScale lpZero (C w))
  exact heckeEq_trans hsh1 (heckeEq_trans (heckeAdd_congr hz (heckeEq_refl _))
    (heckeEq_trans (heckeEq_symm hsh2) (hfold W.elems lpZero)))

/-! #### Part G: Concrete `H(B_3)` Computation & Counterexample (Part 4) -/

private def lpInsert (e c : Int) : LPoly → LPoly
  | [] => if c == 0 then [] else [(e, c)]
  | (e', c') :: rest =>
    if e < e' then
      if c == 0 then (e', c') :: rest else (e, c) :: (e', c') :: rest
    else if e == e' then
      let s := c + c'
      if s == 0 then rest else (e', s) :: rest
    else
      (e', c') :: lpInsert e c rest

private def lpNorm (p : LPoly) : LPoly :=
  p.foldl (fun acc t => lpInsert t.1 t.2 acc) []

private theorem lpCoeff_insert (e c : Int) (p : LPoly) (k : Int) :
    lpCoeff (lpInsert e c p) k = (if e == k then c else 0) + lpCoeff p k := by
  induction p with
  | nil =>
    unfold lpInsert
    by_cases hc : (c == 0) = true
    · have hc0 : c = 0 := beq_iff_eq.mp hc
      subst hc0
      simp only [hc, ↓reduceIte]
      split <;> rfl
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, lpCoeff_cons]
  | cons t ts ih =>
    rcases t with ⟨e', c'⟩
    unfold lpInsert
    by_cases hlt : e < e'
    · simp only [hlt, ↓reduceIte]
      by_cases hc : (c == 0) = true
      · have hc0 : c = 0 := beq_iff_eq.mp hc
        subst hc0
        simp only [hc, ↓reduceIte]
        split <;> omega
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, lpCoeff_cons]
    · simp only [hlt, ↓reduceIte]
      by_cases heq : (e == e') = true
      · have he' : e = e' := beq_iff_eq.mp heq
        subst he'
        simp only [heq, ↓reduceIte]
        by_cases hs : (c + c' == 0) = true
        · have hs0 : c + c' = 0 := beq_iff_eq.mp hs
          simp only [hs, ↓reduceIte, lpCoeff_cons]
          split <;> omega
        · simp only [hs, Bool.false_eq_true, ↓reduceIte, lpCoeff_cons]
          split <;> omega
      · simp only [heq, Bool.false_eq_true, ↓reduceIte, lpCoeff_cons, ih]
        omega

private theorem lpNorm_eq (p : LPoly) : lpEq (lpNorm p) p := by
  have haux : ∀ (l acc : LPoly) (k : Int),
      lpCoeff (l.foldl (fun a t => lpInsert t.1 t.2 a) acc) k = lpCoeff acc k + lpCoeff l k := by
    intro l
    induction l with
    | nil => intro acc k; simp [lpCoeff]
    | cons t ts ih =>
      intro acc k
      simp only [List.foldl_cons, ih, lpCoeff_insert, lpCoeff_cons]
      omega
  intro k
  unfold lpNorm
  have hz : lpCoeff [] k = 0 := rfl
  rw [haux p [] k, hz, Int.zero_add]

private def perm3Idx : Perm3 → Nat
  | .p012 => 0 | .p021 => 1 | .p102 => 2 | .p120 => 3 | .p201 => 4 | .p210 => 5

private def b3Idx (w : B3Elem) : Nat :=
  perm3Idx w.perm * 8 + (if w.s0 then 4 else 0) + (if w.s1 then 2 else 0) + (if w.s2 then 1 else 0)

private def b3Tab (x : HeckeElem B3Elem) : HeckeElem B3Elem :=
  let v := b3Elems.map (fun w => lpNorm (x w))
  fun w => v.getD (b3Idx w) []

private theorem b3Tab_eq (x : HeckeElem B3Elem) : heckeEq (b3Tab x) x := by
  have hidx : ∀ w : B3Elem, b3Idx w < b3Elems.length ∧ b3Elems[b3Idx w]? = some w := by
    intro w
    rcases w with ⟨p, s0, s1, s2⟩
    cases p <;> cases s0 <;> cases s1 <;> cases s2 <;> decide
  intro w
  unfold b3Tab
  have hget : (b3Elems.map (fun u => lpNorm (x u))).getD (b3Idx w) [] = lpNorm (x w) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, (hidx w).2, Option.map_some, Option.getD_some]
  rw [hget]
  exact lpNorm_eq (x w)

private def b3S0 : Fin 3 := ⟨0, by omega⟩
private def b3S1 : Fin 3 := ⟨1, by omega⟩
private def b3S2 : Fin 3 := ⟨2, by omega⟩

private def b3V1 : B3Elem := ⟨.p021, true, false, true⟩
private def b3U : B3Elem := ⟨.p102, true, false, true⟩
private def b3V2 : B3Elem := ⟨.p201, true, true, true⟩
private def b3W0 : B3Elem := ⟨.p012, true, true, true⟩

private def b3StepR (x : HeckeElem B3Elem) (s : Fin 3) : HeckeElem B3Elem :=
  b3Tab (mulRightCs b3Coxeter x s)

private def b3StepL (s : Fin 3) (x : HeckeElem B3Elem) : HeckeElem B3Elem :=
  b3Tab (mulLeftCs b3Coxeter s x)

private def b3ApplyR (x : HeckeElem B3Elem) : List (Fin 3) → HeckeElem B3Elem
  | [] => x
  | s :: ss => b3ApplyR (b3StepR x s) ss

private theorem b3ApplyR_bar (x : HeckeElem B3Elem) (ss : List (Fin 3))
    (hx : heckeEq (heckeBar b3Coxeter x) x) :
    heckeEq (heckeBar b3Coxeter (b3ApplyR x ss)) (b3ApplyR x ss) := by
  induction ss generalizing x with
  | nil => exact hx
  | cons s ss ih =>
    apply ih
    unfold b3StepR
    have h1 := b3Tab_eq (mulRightCs b3Coxeter x s)
    exact heckeEq_trans (heckeBar_congr b3Coxeter h1)
      (heckeEq_trans (heckeBar_mulRightCs b3Coxeter x s)
        (heckeEq_trans (mulRightCs_congr b3Coxeter hx s) (heckeEq_symm h1)))

private theorem mulRightCs_heckeMul_right (W : CoxeterSystem) (C : W.Carrier → HeckeElem W.Carrier)
    (hC : IsKLBasis W C) (x y : HeckeElem W.Carrier) (s : Fin W.rank) :
    heckeEq (heckeMul W x (mulRightCs W y s)) (mulRightCs W (heckeMul W x y) s) :=
  heckeEq_trans (heckeMul_congr W (heckeEq_refl x) (heckeEq_symm (heckeMul_C_gen_right W C hC y s)))
    (heckeEq_trans (heckeEq_symm (heckeMul_assoc W x y (C (W.gen s))))
      (heckeMul_C_gen_right W C hC (heckeMul W x y) s))

private theorem b3ApplyR_congr (a b : HeckeElem B3Elem) (l : List (Fin 3))
    (h : heckeEq a b) : heckeEq (b3ApplyR a l) (b3ApplyR b l) := by
  induction l generalizing a b with
  | nil => exact h
  | cons t ts iht =>
    apply iht
    unfold b3StepR
    exact heckeEq_trans (b3Tab_eq _)
      (heckeEq_trans (mulRightCs_congr b3Coxeter h t) (heckeEq_symm (b3Tab_eq _)))

private theorem b3ApplyR_mul (C : B3Elem → HeckeElem B3Elem) (hC : IsKLBasis b3Coxeter C)
    (x y : HeckeElem B3Elem) (ss : List (Fin 3)) :
    heckeEq (heckeMul b3Coxeter x (b3ApplyR y ss)) (b3ApplyR (heckeMul b3Coxeter x y) ss) := by
  induction ss generalizing y with
  | nil => exact heckeEq_refl _
  | cons s ss ih =>
    have hstep : heckeEq (heckeMul b3Coxeter x (b3StepR y s))
        (b3StepR (heckeMul b3Coxeter x y) s) := by
      unfold b3StepR
      exact heckeEq_trans (heckeMul_congr b3Coxeter (heckeEq_refl x) (b3Tab_eq _))
        (heckeEq_trans (mulRightCs_heckeMul_right b3Coxeter C hC x y s)
          (heckeEq_symm (b3Tab_eq _)))
    have hcons : ∀ z : HeckeElem B3Elem, heckeEq (b3ApplyR (b3StepR z s) ss) (b3ApplyR z (s :: ss)) :=
      fun _ => heckeEq_refl _
    have hL : heckeEq (heckeMul b3Coxeter x (b3ApplyR y (s :: ss)))
        (b3ApplyR (heckeMul b3Coxeter x (b3StepR y s)) ss) := ih (b3StepR y s)
    have hR : heckeEq (b3ApplyR (heckeMul b3Coxeter x (b3StepR y s)) ss)
        (b3ApplyR (b3StepR (heckeMul b3Coxeter x y) s) ss) :=
      b3ApplyR_congr (heckeMul b3Coxeter x (b3StepR y s)) (b3StepR (heckeMul b3Coxeter x y) s) ss hstep
    exact heckeEq_trans hL (heckeEq_trans hR (hcons (heckeMul b3Coxeter x y)))

private def b3E1 : HeckeElem B3Elem := b3Tab (heckeBasis b3Coxeter b3One)

private def b3C_d : HeckeElem B3Elem :=
  b3Tab (heckeSub
    (heckeAdd
      (heckeSub (b3ApplyR b3E1 [b3S2, b3S1, b3S0, b3S1, b3S2, b3S0])
                (heckeScale (lpMonom 0 2) (b3ApplyR b3E1 [b3S1, b3S2, b3S1, b3S0])))
      (heckeScale (lpMonom 0 2) (b3ApplyR b3E1 [b3S1, b3S0])))
    (heckeScale (lpMonom 0 2) (b3ApplyR b3E1 [b3S2, b3S0])))

private def b3C_v1 : HeckeElem B3Elem :=
  b3Tab (heckeSub
    (b3ApplyR b3E1 [b3S1, b3S0, b3S1, b3S2, b3S0])
    (heckeScale (lpMonom 0 2) (b3ApplyR b3E1 [b3S1, b3S2, b3S0])))

private def b3C_u : HeckeElem B3Elem :=
  b3Tab (heckeSub (b3StepL b3S1 b3C_d) b3C_v1)

private def b3C_z1 : HeckeElem B3Elem :=
  b3Tab (heckeSub (b3StepL b3S0 b3C_u) b3C_d)

private def b3FullParabolic : ParabolicSubgroup b3Coxeter (fun _ => true) where
  mem := fun _ => true
  one_mem := rfl
  mul_gen_mem := fun _ _ _ _ => rfl
  descent_in_J := fun x _ hne => by
    obtain ⟨s, hlt⟩ := b3Coxeter.exists_right_descent x hne
    exact ⟨s, rfl, hlt⟩
  wJ := b3W0
  wJ_mem := rfl
  len_le_wJ := fun x _ => by
    have hall : b3Elems.all (fun w => decide (b3Len w ≤ b3Len b3W0)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall x (b3Coxeter.elems_complete x))
  ascent_in_J := fun x _ hne => by
    have hall : b3Elems.all (fun w => (w == b3W0) ||
        decide (b3Len w < b3Len (b3Mul w (b3Gen b3S0))) ||
        decide (b3Len w < b3Len (b3Mul w (b3Gen b3S1))) ||
        decide (b3Len w < b3Len (b3Mul w (b3Gen b3S2)))) = true := by decide
    let x' : B3Elem := x
    have hx := List.all_eq_true.mp hall x' (b3Coxeter.elems_complete x')
    have hneq : (x' == b3W0) = false := beq_false_of_ne hne
    simp only [hneq, Bool.false_or, Bool.or_eq_true] at hx
    rcases hx with (h0 | h1) | h2
    · exact ⟨b3S0, rfl, of_decide_eq_true h0⟩
    · exact ⟨b3S1, rfl, of_decide_eq_true h1⟩
    · exact ⟨b3S2, rfl, of_decide_eq_true h2⟩

private def b3C_w0 : HeckeElem B3Elem :=
  b3Tab (parabolicElem b3Coxeter b3FullParabolic)

private def b3C_v2 : HeckeElem B3Elem :=
  b3Tab (heckeSub (heckeSub (b3StepL b3S1 b3C_z1) b3C_w0) b3C_u)

private def b3CheckKL (f : HeckeElem B3Elem) (w : B3Elem) : Bool :=
  (f w == [(0, 1)]) &&
  b3Elems.all (fun y => if y == w then true else (f y).all (fun t => decide (t.1 < 0)))

private theorem b3_check_kl_sound (C : B3Elem → HeckeElem B3Elem) (hC : IsKLBasis b3Coxeter C)
    (f : HeckeElem B3Elem) (w : B3Elem)
    (hchk : b3CheckKL f w = true)
    (hbar : heckeEq (heckeBar b3Coxeter f) f) :
    heckeEq (C w) f := by
  unfold b3CheckKL at hchk
  have hparts := Bool.and_eq_true _ _ |>.mp hchk
  have hdiag : lpEq (f w) lpOne := by
    have h1 : f w = [(0, 1)] := beq_iff_eq.mp hparts.1
    rw [h1]; exact lpEq_refl _
  have hneg : ∀ y, y ≠ w → ∀ k : Int, 0 ≤ k → lpCoeff (f y) k = 0 := by
    intro y hne k hk
    have hy := List.all_eq_true.mp hparts.2 y (b3Coxeter.elems_complete y)
    have hneq : (y == w) = false := beq_false_of_ne hne
    simp only [hneq, Bool.false_eq_true, ↓reduceIte] at hy
    have hall : ∀ (p : LPoly), p.all (fun t => decide (t.1 < 0)) = true → lpCoeff p k = 0 := by
      intro p hp
      induction p with
      | nil => rfl
      | cons t ts ih =>
        simp only [List.all_cons, Bool.and_eq_true] at hp
        have ht : t.1 < 0 := of_decide_eq_true hp.1
        rw [lpCoeff_cons, ih hp.2, Int.add_zero]
        have hne_tk : (t.1 == k) = false := beq_false_of_ne (by omega)
        simp [hne_tk]
    exact hall (f y) hy
  exact kl_elem_unique b3Coxeter w (C w) f (hC.1 w) (hC.2.2.1 w) (hC.2.2.2 w) hdiag hneg hbar

private theorem b3E1_bar : heckeEq (heckeBar b3Coxeter b3E1) b3E1 := by
  unfold b3E1
  have h1 := b3Tab_eq (heckeBasis b3Coxeter b3One)
  exact heckeEq_trans (heckeBar_congr b3Coxeter h1)
    (heckeEq_trans (heckeBar_basis b3Coxeter b3One)
      (heckeEq_trans (barBasis_one b3Coxeter) (heckeEq_symm h1)))

private theorem b3StepL_bar (s : Fin 3) (x : HeckeElem B3Elem)
    (hx : heckeEq (heckeBar b3Coxeter x) x) :
    heckeEq (heckeBar b3Coxeter (b3StepL s x)) (b3StepL s x) := by
  unfold b3StepL
  have h1 := b3Tab_eq (mulLeftCs b3Coxeter s x)
  exact heckeEq_trans (heckeBar_congr b3Coxeter h1)
    (heckeEq_trans (heckeBar_mulLeftCs b3Coxeter s x)
      (heckeEq_trans (heckeAdd_congr (mulLeftTs_congr b3Coxeter s hx) (heckeScale_congr (lpEq_refl _) hx))
        (heckeEq_symm h1)))

private theorem b3Tab_bar (x : HeckeElem B3Elem) (hx : heckeEq (heckeBar b3Coxeter x) x) :
    heckeEq (heckeBar b3Coxeter (b3Tab x)) (b3Tab x) :=
  heckeEq_trans (heckeBar_congr b3Coxeter (b3Tab_eq x)) (heckeEq_trans hx (heckeEq_symm (b3Tab_eq x)))

private theorem b3C_d_bar : heckeEq (heckeBar b3Coxeter b3C_d) b3C_d := by
  unfold b3C_d
  apply b3Tab_bar
  have h1 := b3ApplyR_bar b3E1 [b3S2, b3S1, b3S0, b3S1, b3S2, b3S0] b3E1_bar
  have h2 := b3ApplyR_bar b3E1 [b3S1, b3S2, b3S1, b3S0] b3E1_bar
  have h3 := b3ApplyR_bar b3E1 [b3S1, b3S0] b3E1_bar
  have h4 := b3ApplyR_bar b3E1 [b3S2, b3S0] b3E1_bar
  have h2s := heckeEq_trans (heckeBar_scale b3Coxeter (lpMonom 0 2) _) (heckeScale_congr (lpBar_monom_zero 2) h2)
  have h3s := heckeEq_trans (heckeBar_scale b3Coxeter (lpMonom 0 2) _) (heckeScale_congr (lpBar_monom_zero 2) h3)
  have h4s := heckeEq_trans (heckeBar_scale b3Coxeter (lpMonom 0 2) _) (heckeScale_congr (lpBar_monom_zero 2) h4)
  exact heckeEq_trans (heckeBar_sub b3Coxeter _ _)
    (heckeSub_congr
      (heckeEq_trans (heckeBar_add b3Coxeter _ _)
        (heckeAdd_congr (heckeEq_trans (heckeBar_sub b3Coxeter _ _) (heckeSub_congr h1 h2s)) h3s))
      h4s)

private theorem b3C_v1_bar : heckeEq (heckeBar b3Coxeter b3C_v1) b3C_v1 := by
  unfold b3C_v1
  apply b3Tab_bar
  have h1 := b3ApplyR_bar b3E1 [b3S1, b3S0, b3S1, b3S2, b3S0] b3E1_bar
  have h2 := b3ApplyR_bar b3E1 [b3S1, b3S2, b3S0] b3E1_bar
  have h2s := heckeEq_trans (heckeBar_scale b3Coxeter (lpMonom 0 2) _) (heckeScale_congr (lpBar_monom_zero 2) h2)
  exact heckeEq_trans (heckeBar_sub b3Coxeter _ _) (heckeSub_congr h1 h2s)

private theorem b3C_u_bar : heckeEq (heckeBar b3Coxeter b3C_u) b3C_u := by
  unfold b3C_u
  apply b3Tab_bar
  exact heckeEq_trans (heckeBar_sub b3Coxeter _ _)
    (heckeSub_congr (b3StepL_bar b3S1 b3C_d b3C_d_bar) b3C_v1_bar)

private theorem b3C_z1_bar : heckeEq (heckeBar b3Coxeter b3C_z1) b3C_z1 := by
  unfold b3C_z1
  apply b3Tab_bar
  exact heckeEq_trans (heckeBar_sub b3Coxeter _ _)
    (heckeSub_congr (b3StepL_bar b3S0 b3C_u b3C_u_bar) b3C_d_bar)

private theorem b3C_w0_eq (C : B3Elem → HeckeElem B3Elem) (hC : IsKLBasis b3Coxeter C) :
    heckeEq (C b3W0) b3C_w0 :=
  heckeEq_trans (kl_parabolic_wJ b3Coxeter C hC b3FullParabolic) (heckeEq_symm (b3Tab_eq _))

private theorem b3C_v2_bar (C : B3Elem → HeckeElem B3Elem) (hC : IsKLBasis b3Coxeter C) :
    heckeEq (heckeBar b3Coxeter b3C_v2) b3C_v2 := by
  unfold b3C_v2
  apply b3Tab_bar
  have hw0_bar : heckeEq (heckeBar b3Coxeter b3C_w0) b3C_w0 :=
    heckeEq_trans (heckeBar_congr b3Coxeter (heckeEq_symm (b3C_w0_eq C hC)))
      (heckeEq_trans (hC.2.2.2 b3W0) (b3C_w0_eq C hC))
  exact heckeEq_trans (heckeBar_sub b3Coxeter _ _)
    (heckeSub_congr
      (heckeEq_trans (heckeBar_sub b3Coxeter _ _) (heckeSub_congr (b3StepL_bar b3S1 b3C_z1 b3C_z1_bar) hw0_bar))
      b3C_u_bar)

private def b3CdSqL : HeckeElem B3Elem :=
  b3Tab (heckeSub
    (heckeAdd
      (heckeSub (b3ApplyR b3C_d [b3S2, b3S1, b3S0, b3S1, b3S2, b3S0])
                (heckeScale (lpMonom 0 2) (b3ApplyR b3C_d [b3S1, b3S2, b3S1, b3S0])))
      (heckeScale (lpMonom 0 2) (b3ApplyR b3C_d [b3S1, b3S0])))
    (heckeScale (lpMonom 0 2) (b3ApplyR b3C_d [b3S2, b3S0])))

private def b3H_ddd : LPoly := [(4, 1), (2, 3), (0, 4), (-2, 3), (-4, 1)]
private def b3H_ddz1 : LPoly := [(2, 1), (0, 2), (-2, 1)]
private def b3H_ddw0 : LPoly := [(3, 1), (1, 3), (-1, 3), (-3, 1)]

private def b3CdSqR : HeckeElem B3Elem :=
  b3Tab (heckeAdd (heckeScale b3H_ddd b3C_d)
    (heckeAdd (heckeScale b3H_ddz1 b3C_z1) (heckeScale b3H_ddw0 b3C_w0)))

private theorem b3_kl_checks :
    b3CheckKL b3C_d b3DistInv = true ∧
    b3CheckKL b3C_v1 b3V1 = true ∧
    b3CheckKL b3C_u b3U = true ∧
    b3CheckKL b3C_z1 b3CellPartner = true ∧
    b3CheckKL b3C_v2 b3V2 = true ∧
    b3Elems.all (fun w => b3CdSqL w == b3CdSqR w) = true := by
  decide

private theorem b3_heckeMul_sub_right (x y₁ y₂ : HeckeElem B3Elem) :
    heckeEq (heckeMul b3Coxeter x (heckeSub y₁ y₂))
            (heckeSub (heckeMul b3Coxeter x y₁) (heckeMul b3Coxeter x y₂)) := by
  have hsub : ∀ a b : HeckeElem B3Elem,
      heckeEq (heckeSub a b) (heckeAdd a (heckeScale (lpMonom 0 (-1)) b)) := by
    intro a b w k
    unfold heckeSub heckeAdd heckeScale
    rw [lpCoeff_sub, lpCoeff_add, lpCoeff_mul_monom]
    have hk : k - 0 = k := by omega
    rw [hk]; omega
  exact heckeEq_trans (heckeMul_congr b3Coxeter (heckeEq_refl x) (hsub y₁ y₂))
    (heckeEq_trans (heckeMul_add_right b3Coxeter x _ _)
      (heckeEq_trans (heckeAdd_congr (heckeEq_refl _) (heckeMul_scale_right b3Coxeter (lpMonom 0 (-1)) x y₂))
        (heckeEq_symm (hsub _ _))))

private theorem heckeSum_two (W : CoxeterSystem) [DecidableEq W.Carrier] (a b : W.Carrier) (hab : a ≠ b)
    (pa pb : LPoly) (C : W.Carrier → HeckeElem W.Carrier) :
    heckeEq (heckeSum W (fun z => heckeScale (if z = a then pa else if z = b then pb else lpZero) (C z)))
            (heckeAdd (heckeScale pa (C a)) (heckeScale pb (C b))) := by
  have hsplit : ∀ z, heckeEq
      (heckeScale (if z = a then pa else if z = b then pb else lpZero) (C z))
      (heckeAdd (if z = a then heckeScale pa (C a) else heckeZero)
                (if z = b then heckeScale pb (C b) else heckeZero)) := by
    intro z
    by_cases ha : z = a
    · subst ha
      simp only [hab, ↓reduceIte]
      intro w k; dsimp only [heckeAdd, heckeZero]; rw [lpCoeff_add, lpCoeff_zero, Int.add_zero]
    · by_cases hb : z = b
      · subst hb
        simp only [ha, ↓reduceIte]
        intro w k; dsimp only [heckeAdd, heckeZero]; rw [lpCoeff_add, lpCoeff_zero, Int.zero_add]
      · simp only [ha, hb, ↓reduceIte]
        intro w k; dsimp only [heckeAdd, heckeZero]; rw [lpCoeff_add, lpCoeff_zero, Int.add_zero]; exact heckeScale_zero _ w k
  refine heckeEq_trans (heckeSum_congr W _ _ hsplit)
    (heckeEq_trans (heckeSum_add W _ _)
      (heckeAdd_congr
        (heckeEq_trans (heckeSum_single W a (fun z => if z = a then heckeScale pa (C a) else heckeZero)
          (fun z hne => by rw [if_neg hne]; exact heckeEq_refl _)) (by rw [if_pos rfl]; exact heckeEq_refl _))
        (heckeEq_trans (heckeSum_single W b (fun z => if z = b then heckeScale pb (C b) else heckeZero)
          (fun z hne => by rw [if_neg hne]; exact heckeEq_refl _)) (by rw [if_pos rfl]; exact heckeEq_refl _))))

private theorem heckeSum_three (W : CoxeterSystem) [DecidableEq W.Carrier] (a b c : W.Carrier)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (pa pb pc : LPoly) (C : W.Carrier → HeckeElem W.Carrier) :
    heckeEq (heckeSum W (fun z => heckeScale (if z = a then pa else if z = b then pb else if z = c then pc else lpZero) (C z)))
            (heckeAdd (heckeScale pa (C a)) (heckeAdd (heckeScale pb (C b)) (heckeScale pc (C c)))) := by
  have hsplit : ∀ z, heckeEq
      (heckeScale (if z = a then pa else if z = b then pb else if z = c then pc else lpZero) (C z))
      (heckeAdd (if z = a then heckeScale pa (C a) else heckeZero)
        (heckeAdd (if z = b then heckeScale pb (C b) else heckeZero)
                  (if z = c then heckeScale pc (C c) else heckeZero))) := by
    intro z
    by_cases ha : z = a
    · subst ha
      simp only [hab, hac, ↓reduceIte]
      intro w k; dsimp only [heckeAdd, heckeZero]; rw [lpCoeff_add, lpCoeff_add, lpCoeff_zero, Int.add_zero, Int.add_zero]
    · by_cases hb : z = b
      · subst hb
        simp only [ha, hbc, ↓reduceIte]
        intro w k; dsimp only [heckeAdd, heckeZero]; rw [lpCoeff_add, lpCoeff_add, lpCoeff_zero, Int.zero_add, Int.add_zero]
      · by_cases hc : z = c
        · subst hc
          simp only [ha, hb, ↓reduceIte]
          intro w k; dsimp only [heckeAdd, heckeZero]; rw [lpCoeff_add, lpCoeff_add, lpCoeff_zero, Int.zero_add, Int.zero_add]
        · simp only [ha, hb, hc, ↓reduceIte]
          intro w k; dsimp only [heckeAdd, heckeZero]; rw [lpCoeff_add, lpCoeff_add, lpCoeff_zero, Int.add_zero, Int.add_zero]; exact heckeScale_zero _ w k
  refine heckeEq_trans (heckeSum_congr W _ _ hsplit)
    (heckeEq_trans (heckeSum_add W _ _)
      (heckeAdd_congr
        (heckeEq_trans (heckeSum_single W a (fun z => if z = a then heckeScale pa (C a) else heckeZero)
          (fun z hne => by rw [if_neg hne]; exact heckeEq_refl _)) (by rw [if_pos rfl]; exact heckeEq_refl _))
        (heckeEq_trans (heckeSum_add W _ _)
          (heckeAdd_congr
            (heckeEq_trans (heckeSum_single W b (fun z => if z = b then heckeScale pb (C b) else heckeZero)
              (fun z hne => by rw [if_neg hne]; exact heckeEq_refl _)) (by rw [if_pos rfl]; exact heckeEq_refl _))
            (heckeEq_trans (heckeSum_single W c (fun z => if z = c then heckeScale pc (C c) else heckeZero)
              (fun z hne => by rw [if_neg hne]; exact heckeEq_refl _)) (by rw [if_pos rfl]; exact heckeEq_refl _))))))

private theorem b3_part4 (C : B3Elem → HeckeElem B3Elem) (h : B3Elem → B3Elem → B3Elem → LPoly)
    (hC : IsKLBasis b3Coxeter C) (hh : IsKLStructConst b3Coxeter C h) :
    b3Coxeter.mul b3DistInv b3DistInv = b3Coxeter.one ∧
    b3CellPartner ≠ b3DistInv ∧
    SameLeftCell b3Coxeter h b3DistInv b3CellPartner ∧
    lpEq (h b3DistInv b3DistInv b3DistInv) [(4, 1), (2, 3), (0, 4), (-2, 3), (-4, 1)] ∧
    lpEq (h b3DistInv b3DistInv b3CellPartner) [(2, 1), (0, 2), (-2, 1)] ∧
    ¬ lpEq (h b3DistInv b3DistInv b3CellPartner) lpZero ∧
    (∀ z, z ≠ b3DistInv → ∀ k : Int, 4 ≤ k → lpCoeff (h b3DistInv b3DistInv z) k = 0) := by
  obtain ⟨hchk_d, hchk_v1, hchk_u, hchk_z1, hchk_v2, hsq_all⟩ := b3_kl_checks
  have hCd : heckeEq (C b3DistInv) b3C_d := b3_check_kl_sound C hC b3C_d b3DistInv hchk_d b3C_d_bar
  have hCv1 : heckeEq (C b3V1) b3C_v1 := b3_check_kl_sound C hC b3C_v1 b3V1 hchk_v1 b3C_v1_bar
  have hCu : heckeEq (C b3U) b3C_u := b3_check_kl_sound C hC b3C_u b3U hchk_u b3C_u_bar
  have hCz1 : heckeEq (C b3CellPartner) b3C_z1 := b3_check_kl_sound C hC b3C_z1 b3CellPartner hchk_z1 b3C_z1_bar
  have hCw0 : heckeEq (C b3W0) b3C_w0 := b3C_w0_eq C hC
  have hCv2 : heckeEq (C b3V2) b3C_v2 := b3_check_kl_sound C hC b3C_v2 b3V2 hchk_v2 (b3C_v2_bar C hC)
  have hone_ne_zero : ¬ lpEq lpOne lpZero := by
    intro h0; have := h0 0; rw [lpCoeff_one, lpCoeff_zero] at this; simp at this
  -- 1. `C'_{s_1} C'_d = C'_u + C'_{v_1}` -> `u ≤_L d`
  have h_s1_d : heckeEq (heckeMul b3Coxeter (C (b3Coxeter.gen b3S1)) (C b3DistInv))
      (heckeSum b3Coxeter (fun z : B3Elem => heckeScale (if z = b3U then lpOne else if z = b3V1 then lpOne else lpZero) (C z))) := by
    have hL : heckeEq (heckeMul b3Coxeter (C (b3Coxeter.gen b3S1)) (C b3DistInv))
        (heckeAdd (heckeScale lpOne (C b3U)) (heckeScale lpOne (C b3V1))) := by
      have h1 := heckeEq_trans (heckeMul_C_gen_left b3Coxeter C hC b3S1 (C b3DistInv))
        (heckeAdd_congr (mulLeftTs_congr b3Coxeter b3S1 hCd) (heckeScale_congr (lpEq_refl _) hCd))
      have h2 : heckeEq (b3StepL b3S1 b3C_d) (heckeAdd b3C_u b3C_v1) := by
        intro w k
        have hu := b3Tab_eq (heckeSub (b3StepL b3S1 b3C_d) b3C_v1) w k
        dsimp only [b3C_u, heckeAdd, heckeSub] at hu ⊢
        rw [lpCoeff_sub] at hu; rw [lpCoeff_add]; omega
      exact heckeEq_trans h1 (heckeEq_trans (heckeEq_symm (b3Tab_eq _))
        (heckeEq_trans h2 (heckeAdd_congr (heckeEq_symm (heckeEq_trans (heckeScale_one _) hCu))
          (heckeEq_symm (heckeEq_trans (heckeScale_one _) hCv1)))))
    have hne_uv1 : b3U ≠ b3V1 := by decide
    exact heckeEq_trans hL (heckeEq_symm (@heckeSum_two b3Coxeter (inferInstanceAs (DecidableEq B3Elem)) b3U b3V1 hne_uv1 lpOne lpOne C))
  have hh_s1_d_u : lpEq (h (b3Coxeter.gen b3S1) b3DistInv b3U) lpOne := by
    have heq := kl_basis_linear_indep b3Coxeter C hC _ _
      (heckeEq_trans (heckeEq_symm (hh (b3Coxeter.gen b3S1) b3DistInv)) h_s1_d) b3U
    rw [if_pos rfl] at heq; exact heq
  have hle_u_d : LeftLe b3Coxeter h b3U b3DistInv :=
    LeftLe.step b3S1 (fun h0 => hone_ne_zero (lpEq_trans (lpEq_symm hh_s1_d_u) h0)) (LeftLe.refl _)
  -- 2. `C'_{s_0} C'_u = C'_{z_1} + C'_d` -> `z_1 ≤_L u` and `d ≤_L u`
  have h_s0_u : heckeEq (heckeMul b3Coxeter (C (b3Coxeter.gen b3S0)) (C b3U))
      (heckeSum b3Coxeter (fun z : B3Elem => heckeScale (if z = b3CellPartner then lpOne else if z = b3DistInv then lpOne else lpZero) (C z))) := by
    have hL : heckeEq (heckeMul b3Coxeter (C (b3Coxeter.gen b3S0)) (C b3U))
        (heckeAdd (heckeScale lpOne (C b3CellPartner)) (heckeScale lpOne (C b3DistInv))) := by
      have h1 := heckeEq_trans (heckeMul_C_gen_left b3Coxeter C hC b3S0 (C b3U))
        (heckeAdd_congr (mulLeftTs_congr b3Coxeter b3S0 hCu) (heckeScale_congr (lpEq_refl _) hCu))
      have h2 : heckeEq (b3StepL b3S0 b3C_u) (heckeAdd b3C_z1 b3C_d) := by
        intro w k
        have hz := b3Tab_eq (heckeSub (b3StepL b3S0 b3C_u) b3C_d) w k
        dsimp only [b3C_z1, heckeAdd, heckeSub] at hz ⊢
        rw [lpCoeff_sub] at hz; rw [lpCoeff_add]; omega
      exact heckeEq_trans h1 (heckeEq_trans (heckeEq_symm (b3Tab_eq _))
        (heckeEq_trans h2 (heckeAdd_congr (heckeEq_symm (heckeEq_trans (heckeScale_one _) hCz1))
          (heckeEq_symm (heckeEq_trans (heckeScale_one _) hCd)))))
    have hne_z1d : b3CellPartner ≠ b3DistInv := by decide
    exact heckeEq_trans hL (heckeEq_symm (@heckeSum_two b3Coxeter (inferInstanceAs (DecidableEq B3Elem)) b3CellPartner b3DistInv hne_z1d lpOne lpOne C))
  have hh_s0_u_z1 : lpEq (h (b3Coxeter.gen b3S0) b3U b3CellPartner) lpOne := by
    have heq := kl_basis_linear_indep b3Coxeter C hC _ _
      (heckeEq_trans (heckeEq_symm (hh (b3Coxeter.gen b3S0) b3U)) h_s0_u) b3CellPartner
    rw [if_pos rfl] at heq; exact heq
  have hh_s0_u_d : lpEq (h (b3Coxeter.gen b3S0) b3U b3DistInv) lpOne := by
    have heq := kl_basis_linear_indep b3Coxeter C hC _ _
      (heckeEq_trans (heckeEq_symm (hh (b3Coxeter.gen b3S0) b3U)) h_s0_u) b3DistInv
    have hne : b3DistInv ≠ b3CellPartner := by decide
    rw [if_neg hne, if_pos rfl] at heq; exact heq
  have hle_z1_u : LeftLe b3Coxeter h b3CellPartner b3U :=
    LeftLe.step b3S0 (fun h0 => hone_ne_zero (lpEq_trans (lpEq_symm hh_s0_u_z1) h0)) (LeftLe.refl _)
  have hle_d_u : LeftLe b3Coxeter h b3DistInv b3U :=
    LeftLe.step b3S0 (fun h0 => hone_ne_zero (lpEq_trans (lpEq_symm hh_s0_u_d) h0)) (LeftLe.refl _)
  -- 3. `C'_{s_1} C'_{z_1} = C'_{w_0} + C'_{v_2} + C'_u` -> `u ≤_L z_1`
  have h_s1_z1 : heckeEq (heckeMul b3Coxeter (C (b3Coxeter.gen b3S1)) (C b3CellPartner))
      (heckeSum b3Coxeter (fun z : B3Elem => heckeScale (if z = b3W0 then lpOne else if z = b3V2 then lpOne else if z = b3U then lpOne else lpZero) (C z))) := by
    have hL : heckeEq (heckeMul b3Coxeter (C (b3Coxeter.gen b3S1)) (C b3CellPartner))
        (heckeAdd (heckeScale lpOne (C b3W0)) (heckeAdd (heckeScale lpOne (C b3V2)) (heckeScale lpOne (C b3U)))) := by
      have h1 := heckeEq_trans (heckeMul_C_gen_left b3Coxeter C hC b3S1 (C b3CellPartner))
        (heckeAdd_congr (mulLeftTs_congr b3Coxeter b3S1 hCz1) (heckeScale_congr (lpEq_refl _) hCz1))
      have h2 : heckeEq (b3StepL b3S1 b3C_z1) (heckeAdd b3C_w0 (heckeAdd b3C_v2 b3C_u)) := by
        intro w k
        have hv := b3Tab_eq (heckeSub (heckeSub (b3StepL b3S1 b3C_z1) b3C_w0) b3C_u) w k
        dsimp only [b3C_v2, heckeAdd, heckeSub] at hv ⊢
        rw [lpCoeff_sub, lpCoeff_sub] at hv; rw [lpCoeff_add, lpCoeff_add]; omega
      exact heckeEq_trans h1 (heckeEq_trans (heckeEq_symm (b3Tab_eq _))
        (heckeEq_trans h2 (heckeAdd_congr (heckeEq_symm (heckeEq_trans (heckeScale_one _) hCw0))
          (heckeAdd_congr (heckeEq_symm (heckeEq_trans (heckeScale_one _) hCv2))
            (heckeEq_symm (heckeEq_trans (heckeScale_one _) hCu))))))
    have hne_1 : b3W0 ≠ b3V2 := by decide
    have hne_2 : b3W0 ≠ b3U := by decide
    have hne_3 : b3V2 ≠ b3U := by decide
    exact heckeEq_trans hL (heckeEq_symm (@heckeSum_three b3Coxeter (inferInstanceAs (DecidableEq B3Elem)) b3W0 b3V2 b3U hne_1 hne_2 hne_3 lpOne lpOne lpOne C))
  have hh_s1_z1_u : lpEq (h (b3Coxeter.gen b3S1) b3CellPartner b3U) lpOne := by
    have heq := kl_basis_linear_indep b3Coxeter C hC _ _
      (heckeEq_trans (heckeEq_symm (hh (b3Coxeter.gen b3S1) b3CellPartner)) h_s1_z1) b3U
    have h1 : b3U ≠ b3W0 := by decide
    have h2 : b3U ≠ b3V2 := by decide
    rw [if_neg h1, if_neg h2, if_pos rfl] at heq; exact heq
  have hle_d_z1 : LeftLe b3Coxeter h b3DistInv b3CellPartner :=
    LeftLe.step b3S1 (fun h0 => hone_ne_zero (lpEq_trans (lpEq_symm hh_s1_z1_u) h0)) hle_d_u
  have hle_z1_d : LeftLe b3Coxeter h b3CellPartner b3DistInv :=
    LeftLe.step b3S1 (fun h0 => hone_ne_zero (lpEq_trans (lpEq_symm hh_s1_d_u) h0)) hle_z1_u
  -- 4. `C'_d · C'_d = h_{d,d,d} C'_d + h_{d,d,z_1} C'_{z_1} + h_{d,d,w_0} C'_{w_0}`
  have h_cd_sq : heckeEq (heckeMul b3Coxeter (C b3DistInv) (C b3DistInv))
      (heckeSum b3Coxeter (fun z : B3Elem =>
        heckeScale (if z = b3DistInv then b3H_ddd else if z = b3CellPartner then b3H_ddz1 else if z = b3W0 then b3H_ddw0 else lpZero) (C z))) := by
    have hmul_e1 : heckeEq (heckeMul b3Coxeter b3C_d b3E1) b3C_d :=
      heckeEq_trans (heckeMul_congr b3Coxeter (heckeEq_refl _) (b3Tab_eq _)) (heckeMul_one_right b3Coxeter b3C_d)
    have happly_eq : ∀ ss, heckeEq (heckeMul b3Coxeter b3C_d (b3ApplyR b3E1 ss)) (b3ApplyR b3C_d ss) := by
      intro ss
      refine heckeEq_trans (b3ApplyR_mul C hC b3C_d b3E1 ss) ?_
      have hcongr : ∀ (a b : HeckeElem B3Elem) (l : List (Fin 3)),
          heckeEq a b → heckeEq (b3ApplyR a l) (b3ApplyR b l) := by
        intro a b l
        induction l generalizing a b with
        | nil => intro h; exact h
        | cons t ts iht =>
          intro h; apply iht; unfold b3StepR
          exact heckeEq_trans (b3Tab_eq _) (heckeEq_trans (mulRightCs_congr b3Coxeter h t) (heckeEq_symm (b3Tab_eq _)))
      exact hcongr _ _ ss hmul_e1
    have hL : heckeEq (heckeMul b3Coxeter (C b3DistInv) (C b3DistInv)) b3CdSqL := by
      refine heckeEq_trans (heckeMul_congr b3Coxeter hCd hCd) ?_
      unfold b3C_d
      refine heckeEq_trans (heckeMul_congr b3Coxeter (heckeEq_refl _) (b3Tab_eq _)) ?_
      refine heckeEq_trans (b3_heckeMul_sub_right _ _ _) ?_
      refine heckeEq_trans (heckeSub_congr
        (heckeEq_trans (heckeMul_add_right b3Coxeter _ _ _)
          (heckeAdd_congr
            (heckeEq_trans (b3_heckeMul_sub_right _ _ _)
              (heckeSub_congr (happly_eq _)
                (heckeEq_trans (heckeMul_scale_right b3Coxeter _ _ _) (heckeScale_congr (lpEq_refl _) (happly_eq _)))))
            (heckeEq_trans (heckeMul_scale_right b3Coxeter _ _ _) (heckeScale_congr (lpEq_refl _) (happly_eq _)))))
        (heckeEq_trans (heckeMul_scale_right b3Coxeter _ _ _) (heckeScale_congr (lpEq_refl _) (happly_eq _)))) ?_
      exact heckeEq_symm (b3Tab_eq _)
    have hLR : heckeEq b3CdSqL b3CdSqR := by
      intro w
      have hw := beq_iff_eq.mp (List.all_eq_true.mp hsq_all w (b3Coxeter.elems_complete w))
      rw [hw]; exact lpEq_refl _
    have hR1 : heckeEq b3CdSqR
        (heckeAdd (heckeScale b3H_ddd (C b3DistInv))
          (heckeAdd (heckeScale b3H_ddz1 (C b3CellPartner)) (heckeScale b3H_ddw0 (C b3W0)))) :=
      heckeEq_trans (b3Tab_eq _)
        (heckeAdd_congr (heckeScale_congr (lpEq_refl _) (heckeEq_symm hCd))
          (heckeAdd_congr (heckeScale_congr (lpEq_refl _) (heckeEq_symm hCz1))
            (heckeScale_congr (lpEq_refl _) (heckeEq_symm hCw0))))
    exact heckeEq_trans hL (heckeEq_trans hLR (heckeEq_trans hR1
      (heckeEq_symm (@heckeSum_three b3Coxeter (inferInstanceAs (DecidableEq B3Elem)) b3DistInv b3CellPartner b3W0 (by show b3DistInv ≠ b3CellPartner; decide) (by show b3DistInv ≠ b3W0; decide) (by show b3CellPartner ≠ b3W0; decide) b3H_ddd b3H_ddz1 b3H_ddw0 C))))
  have hh_eq := kl_basis_linear_indep b3Coxeter C hC _ _
    (heckeEq_trans (heckeEq_symm (hh b3DistInv b3DistInv)) h_cd_sq)
  have hddd : lpEq (h b3DistInv b3DistInv b3DistInv) b3H_ddd := by
    have h1 := hh_eq b3DistInv; rw [if_pos rfl] at h1; exact h1
  have hddz1 : lpEq (h b3DistInv b3DistInv b3CellPartner) b3H_ddz1 := by
    have h1 := hh_eq b3CellPartner
    have hne : b3CellPartner ≠ b3DistInv := by decide
    rw [if_neg hne, if_pos rfl] at h1; exact h1
  have hddz1_nz : ¬ lpEq (h b3DistInv b3DistInv b3CellPartner) lpZero := by
    intro h0
    have h2 := lpEq_trans (lpEq_symm hddz1) h0 2
    have hv : lpCoeff b3H_ddz1 2 = 1 := by decide
    rw [hv, lpCoeff_zero] at h2; omega
  have htop : ∀ z, z ≠ b3DistInv → ∀ k : Int, 4 ≤ k → lpCoeff (h b3DistInv b3DistInv z) k = 0 := by
    intro z hne k hk
    have hz := hh_eq z k
    simp only [hne, ↓reduceIte] at hz
    rw [hz]
    by_cases hz1 : z = b3CellPartner
    · simp only [hz1, ↓reduceIte]
      unfold b3H_ddz1
      repeat rw [lpCoeff_cons]
      have h0 : lpCoeff [] k = 0 := rfl
      rw [h0]
      have ha : ((2 : Int) == k) = false := beq_false_of_ne (by omega)
      have hb : ((0 : Int) == k) = false := beq_false_of_ne (by omega)
      have hc : ((-2 : Int) == k) = false := beq_false_of_ne (by omega)
      simp [ha, hb, hc]
    · simp only [hz1, ↓reduceIte]
      by_cases hw0 : z = b3W0
      · simp only [hw0, ↓reduceIte]
        unfold b3H_ddw0
        repeat rw [lpCoeff_cons]
        have h0 : lpCoeff [] k = 0 := rfl
        rw [h0]
        have ha : ((3 : Int) == k) = false := beq_false_of_ne (by omega)
        have hb : ((1 : Int) == k) = false := beq_false_of_ne (by omega)
        have hc : ((-1 : Int) == k) = false := beq_false_of_ne (by omega)
        have hd : ((-3 : Int) == k) = false := beq_false_of_ne (by omega)
        simp [ha, hb, hc, hd]
      · simp only [hw0, ↓reduceIte]; rfl
  exact ⟨by change b3Mul b3DistInv b3DistInv = b3One; decide, by decide, ⟨hle_d_z1, hle_z1_d⟩, hddd, hddz1, hddz1_nz, htop⟩

/-! ### Section 6: Main Theorem -/

/-- Main theorem for `mo-362996`:
1. Every finite Coxeter system admits a unique Kazhdan–Lusztig `C'`-basis.
2. For a simple reflection `s` with `w s < w`, `C'_w C'_s = (v + v⁻¹) C'_w`, so `h_{w, s, z} = 0` for `z ≠ w`.
3. For any parabolic subgroup `W_J` with longest element `w_J` and any `w` with `J ⊆ R(w)`,
   `C'_w C'_{w_J} = P_{W_J}(v) C'_w`, so `h_{w, w_J, z} = 0` for `z ≠ w`.
4. In `H(B_3)`, the involution `d = (-1, 2, -3)` and `z_1 = (-2, -1, -3)` lie in the same left cell,
   yet `h_{d, d, z_1} = v² + 2 + v⁻² ≠ 0` (disproving general proportionality even within a left cell),
   while `h_{d, d, d} = v⁴ + 3v² + 4 + 3v⁻² + v⁻⁴` and every `z ≠ d` has `v^k`-coefficient `0` for `k ≥ 4`. -/
theorem OMA.solution : type_of% @OMA.S_mo_362996.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro W
    exact ⟨⟨klElem W, kl_basis_exists W⟩, fun C₁ C₂ h1 h2 => kl_basis_unique W C₁ C₂ h1 h2⟩
  · intro W C h hC hh w s hlt
    have hmul : heckeEq (heckeMul W (C w) (C (W.gen s))) (heckeScale (lpAdd lpV lpVInv) (C w)) :=
      heckeEq_trans (heckeMul_C_gen_right W C hC (C w) s) (kl_mulRightCs_desc W C hC (W.len w + 1) w (by omega) s hlt)
    let := W.decEq
    have hsum : heckeEq (heckeSum W (fun z => heckeScale (if z = w then lpAdd lpV lpVInv else lpZero) (C z)))
        (heckeScale (lpAdd lpV lpVInv) (C w)) :=
      heckeEq_trans (heckeSum_single W w _ (fun z hne => by simp only [hne, ↓reduceIte]; exact heckeScale_zero _))
        (by simp only [↓reduceIte]; exact heckeEq_refl _)
    have hcoef := kl_basis_linear_indep W C hC _ _
      (heckeEq_trans (heckeEq_symm (hh w (W.gen s))) (heckeEq_trans hmul (heckeEq_symm hsum)))
    refine ⟨hmul, ?_, ?_⟩
    · have hw := hcoef w; simpa using hw
    · intro z hne; have hz := hcoef z; simpa [hne] using hz
  · intro W C h J P hC hh w hw
    have hmul := kl_mul_parabolic_wJ W C hC P w hw
    let := W.decEq
    have hsum : heckeEq (heckeSum W (fun z => heckeScale (if z = w then poincarePoly W P else lpZero) (C z)))
        (heckeScale (poincarePoly W P) (C w)) :=
      heckeEq_trans (heckeSum_single W w _ (fun z hne => by simp only [hne, ↓reduceIte]; exact heckeScale_zero _))
        (by simp only [↓reduceIte]; exact heckeEq_refl _)
    have hcoef := kl_basis_linear_indep W C hC _ _
      (heckeEq_trans (heckeEq_symm (hh w P.wJ)) (heckeEq_trans hmul (heckeEq_symm hsum)))
    refine ⟨hmul, ?_, ?_⟩
    · have hw' := hcoef w; simpa using hw'
    · intro z hne; have hz := hcoef z; simpa [hne] using hz
  · exact b3_part4

