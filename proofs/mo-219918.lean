import OMAStatements.S_mo_219918

/-!
Source: https://mathoverflow.net/questions/219918
Credit: @Cameron-Lyons (Codex)

The coordinate derivation, normalized dual action, local order
criterion and divisor-class calculation work independently. The
tableau argument gives simultaneous extremizers in every column,
including for elementary divisors of unequal orders.
-/

namespace OMA.S_mo_219918
noncomputable section
open scoped Classical

theorem first_jet {R : Type} [CommRing R] {b z : ℕ} (x v : Coordinates R b z) :
    blow (jet x v) = jet (blow x) (tangent x v) := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  dsimp [blow,jet,tangent]
  funext i
  apply TrivSqZeroExt.ext
  · rfl
  · change x.1 * v.2.1 i + v.1 * x.2.1 i = x.2.1 i * v.1 + x.1 * v.2.1 i
    ring

theorem scaled_pair {R : Type} [CommRing R] {b z : ℕ} (x α v : Coordinates R b z) :
    pairing (scaledCovector x α) (tangent x v) = x.1 * pairing α v := by
  simp only [pairing,scaledCovector,tangent,mul_add,Finset.sum_add_distrib,
    Finset.mul_sum]
  have h₁ : (∑ i, α.2.1 i * (x.2.1 i * v.1)) = ∑ i, x.2.1 i * α.2.1 i * v.1 := by
    apply Finset.sum_congr rfl
    intros; ring
  have h₂ : (∑ i, α.2.1 i * (x.1 * v.2.1 i)) = ∑ i, x.1 * (α.2.1 i * v.2.1 i) := by
    apply Finset.sum_congr rfl
    intros; ring
  have h₃ : (∑ j, x.1 * α.2.2 j * v.2.2 j) = ∑ j, x.1 * (α.2.2 j * v.2.2 j) := by
    simp [mul_assoc]
  rw [h₁,h₂,h₃]
  simp only [sub_mul,Finset.sum_mul]
  ring

theorem kernels {R : Type} [CommRing R] {b z : ℕ} (x : Coordinates R b z)
    (h : x.1 = 0) (v α : Coordinates R b z) :
    (tangent x v = 0 ↔ v.1 = 0 ∧ v.2.2 = 0) ∧
    (scaledCovector x α = 0 ↔ α.2.1 = 0) := by
  constructor
  · constructor
    · intro he
      exact ⟨congrArg Prod.fst he,congrArg (fun y => y.2.2) he⟩
    · rintro ⟨ha,hb⟩
      simp [tangent,h,ha,hb]
      rfl
  · constructor
    · intro he
      exact congrArg (fun y => y.2.1) he
    · intro ha
      simp [scaledCovector,h,ha]
      rfl

theorem ord_mul {F Δ : Type} [Field F] (v : DivMap F Δ) (P : Δ) (x y : Fˣ) :
    ord v P (x*y) = ord v P x + ord v P y := by
  change v (Additive.ofMul x + Additive.ofMul y) P = _
  rw [map_add]
  rfl

theorem ord_pow {F Δ : Type} [Field F] (v : DivMap F Δ) (P : Δ) (x : Fˣ) (m : ℤ) :
    ord v P (x^m) = m * ord v P x := by
  change v (m • Additive.ofMul x) P = _
  rw [map_zsmul,Pi.smul_apply,zsmul_eq_mul]
  rfl

theorem ord_inv {F Δ : Type} [Field F] (v : DivMap F Δ) (P : Δ) (x : Fˣ) :
    ord v P x⁻¹ = -ord v P x := by
  change v (-Additive.ofMul x) P = _
  rw [map_neg]
  rfl

theorem infimum_add {I : Type} [Fintype I] [Nonempty I] (f g : I → ℤ)
    (h : (∀ i j, f i = f j) ∨ (∀ i j, g i = g j))
    {m : ℤ} (hl : IsLeast (Set.range f) m) :
    Finset.univ.inf' Finset.univ_nonempty (fun i => f i + g i) =
    m + Finset.univ.inf' Finset.univ_nonempty g := by
  obtain ⟨i,hi⟩ := hl.1
  obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty g
  apply le_antisymm
  · rcases h with hf | hg
    · exact (Finset.inf'_le _ hj).trans (by rw [hf j i,hi,he])
    · exact (Finset.inf'_le _ (Finset.mem_univ i)).trans (by rw [hg i j,hi,he])
  · apply Finset.le_inf'
    exact fun k hk => add_le_add (hl.2 ⟨k,rfl⟩) (Finset.inf'_le _ hk)

theorem formula {F Δ I : Type} [Field F] [Fintype I] [Nonempty I] (v : DivMap F Δ)
    {a x : Δ → I → Fˣ} (ha : Adapted v a x) (m : Δ → ℤ)
    (hl : ∀ P, IsLeast (Set.range fun i => ord v P (a P i)) (m P)) :
    hyperplane v (a*x) = hyperplane v x - m := by
  ext P
  simp only [hyperplane,Pi.mul_apply,ord_mul,Pi.sub_apply]
  rw [infimum_add (fun i => ord v P (a P i)) (fun i => ord v P (x P i)) (ha P) (hl P)]
  omega

theorem representatives {F Δ I : Type} [Field F] [Fintype I] [Nonempty I] (v : DivMap F Δ)
    (x : Δ → I → Fˣ) (c : Fˣ) :
    divisorClass v (hyperplane v (fun P i => c*x P i)) = divisorClass v (hyperplane v x) := by
  let a : Δ → I → Fˣ := fun _ _ => c
  have h : Adapted v a x := fun _ => .inl (fun _ _ => rfl)
  have hl : ∀ P, IsLeast (Set.range fun i => ord v P (a P i)) (v (Additive.ofMul c) P) := by
    intro P
    exact ⟨⟨Classical.arbitrary I,rfl⟩,by rintro _ ⟨_,rfl⟩; exact le_rfl⟩
  change divisorClass v (hyperplane v (a*x)) = _
  have hz : divisorClass v (v (Additive.ofMul c)) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,rfl⟩
  rw [formula v h _ hl,map_sub,hz,sub_zero]

theorem two_classes {F Δ I : Type} [Field F] [Fintype I] [Nonempty I] (v : DivMap F Δ)
    (a x y : Δ → I → Fˣ) (hx : Adapted v a x) (hy : Adapted v a y)
    (lo hi : Δ → ℤ) (hl : ∀ P, IsLeast (Set.range fun i => ord v P (a P i)) (lo P))
    (hh : ∀ P, IsGreatest (Set.range fun i => ord v P (a P i)) (hi P)) :
    divisorClass v (hyperplane v (a*x)) - divisorClass v (hyperplane v x) =
      -divisorClass v lo ∧
    divisorClass v (hyperplane v (a⁻¹*y)) - divisorClass v (hyperplane v y) =
      divisorClass v hi := by
  have hy' : Adapted v a⁻¹ y := by
    intro P
    rcases hy P with h|h
    · exact .inl (fun i j => by simp only [Pi.inv_apply,ord_inv,h i j])
    · exact .inr h
  have h' : ∀ P, IsLeast (Set.range fun i => ord v P (a⁻¹ P i)) ((-hi) P) := by
    intro P
    obtain ⟨i,he⟩ := (hh P).1
    refine ⟨⟨i,?_⟩,?_⟩
    · simp only [Pi.inv_apply,ord_inv,Pi.neg_apply,he]
    · rintro _ ⟨k,rfl⟩
      simp only [Pi.inv_apply,ord_inv,Pi.neg_apply]
      exact neg_le_neg ((hh P).2 ⟨k,rfl⟩)
  rw [formula v hx _ hl,formula v hy' _ h',map_sub,map_sub,map_neg]
  constructor <;> abel

theorem elementary_order {F Δ : Type} [Field F] (v : DivMap F Δ)
    (t : Δ → Fˣ) (b : Δ → ℕ) (h : ∀ P, ord v P (t P) = exceptional b P)
    (d : ℕ) (P : Δ) (i : Fin d) :
    ord v P (diag d t b P i) = elementary (b P) i := by
  rw [diag,ord_pow,h]
  by_cases hb : b P = 0
  · simp [exceptional,hb,elementary]
  · simp [exceptional,hb]

theorem tangent_classes {F Δ : Type} [Field F] {d : ℕ} [NeZero d]
    (v : DivMap F Δ) (t : Δ → Fˣ) (b : Δ → ℕ)
    (h : ∀ P, ord v P (t P) = exceptional b P) (hd : ∀ P, b P < d)
    (x y : Δ → Fin d → Fˣ) (hx : Adapted v (diag d t b) x) (hy : Adapted v (diag d t b) y) :
    divisorClass v (hyperplane v (diag d t b * x)) = divisorClass v (hyperplane v x) ∧
    divisorClass v (hyperplane v ((diag d t b)⁻¹ * y)) =
      divisorClass v (hyperplane v y) + divisorClass v (exceptional b) := by
  have low : ∀ P, IsLeast (Set.range fun i => ord v P (diag d t b P i)) ((0 : Δ → ℤ) P) := by
    intro P
    simp only [elementary_order v t b h,Pi.zero_apply]
    constructor
    · exact ⟨0,by simp [elementary,Nat.sub_pos_of_lt (hd P)]⟩
    · rintro _ ⟨i,rfl⟩
      simp only [elementary]
      split <;> decide
  have high : ∀ P, IsGreatest (Set.range fun i => ord v P (diag d t b P i)) (exceptional b P) := by
    intro P
    have dn := NeZero.ne d
    simp only [elementary_order v t b h]
    constructor
    · refine ⟨⟨d-1, by omega⟩,?_⟩
      simp only [elementary,exceptional]
      split <;> split <;> omega
    · rintro _ ⟨i,rfl⟩
      simp only [elementary,exceptional]
      split <;> split <;> omega
  obtain ⟨hl,hh⟩ := two_classes v _ _ _ hx hy 0 _ low high
  rw [map_zero,neg_zero] at hl
  exact ⟨sub_eq_zero.mp hl,by rw [add_comm]; exact sub_eq_iff_eq_add.mp hh⟩

theorem entry_bounds {d k : ℕ} (f : Fin k → Fin d) (hf : StrictMono f) (i : Fin k) :
    i.val ≤ (f i).val ∧ (f i).val + k ≤ d + i.val := by
  have low (j : ℕ) (hj : j < k) : j ≤ (f ⟨j,hj⟩).val := by
    induction j with
    | zero => omega
    | succ j ih =>
      have e := ih (by omega)
      have e' : f ⟨j,by omega⟩ < f ⟨j+1,hj⟩ := hf (by simp)
      omega
  have high (n j : ℕ) (hj : j + n < k) : (f ⟨j,by omega⟩).val + n < d := by
    induction n generalizing j with
    | zero => omega
    | succ n ih =>
      have e := ih (j+1) (by omega)
      have e' : f ⟨j,by omega⟩ < f ⟨j+1,by omega⟩ := hf (by simp)
      omega
  have q := high (k - 1 - i.val) i.val (by omega)
  change (f i).val + (k - 1 - i.val) < d at q
  exact ⟨low i.val i.isLt,by omega⟩

theorem weight_extrema {k d : ℕ} {h : Fin k → ℕ} (hd : ∀ j, h j ≤ d)
    (hh : Antitone h) (a : Fin d → ℤ) (ha : Monotone a) :
    IsLeast (Set.range (weight (h := h) a)) (weight a (lowTable hd)) ∧
    IsGreatest (Set.range (weight (h := h) a)) (weight a (highTable hd hh)) := by
  constructor
  · refine ⟨⟨_,rfl⟩,?_⟩
    rintro _ ⟨T,rfl⟩
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro i _
    exact ha (Fin.le_def.mpr (entry_bounds _ (T.property.1 j) i).1)
  · refine ⟨⟨_,rfl⟩,?_⟩
    rintro _ ⟨T,rfl⟩
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro i _
    apply ha
    apply Fin.le_def.mpr
    change (T.val j i).val ≤ d - h j + i.val
    have e := (entry_bounds _ (T.property.1 j) i).2
    omega

theorem count_final (n m : ℕ) :
    (∑ i : Fin n, if i.val < m then (0:ℤ) else 1) = ((n-m : ℕ) : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih]
    split <;> omega

theorem elementary_extrema {k d : ℕ} {h : Fin k → ℕ} (hd : ∀ j, h j ≤ d)
    (hh : Antitone h) (b : ℕ) :
    IsLeast (Set.range (weight (h := h) (elementary (d:=d) b))) (minBoxes d h b) ∧
    IsGreatest (Set.range (weight (h := h) (elementary (d:=d) b))) (maxBoxes h b) := by
  have ha : Monotone (elementary (d:=d) b) := by
    intro i j hij
    unfold elementary
    split <;> split <;> omega
  have he := weight_extrema hd hh _ ha
  have e1 : weight (elementary b) (lowTable hd) = minBoxes d h b := by
    apply Finset.sum_congr rfl
    intro j _
    exact count_final (h j) (d-b)
  have e2 : weight (elementary b) (highTable hd hh) = maxBoxes h b := by
    apply Finset.sum_congr rfl
    intro j _
    have hj := hd j
    change (∑ i : Fin (h j), if d - h j + i.val < d-b then (0:ℤ) else 1) = _
    calc
      _ = ∑ i : Fin (h j), if i.val < h j - b then (0:ℤ) else 1 := by
        apply Finset.sum_congr rfl
        intro i _
        split <;> split <;> omega
      _ = _ := by rw [count_final]; omega
  rwa [e1,e2] at he

theorem ord_product {F Δ J : Type} [Field F] [Fintype J]
    (v : DivMap F Δ) (P : Δ) (f : J → Fˣ) :
    ord v P (∏ i, f i) = ∑ i, ord v P (f i) := by
  suffices ∀ A : Finset J, ord v P (∏ i ∈ A, f i) = ∑ i ∈ A, ord v P (f i) from this _
  intro A
  induction A using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Finset.sum_empty]
    change v 0 P = 0
    simp
  | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ord_mul,ih]

theorem schur_ord {F Δ : Type} [Field F] {d k : ℕ} (h : Fin k → ℕ)
    (v : DivMap F Δ) (a : Δ → Fin d → Fˣ) (P : Δ) (T : Tableaux d h) :
    ord v P (schur h a P T) = weight (fun i => ord v P (a P i)) T := by
  simp only [schur,ord_product,weight]

theorem schur_classes {F Δ : Type} [Field F] {d k : ℕ} {h : Fin k → ℕ}
    (hd : ∀ j, h j ≤ d) (hh : Antitone h) (v : DivMap F Δ)
    (t : Δ → Fˣ) (b : Δ → ℕ) (ht : ∀ P, ord v P (t P) = exceptional b P)
    (x y : Δ → Tableaux d h → Fˣ)
    (hx : Adapted v (schur h (diag d t b)) x) (hy : Adapted v (schur h (diag d t b)) y) :
    divisorClass v (schurDiv hd v (schur h (diag d t b)*x)) - divisorClass v (schurDiv hd v x) =
      -divisorClass v (fun P => minBoxes d h (b P)) ∧
    divisorClass v (schurDiv hd v ((schur h (diag d t b))⁻¹*y)) - divisorClass v (schurDiv hd v y) =
      divisorClass v (fun P => maxBoxes h (b P)) := by
  let _ : Nonempty (Tableaux d h) := ⟨lowTable hd⟩
  apply two_classes v _ _ _ hx hy
  · intro P
    simp only [schur_ord,elementary_order v t b ht]
    exact (elementary_extrema hd hh (b P)).1
  · intro P
    simp only [schur_ord,elementary_order v t b ht]
    exact (elementary_extrema hd hh (b P)).2

theorem shear_identity {R : Type} [CommRing R] {b z : ℕ} (x v α : Coordinates R b z) :
    shear (-x.2.1) (shear x.2.1 v) = v ∧ dualShear (-x.2.1) (dualShear x.2.1 α) = α ∧
    shear x.2.1 (tangent x v) = (v.1,fun i => x.1*v.2.1 i,v.2.2) ∧
    dualShear x.2.1 (scaledCovector x α) = (x.1*α.1,α.2.1,fun i => x.1*α.2.2 i) := by
  simp [shear,dualShear,tangent,scaledCovector,Finset.sum_neg_distrib]

theorem paired_frames {R : Type} [CommRing R] {b z : ℕ} (u : Fin b → R) (v α : Coordinates R b z) :
    pairing (dualShear u α) (shear u v) = pairing α v := by
  simp only [pairing,dualShear,shear,add_mul,mul_sub,Finset.sum_mul,Finset.sum_sub_distrib]
  have eq : ∑ i, α.2.1 i*(u i*v.1) = ∑ i, u i*α.2.1 i*v.1 := by
    apply Finset.sum_congr rfl
    intros; ring
  rw [eq]
  ring

theorem one_column (d b r : ℕ) :
    minBoxes d (fun _ : Fin 1 => r) b = ((r-(d-b) : ℕ) : ℤ) ∧
    maxBoxes (fun _ : Fin 1 => r) b = (min r b : ℕ) := by
  simp [minBoxes,maxBoxes]

theorem integral_threshold {F I Δ : Type} [Field F] [Fintype I] [Nonempty I]
    (v : DivMap F Δ) (P : Δ) (O : Subring F)
    (hO : ∀ c : Fˣ, (c : F) ∈ O ↔ 0 ≤ ord v P c) (x : Δ → I → Fˣ) (c : Fˣ) :
    (∀ i, (c : F) * ↑(x P i) ∈ O) ↔ hyperplane v x P ≤ ord v P c := by
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j => ord v P (x P j))
    rw [hyperplane,hi]
    have hn := (hO (c*x P i)).mp (h i)
    rw [ord_mul] at hn
    omega
  · intro h i
    apply (hO (c*x P i)).mpr
    rw [ord_mul]
    have he := Finset.inf'_le (fun j => ord v P (x P j)) (Finset.mem_univ i)
    unfold hyperplane at h
    omega

theorem change_bound {F I Δ : Type} [Field F] [Fintype I] [Nonempty I]
    (v : DivMap F Δ) (P : Δ) (O : Subring F)
    (hO : ∀ c : Fˣ, (c : F) ∈ O ↔ 0 ≤ ord v P c)
    (x y : Δ → I → Fˣ) (A : I → I → O)
    (ha : ∀ i, (y P i : F) = ∑ j, (A i j : F) * ↑(x P j)) :
    hyperplane v y P ≤ hyperplane v x P := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j => ord v P (x P j))
  let c := (x P i)⁻¹
  have he : hyperplane v x P = ord v P c := by rw [hyperplane,hi]; exact (ord_inv _ _ _).symm
  have hx := (integral_threshold v P O hO x c).mpr he.le
  rw [he,← integral_threshold v P O hO y]
  intro k
  rw [ha,Finset.mul_sum]
  apply O.sum_mem
  intro j _
  rw [mul_left_comm]
  exact O.mul_mem (A k j).property (hx j)

theorem frame_independence {F I Δ : Type} [Field F] [Fintype I] [Nonempty I]
    (v : DivMap F Δ) (P : Δ) (O : Subring F)
    (hO : ∀ c : Fˣ, (c : F) ∈ O ↔ 0 ≤ ord v P c)
    (x y : Δ → I → Fˣ) (A B : I → I → O)
    (ha : ∀ i, (y P i : F) = ∑ j, (A i j : F) * ↑(x P j))
    (hb : ∀ i, (x P i : F) = ∑ j, (B i j : F) * ↑(y P j)) :
    hyperplane v x P = hyperplane v y P :=
  le_antisymm (change_bound v P O hO y x B hb) (change_bound v P O hO x y A ha)

theorem pullback_formula :
    (∀ {F Δ : Type} [Field F] {d : ℕ} [NeZero d]
    (v : DivMap F Δ) (t : Δ → Fˣ) (b : Δ → ℕ)
    (_h : ∀ P, ord v P (t P) = exceptional b P) (_hd : ∀ P, b P < d)
    (x y : Δ → Fin d → Fˣ) (_hx : Adapted v (diag d t b) x) (_hy : Adapted v (diag d t b) y),
    divisorClass v (hyperplane v (diag d t b * x)) = divisorClass v (hyperplane v x) ∧
    divisorClass v (hyperplane v ((diag d t b)⁻¹ * y)) =
      divisorClass v (hyperplane v y) + divisorClass v (exceptional b)) ∧
    (∀ {R : Type} [CommRing R] {b z : ℕ} (x v : Coordinates R b z),
    blow (jet x v) = jet (blow x) (tangent x v)) ∧
    (∀ {R : Type} [CommRing R] {b z : ℕ} (x α v : Coordinates R b z),
    pairing (scaledCovector x α) (tangent x v) = x.1 * pairing α v) ∧
    (∀ {R : Type} [CommRing R] {b z : ℕ} (x v α : Coordinates R b z),
    shear (-x.2.1) (shear x.2.1 v) = v ∧ dualShear (-x.2.1) (dualShear x.2.1 α) = α ∧
    shear x.2.1 (tangent x v) = (v.1,fun i => x.1*v.2.1 i,v.2.2) ∧
    dualShear x.2.1 (scaledCovector x α) = (x.1*α.1,α.2.1,fun i => x.1*α.2.2 i)) ∧
    (∀ {R : Type} [CommRing R] {b z : ℕ} (u : Fin b → R) (v α : Coordinates R b z),
    pairing (dualShear u α) (shear u v) = pairing α v) ∧
    (∀ {R : Type} [CommRing R] {b z : ℕ} (x : Coordinates R b z)
    (_h : x.1 = 0) (v α : Coordinates R b z),
    (tangent x v = 0 ↔ v.1 = 0 ∧ v.2.2 = 0) ∧
    (scaledCovector x α = 0 ↔ α.2.1 = 0)) ∧
    (∀ {F I Δ : Type} [Field F] [Fintype I] [Nonempty I]
    (v : DivMap F Δ) (P : Δ) (O : Subring F)
    (_hO : ∀ c : Fˣ, (c : F) ∈ O ↔ 0 ≤ ord v P c) (x : Δ → I → Fˣ) (c : Fˣ),
    (∀ i, (c : F) * ↑(x P i) ∈ O) ↔ hyperplane v x P ≤ ord v P c) ∧
    (∀ {F I Δ : Type} [Field F] [Fintype I] [Nonempty I]
    (v : DivMap F Δ) (P : Δ) (O : Subring F)
    (_hO : ∀ c : Fˣ, (c : F) ∈ O ↔ 0 ≤ ord v P c)
    (x y : Δ → I → Fˣ) (A B : I → I → O)
    (_ha : ∀ i, (y P i : F) = ∑ j, (A i j : F) * ↑(x P j))
    (_hb : ∀ i, (x P i : F) = ∑ j, (B i j : F) * ↑(y P j)),
    hyperplane v x P = hyperplane v y P) ∧
    (∀ {F Δ I : Type} [Field F] [Fintype I] [Nonempty I] (v : DivMap F Δ)
    (x : Δ → I → Fˣ) (c : Fˣ),
    divisorClass v (hyperplane v (fun P i => c*x P i)) = divisorClass v (hyperplane v x)) ∧
    (∀ {F Δ I : Type} [Field F] [Fintype I] [Nonempty I] (v : DivMap F Δ)
    (a x y : Δ → I → Fˣ) (_hx : Adapted v a x) (_hy : Adapted v a y)
    (lo hi : Δ → ℤ) (_hl : ∀ P, IsLeast (Set.range fun i => ord v P (a P i)) (lo P))
    (_hh : ∀ P, IsGreatest (Set.range fun i => ord v P (a P i)) (hi P)),
    divisorClass v (hyperplane v (a*x)) - divisorClass v (hyperplane v x) =
      -divisorClass v lo ∧
    divisorClass v (hyperplane v (a⁻¹*y)) - divisorClass v (hyperplane v y) =
      divisorClass v hi) ∧
    (∀ {F Δ : Type} [Field F] {d k : ℕ} (h : Fin k → ℕ)
    (v : DivMap F Δ) (a : Δ → Fin d → Fˣ) (P : Δ) (T : Tableaux d h),
    ord v P (schur h a P T) = weight (fun i => ord v P (a P i)) T) ∧
    (∀ {k d : ℕ} {h : Fin k → ℕ} (hd : ∀ j, h j ≤ d)
    (hh : Antitone h) (a : Fin d → ℤ) (_ha : Monotone a),
    IsLeast (Set.range (weight (h := h) a)) (weight a (lowTable hd)) ∧
    IsGreatest (Set.range (weight (h := h) a)) (weight a (highTable hd hh))) ∧
    (∀ {F Δ : Type} [Field F] {d k : ℕ} {h : Fin k → ℕ}
    (hd : ∀ j, h j ≤ d) (_hh : Antitone h) (v : DivMap F Δ)
    (t : Δ → Fˣ) (b : Δ → ℕ) (_ht : ∀ P, ord v P (t P) = exceptional b P)
    (x y : Δ → Tableaux d h → Fˣ)
    (_hx : Adapted v (schur h (diag d t b)) x) (_hy : Adapted v (schur h (diag d t b)) y),
    divisorClass v (schurDiv hd v (schur h (diag d t b)*x)) - divisorClass v (schurDiv hd v x) =
      -divisorClass v (fun P => minBoxes d h (b P)) ∧
    divisorClass v (schurDiv hd v ((schur h (diag d t b))⁻¹*y)) - divisorClass v (schurDiv hd v y) =
      divisorClass v (fun P => maxBoxes h (b P))) ∧
    (∀ (d b r : ℕ),
    minBoxes d (fun _ : Fin 1 => r) b = ((r-(d-b) : ℕ) : ℤ) ∧
    maxBoxes (fun _ : Fin 1 => r) b = (min r b : ℕ)) := by
  exact ⟨@tangent_classes,
    @first_jet,
    @scaled_pair,
    @shear_identity,
    @paired_frames,
    @kernels,
    @integral_threshold,
    @frame_independence,
    @representatives,
    @two_classes,
    @schur_ord,
    @weight_extrema,
    @schur_classes,
    @one_column⟩

end
end OMA.S_mo_219918

open OMA.S_mo_219918

theorem OMA.solution : type_of% @OMA.S_mo_219918.main := by
  exact pullback_formula
