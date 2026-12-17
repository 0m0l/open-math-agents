import OMAStatements.S_mo_153361

namespace OMA.S_mo_153361

private theorem fiveRoot (k : ℕ) :
    ∃ t : ℕ, (∃ z, t = 5*z+2) ∧ 5^(k+1) ∣ t^2+1 := by
  induction k with
  | zero => exact ⟨2, ⟨0, by norm_num⟩, by decide⟩
  | succ k ih =>
    obtain ⟨t, ⟨z, hz⟩, r, hr⟩ := ih
    let m : ℕ := 5^(k+1)
    obtain ⟨s, hs⟩ : 5 ∣ m := by
      dsimp [m]
      rw [pow_succ]
      exact dvd_mul_left _ _
    refine ⟨t+m*r, ⟨z+s*r, ?_⟩, r*(2*z+1+s*r), ?_⟩
    · rw [hz, hs]
      ring
    · rw [pow_succ]
      change (t+m*r)^2+1 = m*5*(r*(2*z+1+s*r))
      calc
        (t+m*r)^2+1 = t^2+1 + 2*t*m*r + (m*r)^2 := by ring
        _ = m*r + 2*t*m*r + (m*r)^2 := by rw [hr]
        _ = m*r*(1+2*t+m*r) := by ring
        _ = m*r*(5*(2*z+1+s*r)) := by
          congr 1
          rw [hz, hs]
          ring
        _ = _ := by ring

private abbrev prodSolutions (m : ℕ) (c : ZMod m) :=
  {v : ZMod m × ZMod m // v.1*v.2 = c}

private abbrev residueBoxSolutions (m : ℕ) (c : ℤ) :=
  {v : Fin m × Fin m //
    (form (centered m v.1) (centered m v.2) : ZMod m) = (c : ZMod m)}

private noncomputable def translate (R : Type) [AddGroup R] (c : R) : R ≃ R where
  toFun x := x - c
  invFun x := x + c
  left_inv x := sub_add_cancel x c
  right_inv x := add_sub_cancel_right x c

private noncomputable def centeredEquiv (m : ℕ) [NeZero m] : Fin m ≃ ZMod m :=
  (ZMod.finEquiv m).toEquiv.trans (translate (ZMod m) ((m / 2 : ℕ) : ZMod m))

private theorem centeredEquiv_apply (m : ℕ) [NeZero m] (i : Fin m) :
    centeredEquiv m i = (centered m i : ZMod m) := by
  have h : ZMod.finEquiv m i = (i.val : ZMod m) := by
    apply ZMod.val_injective m
    rw [ZMod.val_natCast_of_lt i.isLt]
    cases m with
    | zero => exact Fin.elim0 i
    | succ m => rfl
  change ZMod.finEquiv m i - ((m / 2 : ℕ) : ZMod m) = _
  rw [h]
  simp only [centered, Int.cast_sub, Int.cast_natCast]

private noncomputable def rotated (m : ℕ) (t : ZMod m)
    (invt inv2 : ZMod m) (hi : invt*t = 1) (h2 : inv2*2 = 1) :
    (ZMod m × ZMod m) ≃ (ZMod m × ZMod m) where
  toFun v := (v.1 + t*v.2, v.1 - t*v.2)
  invFun v := (inv2*(v.1+v.2), invt*inv2*(v.1-v.2))
  left_inv v := by
    apply Prod.ext
    · dsimp
      linear_combination v.1 * h2
    · dsimp
      calc
        _ = (invt*t)*(inv2*2)*v.2 := by ring
        _ = _ := by rw [hi, h2, one_mul, one_mul]
  right_inv v := by
    apply Prod.ext
    · dsimp
      calc
        _ = inv2*(v.1+v.2)+(invt*t)*inv2*(v.1-v.2) := by ring
        _ = _ := by rw [hi, one_mul]; linear_combination v.1 * h2
    · dsimp
      calc
        _ = inv2*(v.1+v.2)-(invt*t)*inv2*(v.1-v.2) := by ring
        _ = _ := by rw [hi, one_mul]; linear_combination v.2 * h2

private noncomputable def toProd (k : ℕ) (t : ZMod (5^(k+1))) (ht : t^2 = -1)
    (c : ℤ) :
    residueBoxSolutions (5^(k+1)) c ≃ prodSolutions (5^(k+1)) (c : ZMod (5^(k+1))) := by
  let m := 5^(k+1)
  letI : NeZero m := ⟨by positivity⟩
  have hinv : (-t)*t = 1 := by rw [neg_mul, ← pow_two, ht, neg_neg]
  let a : ZMod m := ((m+1)/2 : ℕ)
  have hm : m % 2 = 1 := by
    dsimp [m]
    rw [Nat.pow_mod]
    norm_num
  have ha : a*2 = 1 := by
    have h : (m+1)/2*2 = m+1 := by omega
    calc
      a*2 = (((m+1)/2*2 : ℕ) : ZMod m) := by dsimp [a]; push_cast; rfl
      _ = 1 := by rw [h, Nat.cast_add, ZMod.natCast_self]; simp
  let e := ((centeredEquiv m).prodCongr (centeredEquiv m)).trans
    (rotated m t (-t) a hinv ha)
  apply e.subtypeEquiv
  intro v
  change _ ↔ (centeredEquiv m v.1 + t * centeredEquiv m v.2) *
    (centeredEquiv m v.1 - t * centeredEquiv m v.2) = _
  rw [centeredEquiv_apply, centeredEquiv_apply]
  have h (x y : ZMod m) : (x+t*y)*(x-t*y) = x^2+y^2 := by
    calc
      _ = x^2-t^2*y^2 := by ring
      _ = _ := by rw [ht]; ring
  rw [h]
  change
    (form (centered m v.1) (centered m v.2) : ZMod m) = (c : ZMod m) ↔
      (centered m v.1 : ZMod m)^2 + (centered m v.2 : ZMod m)^2 = (c : ZMod m)
  simp only [form, Int.cast_add, Int.cast_pow]

private theorem card_bound (k : ℕ) :
    (k+1)*5^k ≤ Fintype.card (prodSolutions (5^(k+1)) 0) := by
  let m := 5^(k+1)
  let : NeZero m := ⟨by positivity⟩
  let D := Σ i : Fin (k+1), Fin (5^(k-i.val)) × Fin (5^i.val)
  have split (i : Fin (k+1)) : i.val + (k-i.val) = k := by omega
  have power (i : Fin (k+1)) : 5^(i.val+1)*5^(k-i.val) = m := by
    rw [← pow_add]
    congr 1
    have := split i
    omega
  have power' (i : Fin (k+1)) : 5^i.val * 5^(k+1-i.val) = m := by
    rw [← pow_add]
    congr 1
    omega
  let x (d : D) := 5^d.1.val * (1 + 5*d.2.1.val)
  let y (d : D) := 5^(k+1-d.1.val) * d.2.2.val
  have hx (d : D) : x d < m := by
    have h := d.2.1.isLt
    have h' : 1+5*d.2.1.val < 5*5^(k-d.1.val) := by omega
    have h'' := Nat.mul_lt_mul_of_pos_left h' (by positivity : 0 < 5^d.1.val)
    calc
      x d < 5^d.1.val*(5*5^(k-d.1.val)) := h''
      _ = m := by rw [← mul_assoc, ← pow_succ, power]
  have hy (d : D) : y d < m := by
    have h := d.2.2.isLt
    have h' := Nat.mul_lt_mul_of_pos_left h (by positivity : 0 < 5^(k+1-d.1.val))
    exact h'.trans_eq (by rw [mul_comm, power'])
  have hprod (d : D) : x d * y d = m * ((1+5*d.2.1.val) * d.2.2.val) := by
    dsimp [x, y]
    rw [← power' d.1]
    ring
  let f (d : D) : prodSolutions m 0 := ⟨((x d : ZMod m), (y d : ZMod m)), by
    change (x d : ZMod m)*(y d : ZMod m) = 0
    rw [← Nat.cast_mul, hprod, Nat.cast_mul, ZMod.natCast_self, zero_mul]⟩
  have hval (d : D) : 5^d.1.val ∣ x d ∧ ¬ 5^(d.1.val+1) ∣ x d := by
    refine ⟨dvd_mul_right _ _, ?_⟩
    intro hd
    have hp : 0 < 5^d.1.val := by positivity
    have hh : 5 ∣ 1 + 5*d.2.1.val := by
      apply Nat.dvd_of_mul_dvd_mul_left hp
      simpa [x, pow_succ] using hd
    omega
  have hinj : Function.Injective f := by
    intro ⟨i,u,v⟩ ⟨j,u',v'⟩ h
    have hxx := congrArg (fun w : prodSolutions m 0 => w.1.1.val) h
    have hyy := congrArg (fun w : prodSolutions m 0 => w.1.2.val) h
    change ((x ⟨i,u,v⟩ : ZMod m)).val = ((x ⟨j,u',v'⟩ : ZMod m)).val at hxx
    change ((y ⟨i,u,v⟩ : ZMod m)).val = ((y ⟨j,u',v'⟩ : ZMod m)).val at hyy
    rw [ZMod.val_natCast_of_lt (hx _), ZMod.val_natCast_of_lt (hx _)] at hxx
    rw [ZMod.val_natCast_of_lt (hy _), ZMod.val_natCast_of_lt (hy _)] at hyy
    have hij : i = j := by
      apply Fin.ext
      by_contra! hn
      rcases lt_or_gt_of_ne hn with hl | hl
      · have hd := (pow_dvd_pow (5 : ℕ) (show i.val+1 ≤ j.val by omega)).trans
          (hval ⟨j,u',v'⟩).1
        rw [← hxx] at hd
        exact (hval ⟨i,u,v⟩).2 hd
      · have hd := (pow_dvd_pow (5 : ℕ) (show j.val+1 ≤ i.val by omega)).trans
          (hval ⟨i,u,v⟩).1
        rw [hxx] at hd
        exact (hval ⟨j,u',v'⟩).2 hd
    subst j
    have hu : u = u' := by
      apply Fin.ext
      change 5^i.val*(1+5*u.val) = 5^i.val*(1+5*u'.val) at hxx
      have := mul_left_cancel₀ (by positivity : (5 : ℕ)^i.val ≠ 0) hxx
      omega
    have hv : v = v' := by
      apply Fin.ext
      change 5^(k+1-i.val)*v.val = 5^(k+1-i.val)*v'.val at hyy
      exact mul_left_cancel₀ (by positivity) hyy
    subst u'
    subst v'
    rfl
  have hc : Fintype.card D = (k+1)*5^k := by
    dsimp [D]
    rw [Fintype.card_sigma]
    simp only [Fintype.card_prod, Fintype.card_fin]
    have hterm (i : Fin (k+1)) : 5^(k-i.val)*5^i.val = (5:ℕ)^k := by
      rw [← pow_add, add_comm, split]
    simp [hterm]
  rw [← hc]
  exact Fintype.card_le_of_injective f hinj

private theorem card_one (m : ℕ) [NeZero m] :
    Fintype.card (prodSolutions m 1) ≤ m := by
  let f (u : prodSolutions m 1) : ZMod m := u.1.1
  have hf : Function.Injective f := by
    rintro ⟨⟨a,b⟩, ha⟩ ⟨⟨a',b'⟩, hb⟩ h
    change a = a' at h
    subst a'
    change a*b = 1 at ha
    change a*b' = 1 at hb
    have : b = b' := calc
      b = (a*b')*b := by rw [hb, one_mul]
      _ = (a*b)*b' := by ring
      _ = b' := by rw [ha, one_mul]
    subst b'
    rfl
  simpa only [ZMod.card] using Fintype.card_le_of_injective f hf

private theorem binaryForm_irreducible : Irreducible binaryForm := by
  let e := MvPolynomial.optionEquivLeft ℤ Unit
  let a : MvPolynomial Unit ℤ := MvPolynomial.X () ^ 2
  let p : Polynomial (MvPolynomial Unit ℤ) := Polynomial.X ^ 2 + Polynomial.C a
  have he : e binaryForm = p := by
    simp [e, binaryForm, p, a, MvPolynomial.optionEquivLeft_X_none,
      MvPolynomial.optionEquivLeft_X_some]
  apply (MulEquiv.irreducible_iff e.toRingEquiv.toMulEquiv).mp
  change Irreducible (e binaryForm)
  rw [he]
  let φ := MvPolynomial.eval₂Hom (Int.castRingHom ℚ) (fun _ : Unit => (1 : ℚ))
  have hmonic : p.Monic := Polynomial.monic_X_pow_add_C a (by decide)
  apply Polynomial.Monic.irreducible_of_irreducible_map φ p hmonic
  have hp : p.map φ = (Polynomial.X ^ 2 + Polynomial.C 1 : Polynomial ℚ) := by
    simp [p, a, φ]
  rw [hp]
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [Polynomial.natDegree_X_pow_add_C]
    decide
  · intro x hx
    have hx' : x ^ 2 + 1 = 0 := by simpa [Polynomial.IsRoot] using hx
    nlinarith [sq_nonneg x]

private theorem boxPoint_range (B : ℕ) (x : ℤ) :
    (-(B : ℤ) ≤ x ∧ x ≤ B) ↔ ∃! i, boxPoint B i = x := by
  constructor
  · intro ⟨hl, hu⟩
    have hNat : ((x + (B : ℤ)).toNat : ℤ) = x + B :=
      Int.toNat_of_nonneg (by omega)
    let i : Fin (2 * B + 1) := ⟨(x + B).toNat, by omega⟩
    have hi : boxPoint B i = x := by
      dsimp [boxPoint, i]
      omega
    refine ⟨i, hi, ?_⟩
    intro j hj
    apply Fin.ext
    have h := hj.trans hi.symm
    unfold boxPoint at h
    omega
  · rintro ⟨i, rfl, _⟩
    have hi := i.isLt
    dsimp [boxPoint]
    omega

private def toIntegerBox (m : ℕ) (hm : m % 2 = 1) (c : ℤ) :
    residueBoxSolutions m c ≃ boxSolutions (m / 2) m c := by
  let e := finCongr (show m = 2 * (m / 2) + 1 by omega)
  apply (e.prodCongr e).subtypeEquiv
  intro v
  rfl

private theorem comparisonBound (k : ℕ) :
    let m := 5 ^ (k + 1)
    let B := m / 2
    Nonempty (boxSolutions B m 0) ∧ Nonempty (boxSolutions B m 1) ∧
      (k+1) * Fintype.card (boxSolutions B m 1) ≤ 5 * Fintype.card (boxSolutions B m 0) := by
  obtain ⟨t, _, ht⟩ := fiveRoot k
  let m := 5^(k+1)
  let : NeZero m := ⟨by positivity⟩
  have hodd : m % 2 = 1 := by
    dsimp [m]
    rw [Nat.pow_mod]
    norm_num
  have hn : (t : ZMod m)^2 = -1 := by
    have h : (t : ZMod m)^2 + 1 = 0 := by
      rw [← Nat.cast_one, ← Nat.cast_pow, ← Nat.cast_add]
      obtain ⟨d, hd⟩ := ht
      change t^2+1 = m*d at hd
      rw [hd, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    calc
      _ = ((t : ZMod m)^2 + 1) - 1 := by ring
      _ = _ := by rw [h, zero_sub]
  let e0 := (toIntegerBox m hodd 0).symm.trans (toProd k (t : ZMod m) hn 0)
  let e1 := (toIntegerBox m hodd 1).symm.trans (toProd k (t : ZMod m) hn 1)
  refine ⟨⟨e0.symm ⟨(0, 0), by simp⟩⟩, ⟨e1.symm ⟨(1, 1), by simp⟩⟩, ?_⟩
  change (k+1) * Fintype.card (boxSolutions (m / 2) m 1) ≤
    5 * Fintype.card (boxSolutions (m / 2) m 0)
  rw [Fintype.card_congr e0, Fintype.card_congr e1]
  push_cast
  change (k+1) * Fintype.card (prodSolutions m (1 : ZMod m)) ≤
    5 * Fintype.card (prodSolutions m (0 : ZMod m))
  calc
    _ ≤ (k+1)*m := Nat.mul_le_mul_left _ (card_one m)
    _ = 5*((k+1)*5^k) := by dsimp [m]; rw [pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (card_bound k)

private theorem arbitrarilyLargeRatio (K : ℕ) :
    ∃ k : ℕ, 2 ≤ k ∧
      let m := 5 ^ k
      let B := m / 2
      Nonempty (boxSolutions B m 1) ∧
        K * Fintype.card (boxSolutions B m 1) < Fintype.card (boxSolutions B m 0) := by
  let j := 5 * K + 1
  obtain ⟨_, hne, hle⟩ := comparisonBound j
  refine ⟨j+1, by dsimp [j]; omega, hne, ?_⟩
  have := hne
  have hlt := Nat.mul_lt_mul_of_pos_right (show 5 * K < j + 1 by dsimp [j]; omega)
    (Fintype.card_pos (α := boxSolutions (5^(j+1) / 2) (5^(j+1)) 1))
  rw [mul_assoc] at hlt
  have h := hlt.trans_le hle
  omega

private theorem fixedModulus (B : ℕ) :
    B / 2 + 1 ≤ Fintype.card (boxSolutions B 4 0) ∧ IsEmpty (boxSolutions B 4 3) := by
  constructor
  · let zeroPoint : Fin (2 * B + 1) := ⟨B, by omega⟩
    let evenPoint (i : Fin (B / 2 + 1)) : Fin (2 * B + 1) :=
      ⟨B + 2 * i.val, by
        have := i.isLt
        omega⟩
    have hzero : boxPoint B zeroPoint = 0 := by simp [boxPoint, zeroPoint]
    have heven (i : Fin (B / 2 + 1)) : boxPoint B (evenPoint i) = 2 * (i.val : ℤ) := by
      dsimp [boxPoint, evenPoint]
      omega
    have hfour : (4 : ZMod 4) = 0 := by decide
    let f (i : Fin (B / 2 + 1)) : boxSolutions B 4 0 :=
      ⟨(evenPoint i, zeroPoint), by
        change (form (boxPoint B (evenPoint i)) (boxPoint B zeroPoint) : ZMod 4) = 0
        simp [form, heven, hzero, mul_pow, hfour]⟩
    have hf : Function.Injective f := by
      intro i j h
      have hval := congrArg (fun v : boxSolutions B 4 0 => v.val.1.val) h
      change B + 2 * i.val = B + 2 * j.val at hval
      apply Fin.ext
      omega
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  · have hmod : ∀ a b : ZMod 4, a^2 + b^2 ≠ 3 := by decide
    refine ⟨?_⟩
    intro ⟨⟨i, j⟩, h⟩
    exact hmod (boxPoint B i : ZMod 4) (boxPoint B j : ZMod 4) (by simpa [form] using h)

theorem result : type_of% @OMA.S_mo_153361.main := by
  refine ⟨binaryForm_irreducible, ?_, ?_, ?_, boxPoint_range, comparisonBound,
    ⟨by simp, arbitrarilyLargeRatio⟩, ?_⟩
  · intro x y
    simp [binaryForm, form]
  · unfold binaryForm
    apply MvPolynomial.IsHomogeneous.add <;> apply MvPolynomial.isHomogeneous_X_pow
  · intro p hp
    exact ⟨1, 0, by simpa [form, ← isUnit_iff_dvd_one] using hp.not_isUnit⟩
  · refine ⟨?_, fixedModulus⟩
    have hp : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact hp.squarefree

end OMA.S_mo_153361

theorem OMA.solution : type_of% @OMA.S_mo_153361.main := OMA.S_mo_153361.result
