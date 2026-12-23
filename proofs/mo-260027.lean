import OMAStatements.S_mo_260027

/-!
Rotate the three nonzero elements in each two-dimensional coordinate block.
Modulo 3, only the orthomorphisms fixed by all rotations contribute.
Each fixed orthomorphism chooses one of two nontrivial rotations on each active
coordinate of each support. All these permutations have sign +1.
-/

namespace MO260027

open Function Equiv

variable {k : ℕ} {s : ℤˣ}

private abbrev P := ZMod 2 × ZMod 2
private abbrev V (k : ℕ) := Fin k → P
private abbrev G (k : ℕ) := Multiplicative (Fin k → ZMod 3)

private def c (a : ZMod 3) : P :=
  if a = 0 then (1, 0) else if a = 1 then (0, 1) else (1, 1)
private def idx (x : P) : ZMod 3 :=
  if x = (1, 0) then 0 else if x = (0, 1) then 1 else 2

private theorem c_ne : ∀ a, c a ≠ 0 := by decide
private theorem idx_c : ∀ a, idx (c a) = a := by decide
private theorem c_idx : ∀ x : P, x ≠ 0 → c (idx x) = x := by decide

private def rot (a : ZMod 3) (x : P) : P :=
  if x = 0 then 0 else c (a + idx x)

private theorem rot_ne : ∀ a (x : P), rot a x ≠ 0 ↔ x ≠ 0 := by decide
private theorem rot_zero : ∀ x, rot 0 x = x := by decide
@[simp] private theorem rot_at_zero (a : ZMod 3) : rot a 0 = 0 := by simp [rot]
private theorem rot_add : ∀ a b x, rot (a + b) x = rot a (rot b x) := by decide
private theorem rot_sub : ∀ a x y, rot a (x - y) = rot a x - rot a y := by decide
private theorem rot_fixed : ∀ a x, rot a x = x ↔ a = 0 ∨ x = 0 := by decide
private theorem rot_diff : ∀ a x, a ≠ 0 → rot a x - x = rot (-a) x := by decide

private def act (g : G k) (x : V k) : V k :=
  fun i => rot (g.toAdd i) (x i)

private def rho (k : ℕ) : G k →* Equiv.Perm (V k) where
  toFun g :=
    { toFun := act g
      invFun := act g⁻¹
      left_inv := by
        intro x
        funext i
        change rot (-(g.toAdd i)) (rot (g.toAdd i) (x i)) = x i
        rw [← rot_add, neg_add_cancel, rot_zero]
      right_inv := by
        intro x
        funext i
        change rot (g.toAdd i) (rot (-(g.toAdd i)) (x i)) = x i
        rw [← rot_add, add_neg_cancel, rot_zero] }
  map_one' := by
    apply Equiv.ext
    intro x
    funext i
    exact rot_zero (x i)
  map_mul' g h := by
    apply Equiv.ext
    intro x
    funext i
    exact rot_add (g.toAdd i) (h.toAdd i) (x i)

private def Equivariant (f : V k → V k) :=
  ∀ g : G k, ∀ x, f (act g x) = act g (f x)

private def support (x : V k) : Finset (Fin k) := Finset.univ.filter (fun i => x i ≠ 0)

private theorem mem_support (x : V k) (i : Fin k) : i ∈ support x ↔ x i ≠ 0 := by
  simp [support]

private theorem support_act (g : G k) (x : V k) :
    support (act g x) = support x := by
  ext i
  simp only [mem_support, act, rot_ne]

private theorem support_equivariant {f : V k → V k} (hf : Equivariant f)
    (hinj : Injective f) (x : V k) : support (f x) = support x := by
  classical
  ext i
  simp only [mem_support]
  let g : G k := Multiplicative.ofAdd (fun j => if j = i then 1 else 0)
  have hg : ∀ y : V k, act g y = y ↔ y i = 0 := by
    intro y
    constructor
    · intro h
      have hi := congrFun h i
      change rot (if i = i then 1 else 0) (y i) = y i at hi
      simpa [rot_fixed] using hi
    · intro h
      funext j
      change rot (if j = i then 1 else 0) (y j) = y j
      by_cases hj : j = i
      · simp [hj, h]
      · simp [hj, rot_zero]
  have hh : act g (f x) = f x ↔ act g x = x := by rw [← hf]; exact hinj.eq_iff
  rw [hg, hg] at hh
  exact not_congr hh

private def rep (S : Finset (Fin k)) : V k := fun i => if i ∈ S then c 0 else 0

private theorem support_rep (S : Finset (Fin k)) : support (rep S) = S := by
  ext i
  by_cases hi : i ∈ S <;> simp [mem_support, rep, hi, c_ne]

private theorem realizes (x : V k) :
    act (Multiplicative.ofAdd (fun i => idx (x i))) (rep (support x)) = x := by
  funext i
  change rot (idx (x i)) (if i ∈ support x then c 0 else 0) = x i
  by_cases hx : x i = 0
  · simp [mem_support, hx]
  · simp [mem_support, hx, rot, c_ne, idx_c, c_idx]

private abbrev Labels (k : ℕ) :=
  ∀ S : Finset (Fin k), S → {a : ZMod 3 // a ≠ 0}

private def parameter (l : Labels k) (S : Finset (Fin k)) (i : Fin k) : ZMod 3 :=
  if h : i ∈ S then (l S ⟨i,h⟩).1 else 0

private def build (l : Labels k) (x : V k) : V k :=
  fun i => rot (parameter l (support x) i) (x i)

private theorem support_build (l : Labels k) (x : V k) : support (build l x) = support x := by
  ext i
  simp [mem_support, build, rot_ne]

private theorem build_equivariant (l : Labels k) : Equivariant (build l) := by
  intro g x
  funext i
  simp only [build, act, ← rot_add]
  rw [support_act, add_comm]

private def negLabels (l : Labels k) : Labels k :=
  fun S i => ⟨-(l S i).1, neg_ne_zero.mpr (l S i).2⟩

private theorem parameter_neg (l : Labels k) (S : Finset (Fin k)) (i : Fin k) :
    parameter (negLabels l) S i = -parameter l S i := by
  by_cases h : i ∈ S <;> simp [parameter, h, negLabels]

private theorem build_inv (l : Labels k) : LeftInverse (build (negLabels l)) (build l) := by
  intro x
  funext i
  change rot (parameter (negLabels l) (support (build l x)) i)
    (rot (parameter l (support x) i) (x i)) = x i
  rw [support_build, parameter_neg, ← rot_add, neg_add_cancel, rot_zero]

private theorem build_diff (l : Labels k) (x : V k) :
    build l x - x = build (negLabels l) x := by
  funext i
  change rot (parameter l (support x) i) (x i) - x i =
    rot (parameter (negLabels l) (support x) i) (x i)
  rw [parameter_neg]
  by_cases hi : i ∈ support x
  · apply rot_diff
    simpa [parameter, hi] using (l (support x) ⟨i,hi⟩).2
  · have hx : x i = 0 := not_not.mp (mt (mem_support x i).mpr hi)
    simp [hx]

private def perm (l : Labels k) : Equiv.Perm (V k) where
  toFun := build l
  invFun := build (negLabels l)
  left_inv := build_inv l
  right_inv := by
    have h : negLabels (negLabels l) = l := by
      funext S i
      apply Subtype.ext
      exact neg_neg _
    simpa only [Function.LeftInverse, Function.RightInverse, h] using build_inv (negLabels l)

private def Orth {A : Type*} [Sub A] (p : Equiv.Perm A) : Prop :=
  Injective (fun x => p x - x)

private theorem perm_orth (l : Labels k) : Orth (perm l) := by
  change Injective (fun x => build l x - x)
  simpa only [build_diff] using (build_inv (negLabels l)).injective

private theorem perm_cube (l : Labels k) : perm l ^ 3 = 1 := by
  apply Equiv.ext
  intro x
  funext i
  change build l (build l (build l x)) i = x i
  change rot (parameter l (support (build l (build l x))) i)
    (rot (parameter l (support (build l x)) i) (rot (parameter l (support x) i) (x i))) = x i
  rw [support_build, support_build, ← rot_add, ← rot_add]
  have h : ∀ a : ZMod 3, a + a + a = 0 := by decide
  rw [h, rot_zero]

private theorem perm_sign (l : Labels k) : Equiv.Perm.sign (perm l) = 1 := by
  have h := congrArg (Equiv.Perm.sign : Equiv.Perm (V k) →* ℤˣ) (perm_cube l)
  rw [map_pow, map_one] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign (perm l)) with h₁ | h₁
  · exact h₁
  · rw [h₁] at h
    have hn : (-1 : ℤˣ) ^ 3 ≠ 1 := by decide
    exact False.elim (hn h)


private theorem build_labels_injective (k : ℕ) : Injective (@perm k) := by
  intro l l' h
  funext S i
  have hi := congrArg (fun p : Equiv.Perm (V k) => p (rep S) i) h
  change rot (parameter l (support (rep S)) i) (rep S i) =
    rot (parameter l' (support (rep S)) i) (rep S i) at hi
  rw [support_rep] at hi
  simp only [parameter, i.property, dif_pos, rep, if_pos, rot, c_ne,
    if_false, idx_c, add_zero] at hi
  exact Subtype.ext (by simpa only [idx_c] using congrArg idx hi)

private theorem exists_labels {p : Equiv.Perm (V k)} (hp : Orth p)
    (he : Equivariant p) : ∃ l, perm l = p := by
  have hs := support_equivariant he p.injective
  have hd : Equivariant (fun x => p x - x) := by
    intro g x
    change p (act g x) - act g x = act g (p x - x)
    rw [he]
    funext i
    exact (rot_sub _ _ _).symm
  have hds := support_equivariant hd hp
  let l : Labels k := fun S i => ⟨idx (p (rep S) i), by
    have hrep : rep S i = c 0 := if_pos i.property
    have hne : p (rep S) i ≠ 0 :=
      (mem_support _ _).mp (by rw [hs, support_rep]; exact i.property)
    have hdiff : (p (rep S) - rep S) i ≠ 0 :=
      (mem_support _ _).mp (by rw [hds, support_rep]; exact i.property)
    intro hzero
    apply hdiff
    change p (rep S) i - rep S i = 0
    rw [hrep, ← hzero, c_idx _ hne, sub_self]⟩
  have hb (S : Finset (Fin k)) : build l (rep S) = p (rep S) := by
    funext i
    change rot (parameter l (support (rep S)) i) (rep S i) = p (rep S) i
    rw [support_rep]
    by_cases hi : i ∈ S
    · have hn : p (rep S) i ≠ 0 :=
        (mem_support _ _).mp (by rw [hs, support_rep]; exact hi)
      simp [parameter, l, rep, hi, rot, c_ne, idx_c, c_idx _ hn]
    · have hz : p (rep S) i = 0 := by
        by_contra hn
        exact hi (by simpa only [hs, support_rep] using (mem_support _ _).2 hn)
      simp [rep, hi, hz]
  refine ⟨l, Equiv.ext fun x => ?_⟩
  change build l x = p x
  calc
    build l x = build l (act (Multiplicative.ofAdd (fun i => idx (x i))) (rep (support x))) :=
      congrArg (build l) (realizes x).symm
    _ = p (act (Multiplicative.ofAdd (fun i => idx (x i))) (rep (support x))) := by
      rw [build_equivariant, he, hb]
    _ = p x := congrArg p (realizes x)

private abbrev Candidates (k : ℕ) (s : ℤˣ) :=
  {p : Equiv.Perm (V k) // Orth p ∧ Equiv.Perm.sign p = s}

private def conj (g : G k) (p : Equiv.Perm (V k)) : Equiv.Perm (V k) :=
  (rho k g).permCongr p

private theorem conj_apply (g : G k) (p : Equiv.Perm (V k)) (x : V k) :
    conj g p x = act g (p (act g⁻¹ x)) := rfl

private theorem conj_orth (g : G k) (p : Equiv.Perm (V k)) (hp : Orth p) :
    Orth (conj g p) := by
  have hc (x : V k) : conj g p x - x = act g (p (act g⁻¹ x) - act g⁻¹ x) := by
    rw [conj_apply]
    funext i
    have hx := congrFun ((rho k g).apply_symm_apply x) i
    change rot (g.toAdd i) (act g⁻¹ x i) = x i at hx
    change rot _ _ - x i = rot _ (_ - _)
    rw [rot_sub, hx]
  change Injective (fun x => conj g p x - x)
  simp only [hc]
  exact (rho k g).injective.comp (hp.comp (rho k g).symm.injective)

private instance (k : ℕ) (s : ℤˣ) : MulAction (G k) (Candidates k s) where
  smul g p := ⟨conj g p.1, conj_orth g p.1 p.2.1,
    (Equiv.Perm.sign_permCongr _ _).trans p.2.2⟩
  one_smul p := by
    apply Subtype.ext
    change conj 1 p.1 = p.1
    simp [conj]
  mul_smul g h p := by
    apply Subtype.ext
    change conj (g * h) p.1 = conj g (conj h p.1)
    apply Equiv.ext
    intro x
    have hmul (a b : G k) (y : V k) : act (a * b) y = act a (act b y) := by
      funext i
      exact rot_add _ _ _
    simp only [conj_apply, mul_inv_rev, hmul]

private theorem fixed_iff (p : Candidates k s) :
    p ∈ MulAction.fixedPoints (G k) (Candidates k s) ↔ Equivariant p.1 := by
  constructor
  · intro h g x
    have hh : conj g p.1 = p.1 := congrArg Subtype.val (h g)
    have ha := congrArg (fun q : Equiv.Perm (V k) => q (act g x)) hh
    rw [conj_apply] at ha
    have hx : act g⁻¹ (act g x) = x := (rho k g).symm_apply_apply x
    simpa only [hx] using ha.symm
  · intro h g
    apply Subtype.ext
    change conj g p.1 = p.1
    apply Equiv.ext
    intro x
    rw [conj_apply, ← h]
    exact congrArg p.1 ((rho k g).apply_symm_apply x)

private noncomputable def posFixed (k : ℕ) :
    Labels k ≃ MulAction.fixedPoints (G k) (Candidates k 1) :=
  Equiv.ofBijective
    (fun l => ⟨⟨perm l, perm_orth l, perm_sign l⟩, (fixed_iff _).mpr (build_equivariant l)⟩)
    ⟨fun _ _ h => build_labels_injective k (congrArg (fun x => x.1.1) h),
      fun p => by
        obtain ⟨l, hl⟩ := exists_labels p.1.2.1 ((fixed_iff _).mp p.2)
        exact ⟨l, Subtype.ext (Subtype.ext hl)⟩⟩

private theorem negFixed (k : ℕ) :
    IsEmpty (MulAction.fixedPoints (G k) (Candidates k (-1))) := by
  constructor
  intro p
  obtain ⟨l, hl⟩ := exists_labels p.1.2.1 ((fixed_iff _).mp p.2)
  have hh := p.1.2.2
  rw [← hl, perm_sign] at hh
  exact (by decide : (1 : ℤˣ) ≠ -1) hh

private theorem group_card (k : ℕ) : IsPGroup 3 (G k) := by
  apply IsPGroup.of_card (n := k)
  change Nat.card (Fin k → ZMod 3) = 3 ^ k
  rw [Nat.card_eq_fintype_card, Fintype.card_pi_const, ZMod.card]

private theorem labels_nonzero (k : ℕ) : (Nat.card (Labels k) : ZMod 3) ≠ 0 := by
  classical
  have hc : Fintype.card {a : ZMod 3 // a ≠ 0} = 2 := by decide
  rw [Nat.card_eq_fintype_card, Fintype.card_pi, Nat.cast_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro S _
  rw [Fintype.card_pi]
  simp only [hc, Finset.prod_const, Nat.cast_pow]
  exact pow_ne_zero _ (by decide)

private theorem count_pos (k : ℕ) : (Nat.card (Candidates k 1) : ZMod 3) ≠ 0 := by
  have h := (group_card k).card_modEq_card_fixedPoints (Candidates k 1)
  rw [← Nat.card_congr (posFixed k)] at h
  have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  rw [hh]
  exact labels_nonzero k

private theorem count_neg (k : ℕ) : (Nat.card (Candidates k (-1)) : ZMod 3) = 0 := by
  have h := (group_card k).card_modEq_card_fixedPoints (Candidates k (-1))
  have := negFixed k
  have hzero : Nat.card (MulAction.fixedPoints (G k) (Candidates k (-1))) = 0 := by simp
  rw [hzero] at h
  simpa using (ZMod.natCast_eq_natCast_iff _ _ 3).mpr h

private noncomputable def pairEquiv (k : ℕ) : (Fin (k * 2) → ZMod 2) ≃ V k :=
  ((Equiv.piCongrLeft' (fun _ => ZMod 2) finProdFinEquiv.symm).trans
    (Equiv.curry _ _ _)).trans (Equiv.piCongrRight (fun _ => finTwoArrowEquiv _))

private theorem pairEquiv_sub (k : ℕ) (x y : Fin (k * 2) → ZMod 2) :
    pairEquiv k (x - y) = pairEquiv k x - pairEquiv k y := rfl

open OMA.S_mo_260027

private theorem pairEquiv_orth (k : ℕ) (p : Equiv.Perm (Fin (k * 2) → ZMod 2)) :
    IsOrthomorphism p ↔ Orth ((pairEquiv k).permCongr p) := by
  let e := pairEquiv k
  have h (x : V k) : (e.permCongr p) x - x = e (p (e.symm x) - e.symm x) := by
    rw [pairEquiv_sub]
    exact congrArg (fun y => e (p (e.symm x)) - y) (e.apply_symm_apply x).symm
  change Injective (fun x => p x - x) ↔ Injective (fun x => (e.permCongr p) x - x)
  simp only [h]
  exact ⟨fun hp => e.injective.comp (hp.comp e.symm.injective),
    fun hp x y hxy => e.injective (hp (by simpa using congrArg e hxy))⟩

private theorem signed_pair (k : ℕ) :
    signedCount (k * 2) =
      (Nat.card (Candidates k 1) : ℤ) - (Nat.card (Candidates k (-1)) : ℤ) := by
  classical
  have hc (s : ℤˣ) :
      (Nat.card (Candidates k s) : ℤ) =
        ∑ p : Equiv.Perm (V k), if Orth p ∧ Equiv.Perm.sign p = s then (1 : ℤ) else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_filter]
    simp
  rw [hc, hc, ← Finset.sum_sub_distrib, signedCount, Finset.sum_filter]
  apply Fintype.sum_equiv (pairEquiv k).permCongr
  intro p
  simp only [← pairEquiv_orth k p, Equiv.Perm.sign_permCongr]
  by_cases hp : IsOrthomorphism p
  · rcases Int.units_eq_one_or (Equiv.Perm.sign p) with hs | hs
    · simp [hp, hs]
    · simp [hp, hs]
  · simp [hp]

private theorem signed_even_ne (k : ℕ) : signedCount (k * 2) ≠ 0 := by
  intro h
  have hz := congrArg (Int.castRingHom (ZMod 3)) h
  rw [signed_pair] at hz
  exact count_pos k (by simpa [count_neg] using hz)

end MO260027

theorem OMA.solution : type_of% @OMA.S_mo_260027.main := by
  apply Set.Infinite.mono (s := Set.range (fun k : ℕ => k * 2))
  · rintro _ ⟨k, rfl⟩
    exact MO260027.signed_even_ne k
  · exact Set.infinite_range_of_injective (fun _ _ h => by omega)

