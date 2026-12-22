import OMAReductions.R_oeis_a034383_R1
import Mathlib

/-!
For vector spaces `V` and `W` over the field of two elements, a strictly upper triangular
array of vectors in `W` defines a bilinear cocycle on `V`. The corresponding
group on `V × W` records each entry in a commutation relation. Within an
isomorphism class, the images of the coordinate generators in any fixed
representative therefore determine the array.
-/

namespace A034383

private abbrev Vec (n : ℕ) := Fin n → ZMod 2
private abbrev Upper (a : ℕ) := {p : Fin a × Fin a // p.1 < p.2}
private abbrev Table (a b : ℕ) := Upper a → Vec b

private structure Carrier (a b : ℕ) where
  fst : Vec a
  snd : Vec b

private lemma Carrier.ext {a b : ℕ} {x y : Carrier a b}
    (hv : x.fst = y.fst) (hw : x.snd = y.snd) : x = y := by
  cases x
  cases y
  simp_all

private def coordinates (a b : ℕ) : Carrier a b ≃ Vec a × Vec b where
  toFun x := (x.fst, x.snd)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def cocycle {a b : ℕ} (t : Table a b) (x y : Vec a) : Vec b :=
  fun k => ∑ p : Upper a, (x p.1.1 * y p.1.2) * t p k

private lemma cocycle_add_left {a b : ℕ} (t : Table a b) (x y z : Vec a) :
    cocycle t (x + y) z = cocycle t x z + cocycle t y z := by
  funext k
  simp [cocycle, add_mul, Finset.sum_add_distrib]

private lemma cocycle_add_right {a b : ℕ} (t : Table a b) (x y z : Vec a) :
    cocycle t x (y + z) = cocycle t x y + cocycle t x z := by
  funext k
  simp [cocycle, mul_add, add_mul, Finset.sum_add_distrib]

private lemma cocycle_zero_left {a b : ℕ} (t : Table a b) (x : Vec a) :
    cocycle t 0 x = 0 := by
  funext k
  simp [cocycle]

private abbrev twistedGroup {a b : ℕ} (t : Table a b) : Group (Carrier a b) := by
  letI : Mul (Carrier a b) := ⟨fun x y =>
    ⟨x.fst + y.fst, x.snd + y.snd + cocycle t x.fst y.fst⟩⟩
  letI : One (Carrier a b) := ⟨⟨0, 0⟩⟩
  letI : Inv (Carrier a b) := ⟨fun x =>
    ⟨-x.fst, -x.snd - cocycle t (-x.fst) x.fst⟩⟩
  apply Group.ofLeftAxioms
  · intro x y z
    refine Carrier.ext (add_assoc _ _ _) ?_
    change x.snd + y.snd + cocycle t x.fst y.fst + z.snd + cocycle t (x.fst + y.fst) z.fst =
      x.snd + (y.snd + z.snd + cocycle t y.fst z.fst) + cocycle t x.fst (y.fst + z.fst)
    rw [cocycle_add_left, cocycle_add_right]
    abel
  · intro x
    change Carrier.mk (0 + x.fst) (0 + x.snd + cocycle t 0 x.fst) = x
    simp [cocycle_zero_left]
  · intro x
    change Carrier.mk (-x.fst + x.fst)
      (-x.snd - cocycle t (-x.fst) x.fst + x.snd + cocycle t (-x.fst) x.fst) =
      Carrier.mk 0 0
    refine Carrier.ext (neg_add_cancel _) ?_
    change -x.snd - cocycle t (-x.fst) x.fst + x.snd + cocycle t (-x.fst) x.fst = 0
    abel

private def basis {a : ℕ} (i : Fin a) : Vec a := Pi.single i 1

private lemma cocycle_basis {a b : ℕ} (t : Table a b) (i j : Fin a) :
    cocycle t (basis i) (basis j) = if h : i < j then t ⟨(i, j), h⟩ else 0 := by
  funext k
  change (∑ p : Upper a, (basis i p.1.1 * basis j p.1.2) * t p k) = _
  have vanishes (p : Upper a) (hp : p.1 ≠ (i, j)) :
      (basis i p.1.1 * basis j p.1.2) * t p k = 0 := by
    by_cases hi : p.1.1 = i
    · have hj : p.1.2 ≠ j := fun hj => hp (Prod.ext hi hj)
      simp [basis, Pi.single_apply, hj]
    · simp [basis, Pi.single_apply, hi]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨(i, j), h⟩ : Upper a)]
    · simp [basis]
    · intro p _ hp
      exact vanishes p (fun he => hp (Subtype.ext he))
    · simp
  · change (∑ p : Upper a, (basis i p.1.1 * basis j p.1.2) * t p k) = 0
    apply Finset.sum_eq_zero
    intro p _
    apply vanishes
    intro he
    have hp := p.2
    rw [he] at hp
    exact h hp

/-- The commutator of two ordered coordinate generators gives the corresponding table entry. -/
private lemma basis_relation {a b : ℕ} (t : Table a b) (p : Upper a) :
    letI := twistedGroup t
    (⟨basis p.1.1, 0⟩ : Carrier a b) * ⟨basis p.1.2, 0⟩ =
      ⟨0, t p⟩ * (⟨basis p.1.2, 0⟩ * ⟨basis p.1.1, 0⟩) := by
  obtain ⟨⟨i, j⟩, hij⟩ := p
  let v : Vec b := t ⟨(i, j), hij⟩
  change Carrier.mk (basis i + basis j) (0 + 0 + cocycle t (basis i) (basis j)) =
    Carrier.mk (0 + (basis j + basis i)) (v + (0 + 0 + cocycle t (basis j) (basis i)) +
      cocycle t 0 (basis j + basis i))
  simp [cocycle_basis, hij, not_lt_of_ge hij.le, cocycle_zero_left, add_comm, v]

private def centralMap {a b : ℕ} {G : Type*} [Group G] {t : Table a b}
    (f : letI := twistedGroup t; Carrier a b ≃* G) : Vec b →+ Additive G := by
  letI := twistedGroup t
  refine
    { toFun := fun w => Additive.ofMul (f ⟨0, w⟩)
      map_zero' := ?_
      map_add' := ?_ }
  · change f 1 = 1
    exact map_one f
  · intro w z
    change f ⟨0, w + z⟩ = f ⟨0, w⟩ * f ⟨0, z⟩
    rw [← map_mul f]
    congr 1
    change Carrier.mk 0 (w + z) = Carrier.mk (0 + 0) (w + z + cocycle t 0 0)
    simp [cocycle_zero_left]

private lemma map_basis_relation {a b : ℕ} {G : Type*} [Group G] {t : Table a b}
    (f : letI := twistedGroup t; Carrier a b ≃* G) (p : Upper a) :
    f ⟨basis p.1.1, 0⟩ * f ⟨basis p.1.2, 0⟩ =
      f ⟨0, t p⟩ * (f ⟨basis p.1.2, 0⟩ * f ⟨basis p.1.1, 0⟩) := by
  let _ := twistedGroup t
  simpa only [map_mul] using congrArg (fun x => f x) (basis_relation t p)

private lemma table_eq_of_agree {a b : ℕ} {G : Type*} [Group G] {t u : Table a b}
    (f : letI := twistedGroup t; Carrier a b ≃* G)
    (g : letI := twistedGroup u; Carrier a b ≃* G)
    (hv : ∀ i, f ⟨basis i, 0⟩ = g ⟨basis i, 0⟩)
    (hw : ∀ j, f ⟨0, basis j⟩ = g ⟨0, basis j⟩) : t = u := by
  -- The images of the central coordinate generators determine the image of every central vector.
  have hc : centralMap (t := t) f = centralMap (t := u) g := by
    apply AddMonoidHom.pi_ext
    intro j z
    change ZMod 2 at z
    have hz : z = 0 ∨ z = 1 := by
      fin_cases z
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hz with rfl | rfl
    · simp
    · exact congrArg Additive.ofMul (hw j)
  funext p
  have hf := map_basis_relation (t := t) f p
  have hg := map_basis_relation (t := u) g p
  simp only [hv] at hf
  have htu : f ⟨0, t p⟩ = g ⟨0, u p⟩ := mul_right_cancel (hf.symm.trans hg)
  have heq : f ⟨0, u p⟩ = g ⟨0, u p⟩ := DFunLike.congr_fun hc (u p)
  let _ := twistedGroup t
  exact congrArg Carrier.snd (f.injective (htu.trans heq.symm))

private def Isomorphic {α : Type*} (A B : Group α) : Prop :=
  ∃ e : Equiv.Perm α, ∀ x y, e (A.mul x y) = B.mul (e x) (e y)

private def groupSetoid (α : Type*) : Setoid (Group α) where
  r := Isomorphic
  iseqv := by
    refine ⟨fun A => ⟨Equiv.refl _, fun _ _ => rfl⟩, ?_, ?_⟩
    · rintro A B ⟨e, he⟩
      refine ⟨e.symm, fun x y => e.injective ?_⟩
      rw [he]
      simp
    · rintro A B C ⟨e, he⟩ ⟨f, hf⟩
      refine ⟨e.trans f, fun x y => ?_⟩
      change f (e (A.mul x y)) = C.mul (f (e x)) (f (e y))
      rw [he, hf]

/-- A table is determined by its class and the images of its coordinate generators in a
fixed representative of that class. -/
private lemma parameter_count {a b : ℕ} {α : Type*} [Finite α]
    (label : Carrier a b ≃ α) :
    Nat.card (Table a b) ≤ Nat.card (Quot (@Isomorphic α)) * Nat.card α ^ (a + b) := by
  let _ : Finite (Group α) := Finite.of_injective (fun A : Group α => A.mul)
    (fun _ _ h => Group.ext h)
  let S := groupSetoid α
  let C := Quotient S
  change Nat.card (Table a b) ≤ Nat.card C * Nat.card α ^ (a + b)
  let law (t : Table a b) : Group α := @Equiv.group _ _ label.symm (twistedGroup t)
  let cls (t : Table a b) : C := Quotient.mk S (law t)
  have iso (t : Table a b) : Isomorphic (law t) (cls t).out :=
    Quotient.exact (Quotient.out_eq (cls t)).symm
  let chart (t : Table a b) : Carrier a b ≃ α := label.trans (iso t).choose
  have chart_mul (t : Table a b) (x y : Carrier a b) :
      chart t ((twistedGroup t).mul x y) = (cls t).out.mul (chart t x) (chart t y) := by
    have h := (iso t).choose_spec (label x) (label y)
    change (iso t).choose
      (label ((twistedGroup t).mul (label.symm (label x)) (label.symm (label y)))) = _ at h
    simpa [chart] using h
  let encode (t : Table a b) : C × (Fin a ⊕ Fin b → α) :=
    (cls t, Sum.elim (fun i => chart t ⟨basis i, 0⟩) (fun j => chart t ⟨0, basis j⟩))
  have inj : Function.Injective encode := by
    intro t u h
    have hclass : cls t = cls u := congrArg Prod.fst h
    let _ : Group α := (cls t).out
    let f : letI := twistedGroup t; Carrier a b ≃* α := by
      let _ := twistedGroup t
      exact MulEquiv.mk' (chart t) (chart_mul t)
    let g : letI := twistedGroup u; Carrier a b ≃* α := by
      let _ := twistedGroup u
      apply MulEquiv.mk' (chart u)
      intro x y
      change chart u ((twistedGroup u).mul x y) = (cls t).out.mul (chart u x) (chart u y)
      rw [hclass]
      exact chart_mul u x y
    apply table_eq_of_agree (t := t) (u := u) f g
    · intro i
      exact congrFun (congrArg Prod.snd h) (Sum.inl i)
    · intro j
      exact congrFun (congrArg Prod.snd h) (Sum.inr j)
  have h := Nat.card_le_card_of_injective encode inj
  simpa only [Nat.card_prod, Nat.card_fun, Nat.card_sum, Nat.card_fin] using h

private lemma card_vec (n : ℕ) : Nat.card (Vec n) = 2 ^ n := by
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card]

private lemma card_upper (a : ℕ) : Nat.card (Upper a) = a.choose 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simpa only [Fintype.card_fin] using (Fintype.card_product_filter_lt (α := Fin a))

private lemma count_lower (a b : ℕ) :
    2 ^ (a.choose 2 * b) ≤
      Nat.card (Quot (@Isomorphic (Fin (2 ^ (a + b))))) * 2 ^ ((a + b) ^ 2) := by
  have hc : Nat.card (Carrier a b) = 2 ^ (a + b) := by
    rw [Nat.card_congr (coordinates a b), Nat.card_prod, card_vec, card_vec, pow_add]
  let _ : Finite (Carrier a b) := Finite.of_injective _ (coordinates a b).injective
  have h := parameter_count (Finite.equivFinOfCardEq hc)
  have ht : Nat.card (Table a b) = 2 ^ (a.choose 2 * b) := by
    rw [Nat.card_fun, card_upper, card_vec, ← pow_mul, Nat.mul_comm b]
  rw [ht, Nat.card_fin, ← pow_mul, ← pow_two] at h
  exact h

private lemma exponent_margin (m : ℕ) (hm : 100 ≤ m) :
    (3 * m + 2) ^ 3 + 16 * (3 * m + 2) ^ 2 ≤ 16 * ((2 * m).choose 2 * m) := by
  have hsub : 2 * m - 1 + 1 = 2 * m := by omega
  have hchoose : (2 * m).choose 2 = m * (2 * m - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.div_eq_of_eq_mul_right (by decide) (Nat.mul_assoc ..)
  have htable : (2 * m).choose 2 * m + m ^ 2 = 2 * m ^ 3 := calc
    _ = m * m * (2 * m - 1 + 1) := by rw [hchoose]; ring
    _ = _ := by rw [hsub]; ring
  have hpoly : (3 * m + 2) ^ 3 + 16 * (3 * m + 2) ^ 2 + 16 * m ^ 2 ≤ 32 * m ^ 3 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    ring_nf
    omega
  omega

end A034383

open A034383 in
theorem OMA.solution : OMA.R_oeis_a034383_R1.H1 := by
  unfold OMA.R_oeis_a034383_R1.H1
  refine ⟨300, fun r hr => ?_⟩
  let m := r / 3
  let a := 2 * m
  let b := m + r % 3
  have hm : 100 ≤ m := by dsimp [m]; omega
  have hr' : r ≤ 3 * m + 2 := by dsimp [m]; omega
  have hab : a + b = r := by dsimp [a, b, m]; omega
  have hbudget : r ^ 3 + 16 * r ^ 2 ≤ 16 * (a.choose 2 * b) := calc
    _ ≤ (3 * m + 2) ^ 3 + 16 * (3 * m + 2) ^ 2 :=
      Nat.add_le_add (Nat.pow_le_pow_left hr' _) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr' _))
    _ ≤ 16 * ((2 * m).choose 2 * m) := exponent_margin m hm
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  let g := Nat.card (Quot (@Isomorphic (Fin (2 ^ r))))
  change 2 ^ (r ^ 3) ≤ g ^ 16
  have hc := count_lower a b
  rw [hab] at hc
  change 2 ^ (a.choose 2 * b) ≤ g * 2 ^ (r ^ 2) at hc
  apply Nat.le_of_mul_le_mul_right (c := 2 ^ (r ^ 2 * 16)) _ (Nat.two_pow_pos _)
  calc
    2 ^ (r ^ 3) * 2 ^ (r ^ 2 * 16) = 2 ^ (r ^ 3 + 16 * r ^ 2) := by
      rw [← pow_add, Nat.mul_comm (r ^ 2) 16]
    _ ≤ 2 ^ ((a.choose 2 * b) * 16) :=
      Nat.pow_le_pow_right (by decide) (by rwa [Nat.mul_comm (a.choose 2 * b) 16])
    _ ≤ (g * 2 ^ (r ^ 2)) ^ 16 := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left hc _
    _ = g ^ 16 * 2 ^ (r ^ 2 * 16) := by rw [mul_pow, ← pow_mul]
