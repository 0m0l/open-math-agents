import OMAStatements.S_mo_203888
import Mathlib

-- Problem: mo-203888
-- Upstream: https://mathoverflow.net/questions/203888
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace P203888
open OMA.S_mo_203888

instance instCR (R : CharZeroCommRing) : CommRing R.Carrier where
  add := R.add
  zero := R.zero
  neg := R.neg
  mul := R.mul
  one := R.one
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero a := (R.add_comm _ _).trans (R.zero_add a)
  add_comm := R.add_comm
  neg_add_cancel := R.add_left_neg
  mul_assoc := R.mul_assoc
  mul_comm := R.mul_comm
  one_mul := R.one_mul
  mul_one a := (R.mul_comm _ _).trans (R.one_mul a)
  left_distrib := R.left_distrib
  right_distrib a b c := by
    change R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c)
    rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]
  zero_mul a := by
    change R.mul R.zero a = R.zero
    have h0 : R.add (R.mul R.zero a) (R.mul R.zero a) = R.mul R.zero a := by
      rw [R.mul_comm R.zero a, ← R.left_distrib, R.zero_add]
    have h1 := congrArg (R.add (R.neg (R.mul R.zero a))) h0
    rw [← R.add_assoc, R.add_left_neg, R.zero_add] at h1
    exact h1
  mul_zero a := by
    change R.mul a R.zero = R.zero
    have h0 : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
      rw [← R.left_distrib, R.zero_add]
    have h1 := congrArg (R.add (R.neg (R.mul a R.zero))) h0
    rw [← R.add_assoc, R.add_left_neg, R.zero_add] at h1
    exact h1
  nsmul := @nsmulRec _ ⟨R.zero⟩ ⟨R.add⟩
  zsmul := @zsmulRec _ ⟨R.zero⟩ ⟨R.add⟩ ⟨R.neg⟩ (@nsmulRec _ ⟨R.zero⟩ ⟨R.add⟩)

instance instM {R : CharZeroCommRing} (W : RModule R) : AddCommGroup W.Carrier where
  add := W.add
  zero := W.zero
  neg := W.neg
  add_assoc := W.add_assoc
  zero_add := W.zero_add
  add_zero a := (W.add_comm _ _).trans (W.zero_add a)
  add_comm := W.add_comm
  neg_add_cancel := W.add_left_neg
  nsmul := @nsmulRec _ ⟨W.zero⟩ ⟨W.add⟩
  zsmul := @zsmulRec _ ⟨W.zero⟩ ⟨W.add⟩ ⟨W.neg⟩ (@nsmulRec _ ⟨W.zero⟩ ⟨W.add⟩)

theorem c_add (R : CharZeroCommRing) (a b : R.Carrier) : R.add a b = a + b := rfl
theorem c_mul (R : CharZeroCommRing) (a b : R.Carrier) : R.mul a b = a * b := rfl
theorem c_neg (R : CharZeroCommRing) (a : R.Carrier) : R.neg a = -a := rfl
theorem c_zero (R : CharZeroCommRing) : R.zero = 0 := rfl
theorem c_one (R : CharZeroCommRing) : R.one = 1 := rfl

theorem c_nat (R : CharZeroCommRing) (n : ℕ) : R.ofNat n = (n : R.Carrier) := by
  induction n with
  | zero => rw [R.ofNat_zero, c_zero, Nat.cast_zero]
  | succ n ih => rw [R.ofNat_succ, ih, c_add, c_one, Nat.cast_succ]

theorem nat_ne (R : CharZeroCommRing) (n : ℕ) : ((n + 1 : ℕ) : R.Carrier) ≠ 0 := by
  rw [← c_nat]; exact R.char_zero n

theorem one_ne (R : CharZeroCommRing) : (1 : R.Carrier) ≠ 0 := by
  have := nat_ne R 0
  simpa using this

theorem tz (R : CharZeroCommRing) (x : R.Carrier) (h : x = -x) : x = 0 := by
  have h2 : ((1 + 1 : ℕ) : R.Carrier) * R.inv ((1 + 1 : ℕ) : R.Carrier) = 1 :=
    R.mul_inv_cancel _ (nat_ne R 1)
  have h3 : ((1 + 1 : ℕ) : R.Carrier) * x = 0 := by
    push_cast
    linear_combination h
  calc x = (((1 + 1 : ℕ) : R.Carrier) * R.inv ((1 + 1 : ℕ) : R.Carrier)) * x := by rw [h2, one_mul]
    _ = R.inv ((1 + 1 : ℕ) : R.Carrier) * (((1 + 1 : ℕ) : R.Carrier) * x) := by ring
    _ = 0 := by rw [h3, mul_zero]

theorem finSum_eq (R : CharZeroCommRing) {n : ℕ} (f : Fin n → R.Carrier) :
    finSum R f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum, c_zero]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, finSum, ih]
    rfl

/-- evaluation of formal expressions -/
def ev {R : CharZeroCommRing} {C : SmallCat} {ω : SuperFiberFunctor R C} (W : RModule R)
    (α : SuperDinat R C ω W) : CoendExpr R C ω → W.Carrier
  | .zero => W.zero
  | .gen g => α.comp g.obj g.row g.col
  | .add x y => W.add (ev W α x) (ev W α y)
  | .neg x => W.neg (ev W α x)
  | .smul r x => W.smul r (ev W α x)

theorem ev_fin {R : CharZeroCommRing} {C : SmallCat} {ω : SuperFiberFunctor R C} (W : RModule R)
    (α : SuperDinat R C ω W) {n : ℕ} (f : Fin n → CoendExpr R C ω) :
    ev W α (finSumExpr R C ω f) = finSumMod R W (fun i => ev W α (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumExpr, finSumMod, ev, ih]

theorem ev_super {R : CharZeroCommRing} {C : SmallCat} {ω : SuperFiberFunctor R C} (W : RModule R)
    (α : SuperDinat R C ω W) (d : SuperDim) (f : SuperIdx d → CoendExpr R C ω) :
    ev W α (superSumExpr R C ω d f) = superSumMod R W d (fun i => ev W α (f i)) := by
  simp only [superSumExpr, superSumMod, ev, ev_fin]

theorem ev_rel {R : CharZeroCommRing} {C : SmallCat} {ω : SuperFiberFunctor R C} (W : RModule R)
    (α : SuperDinat R C ω W) {x y : CoendExpr R C ω} (h : CoendRel R C ω x y) :
    ev W α x = ev W α y := by
  induction h with
  | refl x => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ h1 h2 => exact h1.trans h2
  | add_congr _ _ h1 h2 => simp only [ev, h1, h2]
  | neg_congr _ h1 => simp only [ev, h1]
  | smul_congr r _ h1 => simp only [ev, h1]
  | add_assoc x y z => exact W.add_assoc _ _ _
  | add_comm x y => exact W.add_comm _ _
  | zero_add x => exact W.zero_add _
  | add_left_neg x => exact W.add_left_neg _
  | smul_add r x y => exact W.smul_add _ _ _
  | add_smul r s x => exact W.add_smul _ _ _
  | smul_smul r s x => exact W.smul_smul _ _ _
  | one_smul x => exact W.one_smul _
  | dinat f i j =>
    rw [ev_super, ev_super]
    exact α.dinat f i j

theorem lift_ex (R : CharZeroCommRing) (C : SmallCat) (ω : SuperFiberFunctor R C) (W : RModule R)
    (α : SuperDinat R C ω W) :
    ∃ Φ : RLinearMap R (SuperCoend R C ω) W,
      (∀ (X : C.Obj) (i j : SuperIdx (ω.obj X)),
        Φ.toFun (SuperCoend.ofGen X i j) = α.comp X i j) ∧
      (∀ Ψ : RLinearMap R (SuperCoend R C ω) W,
        (∀ (X : C.Obj) (i j : SuperIdx (ω.obj X)),
          Ψ.toFun (SuperCoend.ofGen X i j) = α.comp X i j) →
        ∀ x : (SuperCoend R C ω).Carrier, Ψ.toFun x = Φ.toFun x) := by
  refine ⟨⟨fun q => Quot.lift (ev W α) (fun _ _ h => ev_rel W α h) q, ?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨x⟩ ⟨y⟩; rfl
  · rintro r ⟨x⟩; rfl
  · intro X i j; rfl
  · rintro Ψ hΨ ⟨x⟩
    change Ψ.toFun (Quot.mk _ x) = ev W α x
    have h0 : Ψ.toFun (Quot.mk _ .zero) = W.zero := by
      have h := Ψ.map_add (Quot.mk _ .zero) (Quot.mk _ .zero)
      have h' : (SuperCoend R C ω).add (Quot.mk _ .zero) (Quot.mk _ .zero) = Quot.mk _ .zero :=
        (SuperCoend R C ω).zero_add _
      rw [h'] at h
      exact left_eq_add.mp h
    induction x with
    | zero => exact h0
    | gen g => exact hΨ g.obj g.row g.col
    | add x y hx hy =>
      have h := Ψ.map_add (Quot.mk _ x) (Quot.mk _ y)
      rw [hx, hy] at h
      exact h
    | smul r x hx =>
      have h := Ψ.map_smul r (Quot.mk _ x)
      rw [hx] at h
      exact h
    | neg x hx =>
      have h := Ψ.map_add (Quot.mk _ (.neg x)) (Quot.mk _ x)
      have h' : (SuperCoend R C ω).add (Quot.mk _ (.neg x)) (Quot.mk _ x) = Quot.mk _ .zero :=
        (SuperCoend R C ω).add_left_neg (Quot.mk _ x)
      rw [h', h0, hx] at h
      exact eq_neg_of_add_eq_zero_left h.symm

/-- the ring as a module over itself -/
def selfMod (R : CharZeroCommRing) : RModule R :=
  { Carrier := R.Carrier, zero := R.zero, add := R.add, neg := R.neg, smul := R.mul,
    add_assoc := R.add_assoc, add_comm := R.add_comm, zero_add := R.zero_add,
    add_left_neg := R.add_left_neg, smul_add := R.left_distrib,
    add_smul := fun r s x => by rw [R.mul_comm, R.left_distrib, R.mul_comm x r, R.mul_comm x s],
    smul_smul := fun r s x => (R.mul_assoc r s x).symm, one_smul := R.one_mul }

theorem self_fin (R : CharZeroCommRing) {n : ℕ} (f : Fin n → R.Carrier) :
    finSumMod R (selfMod R) f = finSum R f := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun t => R.add t _) (ih _)

theorem self_super (R : CharZeroCommRing) (d : SuperDim) (f : SuperIdx d → R.Carrier) :
    superSumMod R (selfMod R) d f = superSum R d f :=
  congrArg₂ R.add (self_fin R _) (self_fin R _)

theorem sum_delta_r (R : CharZeroCommRing) (d : SuperDim) (f : SuperIdx d → R.Carrier)
    (i : SuperIdx d) : superSum R d (fun k => R.mul (f k) (SuperIdx.delta R i k)) = f i := by
  unfold superSum
  rw [finSum_eq, finSum_eq]
  rcases i with i | i <;>
    simp [SuperIdx.delta, SuperIdx.beq, c_add, c_mul, c_zero, c_one]

theorem sum_delta_l (R : CharZeroCommRing) (d : SuperDim) (f : SuperIdx d → R.Carrier)
    (i : SuperIdx d) : superSum R d (fun k => R.mul (f k) (SuperIdx.delta R k i)) = f i := by
  unfold superSum
  rw [finSum_eq, finSum_eq]
  rcases i with i | i <;>
    simp [SuperIdx.delta, SuperIdx.beq, c_add, c_mul, c_zero, c_one]

theorem counit_ex (R : CharZeroCommRing) (C : SmallCat) (ω : SuperFiberFunctor R C) :
    ∃ ε : RLinearMap R (SuperCoend R C ω) (selfMod R),
      ∀ (X : C.Obj) (i j : SuperIdx (ω.obj X)),
        ε.toFun (SuperCoend.ofGen X i j) = SuperIdx.delta R i j := by
  obtain ⟨Φ, h, _⟩ := lift_ex R C ω (selfMod R)
    ⟨fun X i j => SuperIdx.delta R i j, by
      intro X Y f i j
      refine (self_super R _ _).trans (Eq.trans ?_ (self_super R _ _).symm)
      exact (sum_delta_r R _ (fun k => (ω.map f).entry k j) i).trans
        (sum_delta_l R _ (fun k => (ω.map f).entry i k) j).symm⟩
  exact ⟨Φ, h⟩

theorem catDim_eq (R : CharZeroCommRing) (d : SuperDim) :
    catDim R d = (d.evenDim : R.Carrier) - (d.oddDim : R.Carrier) := by
  unfold catDim superSum
  rw [finSum_eq, finSum_eq]
  simp [SuperIdx.parity, Parity.sign, c_add, c_neg, c_one, sub_eq_add_neg]

theorem hom_nat {R S : CharZeroCommRing} (χ : CRingHom R S) (n : ℕ) :
    χ.toFun (n : R.Carrier) = (n : S.Carrier) := by
  induction n with
  | zero => rw [Nat.cast_zero, Nat.cast_zero]; exact χ.map_zero
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ, ← ih]
    refine (χ.map_add _ _).trans ?_
    exact congrArg (S.add _) χ.map_one

theorem hom_catDim {R S : CharZeroCommRing} (χ : CRingHom R S) (d : SuperDim) :
    χ.toFun (catDim R d) = catDim S d := by
  rw [catDim_eq, catDim_eq, sub_eq_add_neg, sub_eq_add_neg]
  refine (χ.map_add _ _).trans ?_
  rw [hom_nat]
  refine congrArg (S.add _) ?_
  refine (χ.map_neg _).trans ?_
  rw [hom_nat]; rfl

theorem alt_zero (R : CharZeroCommRing) (p n : ℕ) (T : TensorPow R ⟨p, 0⟩ n)
    (hT : IsAlternating R ⟨p, 0⟩ n T) (m : ℕ) :
    ∀ (i : ℕ) (hi : i + m + 1 < n) (f : Fin n → SuperIdx ⟨p, 0⟩),
      f ⟨i, by omega⟩ = f ⟨i + m + 1, hi⟩ → T f = 0 := by
  have hs : ∀ x y : SuperIdx ⟨p, 0⟩, Parity.sign R x.parity y.parity = R.one := by
    rintro (x | x) (y | y)
    · rfl
    · exact y.elim0
    · exact x.elim0
    · exact x.elim0
  induction m with
  | zero =>
    intro i hi f hf
    have h := hT i hi f
    unfold adjTransp at h
    simp only [hs, R.one_mul] at h
    apply tz
    refine Eq.trans ?_ h
    congr 1
    funext k
    split_ifs with h1 h2
    · refine Eq.trans ?_ hf
      exact congrArg f (Fin.ext h1)
    · refine Eq.trans ?_ hf.symm
      exact congrArg f (Fin.ext h2)
    · rfl
  | succ m ih =>
    intro i hi f hf
    have h := hT (i + m + 1) hi f
    unfold adjTransp at h
    simp only [hs, R.one_mul] at h
    have h2 := ih i (by omega) (fun k => if k.val = i + m + 1 then f ⟨i + m + 1 + 1, hi⟩
        else if k.val = i + m + 1 + 1 then f ⟨i + m + 1, Nat.lt_of_succ_lt hi⟩ else f k) (by
      dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
      exact hf)
    have h3 := h.symm.trans h2
    exact neg_eq_zero.mp h3

theorem alt_vanish (R : CharZeroCommRing) (p n : ℕ) (hpn : p < n) (T : TensorPow R ⟨p, 0⟩ n)
    (hT : IsAlternating R ⟨p, 0⟩ n T) : T = TensorPow.zero R ⟨p, 0⟩ n := by
  funext f
  change T f = 0
  have hex : ∀ k, ∃ a : Fin p, f k = .inl a := by
    intro k
    rcases f k with a | b
    · exact ⟨a, rfl⟩
    · exact b.elim0
  choose g hg using hex
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simpa using hpn)
  have hf : f a = f b := by rw [hg a, hg b, he]
  have key : ∀ a b : Fin n, a < b → f a = f b → T f = 0 := by
    intro a b hlt hf
    have hlt' : a.val < b.val := hlt
    have hb := b.isLt
    refine alt_zero R p n T hT (b.val - a.val - 1) a.val (by omega) f ?_
    refine hf.trans (congrArg f (Fin.ext ?_))
    change b.val = a.val + (b.val - a.val - 1) + 1
    omega
  rcases lt_or_gt_of_ne hab with h | h
  · exact key a b h hf
  · exact key b a h hf.symm

open Classical in
/-- indicator of the tuples of constant parity -/
noncomputable def ind (R : CharZeroCommRing) (d : SuperDim) (n : ℕ) (q : Parity) :
    TensorPow R d n := fun f => if ∀ k, (f k).parity = q then R.one else R.zero

theorem ind_adj (R : CharZeroCommRing) (d : SuperDim) (n : ℕ) (q : Parity) (i : ℕ)
    (hi : i + 1 < n) (f : Fin n → SuperIdx d) :
    adjTransp R d n i hi (ind R d n q) f = R.mul (Parity.sign R q q) (ind R d n q f) := by
  unfold adjTransp ind
  dsimp only
  by_cases h : ∀ k, (f k).parity = q
  · rw [if_pos h, if_pos, h, h]
    intro k
    split_ifs <;> exact h _
  · rw [if_neg h, if_neg]
    · simp only [c_mul, c_zero, mul_zero]
    · intro h'
      apply h
      intro k
      by_cases h1 : k.val = i
      · have := h' ⟨i + 1, hi⟩
        have e : k = ⟨i, Nat.lt_of_succ_lt hi⟩ := Fin.ext h1
        rw [e]; simpa using this
      · by_cases h2 : k.val = i + 1
        · have := h' ⟨i, Nat.lt_of_succ_lt hi⟩
          have e : k = ⟨i + 1, hi⟩ := Fin.ext h2
          rw [e]; simpa using this
        · have := h' k
          simpa only [if_neg h1, if_neg h2] using this

theorem ind_ne (R : CharZeroCommRing) (d : SuperDim) (n : ℕ) (q : Parity) (x : SuperIdx d)
    (hx : x.parity = q) : ind R d n q ≠ TensorPow.zero R d n := by
  intro h
  have h1 := congrFun h (fun _ => x)
  unfold ind TensorPow.zero at h1
  rw [if_pos (fun _ => hx)] at h1
  exact one_ne R h1

theorem ind_alt (R : CharZeroCommRing) (d : SuperDim) (n : ℕ) :
    IsAlternating R d n (ind R d n .odd) := by
  intro i hi f
  rw [ind_adj]
  simp only [Parity.sign, c_mul, c_neg, c_one, neg_mul, one_mul]

theorem ind_symm (R : CharZeroCommRing) (d : SuperDim) (n : ℕ) :
    IsSymmetric R d n (ind R d n .even) := by
  intro i hi f
  rw [ind_adj]
  simp only [Parity.sign, c_mul, c_one, one_mul]

theorem sym_vanish (R : CharZeroCommRing) (T : TensorPow R ⟨0, 1⟩ 2)
    (hT : IsSymmetric R ⟨0, 1⟩ 2 T) : T = TensorPow.zero R ⟨0, 1⟩ 2 := by
  funext f
  change T f = 0
  have hx : ∀ x : SuperIdx ⟨0, 1⟩, x = .inr (0 : Fin 1) := by
    rintro (x | x)
    · exact x.elim0
    · exact congrArg Sum.inr (Subsingleton.elim (α := Fin 1) x 0)
  have hp : ∀ x : SuperIdx ⟨0, 1⟩, x.parity = .odd := fun x => by rw [hx x]; rfl
  have h := hT 0 (by omega) f
  unfold adjTransp at h
  have e : ∀ g : Fin 2 → SuperIdx ⟨0, 1⟩, T g = T f := fun g => by
    congr 1
    funext k; rw [hx (g k), hx (f k)]
  simp only [hp, Parity.sign, c_mul, c_neg, c_one, neg_mul, one_mul] at h
  rw [e] at h
  exact tz R _ h.symm

theorem young_vanish (R : CharZeroCommRing) (T : Tensor4 R ⟨1, 1⟩) (a b c e : SuperIdx ⟨1, 1⟩) :
    youngSym22 R ⟨1, 1⟩ T a b c e = R.zero := by
  have hx : ∀ x : SuperIdx ⟨1, 1⟩, x = .inl (0 : Fin 1) ∨ x = .inr (0 : Fin 1) := by
    rintro (x | x)
    · exact Or.inl (congrArg Sum.inl (Subsingleton.elim (α := Fin 1) x 0))
    · exact Or.inr (congrArg Sum.inr (Subsingleton.elim (α := Fin 1) x 0))
  rcases hx a with rfl | rfl <;> rcases hx b with rfl | rfl <;>
  rcases hx c with rfl | rfl <;> rcases hx e with rfl | rfl <;>
  · simp only [youngSym22, Tensor4.add, Tensor4.sub, tau12, tau34, tau13, tau24,
      SuperIdx.parity, Parity.sign, c_mul, c_add, c_neg, c_one, c_zero]
    ring

theorem young_ne (R : CharZeroCommRing) :
    ∃ (T : Tensor4 R ⟨2, 0⟩) (a b c e : SuperIdx ⟨2, 0⟩),
      youngSym22 R ⟨2, 0⟩ T a b c e ≠ R.zero := by
  obtain ⟨z, o, hzz, hoo, hzo, hoz, pz, po⟩ : ∃ z o : SuperIdx ⟨2, 0⟩,
      SuperIdx.beq z z = true ∧ SuperIdx.beq o o = true ∧ SuperIdx.beq z o = false ∧
      SuperIdx.beq o z = false ∧ z.parity = .even ∧ o.parity = .even :=
    ⟨.inl (0 : Fin 2), .inl (1 : Fin 2), rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨fun a b c e =>
    if (SuperIdx.beq a z && SuperIdx.beq b z && SuperIdx.beq c o && SuperIdx.beq e o) = true
    then R.one else R.zero, z, z, o, o, ?_⟩
  intro h
  apply nat_ne R 3
  simp only [youngSym22, Tensor4.add, Tensor4.sub, tau12, tau34, tau13, tau24, pz, po,
      Parity.sign, hzz, hoo, hzo, hoz, c_mul, c_add, c_neg, c_one, c_zero,
      Bool.and_true, Bool.and_false, if_true, Bool.false_eq_true, if_false] at h
  push_cast
  linear_combination h

end P203888

open OMA.S_mo_203888 P203888

theorem OMA.solution : type_of% @OMA.S_mo_203888.main := by
  refine ⟨lift_ex, counit_ex, ?_, ?_, ?_, ?_⟩
  · intro R p₁ p₂
    constructor
    · cases p₁ <;> cases p₂ <;> simp [coendBraidSign, Parity.sign, c_mul, c_neg, c_one]
    · simp [coendBraidSign, Parity.sign, c_mul, c_neg, c_one]
  · intro R S χ C ω d
    exact ⟨rfl, hom_catDim χ d⟩
  · intro R
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro d
      rw [catDim_eq, c_nat, c_nat, c_add, c_neg, sub_eq_add_neg]
    · intro d₁ d₂
      rw [catDim_eq, catDim_eq, catDim_eq, c_mul]
      simp only [SuperDim.tensor]
      push_cast
      ring
    · rw [catDim_eq, c_neg, c_one]
      simp
    · intro F
      have h := F.preserves_catDim ⟨0, 1⟩
      rw [catDim_eq, catDim_eq] at h
      apply nat_ne R (F.objDim ⟨0, 1⟩)
      push_cast at h ⊢
      linear_combination -h
  · intro R
    refine ⟨fun p n h T hT => alt_vanish R p n h T hT, ?_, sym_vanish R, ?_, young_vanish R,
      young_ne R⟩
    · intro n _
      exact ⟨ind R _ n .odd, ind_alt R _ n, ind_ne R _ n _ (.inr (0 : Fin 1)) rfl⟩
    · intro n _
      exact ⟨⟨ind R _ n .odd, ind_alt R _ n, ind_ne R _ n _ (.inr (0 : Fin 1)) rfl⟩,
        ⟨ind R _ n .even, ind_symm R _ n, ind_ne R _ n _ (.inl (0 : Fin 1)) rfl⟩⟩
