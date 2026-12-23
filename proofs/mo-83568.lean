import OMAStatements.S_mo_83568

/-! Grade the product of the rationals and a polynomial ring by polynomial degree. The two evaluation kernels are maximal homogeneous ideals of different heights. -/

set_option maxHeartbeats 4000000 in
open Polynomial DirectSum in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_83568.main) := by
  let L2 : AddSubgroup (ℚ × ℚ[X]) := {
    carrier := {p : (ℚ × ℚ[X]) | p.2 = Polynomial.C (p.2.coeff 0)}
    zero_mem' := by simp
    add_mem' {a b} ha hb := by
      change a.2 + b.2 = Polynomial.C ((a.2 + b.2).coeff 0)
      conv_lhs => rw [ha, hb]
      simp [map_add]
    neg_mem' {a} ha := by
      change -a.2 = Polynomial.C ((-a.2).coeff 0)
      conv_lhs => rw [ha]
      simp }

  let L3 (k : ℕ) : AddSubgroup (ℚ × ℚ[X]) := {
    carrier := {p : (ℚ × ℚ[X]) | p.1 = 0 ∧ p.2 = Polynomial.monomial (k + 1) (p.2.coeff (k + 1))}
    zero_mem' := by simp
    add_mem' {a b} ha hb := by
      rcases ha with ⟨ha1, ha2⟩
      rcases hb with ⟨hb1, hb2⟩
      refine ⟨by change a.1 + b.1 = 0; simp [ha1,hb1], ?_⟩
      change a.2 + b.2 = Polynomial.monomial (k + 1) ((a.2 + b.2).coeff (k + 1))
      conv_lhs => rw [ha2, hb2]
      simp [map_add]
    neg_mem' {a} ha := by
      rcases ha with ⟨ha1, ha2⟩
      refine ⟨by change -a.1 = 0; simp [ha1], ?_⟩
      change -a.2 = Polynomial.monomial (k + 1) ((-a.2).coeff (k + 1))
      conv_lhs => rw [ha2]
      simp }

  let L4 : ℕ → AddSubgroup (ℚ × ℚ[X]) := fun
    | 0 => L2
    | k + 1 => L3 k

  have L5 (n : ℕ) (c : ℚ) :
      ((0 : ℚ), Polynomial.monomial n c) ∈ L4 n := by
    cases n with
    | zero =>
      change Polynomial.monomial 0 c = Polynomial.C ((Polynomial.monomial 0 c).coeff 0)
      simp
    | succ k =>
      refine ⟨rfl, ?_⟩
      change Polynomial.monomial (k + 1) c =
        Polynomial.monomial (k + 1) ((Polynomial.monomial (k + 1) c).coeff (k + 1))
      simp

  have L6 (q : ℚ) : (q, (0 : Polynomial ℚ)) ∈ L4 0 := by
    change (0 : Polynomial ℚ) = Polynomial.C ((0 : Polynomial ℚ).coeff 0)
    simp

  let L7 : SetLike.GradedMonoid L4 := {
    one_mem := by
      change (1 : Polynomial ℚ) = Polynomial.C ((1 : Polynomial ℚ).coeff 0)
      simp
    mul_mem i j x y hx hy := by
      cases i with
      | zero =>
        cases j with
        | zero =>
          change x.2 * y.2 = Polynomial.C ((x.2 * y.2).coeff 0)
          have hx' : x.2 = Polynomial.C (x.2.coeff 0) := hx
          have hy' : y.2 = Polynomial.C (y.2.coeff 0) := hy
          rw [hx', hy', ← map_mul, Polynomial.coeff_C_zero]
        | succ k =>
          rw [zero_add]
          rcases hy with ⟨hy1, hy2⟩
          have hx' : x.2 = Polynomial.C (x.2.coeff 0) := hx
          refine ⟨by change x.1*y.1=0; simp [hy1], ?_⟩
          change x.2 * y.2 = Polynomial.monomial (k + 1) ((x.2 * y.2).coeff (k + 1))
          rw [hx', hy2, ← Polynomial.monomial_zero_left, Polynomial.monomial_mul_monomial, zero_add]
          simp
      | succ i =>
        cases j with
        | zero =>
          rw [add_zero]
          rcases hx with ⟨hx1, hx2⟩
          have hy' : y.2 = Polynomial.C (y.2.coeff 0) := hy
          refine ⟨by change x.1*y.1=0; simp [hx1], ?_⟩
          change x.2 * y.2 = Polynomial.monomial (i + 1) ((x.2 * y.2).coeff (i + 1))
          rw [hx2, hy', ← Polynomial.monomial_zero_left, Polynomial.monomial_mul_monomial, add_zero]
          simp
        | succ j =>
          rcases hx with ⟨hx1, hx2⟩
          rcases hy with ⟨hy1, hy2⟩
          refine ⟨by change x.1*y.1=0; simp [hx1], ?_⟩
          change x.2 * y.2 = Polynomial.monomial (i + 1 + j + 1) ((x.2 * y.2).coeff (i + 1 + j + 1))
          rw [hx2, hy2, Polynomial.monomial_mul_monomial]
          have hidx : i + 1 + (j + 1) = i + 1 + j + 1 := rfl
          rw [hidx, Polynomial.coeff_monomial_same] }

  let L8 : ℚ →+ L4 0 := {
    toFun q := ⟨(q, 0), L6 q⟩
    map_zero' := Subtype.ext rfl
    map_add' _ _ := Subtype.ext (Prod.ext rfl (add_zero 0).symm) }

  let L9 (n : ℕ) : ℚ →+ L4 n := {
    toFun c := ⟨(0, Polynomial.monomial n c), L5 n c⟩
    map_zero' := Subtype.ext (Prod.ext rfl (Polynomial.monomial_zero_right n))
    map_add' _ _ := Subtype.ext (Prod.ext (add_zero 0).symm (map_add (Polynomial.monomial n) _ _)) }

  let L10 : Polynomial ℚ →+ ⨁ n, L4 n := {
    toFun p :=
      Finsupp.liftAddHom (fun n => (DirectSum.of (fun k => L4 k) n).comp (L9 n))
        p.toFinsupp.coeff
    map_zero' := by
      rw [Polynomial.toFinsupp_zero, AddMonoidAlgebra.coeff_zero, map_zero]
    map_add' a b := by
      rw [Polynomial.toFinsupp_add, AddMonoidAlgebra.coeff_add, map_add] }

  have L11 (n : ℕ) (c : ℚ) :
      L10 (Polynomial.monomial n c) =
        DirectSum.of (fun k => L4 k) n (L9 n c) := by
    simp [L10]

  have L12 (p : Polynomial ℚ) :
      DirectSum.coeAddMonoidHom L4 (L10 p) = (0, p) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, map_add, hp, hq]
      exact Prod.ext (add_zero 0) rfl
    | monomial n c =>
      rw [L11, DirectSum.coeAddMonoidHom_of]
      rfl

  let L13 : (ℚ × ℚ[X]) →+ ⨁ n, L4 n :=
    ((DirectSum.of (fun k => L4 k) 0).comp L8).comp
        (AddMonoidHom.fst ℚ (Polynomial ℚ)) +
      L10.comp (AddMonoidHom.snd ℚ (Polynomial ℚ))

  have L14 (x : (ℚ × ℚ[X])) :
      L13 x =
        DirectSum.of (fun k => L4 k) 0 (L8 x.1) + L10 x.2 := rfl

  have L15 :
      (DirectSum.coeAddMonoidHom L4).comp L13 = .id (ℚ × ℚ[X]) := by
    ext1 x
    rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, L14, map_add,
      DirectSum.coeAddMonoidHom_of, L12]
    exact Prod.ext (add_zero x.1) (zero_add x.2)

  have L16 :
      L13.comp (DirectSum.coeAddMonoidHom L4) = .id (⨁ n, L4 n) := by
    refine DirectSum.addHom_ext fun n x => ?_
    rw [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply,
      L14]
    cases n with
    | zero =>
      have hx2 : x.1.2 = Polynomial.C (x.1.2.coeff 0) := x.2
      have hpoly : L10 x.1.2 =
          DirectSum.of (fun k => L4 k) 0 (L9 0 (x.1.2.coeff 0)) := by
        conv_lhs => rw [hx2, ← Polynomial.monomial_zero_left]
        exact L11 0 (x.1.2.coeff 0)
      rw [hpoly, ← map_add]
      congr 1
      apply Subtype.ext
      refine Prod.ext (add_zero x.1.1) ?_
      change 0 + Polynomial.monomial 0 (x.1.2.coeff 0) = x.1.2
      rw [zero_add, Polynomial.monomial_zero_left, ← hx2]
    | succ k =>
      rcases x with ⟨⟨q, f⟩, hq, hf⟩
      have hq' : q = 0 := hq
      have hf' : f = Polynomial.monomial (k + 1) (f.coeff (k + 1)) := hf
      have hzero : L8 q = 0 := Subtype.ext (Prod.ext hq' rfl)
      have hpoly : L10 f =
          DirectSum.of (fun i => L4 i) (k + 1) (L9 (k + 1) (f.coeff (k + 1))) := by
        conv_lhs => rw [hf']
        exact L11 (k + 1) (f.coeff (k + 1))
      rw [hzero, map_zero, zero_add, hpoly]
      congr 1
      exact Subtype.ext (Prod.ext hq'.symm hf'.symm)

  let L17 : DirectSum.Decomposition L4 := {
    decompose' := L13
    left_inv := DFunLike.congr_fun L15
    right_inv := DFunLike.congr_fun L16 }

  let L18 : GradedRing L4 := {}

  let L19 : (ℚ × ℚ) ≃+* L4 0 := {
    toFun p := ⟨(p.1, Polynomial.C p.2), by
      change Polynomial.C p.2 = Polynomial.C ((Polynomial.C p.2).coeff 0)
      simp⟩
    invFun x := (x.1.1, x.1.2.coeff 0)
    left_inv p := Prod.ext rfl (Polynomial.coeff_C_zero)
    right_inv x := Subtype.ext (Prod.ext rfl x.2.symm)
    map_mul' x y := Subtype.ext (Prod.ext rfl (map_mul Polynomial.C x.2 y.2))
    map_add' x y := Subtype.ext (Prod.ext rfl (map_add Polynomial.C x.2 y.2)) }

  have L20 : IsArtinianRing (L4 0) :=
    L19.isArtinianRing

  have L21 {f : (ℚ × ℚ[X]) →+* ℚ} (hf : Function.Surjective f) :
      (RingHom.ker f).IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 => one_ne_zero (by rw [RingHom.mem_ker, map_one] at h1; exact h1),
      fun K x hJK hxJ hxK => ?_⟩
    have hfx : f x ≠ 0 := by simpa [RingHom.mem_ker] using hxJ
    obtain ⟨y, hy⟩ := hf (f x)⁻¹
    have hsub : 1 - x * y ∈ RingHom.ker f := by
      simp [RingHom.mem_ker, hy, mul_inv_cancel₀ hfx]
    have hmem : 1 - x * y + x * y ∈ K := K.add_mem (hJK hsub) (K.mul_mem_right y hxK)
    simpa only [sub_add_cancel] using hmem

  have L22 {I : Ideal (ℚ × ℚ[X])}
      (hh : I.IsHomogeneous L4) (hm : I.IsMaximal) :
      OMA.S_mo_83568.IsMaximalHomogeneous L4 I :=
    ⟨hh, hm.ne_top, fun _ _ hIJ hJtop => (hm.eq_of_le hJtop hIJ).symm⟩

  let L23 : Ideal (ℚ × ℚ[X]) := RingHom.ker (RingHom.fst ℚ (Polynomial ℚ))

  have L24 : L23.IsHomogeneous L4 := by
    intro i x hx
    have hx1 : x.1 = 0 := hx
    have hpair : x = (0, x.2) := Prod.ext hx1 rfl
    rw [hpair]
    change ((DirectSum.decompose L4 ((0 : ℚ), x.2) i : (ℚ × ℚ[X]))).1 = 0
    generalize x.2 = f
    induction f using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [show ((0 : ℚ), p + q) = (0, p) + (0, q) from Prod.ext (add_zero 0).symm rfl,
        DirectSum.decompose_add]
      simp [hp, hq]
    | monomial n c =>
      rw [DirectSum.decompose_of_mem _ (L5 n c), DirectSum.coe_of_apply]
      split_ifs <;> simp

  have L25 : L23.IsMaximal :=
    L21 fun q => ⟨(q, 0), rfl⟩

  have L26 : L23.height = 0 := by
    have : L23.IsPrime := L25.isPrime
    rw [Ideal.height_eq_zero_iff]
    refine ⟨⟨L25.isPrime, bot_le⟩, fun P ⟨hP, _⟩ hPI => ?_⟩
    intro x hx
    have hx1 : x.1 = 0 := hx
    have hmul : ((1 : ℚ), (0 : Polynomial ℚ)) * x ∈ P := by
      have hzero : ((1 : ℚ), (0 : Polynomial ℚ)) * x = 0 :=
        Prod.ext (by simp [hx1]) (zero_mul x.2)
      rw [hzero]
      exact P.zero_mem
    rcases hP.mem_or_mem hmul with h1 | hxP
    · have h1I : ((1 : ℚ), (0 : Polynomial ℚ)) ∈ L23 := hPI h1
      change (1 : ℚ) = 0 at h1I
      exact absurd h1I one_ne_zero
    · exact hxP

  let L27 : Ideal (ℚ × ℚ[X]) :=
    RingHom.ker ((Polynomial.evalRingHom (0 : ℚ)).comp (RingHom.snd ℚ (Polynomial ℚ)))

  have L28 (p : Polynomial ℚ) :
      ((DirectSum.decompose L4 ((0 : ℚ), p) 0 : (ℚ × ℚ[X]))).2.coeff 0 = p.coeff 0 := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [show ((0 : ℚ), p + q) = (0, p) + (0, q) from Prod.ext (add_zero 0).symm rfl,
        DirectSum.decompose_add]
      simp [hp, hq]
    | monomial n c =>
      rw [DirectSum.decompose_of_mem _ (L5 n c), DirectSum.coe_of_apply]
      split_ifs with h
      · subst h
        rfl
      · simp [Polynomial.coeff_monomial, h]

  have L29 : L27.IsHomogeneous L4 := by
    intro i x hx
    change (DirectSum.decompose L4 x i : (ℚ × ℚ[X])).2.eval 0 = 0
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    cases i with
    | zero =>
      have hx0 : x.2.coeff 0 = 0 := by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        exact hx
      have hsplit : x = (x.1, (0 : Polynomial ℚ)) + ((0 : ℚ), x.2) :=
        Prod.ext (add_zero x.1).symm (zero_add x.2).symm
      rw [hsplit, DirectSum.decompose_add]
      simp [DirectSum.decompose_of_mem_same _ (L6 x.1),
        L28, hx0]
    | succ k =>
      have hmem := (DirectSum.decompose L4 x (k + 1)).2
      have h2 : (DirectSum.decompose L4 x (k + 1) : (ℚ × ℚ[X])).2 =
          Polynomial.monomial (k + 1)
            ((DirectSum.decompose L4 x (k + 1) : (ℚ × ℚ[X])).2.coeff (k + 1)) := hmem.2
      rw [h2]
      simp

  have L30 : L27.IsMaximal :=
    L21 fun q => ⟨(0, Polynomial.C q), by simp⟩

  let L31 : Ideal (ℚ × ℚ[X]) := RingHom.ker (RingHom.snd ℚ (Polynomial ℚ))

  have L32 : L31 < L27 := by
    refine lt_of_le_of_ne (fun x hx => ?_) ?_
    · have hx2 : x.2 = 0 := hx
      change x.2.eval 0 = 0
      simp [hx2]
    · intro heq
      have hX : ((0 : ℚ), Polynomial.X) ∈ L27 := by
        change (Polynomial.X : Polynomial ℚ).eval 0 = 0
        simp
      rw [← heq] at hX
      change (Polynomial.X : Polynomial ℚ) = 0 at hX
      exact Polynomial.X_ne_zero hX

  have L33 : L27.height ≠ 0 := by
    have hP0 : L31.IsPrime := RingHom.ker_isPrime (RingHom.snd ℚ (Polynomial ℚ))
    have hJ : L27.IsPrime := L30.isPrime
    have hle : L31.height + 1 ≤ L27.height :=
      @Ideal.height_add_one_le_of_lt_of_isPrime _ _ _ _ hP0 hJ L32
    intro h0
    rw [h0] at hle
    simp at hle
  intro hmain
  have hEq : L23.height = L27.height :=
    hmain (ℚ × ℚ[X]) L4
      L20
      L23 L27
      (L22
        L24 L25)
      (L22
        L29 L30)
  rw [L26] at hEq
  exact L33 hEq.symm
