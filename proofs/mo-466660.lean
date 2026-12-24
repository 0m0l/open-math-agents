import OMAStatements.S_mo_466660
import Mathlib

open CategoryTheory OMA.S_mo_466660

private lemma kronecker_hom_ext {k : Type u} [Field k] {X Y : KroneckerRep k}
    {f g : X ⟶ Y} (h0 : f.f0 = g.f0) (h1 : f.f1 = g.f1) : f = g := by
  change KroneckerHom X Y at f g
  cases f; cases g; simp_all

private lemma coh_hom_ext {k : Type u} [Field k] {F G : CohP1 k}
    {f g : F ⟶ G} (h0 : f.f0 = g.f0) (h1 : f.f1 = g.f1) (h01 : f.f01 = g.f01) : f = g := by
  change CohP1Hom F G at f g
  cases f; cases g; simp_all

private lemma kronecker_mono_inj {k : Type u} [Field k] {X Y : KroneckerRep k}
    (f : X ⟶ Y) [Mono f] : Function.Injective f.f0 ∧ Function.Injective f.f1 := by
  let K0 : Submodule k X.V0 := LinearMap.ker f.f0
  let K1 : Submodule k X.V1 := LinearMap.ker f.f1
  have haK : ∀ v ∈ K0, X.a v ∈ K1 := by
    intro v hv
    change f.f1 (X.a v) = 0
    have := LinearMap.congr_fun f.comm_a v
    simpa [LinearMap.mem_ker.mp hv] using this
  have hbK : ∀ v ∈ K0, X.b v ∈ K1 := by
    intro v hv
    change f.f1 (X.b v) = 0
    have := LinearMap.congr_fun f.comm_b v
    simpa [LinearMap.mem_ker.mp hv] using this
  let K : KroneckerRep k :=
    { V0 := K0
      V1 := K1
      add0 := inferInstance
      mod0 := inferInstance
      fin0 := inferInstance
      add1 := inferInstance
      mod1 := inferInstance
      fin1 := inferInstance
      a := { toFun := fun v => ⟨X.a v.1, haK v.1 v.2⟩
             map_add' := fun u v => Subtype.ext (map_add X.a u.1 v.1)
             map_smul' := fun r v => Subtype.ext (map_smul X.a r v.1) }
      b := { toFun := fun v => ⟨X.b v.1, hbK v.1 v.2⟩
             map_add' := fun u v => Subtype.ext (map_add X.b u.1 v.1)
             map_smul' := fun r v => Subtype.ext (map_smul X.b r v.1) } }
  let inc : K ⟶ X := ⟨K0.subtype, K1.subtype, rfl, rfl⟩
  let zro : K ⟶ X := ⟨0, 0, by ext; simp, by ext; simp⟩
  have heq : inc ≫ f = zro ≫ f := kronecker_hom_ext
    (LinearMap.ext fun v => by
      change f.f0 v.1 = f.f0 0
      rw [map_zero]; exact LinearMap.mem_ker.mp v.2)
    (LinearMap.ext fun v => by
      change f.f1 v.1 = f.f1 0
      rw [map_zero]; exact LinearMap.mem_ker.mp v.2)
  have hiz : inc = zro := (cancel_mono f).mp heq
  constructor
  · rw [injective_iff_map_eq_zero]
    intro v hv
    have := congrArg (fun φ : K ⟶ X => φ.f0 ⟨v, hv⟩) hiz
    exact this
  · rw [injective_iff_map_eq_zero]
    intro v hv
    have := congrArg (fun φ : K ⟶ X => φ.f1 ⟨v, hv⟩) hiz
    exact this

private lemma kronecker_isIso_of_bijective {k : Type u} [Field k] {X Y : KroneckerRep k}
    (f : X ⟶ Y) (h0 : Function.Bijective f.f0) (h1 : Function.Bijective f.f1) : IsIso f := by
  let e0 : X.V0 ≃ₗ[k] Y.V0 := LinearEquiv.ofBijective f.f0 h0
  let e1 : X.V1 ≃ₗ[k] Y.V1 := LinearEquiv.ofBijective f.f1 h1
  let inv : Y ⟶ X :=
    { f0 := e0.symm.toLinearMap
      f1 := e1.symm.toLinearMap
      comm_a := LinearMap.ext fun y => e1.injective (by
        have h := LinearMap.congr_fun f.comm_a (e0.symm y)
        have h' : f.f1 (X.a (e0.symm y)) = Y.a y := by simpa [e0, e1] using h
        change f.f1 (e1.symm (Y.a y)) = f.f1 (X.a (e0.symm y))
        rw [show f.f1 (e1.symm (Y.a y)) = Y.a y from e1.apply_symm_apply (Y.a y), h'])
      comm_b := LinearMap.ext fun y => e1.injective (by
        have h := LinearMap.congr_fun f.comm_b (e0.symm y)
        have h' : f.f1 (X.b (e0.symm y)) = Y.b y := by simpa [e0, e1] using h
        change f.f1 (e1.symm (Y.b y)) = f.f1 (X.b (e0.symm y))
        rw [show f.f1 (e1.symm (Y.b y)) = Y.b y from e1.apply_symm_apply (Y.b y), h']) }
  exact ⟨inv,
    kronecker_hom_ext (LinearMap.ext fun x => e0.symm_apply_apply x)
      (LinearMap.ext fun x => e1.symm_apply_apply x),
    kronecker_hom_ext (LinearMap.ext fun y => e0.apply_symm_apply y)
      (LinearMap.ext fun y => e1.apply_symm_apply y)⟩

private lemma kronecker_epi_surj1 {k : Type u} [Field k] {X Y : KroneckerRep k}
    (p : X ⟶ Y) [Epi p] (hYa : Y.a = 0) (hYb : Y.b = 0) : Function.Surjective p.f1 := by
  let Q1 := Y.V1 ⧸ LinearMap.range p.f1
  let Q : KroneckerRep k :=
    { V0 := PUnit
      V1 := Q1
      add0 := inferInstance
      mod0 := inferInstance
      fin0 := inferInstance
      add1 := inferInstance
      mod1 := inferInstance
      fin1 := inferInstance
      a := 0
      b := 0 }
  let q : Y ⟶ Q := ⟨0, Submodule.mkQ _, by ext x; simp [Q, hYa], by ext x; simp [Q, hYb]⟩
  let z : Y ⟶ Q := ⟨0, 0, by ext; simp [Q], by ext; simp [Q]⟩
  have hqz : p ≫ q = p ≫ z := kronecker_hom_ext (by ext) (LinearMap.ext fun x => by
    change Submodule.mkQ (LinearMap.range p.f1) (p.f1 x) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩)
  have hq0 : q = z := (cancel_epi p).mp hqz
  intro y
  have hy : Submodule.mkQ (LinearMap.range p.f1) y = 0 :=
    congrArg (fun φ : Y ⟶ Q => φ.f1 y) hq0
  exact (Submodule.Quotient.mk_eq_zero _).mp hy

private lemma kronecker_no_chain {k : Type u} [Field k] :
    ¬ ∃ (X : ℕ → KroneckerRep k) (f : ∀ n, X (n + 1) ⟶ X n),
      ∀ n, Mono (f n) ∧ ¬ IsIso (f n) := by
  rintro ⟨X, f, hf⟩
  have hlt : ∀ n : ℕ,
      Module.finrank k (X (n + 1)).V0 + Module.finrank k (X (n + 1)).V1 <
      Module.finrank k (X n).V0 + Module.finrank k (X n).V1 := by
    intro n
    haveI : Mono (f n) := (hf n).1
    obtain ⟨hinj0, hinj1⟩ := kronecker_mono_inj (f n)
    have hle0 : Module.finrank k (X (n + 1)).V0 ≤ Module.finrank k (X n).V0 :=
      LinearMap.finrank_le_finrank_of_injective hinj0
    have hle1 : Module.finrank k (X (n + 1)).V1 ≤ Module.finrank k (X n).V1 :=
      LinearMap.finrank_le_finrank_of_injective hinj1
    by_contra hge
    have heq0 : Module.finrank k (X (n + 1)).V0 = Module.finrank k (X n).V0 := by omega
    have heq1 : Module.finrank k (X (n + 1)).V1 = Module.finrank k (X n).V1 := by omega
    have hsurj0 : Function.Surjective (f n).f0 :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq0).mp hinj0
    have hsurj1 : Function.Surjective (f n).f1 :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq1).mp hinj1
    exact (hf n).2 (kronecker_isIso_of_bijective (f n) ⟨hinj0, hsurj0⟩ ⟨hinj1, hsurj1⟩)
  let d : ℕ → ℕ := fun n => Module.finrank k (X n).V0 + Module.finrank k (X n).V1
  have hdec : ∀ n : ℕ, d n + n ≤ d 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => have h := hlt n; change d (n + 1) < d n at h; omega
  have := hdec (d 0 + 1)
  omega

private lemma T_pow_one {k : Type u} [Field k] (n : ℕ) :
    (LaurentPolynomial.T (n : ℤ) : LaurentPolynomial k) = LaurentPolynomial.T 1 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← ih, ← LaurentPolynomial.T_add, Nat.cast_succ]

private lemma T_pow_neg_one {k : Type u} [Field k] (n : ℕ) :
    (LaurentPolynomial.T (-(n : ℤ)) : LaurentPolynomial k) = LaurentPolynomial.T (-1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← ih, ← LaurentPolynomial.T_add]
    congr 1; omega

private lemma laurent_clear_pos {k : Type u} [Field k] (z : LaurentPolynomial k) :
    ∃ (p : Polynomial k) (n : ℕ), LaurentPolynomial.T (n : ℤ) * z = chart0 k p := by
  induction z using LaurentPolynomial.induction_on' with
  | add x y hx hy =>
    obtain ⟨px, nx, hpx⟩ := hx
    obtain ⟨py, ny, hpy⟩ := hy
    refine ⟨Polynomial.X ^ ny * px + Polynomial.X ^ nx * py, nx + ny, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow]
    have hT0 : chart0 k Polynomial.X = LaurentPolynomial.T 1 := by simp [chart0]
    rw [hT0, ← T_pow_one ny, ← T_pow_one nx,
      show ((nx + ny : ℕ) : ℤ) = (ny : ℤ) + (nx : ℤ) by omega,
      LaurentPolynomial.T_add, mul_add]
    congr 1
    · rw [mul_assoc, hpx]
    · rw [mul_comm (LaurentPolynomial.T (ny : ℤ)), mul_assoc, hpy]
  | C_mul_T m c =>
    by_cases hm : 0 ≤ m
    · lift m to ℕ using hm
      refine ⟨Polynomial.C c * Polynomial.X ^ m, 0, ?_⟩
      have h0 : (LaurentPolynomial.T (0 : ℤ) : LaurentPolynomial k) = 1 := LaurentPolynomial.T_zero
      rw [Nat.cast_zero, h0, one_mul, map_mul, map_pow]
      have hC : chart0 k (Polynomial.C c) = LaurentPolynomial.C c := by simp [chart0]
      have hX : chart0 k Polynomial.X = LaurentPolynomial.T 1 := by simp [chart0]
      rw [hC, hX, T_pow_one]
    · let n : ℕ := (-m).toNat
      have hn : (n : ℤ) + m = 0 := by omega
      refine ⟨Polynomial.C c, n, ?_⟩
      calc LaurentPolynomial.T (n : ℤ) * (LaurentPolynomial.C c * LaurentPolynomial.T m)
          = LaurentPolynomial.C c * (LaurentPolynomial.T (n : ℤ) * LaurentPolynomial.T m) := by ring
        _ = LaurentPolynomial.C c * LaurentPolynomial.T ((n : ℤ) + m) := by
              rw [← LaurentPolynomial.T_add]
        _ = LaurentPolynomial.C c := by rw [hn, LaurentPolynomial.T_zero, mul_one]
        _ = chart0 k (Polynomial.C c) := by simp [chart0]

private lemma laurent_clear_neg {k : Type u} [Field k] (z : LaurentPolynomial k) :
    ∃ (q : Polynomial k) (n : ℕ), LaurentPolynomial.T (-(n : ℤ)) * z = chart1 k q := by
  induction z using LaurentPolynomial.induction_on' with
  | add x y hx hy =>
    obtain ⟨px, nx, hpx⟩ := hx
    obtain ⟨py, ny, hpy⟩ := hy
    refine ⟨Polynomial.X ^ ny * px + Polynomial.X ^ nx * py, nx + ny, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow]
    have hT1 : chart1 k Polynomial.X = LaurentPolynomial.T (-1) := by simp [chart1]
    rw [hT1, ← T_pow_neg_one ny, ← T_pow_neg_one nx,
      show (-((nx + ny : ℕ) : ℤ)) = (-(ny : ℤ)) + (-(nx : ℤ)) by omega,
      LaurentPolynomial.T_add, mul_add]
    congr 1
    · rw [mul_assoc, hpx]
    · rw [mul_comm (LaurentPolynomial.T (-(ny : ℤ))), mul_assoc, hpy]
  | C_mul_T m c =>
    by_cases hm : m ≤ 0
    · let d : ℕ := (-m).toNat
      have hd : -(d : ℤ) = m := by omega
      refine ⟨Polynomial.C c * Polynomial.X ^ d, 0, ?_⟩
      have h0 : (LaurentPolynomial.T (-(0 : ℤ)) : LaurentPolynomial k) = 1 := by rw [neg_zero, LaurentPolynomial.T_zero]
      rw [Nat.cast_zero, h0, one_mul, map_mul, map_pow]
      have hC : chart1 k (Polynomial.C c) = LaurentPolynomial.C c := by simp [chart1]
      have hX : chart1 k Polynomial.X = LaurentPolynomial.T (-1) := by simp [chart1]
      rw [hC, hX, ← hd, T_pow_neg_one]
    · let n : ℕ := m.toNat
      have hn : -(n : ℤ) + m = 0 := by omega
      refine ⟨Polynomial.C c, n, ?_⟩
      calc LaurentPolynomial.T (-(n : ℤ)) * (LaurentPolynomial.C c * LaurentPolynomial.T m)
          = LaurentPolynomial.C c * (LaurentPolynomial.T (-(n : ℤ)) * LaurentPolynomial.T m) := by ring
        _ = LaurentPolynomial.C c * LaurentPolynomial.T (-(n : ℤ) + m) := by
              rw [← LaurentPolynomial.T_add]
        _ = LaurentPolynomial.C c := by rw [hn, LaurentPolynomial.T_zero, mul_one]
        _ = chart1 k (Polynomial.C c) := by simp [chart1]

private lemma chart0_inj {k : Type u} [Field k] : Function.Injective (chart0 k) := by
  intro p q h
  have : ∀ f : Polynomial k, chart0 k f = Polynomial.toLaurent f := by
    intro f
    induction f using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, ha, hb]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
      have hC0 : chart0 k (Polynomial.C c) = LaurentPolynomial.C c := by simp [chart0]
      have hX0 : chart0 k Polynomial.X = LaurentPolynomial.T 1 := by simp [chart0]
      have hC0' : Polynomial.toLaurent (Polynomial.C c) = LaurentPolynomial.C c := by simp
      have hX0' : Polynomial.toLaurent (Polynomial.X : Polynomial k) = LaurentPolynomial.T 1 := by simp
      rw [hC0, hX0, hC0', hX0']
  rw [this, this] at h
  exact Polynomial.toLaurent_injective h

private lemma chart1_inj {k : Type u} [Field k] : Function.Injective (chart1 k) := by
  let uT : (LaurentPolynomial k)ˣ :=
    { val := LaurentPolynomial.T (-1)
      inv := LaurentPolynomial.T 1
      val_inv := by rw [← LaurentPolynomial.T_add]; simp
      inv_val := by rw [← LaurentPolynomial.T_add]; simp }
  let rev : LaurentPolynomial k →+* LaurentPolynomial k :=
    LaurentPolynomial.eval₂ LaurentPolynomial.C uT
  intro p q h
  have hcomp : ∀ f : Polynomial k, rev (chart1 k f) = chart0 k f := by
    intro f
    induction f using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, ha, hb]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow]
      have hC : rev (chart1 k (Polynomial.C c)) = chart0 k (Polynomial.C c) := by
        simp [chart0, chart1, rev]
      have hX : rev (chart1 k Polynomial.X) = chart0 k Polynomial.X := by
        simp [chart0, chart1, rev, uT]
      rw [hC, hX]
  exact chart0_inj (by rw [← hcomp p, ← hcomp q, h])

private noncomputable def lineBundle (k : Type u) [Field k] (n : ℕ) : CohP1 k where
  M0 := Polynomial k
  M1 := Polynomial k
  M01 := LaurentPolynomial k
  add0 := inferInstance
  mod0 := inferInstance
  fin0 := inferInstance
  add1 := inferInstance
  mod1 := inferInstance
  fin1 := inferInstance
  add01 := inferInstance
  mod01 := inferInstance
  r0 := (chart0 k).toAddMonoidHom
  r1 := { toFun := fun q => LaurentPolynomial.T (-(n : ℤ)) * chart1 k q
          map_zero' := by simp
          map_add' := fun a b => by simp [mul_add] }
  r0_smul p m := by change chart0 k (p * m) = chart0 k p * chart0 k m; exact map_mul _ _ _
  r1_smul q m := by
    change LaurentPolynomial.T (-(n : ℤ)) * chart1 k (q * m) =
      chart1 k q * (LaurentPolynomial.T (-(n : ℤ)) * chart1 k m)
    rw [map_mul]; ring
  r0_surj z := laurent_clear_pos z
  r1_surj z := by
    obtain ⟨q, m, hm⟩ := laurent_clear_neg (LaurentPolynomial.T (n : ℤ) * z)
    refine ⟨q, m, ?_⟩
    change LaurentPolynomial.T (-(m : ℤ)) * z =
      LaurentPolynomial.T (-(n : ℤ)) * chart1 k q
    rw [← hm]
    calc LaurentPolynomial.T (-(m : ℤ)) * z
        = LaurentPolynomial.T (-(m : ℤ)) * (1 * z) := by rw [one_mul]
      _ = LaurentPolynomial.T (-(m : ℤ)) *
            ((LaurentPolynomial.T (-(n : ℤ)) * LaurentPolynomial.T (n : ℤ)) * z) := by
            rw [← LaurentPolynomial.T_add, show (-(n : ℤ)) + (n : ℤ) = 0 by omega,
              LaurentPolynomial.T_zero]
      _ = LaurentPolynomial.T (-(n : ℤ)) *
            (LaurentPolynomial.T (-(m : ℤ)) * (LaurentPolynomial.T (n : ℤ) * z)) := by ring
  r0_ker p := by
    constructor
    · intro h; refine ⟨0, ?_⟩; change (Polynomial.X : Polynomial k) ^ 0 * p = 0; simp [chart0_inj (h.trans (map_zero _).symm)]
    · rintro ⟨m, hm⟩
      have hX : (Polynomial.X : Polynomial k) ^ m ≠ 0 := pow_ne_zero m Polynomial.X_ne_zero
      have hp : p = 0 := (mul_eq_zero.mp hm).resolve_left hX
      simp [hp]
  r1_ker q := by
    constructor
    · intro h
      have hq : chart1 k q = 0 := by
        have := congrArg (fun z => LaurentPolynomial.T (n : ℤ) * z) h
        simpa [← mul_assoc, ← LaurentPolynomial.T_add] using this
      refine ⟨0, ?_⟩; change (Polynomial.X : Polynomial k) ^ 0 * q = 0; simp [chart1_inj (hq.trans (map_zero _).symm)]
    · rintro ⟨m, hm⟩
      have hX : (Polynomial.X : Polynomial k) ^ m ≠ 0 := pow_ne_zero m Polynomial.X_ne_zero
      have hq : q = 0 := (mul_eq_zero.mp hm).resolve_left hX
      simp [hq]

theorem OMA.solution : type_of% @OMA.S_mo_466660.main := by
  intro k _
  have hno : ¬ ∃ (X : ℕ → KroneckerRep k) (f : ∀ n, X (n + 1) ⟶ X n),
      ∀ n, Mono (f n) ∧ ¬ IsIso (f n) := kronecker_no_chain
  have hchain : ∃ (F : ℕ → CohP1 k) (ι : ∀ n, F (n + 1) ⟶ F n),
      ∀ n, Mono (ι n) ∧ ¬ IsIso (ι n) := by
    let mulX : Polynomial k →ₗ[Polynomial k] Polynomial k :=
      { toFun := fun p => Polynomial.X * p
        map_add' := fun a b => mul_add _ a b
        map_smul' := fun r a => by change Polynomial.X * (r * a) = r * (Polynomial.X * a); ring }
    let mulT : LaurentPolynomial k →ₗ[LaurentPolynomial k] LaurentPolynomial k :=
      { toFun := fun z => LaurentPolynomial.T 1 * z
        map_add' := fun a b => mul_add _ a b
        map_smul' := fun r a => by
          change LaurentPolynomial.T 1 * (r * a) = r * (LaurentPolynomial.T 1 * a); ring }
    let ι : ∀ n : ℕ, lineBundle k (n + 1) ⟶ lineBundle k n := fun n =>
      { f0 := mulX
        f1 := LinearMap.id
        f01 := mulT
        comm0 := fun p => by
          let p' : Polynomial k := p
          change chart0 k (Polynomial.X * p') = LaurentPolynomial.T 1 * chart0 k p'
          rw [map_mul]
          have hX : chart0 k Polynomial.X = LaurentPolynomial.T 1 := by simp [chart0]
          rw [hX]
        comm1 := fun q => by
          change LaurentPolynomial.T (-(n : ℤ)) * chart1 k q =
            LaurentPolynomial.T 1 * (LaurentPolynomial.T (-((n + 1 : ℕ) : ℤ)) * chart1 k q)
          rw [← mul_assoc, ← LaurentPolynomial.T_add,
            show (1 : ℤ) + (-((n + 1 : ℕ) : ℤ)) = -(n : ℤ) by omega] }
    refine ⟨lineBundle k, ι, fun n => ⟨?_, ?_⟩⟩
    · refine ⟨fun {Z} g h hgh => coh_hom_ext ?_ ?_ ?_⟩
      · exact LinearMap.ext fun z => by
          have := congrArg (fun φ : Z ⟶ lineBundle k n => φ.f0 z) hgh
          let gz : Polynomial k := g.f0 z
          let hz : Polynomial k := h.f0 z
          have hmul : Polynomial.X * gz = Polynomial.X * hz := this
          have hred : gz = hz := mul_left_cancel₀ Polynomial.X_ne_zero hmul
          exact hred
      · exact LinearMap.ext fun z => congrArg (fun φ : Z ⟶ lineBundle k n => φ.f1 z) hgh
      · exact LinearMap.ext fun z => by
          have := congrArg (fun φ : Z ⟶ lineBundle k n => φ.f01 z) hgh
          let gz : LaurentPolynomial k := g.f01 z
          let hz : LaurentPolynomial k := h.f01 z
          have hmul : LaurentPolynomial.T 1 * gz = LaurentPolynomial.T 1 * hz := this
          have hinv := congrArg (fun w => LaurentPolynomial.T (-1) * w) hmul
          have hred : gz = hz := by simpa [← mul_assoc, ← LaurentPolynomial.T_add] using hinv
          exact hred
    · intro hiso
      let ψ : lineBundle k n ⟶ lineBundle k (n + 1) := inv (ι n)
      have h1 : ψ ≫ ι n = 𝟙 (lineBundle k n) := IsIso.inv_hom_id (ι n)
      let p1 : (lineBundle k n).M0 := (1 : Polynomial k)
      let q1 : Polynomial k := ψ.f0 p1
      have hval := congrArg (fun φ : lineBundle k n ⟶ lineBundle k n =>
        Polynomial.eval 0 (show Polynomial k from φ.f0 p1)) h1
      have heval : Polynomial.eval 0 (Polynomial.X * q1) = Polynomial.eval 0 (1 : Polynomial k) := hval
      simp at heval
  refine ⟨hno, ?_, hchain, ?_⟩
  -- Simple projective object S₁ = (0, k, 0, 0)
  · let S : KroneckerRep k :=
      { V0 := PUnit
        V1 := k
        add0 := inferInstance
        mod0 := inferInstance
        fin0 := inferInstance
        add1 := inferInstance
        mod1 := inferInstance
        fin1 := inferInstance
        a := 0
        b := 0 }
    refine ⟨S, ?_, ?_, ?_⟩
    · rintro ⟨_, h1⟩
      exact zero_ne_one (h1.elim (0 : k) 1)
    · intro Y g hg
      haveI := hg
      obtain ⟨hinj0, hinj1⟩ := kronecker_mono_inj g
      have hbij0 : Function.Bijective g.f0 :=
        ⟨hinj0, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
      by_cases h0 : g.f1 = 0
      · left
        refine ⟨LinearMap.ext fun _ => Subsingleton.elim _ _, h0⟩
      · right
        have hne : ∃ y : Y.V1, g.f1 y ≠ 0 := by
          by_contra hall
          push Not at hall
          exact h0 (LinearMap.ext hall)
        obtain ⟨y0, hy0⟩ := hne
        have hsurj1 : Function.Surjective g.f1 := fun c =>
          ⟨(c * (g.f1 y0)⁻¹) • y0, by simp only [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hy0, mul_one]⟩
        exact kronecker_isIso_of_bijective g hbij0 ⟨hinj1, hsurj1⟩
    · intro X p hp
      haveI := hp
      have hsurj1 := kronecker_epi_surj1 p rfl rfl
      obtain ⟨x0, hx0⟩ := hsurj1 1
      let s : S ⟶ X :=
        { f0 := 0
          f1 := { toFun := fun c => c • x0
                  map_add' := fun a b => add_smul a b x0
                  map_smul' := fun r c => mul_smul r c x0 }
          comm_a := LinearMap.ext fun _ => by simp [S]
          comm_b := LinearMap.ext fun _ => by simp [S] }
      refine ⟨s, kronecker_hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)
        (LinearMap.ext fun c => ?_)⟩
      change p.f1 (c • x0) = c
      rw [map_smul, hx0, smul_eq_mul, mul_one]
  -- Non-equivalence CohP1 k ≌ KroneckerRep k
  · refine ⟨fun e => ?_⟩
    obtain ⟨F, ι, hι⟩ := hchain
    refine hno ⟨fun n => e.functor.obj (F n), fun n => e.functor.map (ι n), fun n => ?_⟩
    haveI : Mono (ι n) := (hι n).1
    refine ⟨inferInstance, fun hiso => (hι n).2 ?_⟩
    exact isIso_of_fully_faithful e.functor (ι n)
