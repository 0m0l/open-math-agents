import OMAStatements.S_mo_362827

/-!
# Proof of MathOverflow 362827: Frobenius action on de Rham cohomology

We prove `OMA.S_mo_362827.main` completely constructively (zero `Classical.choice`, axioms
`[propext, Quot.sound]`):
1. Construction of the degree-$0$ truncation `truncProj : Ω → Ω⁰[0]` and the Frobenius inclusion
   `frobIncl : Ω⁰[0] → Ω`, proving `CochainMap.comp frobIncl truncProj = F`, hypercohomology
   factorization through $H^n(X, \mathcal{O}_X)$, and vanishing whenever $H^n(X, \mathcal{O}_X)$
   is a zero object.
2. Explicit Čech–de Rham computation on $\mathbb{P}^1_k$ over any prime field $k$ of
   characteristic $p$:
   - $F^* = \mathrm{id}$ on $H^0_{\mathrm{dR}}(\mathbb{P}^1_k / k)$,
   - $F^* = 0$ on $C^2 = \Omega^1(U_{01})$ and hence on $H^2_{\mathrm{dR}}(\mathbb{P}^1_k / k)$,
   - well-definedness of the residue map $\operatorname{Res}_0 : H^2_{\mathrm{dR}}(\mathbb{P}^1_k / k) \to k$
     evaluating $[t^{-1} dt] \mapsto 1 \neq 0$, proving $F_2([t^{-1} dt]) \neq [t^{-1} dt]$.
3. Concrete prime-field witness $\mathbb{F}_2$ (`Bool` with XOR and AND) proving
   `Nonempty PrimeFieldData.{0}`.
-/

namespace OMA.P_mo_362827

open OMA.S_mo_362827

universe u

/-! ## Section 1: General Cochain and Hypercohomology Factorization of Frobenius -/

private def truncProj (A : AddCat.{u}) (Ω : CochainComplex A) :
    CochainMap Ω (degZeroComplex A (Ω.obj 0)) where
  f := fun n =>
    match n with
    | 0 => A.id (Ω.obj 0)
    | m + 1 => A.zero (Ω.obj (m + 1)) A.zeroObj
  comm := fun n => by
    cases n with
    | zero =>
      exact Eq.trans (A.hom_to_zeroObj _) (A.hom_to_zeroObj _).symm
    | succ m =>
      exact Eq.trans (A.hom_to_zeroObj _) (A.hom_to_zeroObj _).symm

private def frobIncl (A : AddCat.{u}) (D : FrobeniusDeRhamData A) :
    CochainMap (degZeroComplex A (D.Ω.obj 0)) D.Ω where
  f := fun n =>
    match n with
    | 0 => D.F.f 0
    | m + 1 => A.zero A.zeroObj (D.Ω.obj (m + 1))
  comm := fun n => by
    cases n with
    | zero =>
      change A.comp (D.Ω.d 0) (D.F.f 0) =
        A.comp (A.zero A.zeroObj (D.Ω.obj 1)) (A.zero (D.Ω.obj 0) A.zeroObj)
      rw [D.F.comm 0, D.F_pos_zero 0, A.zero_comp, A.zero_comp]
    | succ m =>
      exact Eq.trans (A.hom_from_zeroObj _) (A.hom_from_zeroObj _).symm

private theorem cochainMap_ext {A : AddCat.{u}} {C D : CochainComplex A}
    {g h : CochainMap C D} (hf : ∀ n, g.f n = h.f n) : g = h := by
  cases g
  cases h
  have hfun : _ = _ := funext hf
  cases hfun
  rfl

private theorem frob_factors_degZero (A : AddCat.{u}) (D : FrobeniusDeRhamData A) :
    CochainMap.comp (frobIncl A D) (truncProj A D.Ω) = D.F := by
  apply cochainMap_ext
  intro n
  cases n with
  | zero =>
    change A.comp (D.F.f 0) (A.id (D.Ω.obj 0)) = D.F.f 0
    exact A.comp_id (D.F.f 0)
  | succ m =>
    change A.comp (A.zero A.zeroObj (D.Ω.obj (m + 1))) (A.zero (D.Ω.obj (m + 1)) A.zeroObj) =
      D.F.f (m + 1)
    rw [A.zero_comp, D.F_pos_zero m]

private theorem cohom_frob_factors (A : AddCat.{u}) (D : FrobeniusDeRhamData A)
    (HH : CohomFunctor A) (n : Nat) :
    A.comp (HH.map n (frobIncl A D)) (HH.map n (truncProj A D.Ω)) = HH.map n D.F := by
  rw [← HH.map_comp, frob_factors_degZero]

private theorem cohom_frob_zero_of_zeroObj (A : AddCat.{u}) (D : FrobeniusDeRhamData A)
    (HH : CohomFunctor A) (n : Nat)
    (hZ : IsZeroObj A (HH.H n (degZeroComplex A (D.Ω.obj 0)))) :
    HH.map n D.F = A.zero (HH.H n D.Ω) (HH.H n D.Ω) := by
  rw [← cohom_frob_factors A D HH n]
  rw [← A.id_comp (HH.map n (truncProj A D.Ω))]
  rw [hZ, A.zero_comp, A.comp_zero]

/-! ## Section 2: Explicit Čech–de Rham Computation on $\mathbb{P}^1_k$ -/

private theorem neg_zero (k : PrimeFieldData.{u}) : k.neg k.zero = k.zero := by
  rw [← k.zero_add (k.neg k.zero), k.add_right_neg]

private theorem nsmul_eq_rec (k : PrimeFieldData.{u}) (n : Nat) (x : k.Carrier) :
    nsmul k n x = Nat.rec k.zero (fun _ acc => k.add x acc) n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change k.add x (nsmul k m x) = k.add x (Nat.rec k.zero (fun _ acc => k.add x acc) m)
    rw [ih]

private theorem nsmul_char_p (k : PrimeFieldData.{u}) (x : k.Carrier) :
    nsmul k k.p x = k.zero := by
  rw [nsmul_eq_rec, k.char_p]

private theorem npow_eq_rec (k : PrimeFieldData.{u}) (n : Nat) (x : k.Carrier) :
    npow k n x = Nat.rec k.one (fun _ acc => k.mul x acc) n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change k.mul x (npow k m x) = k.mul x (Nat.rec k.one (fun _ acc => k.mul x acc) m)
    rw [ih]

private theorem npow_frob_id (k : PrimeFieldData.{u}) (x : k.Carrier) :
    npow k k.p x = x := by
  rw [npow_eq_rec, k.frob_id]

private theorem p1H0dR_ext {k : PrimeFieldData.{u}} {x y : P1H0dR k}
    (hf₀ : ∀ n, x.f₀ n = y.f₀ n) (hf₁ : ∀ n, x.f₁ n = y.f₁ n) : x = y := by
  cases x
  cases y
  have h0 : _ = _ := funext hf₀
  have h1 : _ = _ := funext hf₁
  cases h0
  cases h1
  rfl

private theorem frobH0_eq_id (k : PrimeFieldData.{u}) (x : P1H0dR k) :
    frobH0 k x = x := by
  apply p1H0dR_ext
  · intro n
    change (if n = 0 then npow k k.p (x.f₀ 0) else k.zero) = x.f₀ n
    by_cases h0 : n = 0
    · rw [if_pos h0, h0, npow_frob_id]
    · rw [if_neg h0]
      cases Int.lt_or_gt_of_ne h0 with
      | inl hlt => exact (x.hf₀ n hlt).symm
      | inr hgt => rw [x.glue n]; exact (x.hf₁ n hgt).symm
  · intro n
    change (if n = 0 then npow k k.p (x.f₁ 0) else k.zero) = x.f₁ n
    by_cases h0 : n = 0
    · rw [if_pos h0, h0, npow_frob_id]
    · rw [if_neg h0]
      cases Int.lt_or_gt_of_ne h0 with
      | inl hlt => rw [← x.glue n]; exact (x.hf₀ n hlt).symm
      | inr hgt => exact (x.hf₁ n hgt).symm

private theorem frobForm2_eq_zero (k : PrimeFieldData.{u}) (η : LaurentPoly k) :
    frobForm2 k η = fun _ => k.zero := by
  funext m
  unfold frobForm2
  split
  · exact nsmul_char_p k _
  · rfl

private theorem dTot1_neg_one (k : PrimeFieldData.{u}) (c : CechC1 k) :
    dTot1 k c (-1) = k.zero := by
  unfold dTot1 dLaurent
  have h0 : (-1 : Int) + 1 = 0 := rfl
  rw [h0]
  have hz : zsmul k 0 (c.h 0) = k.zero := rfl
  have h1 : c.ω₁ (-1) = k.zero := c.hω₁ (-1) (Int.le_refl (-1))
  have h2 : c.ω₀ (-1) = k.zero := c.hω₀ (-1) (by decide)
  rw [hz, h1, h2, neg_zero, k.add_zero, k.add_zero]

private def res0H2 (k : PrimeFieldData.{u}) : P1H2dR k → k.Carrier :=
  Quot.lift (fun η => η (-1)) (fun η₁ η₂ hrel => by
    rcases hrel with ⟨c, hc⟩
    rw [hc (-1), dTot1_neg_one k c, k.add_zero])

private def dtOverT (k : PrimeFieldData.{u}) : LaurentPoly k :=
  fun n => if n = -1 then k.one else k.zero

private theorem frobH2_results (k : PrimeFieldData.{u}) :
    ∃ F₂ : P1H2dR k → P1H2dR k,
      (∀ η : LaurentPoly k, F₂ (Quot.mk (P1H2Rel k) η) = Quot.mk (P1H2Rel k) (frobForm2 k η)) ∧
      (∀ α : P1H2dR k, F₂ α = Quot.mk (P1H2Rel k) (fun _ => k.zero)) ∧
      (∃ α : P1H2dR k, F₂ α ≠ α) := by
  refine ⟨fun _ => Quot.mk (P1H2Rel k) (fun _ => k.zero), ?_, ?_, ?_⟩
  · intro η
    rw [frobForm2_eq_zero k η]
  · intro _
    rfl
  · refine ⟨Quot.mk (P1H2Rel k) (dtOverT k), ?_⟩
    intro heq
    have hres := congrArg (res0H2 k) heq
    change k.zero = dtOverT k (-1) at hres
    unfold dtOverT at hres
    rw [if_pos rfl] at hres
    exact k.zero_ne_one hres

/-! ## Section 3: Concrete Prime-Field Witness $\mathbb{F}_2$ -/

private def F2 : PrimeFieldData.{0} where
  Carrier := Bool
  zero := false
  one := true
  add := xor
  neg := fun b => b
  mul := and
  zero_ne_one := by decide
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_zero := fun a => by cases a <;> rfl
  add_right_neg := fun a => by cases a <;> rfl
  p := 2
  p_pos := by decide
  char_p := fun x => by cases x <;> rfl
  frob_id := fun x => by cases x <;> rfl

end OMA.P_mo_362827

theorem OMA.solution : type_of% @OMA.S_mo_362827.main := by
  refine ⟨?_, ?_, Nonempty.intro OMA.P_mo_362827.F2⟩
  · intro A D
    refine ⟨⟨OMA.P_mo_362827.truncProj A D.Ω, OMA.P_mo_362827.frobIncl A D,
      OMA.P_mo_362827.frob_factors_degZero A D⟩, ?_⟩
    intro HH n
    exact ⟨⟨HH.map n (OMA.P_mo_362827.truncProj A D.Ω),
      HH.map n (OMA.P_mo_362827.frobIncl A D),
      OMA.P_mo_362827.cohom_frob_factors A D HH n⟩,
      OMA.P_mo_362827.cohom_frob_zero_of_zeroObj A D HH n⟩
  · intro k
    exact ⟨OMA.P_mo_362827.frobH0_eq_id k, OMA.P_mo_362827.frobH2_results k⟩
