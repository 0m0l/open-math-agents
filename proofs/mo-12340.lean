import OMAStatements.S_mo_12340
import Mathlib
-- Credit: @pankajarm

namespace OMA.X241w3E
open OMA.S_mo_12340

/-! Pillar 1 -/

theorem finSum_eq : ∀ {n : Nat} (f : Fin n → Int), finSum f = ∑ i, f i
  | 0, f => by simp [finSum]
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc, ← finSum_eq]
    rfl

theorem q1a {n m : Nat} (σ : SkewForm n)
    (Φ₁ Φ₂ : Fin m → Fin n → Fin n → Fin n → Int) (p q : Fin m) :
    thetaContract σ Φ₁ Φ₂ p q = -thetaContract σ Φ₁ Φ₂ q p := by
  simp only [thetaContract, finSum_eq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem q1b {n m : Nat} (σ : SkewForm n)
    (Φ₁ Φ₂ : Fin m → Fin n → Fin n → Fin n → Int) (p q : Fin m) :
    thetaContract σ Φ₁ Φ₂ p q = thetaContract σ Φ₂ Φ₁ p q := by
  simp only [thetaContract, finSum_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b2 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a3 _ => Finset.sum_congr rfl fun b3 _ => ?_
  rw [σ.skew b1 a1, σ.skew b2 a2, σ.skew b3 a3]
  ring

theorem q1c {n m : Nat} (σ : SkewForm n)
    (B₁ B₂ : Fin m → Fin n → Fin n → Int) (p q : Fin m) :
    bubbleContract σ B₁ B₂ p q = -bubbleContract σ B₂ B₁ p q := by
  simp only [bubbleContract, finSum_eq, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b2 _ => ?_
  rw [σ.skew b1 a1, σ.skew b2 a2]
  ring

theorem q1d {n m : Nat} (σ : SkewForm n)
    (B : Fin m → Fin n → Fin n → Int) (p q : Fin m) :
    bubbleContract σ B B p q = 0 := by
  have := q1c σ B B p q
  omega

def phi0 : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Int :=
  fun p i j k => if i = p ∧ j = p ∧ k = p then 1 else 0

theorem q1e : ∃ Φ₀ : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Int,
      IsSym3 Φ₀ ∧ thetaContract stdSymp2 Φ₀ Φ₀ ⟨0, by decide⟩ ⟨1, by decide⟩ ≠ 0 := by
  refine ⟨phi0, ?_, ?_⟩
  · intro p i j k
    unfold phi0
    constructor
    · by_cases h1 : i = p <;> by_cases h2 : j = p <;> simp [h1, h2]
    · by_cases h1 : j = p <;> by_cases h2 : k = p <;> simp [h1, h2]
  · decide

theorem pillar1 : Pillar1ThetaSymplecticContraction :=
  ⟨q1a, q1b, q1c, q1d, q1e⟩

/-! Group structure on forms -/

instance formZero (B : DolbeaultBicomplex) (p q : Nat) : Zero (B.Form p q) := ⟨B.zero⟩
instance formAdd (B : DolbeaultBicomplex) (p q : Nat) : Add (B.Form p q) := ⟨B.add⟩
instance formNeg (B : DolbeaultBicomplex) (p q : Nat) : Neg (B.Form p q) := ⟨B.neg⟩

instance formACG (B : DolbeaultBicomplex) (p q : Nat) : AddCommGroup (B.Form p q) where
  add_assoc := fun x y z => B.add_assoc x y z
  zero_add := fun x => B.zero_add x
  add_zero := fun x => by
    show B.add x B.zero = x
    rw [B.add_comm, B.zero_add]
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  neg_add_cancel := fun x => B.add_left_neg x
  add_comm := fun x y => B.add_comm x y

section grp
variable (B : DolbeaultBicomplex)

theorem hA {p q : Nat} (x y : B.Form p q) : B.add x y = x + y := rfl
theorem hN {p q : Nat} (x : B.Form p q) : B.neg x = -x := rfl
theorem hZ {p q : Nat} : (B.zero : B.Form p q) = 0 := rfl

def delH (p q : Nat) : B.Form p q →+ B.Form (p + 1) q :=
  AddMonoidHom.mk' B.del (fun x y => B.del_add x y)

def dbarH (p q : Nat) : B.Form p q →+ B.Form p (q + 1) :=
  AddMonoidHom.mk' B.dbar (fun x y => B.dbar_add x y)

theorem del_zero {p q : Nat} : B.del (0 : B.Form p q) = 0 := (delH B p q).map_zero
theorem dbar_zero {p q : Nat} : B.dbar (0 : B.Form p q) = 0 := (dbarH B p q).map_zero
theorem del_neg {p q : Nat} (x : B.Form p q) : B.del (-x) = -B.del x := (delH B p q).map_neg x
theorem dbar_neg {p q : Nat} (x : B.Form p q) : B.dbar (-x) = -B.dbar x :=
  (dbarH B p q).map_neg x
theorem del_add' {p q : Nat} (x y : B.Form p q) : B.del (x + y) = B.del x + B.del y :=
  B.del_add x y
theorem dbar_add' {p q : Nat} (x y : B.Form p q) : B.dbar (x + y) = B.dbar x + B.dbar y :=
  B.dbar_add x y
theorem dd {p q : Nat} (x : B.Form p q) : B.del (B.dbar x) = -B.dbar (B.del x) := by
  have := B.anticomm x
  rw [hA, hZ] at this
  exact eq_neg_of_add_eq_zero_left this
theorem dbar_sq' {p q : Nat} (x : B.Form p q) : B.dbar (B.dbar x) = 0 := B.dbar_sq x

end grp

/-! Pillar 2 -/

theorem pillar2 : Pillar2RozanskyWittenGaugeInvariance := by
  intro B P Φ hΦ
  have L : ∀ x y z, P.pair11 x (P.c1Add y z) = B.add (P.pair11 x y) (P.pair11 x z) := by
    intro x y z
    rw [P.pair11_symm, P.pair11_add_left, P.pair11_symm y x, P.pair11_symm z x]
  refine ⟨?_, fun Ψ => ⟨?_, ?_⟩⟩
  · unfold rwThetaForm
    rw [P.dbar_pair11, hΦ, P.pair12_zero_right]
    simp only [hA, hN, hZ]
    simp
  · rw [P.dbar1_add, hΦ, P.dbar1_dbar0, P.c2ZeroAdd]
  · unfold rwThetaForm rwTransgression
    rw [B.dbar_add, B.dbar_add, P.dbar_pair01, P.dbar_pair01, hΦ, P.dbar1_dbar0,
      P.pair02_zero_right, P.pair11_add_left, L, L, P.pair11_symm Φ (P.dbar0 Ψ)]
    simp only [hA, hN, hZ]
    abel

/-! Pillar 3 -/

theorem hasRep_iff (B : DolbeaultBicomplex) (ω : B.Form 0 2) (hω : B.dbar ω = B.zero) :
    HasDClosedRep B ω ↔ IsDelDbarExact12 B (B.del ω) := by
  unfold HasDClosedRep IsDClosed02 IsDelDbarExact12
  simp only [hA, hZ] at hω ⊢
  constructor
  · rintro ⟨η, h1, -⟩
    refine ⟨-η, ?_⟩
    rw [del_add'] at h1
    rw [dbar_neg, del_neg]
    exact (eq_neg_of_add_eq_zero_left h1).symm
  · rintro ⟨η, h⟩
    refine ⟨-η, ?_, ?_⟩
    · rw [del_add', dbar_neg, del_neg, h]
      exact add_neg_cancel _
    · rw [dbar_add', hω, dbar_sq', add_zero]

theorem dbar_del_zero (B : DolbeaultBicomplex) (ω : B.Form 0 2) (hω : B.dbar ω = B.zero) :
    B.dbar (B.del ω) = B.zero := by
  simp only [hZ] at hω ⊢
  have := dd B ω
  rw [hω, del_zero] at this
  exact neg_eq_zero.mp this.symm

theorem pillar3 : Pillar3DClosedObstructionTheory := by
  intro B
  have part : ∀ ω : B.Form 0 2, B.dbar ω = B.zero →
      (HasDClosedRep B ω ↔ IsDelDbarExact12 B (B.del ω)) ∧
      B.dbar (B.del ω) = B.zero ∧
      (∀ η : B.Form 0 1,
        IsDbarExact12 B (B.add (B.del (B.add ω (B.dbar η))) (B.neg (B.del ω)))) ∧
      (HasDClosedRep B ω → IsDbarExact12 B (B.del ω)) ∧
      (IsDelDbarExact12 B (B.del ω) ↔ ∃ η : B.Form 0 1, B.dbar (B.del η) = B.del ω) := by
    intro ω hω
    refine ⟨hasRep_iff B ω hω, dbar_del_zero B ω hω, ?_, ?_, ?_⟩
    · intro η
      refine ⟨-B.del η, ?_⟩
      simp only [hA, hN]
      rw [dbar_neg, del_add', dd]
      abel
    · intro h
      obtain ⟨η, hη⟩ := (hasRep_iff B ω hω).mp h
      refine ⟨-B.del η, ?_⟩
      rw [← hη, dd, dbar_neg]
    · constructor
      · rintro ⟨η, hη⟩
        refine ⟨-η, ?_⟩
        rw [← hη, dd, del_neg, dbar_neg]
      · rintro ⟨η, hη⟩
        refine ⟨-η, ?_⟩
        rw [← hη, dbar_neg, del_neg, dd, neg_neg]
  refine ⟨part, ?_⟩
  intro hB ω hω
  have h1 : IsDelDbarExact12 B (B.del ω) := hB _ (dbar_del_zero B ω hω) ⟨ω, rfl⟩
  have h2 := (hasRep_iff B ω hω).mpr h1
  exact ⟨h2, (part ω hω).2.2.2.1 h2⟩

/-! Pillar 4 -/

theorem pillar4 : Pillar4ConcreteObstructionWitnesses := by
  refine ⟨⟨(1 : Int), rfl, ?_, ?_⟩, ⟨(1 : Int), rfl, ⟨(1 : Int), rfl⟩, ?_⟩, ?_, ?_⟩
  · rintro ⟨γ, hγ⟩
    change (0 : Int) = 1 at hγ
    omega
  · rintro ⟨η, h1, -⟩
    change (1 : Int) + 0 = 0 at h1
    omega
  · rintro ⟨η, h1, -⟩
    change (1 : Int) + 0 = 0 at h1
    omega
  · intro α _ ⟨β, hβ⟩
    refine ⟨β, ?_⟩
    exact hβ
  · refine ⟨((1 : Int), (1 : Int)), rfl, ?_, ?_, ?_⟩
    · intro η h
      have := congrArg Prod.fst h
      change (0 : Int) = 1 at this
      omega
    · rintro ⟨h1, -⟩
      have := congrArg Prod.snd h1
      change (1 : Int) = 0 at this
      omega
    · refine ⟨((0 : Int), (-1 : Int)), ?_, ?_⟩
      · exact Prod.ext rfl (by change (1 : Int) + -1 = 0; omega)
      · rfl

/-! Final conjunct -/

theorem last : ∀ (B : DolbeaultBicomplex) (P : ThetaPairing B) (Φ : P.Curv1),
      P.dbar1 Φ = P.c2Zero →
      (∀ Ψ : P.Curv0,
        IsDClosed02 B (rwThetaForm P (P.c1Add Φ (P.dbar0 Ψ))) ↔
        B.dbar (B.del (rwTransgression P Ψ Φ)) = B.del (rwThetaForm P Φ)) ∧
      (¬ IsDelDbarExact12 B (B.del (rwThetaForm P Φ)) →
        ¬ ∃ Ψ : P.Curv0, IsDClosed02 B (rwThetaForm P (P.c1Add Φ (P.dbar0 Ψ)))) := by
  intro B P Φ hΦ
  have key : ∀ Ψ : P.Curv0,
      IsDClosed02 B (rwThetaForm P (P.c1Add Φ (P.dbar0 Ψ))) ↔
      B.dbar (B.del (rwTransgression P Ψ Φ)) = B.del (rwThetaForm P Φ) := by
    intro Ψ
    obtain ⟨h0, h2⟩ := pillar2 B P Φ hΦ
    obtain ⟨-, hEq⟩ := h2 Ψ
    unfold IsDClosed02
    rw [hEq]
    simp only [hA, hZ] at h0 ⊢
    rw [del_add', dbar_add', h0, dbar_sq', add_zero, dd]
    constructor
    · rintro ⟨h, -⟩
      exact (add_neg_eq_zero.mp h).symm
    · intro h
      exact ⟨add_neg_eq_zero.mpr h.symm, rfl⟩
  refine ⟨key, ?_⟩
  rintro hn ⟨Ψ, hΨ⟩
  apply hn
  have h := (key Ψ).mp hΨ
  refine ⟨-rwTransgression P Ψ Φ, ?_⟩
  rw [dbar_neg, del_neg, dd, neg_neg, h]

end OMA.X241w3E

theorem OMA.solution : type_of% @OMA.S_mo_12340.main :=
  ⟨OMA.X241w3E.pillar1, OMA.X241w3E.pillar2, OMA.X241w3E.pillar3, OMA.X241w3E.pillar4,
    OMA.X241w3E.last⟩
