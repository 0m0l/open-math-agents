import OMAStatements.S_mo_466874

-- Credit: @bigdegenenergy

namespace OMA.R_mo_466874_R1

open OMA.S_mo_466874

universe u v

open Ordinal

/-- A first-order separator, using only element variables. In `Formula n 0`,
`allSet` is ruled out in this fragment by the explicit constructor closure test. -/
def H1 : Prop :=
  ∀ α β : Ordinal.{0}, α < β → α < Ordinal.omega0 ^ (2 : Ordinal.{0}) →
    ∃ φ : Formula 0 0,
      (∀ (P : ∀ n, Formula n 0 → Prop),
        (∀ n (i j : Fin n), P n (.equal i j)) →
        (∀ n (i j : Fin n), P n (.less i j)) →
        (∀ n (p : Formula n 0), P n p → P n (.neg p)) →
        (∀ n (p q : Formula n 0), P n p → P n q → P n (.conj p q)) →
        (∀ n (p : Formula (n + 1) 0), P (n + 1) p → P n (.allElem p)) → P 0 φ) ∧
      φ.holds (A := α.ToType) Fin.elim0 Fin.elim0 ∧
      ¬ φ.holds (A := β.ToType) Fin.elim0 Fin.elim0

/-- The collision at the two proposed endpoints. -/
def H2 : Prop :=
  MonadicEquivalent omegaToOmega.{0} (omegaToOmega * 2)

/-- In the upper range, all non-endpoint pairs admit a separator. -/
def H3 : Prop :=
  ∀ α β : Ordinal.{0}, Ordinal.omega0 ^ (2 : Ordinal.{0}) ≤ α → α < β →
    β ≤ omegaToOmega * 2 → (α ≠ omegaToOmega ∨ β ≠ omegaToOmega * 2) →
    ¬ MonadicEquivalent α β

lemma smallUniverse : H1 → H2 → H3 →
    MonadicEquivalent omegaToOmega.{0} (omegaToOmega * 2) ∧
      ∀ α β : Ordinal.{0}, α < β → β ≤ omegaToOmega * 2 → MonadicEquivalent α β →
        α = omegaToOmega ∧ β = omegaToOmega * 2 := by
  classical
  intro small collision large
  refine ⟨collision, ?_⟩
  intro α β hlt hbound hequiv
  by_cases hsmall : α < Ordinal.omega0 ^ (2 : Ordinal.{0})
  · obtain ⟨φ, _, hα, hnβ⟩ := small α β hlt hsmall
    exact (hnβ ((hequiv φ).mp hα)).elim
  · by_contra hpair
    have hexcl : α ≠ omegaToOmega ∨ β ≠ omegaToOmega * 2 := by
      by_cases hα : α = omegaToOmega
      · exact Or.inr (fun hβ => hpair ⟨hα, hβ⟩)
      · exact Or.inl hα
    exact large α β (le_of_not_gt hsmall) hlt hbound hexcl hequiv

private theorem transport {A : Type u} {B : Type v} [LT A] [LT B]
    (e : (fun a b : A => a < b) ≃r (fun a b : B => a < b))
    {n m : ℕ} (φ : Formula n m) :
    ∀ (xs : Fin n → A) (ys : Fin m → Set B),
      φ.holds xs (fun i => e ⁻¹' ys i) ↔ φ.holds (fun i => e (xs i)) ys := by
  induction φ with
  | equal i j =>
    intro xs ys
    exact e.injective.eq_iff.symm
  | less i j =>
    intro xs ys
    exact e.map_rel_iff.symm
  | member i j => intros; rfl
  | neg φ ih =>
    intro xs ys
    exact not_congr (ih xs ys)
  | conj φ ψ ihφ ihψ =>
    intro xs ys
    exact and_congr (ihφ xs ys) (ihψ xs ys)
  | allElem φ ih =>
    intro xs ys
    simp only [Formula.holds]
    have hc (a : A) : (fun i => e (Fin.cases a xs i)) = Fin.cases (e a) (fun i => e (xs i)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    constructor
    · intro h b
      obtain ⟨a, rfl⟩ := e.surjective b
      rw [← hc]
      exact (ih _ _).mp (h a)
    · intro h a
      apply (ih _ _).mpr
      rw [hc]
      exact h (e a)
  | allSet φ ih =>
    intro xs ys
    simp only [Formula.holds]
    have hc (S : Set B) : (fun i => e ⁻¹' Fin.cases S ys i) =
        Fin.cases (e ⁻¹' S) (fun i => e ⁻¹' ys i) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    constructor
    · intro h S
      exact (ih xs (Fin.cases S ys)).mp (hc S ▸ h (e ⁻¹' S))
    · intro h T
      let S : Set B := e.symm ⁻¹' T
      have hS : e ⁻¹' S = T := by
        ext a
        change e.symm (e a) ∈ T ↔ a ∈ T
        rw [e.symm_apply_apply]
      have hh := (ih xs (Fin.cases S ys)).mpr (h S)
      rwa [hc S, hS] at hh

private theorem holds_lift (a : Ordinal.{0}) (φ : Formula 0 0) :
    φ.holds (A := a.ToType) Fin.elim0 Fin.elim0 ↔
    φ.holds (A := (Ordinal.lift.{u} a).ToType) Fin.elim0 Fin.elim0 := by
  have h : Nonempty ((fun x y : a.ToType => x < y) ≃r
      (fun x y : (Ordinal.lift.{u} a).ToType => x < y)) := by
    apply (Ordinal.lift_type_eq.{0,u,0}).mp
    change Ordinal.lift.{u} (typeLT a.ToType) =
      Ordinal.lift.{0} (typeLT (Ordinal.lift.{u} a).ToType)
    simp [Ordinal.type_toType]
  obtain ⟨e⟩ := h
  have hx : (fun i : Fin 0 => e (Fin.elim0 i)) = Fin.elim0 := by
    funext i; exact Fin.elim0 i
  have hy : (fun i : Fin 0 => e ⁻¹' Fin.elim0 i) = Fin.elim0 := by
    funext i; exact Fin.elim0 i
  simpa only [hx, hy] using transport e φ Fin.elim0 Fin.elim0

private theorem equivalent_lift (a b : Ordinal.{0}) :
    MonadicEquivalent (Ordinal.lift.{u} a) (Ordinal.lift.{u} b) ↔
      MonadicEquivalent a b := by
  constructor
  · intro h φ
    exact (holds_lift.{u} a φ).trans ((h φ).trans (holds_lift.{u} b φ).symm)
  · intro h φ
    exact (holds_lift.{u} a φ).symm.trans ((h φ).trans (holds_lift.{u} b φ))

private theorem lift_omega_pow_nat (n : ℕ) :
    Ordinal.lift.{u} (Ordinal.omega0.{0} ^ n) = Ordinal.omega0.{u} ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, Ordinal.lift_mul, ih]

private theorem lift_endpoint : Ordinal.lift.{u} omegaToOmega.{0} = omegaToOmega.{u} := by
  have h0 : (⨆ n : ℕ, Ordinal.omega0.{0} ^ n) = omegaToOmega.{0} :=
    Ordinal.iSup_pow_natCast Ordinal.omega0_pos
  have hu : (⨆ n : ℕ, Ordinal.omega0.{u} ^ n) = omegaToOmega.{u} :=
    Ordinal.iSup_pow_natCast Ordinal.omega0_pos
  apply le_antisymm
  · by_contra! h
    obtain ⟨a, ha, he⟩ := Ordinal.lt_lift_iff.mp h
    rw [← h0] at ha
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp ha
    have hl := Ordinal.lift_lt.{u,0}.mpr hn
    rw [he, lift_omega_pow_nat] at hl
    exact hl.not_ge (hu ▸ Ordinal.le_iSup (fun n : ℕ => Ordinal.omega0.{u} ^ n) n)
  · rw [← hu]
    apply Ordinal.iSup_le_iff.mpr
    intro n
    rw [← lift_omega_pow_nat.{u}]
    exact Ordinal.lift_le.mpr (h0 ▸ Ordinal.le_iSup (fun n : ℕ => Ordinal.omega0.{0} ^ n) n)

private theorem lift_double_endpoint :
    Ordinal.lift.{u} (omegaToOmega.{0} * 2) = omegaToOmega.{u} * 2 := by
  simp [Ordinal.lift_mul, lift_endpoint]

private theorem extendUniverse (h : MonadicEquivalent omegaToOmega.{0} (omegaToOmega * 2) ∧
      ∀ α β : Ordinal.{0}, α < β → β ≤ omegaToOmega * 2 → MonadicEquivalent α β →
        α = omegaToOmega ∧ β = omegaToOmega * 2) :
    MonadicEquivalent omegaToOmega.{u} (omegaToOmega * 2) ∧
      ∀ α β : Ordinal.{u}, α < β → β ≤ omegaToOmega * 2 → MonadicEquivalent α β →
        α = omegaToOmega ∧ β = omegaToOmega * 2 := by
  refine ⟨?_, ?_⟩
  · rw [← lift_double_endpoint, ← lift_endpoint]
    exact (equivalent_lift _ _).mpr h.1
  · intro α β hab hb he
    rw [← lift_double_endpoint] at hb
    obtain ⟨b, hbb, rfl⟩ := Ordinal.le_lift_iff.mp hb
    obtain ⟨a, haa, rfl⟩ := Ordinal.lt_lift_iff.mp hab
    obtain ⟨rfl, rfl⟩ := h.2 a b haa hbb ((equivalent_lift _ _).mp he)
    exact ⟨lift_endpoint, lift_double_endpoint⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_466874.main := by
  intro h1 h2 h3
  exact extendUniverse (smallUniverse h1 h2 h3)

end OMA.R_mo_466874_R1
