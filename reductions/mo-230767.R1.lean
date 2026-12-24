import OMAStatements.S_mo_230767
import Mathlib

/-! Splitting subspaces over finite fields (MathOverflow 230767).
Normalize the subspace by a nonzero member. In dimension two a bounded-degree
rational function witnessing an element outside the quadratic subfield gives
a kernel vector explicitly. For the higher-dimensional case it suffices to
produce one vanishing polynomial over the normalized coefficient space.
The rational-function obstruction was observed in MathOverflow answer 230824.
-/
namespace OMA.R_mo_230767_R1

private theorem quadratic_relation {K : Type} [Field K] {R S : Subfield K} (rs : R ≤ S)
    {m : ℕ} (U : Submodule R K) (one : (1 : K) ∈ U) {t θ : K} (ht : t ∈ U) (outside : t ∉ S)
    (p q : Fin m → R) (den : (∑ i, (q i : K) * θ ^ (i : ℕ)) ≠ 0)
    (value : (∑ i, (p i : K) * θ ^ (i : ℕ)) = t * (∑ i, (q i : K) * θ ^ (i : ℕ))) :
    ∃ w : Fin m → U, w ≠ 0 ∧ ∑ i, (w i : K) * θ ^ (i : ℕ) = 0 := by
  classical
  let w (i : Fin m) : U := ⟨(p i : K) - (q i : K) * t, U.sub_mem
    (by simpa only [mul_one] using (show (p i : K) * 1 ∈ U from U.smul_mem (p i) one)) (U.smul_mem (q i) ht)⟩
  refine ⟨w, ?_, ?_⟩
  · intro zero
    apply den
    have coeff (i : Fin m) : q i = 0 := by
      by_contra hn
      have hn' : (q i : K) ≠ 0 := by exact_mod_cast hn
      have e : (p i : K) - (q i : K) * t = 0 := congrArg Subtype.val (congrFun zero i)
      have eq : t = (p i : K) / (q i : K) := by
        apply (eq_div_iff hn').mpr
        rw [mul_comm]; exact (sub_eq_zero.mp e).symm
      exact outside (eq ▸ S.div_mem (rs (p i).property) (rs (q i).property))
    simp [coeff]
  · change ∑ i, ((p i : K) - (q i : K)*t) * θ ^ (i : ℕ) = 0
    simp_rw [sub_mul, mul_right_comm (q _ : K) t, mul_comm _ t]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    exact sub_eq_zero.mpr value

/-- Cover elements outside the quadratic subfield by low-degree rational functions
evaluated at primitive elements. Each numerator and denominator has degree below m. -/
def H1 : Prop := ∀ (K : Type) [Field K] [Fintype K] (R S : Subfield K), R ≤ S →
    Nat.card S = Nat.card R ^ 2 → ∀ m : ℕ, Nat.card K = Nat.card S ^ m →
    ∀ t : K, t ∉ S → ∃ θ : K, orderOf θ = Fintype.card K - 1 ∧
      ∃ p q : Fin m → R, (∑ i, (q i : K) * θ ^ (i : ℕ)) ≠ 0 ∧ (∑ i, (p i : K) * θ ^ (i : ℕ)) = t * (∑ i, (q i : K) * θ ^ (i : ℕ))

/-- In the remaining dimensions, exhibit one nonzero relation in the normalized
space. Only spaces containing one and an element outside S need be considered. -/
def H2 : Prop := ∀ (K : Type) [Field K] [Fintype K] (R S : Subfield K), R ≤ S →
    Nat.card R ≠ Nat.card S → Nat.card S ≠ Nat.card R ^ 2 →
    ∀ m : ℕ, Nat.card K = Nat.card S ^ m → ∀ U : Submodule R K,
    Nat.card U = Nat.card S → (1 : K) ∈ U → (∃ t ∈ U, t ∉ S) →
    ∃ θ : K, orderOf θ = Fintype.card K - 1 ∧
      ∃ w : Fin m → U, w ≠ 0 ∧ ∑ i, (w i : K) * θ ^ (i : ℕ) = 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_230767.main := by
  classical
  intro h1 h2 K _ _ R S rs m size W hw split
  let : Fintype W := Fintype.ofFinite W
  let : Fintype S := Fintype.ofFinite S
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← Nat.card_eq_fintype_card, hw, Nat.card_eq_fintype_card]; exact Fintype.one_lt_card)
  obtain ⟨u, hu⟩ := exists_ne (0 : W)
  let a : K := u
  have ha : a ≠ 0 := fun eq => hu (Subtype.ext eq)
  let U : Submodule R K := {
    carrier := {x | a * x ∈ W}
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy
      change a * (x+y) ∈ W
      rw [mul_add]
      exact W.add_mem hx hy
    smul_mem' := by
      intro r x hx
      change a * ((r : K) * x) ∈ W
      rw [mul_left_comm]
      exact W.smul_mem r hx }
  let e : U ≃ W := {
    toFun x := ⟨a * x, x.property⟩
    invFun w := ⟨a⁻¹ * w, by change a * (a⁻¹ * (w : K)) ∈ W; rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]; exact w.property⟩
    left_inv x := by ext; simp [ha]
    right_inv x := by ext; simp [ha] }
  have uc : Nat.card U = Nat.card S := (Nat.card_congr e).trans hw
  have one : (1 : K) ∈ U := by change a * 1 ∈ W; rw [mul_one]; exact u.property
  have contained : ∀ t ∈ U, t ∈ S := by
    intro t ht
    by_contra outside
    by_cases base : Nat.card R = Nat.card S
    · let f : R → U := fun r => ⟨r, by simpa only [mul_one] using (show (r : K) * 1 ∈ U from U.smul_mem r one)⟩
      have onto := ((Nat.bijective_iff_injective_and_card f).mpr
        ⟨fun _ _ eq => Subtype.ext (congrArg (fun z : U => (z : K)) eq), base.trans uc.symm⟩).2
      obtain ⟨r, he⟩ := onto ⟨t, ht⟩
      have eq : (r : K) = t := congrArg (fun z : U => (z : K)) he
      exact outside (eq ▸ rs r.property)
    have bad : ∃ θ : K, orderOf θ = Fintype.card K - 1 ∧
        ∃ w : Fin m → U, w ≠ 0 ∧ ∑ i, (w i : K)*θ^(i : ℕ) = 0 := by
      by_cases two : Nat.card S = Nat.card R ^ 2
      · obtain ⟨θ, prim, p, q, den, value⟩ := h1 K R S rs two m size t outside
        exact ⟨θ, prim, quadratic_relation rs U one ht outside p q den value⟩
      · exact h2 K R S rs base two m size U uc one ⟨t,ht,outside⟩
    obtain ⟨θ,prim,w,nz,vanish⟩ := bad
    have zero : (fun i => e (w i)) = (0 : Fin m → W) := by
      apply (split θ prim).1
      change (∑ i, (a * (w i : K)) * θ^(i : ℕ)) = ∑ i : Fin m, (0 : K) * θ^(i : ℕ)
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, vanish]; simp
    apply nz
    funext i
    apply e.injective
    apply Subtype.ext
    have eq : a * (w i : K) = 0 := congrArg (fun z : W => (z : K)) (congrFun zero i)
    change a * (w i : K) = a * 0
    rw [eq, mul_zero]
  let incl : U → S := fun t => ⟨t, contained t t.property⟩
  have onto := ((Nat.bijective_iff_injective_and_card incl).mpr
    ⟨fun _ _ eq => Subtype.ext (congrArg (fun z : S => (z : K)) eq), uc⟩).2
  refine ⟨a, Set.ext fun x => ?_⟩
  constructor
  · intro hx
    let t := e.symm ⟨x,hx⟩
    exact ⟨t, contained t t.property, (congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)).symm⟩
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨t,hit⟩ := onto ⟨s,hs⟩
    have eq : (t : K) = s := congrArg Subtype.val hit
    rw [← eq]
    exact t.property

end OMA.R_mo_230767_R1
