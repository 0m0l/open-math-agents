import OMAStatements.S_mo_300649
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic

open WeierstrassCurve Polynomial
namespace Quartic
variable {k : Type*} [Field k] [IsAlgClosed k]

lemma roots (h : (4 : k) ≠ 0) :
    ∃ f : Fin 4 ↪ k, ∀ i, f i ^ 4 = -1 := by
  let : NeZero (↑(4 : ℕ) : k) := ⟨by simpa using h⟩
  obtain ⟨r, hr⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k 4
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (show 0 < 4 by decide)
  have hn : z ≠ 0 := by intro e; simp [e] at hz
  refine ⟨⟨fun i => r ^ i.val * z, fun i j e =>
    Fin.ext (hr.pow_inj i.isLt j.isLt (mul_right_cancel₀ hn e))⟩, ?_⟩
  intro i
  change (r ^ i.val * z) ^ 4 = _
  rw [mul_pow, pow_right_comm, hr.pow_eq_one, one_pow, one_mul, hz]

omit [IsAlgClosed k] in
lemma hasse (p : ℕ) (hp : p % 4 = 3) :
    ((X ^ 3 - X : k[X]) ^ ((p - 1) / 2)).coeff (p - 1) = 0 := by
  let n := (p - 1) / 2
  have he : p - 1 = n + n := by unfold n; omega
  have ho : ¬ 2 ∣ n := by unfold n; omega
  have e : (X ^ 3 - X : k[X]) ^ n = expand k 2 ((X - 1) ^ n) * X ^ n := by
    rw [map_pow, map_sub, expand_X, map_one, ← mul_pow]
    ring
  rw [e, he, coeff_mul_X_pow, coeff_expand (by decide : 0 < 2)]
  simp [ho]

lemma twist (a b q : k) (hq : q ≠ 0) :
    ∃ C : VariableChange k, C • (⟨0,0,0,a,b⟩ : WeierstrassCurve k) =
      ⟨0,0,0,a*q^2,b*q^3⟩ := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq q (show 0 < 2 by decide)
  have hn : r ≠ 0 := by intro e; simp [e] at hr; exact hq hr.symm
  refine ⟨⟨(Units.mk0 r hn)⁻¹,0,0,0⟩, ?_⟩
  ext <;> simp [variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, ← hr] <;> ring

omit [IsAlgClosed k] in
lemma split4 (h : (2 : k) ≠ 0) (z : k) (hz : z^4 = -1) (y w : k) :
    (z*y+w)^4 + y^4 = w*(4*(z*y+w/2)^3 + (z*y+w/2)*w^2) := by
  field_simp
  linear_combination 8*y^4 * hz

noncomputable def pencil (u : k) : WeierstrassCurve k :=
  ⟨0, -12*u^6, 0, 48*u^3*(u^9-u), -64*(u^9-u)^2⟩

omit [IsAlgClosed k] in
lemma disc (u : k) : (pencil u).Δ = -1769472*u^4*(u^8-1)^2 := by
  simp only [Δ, b₈, b₂, b₄, b₆, pencil]
  ring

omit [IsAlgClosed k] in
lemma fiber (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0)
    (u : k) (hu : u ≠ 0) (hv : u^8 ≠ 1) :
    ∃ h : (pencil u).IsElliptic,
      @WeierstrassCurve.j k _ (pencil u) h = -6912*u^8/(u^8-1)^2 := by
  have hn : (1769472 : k) ≠ 0 := by
    rw [show (1769472 : k) = 2^16*3^3 by ring]
    exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  have he := sub_ne_zero.mpr hv
  refine ⟨⟨isUnit_iff_ne_zero.mpr ?_⟩, ?_⟩
  · rw [disc]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hn) (pow_ne_zero _ hu)) (pow_ne_zero _ he)
  · rw [WeierstrassCurve.j, Units.inv_mul_eq_iff_eq_mul, coe_Δ', disc]
    simp only [c₄, b₂, b₄, pencil]
    field_simp
    ring

omit [IsAlgClosed k] in
lemma chart (u t w : k) (hs : t+u^3 ≠ 0)
    (e : 4*t^3+t*w^2+4*u+u^3*w^2 = 0) :
    let x := 4*(u^9-u)*(t+u^3)⁻¹
    let y := 4*(u^9-u)*w*(t+u^3)⁻¹
    y^2 = x^3 + (pencil u).a₂*x^2 + (pencil u).a₄*x + (pencil u).a₆ := by
  simp only [pencil]
  field_simp
  linear_combination 16*(u^9-u)^2 * e

end Quartic

open Quartic

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_300649.main := by
  intro k _ _ p hp _ hm
  have h2 : (2 : k) ≠ 0 := by
    have h : ¬ p ∣ 2 := fun hd => by
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
    simpa using mt (CharP.cast_eq_zero_iff k p 2).mp h
  have h4 : (4 : k) ≠ 0 := by
    rw [show (4 : k) = 2^2 by ring]
    exact pow_ne_zero _ h2
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x y z t
    simp [h4]
  · obtain ⟨f, hf⟩ := Quartic.roots h4
    refine ⟨f, hf, ?_⟩
    intro a b s w
    simp only [mul_pow, hf]
    constructor
    · ring
    constructor <;> ring
  · intro z hz
    refine ⟨?_, chart, disc, ?_, ?_⟩
    · intro u y v t
      let w := v - z*t
      have hv : z*t + w = v := by unfold w; ring
      have ht := split4 h2 z hz t w
      rw [hv] at ht
      dsimp only
      rw [split4 h2 z hz y (u*(v-z*t)), add_assoc, ht]
      unfold w
      ring
    · intro hp3
      have h3 : (3 : k) ≠ 0 := by
        have h : ¬ p ∣ 3 := fun hd => by
          have := Nat.le_of_dvd (by decide : 0 < 3) hd
          omega
        simpa using mt (CharP.cast_eq_zero_iff k p 3).mp h
      refine ⟨fiber h2 h3, ?_⟩
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (2 : k) (show 0 < 8 by decide)
      obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (show 0 < 8 by decide)
      have hx0 : x ≠ 0 := by intro e; rw [e, zero_pow (by decide)] at hx; exact h2 hx.symm
      have hy0 : y ≠ 0 := by intro e; simp [e] at hy
      obtain ⟨hxE, jx⟩ := fiber h2 h3 x hx0 (by rw [hx]; exact fun e => one_ne_zero (α := k) (by linear_combination e))
      obtain ⟨hyE, jy⟩ := fiber h2 h3 y hy0 (by rw [hy]; exact fun e => h2 (by linear_combination -e))
      refine ⟨x, y, hxE, hyE, ?_⟩
      change (pencil x).j ≠ (pencil y).j
      rw [jx, jy, hx, hy]
      intro e
      rw [div_eq_div_iff (pow_ne_zero _ (show (2 : k)-1 ≠ 0 by rw [show (2 : k)-1 = 1 by ring]; exact one_ne_zero))
        (pow_ne_zero _ (show (-1 : k)-1 ≠ 0 by rw [show (-1 : k)-1 = -2 by ring]; exact neg_ne_zero.mpr h2))] at e
      apply mul_ne_zero (pow_ne_zero 8 h2) (pow_ne_zero 5 h3)
      linear_combination -e
    · intro h u
      subst p
      have h3 : (3 : k) = 0 := by simpa using CharP.cast_eq_zero k 3
      change (pencil u).Δ = 0
      rw [disc, show (1769472 : k) = 2^16*3^3 by ring, h3]
      ring
  · intro E₀ W
    have hd (u : k) : (W u).Δ = 64*(u^3-u)^6 := by
      simp only [W, Δ, b₈, b₂, b₄, b₆]
      ring
    refine ⟨hd, ?_, hasse p hm⟩
    intro u hu
    have hn : (64 : k) ≠ 0 := by
      rw [show (64 : k) = 2^6 by ring]
      exact pow_ne_zero _ h2
    have he : (W u).IsElliptic :=
      ⟨isUnit_iff_ne_zero.mpr (by rw [hd]; exact mul_ne_zero hn (pow_ne_zero _ hu))⟩
    refine ⟨he, ?_, ?_⟩
    · rw [WeierstrassCurve.j, Units.inv_mul_eq_iff_eq_mul, coe_Δ', hd]
      simp only [W, c₄, b₂, b₄]
      ring
    · simpa [E₀, W] using twist (-1) 0 _ hu
  · intro a b Q W₀ W h₀
    refine ⟨?_, ?_, ?_⟩
    · intro u
      simp only [W, W₀, Δ, b₈, b₂, b₄, b₆]
      ring
    · intro u hu
      obtain ⟨C, hc⟩ := twist a b _ hu
      change C • W₀ = W u at hc
      rw [← hc]
      exact ⟨inferInstance, by rw [variableChange_j], C, rfl⟩
    · intro u x v w hv hw
      simp only [W, mul_pow, hv, hw]
      ring
