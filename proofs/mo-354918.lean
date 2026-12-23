import OMAStatements.S_mo_354918
import Mathlib

namespace OMA_Helpers

noncomputable def P (p q c : ℂ) : ℂ := ∏' x : ℕ × ℕ, (1 - p ^ x.1 * q ^ x.2 * c)
noncomputable def T (q c : ℂ) : ℂ := ∏' k : ℕ, (1 - q ^ k * c)

lemma sumP {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) (c : ℂ) :
    Summable (fun x : ℕ × ℕ => ‖-(p ^ x.1 * q ^ x.2 * c)‖) := by
  have h := ((summable_geometric_of_lt_one (norm_nonneg p) hp).mul_of_nonneg
    (summable_geometric_of_lt_one (norm_nonneg q) hq)
    (fun _ => by positivity) (fun _ => by positivity)).mul_right ‖c‖
  simpa [norm_mul, norm_pow] using h

lemma sumT {q : ℂ} (hq : ‖q‖ < 1) (c : ℂ) :
    Summable (fun k : ℕ => ‖-(q ^ k * c)‖) := by
  have h := (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right ‖c‖
  simpa [norm_mul, norm_pow] using h

lemma multP {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) (c : ℂ) :
    Multipliable (fun x : ℕ × ℕ => (1 - p ^ x.1 * q ^ x.2 * c)) := by
  simpa only [sub_eq_add_neg] using multipliable_one_add_of_summable (sumP hp hq c)

lemma multT {q : ℂ} (hq : ‖q‖ < 1) (c : ℂ) :
    Multipliable (fun k : ℕ => (1 - q ^ k * c)) := by
  simpa only [sub_eq_add_neg] using multipliable_one_add_of_summable (sumT hq c)

lemma P_ne {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) (c : ℂ)
    (h : ∀ j k : ℕ, p ^ j * q ^ k * c ≠ 1) : P p q c ≠ 0 := by
  have := tprod_one_add_ne_zero_of_summable (f := fun x : ℕ × ℕ => -(p ^ x.1 * q ^ x.2 * c))
    (fun x => by
      rw [← sub_eq_add_neg]
      exact sub_ne_zero.2 (h x.1 x.2).symm) (sumP hp hq c)
  simpa only [P, sub_eq_add_neg] using this

lemma P_symm (p q c : ℂ) : P p q c = P q p c := by
  unfold P
  rw [← (Equiv.prodComm ℕ ℕ).tprod_eq]
  exact tprod_congr fun x => by simp [mul_comm]

lemma P_fib {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) (c : ℂ) :
    HasProd (fun j : ℕ => T q (p ^ j * c)) (P p q c) := by
  refine (multP hp hq c).hasProd.prod_fiberwise fun j => ?_
  have := (multT hq (p ^ j * c)).hasProd
  refine this.congr_fun ?_ |> id
  intro k
  ring

lemma P_split {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) (c : ℂ) :
    P p q c = T q c * P p q (p * c) := by
  have h1 := P_fib hp hq c
  have h2 := P_fib hp hq (p * c)
  have e : (fun j : ℕ => T q (p ^ j * (p * c))) = fun j : ℕ => T q (p ^ (j + 1) * c) := by
    funext j; congr 1; ring
  rw [e] at h2
  have := tprod_eq_zero_mul' (f := fun j : ℕ => T q (p ^ j * c)) h2.multipliable
  rw [h1.tprod_eq, h2.tprod_eq] at this
  simpa using this

lemma gam {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) (c d : ℂ)
    (h : ∀ j k : ℕ, p ^ j * q ^ k * d ≠ 1) :
    HasProd (fun x : ℕ × ℕ => (1 - p ^ x.1 * q ^ x.2 * c) / (1 - p ^ x.1 * q ^ x.2 * d))
      (P p q c / P p q d) :=
  (multP hp hq c).hasProd.div₀ (multP hp hq d).hasProd (P_ne hp hq d h)

lemma shift {p q u : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1)
    (h : ∀ j k : ℕ, p ^ j * q ^ k * u ≠ 1) :
    P p q (q * u⁻¹) / P p q (p * u) =
      (T q u * T q (q * u⁻¹)) * (P p q (p * q * u⁻¹) / P p q u) := by
  have h0 := P_ne hp hq u h
  have e1 := P_split hp hq u
  have e2 := P_split hp hq (q * u⁻¹)
  rw [← mul_assoc] at e2
  rw [e1] at h0
  have a := left_ne_zero_of_mul h0
  have b := right_ne_zero_of_mul h0
  rw [e2, e1]
  field_simp

noncomputable def E (w : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * w)

lemma E_add (a b : ℂ) : E (a + b) = E a * E b := by
  simp only [E, mul_add, Complex.exp_add]

lemma E_sub (a b : ℂ) : E (a - b) = E a * (E b)⁻¹ := by
  simp only [E, mul_sub, Complex.exp_sub, div_eq_mul_inv]

lemma E_nat (n : ℕ) (a : ℂ) : E ((n : ℂ) * a) = E a ^ n := by
  simp only [E, ← Complex.exp_nat_mul]
  congr 1; ring

lemma E_one : E 1 = 1 := by simp [E, Complex.exp_two_pi_mul_I]

lemma E_ne (a : ℂ) : E a ≠ 0 := Complex.exp_ne_zero _

lemma E_norm {a : ℂ} (h : 0 < a.im) : ‖E a‖ < 1 := by
  rw [E, Complex.norm_exp, Real.exp_lt_one_iff]
  simp
  positivity

lemma term (z τ σ : ℂ) : (fun x : ℕ × ℕ =>
    (1 - E (((x.1 + 1 : ℕ) : ℂ) * τ + ((x.2 + 1 : ℕ) : ℂ) * σ - z)) /
      (1 - E ((x.1 : ℂ) * τ + (x.2 : ℂ) * σ + z))) =
    fun x : ℕ × ℕ => (1 - E τ ^ x.1 * E σ ^ x.2 * (E τ * E σ * (E z)⁻¹)) /
      (1 - E τ ^ x.1 * E σ ^ x.2 * E z) := by
  funext x
  rw [E_sub, E_add, E_add, E_add, E_nat, E_nat, E_nat, E_nat]
  congr 2
  ring

lemma theta (z σ : ℂ) (hs : 0 < σ.im) :
    (∏' k : ℕ, (1 - E ((k : ℂ) * σ + z)) * (1 - E (((k + 1 : ℕ) : ℂ) * σ - z))) =
      T (E σ) (E z) * T (E σ) (E σ * (E z)⁻¹) := by
  unfold T
  rw [← (multT (E_norm hs) _).tprod_mul (multT (E_norm hs) _)]
  refine tprod_congr fun k => ?_
  rw [E_sub, E_add, E_nat, E_nat]
  congr 2
  ring

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_354918.main := by
  intro z τ σ ht hs hz e ellGamma theta0
  have hp := E_norm ht
  have hq := E_norm hs
  have h : ∀ j k : ℕ, E τ ^ j * E σ ^ k * E z ≠ 1 := by
    intro j k
    rw [← E_nat, ← E_nat, ← E_add, ← E_add]
    exact hz j k
  have h' : ∀ j k : ℕ, E σ ^ j * E τ ^ k * E z ≠ 1 := by
    intro j k
    rw [mul_comm (E σ ^ j)]
    exact h k j
  have G : ∀ w a b : ℂ, 0 < a.im → 0 < b.im → (∀ j k : ℕ, E a ^ j * E b ^ k * E w ≠ 1) →
      ellGamma w a b = P (E a) (E b) (E a * E b * (E w)⁻¹) / P (E a) (E b) (E w) := by
    intro w a b ha hb hw
    have := (gam (E_norm ha) (E_norm hb) (E a * E b * (E w)⁻¹) (E w) hw)
    rw [← term] at this
    exact this.tprod_eq
  have Θ : ∀ b : ℂ, 0 < b.im → theta0 z b = T (E b) (E z) * T (E b) (E b * (E z)⁻¹) :=
    fun b hb => theta z b hb
  have sym : ∀ w : ℂ, (∀ j k : ℕ, E τ ^ j * E σ ^ k * E w ≠ 1) →
      ellGamma w τ σ = ellGamma w σ τ := by
    intro w hw
    rw [G w τ σ ht hs hw, G w σ τ hs ht (fun j k => by
      rw [mul_comm (E σ ^ j)]; exact hw k j), P_symm, P_symm (E τ) (E σ) (E w), mul_comm (E τ)]
  have key : ∀ a b : ℂ, 0 < a.im → 0 < b.im → (∀ j k : ℕ, E a ^ j * E b ^ k * E z ≠ 1) →
      ellGamma (z + a) a b = theta0 z b * ellGamma z a b := by
    intro a b ha hb hw
    have hw' : ∀ j k : ℕ, E a ^ j * E b ^ k * E (z + a) ≠ 1 := by
      intro j k
      have := hw (j + 1) k
      rw [E_add]
      intro hh
      apply this
      rw [← hh]; ring
    rw [G _ a b ha hb hw', G z a b ha hb hw, Θ b hb, ← shift (E_norm ha) (E_norm hb) hw, E_add]
    have := E_ne a
    have := E_ne z
    congr 2
    · field_simp
    · ring
  refine ⟨?_, sym z h, ?_, key τ σ ht hs h, ?_⟩
  · have := (gam hp hq (E τ * E σ * (E z)⁻¹) (E z) h).multipliable
    rw [← term] at this
    exact this
  · have e1 : E (z + 1) = E z := by rw [E_add, E_one, mul_one]
    rw [G _ τ σ ht hs (by rw [e1]; exact h), G z τ σ ht hs h, e1]
  · rw [sym z h, ← key σ τ hs ht h', sym]
    intro j k
    have := h j (k + 1)
    rw [E_add]
    intro hh
    apply this
    rw [← hh]; ring
