import OMAReductions.R_mo_218521_R1
import Mathlib
-- Credit: @LordMike

/-! Class at most 2: commutators `[x, a] = x⁻¹ a⁻¹ x a` are central and bilinear, so the
product of the conjugates is `x^p [x, b]`, and `x^p = [x, b]⁻¹` is central, giving
`[x, b]^p = [x^p, b] = 1`. -/

lemma mo218521_conj {G : Type} [Group G] (x a : G) : a⁻¹ * x * a = x * (x⁻¹ * a⁻¹ * x * a) := by
  group

lemma mo218521_right {G : Type} [Group G]
    (hc : ∀ x y z : G, x⁻¹ * y⁻¹ * x * y * z = z * (x⁻¹ * y⁻¹ * x * y)) (x a b : G) :
    x⁻¹ * (a * b)⁻¹ * x * (a * b) = (x⁻¹ * a⁻¹ * x * a) * (x⁻¹ * b⁻¹ * x * b) := by
  calc x⁻¹ * (a * b)⁻¹ * x * (a * b) = x⁻¹ * b⁻¹ * (a⁻¹ * x * a) * b := by group
    _ = x⁻¹ * b⁻¹ * (x * (x⁻¹ * a⁻¹ * x * a)) * b := by rw [mo218521_conj x a]
    _ = x⁻¹ * b⁻¹ * x * ((x⁻¹ * a⁻¹ * x * a) * b) := by group
    _ = x⁻¹ * b⁻¹ * x * (b * (x⁻¹ * a⁻¹ * x * a)) := by rw [hc x a b]
    _ = (x⁻¹ * b⁻¹ * x * b) * (x⁻¹ * a⁻¹ * x * a) := by group
    _ = (x⁻¹ * a⁻¹ * x * a) * (x⁻¹ * b⁻¹ * x * b) := (hc x a _).symm

lemma mo218521_left {G : Type} [Group G]
    (hc : ∀ x y z : G, x⁻¹ * y⁻¹ * x * y * z = z * (x⁻¹ * y⁻¹ * x * y)) (y x b : G) :
    (y * x)⁻¹ * b⁻¹ * (y * x) * b = (y⁻¹ * b⁻¹ * y * b) * (x⁻¹ * b⁻¹ * x * b) := by
  calc (y * x)⁻¹ * b⁻¹ * (y * x) * b = x⁻¹ * y⁻¹ * (b⁻¹ * y * b) * (b⁻¹ * x * b) := by group
    _ = x⁻¹ * y⁻¹ * (y * (y⁻¹ * b⁻¹ * y * b)) * (x * (x⁻¹ * b⁻¹ * x * b)) := by
        rw [mo218521_conj y b, mo218521_conj x b]
    _ = x⁻¹ * ((y⁻¹ * b⁻¹ * y * b) * x) * (x⁻¹ * b⁻¹ * x * b) := by group
    _ = x⁻¹ * (x * (y⁻¹ * b⁻¹ * y * b)) * (x⁻¹ * b⁻¹ * x * b) := by rw [hc y b x]
    _ = (y⁻¹ * b⁻¹ * y * b) * (x⁻¹ * b⁻¹ * x * b) := by group

lemma mo218521_pow {G : Type} [Group G]
    (hc : ∀ x y z : G, x⁻¹ * y⁻¹ * x * y * z = z * (x⁻¹ * y⁻¹ * x * y)) (x b : G) (n : ℕ) :
    (x ^ n)⁻¹ * b⁻¹ * x ^ n * b = (x⁻¹ * b⁻¹ * x * b) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mo218521_left hc, ih, pow_succ]

lemma mo218521_list {G : Type} [Group G]
    (hc : ∀ x y z : G, x⁻¹ * y⁻¹ * x * y * z = z * (x⁻¹ * y⁻¹ * x * y)) (x : G) (L : List G) :
    (L.map fun a => a⁻¹ * x * a).prod = x ^ L.length * (x⁻¹ * L.prod⁻¹ * x * L.prod) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, ih, List.prod_cons, mo218521_right hc, List.length_cons,
      mo218521_conj x a, pow_succ']
    have hz : ∀ z : G, (x⁻¹ * a⁻¹ * x * a) * z = z * (x⁻¹ * a⁻¹ * x * a) := hc x a
    calc x * (x⁻¹ * a⁻¹ * x * a) * (x ^ L.length * (x⁻¹ * L.prod⁻¹ * x * L.prod))
        = x * ((x⁻¹ * a⁻¹ * x * a) * x ^ L.length) * (x⁻¹ * L.prod⁻¹ * x * L.prod) := by group
      _ = x * (x ^ L.length * (x⁻¹ * a⁻¹ * x * a)) * (x⁻¹ * L.prod⁻¹ * x * L.prod) := by
          rw [hz]
      _ = x * x ^ L.length * ((x⁻¹ * a⁻¹ * x * a) * (x⁻¹ * L.prod⁻¹ * x * L.prod)) := by group

theorem OMA.solution : OMA.R_mo_218521_R1.H1 := by
  intro G _ _ hc p hp a ha x
  set b := (List.ofFn a).prod with hb
  have hprod : x ^ p * (x⁻¹ * b⁻¹ * x * b) = 1 := by
    have := ha x
    rw [show (List.ofFn fun i => (a i)⁻¹ * x * a i) = (List.ofFn a).map (fun c => c⁻¹ * x * c)
      from (List.map_ofFn (f := a) (g := fun c => c⁻¹ * x * c)).symm, mo218521_list hc, List.length_ofFn] at this
    exact this
  have hxp : x ^ p = (x⁻¹ * b⁻¹ * x * b)⁻¹ := eq_inv_of_mul_eq_one_left hprod
  have hcomm : x ^ p * b = b * x ^ p := by
    rw [hxp]
    have hcb : Commute (x⁻¹ * b⁻¹ * x * b) b := hc x b b
    exact hcb.inv_left.eq
  have h1 : (x⁻¹ * b⁻¹ * x * b) ^ p = 1 := by
    rw [← mo218521_pow hc x b p]
    calc (x ^ p)⁻¹ * b⁻¹ * x ^ p * b = (x ^ p)⁻¹ * b⁻¹ * (x ^ p * b) := by group
      _ = (x ^ p)⁻¹ * b⁻¹ * (b * x ^ p) := by rw [hcomm]
      _ = 1 := by group
  rw [sq, pow_mul, hxp, inv_pow, h1, inv_one]
