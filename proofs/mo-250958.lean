import OMAStatements.S_mo_250958
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Tactic.Group

namespace OMA.P_mo_250958
open OMA.S_mo_250958

variable {G : Type} [Group G]

lemma bit_mul (g : G) (hg : g * g = 1) (a b : Bool) :
    bit g a * bit g b = bit g (xor a b) := by
  cases a <;> cases b <;> simp [bit, hg]

lemma bit_central (z : G) (hz : ∀ a, z * a = a * z) (c : Bool) (g : G) :
    bit z c * g = g * bit z c := by
  cases c <;> simp [bit, hz]

lemma lemB (z : G) (e : ℕ → G) (n : ℕ) (hzz : z * z = 1) (hz : ∀ a, z * a = a * z)
    (hanti : ∀ i j, i < j → j < n → e i * e j = z * (e j * e i)) (x : ℕ → Bool) (k : ℕ)
    (hk : k < n) : ∀ m, m ≤ k →
    word e x m * e k = bit z (total x m) * (e k * word e x m) := by
  intro m
  induction m with
  | zero => intro _; simp [word, total, bit]
  | succ m ih =>
    intro hm
    have ih' := ih (by omega)
    simp only [word, total]
    rw [mul_assoc, ih']
    cases hx : x m
    · simp [bit]
    · have hb : bit z (xor true (total x m)) = bit z (total x m) * z := by
        rw [Bool.xor_comm, ← bit_mul z hzz]; rfl
      rw [hb]
      have he : bit (e m) true = e m := if_pos rfl
      rw [he]
      rw [← mul_assoc (e m), ← bit_central z hz, mul_assoc, ← mul_assoc (e m) (e k),
        hanti m k (by omega) hk]
      simp only [mul_assoc]

lemma lemC (z : G) (e : ℕ → G) (n : ℕ) (hzz : z * z = 1) (hz : ∀ a, z * a = a * z)
    (hsq : ∀ i, i < n → e i * e i = 1)
    (hanti : ∀ i j, i < j → j < n → e i * e j = z * (e j * e i)) (x y : ℕ → Bool) :
    ∀ m, m ≤ n → word e x m * word e y m =
      bit z (whitney x y m) * word e (fun i => xor (x i) (y i)) m := by
  intro m
  induction m with
  | zero => intro _; simp [word, whitney, bit]
  | succ m ih =>
    intro hm
    have ih' := ih (by omega)
    have hcomm : word e x m * bit (e m) (y m) =
        bit z (total x m && y m) * (bit (e m) (y m) * word e x m) := by
      cases hy : y m
      · simp [bit]
      · simp only [bit, if_true, Bool.and_true]
        exact lemB z e n hzz hz hanti x m (by omega) m le_rfl
    simp only [word, whitney]
    calc bit (e m) (x m) * word e x m * (bit (e m) (y m) * word e y m)
        = bit (e m) (x m) * (word e x m * bit (e m) (y m)) * word e y m := by
          simp only [mul_assoc]
      _ = bit (e m) (x m) * (bit z (total x m && y m) * (bit (e m) (y m) * word e x m))
            * word e y m := by rw [hcomm]
      _ = bit z (total x m && y m) * (bit (e m) (x m) * bit (e m) (y m)) *
            (word e x m * word e y m) := by
          rw [← mul_assoc (bit (e m) (x m)), ← bit_central z hz]
          simp only [mul_assoc]
      _ = bit z (total x m && y m) * bit (e m) (xor (x m) (y m)) *
            (bit z (whitney x y m) * word e (fun i => xor (x i) (y i)) m) := by
          rw [bit_mul (e m) (hsq m (by omega)), ih']
      _ = bit z (xor (total x m && y m) (whitney x y m)) *
            (bit (e m) (xor (x m) (y m)) * word e (fun i => xor (x i) (y i)) m) := by
          rw [← bit_mul z hzz]
          rw [mul_assoc (bit z (total x m && y m)), ← mul_assoc (bit (e m) _),
            ← bit_central z hz]
          simp only [mul_assoc]

end OMA.P_mo_250958

open OMA.S_mo_250958 OMA.P_mo_250958 in
/-- Commuting e_n past word e x n costs z^(total x n) (anticommutation), giving by induction word x · word y = z^(whitney x y) · word (x ⊕ y); z is a central involution, so the bits combine by xor. -/
theorem OMA.solution : type_of% @OMA.S_mo_250958.main := by
  intro G _ z e n hzz hz hsq hanti x y a b c
  have hC := lemC z e n hzz hz hsq hanti x y n le_rfl
  calc bit z a * word e x n * (bit z b * word e y n)
      = (bit z a * bit z b) * (word e x n * word e y n) := by
        rw [mul_assoc (bit z a), ← mul_assoc (word e x n), ← bit_central z hz b]
        simp only [mul_assoc]
    _ = (bit z a * bit z b) * (bit z (whitney x y n) * word e (fun i => xor (x i) (y i)) n) := by
        rw [hC]
    _ = (bit z (xor (whitney x y n) (xor a (xor b c))) * bit z c) *
          word e (fun i => xor (x i) (y i)) n := by
        rw [← mul_assoc, bit_mul z hzz, bit_mul z hzz, bit_mul z hzz]
        congr 2
        cases whitney x y n <;> cases a <;> cases b <;> cases c <;> rfl
    _ = _ := by rw [mul_assoc]
