import OMAStatements.S_mo_250958
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_250958

theorem bit_mul {G : Type} [Group G] (z : G) (hz : z * z = 1) (a b : Bool) :
    bit z a * bit z b = bit z (xor a b) := by
  cases a <;> cases b <;> simp [bit, hz]

theorem bit_comm {G : Type} [Group G] (z : G) (hc : ∀ a, z * a = a * z) (b : Bool) (g : G) :
    bit z b * g = g * bit z b := by
  cases b <;> simp [bit, hc]

theorem bit_left {G : Type} [Group G] (z : G) (hc : ∀ a, z * a = a * z) (b : Bool) (g h : G) :
    g * (bit z b * h) = bit z b * (g * h) := by
  rw [← mul_assoc, ← bit_comm z hc, mul_assoc]

theorem commA {G : Type} [Group G] (z : G) (e : ℕ → G) (hz : z * z = 1)
    (hc : ∀ a, z * a = a * z) (x : ℕ → Bool) (k : ℕ)
    (hk : ∀ i, i < k → e i * e k = z * (e k * e i)) :
    ∀ m, m ≤ k → word e x m * e k = bit z (total x m) * (e k * word e x m) := by
  intro m
  induction m with
  | zero => intro _; simp [word, total, bit]
  | succ m ih =>
    intro hm
    have ih := ih (by omega)
    simp only [word, total]
    cases hx : x m
    · rw [show bit (e m) false = 1 from rfl, one_mul, Bool.false_xor]
      exact ih
    · rw [show bit (e m) true = e m from rfl, Bool.true_xor]
      rw [mul_assoc, ih, bit_left z hc, ← mul_assoc (e m), hk m (by omega)]
      cases total x m <;> simp [bit, hc, mul_assoc, ← mul_assoc z z, hz]

theorem mainB {G : Type} [Group G] (z : G) (e : ℕ → G) (n : ℕ) (hz : z * z = 1)
    (hc : ∀ a, z * a = a * z)
    (he : ∀ i, i < n → e i * e i = 1)
    (hij : ∀ i j, i < j → j < n → e i * e j = z * (e j * e i)) (x y : ℕ → Bool) :
    ∀ m, m ≤ n → word e x m * word e y m =
      bit z (whitney x y m) * word e (fun i => xor (x i) (y i)) m := by
  intro m
  induction m with
  | zero => intro _; simp [word, whitney, bit]
  | succ m ih =>
    intro hm
    have ih := ih (by omega)
    have hA := commA z e hz hc x m (fun i hi => hij i m hi (by omega)) m le_rfl
    have hbA : word e x m * bit (e m) (y m)
        = bit z (total x m && y m) * (bit (e m) (y m) * word e x m) := by
      cases y m
      · simp [bit]
      · simpa [bit] using hA
    have hee : bit (e m) (x m) * bit (e m) (y m) = bit (e m) (xor (x m) (y m)) := by
      cases x m <;> cases y m <;> simp [bit, he m (by omega)]
    simp only [word, whitney]
    rw [mul_assoc, ← mul_assoc (word e x m), hbA, mul_assoc, bit_left z hc,
      mul_assoc, ← mul_assoc (bit (e m) (x m)), hee, ih, bit_left z hc,
      ← mul_assoc (bit z _), bit_mul z hz]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_250958.main := by
  intro G _ z e n hz hc he hij x y a b c
  have hB := OMA_Helpers.mainB z e n hz hc he hij x y n le_rfl
  rw [← mul_assoc (OMA.S_mo_250958.bit z _), OMA_Helpers.bit_mul z hz,
    mul_assoc, OMA_Helpers.bit_left z hc, hB, ← mul_assoc, ← mul_assoc,
    OMA_Helpers.bit_mul z hz, OMA_Helpers.bit_mul z hz]
  congr 2
  cases a <;> cases b <;> cases c <;> cases OMA.S_mo_250958.whitney x y n <;> rfl
