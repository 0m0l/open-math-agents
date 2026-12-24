import OMAReductions.R_Erdos1107_erdos_1107_variants_two_R2_H2_R1_H1_R1

-- Reduction Erdos1107.erdos_1107.variants.two.R2.H2.R1.H1.R1.H2.R1 of step Erdos1107.erdos_1107.variants.two.R2.H2.R1.H1.R1.H2
-- Credit: @gjervis-max

namespace OMA.R_Erdos1107_erdos_1107_variants_two_R2_H2_R1_H1_R1_H2_R1

/- Local balance and an analytic input for arbitrary balanced weights.
For H1, modulo 25 each relevant shell has 600 points, 40 with last
coordinate zero. Lift at 5 by nonsingularity and use CRT away from 5.
For H2, restrict the theta series to norms divisible by 5 exactly once.
Unit invariance gives level 2500 on Gamma0 via Kane and Kim, Prop. 2.3
(doi:10.1007/s00029-025-01110-0). Balance kills the leading term at
each rational cusp by grouping modulo a multiple of its denominator
and 25. Outside unary support use Waibel, arXiv:1706.09320, Thm. 1
with k = 3 and v = 1, since 13/28 < 7/15. These are proof plans only. -/

theorem count (l : List (Int × Int × Int)) :
    (l.map (fun v : Int × Int × Int => (1 : Int) - 15*(if 25 ∣ v.2.2 then 1 else 0))).sum =
      (l.length : Int) - 15*((l.filter fun v => decide (25 ∣ v.2.2)).length : Int) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons, ih]
    by_cases h : 25 ∣ v.2.2 <;> simp only [h, if_true, if_false, decide_true, decide_false, Bool.false_eq_true, List.length_cons] <;> omega

theorem oddSquares (a : Nat) : a^2 % 8 = 0 ∨ a^2 % 8 = 1 ∨ a^2 % 8 = 4 := by
  rw [Nat.pow_two, Nat.mul_mod]
  have h : ∀ r : Fin 8, r.val*r.val%8 = 0 ∨ r.val*r.val%8 = 1 ∨ r.val*r.val%8 = 4 := by decide
  exact h ⟨a%8, Nat.mod_lt _ (by decide)⟩

/- All unary theta series allowed at level 2500 miss this progression. -/
set_option maxRecDepth 4096 in
theorem noUnary (m d r : Nat) (hm : m % 8 = 3) (hd : 4*d ∣ 2500) : m ≠ d*r^2 := by
  have h : d ∣ 625 := by
    obtain ⟨k,hk⟩ := hd
    rw [Nat.mul_assoc] at hk
    exact ⟨k, by omega⟩
  have hr : d%8 = 1 ∨ d%8 = 5 := by
    have e : ∀ i : Fin 626, i.val ∣ 625 → i.val%8 = 1 ∨ i.val%8 = 5 := by decide
    exact e ⟨d,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h)⟩ h
  intro he
  rw [he,Nat.mul_mod] at hm
  rcases hr with hd|hd <;> rcases oddSquares r with ha|ha|ha <;>
    rw [hd,ha] at hm <;> contradiction

theorem absorb (m b K : Nat) (hk : K^32 ≤ m)
    (hb : b^15 ≤ K*m^7) : b^32 ≤ m^15 := by
  have h : (b^32)^15 ≤ (m^15)^15 := by
    calc
      (b^32)^15 = (b^15)^32 := by rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm 32 15]
      _ ≤ (K*m^7)^32 := Nat.pow_le_pow_left hb _
      _ = K^32 * m^224 := by rw [Nat.mul_pow,← Nat.pow_mul]
      _ ≤ m^1 * m^224 := Nat.mul_le_mul_right _ (by simpa using hk)
      _ = (m^15)^15 := by rw [← Nat.pow_add,← Nat.pow_mul]
  exact Nat.le_of_not_lt fun h' => Nat.not_lt_of_ge h (Nat.pow_lt_pow_left h' (by decide))

def H1 : Prop :=
  let w := fun v : Int × Int × Int => (1 : Int) - 15*(if 25 ∣ v.2.2 then 1 else 0)
  ∀ N : Nat, 0 < N → 25 ∣ N → ∀ r : Int, 5 ∣ r → ¬ 25 ∣ r →
    let l := (List.range N).map Int.ofNat
    let cube := l.flatMap fun a => l.flatMap fun b => l.map fun c => (a,b,c)
    let shell := cube.filter fun v => decide ((N : Int) ∣ v.1^2+v.2.1^2+v.2.2^2-r)
    (shell.map w).sum = 0

def H2 : Prop :=
  ∀ w : Int × Int × Int → Int,
  (∀ v : Int × Int × Int, w (v.1%25,v.2.1%25,v.2.2%25) = w v) →
  (∀ a : Int, (∀ b : Int, 25 ∣ a*b ↔ 25 ∣ b) →
    ∀ v : Int × Int × Int, w (a*v.1,a*v.2.1,a*v.2.2) = w v) →
  (∀ N : Nat, 0 < N → 25 ∣ N → ∀ r : Int, 5 ∣ r → ¬ 25 ∣ r →
    let l := (List.range N).map Int.ofNat
    let cube := l.flatMap fun a => l.flatMap fun b => l.map fun c => (a,b,c)
    let shell := cube.filter fun v => decide ((N : Int) ∣ v.1^2+v.2.1^2+v.2.2^2-r)
    (shell.map w).sum = 0) →
  ∃ K : Nat, ∀ m : Nat, m % 2 = 1 → 5 ∣ m → ¬ 25 ∣ m →
    (∃ d r : Nat, 4*d ∣ 2500 ∧ m = d*r^2) ∨
    let line := (List.range (2*m+1)).map (fun i : Nat => (i : Int) - (m : Int))
    let cube := line.flatMap fun a => line.flatMap fun b => line.map fun c => (a,b,c)
    let sphere := cube.filter fun t => decide (t.1^2+t.2.1^2+t.2.2^2 = (m : Int))
    (sphere.map w).sum.natAbs^15 ≤ K*m^7

theorem main : H1 → H2 → OMA.R_Erdos1107_erdos_1107_variants_two_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2
  let w := fun v : Int × Int × Int => (1 : Int) - 15*(if 25 ∣ v.2.2 then 1 else 0)
  have hp : ∀ v : Int × Int × Int, w (v.1%25,v.2.1%25,v.2.2%25) = w v := by
    intro v
    simp only [w, show 25 ∣ v.2.2%25 ↔ 25 ∣ v.2.2 by omega]
  obtain ⟨K,hK⟩ := h2 w hp (by intro a ha v; simp only [w, ha]) h1
  refine ⟨K^32, ?_⟩
  intro m hk hm h5 h25
  rcases hK m (by omega) h5 h25 with ⟨d,r,hd,he⟩ | hb
  · exact (noUnary m d r hm hd he).elim
  · dsimp only [w] at hb
    rw [count] at hb
    exact absorb m _ K hk hb

end OMA.R_Erdos1107_erdos_1107_variants_two_R2_H2_R1_H1_R1_H2_R1
