import OMAReductions.R_oeis_a320044_R1

/-!
An explicit sine polynomial of degree 47 approximates the half-interval sign.
After cubing permutes the residues, the sign correlation is p minus four times
the desired count. The two approximation errors cost 3p/20. Expanding the
polynomial twice leaves complete cubic-linear sums, each bounded by p/24 using
one differencing step and the quadratic Gauss identity. The remaining range is
a finite computation.
-/

namespace OMA.R_oeis_a320044_R1_H2_R1

open Finset OMA.S_oeis_a320044

private theorem cube_permutation {p : ℕ} (hp : p.Prime) (hr : p % 12 = 11) :
    ∃ e : Equiv.Perm (Fin p), ∀ x, (e x).val = x.val ^ 3 % p := by
  let : Fact p.Prime := ⟨hp⟩
  let f (x : Fin p) : Fin p := ⟨x.val^3 % p, Nat.mod_lt _ hp.pos⟩
  have restore (x : ZMod p) : (x^3)^((2*p-1)/3) = x := by
    by_cases hz : x = 0
    · rw [hz, zero_pow (by decide : 3 ≠ 0), zero_pow (by omega)]
    rw [← pow_mul, show 3*((2*p-1)/3) = (p-1)*2+1 by omega, pow_succ, pow_mul,
        ZMod.pow_card_sub_one_eq_one hz, one_pow, one_mul]
  have hf : Function.Injective f := by
    intro x y he
    have hval := congrArg Fin.val he
    change x.val^3 % p = y.val^3 % p at hval
    have hpow : (x.val : ZMod p)^3 = (y.val : ZMod p)^3 := by
      rw [← Nat.cast_pow, ← Nat.cast_pow]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hval
    have h := congrArg (fun z : ZMod p => z^((2*p-1)/3)) hpow
    change ((x.val : ZMod p)^3)^_ = ((y.val : ZMod p)^3)^_ at h
    rw [restore, restore] at h
    have hv := congrArg ZMod.val h
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt x.isLt, ZMod.val_natCast_of_lt y.isLt] using hv
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun _ => rfl⟩

private theorem count_as_correlation {p : ℕ} (hr : p % 12 = 11)
    (e : Equiv.Perm (Fin p)) (he : ∀ x, (e x).val = x.val ^ 3 % p)
    (s : Fin p → ℝ) (hs : ∀ x, s x = if 2*x.val < p then 1 else -1) :
    (∑ x, s x * s (e x)) = (p : ℝ) - 4 * cnt 3 p := by
  let low (x : Fin p) : ℝ := if 2*x.val < p then 1 else 0
  let hit (k : ℕ) : ℕ := if 0 < k ∧ 2*k < p ∧ p < 2*(k^3 % p) then 1 else 0
  have hp : 0 < p := by omega
  have point (x : Fin p) : s x * s (e x) =
      1 - 4 * (hit x.val : ℝ) + (2 * low x - 2 * low (e x)) := by
    rw [hs, hs]
    simp only [low, hit, he]
    by_cases hx : x.val = 0
    · simp [hx, hp]
    · have hx' : 0 < x.val := Nat.pos_of_ne_zero hx
      have hn : 2*(x.val^3%p) ≠ p := by omega
      split_ifs <;> push_cast <;> norm_num <;> omega
  have sumhit : (∑ x : Fin p, hit x.val) = cnt 3 p := by
    rw [Fin.sum_univ_eq_sum_range]
    simp only [cnt, card_filter, hit]
  have hsR : (∑ x : Fin p, (hit x.val : ℝ)) = cnt 3 p := by exact_mod_cast sumhit
  simp_rw [point]
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← mul_sum, Equiv.sum_comp e low, hsR, sub_self, add_zero]

private theorem weighted_correlation {X I : Type*} [Fintype X] [Fintype I]
    (b : I → X → ℝ) (w : I → ℝ) (e : X → X) (K : ℝ)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i j, ∑ x, b i x * b j (e x) ≤ K) :
    (∑ x, (∑ i, w i * b i x) * (∑ j, w j * b j (e x))) ≤ (∑ i, w i)^2 * K := by
  calc
    _ = ∑ i, ∑ j, (w i * w j) * ∑ x, b j x * b i (e x) := by
      simp only [sum_mul, mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intros
      ring
    _ ≤ ∑ i, ∑ j, (w i * w j) * K := by
      exact sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j i) (mul_nonneg (hw i) (hw j))
    _ = _ := by simp only [sq, sum_mul, mul_sum, mul_assoc, mul_left_comm]

private theorem sign_transfer {X : Type*} [Fintype X] (s g : X → ℝ) (e : X ≃ X)
    (hs : ∀ x, |s x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) :
    ∑ x, s x * s (e x) ≤ ∑ x, g x * g (e x) + 2 * ∑ x, |s x - g x| := by
  have hpoint (x : X) : s x * s (e x) ≤ g x * g (e x) + |s x - g x| + |s (e x) - g (e x)| := by
    have hfirst := (le_abs_self ((s x - g x) * s (e x))).trans_eq (abs_mul _ _)
    have hsecond := (le_abs_self (g x * (s (e x) - g (e x)))).trans_eq (abs_mul _ _)
    have hthird := mul_le_mul_of_nonneg_left (hs (e x)) (abs_nonneg (s x - g x))
    have hfourth := mul_le_mul_of_nonneg_right (hg x) (abs_nonneg (s (e x) - g (e x)))
    nlinarith
  have h := Finset.sum_le_sum (fun x (_ : x ∈ (univ : Finset X)) => hpoint x)
  simp only [sum_add_distrib] at h
  rw [Equiv.sum_comp e (fun x => |s x - g x|)] at h
  linarith

/-- The finite interval below the threshold for elementary differencing. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 256 ≤ p → p < 400000 → p % 12 = 11 →
    (p+1)/6 ≤ cnt 3 p

/-- A bounded approximation of the half-interval sign by positive odd sine modes. -/
def H2 : Prop := ∀ p : ℕ, 400000 ≤ p → p % 2 = 1 →
    ∃ w : Fin 24 → ℝ,
      let b := fun (i : Fin 24) (x : Fin p) =>
        Real.sin (2 * Real.pi * (2*(i.val : ℝ)+1) * (x.val : ℝ) / (p : ℝ))
      let g := fun x => ∑ i, w i * b i x
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i ≤ 52/25 ∧ (∀ x, |g x| ≤ 1) ∧
        ∑ x : Fin p, |(if 2*x.val < p then (1 : ℝ) else -1) - g x| ≤ 3*(p : ℝ)/40

/-- A mixed sine moment of a linear phase and a cubic phase on a prime field. -/
def H3 : Prop := ∀ p : ℕ, p.Prime → 400000 ≤ p → ∀ i j : Fin 24,
    ∑ x : Fin p,
      Real.sin (2 * Real.pi * (2*(i.val : ℝ)+1) * (x.val : ℝ) / (p : ℝ)) *
      Real.sin (2 * Real.pi * (2*(j.val : ℝ)+1) * ((x.val^3 % p : ℕ) : ℝ) / (p : ℝ))
      ≤ (p : ℝ)/24

theorem main : H1 → H2 → H3 → OMA.R_oeis_a320044_R1.H2 := by
  intro small approx mixed p hp hlo hr
  by_cases hsmall : p < 400000
  · exact small p hp hlo hsmall hr
  have hlarge : 400000 ≤ p := by omega
  let s (x : Fin p) : ℝ := if 2*x.val < p then 1 else -1
  let b (i : Fin 24) (x : Fin p) : ℝ :=
    Real.sin (2 * Real.pi * (2*(i.val : ℝ)+1) * (x.val : ℝ) / (p : ℝ))
  obtain ⟨w, hw, hmass, hbounded, herr⟩ := approx p hlarge (by omega)
  let g (x : Fin p) : ℝ := ∑ i, w i * b i x
  change (∑ i, w i) ≤ 52/25 at hmass
  change ∀ x, |g x| ≤ 1 at hbounded
  change (∑ x, |s x - g x|) ≤ 3*(p : ℝ)/40 at herr
  obtain ⟨e, he⟩ := cube_permutation hp hr
  have hmix (i j : Fin 24) : ∑ x, b i x * b j (e x) ≤ (p : ℝ)/24 := by
    simpa only [b, he] using mixed p hp hlarge i j
  have hs (x : Fin p) : |s x| ≤ 1 := by simp only [s]; split <;> norm_num
  have hsg := sign_transfer s g e hs hbounded
  have hcg := weighted_correlation b w e ((p : ℝ)/24) hw hmix
  change (∑ x, g x * g (e x)) ≤ (∑ i, w i)^2 * ((p : ℝ)/24) at hcg
  rw [count_as_correlation hr e he s (fun _ => rfl)] at hsg
  have hzero : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => hw i
  have hpzero : 0 ≤ (p : ℝ)/24 := by positivity
  have hconst : (∑ i, w i)^2 ≤ (52/25 : ℝ)^2 := by nlinarith
  have hres : (p : ℝ) ≤ 6 * (cnt 3 p : ℝ) := by
    have := mul_le_mul_of_nonneg_right hconst hpzero
    linarith
  have hnat : p ≤ 6 * cnt 3 p := by exact_mod_cast hres
  omega

end OMA.R_oeis_a320044_R1_H2_R1
