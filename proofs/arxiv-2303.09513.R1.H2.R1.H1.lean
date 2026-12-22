import OMAReductions.R_arxiv_2303_09513_R1_H2_R1

-- Step arxiv-2303.09513.R1.H2.R1.H1: hypothesis H1 of reduction arxiv-2303.09513.R1.H2.R1
-- Credit: @zhoubobby
-- H1 := ∀ k : ℕ, 3 ≤ k → k ≠ 3 → Squarefree (2*k) → k%4 = 3 →   (∀ p : ℕ, p.Prime → p ∣ k → p%3 ≠ 2) → RhombusPath (2*k)

/-!
Proof idea.
1. If no prime factor of `k` is `2 mod 3`, then `k = x^2 + x*y + y^2` over `ℤ`: primes
   `p ≡ 1 mod 3` via a cube root of unity mod `p` and Thue's pigeonhole, `3 = 1 + 1 + 1`, and
   the product identity of the norm form of `ℤ[ω]`.
2. `a = (x, y, -x-y)` has squared norm `2k`, and `(I - σ) a` (σ the cyclic shift) is the long
   diagonal of a rhombus of two equilateral triangles with apexes `a`, `-σ a`. Four rational
   orthogonal images of such diagonals (all linear in `x, y`) add up to an isometric image of
   `a`, so the path of four diagonals ends at squared distance `2k`.
-/

namespace OMA.P_arxiv_2303_09513_R1_H2_R1_H1

lemma exists_cube_root (p : ℕ) [Fact p.Prime] (h : p % 3 = 1) :
    ∃ w : ZMod p, w ^ 2 + w + 1 = 0 := by
  have h3 : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units]; omega
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 3 h3
  refine ⟨(g : ZMod p), ?_⟩
  have h1 : (g : ZMod p) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hg, pow_orderOf_eq_one, Units.val_one]
  have hne : (g : ZMod p) ≠ 1 := by
    intro h'
    have : g = 1 := Units.ext h'
    rw [this, orderOf_one] at hg
    norm_num at hg
  have hf : ((g : ZMod p) - 1) * ((g : ZMod p) ^ 2 + g + 1) = 0 := by
    have : ((g : ZMod p) - 1) * ((g : ZMod p) ^ 2 + g + 1) = (g : ZMod p) ^ 3 - 1 := by ring
    rw [this, h1, sub_self]
  rcases mul_eq_zero.mp hf with h | h
  · exact absurd (sub_eq_zero.mp h) hne
  · exact h

lemma form_mod_four (x y : ℤ) : (x ^ 2 + x * y + y ^ 2) % 4 ≠ 2 := by
  have hx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  have hy : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
  rcases hx with h | h | h | h <;> rcases hy with h' | h' | h' | h' <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, h, h']

lemma prime_rep (p : ℕ) (hp : p.Prime) (h : p % 3 = 1) :
    ∃ x y : ℤ, (p : ℤ) = x ^ 2 + x * y + y ^ 2 := by
  haveI := Fact.mk hp
  obtain ⟨w, hw⟩ := exists_cube_root p h
  set m := Nat.sqrt p with hm
  have hlt : Fintype.card (ZMod p) < Fintype.card (Fin (m + 1) × Fin (m + 1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    have := Nat.lt_succ_sqrt' p
    rw [← hm] at this
    simpa [pow_two] using this
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun q : Fin (m + 1) × Fin (m + 1) => ((q.1 : ℕ) : ZMod p) - w * ((q.2 : ℕ) : ZMod p)) hlt
  simp only at heq
  set x : ℤ := (a : ℤ) - c with hx
  set y : ℤ := (b : ℤ) - d with hy
  have hxy : ((x : ℤ) : ZMod p) = w * ((y : ℤ) : ZMod p) := by
    simp only [hx, hy]; push_cast; linear_combination heq
  have hdiv : (p : ℤ) ∣ x ^ 2 + x * y + y ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hxy]
    linear_combination ((y : ℤ) : ZMod p) ^ 2 * hw
  have hmm : m * m ≤ p := Nat.sqrt_le p
  have hmne : m * m ≠ p := by
    intro h'
    have hd : m ∣ p := ⟨m, h'.symm⟩
    rcases hp.eq_one_or_self_of_dvd m hd with h1 | h1
    · rw [h1] at h'; rw [← h'] at hp; exact Nat.not_prime_one hp
    · rw [h1] at h'
      have : p = 1 := by
        have hp0 : 0 < p := hp.pos
        nlinarith
      rw [this] at hp; exact Nat.not_prime_one hp
  have hmp : (m : ℤ) * m < p := by exact_mod_cast lt_of_le_of_ne hmm hmne
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hd := d.isLt
  have hx1 : x ≤ m := by simp only [hx]; omega
  have hx2 : -(m : ℤ) ≤ x := by simp only [hx]; omega
  have hy1 : y ≤ m := by simp only [hy]; omega
  have hy2 : -(m : ℤ) ≤ y := by simp only [hy]; omega
  have hQle : x ^ 2 + x * y + y ^ 2 ≤ 3 * ((m : ℤ) * m) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hy1),
      mul_nonneg (sub_nonneg.mpr hx2) (sub_nonneg.mpr hy2),
      mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hx2),
      mul_nonneg (sub_nonneg.mpr hy1) (sub_nonneg.mpr hy2),
      mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hy2),
      mul_nonneg (sub_nonneg.mpr hx2) (sub_nonneg.mpr hy1)]
  have hQpos : 0 < x ^ 2 + x * y + y ^ 2 := by
    by_contra hc0
    push_neg at hc0
    have hy0 : y ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (2 * x + y)]) (sq_nonneg _)
    have hy0' : y = 0 := pow_eq_zero_iff (by norm_num) |>.mp hy0
    have hx0 : x ^ 2 = 0 := le_antisymm (by rw [hy0'] at hc0; nlinarith) (sq_nonneg _)
    have hx0' : x = 0 := pow_eq_zero_iff (by norm_num) |>.mp hx0
    apply hne
    have e1 : (a : ℕ) = c := by simp only [hx] at hx0'; omega
    have e2 : (b : ℕ) = d := by simp only [hy] at hy0'; omega
    rw [Fin.ext e1, Fin.ext e2]
  obtain ⟨t, ht⟩ := hdiv
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have ht0 : 0 < t := by
    by_contra h0; push_neg at h0; nlinarith
  have ht3 : t < 3 := by
    by_contra h0; push_neg at h0; nlinarith
  have hp2 : p ≠ 2 := by intro h2; rw [h2] at h; norm_num at h
  have hodd : (p : ℤ) % 2 = 1 := by
    have := hp.eq_one_or_self_of_dvd 2
    have : p % 2 = 1 := by
      rcases Nat.Prime.eq_two_or_odd hp with h2 | h2
      · exact absurd h2 hp2
      · exact h2
    omega
  interval_cases t
  · exact ⟨x, y, by rw [ht]; ring⟩
  · exfalso
    apply form_mod_four x y
    rw [ht]
    omega

lemma rep_of (k : ℕ) (hk : ∀ p : ℕ, p.Prime → p ∣ k → p % 3 ≠ 2) :
    ∃ x y : ℤ, (k : ℤ) = x ^ 2 + x * y + y ^ 2 := by
  induction k using induction_on_primes with
  | zero => exact absurd (hk 2 Nat.prime_two (dvd_zero 2)) (by norm_num)
  | one => exact ⟨1, 0, by norm_num⟩
  | prime_mul p a hp ih =>
    obtain ⟨x, y, hxy⟩ := ih (fun q hq hqa => hk q hq (dvd_mul_of_dvd_right hqa p))
    obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, (p : ℤ) = u ^ 2 + u * v + v ^ 2 := by
      have h := hk p hp (dvd_mul_right p a)
      by_cases h3 : p = 3
      · exact ⟨1, 1, by subst h3; norm_num⟩
      · have h1 : p % 3 = 1 := by
          have h0 : p % 3 ≠ 0 := fun h0 =>
            h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
              (Nat.dvd_of_mod_eq_zero h0)).symm
          omega
        exact prime_rep p hp h1
    refine ⟨u * x - v * y, u * y + v * x + v * y, ?_⟩
    push_cast
    rw [huv, hxy]
    ring

abbrev Pt := Fin 3 → ℚ

def sd (a b : Pt) : ℚ :=
  (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 + (a 2 - b 2) ^ 2

def Rh (n : ℕ) (d : Pt) : Prop :=
  ∃ a b : Pt, sd 0 a = n ∧ sd 0 b = n ∧ sd a b = n ∧ sd d a = n ∧ sd d b = n

def RP (n : ℕ) : Prop :=
  ∃ ds : List Pt, (∀ d ∈ ds, Rh n d) ∧ sd 0 ds.sum = n

theorem rp_of_rep (k : ℕ) (x y : ℚ) (hk : ((2 * k : ℕ) : ℚ) = 2 * (x ^ 2 + x * y + y ^ 2)) :
    RP (2 * k) := by
  let d1 : Pt := ![-11/9*x + 11/9*y, -14/9*x - 13/9*y, -13/9*x - 14/9*y]
  let d2 : Pt := ![11/9*x - 11/9*y, -13/9*x - 14/9*y, -14/9*x - 13/9*y]
  let d3 : Pt := ![10/9*x + 11/9*y, 5/9*x + 19/9*y, 19/9*x + 2/9*y]
  let d4 : Pt := ![-1/9*x - 14/9*y, 22/9*x + 11/9*y, -1/9*x + 13/9*y]
  refine ⟨[d1, d2, d3, d4], ?_, ?_⟩
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · refine ⟨![11/9*y, -x - 4/9*y, -x - 5/9*y], ![-11/9*x, -5/9*x - y, -4/9*x - y],
        ?_, ?_, ?_, ?_, ?_⟩ <;>
      · simp only [sd, d1, hk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons, Pi.zero_apply]
        ring
    · refine ⟨![-11/9*y, -x - 5/9*y, -x - 4/9*y], ![11/9*x, -4/9*x - y, -5/9*x - y],
        ?_, ?_, ?_, ?_, ?_⟩ <;>
      · simp only [sd, d2, hk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons, Pi.zero_apply]
        ring
    · refine ⟨![7/9*x + 4/9*y, 8/9*x + 11/9*y, 7/9*x - 5/9*y],
        ![1/3*x + 7/9*y, -1/3*x + 8/9*y, 4/3*x + 7/9*y], ?_, ?_, ?_, ?_, ?_⟩ <;>
      · simp only [sd, d3, hk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons, Pi.zero_apply]
        ring
    · refine ⟨![-5/9*x - y, 11/9*x, 4/9*x + y],
        ![4/9*x - 5/9*y, 11/9*x + 11/9*y, -5/9*x + 4/9*y], ?_, ?_, ?_, ?_, ?_⟩ <;>
      · simp only [sd, d4, hk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons, Pi.zero_apply]
        ring
  · simp only [sd, d1, d2, d3, d4, hk, List.sum_cons, List.sum_nil, Pi.add_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Pi.zero_apply]
    ring

end OMA.P_arxiv_2303_09513_R1_H2_R1_H1

open OMA.P_arxiv_2303_09513_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_arxiv_2303_09513_R1_H2_R1.H1 := by
  intro k _ _ _ _ hk
  obtain ⟨x0, y0, hxy⟩ := rep_of k hk
  have hq : ((2 * k : ℕ) : ℚ) = 2 * ((x0 : ℚ) ^ 2 + (x0 : ℚ) * y0 + (y0 : ℚ) ^ 2) := by
    have : ((k : ℤ) : ℚ) = ((x0 ^ 2 + x0 * y0 + y0 ^ 2 : ℤ) : ℚ) := by rw [hxy]
    push_cast at this ⊢
    rw [this]
  exact rp_of_rep k x0 y0 hq
