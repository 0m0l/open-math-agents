import OMAReductions.R_oeis_a275678_R2
import Mathlib

/-!
# Balanced representations for A275678

The even case of the upstream three-square proof supplies the starting triple.
The denominator-five plane rotation was suggested on the H3 problem board.
Clearing a common Gaussian factor before that rotation gives uniform coverage
of two norm classes. A ternary denominator-seven rotation covers four more
classes modulo seven. Odd square dilation reduces the residual problem to
squarefree norms. The final two binary representation conditions are necessary
and sufficient for the parent's ordered-oblong step.
-/

namespace Ordered27

-- Adapted from lefttosolve2/open-math-agents at 7b1bf76a70ebe76843a67f5cf08f6cb5ffd8e469
-- proofs/oeis-a275678.R2.H1.lean (even case, ternary form expanded)
-- reductions/oeis-a275678.R2.lean (OrderedOblong.initial_squares)
namespace EvenCase

theorem round_ex (f a : ℤ) (ha : 0 < a) : ∃ k : ℤ, -a ≤ 2 * (f + k * a) ∧ 2 * (f + k * a) ≤ a := by
  have h1 := Int.emod_add_mul_ediv (2 * f + a) (2 * a)
  have h2 := Int.emod_nonneg (2 * f + a) (by omega : (2 * a) ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * f + a) (by omega : 0 < 2 * a)
  refine ⟨-((2 * f + a) / (2 * a)), ?_, ?_⟩ <;> linarith

/-- Reduction of positive ternary forms of determinant one (Gauss, in Dirichlet's short form). -/
theorem red : ∀ n : ℕ, ∀ a b c d e f : ℤ, 0 < a → 0 < a * b - f ^ 2 →
    a * b * c + 2 * d * e * f - a * d ^ 2 - b * e ^ 2 - c * f ^ 2 = 1 →
    (a + (a * b - f ^ 2)).toNat ≤ n →
      ∀ x y z : ℤ, ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = 
        a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * y * z + 2 * e * x * z + 2 * f * x * y := by
  intro n
  induction n with
  | zero => intro a b c d e f ha hA _ hn; omega
  | succ n ih =>
    intro a b c d e f ha hA hdet hn
    by_cases h1 : 4 * (a * b - f ^ 2) < 3 * a ^ 2
    · obtain ⟨k, hk1, hk2⟩ := round_ex f a ha
      have hf2 : 4 * (f + k * a) ^ 2 ≤ a ^ 2 := by nlinarith
      have hab : a * (b + 2 * k * f + k ^ 2 * a) = (a * b - f ^ 2) + (f + k * a) ^ 2 := by ring
      have hb' : 0 < b + 2 * k * f + k ^ 2 * a := by
        have : 0 < a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith [sq_nonneg (f + k * a)]
        exact (mul_pos_iff_of_pos_left ha).mp this
      have hlt : b + 2 * k * f + k ^ 2 * a < a := by
        by_contra hc
        have : a * a ≤ a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith
        nlinarith
      have key := ih (b + 2 * k * f + k ^ 2 * a) a c e (d + k * e) (f + k * a) hb'
        (by nlinarith) (by linear_combination hdet) (by
          have : (b + 2 * k * f + k ^ 2 * a) * a - (f + k * a) ^ 2 = a * b - f ^ 2 := by ring
          rw [this]; omega)
      intro x y z
      obtain ⟨u, v, w, h⟩ := key y (x - k * y) z
      exact ⟨u, v, w, by rw [h]; ring⟩
    · by_cases h2 : 4 * a < 3 * (a * b - f ^ 2) ^ 2
      · obtain ⟨k, hk1, hk2⟩ := round_ex (a * d - e * f) (a * b - f ^ 2) hA
        have hH2 : 4 * (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 ≤ (a * b - f ^ 2) ^ 2 := by
          nlinarith
        have hid : (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2)
            = a + (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 := by
          linear_combination a * hdet
        have hpos : 0 < a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 := by
          have : 0 < (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith [sq_nonneg (a * d - e * f + k * (a * b - f ^ 2))]
          exact (mul_pos_iff_of_pos_left hA).mp this
        have hlt : a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 < a * b - f ^ 2 := by
          by_contra hc
          have : (a * b - f ^ 2) * (a * b - f ^ 2)
              ≤ (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith
          nlinarith
        have key := ih a (c + 2 * k * d + k ^ 2 * b) b (d + k * b) f (e + k * f) ha hpos
          (by linear_combination hdet) (by omega)
        intro x y z
        obtain ⟨u, v, w, h⟩ := key x z (y - k * z)
        exact ⟨u, v, w, by rw [h]; ring⟩
      · have ha1 : a = 1 := by
          by_contra hne
          have h2a : 2 ≤ a := by omega
          have h3 : 3 ≤ a * b - f ^ 2 := by nlinarith
          nlinarith
        subst ha1
        have hA1 : 1 * b - f ^ 2 = 1 := by nlinarith
        have hb : b = 1 + f ^ 2 := by linarith
        subst hb
        intro x y z
        exact ⟨x + f * y + e * z, y + (d - e * f) * z, z, by linear_combination (-(z ^ 2)) * hdet⟩

open scoped NumberTheorySymbols
open ZMod

/-- Dirichlet's construction: a positive ternary form of determinant one that represents `m`. -/
theorem of_sqrt (m δ t s : ℤ) (hδ : 0 < δ) (hb : 0 < δ * m - 1)
    (h : t ^ 2 + δ = (δ * m - 1) * s) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hs : 0 < s := by
    have : 0 < (δ * m - 1) * s := by nlinarith [sq_nonneg t]
    exact (mul_pos_iff_of_pos_left hb).mp this
  have hA : s * (δ * m - 1) - t ^ 2 = δ := by linarith
  have key := red _ s (δ * m - 1) m 0 1 t hs (by rw [hA]; exact hδ)
    (by linear_combination m * hA) le_rfl
  obtain ⟨u, v, w, h⟩ := key 0 0 1
  exact ⟨u, v, w, by rw [h]; ring⟩

/-- From a Jacobi symbol equal to one at a prime to a square root. -/
theorem sqrt_of_jac (δ p : ℕ) (hp : p.Prime) (h : J(-(δ : ℤ) | p) = 1) :
    ∃ t s : ℤ, t ^ 2 + δ = p * s := by
  have := Fact.mk hp
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective r
  have : ((t ^ 2 + δ : ℤ) : ZMod p) = 0 := by
    push_cast at hr ⊢
    rw [sq, ← hr]; ring
  obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
  exact ⟨t, s, hs⟩

/-- The symbol in the even case: `δ = 1 mod 4`, `p = 1 mod 4`, `δ ∣ p + 1`. -/
theorem jacE (δ p : ℕ) (hδ : δ % 4 = 1) (hp : p % 4 = 1) (hd : δ ∣ p + 1) :
    J(-(δ : ℤ) | p) = 1 := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hδo : Odd δ := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.neg _ hpo, χ₄_nat_one_mod_four hp, one_mul,
    jacobiSym.quadratic_reciprocity_one_mod_four hδ hpo]
  have : J((p : ℤ) | δ) = J(-1 | δ) := by
    apply jacobiSym.mod_left'
    exact Int.ModEq.eq ((Int.modEq_iff_dvd).mpr (by
      have : (δ : ℤ) ∣ ((p + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hd
      have h2 : (-1 - (p : ℤ)) = -((p + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h2]; exact (dvd_neg).mpr this))
  rw [this, jacobiSym.at_neg_one hδo, χ₄_nat_one_mod_four hδ]

theorem cop4 (r : ℕ) (h : r % 2 = 1) : Nat.Coprime r 4 := by
  have e := Nat.gcd_rec 4 r
  show Nat.gcd r 4 = 1
  rw [Nat.gcd_comm, e]
  rcases (by omega : r % 4 = 1 ∨ r % 4 = 3) with h | h <;> rw [h] <;> norm_num

/-- The case `m = 2 mod 4`. -/
theorem caseE (m : ℕ) (hm : m % 4 = 2) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hc : Nat.Coprime (m - 1) (4 * m) := by
    apply Nat.Coprime.mul_right (cop4 _ (by omega))
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨-1, 1, ?_⟩
    have : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    rw [this]; ring
  obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * m) (by omega) hc
  have h1 : p % (4 * m) = m - 1 := by
    rw [hmod, Nat.mod_eq_of_lt (by omega)]
  have h2 := Nat.div_add_mod p (4 * m)
  rw [h1] at h2
  set j := p / (4 * m) with hj
  obtain ⟨x, hx⟩ : ∃ x, x = m * j := ⟨_, rfl⟩
  have h3 : p = 4 * x + (m - 1) := by rw [hx]; linarith
  have hδm : (4 * j + 1) * m = p + 1 := by
    have : (4 * j + 1) * m = 4 * x + m := by rw [hx]; ring
    omega
  have hJ := jacE (4 * j + 1) p (by omega) (by omega) ⟨m, hδm.symm⟩
  obtain ⟨t, s, hts⟩ := sqrt_of_jac _ p hp hJ
  have hz : ((4 * j + 1 : ℕ) : ℤ) * m - 1 = p := by
    have : (((4 * j + 1) * m : ℕ) : ℤ) = ((p + 1 : ℕ) : ℤ) := by rw [hδm]
    push_cast at this ⊢; linarith
  exact of_sqrt m ((4 * j + 1 : ℕ) : ℤ) t s (by positivity)
    (by rw [hz]; exact_mod_cast hp.pos) (by rw [hz]; exact hts)

end EvenCase

theorem start_squares (m : ℕ) :
    ∃ e a b : ℤ, 0 ≤ e ∧ Even e ∧ Odd a ∧ Odd b ∧ e^2 + a^2 + b^2 = 4*(m:ℤ) + 2 := by
  obtain ⟨u,v,w,hs⟩ : ∃ u v w : ℕ, u^2 + v^2 + w^2 = 4*m+2 := by
    obtain ⟨u,v,w,h⟩ := EvenCase.caseE (4*m+2) (by omega)
    refine ⟨u.natAbs, v.natAbs, w.natAbs, ?_⟩
    apply Int.natCast_inj.mp
    push_cast [Int.natCast_natAbs, sq_abs]
    exact h
  have sq (x : ℕ) : x^2 % 4 = x % 2 := by
    obtain ⟨k,rfl | rfl⟩ := Nat.even_or_odd' x
    · rw [show (2*k)^2 = 4*k^2 by ring]
      omega
    · rw [show (2*k+1)^2 = 4*(k^2+k)+1 by ring]
      omega
  have par : u%2 + v%2 + w%2 = 2 := by
    have := sq u
    have := sq v
    have := sq w
    omega
  have ev (x : ℕ) (h : x%2 = 0) : Even (x:ℤ) := by
    refine ⟨((x / 2 : ℕ) : ℤ), ?_⟩
    exact_mod_cast (show x = x/2 + x/2 by omega)
  have od (x : ℕ) (h : x%2 = 1) : Odd (x:ℤ) := by
    refine ⟨((x / 2 : ℕ) : ℤ), ?_⟩
    exact_mod_cast (show x = 2*(x/2) + 1 by omega)
  have castEq : (u:ℤ)^2 + (v:ℤ)^2 + (w:ℤ)^2 = 4*(m:ℤ)+2 := by exact_mod_cast hs
  by_cases hu : u % 2 = 0
  · exact ⟨u,v,w,by positivity,ev u hu,od v (by omega),od w (by omega),castEq⟩
  by_cases hv : v % 2 = 0
  · exact ⟨v,u,w,by positivity,ev v hv,od u (by omega),od w (by omega),by linarith⟩
  exact ⟨w,u,v,by positivity,ev w (by omega),od u (by omega),od v (by omega),by linarith⟩

end Ordered27

namespace Ordered27

/-- An odd pair has a representation of the same squared norm with at least
one coordinate indivisible by five. -/
theorem odd_sum_sq_clear_five (a b : ℤ) (ha : Odd a) (hb : Odd b) :
    ∃ A B : ℤ, Odd A ∧ Odd B ∧ A ^ 2 + B ^ 2 = a ^ 2 + b ^ 2 ∧
      ¬ ((5 : ℤ) ∣ A ∧ (5 : ℤ) ∣ B) := by
  generalize hn : a.natAbs = n
  induction n using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_cases h : (5 : ℤ) ∣ a ∧ (5 : ℤ) ∣ b
    · obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩ := h
      obtain ⟨j, hj⟩ := ha
      obtain ⟨k, hk⟩ := hb
      have hu : Odd u := ⟨j - 2 * u, by omega⟩
      have hv : Odd v := ⟨k - 2 * v, by omega⟩
      have hu0 : u ≠ 0 := by omega
      have hupos : 0 < u.natAbs := Int.natAbs_pos.mpr hu0
      have hult : u.natAbs < n := by
        rw [Int.natAbs_mul] at hn
        norm_num at hn
        omega
      obtain ⟨c, d, hc, hd, hnorm, hprimitive⟩ := ih u.natAbs hult u v hu hv rfl
      obtain ⟨s, hs⟩ := hc
      obtain ⟨t, ht⟩ := hd
      by_cases hplus : (5 : ℤ) ∣ (3 * c + 4 * d)
      · have hminus : ¬ (5 : ℤ) ∣ (3 * c - 4 * d) := by
          intro hminus
          apply hprimitive
          simp only [Int.dvd_iff_emod_eq_zero] at hplus hminus ⊢
          constructor <;> omega
        refine ⟨3 * c - 4 * d, 4 * c + 3 * d, ⟨3 * s + 1 - 2 * d, by omega⟩,
          ⟨2 * c + 3 * t + 1, by omega⟩, ?_, fun hboth => hminus hboth.1⟩
        calc
          _ = 25 * (c ^ 2 + d ^ 2) := by ring
          _ = (5 * u) ^ 2 + (5 * v) ^ 2 := by rw [hnorm]; ring
      · refine ⟨3 * c + 4 * d, 4 * c - 3 * d, ⟨3 * s + 1 + 2 * d, by omega⟩,
          ⟨2 * c - 3 * t - 2, by omega⟩, ?_, fun hboth => hplus hboth.1⟩
        calc
          _ = 25 * (c ^ 2 + d ^ 2) := by ring
          _ = (5 * u) ^ 2 + (5 * v) ^ 2 := by rw [hnorm]; ring
    · exact ⟨a, b, ha, hb, rfl, h⟩

end Ordered27

namespace Ordered27

private theorem residueTable :
    ∀ e a b : ZMod 5,
      (e ^ 2 + a ^ 2 + b ^ 2 = 1 ∨ e ^ 2 + a ^ 2 + b ^ 2 = 4) →
        ¬ (a = 0 ∧ b = 0) → e ^ 2 + a ^ 2 = 0 ∨ e ^ 2 + b ^ 2 = 0 := by
  decide

theorem residue5 (e a b : ℤ)
    (hr : (e ^ 2 + a ^ 2 + b ^ 2) % 5 = 1 ∨ (e ^ 2 + a ^ 2 + b ^ 2) % 5 = 4)
    (hn : ¬ ((5 : ℤ) ∣ a ∧ (5 : ℤ) ∣ b)) :
    (5 : ℤ) ∣ e ^ 2 + a ^ 2 ∨ (5 : ℤ) ∣ e ^ 2 + b ^ 2 := by
  have hcast (z : ℤ) : (z : ZMod 5) = 0 ↔ (5 : ℤ) ∣ z :=
    ZMod.intCast_zmod_eq_zero_iff_dvd z 5
  have hmod (z : ℤ) : ((z % 5 : ℤ) : ZMod 5) = (z : ZMod 5) := ZMod.intCast_mod z 5
  have hres : (e : ZMod 5) ^ 2 + (a : ZMod 5) ^ 2 + (b : ZMod 5) ^ 2 = 1 ∨
      (e : ZMod 5) ^ 2 + (a : ZMod 5) ^ 2 + (b : ZMod 5) ^ 2 = 4 := by
    rcases hr with hr | hr
    · left
      simpa only [hmod, Int.cast_add, Int.cast_pow, Int.cast_one]
        using congrArg (fun z : ℤ => (z : ZMod 5)) hr
    · right
      simpa only [hmod, Int.cast_add, Int.cast_pow, Int.cast_ofNat]
        using congrArg (fun z : ℤ => (z : ZMod 5)) hr
  have hz := residueTable (e : ZMod 5) (a : ZMod 5) (b : ZMod 5) hres
    (fun ⟨ha, hb⟩ => hn ⟨(hcast a).mp ha, (hcast b).mp hb⟩)
  simpa only [← Int.cast_pow, ← Int.cast_add, hcast] using hz

private theorem rotationTable :
    ∀ e a : ZMod 5, e ^ 2 + a ^ 2 = 0 →
      (3 * e + 4 * a = 0 ∧ 4 * e - 3 * a = 0) ∨
        (3 * e + 4 * (-a) = 0 ∧ 4 * e - 3 * (-a) = 0) := by
  decide

private theorem rotateWithSign (e a : ℤ) (hd : (5 : ℤ) ∣ e ^ 2 + a ^ 2) :
    ∃ s : ℤ, (s = a ∨ s = -a) ∧ (5 : ℤ) ∣ 3 * e + 4 * s ∧
      (5 : ℤ) ∣ 4 * e - 3 * s := by
  have hcast (z : ℤ) : (z : ZMod 5) = 0 ↔ (5 : ℤ) ∣ z :=
    ZMod.intCast_zmod_eq_zero_iff_dvd z 5
  have hz : (e : ZMod 5) ^ 2 + (a : ZMod 5) ^ 2 = 0 := by
    simpa only [Int.cast_add, Int.cast_pow] using (hcast _).mpr hd
  rcases rotationTable (e : ZMod 5) (a : ZMod 5) hz with hs | hs
  · refine ⟨a, Or.inl rfl, (hcast _).mp ?_, (hcast _).mp ?_⟩
    · simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using hs.1
    · simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat] using hs.2
  · refine ⟨-a, Or.inr rfl, (hcast _).mp ?_, (hcast _).mp ?_⟩
    · simpa only [Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_ofNat] using hs.1
    · simpa only [Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_ofNat] using hs.2

theorem rotate5 (e a b : ℤ) (he : Even e) (ha : Odd a) (hb : Odd b) (he0 : 0 ≤ e)
    (hd : (5 : ℤ) ∣ e ^ 2 + a ^ 2) :
    ∃ E C D : ℤ, Even E ∧ Odd C ∧ Odd D ∧
      E ^ 2 + C ^ 2 + D ^ 2 = e ^ 2 + a ^ 2 + b ^ 2 ∧
      |E| ≤ 2 * max |C| |D| := by
  by_cases h : |e| ≤ 2 * max |a| |b|
  · exact ⟨e, a, b, he, ha, hb, rfl, h⟩
  have hl : 2 * |a| < e := by
    rw [abs_of_nonneg he0, not_le] at h
    have hmax := le_max_left |a| |b|
    omega
  obtain ⟨s, hs, ⟨E, hE⟩, ⟨C, hC⟩⟩ := rotateWithSign e a hd
  have hasa : |s| = |a| := by
    rcases hs with rfl | rfl
    · rfl
    · exact abs_neg a
  have hss : s ^ 2 = a ^ 2 := by
    rcases hs with rfl | rfl <;> ring
  have hso : Odd s := by
    obtain ⟨k, hk⟩ := ha
    rcases hs with rfl | rfl
    · exact ⟨k, hk⟩
    · exact ⟨-k - 1, by omega⟩
  have hEn : 0 ≤ E := by
    have hn := neg_abs_le s
    omega
  have hCn : 0 ≤ C := by
    have hp := le_abs_self s
    omega
  refine ⟨E, C, b, ?_, ?_, hb, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := he
    refine ⟨E / 2, ?_⟩
    omega
  · obtain ⟨k, hk⟩ := hso
    refine ⟨C / 2, ?_⟩
    omega
  · have hid :
        (3 * e + 4 * s) ^ 2 + (4 * e - 3 * s) ^ 2 = 25 * (e ^ 2 + s ^ 2) := by
      ring
    rw [hE, hC, hss] at hid
    nlinarith only [hid]
  · rw [abs_of_nonneg hEn, abs_of_nonneg hCn]
    have hp := le_abs_self s
    have hmax := le_max_left C |b|
    omega

end Ordered27

namespace Ordered27

set_option maxRecDepth 4096 in
private theorem rotation7Table :
    ∀ e a b : ZMod 7,
      (e ^ 2 + a ^ 2 + b ^ 2 = 0 ∨ e ^ 2 + a ^ 2 + b ^ 2 = 3 ∨
        e ^ 2 + a ^ 2 + b ^ 2 = 5 ∨ e ^ 2 + a ^ 2 + b ^ 2 = 6) →
      (3 * e + 2 * a + 6 * b = 0) ∨ (3 * e + 2 * (-a) + 6 * b = 0) ∨
      (3 * e + 2 * a + 6 * (-b) = 0) ∨ (3 * e + 2 * (-a) + 6 * (-b) = 0) ∨
      (3 * e + 2 * b + 6 * a = 0) ∨ (3 * e + 2 * (-b) + 6 * a = 0) ∨
      (3 * e + 2 * b + 6 * (-a) = 0) ∨ (3 * e + 2 * (-b) + 6 * (-a) = 0) := by
  decide

private theorem chooseRotation7 (e a b : ℤ) (ha : Odd a) (hb : Odd b)
    (hr : (e ^ 2 + a ^ 2 + b ^ 2) % 7 = 0 ∨ (e ^ 2 + a ^ 2 + b ^ 2) % 7 = 3 ∨
          (e ^ 2 + a ^ 2 + b ^ 2) % 7 = 5 ∨ (e ^ 2 + a ^ 2 + b ^ 2) % 7 = 6) :
    ∃ s t : ℤ, Odd s ∧ Odd t ∧ s ^ 2 + t ^ 2 = a ^ 2 + b ^ 2 ∧
      max |s| |t| = max |a| |b| ∧ (7 : ℤ) ∣ 3 * e + 2 * s + 6 * t := by
  have hmod (z : ℤ) : ((z % 7 : ℤ) : ZMod 7) = (z : ZMod 7) := ZMod.intCast_mod z 7
  have hres :
      (e : ZMod 7) ^ 2 + (a : ZMod 7) ^ 2 + (b : ZMod 7) ^ 2 = 0 ∨
      (e : ZMod 7) ^ 2 + (a : ZMod 7) ^ 2 + (b : ZMod 7) ^ 2 = 3 ∨
      (e : ZMod 7) ^ 2 + (a : ZMod 7) ^ 2 + (b : ZMod 7) ^ 2 = 5 ∨
      (e : ZMod 7) ^ 2 + (a : ZMod 7) ^ 2 + (b : ZMod 7) ^ 2 = 6 := by
    rcases hr with h | h | h | h
    · left
      simpa only [hmod, Int.cast_add, Int.cast_pow, Int.cast_zero] using congrArg (fun z : ℤ => (z : ZMod 7)) h
    · right; left
      simpa only [hmod, Int.cast_add, Int.cast_pow, Int.cast_ofNat] using congrArg (fun z : ℤ => (z : ZMod 7)) h
    · right; right; left
      simpa only [hmod, Int.cast_add, Int.cast_pow, Int.cast_ofNat] using congrArg (fun z : ℤ => (z : ZMod 7)) h
    · right; right; right
      simpa only [hmod, Int.cast_add, Int.cast_pow, Int.cast_ofNat] using congrArg (fun z : ℤ => (z : ZMod 7)) h
  have lift (s t : ℤ) (hs : (3 : ZMod 7) * (e : ZMod 7) + 2 * (s : ZMod 7) +
      6 * (t : ZMod 7) = 0) : (7 : ℤ) ∣ 3 * e + 2 * s + 6 * t :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (3 * e + 2 * s + 6 * t) 7).mp (by
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using hs)
  rcases rotation7Table (e : ZMod 7) (a : ZMod 7) (b : ZMod 7) hres with
    h | h | h | h | h | h | h | h
  · exact ⟨a, b, ha, hb, rfl, rfl, lift _ _ h⟩
  · exact ⟨-a, b, ha.neg, hb, by ring, by rw [abs_neg], lift _ _ (by simpa only [Int.cast_neg] using h)⟩
  · exact ⟨a, -b, ha, hb.neg, by ring, by rw [abs_neg], lift _ _ (by simpa only [Int.cast_neg] using h)⟩
  · exact ⟨-a, -b, ha.neg, hb.neg, by ring, by rw [abs_neg, abs_neg],
      lift _ _ (by simpa only [Int.cast_neg] using h)⟩
  · exact ⟨b, a, hb, ha, by ring, max_comm _ _, lift _ _ h⟩
  · exact ⟨-b, a, hb.neg, ha, by ring, by rw [abs_neg, max_comm],
      lift _ _ (by simpa only [Int.cast_neg] using h)⟩
  · exact ⟨b, -a, hb, ha.neg, by ring, by rw [abs_neg, max_comm],
      lift _ _ (by simpa only [Int.cast_neg] using h)⟩
  · exact ⟨-b, -a, hb.neg, ha.neg, by ring, by rw [abs_neg, abs_neg, max_comm],
      lift _ _ (by simpa only [Int.cast_neg] using h)⟩

theorem rotate7 (e a b : ℤ) (he : Even e) (ha : Odd a) (hb : Odd b) (he0 : 0 ≤ e)
    (hr : (e ^ 2 + a ^ 2 + b ^ 2) % 7 = 0 ∨ (e ^ 2 + a ^ 2 + b ^ 2) % 7 = 3 ∨
          (e ^ 2 + a ^ 2 + b ^ 2) % 7 = 5 ∨ (e ^ 2 + a ^ 2 + b ^ 2) % 7 = 6) :
    ∃ E C D : ℤ, Even E ∧ Odd C ∧ Odd D ∧
      E ^ 2 + C ^ 2 + D ^ 2 = e ^ 2 + a ^ 2 + b ^ 2 ∧
      |E| ≤ 2 * max |C| |D| := by
  by_cases h : |e| ≤ 2 * max |a| |b|
  · exact ⟨e, a, b, he, ha, hb, rfl, h⟩
  obtain ⟨s, t, hs, ht, hnorm, hmax, E, hE⟩ := chooseRotation7 e a b ha hb hr
  let C := 2 * E - s - 2 * t
  let D := 3 * E - e - 3 * t
  -- The second and third rows are twice and three times the first row modulo seven.
  have hC : 6 * e - 3 * s - 2 * t = 7 * C := by dsimp [C]; omega
  have hD : 2 * e + 6 * s - 3 * t = 7 * D := by dsimp [D]; omega
  have hbnd : 2 * max |s| |t| < e := by
    rw [hmax]
    simpa only [abs_of_nonneg he0, not_le] using h
  have hs₁ := neg_abs_le s
  have hs₂ := le_abs_self s
  have ht₁ := neg_abs_le t
  have ht₂ := le_abs_self t
  have hmaxs := le_max_left |s| |t|
  have hmaxt := le_max_right |s| |t|
  refine ⟨E, C, D, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := he
    refine ⟨E / 2, ?_⟩
    omega
  · obtain ⟨k, hk⟩ := hs
    refine ⟨C / 2, ?_⟩
    omega
  · obtain ⟨k, hk⟩ := ht
    refine ⟨D / 2, ?_⟩
    omega
  · have hid :
        (3 * e + 2 * s + 6 * t) ^ 2 + (6 * e - 3 * s - 2 * t) ^ 2 +
          (2 * e + 6 * s - 3 * t) ^ 2 = 49 * (e ^ 2 + s ^ 2 + t ^ 2) := by ring
    rw [hE, hC, hD] at hid
    nlinarith only [hid, hnorm]
  · have hEC : |E| ≤ 2 * C := abs_le.mpr ⟨by omega, by omega⟩
    have hmaxCD := le_max_left |C| |D|
    have hCabs := le_abs_self C
    omega

end Ordered27

namespace Ordered27

/-- The squarefree part of `4*m+2`, for `m ≡ 2 mod 3`, is again in that class. -/
theorem squarefree_core (m : ℕ) (hm : m % 3 = 2) :
    ∃ d s m₀ : ℕ, 4 * m + 2 = d ^ 2 * s ∧ Squarefree s ∧ Odd d ∧
      ¬ 3 ∣ d ∧ s = 4 * m₀ + 2 ∧ m₀ % 3 = 2 := by
  obtain ⟨s, d, hds, hs⟩ := Nat.sq_mul_squarefree (4 * m + 2)
  have hmod : ((d % 12) ^ 2 % 12 * (s % 12)) % 12 = 10 := by
    rw [← Nat.pow_mod, ← Nat.mul_mod, hds]
    omega
  have hdBound : d % 12 < 12 := Nat.mod_lt _ (by decide)
  have hres : d % 2 = 1 ∧ d % 3 ≠ 0 ∧ s % 12 = 10 := by
    interval_cases hd : d % 12 <;> norm_num [hd] at hmod <;> omega
  obtain ⟨hdOdd, hdThree, hsTwelve⟩ := hres
  refine ⟨d, s, s / 4, hds.symm, hs, Nat.odd_iff.mpr hdOdd, ?_, ?_, ?_⟩
  · exact fun hdvd => hdThree (Nat.mod_eq_zero_of_dvd hdvd)
  · omega
  · omega

/-- Multiplying the roots by an odd factor preserves parity and balance. -/
theorem balanced_scale {n d : ℤ} (hd : Odd d) (hn : (∃ e a b : ℤ, Even e ∧ Odd a ∧ Odd b ∧ |e| ≤ 2 * max |a| |b| ∧
      e^2 + a^2 + b^2 = n)) :
    (∃ e a b : ℤ, Even e ∧ Odd a ∧ Odd b ∧ |e| ≤ 2 * max |a| |b| ∧
      e^2 + a^2 + b^2 = (d ^ 2 * n)) := by
  obtain ⟨e, a, b, he, ha, hb, hle, hs⟩ := hn
  refine ⟨d * e, d * a, d * b, he.mul_left d, hd.mul ha, hd.mul hb, ?_, ?_⟩
  · simp only [abs_mul]
    calc
      |d| * |e| ≤ |d| * (2 * max |a| |b|) := mul_le_mul_of_nonneg_left hle (abs_nonneg d)
      _ = 2 * max (|d| * |a|) (|d| * |b|) := by
        rw [← mul_max_of_nonneg _ _ (abs_nonneg d)]
        ring
  · calc
      (d * e) ^ 2 + (d * a) ^ 2 + (d * b) ^ 2 =
          d ^ 2 * (e ^ 2 + a ^ 2 + b ^ 2) := by ring
      _ = d ^ 2 * n := by rw [hs]

/-- It suffices to construct balanced representations for squarefree members
of the residue class. -/
theorem balanced_of_squarefree
    (h : ∀ m : ℕ, m % 3 = 2 → Squarefree (4 * m + 2) → (∃ e a b : ℤ, Even e ∧ Odd a ∧ Odd b ∧ |e| ≤ 2 * max |a| |b| ∧
      e^2 + a^2 + b^2 = (4 * (m : ℤ) + 2)))
    (m : ℕ) (hm : m % 3 = 2) : (∃ e a b : ℤ, Even e ∧ Odd a ∧ Odd b ∧ |e| ≤ 2 * max |a| |b| ∧
      e^2 + a^2 + b^2 = (4 * (m : ℤ) + 2)) := by
  obtain ⟨d, s, m₀, hds, hs, hd, _, hsm, hm₀⟩ := squarefree_core m hm
  have hfactor : 4 * (m : ℤ) + 2 = (d : ℤ) ^ 2 * (4 * (m₀ : ℤ) + 2) := by
    rw [hsm] at hds
    exact_mod_cast hds
  rw [hfactor]
  exact balanced_scale hd.natCast (h m₀ hm₀ (hsm ▸ hs))

end Ordered27

namespace Ordered27

theorem binary_witness (m x y z : ℕ)
    (h : 2*x^2+y^2+z^2 = 2*m+1) (ht : x ≤ y+z) :
    ∃ e a b : ℤ, Even e ∧ Odd a ∧ Odd b ∧ |e| ≤ 2*max |a| |b| ∧
      e^2+a^2+b^2 = 4*(m:ℤ)+2 := by
  have hi : 2*(x:ℤ)^2+(y:ℤ)^2+(z:ℤ)^2 = 2*(m:ℤ)+1 := by exact_mod_cast h
  have hp : Odd ((y:ℤ)+(z:ℤ)) := by
    have hs : Odd (((y:ℤ)+(z:ℤ))^2) := by
      refine ⟨(m:ℤ) - (x:ℤ)^2 + (y:ℤ)*z, ?_⟩
      linarith
    obtain ⟨k,hk⟩ := hs
    have hh : ((y:ℤ)+z)^2 % 2 = 1 := by omega
    rw [pow_two, Int.mul_emod] at hh
    have hr := Int.emod_nonneg ((y:ℤ)+z) (by decide : (2:ℤ) ≠ 0)
    have hl := Int.emod_lt_of_pos ((y:ℤ)+z) (by decide : (0:ℤ) < 2)
    refine ⟨((y:ℤ)+z)/2, ?_⟩
    by_cases he : ((y:ℤ)+z)%2 = 0
    · simp [he] at hh
    · omega
  refine ⟨2*(x:ℤ), (y:ℤ)+z, (y:ℤ)-z, ⟨x, by ring⟩, hp, ?_, ?_, ?_⟩
  · obtain ⟨k,hk⟩ := hp
    exact ⟨k-z, by linarith⟩
  · rw [abs_of_nonneg (by positivity : 0 ≤ 2*(x:ℤ))]
    have ht' : (x:ℤ) ≤ (y:ℤ)+z := by exact_mod_cast ht
    exact mul_le_mul_of_nonneg_left
      (ht'.trans ((le_abs_self _).trans (le_max_left _ _))) (by decide)
  · linarith

theorem binary_triangle (m x y z : ℕ)
    (h : 2*x^2+y^2+z^2 = 2*m+1) (hx : 3*x^2 ≤ 2*m+1) : x ≤ y+z := by
  by_contra! hn
  nlinarith [Nat.mul_self_lt_mul_self hn]

theorem binary_reverse (m : ℕ)
    (h : ∃ x u v : ℕ, x ≤ 2*u+1 ∧ x^2+u*(u+1)+v*(v+1)=m) :
    ∃ x y z : ℕ, 2*x^2+y^2+z^2=2*m+1 ∧ x ≤ y+z := by
  obtain ⟨x,u,v,hx,rfl⟩ := h
  rcases le_total u v with huv | hvu
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le huv
    exact ⟨x,u+(u+k)+1,k,by ring,by omega⟩
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hvu
    exact ⟨x,(v+k)+v+1,k,by ring,by omega⟩

end Ordered27

namespace Ordered27

open OMA.R_oeis_a275678_R2.OrderedOblong

theorem balanced_five (m : ℕ)
    (hm : (4*m+2)%5 = 1 ∨ (4*m+2)%5 = 4) : (∃ e a b : ℤ, Even e ∧ Odd a ∧ Odd b ∧ |e| ≤ 2 * max |a| |b| ∧
      e^2 + a^2 + b^2 = (4*(m:ℤ)+2)) := by
  obtain ⟨e,a,b,he0,he,ha,hb,hn⟩ := start_squares m
  obtain ⟨A,B,hA,hB,hs,hp⟩ := odd_sum_sq_clear_five a b ha hb
  have hs' : e^2 + A^2 + B^2 = 4*(m:ℤ)+2 := by linarith only [hs, hn]
  have hr : (e^2 + A^2 + B^2)%5 = 1 ∨ (e^2 + A^2 + B^2)%5 = 4 := by
    rw [hs']
    omega
  rcases residue5 e A B hr hp with h | h
  · obtain ⟨E,C,D,hE,hC,hD,hN,hL⟩ := rotate5 e A B he hA hB he0 h
    exact ⟨E,C,D,hE,hC,hD,hL,hN.trans hs'⟩
  · obtain ⟨E,C,D,hE,hC,hD,hN,hL⟩ := rotate5 e B A he hB hA he0 h
    exact ⟨E,C,D,hE,hC,hD,hL,by linarith only [hN,hs']⟩

theorem balanced_seven (m : ℕ)
    (hm : (4*m+2)%7 = 0 ∨ (4*m+2)%7 = 3 ∨ (4*m+2)%7 = 5 ∨ (4*m+2)%7 = 6) :
    (∃ e a b : ℤ, Even e ∧ Odd a ∧ Odd b ∧ |e| ≤ 2 * max |a| |b| ∧
      e^2 + a^2 + b^2 = (4*(m:ℤ)+2)) := by
  obtain ⟨e,a,b,he0,he,ha,hb,hn⟩ := start_squares m
  have hr : (e^2+a^2+b^2)%7 = 0 ∨ (e^2+a^2+b^2)%7 = 3 ∨
      (e^2+a^2+b^2)%7 = 5 ∨ (e^2+a^2+b^2)%7 = 6 := by rw [hn]; omega
  obtain ⟨E,C,D,hE,hC,hD,hN,hL⟩ := rotate7 e a b he ha hb he0 hr
  exact ⟨E,C,D,hE,hC,hD,hL,hN.trans hn⟩

/-- Reuse the parent reduction's integral reflection in the two classes modulo three. -/
theorem balanced_three (m : ℕ) (hm : m%3 ≠ 2) : (∃ e a b : ℤ, Even e ∧ Odd a ∧ Odd b ∧ |e| ≤ 2 * max |a| |b| ∧
      e^2 + a^2 + b^2 = (4*(m:ℤ)+2)) := by
  obtain ⟨e,a,b,he0,he,ha,hb,hn⟩ := start_squares m
  by_cases good : |e| ≤ 2 * max |a| |b|
  · exact ⟨e,a,b,he,ha,hb,good,hn⟩
  have hmod : (e^2+a^2+b^2)%3 ≠ 1 := by rw [hn]; omega
  obtain ⟨A,B,hA,hB,q,hs⟩ := signs_mod_three e a b hmod
  have facts {a A : ℤ} (h : A = a ∨ A = -a) :
      A^2 = a^2 ∧ |A| = |a| ∧ (Odd a → Odd A) := by
    rcases h with rfl | rfl <;> simp
  obtain ⟨sqA,absA,oddA⟩ := facts hA
  obtain ⟨sqB,absB,oddB⟩ := facts hB
  rw [abs_of_nonneg he0] at good
  have da : 2 * |A| < e := by rw [absA]; have := le_max_left |a| |b|; omega
  have db : 2 * |B| < e := by rw [absB]; have := le_max_right |a| |b|; omega
  obtain ⟨E,C,D,hE,hC,hD,hN,hL⟩ :=
    reflect_balances e A B q he (oddA ha) (oddB hb) da db hs
  exact ⟨E,C,D,hE,hC,hD,hL,by simpa only [hN,sqA,sqB] using hn⟩

/-- The original A275678 positivity claim on the locally covered classes and
all odd square dilations of their three-square norms, with arbitrary powers of four. -/
theorem positive_of_local_kernel (m t d j : ℕ) (hd : Odd d)
    (hf : 4*t+2 = d^2*(4*m+2))
    (hl : m%3 ≠ 2 ∨ ((4*m+2)%5 = 1 ∨ (4*m+2)%5 = 4) ∨
      ((4*m+2)%7 = 0 ∨ (4*m+2)%7 = 3 ∨ (4*m+2)%7 = 5 ∨ (4*m+2)%7 = 6)) :
    0 < OMA.S_oeis_a275678.a (4^j*(4*t+3)) := by
  have hbase : (∃ e a b : ℤ, Even e ∧ Odd a ∧ Odd b ∧ |e| ≤ 2 * max |a| |b| ∧
      e^2 + a^2 + b^2 = (4*(m:ℤ)+2)) := hl.elim (balanced_three m) (fun h => h.elim (balanced_five m) (balanced_seven m))
  have hz : 4*(t:ℤ)+2 = (d:ℤ)^2*(4*(m:ℤ)+2) := by exact_mod_cast hf
  obtain ⟨e,a,b,he,ha,hb,hle,hn⟩ := balanced_scale hd.natCast hbase
  obtain ⟨x,u,v,hxu,h⟩ := of_balanced t e a b he ha hb (hn.trans hz.symm) hle
  induction j with
  | zero =>
    simp only [pow_zero, one_mul]
    apply OMA.R_oeis_a275678_R2.positive_of_witness (k := 0) (z := 2*v+1) hxu
    simp only [pow_zero, one_mul]
    nlinarith only [h]
  | succ j ih =>
    rw [pow_succ', Nat.mul_assoc, OMA.R_oeis_a275678_R2.scale_four]
    exact ih

/-- Count the residue classes of m modulo 105 covered before any square factors are removed. -/
theorem covered_classes :
    ((Finset.range 105).filter (fun m => m%3 ≠ 2 ∨ ((4*m+2)%5 = 1 ∨ (4*m+2)%5 = 4) ∨
    ((4*m+2)%7 = 0 ∨ (4*m+2)%7 = 3 ∨ (4*m+2)%7 = 5 ∨ (4*m+2)%7 = 6))).card = 96 := by
  decide

end Ordered27

namespace OMA.R_oeis_a275678_R2_H3_R1

open Ordered27

/-- The remaining squarefree norms divisible by five. -/
def H1 : Prop := ∀ m : ℕ, m%3 = 2 → Squarefree (4*m+2) → (4*m+2)%5 = 0 →
  ((4*m+2)%7 = 1 ∨ (4*m+2)%7 = 2 ∨ (4*m+2)%7 = 4) →
  ∃ x y z : ℕ, 2*x^2+y^2+z^2 = 2*m+1 ∧ x ≤ y+z

/-- The remaining squarefree norms that are quadratic nonresidues modulo five. -/
def H2 : Prop := ∀ m : ℕ, m%3 = 2 → Squarefree (4*m+2) →
  ((4*m+2)%5 = 2 ∨ (4*m+2)%5 = 3) →
  ((4*m+2)%7 = 1 ∨ (4*m+2)%7 = 2 ∨ (4*m+2)%7 = 4) →
  ∃ x y z : ℕ, 2*x^2+y^2+z^2 = 2*m+1 ∧ x ≤ y+z

theorem other_five (n : ℕ) (h : ¬ (n%5 = 1 ∨ n%5 = 4)) (h₀ : n%5 ≠ 0) :
    n%5 = 2 ∨ n%5 = 3 := by omega

theorem other_seven (n : ℕ) (h : ¬ (n%7 = 0 ∨ n%7 = 3 ∨ n%7 = 5 ∨ n%7 = 6)) :
    n%7 = 1 ∨ n%7 = 2 ∨ n%7 = 4 := by omega

theorem main : H1 → H2 → OMA.R_oeis_a275678_R2.H3 := by
  intro h₁ h₂ m hm
  have core : ∀ m : ℕ, m%3 = 2 → Squarefree (4*m+2) → (∃ e a b : ℤ, Even e ∧ Odd a ∧ Odd b ∧ |e| ≤ 2 * max |a| |b| ∧
      e^2 + a^2 + b^2 = (4*(m:ℤ)+2)) := by
    intro m hm hs
    by_cases hf : (4*m+2)%5 = 1 ∨ (4*m+2)%5 = 4
    · exact balanced_five m hf
    by_cases hg : (4*m+2)%7 = 0 ∨ (4*m+2)%7 = 3 ∨ (4*m+2)%7 = 5 ∨ (4*m+2)%7 = 6
    · exact balanced_seven m hg
    have hg' := other_seven _ hg
    have hw : ∃ x y z : ℕ, 2*x^2+y^2+z^2 = 2*m+1 ∧ x ≤ y+z := by
      by_cases h₀ : (4*m+2)%5 = 0
      · exact h₁ m hm hs h₀ hg'
      · exact h₂ m hm hs (other_five _ hf h₀) hg'
    obtain ⟨x,y,z,hn,ht⟩ := hw
    exact binary_witness m x y z hn ht
  obtain ⟨e,a,b,he,ha,hb,hle,hn⟩ := balanced_of_squarefree core m hm
  exact OMA.R_oeis_a275678_R2.OrderedOblong.of_balanced m e a b he ha hb hn hle

theorem necessary (h : OMA.R_oeis_a275678_R2.H3) : H1 ∧ H2 := by
  constructor <;> intro m hm _ _ _ <;> exact binary_reverse m (h m hm)

end OMA.R_oeis_a275678_R2_H3_R1
