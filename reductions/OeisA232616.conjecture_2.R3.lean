import FormalConjectures.OEIS.«232616»
import Mathlib

/-
Effective reduction of Sun's minus-sign equation.

The first input is the fixed δ = 1/6 case of OpenAI's explicit_abc_bound,
openai/math 0a7d702ba75db81ba09de7600adeefcd637588c1,
lean/OAI/NumberTheory/ABC/Effective/{Statement,Main}.lean.
At this exponent η = 1/8 and the Witt length is 2^512000. This input
is an explicit hypothesis. No external proof is imported.

The common-divisor radical estimate adapts @tox5tox5's argument for
Hall.weak_hall_conjecture.R2.H2 to arbitrary exponents (Apache-2.0).
For X=x^n=y^m+n, one has (xy)^6 ≤ X^5 unless n=m=2, which is impossible.
Thus X^6 ≤ K^6 (xyn)^7 implies X ≤ K^36 n^42. Since n^84 ≤ 84^84 2^n,
this bounds X independently of all four variables.
-/

namespace OMA.R_OeisA232616_conjecture_2_R3

private lemma rad_mul (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) :
    (x*y).primeFactors.prod id ≤ x.primeFactors.prod id * y.primeFactors.prod id := by
  rw [Nat.primeFactors_mul hx hy, ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos)

private lemma rad_pow {a x k : ℕ} (hx : x ≠ 0) (ha : a ∣ x^k) :
    a.primeFactors.prod id ≤ x := by
  have hs : a.primeFactors ⊆ x.primeFactors := by
    intro p hp
    have h := Nat.prime_of_mem_primeFactors hp
    exact Nat.mem_primeFactors.mpr
      ⟨h, h.dvd_of_dvd_pow ((Nat.dvd_of_mem_primeFactors hp).trans ha), hx⟩
  exact (Finset.prod_le_prod_of_subset_of_one_le' hs
    (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_le)).trans
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hx) (Nat.prod_primeFactors_dvd x))

private lemma normalized {K x y n m : ℕ}
    (abc : ∀ a b c : ℕ, 0 < a → 0 < b → a+b=c → a.Coprime b →
      (c:ℝ) ≤ (K:ℝ) * (((a*b*c).primeFactors.prod id : ℕ):ℝ) ^ (1 + 1/6 : ℝ))
    (hx : 1 < x) (hy : 1 < y) (hn : 1 < n) (he : y^m + n = x^n) :
    (x^n)^6 ≤ K^6 * (x*y*n)^7 := by
  let g := Nat.gcd (y^m) n
  let a := y^m / g
  let b := n / g
  let c := x^n / g
  have hY : 0 < y^m := by positivity
  have hX : 0 < x^n := by positivity
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hY
  have hgy : g ∣ y^m := Nat.gcd_dvd_left _ _
  have hgn : g ∣ n := Nat.gcd_dvd_right _ _
  have hgx : g ∣ x^n := he ▸ dvd_add hgy hgn
  have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd hY hgy) hg
  have hb : 0 < b := Nat.div_pos (Nat.le_of_dvd (by omega) hgn) hg
  have hc : 0 < c := Nat.div_pos (Nat.le_of_dvd hX hgx) hg
  have hab : a+b=c := by unfold a b c; rw [← Nat.add_div_of_dvd_right hgy, he]
  have hcop : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  let R := (a*b*c).primeFactors.prod id
  have hr : g*R ≤ x*y*n := by
    have h1 := rad_pow (by omega : y ≠ 0) (Nat.div_dvd_of_dvd hgy)
    have h2 : b.primeFactors.prod id ≤ b := Nat.le_of_dvd hb (Nat.prod_primeFactors_dvd _)
    have h3 := rad_pow (by omega : x ≠ 0) (Nat.div_dvd_of_dvd hgx)
    have h4 : R ≤ y*b*x :=
      (rad_mul (a*b) c (Nat.mul_ne_zero ha.ne' hb.ne') hc.ne').trans
        (Nat.mul_le_mul ((rad_mul a b ha.ne' hb.ne').trans (Nat.mul_le_mul h1 h2)) h3)
    calc
      _ ≤ g*(y*b*x) := Nat.mul_le_mul_left _ h4
      _ = x*y*(g*b) := by ring
      _ = _ := by rw [show g*b=n from Nat.mul_div_cancel' hgn]
  have hi : c^6 ≤ K^6 * R^7 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) c) (abc a b c ha hb hab hcop) 6
    change (c:ℝ)^6 ≤ ((K:ℝ) * (R:ℝ) ^ (1 + 1/6 : ℝ))^6 at h
    rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg (α := ℝ) R),
      show (1 + 1/6:ℝ)*(6:ℕ) = ((7:ℕ):ℝ) by norm_num, Real.rpow_natCast] at h
    exact_mod_cast h
  calc
    _ = g^6*c^6 := by rw [← mul_pow, show g*c=x^n from Nat.mul_div_cancel' hgx]
    _ ≤ g^7*(K^6*R^7) := Nat.mul_le_mul (Nat.pow_le_pow_right hg (by decide)) hi
    _ = K^6*(g*R)^7 := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _)

private lemma absorb (n : ℕ) : n^84 ≤ 84^84 * 2^n := by
  have h : n ≤ 84*2^(n/84) := by have : n/84 < 2^(n/84) := Nat.lt_two_pow_self; omega
  refine (Nat.pow_le_pow_left h 84).trans ?_
  rw [mul_pow, ← pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

private lemma heights {x y n m : ℕ} (hx : 1 < x) (hy : 1 < y) (hn : 1 < n)
    (hm : 1 < m) (he : y^m + n = x^n) : (x*y)^6 ≤ (x^n)^5 := by
  have hy' : y^m ≤ x^n := by omega
  have aux (u k r : ℕ) (hu : 1 < u) (hb : u^k ≤ x^n) (hr : 6 ≤ k*r) :
      u^6 ≤ (x^n)^r := by
    refine le_trans (Nat.pow_le_pow_right (by omega : 0 < u) hr) ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left hb _
  rw [mul_pow]
  by_cases hn3 : 3 ≤ n
  · rw [show 5 = 2+3 from rfl, pow_add]
    exact Nat.mul_le_mul (aux x n 2 hx le_rfl (by omega)) (aux y m 3 hy hy' (by omega))
  have hm3 : 3 ≤ m := by
    by_contra! h
    rw [show n = 2 by omega, show m = 2 by omega] at he
    have hyx : y < x := by nlinarith
    nlinarith [Nat.pow_le_pow_left hyx 2]
  rw [show 5 = 3+2 from rfl, pow_add]
  exact Nat.mul_le_mul (aux x n 3 hx le_rfl (by omega)) (aux y m 2 hy hy' (by omega))

private lemma cutoff (X U K n : ℕ) (hX : 0 < X) (hu : U^6 ≤ X^5)
    (hn : 2^n ≤ X) (hi : X^6 ≤ K^6 * (U*n)^7) : X ≤ K^72 * 84^84 := by
  have hstep : X ≤ K^36 * n^42 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hX 35)
    calc
      X*X^35 = (X^6)^6 := by ring
      _ ≤ (K^6*(U*n)^7)^6 := Nat.pow_le_pow_left hi _
      _ = K^36*n^42*(U^6)^7 := by ring
      _ ≤ K^36*n^42*(X^5)^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ hX
  calc
    X*X = X^2 := (pow_two _).symm
    _ ≤ (K^36*n^42)^2 := Nat.pow_le_pow_left hstep _
    _ = K^72*n^84 := by ring
    _ ≤ K^72*(84^84*2^n) := Nat.mul_le_mul_left _ (absorb n)
    _ ≤ K^72*(84^84*X) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn)
    _ = _ := by rw [mul_assoc]

def H1 : Prop :=
  ∀ w d h K : ℕ, w = 2^512000 → d = 2^(w^50) → h = 2^(d^3) → K = 3^h →
    ∀ a b c : ℕ, 0 < a → 0 < b → a+b=c → a.Coprime b →
    (c:ℝ) ≤ (K:ℝ) * (((a*b*c).primeFactors.prod id : ℕ):ℝ) ^ (1 + 1/6 : ℝ)

/-- Finite search, with the bound stated on the largest power. -/
def H2 : Prop :=
  ∀ w d h K : ℕ, w = 2^512000 → d = 2^(w^50) → h = 2^(d^3) → K = 3^h →
    ∀ x y n m : ℕ, 1 < x → 1 < y → 1 < n → 1 < m →
    x^n ≤ K^72 * 84^84 → x^n - n = y^m →
    (x = 2 ∧ n = 5 ∧ y = 3 ∧ m = 3) ∨ (x = 2 ∧ n = 7 ∧ y = 11 ∧ m = 2)

theorem main : H1 → H2 → type_of% @OeisA232616.conjecture_2 := by
  intro h1 h2 x y n m hx hy hn hm
  constructor
  · intro he
    have hy0 : 0 < y^m := by positivity
    have hsum : y^m+n=x^n := by omega
    let w : ℕ := 2^512000
    let d : ℕ := 2^(w^50)
    let h : ℕ := 2^(d^3)
    let K : ℕ := 3^h
    have hi := normalized (h1 w d h K rfl rfl rfl rfl) hx hy hn hsum
    exact h2 w d h K rfl rfl rfl rfl x y n m hx hy hn hm
      (cutoff (x^n) (x*y) K n (by positivity) (heights hx hy hn hm hsum)
        (Nat.pow_le_pow_left hx _) hi) he
  · rintro (⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩) <;> decide

end OMA.R_OeisA232616_conjecture_2_R3
