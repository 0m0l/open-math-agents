import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# Equal-size square reduction for all cube-free four-prime orders

For any cube-free order `N = p^(i+1) * q^(j+1) * r^(k+1) * l^(m+1)` (`p < q < r < l` primes,
`i, j, k, m ≤ 1`) admitting a primitive formally dual pair `(S, T)`:
1. Since `N` is cube-free, `S.card.gcd (T.card^2)` is squarefree, so `CrossingPrimeBound` applies
   with `H = 1`: for any prime `x ∤ S.card` with `x^(e+1) ∣ T.card`,
   `x^(e+1) * S.card.totient < S.card`.
2. Since `S.card` is supported on at most the 3 primes of `{p, q, r, l} \ {x}`,
   `S.card / S.card.totient ≤ (a / (a-1)) * (b / (b-1)) * (c / (c-1))`:
   - `x ≥ 5`: `5 < 15/4`, impossible;
   - `x = 3`: `3 < 35/12`, impossible;
   - `x = 2, e ≥ 1`: `4 < 35/16`, impossible.
   By symmetry on `(T, S)`, every odd prime in `{p, q, r, l}` divides both `S.card` and `T.card`,
   and if `p = 2` then `2^2` cannot lie entirely on one side.
3. The sole remaining unequal case `N = 2 * g^2`, `g = q * r * l` odd squarefree, with sizes
   `g` and `2 * g`, is eliminated by the order-2 Fourier identity:
   `2 * g * (|S_0| - |S_1|)^2 = g^2 * nu T (N / 2)` forces `g ∣ (|S_0| - |S_1|)`; since `g` is
   odd, `|S_0| - |S_1| ≠ 0`, forcing `||S_0| - |S_1|| = g` and contradicting primitivity.

Hence `i = j = k = m = 1` and `S.card = T.card = p * q * r * l`.
-/

namespace FourPrimeCubeFreeEqual

open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset

private lemma dvd_val_iff_cast_eq_zero {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N) (x : ZMod N) :
    m ∣ x.val ↔ ZMod.castHom hmN (ZMod m) x = 0 := by
  have hcast : ZMod.castHom hmN (ZMod m) x = (x.val : ZMod m) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
  rw [hcast, ZMod.natCast_eq_zero_iff]

private lemma chi_half_eq {N : ℕ} [NeZero N] (h2N : 2 ∣ N) (x : ZMod N) :
    chi N ((N / 2 : ℕ) : ZMod N) x =
      if ZMod.castHom h2N (ZMod 2) x = 0 then (1 : ℂ) else -1 := by
  have hk : (((N / 2 * x.val : ℕ) : ℤ) : ZMod N) = x * ((N / 2 : ℕ) : ZMod N) := by
    rw [Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm]
  rw [chi_eq_exp_of_intCast _ x _ hk]
  have h2mul : 2 * (N / 2) = N := Nat.mul_div_cancel' h2N
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h2mulC : (2 : ℂ) * ((N / 2 : ℕ) : ℂ) = (N : ℂ) := by exact_mod_cast h2mul
  have hexp :
      2 * Real.pi * Complex.I * ((N / 2 * x.val : ℕ) : ℂ) / (N : ℂ) =
        (x.val : ℂ) * (Real.pi * Complex.I) := by
    rw [Nat.cast_mul]
    have hnum : 2 * Real.pi * Complex.I * (((N / 2 : ℕ) : ℂ) * (x.val : ℂ)) =
        ((2 : ℂ) * ((N / 2 : ℕ) : ℂ)) * ((x.val : ℂ) * (Real.pi * Complex.I)) := by ring
    rw [hnum, h2mulC, mul_div_cancel_left₀ _ hN_ne]
  rw [Int.cast_natCast, hexp, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  by_cases h0 : ZMod.castHom h2N (ZMod 2) x = 0
  · rw [if_pos h0]
    obtain ⟨k, hk2⟩ := (dvd_val_iff_cast_eq_zero h2N x).mpr h0
    rw [hk2, pow_mul]
    norm_num
  · rw [if_neg h0]
    have hnd : ¬ 2 ∣ x.val := fun h => h0 ((dvd_val_iff_cast_eq_zero h2N x).mp h)
    have hodd : x.val % 2 = 1 := by omega
    have hrep : x.val = 2 * (x.val / 2) + 1 := by omega
    rw [hrep, pow_add, pow_mul, pow_one]
    norm_num

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma order2_parity_odd_squarefree {N g : ℕ} [NeZero N] {S T : Finset (ZMod N)}
    (hd : IsFormallyDual S T) (hprim : IsPrimitive S)
    (hodd : g % 2 = 1) (hsq : Squarefree g)
    (hN : N = 2 * g ^ 2) (hSc : S.card = g) (hTc : T.card = 2 * g) : False := by
  have h2N : 2 ∣ N := ⟨g ^ 2, hN⟩
  let f2 := ZMod.castHom h2N (ZMod 2)
  let S0 := S.filter fun x => f2 x = 0
  let S1 := S.filter fun x => f2 x = 1
  have hdisj : Disjoint S0 S1 := by
    rw [disjoint_left]
    intro x h0 h1
    have e0 := (mem_filter.mp h0).2
    have e1 := (mem_filter.mp h1).2
    rw [e0] at e1
    exact zero_ne_one e1
  have hunion : S0 ∪ S1 = S := by
    ext x
    simp only [S0, S1, mem_union, mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx; rcases zmod2_cases (f2 x) with h0 | h1
      · exact Or.inl ⟨hx, h0⟩
      · exact Or.inr ⟨hx, h1⟩
  have hsum_card : S0.card + S1.card = g := by
    rw [← card_union_of_disjoint hdisj, hunion, hSc]
  have hsum_chi : (∑ s ∈ S, chi N ((N / 2 : ℕ) : ZMod N) s) =
      (((S0.card : ℤ) - (S1.card : ℤ) : ℤ) : ℂ) := by
    rw [← hunion, sum_union hdisj]
    have h0 : ∑ s ∈ S0, chi N ((N / 2 : ℕ) : ZMod N) s = (S0.card : ℂ) := by
      calc ∑ s ∈ S0, chi N ((N / 2 : ℕ) : ZMod N) s
          = ∑ _s ∈ S0, (1 : ℂ) := sum_congr rfl fun s hs => by
              rw [chi_half_eq h2N, if_pos (mem_filter.mp hs).2]
        _ = (S0.card : ℂ) := by simp
    have h1 : ∑ s ∈ S1, chi N ((N / 2 : ℕ) : ZMod N) s = -(S1.card : ℂ) := by
      calc ∑ s ∈ S1, chi N ((N / 2 : ℕ) : ZMod N) s
          = ∑ _s ∈ S1, (-1 : ℂ) := sum_congr rfl fun s hs => by
              have hne : f2 s ≠ 0 := by rw [(mem_filter.mp hs).2]; exact one_ne_zero
              rw [chi_half_eq h2N, if_neg hne]
        _ = -(S1.card : ℂ) := by simp
    rw [h0, h1]
    push_cast
    ring
  have hdual := hd.2.2 ((N / 2 : ℕ) : ZMod N)
  rw [hsum_chi, hSc, hTc] at hdual
  let diff : ℤ := (S0.card : ℤ) - (S1.card : ℤ)
  have hnorm : ‖(diff : ℂ)‖ ^ 2 = ((diff.natAbs ^ 2 : ℕ) : ℝ) := by
    rw [Complex.norm_intCast, sq, sq]
    have h := Int.natAbs_mul_self' diff
    have hr : (|(diff : ℝ)| * |(diff : ℝ)|) = ((diff * diff : ℤ) : ℝ) := by
      rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]
      push_cast
      rfl
    rw [hr, ← h]
    norm_cast
  rw [hnorm] at hdual
  have hnat : 2 * g * diff.natAbs ^ 2 = g ^ 2 * nu T ((N / 2 : ℕ) : ZMod N) := by
    exact_mod_cast hdual
  have hg_pos : 0 < g := hSc ▸ hd.1.card_pos
  have hcancel : 2 * diff.natAbs ^ 2 = g * nu T ((N / 2 : ℕ) : ZMod N) := by
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    calc g * (2 * diff.natAbs ^ 2) = 2 * g * diff.natAbs ^ 2 := by ring
      _ = g ^ 2 * nu T ((N / 2 : ℕ) : ZMod N) := hnat
      _ = g * (g * nu T ((N / 2 : ℕ) : ZMod N)) := by ring
  have hg_dvd_sq : g ∣ diff.natAbs ^ 2 := by
    have hcop : g.Coprime 2 := by
      rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
      omega
    exact hcop.dvd_of_dvd_mul_left ⟨nu T ((N / 2 : ℕ) : ZMod N), hcancel⟩
  have hg_dvd_diff : g ∣ diff.natAbs := by
    by_cases h0 : diff.natAbs = 0
    · rw [h0]; exact dvd_zero _
    rw [← Nat.factorization_le_iff_dvd hg_pos.ne' h0]
    intro p
    by_cases hp : p.Prime
    · have hle := (Nat.factorization_le_iff_dvd hg_pos.ne' (pow_ne_zero 2 h0)).mpr hg_dvd_sq p
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hle
      have hsq1 : g.factorization p ≤ 1 := by
        by_contra hgt
        have hp2 : p ^ 2 ∣ g := (hp.pow_dvd_iff_le_factorization hg_pos.ne').mpr (by omega)
        rw [sq] at hp2
        exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hp2))
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
  have hdiff_ne : diff.natAbs ≠ 0 := by
    intro h0
    have heq : S0.card = S1.card := by omega
    omega
  have hdiff_le : diff.natAbs ≤ g := by omega
  have hdiff_eq : diff.natAbs = g :=
    le_antisymm hdiff_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hdiff_ne) hg_dvd_diff)
  have hzero : S0.card = 0 ∨ S1.card = 0 := by omega
  let φ : ZMod N →+ ZMod 2 := f2.toAddMonoidHom
  have hker : φ.ker ≠ ⊤ := by
    intro htop
    have h1 : (1 : ZMod N) ∈ φ.ker := htop ▸ AddSubgroup.mem_top 1
    change f2 1 = 0 at h1
    rw [map_one] at h1
    exact one_ne_zero h1
  obtain ⟨s0, hs0⟩ := hd.1
  apply hprim.1 φ.ker hker s0
  intro s hs
  change f2 (s - s0) = 0
  rw [map_sub, sub_eq_zero]
  rcases hzero with h0 | h1
  · have hS0e : S0 = ∅ := card_eq_zero.mp h0
    have hf : ∀ x ∈ S, f2 x = 1 := fun x hx => by
      rcases zmod2_cases (f2 x) with hx0 | hx1
      · exfalso
        have : x ∈ S0 := mem_filter.mpr ⟨hx, hx0⟩
        rw [hS0e] at this
        exact notMem_empty x this
      · exact hx1
    rw [hf s hs, hf s0 hs0]
  · have hS1e : S1 = ∅ := card_eq_zero.mp h1
    have hf : ∀ x ∈ S, f2 x = 0 := fun x hx => by
      rcases zmod2_cases (f2 x) with hx0 | hx1
      · exact hx0
      · exfalso
        have : x ∈ S1 := mem_filter.mpr ⟨hx, hx1⟩
        rw [hS1e] at this
        exact notMem_empty x this
    rw [hf s hs, hf s0 hs0]

private lemma totient_prime_pow_ineq (p e : ℕ) (hp : p.Prime) :
    (p - 1) * p ^ e ≤ p * (p ^ e).totient := by
  cases e with
  | zero =>
    simp only [pow_zero, mul_one, Nat.totient_one]
    exact Nat.sub_le p 1
  | succ n =>
    rw [Nat.totient_prime_pow_succ hp, pow_succ']
    have : (p - 1) * (p * p ^ n) = p * (p ^ n * (p - 1)) := by ring
    exact le_of_eq this

private lemma three_prime_totient_bound {X a b c : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hX_pos : 0 < X) (hX_supp : ∀ π : ℕ, π.Prime → π ∣ X → π = a ∨ π = b ∨ π = c) :
    (a - 1) * (b - 1) * (c - 1) * X ≤ a * b * c * X.totient := by
  have hsub : X.primeFactors ⊆ ({a, b, c} : Finset ℕ) := by
    intro π hπ
    rw [Nat.mem_primeFactors] at hπ
    rcases hX_supp π hπ.1 hπ.2.1 with rfl | rfl | rfl <;> simp
  have hX_eq : X = a ^ (X.factorization a) * b ^ (X.factorization b) * c ^ (X.factorization c) := by
    have hprod : X = ∏ π ∈ ({a, b, c} : Finset ℕ), π ^ (X.factorization π) := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hX_pos.ne']
      refine prod_subset hsub fun π _ hnot => ?_
      have hz : X.factorization π = 0 := by
        by_contra hne
        have hs : π ∈ X.factorization.support := Finsupp.mem_support_iff.mpr hne
        rw [Nat.support_factorization] at hs
        exact hnot hs
      dsimp only
      rw [hz, pow_zero]
    calc X = ∏ π ∈ ({a, b, c} : Finset ℕ), π ^ (X.factorization π) := hprod
      _ = a ^ (X.factorization a) * b ^ (X.factorization b) * c ^ (X.factorization c) := by
          rw [prod_insert (by simp [hab, hac]), prod_insert (by simp [hbc]), prod_singleton]
          ring
  have hcop_ab : (a ^ (X.factorization a)).Coprime (b ^ (X.factorization b)) :=
    (((Nat.coprime_primes ha hb).mpr hab).pow_left _).pow_right _
  have hcop_ac : (a ^ (X.factorization a)).Coprime (c ^ (X.factorization c)) :=
    (((Nat.coprime_primes ha hc).mpr hac).pow_left _).pow_right _
  have hcop_bc : (b ^ (X.factorization b)).Coprime (c ^ (X.factorization c)) :=
    (((Nat.coprime_primes hb hc).mpr hbc).pow_left _).pow_right _
  have htot : X.totient = (a ^ (X.factorization a)).totient * (b ^ (X.factorization b)).totient *
      (c ^ (X.factorization c)).totient := by
    conv_lhs => rw [hX_eq]
    rw [Nat.totient_mul (hcop_ac.mul_left hcop_bc), Nat.totient_mul hcop_ab]
  have h1 := totient_prime_pow_ineq a (X.factorization a) ha
  have h2 := totient_prime_pow_ineq b (X.factorization b) hb
  have h3 := totient_prime_pow_ineq c (X.factorization c) hc
  rw [htot]
  conv_lhs => rw [hX_eq]
  calc (a - 1) * (b - 1) * (c - 1) * (a ^ (X.factorization a) * b ^ (X.factorization b) * c ^ (X.factorization c))
      = ((a - 1) * a ^ (X.factorization a)) * ((b - 1) * b ^ (X.factorization b)) *
        ((c - 1) * c ^ (X.factorization c)) := by ring
    _ ≤ (a * (a ^ (X.factorization a)).totient) * (b * (b ^ (X.factorization b)).totient) *
        (c * (c ^ (X.factorization c)).totient) :=
        Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    _ = a * b * c * ((a ^ (X.factorization a)).totient * (b ^ (X.factorization b)).totient *
        (c ^ (X.factorization c)).totient) := by ring

private lemma gcd_squarefree_of_cubefree {N s t : ℕ}
    (hcf : ∀ π : ℕ, π.Prime → ¬ π ^ 3 ∣ N) (hst : s * t = N) (hs : 0 < s) :
    Squarefree (s.gcd (t ^ 2)) := by
  intro x hx
  by_contra hnu
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hx
    have hpos : 0 < s.gcd (t ^ 2) := Nat.gcd_pos_of_pos_left _ hs
    exact hpos.ne' (zero_dvd_iff.mp hx)
  have hx1 : x ≠ 1 := fun h1 => hnu (h1 ▸ isUnit_one)
  let π := x.minFac
  have hπ : π.Prime := Nat.minFac_prime hx1
  have hπx : π ∣ x := Nat.minFac_dvd x
  have hπ2 : π ^ 2 ∣ s.gcd (t ^ 2) := (sq π ▸ Nat.mul_dvd_mul hπx hπx).trans hx
  have hπs : π ^ 2 ∣ s := hπ2.trans (Nat.gcd_dvd_left _ _)
  have hπt2 : π ^ 2 ∣ t ^ 2 := hπ2.trans (Nat.gcd_dvd_right _ _)
  have hπt : π ∣ t := hπ.dvd_of_dvd_pow ((dvd_pow_self π (by decide : 2 ≠ 0)).trans hπt2)
  have hπ3 : π ^ 3 ∣ N := by
    rw [← hst, show π ^ 3 = π ^ 2 * π by ring]
    exact Nat.mul_dvd_mul hπs hπt
  exact hcf π hπ hπ3

private lemma no_prime_pow_one_side {N p q r l i j k m s t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hl : l.Prime)
    (hpq : p < q) (hqr : q < r) (hrl : r < l)
    (hi : i ≤ 1) (hj : j ≤ 1) (hk : k ≤ 1) (hm : m ≤ 1)
    (hN : N = p ^ (i + 1) * q ^ (j + 1) * r ^ (k + 1) * l ^ (m + 1))
    (hst : s * t = N) (hs_pos : 0 < s)
    (hbound : ∀ q0 e D H : ℕ, q0.Prime → ¬ q0 ∣ s → q0 ^ (e + 1) ∣ t →
      s.gcd (t ^ 2) = D * H ^ 2 → Squarefree D →
      q0 ^ (e + 1) * s.totient < H * s) :
    (q ∣ s) ∧ (r ∣ s) ∧ (l ∣ s) ∧ (3 ≤ p → p ∣ s) ∧ (¬ p ∣ s → ¬ p ^ 2 ∣ t) := by
  have hN_pos : 0 < N := by
    rw [hN]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _))
      (pow_pos hr.pos _)) (pow_pos hl.pos _)
  have hdiv_mem : ∀ π : ℕ, π.Prime → π ∣ N → π = p ∨ π = q ∨ π = r ∨ π = l := by
    intro π hπ hπN
    rw [hN] at hπN
    rcases hπ.dvd_mul.mp hπN with h1 | h4
    · rcases hπ.dvd_mul.mp h1 with h2 | h3
      · rcases hπ.dvd_mul.mp h2 with h5 | h6
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hπ hp).mp (hπ.dvd_of_dvd_pow h5))
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hπ hq).mp (hπ.dvd_of_dvd_pow h6)))
      · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hπ hr).mp (hπ.dvd_of_dvd_pow h3))))
    · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hπ hl).mp (hπ.dvd_of_dvd_pow h4))))
  have hcf : ∀ π : ℕ, π.Prime → ¬ π ^ 3 ∣ N := by
    intro π hπ hπ3
    have hfac : N.factorization π ≤ 2 := by
      rw [hN, Nat.factorization_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp.ne_zero)
          (pow_ne_zero _ hq.ne_zero)) (pow_ne_zero _ hr.ne_zero)) (pow_ne_zero _ hl.ne_zero),
        Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ hp.ne_zero)
          (pow_ne_zero _ hq.ne_zero)) (pow_ne_zero _ hr.ne_zero),
        Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)]
      simp only [Finsupp.add_apply, hp.factorization_pow, hq.factorization_pow,
        hr.factorization_pow, hl.factorization_pow, Finsupp.single_apply]
      by_cases e1 : p = π <;> by_cases e2 : q = π <;> by_cases e3 : r = π <;> by_cases e4 : l = π <;>
        simp [e1, e2, e3, e4] <;> omega
    have h3 : 3 ≤ N.factorization π := (hπ.pow_dvd_iff_le_factorization hN_pos.ne').mp hπ3
    omega
  have hsqD : Squarefree (s.gcd (t ^ 2)) := gcd_squarefree_of_cubefree hcf hst hs_pos
  have hkill : ∀ (x e a b c : ℕ), x.Prime → a.Prime → b.Prime → c.Prime →
      a < b → b < c → x ≠ a → x ≠ b → x ≠ c →
      (∀ π : ℕ, π.Prime → π ∣ s → π = a ∨ π = b ∨ π = c) →
      ¬ x ∣ s → x ^ (e + 1) ∣ t →
      x ^ (e + 1) * (a - 1) * (b - 1) * (c - 1) < a * b * c := by
    intro x e a b c hx ha hb hc hab hbc hxa hxb hxc hsupp hxs hxt
    have hb1 := hbound x e (s.gcd (t ^ 2)) 1 hx hxs hxt (by ring) hsqD
    rw [one_mul] at hb1
    have htb := three_prime_totient_bound ha hb hc hab.ne (hab.trans hbc).ne hbc.ne hs_pos hsupp
    have hmul : x ^ (e + 1) * (a - 1) * (b - 1) * (c - 1) * s < a * b * c * s := by
      calc x ^ (e + 1) * (a - 1) * (b - 1) * (c - 1) * s
          = x ^ (e + 1) * ((a - 1) * (b - 1) * (c - 1) * s) := by ring
        _ ≤ x ^ (e + 1) * (a * b * c * s.totient) := Nat.mul_le_mul_left _ htb
        _ = a * b * c * (x ^ (e + 1) * s.totient) := by ring
        _ < a * b * c * s := Nat.mul_lt_mul_of_pos_left hb1
            (Nat.mul_pos (Nat.mul_pos ha.pos hb.pos) hc.pos)
    exact Nat.lt_of_mul_lt_mul_right hmul
  have harith_ge5 : ∀ (a b c : ℕ), a.Prime → b.Prime → c.Prime → a < b → b < c →
      a * b * c ≤ 5 * (a - 1) * (b - 1) * (c - 1) := by
    intro a b c ha hb hc hab hbc
    have ha2 : 2 ≤ a := ha.two_le
    have hb3 : 3 ≤ b := by omega
    have hc5 : 5 ≤ c := by
      rcases hc.eq_two_or_odd with h2 | hodd <;> omega
    have h1 : a ≤ 2 * (a - 1) := by omega
    have h2 : 2 * b ≤ 3 * (b - 1) := by omega
    have h3 : 4 * c ≤ 5 * (c - 1) := by omega
    have hmul : (a * (2 * b) * (4 * c)) ≤ (2 * (a - 1)) * (3 * (b - 1)) * (5 * (c - 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    have hlhs : a * (2 * b) * (4 * c) = 8 * (a * b * c) := by ring
    have hrhs : (2 * (a - 1)) * (3 * (b - 1)) * (5 * (c - 1)) =
        30 * ((a - 1) * (b - 1) * (c - 1)) := by ring
    have h5 : 5 * (a - 1) * (b - 1) * (c - 1) = 5 * ((a - 1) * (b - 1) * (c - 1)) := by ring
    omega
  have harith_3 : ∀ (a b c : ℕ), a.Prime → b.Prime → c.Prime → a < b → b < c →
      a ≠ 3 → b ≠ 3 → c ≠ 3 →
      a * b * c ≤ 3 * (a - 1) * (b - 1) * (c - 1) := by
    intro a b c ha hb hc hab hbc ha3 hb3 hc3
    have ha2 : 2 ≤ a := ha.two_le
    have hb5 : 5 ≤ b := by
      rcases hb.eq_two_or_odd with h2 | hodd <;> omega
    have hc7 : 7 ≤ c := by
      rcases hc.eq_two_or_odd with h2 | hodd <;> omega
    have h1 : a ≤ 2 * (a - 1) := by omega
    have h2 : 4 * b ≤ 5 * (b - 1) := by omega
    have h3 : 6 * c ≤ 7 * (c - 1) := by omega
    have hmul : (a * (4 * b) * (6 * c)) ≤ (2 * (a - 1)) * (5 * (b - 1)) * (7 * (c - 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    have hlhs : a * (4 * b) * (6 * c) = 24 * (a * b * c) := by ring
    have hrhs : (2 * (a - 1)) * (5 * (b - 1)) * (7 * (c - 1)) =
        70 * ((a - 1) * (b - 1) * (c - 1)) := by ring
    have h3m : 3 * (a - 1) * (b - 1) * (c - 1) = 3 * ((a - 1) * (b - 1) * (c - 1)) := by ring
    omega
  have harith_4 : ∀ (a b c : ℕ), a.Prime → b.Prime → c.Prime → a < b → b < c →
      a ≠ 2 → b ≠ 2 → c ≠ 2 →
      a * b * c ≤ 4 * (a - 1) * (b - 1) * (c - 1) := by
    intro a b c ha hb hc hab hbc ha2 hb2 hc2
    have ha3 : 3 ≤ a := by have := ha.two_le; omega
    have hb5 : 5 ≤ b := by
      rcases hb.eq_two_or_odd with h2 | hodd <;> omega
    have hc7 : 7 ≤ c := by
      rcases hc.eq_two_or_odd with h2 | hodd <;> omega
    have h1 : 2 * a ≤ 3 * (a - 1) := by omega
    have h2 : 4 * b ≤ 5 * (b - 1) := by omega
    have h3 : 6 * c ≤ 7 * (c - 1) := by omega
    have hmul : ((2 * a) * (4 * b) * (6 * c)) ≤ (3 * (a - 1)) * (5 * (b - 1)) * (7 * (c - 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    have hlhs : (2 * a) * (4 * b) * (6 * c) = 48 * (a * b * c) := by ring
    have hrhs : (3 * (a - 1)) * (5 * (b - 1)) * (7 * (c - 1)) =
        105 * ((a - 1) * (b - 1) * (c - 1)) := by ring
    have h4m : 4 * (a - 1) * (b - 1) * (c - 1) = 4 * ((a - 1) * (b - 1) * (c - 1)) := by ring
    omega
  have hq_ge3 : 3 ≤ q := by have := hp.two_le; omega
  have hr_ge5 : 5 ≤ r := by rcases hr.eq_two_or_odd with h2 | hodd <;> omega
  have hl_ge7 : 7 ≤ l := by rcases hl.eq_two_or_odd with h2 | hodd <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_contra hqs
    have hqN : q ∣ N := hN ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self q (Nat.succ_ne_zero j)) _) _) _
    have hqt : q ^ 1 ∣ t := by
      rw [pow_one]
      exact (hq.dvd_mul.mp (hst.symm ▸ hqN)).resolve_left hqs
    have hsupp : ∀ π : ℕ, π.Prime → π ∣ s → π = p ∨ π = r ∨ π = l := by
      intro π hπ hπs
      rcases hdiv_mem π hπ (hπs.trans ⟨t, hst.symm⟩) with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hπs hqs
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hlt := hkill q 0 p r l hq hp hr hl (hpq.trans hqr) hrl hpq.ne' hqr.ne (hqr.trans hrl).ne
      hsupp hqs hqt
    rw [pow_one] at hlt
    by_cases hq3 : q = 3
    · rw [hq3] at hlt
      have hge := harith_3 p r l hp hr hl (hpq.trans hqr) hrl (by omega) (by omega) (by omega)
      omega
    · have hq5 : 5 ≤ q := by rcases hq.eq_two_or_odd with h2 | hodd <;> omega
      have hge := harith_ge5 p r l hp hr hl (hpq.trans hqr) hrl
      have hle : 5 * (p - 1) * (r - 1) * (l - 1) ≤ q * (p - 1) * (r - 1) * (l - 1) := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hq5))
      omega
  · by_contra hrs
    have hrN : r ∣ N := hN ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (dvd_pow_self r (Nat.succ_ne_zero k)) _) _
    have hrt : r ^ 1 ∣ t := by
      rw [pow_one]
      exact (hr.dvd_mul.mp (hst.symm ▸ hrN)).resolve_left hrs
    have hsupp : ∀ π : ℕ, π.Prime → π ∣ s → π = p ∨ π = q ∨ π = l := by
      intro π hπ hπs
      rcases hdiv_mem π hπ (hπs.trans ⟨t, hst.symm⟩) with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd hπs hrs
      · exact Or.inr (Or.inr rfl)
    have hlt := hkill r 0 p q l hr hp hq hl hpq (hqr.trans hrl) (hpq.trans hqr).ne' hqr.ne' hrl.ne
      hsupp hrs hrt
    rw [pow_one] at hlt
    have hge := harith_ge5 p q l hp hq hl hpq (hqr.trans hrl)
    have hle : 5 * (p - 1) * (q - 1) * (l - 1) ≤ r * (p - 1) * (q - 1) * (l - 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr_ge5))
    omega
  · by_contra hls
    have hlN : l ∣ N := hN ▸ dvd_mul_of_dvd_right (dvd_pow_self l (Nat.succ_ne_zero m)) _
    have hlt_dvd : l ^ 1 ∣ t := by
      rw [pow_one]
      exact (hl.dvd_mul.mp (hst.symm ▸ hlN)).resolve_left hls
    have hsupp : ∀ π : ℕ, π.Prime → π ∣ s → π = p ∨ π = q ∨ π = r := by
      intro π hπ hπs
      rcases hdiv_mem π hπ (hπs.trans ⟨t, hst.symm⟩) with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd hπs hls
    have hlt := hkill l 0 p q r hl hp hq hr hpq hqr
      ((hpq.trans hqr).trans hrl).ne' (hqr.trans hrl).ne' hrl.ne' hsupp hls hlt_dvd
    rw [pow_one] at hlt
    have hge := harith_ge5 p q r hp hq hr hpq hqr
    have hle : 5 * (p - 1) * (q - 1) * (r - 1) ≤ l * (p - 1) * (q - 1) * (r - 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 5 ≤ l)))
    omega
  · intro hp3
    by_contra hps
    have hpN : p ∣ N := hN ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_pow_self p (Nat.succ_ne_zero i)) _) _) _
    have hpt : p ^ 1 ∣ t := by
      rw [pow_one]
      exact (hp.dvd_mul.mp (hst.symm ▸ hpN)).resolve_left hps
    have hsupp : ∀ π : ℕ, π.Prime → π ∣ s → π = q ∨ π = r ∨ π = l := by
      intro π hπ hπs
      rcases hdiv_mem π hπ (hπs.trans ⟨t, hst.symm⟩) with rfl | rfl | rfl | rfl
      · exact absurd hπs hps
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hlt := hkill p 0 q r l hp hq hr hl hqr hrl hpq.ne (hpq.trans hqr).ne
      ((hpq.trans hqr).trans hrl).ne hsupp hps hpt
    rw [pow_one] at hlt
    by_cases hp_eq3 : p = 3
    · rw [hp_eq3] at hlt
      have hge := harith_3 q r l hq hr hl hqr hrl (by omega) (by omega) (by omega)
      omega
    · have hp5 : 5 ≤ p := by rcases hp.eq_two_or_odd with h2 | hodd <;> omega
      have hge := harith_ge5 q r l hq hr hl hqr hrl
      have hle : 5 * (q - 1) * (r - 1) * (l - 1) ≤ p * (q - 1) * (r - 1) * (l - 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp5))
      omega
  · intro hps hp2t
    have hsupp : ∀ π : ℕ, π.Prime → π ∣ s → π = q ∨ π = r ∨ π = l := by
      intro π hπ hπs
      rcases hdiv_mem π hπ (hπs.trans ⟨t, hst.symm⟩) with rfl | rfl | rfl | rfl
      · exact absurd hπs hps
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hlt := hkill p 1 q r l hp hq hr hl hqr hrl hpq.ne (hpq.trans hqr).ne
      ((hpq.trans hqr).trans hrl).ne hsupp hps hp2t
    change p ^ 2 * (q - 1) * (r - 1) * (l - 1) < q * r * l at hlt
    have hge := harith_4 q r l hq hr hl hqr hrl (by omega) (by omega) (by omega)
    have hp2_ge4 : 4 ≤ p ^ 2 := by have := hp.two_le; nlinarith
    have hle : 4 * (q - 1) * (r - 1) * (l - 1) ≤ p ^ 2 * (q - 1) * (r - 1) * (l - 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp2_ge4))
    omega

theorem solve :
    ∀ (N p q r l i j k m : ℕ) [NeZero N],
    p.Prime → q.Prime → r.Prime → l.Prime →
    p < q → q < r → r < l →
    i ≤ 1 → j ≤ 1 → k ≤ 1 → m ≤ 1 →
    N = p ^ (i + 1) * q ^ (j + 1) * r ^ (k + 1) * l ^ (m + 1) →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
    S.card * T.card = N →
    (∀ q0 e D H : ℕ, q0.Prime → ¬ q0 ∣ S.card → q0 ^ (e + 1) ∣ T.card →
      S.card.gcd (T.card ^ 2) = D * H ^ 2 → Squarefree D →
      q0 ^ (e + 1) * S.card.totient < H * S.card) →
    (∀ q0 e D H : ℕ, q0.Prime → ¬ q0 ∣ T.card → q0 ^ (e + 1) ∣ S.card →
      T.card.gcd (S.card ^ 2) = D * H ^ 2 → Squarefree D →
      q0 ^ (e + 1) * T.card.totient < H * T.card) →
    i = 1 ∧ j = 1 ∧ k = 1 ∧ m = 1 ∧ S.card = p * q * r * l ∧ T.card = p * q * r * l := by
  intro N p q r l i j k m _ hp hq hr hl hpq hqr hrl hi hj hk hm hN S T hd hpS hpT hST hbST hbTS
  have hS_pos : 0 < S.card := hd.1.card_pos
  have hT_pos : 0 < T.card := hd.2.1.card_pos
  have hN_pos : 0 < N := NeZero.pos N
  obtain ⟨hqS, hrS, hlS, hp3S, hp2T⟩ :=
    no_prime_pow_one_side hp hq hr hl hpq hqr hrl hi hj hk hm hN hST hS_pos hbST
  obtain ⟨hqT, hrT, hlT, hp3T, hp2S⟩ :=
    no_prime_pow_one_side hp hq hr hl hpq hqr hrl hi hj hk hm hN (mul_comm S.card T.card ▸ hST) hT_pos hbTS
  have hN_fac : ∀ x e : ℕ, x.Prime → x = p ∧ e = i + 1 ∨ x = q ∧ e = j + 1 ∨
      x = r ∧ e = k + 1 ∨ x = l ∧ e = m + 1 → N.factorization x = e := by
    intro x e _ hx
    rw [hN, Nat.factorization_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp.ne_zero)
        (pow_ne_zero _ hq.ne_zero)) (pow_ne_zero _ hr.ne_zero)) (pow_ne_zero _ hl.ne_zero),
      Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ hp.ne_zero)
        (pow_ne_zero _ hq.ne_zero)) (pow_ne_zero _ hr.ne_zero),
      Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)]
    simp only [Finsupp.add_apply, hp.factorization_pow, hq.factorization_pow,
      hr.factorization_pow, hl.factorization_pow, Finsupp.single_apply]
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [hpq.ne', (hpq.trans hqr).ne', ((hpq.trans hqr).trans hrl).ne']
    · simp [hpq.ne, hqr.ne', (hqr.trans hrl).ne']
    · simp [(hpq.trans hqr).ne, hqr.ne, hrl.ne']
    · simp [((hpq.trans hqr).trans hrl).ne, (hqr.trans hrl).ne, hrl.ne]
  have hj1 : j = 1 := by
    have h2 : q ^ 2 ∣ N := hST ▸ (show q ^ 2 = q * q by ring) ▸ Nat.mul_dvd_mul hqS hqT
    have hle := (hq.pow_dvd_iff_le_factorization hN_pos.ne').mp h2
    rw [hN_fac q (j + 1) hq (Or.inr (Or.inl ⟨rfl, rfl⟩))] at hle
    omega
  have hk1 : k = 1 := by
    have h2 : r ^ 2 ∣ N := hST ▸ (show r ^ 2 = r * r by ring) ▸ Nat.mul_dvd_mul hrS hrT
    have hle := (hr.pow_dvd_iff_le_factorization hN_pos.ne').mp h2
    rw [hN_fac r (k + 1) hr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))] at hle
    omega
  have hm1 : m = 1 := by
    have h2 : l ^ 2 ∣ N := hST ▸ (show l ^ 2 = l * l by ring) ▸ Nat.mul_dvd_mul hlS hlT
    have hle := (hl.pow_dvd_iff_le_factorization hN_pos.ne').mp h2
    rw [hN_fac l (m + 1) hl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))] at hle
    omega
  have hcop_qr : q.Coprime r := (Nat.coprime_primes hq hr).mpr hqr.ne
  have hcop_ql : q.Coprime l := (Nat.coprime_primes hq hl).mpr (hqr.trans hrl).ne
  have hcop_rl : r.Coprime l := (Nat.coprime_primes hr hl).mpr hrl.ne
  have hqrlS : q * r * l ∣ S.card :=
    ((hcop_qr.mul_dvd_of_dvd_of_dvd hqS hrS) |> fun h =>
      (hcop_ql.mul_left hcop_rl).mul_dvd_of_dvd_of_dvd h hlS)
  have hqrlT : q * r * l ∣ T.card :=
    ((hcop_qr.mul_dvd_of_dvd_of_dvd hqT hrT) |> fun h =>
      (hcop_ql.mul_left hcop_rl).mul_dvd_of_dvd_of_dvd h hlT)
  obtain ⟨u, hu⟩ := hqrlS
  obtain ⟨v, hv⟩ := hqrlT
  have huv : u * v = p ^ (i + 1) := by
    have hqrl_pos : 0 < (q * r * l) ^ 2 :=
      pow_pos (Nat.mul_pos (Nat.mul_pos hq.pos hr.pos) hl.pos) 2
    apply Nat.eq_of_mul_eq_mul_right hqrl_pos
    calc u * v * (q * r * l) ^ 2 = (q * r * l * u) * (q * r * l * v) := by ring
      _ = S.card * T.card := by rw [← hu, ← hv]
      _ = N := hST
      _ = p ^ (i + 1) * (q * r * l) ^ 2 := by rw [hN, hj1, hk1, hm1]; ring
  have hpS_and_hpT : p ∣ S.card ∧ p ∣ T.card := by
    by_cases hp3 : 3 ≤ p
    · exact ⟨hp3S hp3, hp3T hp3⟩
    · have hp2 : p = 2 := by have := hp.two_le; omega
      have hq_odd : q % 2 = 1 := (hq.eq_two_or_odd).resolve_left (by omega)
      have hr_odd : r % 2 = 1 := (hr.eq_two_or_odd).resolve_left (by omega)
      have hl_odd : l % 2 = 1 := (hl.eq_two_or_odd).resolve_left (by omega)
      have hg_odd : (q * r * l) % 2 = 1 := by
        calc (q * r * l) % 2 = ((q * r) % 2 * (l % 2)) % 2 := Nat.mul_mod (q * r) l 2
          _ = (((q % 2 * (r % 2)) % 2) * (l % 2)) % 2 := by rw [Nat.mul_mod q r 2]
          _ = 1 := by rw [hq_odd, hr_odd, hl_odd]
      have hg_sq : Squarefree (q * r * l) := by
        rw [Nat.squarefree_mul (hcop_ql.mul_left hcop_rl),
          Nat.squarefree_mul hcop_qr]
        exact ⟨⟨hq.squarefree, hr.squarefree⟩, hl.squarefree⟩
      by_cases h1 : p ∣ S.card
      · by_cases h2 : p ∣ T.card
        · exact ⟨h1, h2⟩
        · exfalso
          have hu_le : ¬ p ^ 2 ∣ S.card := hp2S h2
          have hi0 : i = 0 := by
            by_contra hne
            have hi1 : i = 1 := by omega
            have hv1 : v = 1 := by
              obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp).mp ⟨u, mul_comm u v ▸ huv.symm⟩
              cases a with
              | zero => simpa using ha
              | succ b =>
                exfalso
                apply h2
                rw [hv, ha, pow_succ']
                exact dvd_mul_of_dvd_right (dvd_mul_right p _) _
            rw [hi1, hv1, mul_one] at huv
            apply hu_le
            rw [hu, huv]
            exact dvd_mul_left _ _
          have hv1 : v = 1 := by
            rw [hi0, pow_one] at huv
            rcases (Nat.dvd_prime hp).mp ⟨u, mul_comm u v ▸ huv.symm⟩ with h | h
            · exact h
            · exfalso; apply h2; rw [hv, h]; exact dvd_mul_left _ _
          have hu2 : u = 2 := by rw [hi0, pow_one, hv1, mul_one, hp2] at huv; exact huv
          have hN2 : N = 2 * (q * r * l) ^ 2 := by rw [hN, hi0, hj1, hk1, hm1, hp2]; ring
          have hTc : T.card = q * r * l := by rw [hv, hv1, mul_one]
          have hSc : S.card = 2 * (q * r * l) := by rw [hu, hu2]; ring
          exact order2_parity_odd_squarefree (isFormallyDual_symm hd) hpT hg_odd hg_sq hN2 hTc hSc
      · exfalso
        have hv_le : ¬ p ^ 2 ∣ T.card := hp2T h1
        have hi0 : i = 0 := by
          by_contra hne
          have hi1 : i = 1 := by omega
          have hu1 : u = 1 := by
            obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp).mp ⟨v, huv.symm⟩
            cases a with
            | zero => simpa using ha
            | succ b =>
              exfalso
              apply h1
              rw [hu, ha, pow_succ']
              exact dvd_mul_of_dvd_right (dvd_mul_right p _) _
          rw [hi1, hu1, one_mul] at huv
          apply hv_le
          rw [hv, huv]
          exact dvd_mul_left _ _
        have hu1 : u = 1 := by
          rw [hi0, pow_one] at huv
          rcases (Nat.dvd_prime hp).mp ⟨v, huv.symm⟩ with h | h
          · exact h
          · exfalso; apply h1; rw [hu, h]; exact dvd_mul_left _ _
        have hv2 : v = 2 := by rw [hi0, pow_one, hu1, one_mul, hp2] at huv; exact huv
        have hN2 : N = 2 * (q * r * l) ^ 2 := by rw [hN, hi0, hj1, hk1, hm1, hp2]; ring
        have hSc : S.card = q * r * l := by rw [hu, hu1, mul_one]
        have hTc : T.card = 2 * (q * r * l) := by rw [hv, hv2]; ring
        exact order2_parity_odd_squarefree hd hpS hg_odd hg_sq hN2 hSc hTc
  have hi1 : i = 1 := by
    have h2 : p ^ 2 ∣ N := hST ▸ (show p ^ 2 = p * p by ring) ▸
      Nat.mul_dvd_mul hpS_and_hpT.1 hpS_and_hpT.2
    have hle := (hp.pow_dvd_iff_le_factorization hN_pos.ne').mp h2
    rw [hN_fac p (i + 1) hp (Or.inl ⟨rfl, rfl⟩)] at hle
    omega
  have hp_cop_qrl : p.Coprime (q * r * l) :=
    (((Nat.coprime_primes hp hq).mpr hpq.ne).mul_right
      ((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne)).mul_right
      ((Nat.coprime_primes hp hl).mpr ((hpq.trans hqr).trans hrl).ne)
  have hpu : p ∣ u := hp_cop_qrl.dvd_of_dvd_mul_left (hu ▸ hpS_and_hpT.1)
  have hpv : p ∣ v := hp_cop_qrl.dvd_of_dvd_mul_left (hv ▸ hpS_and_hpT.2)
  obtain ⟨u', rfl⟩ := hpu
  obtain ⟨v', rfl⟩ := hpv
  rw [hi1] at huv
  have huv1 : u' * v' = 1 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
    calc p ^ 2 * (u' * v') = p * u' * (p * v') := by ring
      _ = p ^ 2 := huv
      _ = p ^ 2 * 1 := by ring
  have hu'1 : u' = 1 := Nat.eq_one_of_mul_eq_one_right huv1
  have hv'1 : v' = 1 := Nat.eq_one_of_mul_eq_one_left huv1
  refine ⟨hi1, hj1, hk1, hm1, ?_, ?_⟩
  · rw [hu, hu'1]; ring
  · rw [hv, hv'1]; ring

end FourPrimeCubeFreeEqual

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := FourPrimeCubeFreeEqual.solve
