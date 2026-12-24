import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/-!
# Final even square three-prime obstruction (`N = (2 q r)^2`)

Rules out primitive formally dual pairs `(S, T)` in `ZMod ((2 * q * r) ^ 2)` (`5 ≤ q < r` primes,
`|S| = |T| = 2 q r`, `ν_S(1) = ν_T(1) = 1`) once every even-difference pair in `S` satisfies
`q ∣ (x - y).val ∨ r ∣ (x - y).val`:

1. Evaluating the order-2 Fourier coefficient `N / 2` gives `(|S_0| - |S_1|)^2 = 2 q r · ν_T(N/2)`,
   forcing `|S_0| = |S_1| = q r` since `ν_S(1) = 1` ensures both parities are nonempty.
2. Within each parity half `S_ε`, the separation hypothesis forces `S_ε` into a single `q`-class
   or a single `r`-class.
3. Same-orientation halves give at most `3` difference classes mod `l ∈ {q, r}`, contradicting
   positive pair counts for all `l - 1 ≥ 4` nonzero residues.
4. Opposite-orientation halves yield reduced weights `A : ZMod q → ℕ` (sum `r`) and
   `B : ZMod r → ℕ` (sum `q`) with `A(-t) B(s) + A(t) B(-s) = 2` for all `t ≠ 0, s ≠ 0`.
   Symmetrizing forces `B(s) + B(-s) = 1`, `A(t) = 2` for all `t ≠ 0`, and hence
   `|P_q(1)| + 4 q^3 = 8 q^2 r`. Divisibility `2 q r ∣ |P_q(1)|` then gives `r ∣ 4 q^3`, absurd.
-/

namespace EvenSquareFinal

open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset

private lemma dvd_val_iff_cast_eq_zero {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N) (x : ZMod N) :
    m ∣ x.val ↔ ZMod.castHom hmN (ZMod m) x = 0 := by
  have hcast : ZMod.castHom hmN (ZMod m) x = (x.val : ZMod m) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
  rw [hcast, ZMod.natCast_eq_zero_iff]

private lemma dvd_sub_val_iff {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N) (x y : ZMod N) :
    m ∣ (x - y).val ↔ ZMod.castHom hmN (ZMod m) x = ZMod.castHom hmN (ZMod m) y := by
  rw [dvd_val_iff_cast_eq_zero hmN (x - y), map_sub, sub_eq_zero]

private lemma filter_cast_eq_filter_mod {N l : ℕ} [NeZero N] [NeZero l] (hlN : l ∣ N)
    (S : Finset (ZMod N)) (i : ZMod l) :
    (S.filter fun x => ZMod.castHom hlN (ZMod l) x = i) =
      (S.filter fun x => x.val % l = i.val) := by
  ext x
  simp only [mem_filter]
  refine and_congr_right fun _ => ?_
  have hcast : ZMod.castHom hlN (ZMod l) x = (x.val : ZMod l) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
  rw [hcast]
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast] at hv
  · intro h
    apply ZMod.val_injective
    rwa [ZMod.val_natCast]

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
    have hdvd : 2 ∣ x.val := (dvd_val_iff_cast_eq_zero h2N x).mpr h0
    obtain ⟨k, hk2⟩ := hdvd
    rw [hk2, pow_mul]
    norm_num
  · rw [if_neg h0]
    have hndvd : ¬ 2 ∣ x.val := fun hd => h0 ((dvd_val_iff_cast_eq_zero h2N x).mp hd)
    have hmod : x.val % 2 = 1 := by omega
    have hodd : x.val = 2 * (x.val / 2) + 1 := by omega
    rw [hodd, pow_add, pow_mul]
    norm_num

private lemma parity_cards_eq {N q r : ℕ} [NeZero N] (hq : q.Prime) (hr : r.Prime)
    (hq2 : 2 < q) (hqr : q < r)
    (h2N : 2 ∣ N) (S T : Finset (ZMod N)) (hd : IsFormallyDual S T)
    (hSc : S.card = 2 * q * r) (hTc : T.card = 2 * q * r) (hnuS1 : nu S 1 = 1) :
    (S.filter fun x => ZMod.castHom h2N (ZMod 2) x = 0).card = q * r ∧
    (S.filter fun x => ZMod.castHom h2N (ZMod 2) x = 1).card = q * r := by
  let f2 := ZMod.castHom h2N (ZMod 2)
  let S0 := S.filter fun x => f2 x = 0
  let S1 := S.filter fun x => f2 x = 1
  have hdisj : Disjoint S0 S1 := by
    rw [disjoint_left]
    intro x hx0 hx1
    have h0 : f2 x = 0 := (mem_filter.mp hx0).2
    have h1 : f2 x = 1 := (mem_filter.mp hx1).2
    rw [h0] at h1
    exact zero_ne_one h1
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hdiff2 : ∀ a b : ZMod 2, a - b = 1 → (a = 0 ∨ b = 0) ∧ (a = 1 ∨ b = 1) := by decide
  have hunion : S0 ∪ S1 = S := by
    ext x
    simp only [S0, S1, mem_union, mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases hz2 (f2 x) with h0 | h1
      · exact Or.inl ⟨hx, h0⟩
      · exact Or.inr ⟨hx, h1⟩
  have hsum_card : S0.card + S1.card = 2 * q * r := by
    rw [← card_union_of_disjoint hdisj, hunion, hSc]
  have hS0_pos : 0 < S0.card := by
    have hpos : 0 < ((S ×ˢ S).filter fun p => (1 : ZMod N) = p.1 - p.2).card := by
      change 0 < nu S 1; rw [hnuS1]; exact Nat.zero_lt_one
    obtain ⟨⟨x, y⟩, hxy⟩ := card_pos.mp hpos
    simp only [mem_filter, mem_product] at hxy
    have hf : f2 x - f2 y = 1 := by rw [← map_sub, ← hxy.2, map_one]
    rcases (hdiff2 (f2 x) (f2 y) hf).1 with hx0 | hy0
    · exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hxy.1.1, hx0⟩⟩
    · exact card_pos.mpr ⟨y, mem_filter.mpr ⟨hxy.1.2, hy0⟩⟩
  have hS1_pos : 0 < S1.card := by
    have hpos : 0 < ((S ×ˢ S).filter fun p => (1 : ZMod N) = p.1 - p.2).card := by
      change 0 < nu S 1; rw [hnuS1]; exact Nat.zero_lt_one
    obtain ⟨⟨x, y⟩, hxy⟩ := card_pos.mp hpos
    simp only [mem_filter, mem_product] at hxy
    have hf : f2 x - f2 y = 1 := by rw [← map_sub, ← hxy.2, map_one]
    rcases (hdiff2 (f2 x) (f2 y) hf).2 with hx1 | hy1
    · exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hxy.1.1, hx1⟩⟩
    · exact card_pos.mpr ⟨y, mem_filter.mpr ⟨hxy.1.2, hy1⟩⟩
  let h : ZMod N := ((N / 2 : ℕ) : ZMod N)
  have hF : ∑ x ∈ S, chi N h x = (((S0.card : ℤ) - (S1.card : ℤ) : ℤ) : ℂ) := by
    rw [← hunion, sum_union hdisj]
    have h0 : ∑ x ∈ S0, chi N h x = (S0.card : ℂ) := by
      calc
        ∑ x ∈ S0, chi N h x = ∑ x ∈ S0, (1 : ℂ) :=
          sum_congr rfl fun x hx => by
            rw [chi_half_eq h2N x, if_pos (mem_filter.mp hx).2]
        _ = (S0.card : ℂ) := by simp
    have h1 : ∑ x ∈ S1, chi N h x = -(S1.card : ℂ) := by
      calc
        ∑ x ∈ S1, chi N h x = ∑ x ∈ S1, (-1 : ℂ) :=
          sum_congr rfl fun x hx => by
            have hne : f2 x ≠ 0 := by rw [(mem_filter.mp hx).2]; exact one_ne_zero
            rw [chi_half_eq h2N x, if_neg hne]
        _ = -(S1.card : ℂ) := by simp
    rw [h0, h1]
    push_cast
    ring
  have hnorm : ‖∑ x ∈ S, chi N h x‖ ^ 2 = ((((S0.card : ℤ) - (S1.card : ℤ)).natAbs ^ 2 : ℕ) : ℝ) := by
    rw [hF, Complex.norm_intCast, sq_abs]
    have hsq : ((S0.card : ℤ) - (S1.card : ℤ)) ^ 2 =
        (((S0.card : ℤ) - (S1.card : ℤ)).natAbs ^ 2 : ℕ) := by
      rw [Nat.cast_pow]
      exact (Int.natAbs_sq _).symm
    have hsqR := congrArg (Int.cast (R := ℝ)) hsq
    simp only [Int.cast_pow, Int.cast_natCast] at hsqR
    exact hsqR
  have hdual := hd.2.2 h
  rw [hnorm, hSc, hTc] at hdual
  have hnat_eq : (2 * q * r) * ((S0.card : ℤ) - (S1.card : ℤ)).natAbs ^ 2 =
      (2 * q * r) ^ 2 * nu T h := by
    exact_mod_cast hdual
  have h2qr_pos : 0 < 2 * q * r := Nat.mul_pos (Nat.mul_pos (by decide) hq.pos) hr.pos
  set d : ℕ := ((S0.card : ℤ) - (S1.card : ℤ)).natAbs
  have hd_sq : d ^ 2 = (2 * q * r) * nu T h := by
    have hnat_eq' : (2 * q * r) * d ^ 2 = (2 * q * r) * ((2 * q * r) * nu T h) := by
      linarith [hnat_eq]
    exact Nat.eq_of_mul_eq_mul_left h2qr_pos hnat_eq'
  have hd2 : 2 ∣ d := Nat.Prime.dvd_of_dvd_pow (n := 2) Nat.prime_two
    ⟨q * r * nu T h, by rw [hd_sq]; ring⟩
  have hdq : q ∣ d := hq.dvd_of_dvd_pow (n := 2)
    ⟨2 * r * nu T h, by rw [hd_sq]; ring⟩
  have hdr : r ∣ d := hr.dvd_of_dvd_pow (n := 2)
    ⟨2 * q * nu T h, by rw [hd_sq]; ring⟩
  have hcop2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
  have hcop2r : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr).mpr (by omega)
  have hcopqr : Nat.Coprime q r := (Nat.coprime_primes hq hr).mpr (by omega)
  have hd2q : 2 * q ∣ d := hcop2q.mul_dvd_of_dvd_of_dvd hd2 hdq
  have hd2qr : 2 * q * r ∣ d := (hcop2r.mul_left hcopqr).mul_dvd_of_dvd_of_dvd hd2q hdr
  have hd_lt : d < 2 * q * r := by
    dsimp [d]
    omega
  have hd_zero : d = 0 := Nat.eq_zero_of_dvd_of_lt hd2qr hd_lt
  have heq : S0.card = S1.card := by
    dsimp [d] at hd_zero
    omega
  change S0.card = q * r ∧ S1.card = q * r
  constructor <;> linarith

private lemma grid_constant_line {α β γ : Type*} (E : Finset α) (hE : E.Nonempty)
    (fq : α → β) (fr : α → γ)
    (hsep : ∀ x ∈ E, ∀ y ∈ E, fq x = fq y ∨ fr x = fr y) :
    (∃ a : β, ∀ x ∈ E, fq x = a) ∨ (∃ b : γ, ∀ x ∈ E, fr x = b) := by
  obtain ⟨x0, hx0⟩ := hE
  by_cases hq_all : ∀ x ∈ E, fq x = fq x0
  · exact Or.inl ⟨fq x0, hq_all⟩
  · push Not at hq_all
    obtain ⟨x1, hx1, hne1⟩ := hq_all
    have hr1 : fr x1 = fr x0 := (hsep x1 hx1 x0 hx0).resolve_left hne1
    refine Or.inr ⟨fr x0, fun x hx => ?_⟩
    by_contra hnr
    have hqx0 : fq x = fq x0 := (hsep x hx x0 hx0).resolve_right hnr
    have hnr1 : fr x ≠ fr x1 := by rwa [hr1]
    have hqx1 : fq x = fq x1 := (hsep x hx x1 hx1).resolve_right hnr1
    exact hne1 (hqx1.symm.trans hqx0)

private lemma same_orient_absurd {N l k : ℕ} [NeZero N] [NeZero l] (hl5 : 5 ≤ l)
    (hlN : l ∣ N) (S S0 S1 : Finset (ZMod N)) (hunion : S0 ∪ S1 = S) (hS_pos : 0 < S.card)
    (hpar_l : ∃ a : ℕ, 0 < a ∧ a < k ∧ l ∣ k - a ∧
      ∀ u : ZMod l, u ≠ 0 →
        ((S ×ˢ S).filter fun z =>
          ZMod.castHom hlN (ZMod l) z.1 - ZMod.castHom hlN (ZMod l) z.2 = u).card =
          S.card * (k - a))
    (a0 a1 : ZMod l)
    (h0 : ∀ x ∈ S0, ZMod.castHom hlN (ZMod l) x = a0)
    (h1 : ∀ x ∈ S1, ZMod.castHom hlN (ZMod l) x = a1) : False := by
  let fl := ZMod.castHom hlN (ZMod l)
  obtain ⟨a, _, hak, _, hcnt⟩ := hpar_l
  let bad : Finset (ZMod l) := {0, a0 - a1, a1 - a0}
  have hbad_le : bad.card ≤ 3 := by
    calc
      bad.card ≤ ({a0 - a1, a1 - a0} : Finset (ZMod l)).card + 1 := card_insert_le _ _
      _ ≤ ({a1 - a0} : Finset (ZMod l)).card + 1 + 1 := by gcongr; exact card_insert_le _ _
      _ = 3 := by simp
  have huniv_card : (univ : Finset (ZMod l)).card = l := by
    rw [card_univ, ZMod.card]
  have hlt : bad.card < (univ : Finset (ZMod l)).card := by omega
  obtain ⟨u, _, hu_not⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hu0 : u ≠ 0 := fun h => hu_not (by simp [bad, h])
  have hu1 : u ≠ a0 - a1 := fun h => hu_not (by simp [bad, h])
  have hu2 : u ≠ a1 - a0 := fun h => hu_not (by simp [bad, h])
  have hpos : 0 < ((S ×ˢ S).filter fun z => fl z.1 - fl z.2 = u).card := by
    rw [hcnt u hu0]
    exact Nat.mul_pos hS_pos (Nat.sub_pos_of_lt hak)
  obtain ⟨⟨x, y⟩, hxy⟩ := card_pos.mp hpos
  simp only [mem_filter, mem_product] at hxy
  have hx : x ∈ S0 ∨ x ∈ S1 := mem_union.mp (hunion.symm ▸ hxy.1.1)
  have hy : y ∈ S0 ∨ y ∈ S1 := mem_union.mp (hunion.symm ▸ hxy.1.2)
  rcases hx with hx0 | hx1 <;> rcases hy with hy0 | hy1
  · have : u = 0 := by rw [← hxy.2, h0 x hx0, h0 y hy0, sub_self]
    exact hu0 this
  · have : u = a0 - a1 := by rw [← hxy.2, h0 x hx0, h1 y hy1]
    exact hu1 this
  · have : u = a1 - a0 := by rw [← hxy.2, h1 x hx1, h0 y hy0]
    exact hu2 this
  · have : u = 0 := by rw [← hxy.2, h1 x hx1, h1 y hy1, sub_self]
    exact hu0 this

private lemma triple_fiber_card {N q r : ℕ} [NeZero N] [NeZero q] [NeZero r]
    (hq : q.Prime) (hr : r.Prime) (hq2 : 2 < q) (hqr : q < r)
    (hN : N = (2 * q * r) ^ 2) (h2N : 2 ∣ N) (hqN : q ∣ N) (hrN : r ∣ N)
    (y : ZMod 2 × ZMod q × ZMod r) :
    ((univ : Finset (ZMod N)).filter fun d =>
      (ZMod.castHom h2N (ZMod 2) d, ZMod.castHom hqN (ZMod q) d,
        ZMod.castHom hrN (ZMod r) d) = y).card = 2 * q * r := by
  let f2 := ZMod.castHom h2N (ZMod 2)
  let fq := ZMod.castHom hqN (ZMod q)
  let fr := ZMod.castHom hrN (ZMod r)
  let φ : ZMod N → ZMod 2 × ZMod q × ZMod r := fun d => (f2 d, fq d, fr d)
  have hφ_add : ∀ a b : ZMod N, φ (a + b) = φ a + φ b := by
    intro a b
    simp [φ, map_add]
  have hφ_sub : ∀ a b : ZMod N, φ (a - b) = φ a - φ b := by
    intro a b
    simp [φ, map_sub]
  let kerS : Finset (ZMod N) := univ.filter fun d => φ d = 0
  let emb : Fin (2 * q * r) → ZMod N := fun k => ((2 * q * r * k.val : ℕ) : ZMod N)
  have h2qr_pos : 0 < 2 * q * r := Nat.mul_pos (Nat.mul_pos (by decide) hq.pos) hr.pos
  have hinj : Function.Injective emb := by
    intro k1 k2 heq
    dsimp [emb] at heq
    have hmod := (ZMod.natCast_eq_natCast_iff (2 * q * r * k1.val) (2 * q * r * k2.val) N).mp heq
    change (2 * q * r * k1.val) % N = (2 * q * r * k2.val) % N at hmod
    have hlt1 : 2 * q * r * k1.val < N := by
      rw [hN, sq]
      exact Nat.mul_lt_mul_of_pos_left k1.isLt h2qr_pos
    have hlt2 : 2 * q * r * k2.val < N := by
      rw [hN, sq]
      exact Nat.mul_lt_mul_of_pos_left k2.isLt h2qr_pos
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left h2qr_pos hmod)
  have hcop2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
  have hcop2r : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr).mpr (by omega)
  have hcopqr : Nat.Coprime q r := (Nat.coprime_primes hq hr).mpr (by omega)
  have hker_eq : kerS = univ.image emb := by
    ext d
    simp only [kerS, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h0
      have h2 : f2 d = 0 := congrArg Prod.fst h0
      have hq0 : fq d = 0 := congrArg (fun p => p.2.1) h0
      have hr0 : fr d = 0 := congrArg (fun p => p.2.2) h0
      have hd2 : 2 ∣ d.val := (dvd_val_iff_cast_eq_zero h2N d).mpr h2
      have hdq : q ∣ d.val := (dvd_val_iff_cast_eq_zero hqN d).mpr hq0
      have hdr : r ∣ d.val := (dvd_val_iff_cast_eq_zero hrN d).mpr hr0
      have hd2q : 2 * q ∣ d.val := hcop2q.mul_dvd_of_dvd_of_dvd hd2 hdq
      have hd2qr : 2 * q * r ∣ d.val := (hcop2r.mul_left hcopqr).mul_dvd_of_dvd_of_dvd hd2q hdr
      obtain ⟨m, hm⟩ := hd2qr
      have hm_lt : m < 2 * q * r := by
        have hd_lt : 2 * q * r * m < (2 * q * r) * (2 * q * r) := by
          rw [← hm, ← sq, ← hN]
          exact d.val_lt
        exact Nat.lt_of_mul_lt_mul_left hd_lt
      refine ⟨⟨m, hm_lt⟩, ?_⟩
      dsimp [emb]
      rw [← hm, ZMod.natCast_zmod_val]
    · rintro ⟨k, rfl⟩
      change (f2 (emb k), fq (emb k), fr (emb k)) = (0, 0, 0)
      simp only [Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩
      · dsimp [emb]
        rw [map_natCast, show (2 * q * r * k.val : ℕ) = 2 * (q * r * k.val) by ring,
          Nat.cast_mul, ZMod.natCast_self, zero_mul]
      · dsimp [emb]
        rw [map_natCast, show (2 * q * r * k.val : ℕ) = q * (2 * r * k.val) by ring,
          Nat.cast_mul, ZMod.natCast_self, zero_mul]
      · dsimp [emb]
        rw [map_natCast, show (2 * q * r * k.val : ℕ) = r * (2 * q * k.val) by ring,
          Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hker_card : kerS.card = 2 * q * r := by
    rw [hker_eq, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hle : ∀ z : ZMod 2 × ZMod q × ZMod r,
      ((univ : Finset (ZMod N)).filter fun d => φ d = z).card ≤ 2 * q * r := by
    intro z
    by_cases hne : ((univ : Finset (ZMod N)).filter fun d => φ d = z).Nonempty
    · obtain ⟨d0, hd0⟩ := hne
      have hd0_eq : φ d0 = z := (mem_filter.mp hd0).2
      have hcard_eq : ((univ : Finset (ZMod N)).filter fun d => φ d = z).card = kerS.card := by
        refine card_bij (fun d _ => d - d0) ?_ ?_ ?_
        · intro d hd
          simp only [kerS, mem_filter, mem_univ, true_and] at hd ⊢
          rw [hφ_sub, hd, hd0_eq, sub_self]
        · intro a _ b _ hab
          exact sub_left_inj.mp hab
        · intro x hx
          refine ⟨x + d0, ?_, add_sub_cancel_right x d0⟩
          simp only [kerS, mem_filter, mem_univ, true_and] at hx ⊢
          rw [hφ_add, hx, hd0_eq, zero_add]
      rw [hcard_eq, hker_card]
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
      exact Nat.zero_le _
  have hsum_eq : ∑ z : ZMod 2 × ZMod q × ZMod r,
      ((univ : Finset (ZMod N)).filter fun d => φ d = z).card =
      ∑ _z : ZMod 2 × ZMod q × ZMod r, (2 * q * r) := by
    have hlhs : ∑ z : ZMod 2 × ZMod q × ZMod r,
        ((univ : Finset (ZMod N)).filter fun d => φ d = z).card = N := by
      rw [← card_eq_sum_card_fiberwise (f := φ) (s := (univ : Finset (ZMod N)))
        (t := (univ : Finset (ZMod 2 × ZMod q × ZMod r))) (fun _ _ => mem_univ _),
        card_univ, ZMod.card]
    have hrhs : ∑ _z : ZMod 2 × ZMod q × ZMod r, (2 * q * r) = N := by
      rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_prod,
        ZMod.card, ZMod.card, ZMod.card, smul_eq_mul, hN]
      ring
    rw [hlhs, hrhs]
  exact (sum_eq_sum_iff_of_le (fun z _ => hle z)).mp hsum_eq y (mem_univ y)

private lemma opposite_orient_absurd {N q r : ℕ} [NeZero N] [NeZero q] [NeZero r]
    (hq : q.Prime) (hr : r.Prime) (hq2 : 2 < q) (hqr : q < r) (hq5 : 5 ≤ q)
    (hN : N = (2 * q * r) ^ 2) (h2N : 2 ∣ N) (hqN : q ∣ N) (hrN : r ∣ N)
    (S SA SB : Finset (ZMod N))
    (hdisj : Disjoint SA SB) (hunion : SA ∪ SB = S)
    (hSc : S.card = 2 * q * r) (hSAc : SA.card = q * r) (hSBc : SB.card = q * r)
    (hnuS1 : nu S 1 = 1)
    (horbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y)
    (hq_div : ∀ i : ZMod q, q ∣ (S.filter fun x => ZMod.castHom hqN (ZMod q) x = i).card)
    (hr_div : ∀ j : ZMod r, r ∣ (S.filter fun x => ZMod.castHom hrN (ZMod r) x = j).card)
    (hPq_div : S.card ∣ ((S ×ˢ S).filter fun z =>
      ZMod.castHom hqN (ZMod q) z.1 - ZMod.castHom hqN (ZMod q) z.2 = 1).card)
    (cA cB : ZMod 2) (hc_ne : cA ≠ cB)
    (hA2 : ∀ x ∈ SA, ZMod.castHom h2N (ZMod 2) x = cA)
    (hB2 : ∀ x ∈ SB, ZMod.castHom h2N (ZMod 2) x = cB)
    (a0 : ZMod q) (hAq : ∀ x ∈ SA, ZMod.castHom hqN (ZMod q) x = a0)
    (b1 : ZMod r) (hBr : ∀ x ∈ SB, ZMod.castHom hrN (ZMod r) x = b1) : False := by
  let f2 := ZMod.castHom h2N (ZMod 2)
  let fq := ZMod.castHom hqN (ZMod q)
  let fr := ZMod.castHom hrN (ZMod r)
  let u : ZMod q → ℕ := fun t => (SB.filter fun x => fq x = a0 + t).card
  let v : ZMod r → ℕ := fun s => (SA.filter fun x => fr x = b1 + s).card
  have hu_sum : ∑ t : ZMod q, u t = q * r := by
    have h1 := card_eq_sum_card_fiberwise (f := fun x => fq x - a0) (s := SB)
      (t := (univ : Finset (ZMod q))) (fun _ _ => mem_univ _)
    rw [hSBc] at h1
    rw [h1]
    refine sum_congr rfl fun t _ => ?_
    dsimp [u]
    congr 1
    ext x
    simp only [mem_filter]
    exact and_congr_right fun _ => by rw [sub_eq_iff_eq_add']
  have hv_sum : ∑ s : ZMod r, v s = q * r := by
    have h1 := card_eq_sum_card_fiberwise (f := fun x => fr x - b1) (s := SA)
      (t := (univ : Finset (ZMod r))) (fun _ _ => mem_univ _)
    rw [hSAc] at h1
    rw [h1]
    refine sum_congr rfl fun s _ => ?_
    dsimp [v]
    congr 1
    ext x
    simp only [mem_filter]
    exact and_congr_right fun _ => by rw [sub_eq_iff_eq_add']
  have hu_dvd_ne : ∀ t : ZMod q, t ≠ 0 → q ∣ u t := by
    intro t ht
    have hfilt : SB.filter (fun x => fq x = a0 + t) = S.filter (fun x => fq x = a0 + t) := by
      ext x
      simp only [mem_filter]
      constructor
      · intro ⟨hx, hfx⟩
        exact ⟨hunion ▸ mem_union_right _ hx, hfx⟩
      · intro ⟨hx, hfx⟩
        rcases mem_union.mp (hunion.symm ▸ hx) with hxA | hxB
        · exfalso
          have h0 : a0 = a0 + t := (hAq x hxA).symm.trans hfx
          exact ht (by linear_combination -h0)
        · exact ⟨hxB, hfx⟩
    dsimp [u]
    rw [hfilt]
    exact hq_div (a0 + t)
  have hu_dvd : ∀ t : ZMod q, q ∣ u t := by
    intro t
    by_cases ht : t = 0
    · subst ht
      have hsplit : u 0 + ∑ t ∈ univ.erase (0 : ZMod q), u t = q * r := by
        rw [add_sum_erase _ _ (mem_univ (0 : ZMod q)), hu_sum]
      have hd_rest : q ∣ ∑ t ∈ univ.erase (0 : ZMod q), u t :=
        dvd_sum fun t ht => hu_dvd_ne t (mem_erase.mp ht).1
      have hd_tot : q ∣ u 0 + ∑ t ∈ univ.erase (0 : ZMod q), u t := by
        rw [hsplit]; exact dvd_mul_right q r
      exact (Nat.dvd_add_left hd_rest).mp hd_tot
    · exact hu_dvd_ne t ht
  have hv_dvd_ne : ∀ s : ZMod r, s ≠ 0 → r ∣ v s := by
    intro s hs
    have hfilt : SA.filter (fun x => fr x = b1 + s) = S.filter (fun x => fr x = b1 + s) := by
      ext x
      simp only [mem_filter]
      constructor
      · intro ⟨hx, hfx⟩
        exact ⟨hunion ▸ mem_union_left _ hx, hfx⟩
      · intro ⟨hx, hfx⟩
        rcases mem_union.mp (hunion.symm ▸ hx) with hxA | hxB
        · exact ⟨hxA, hfx⟩
        · exfalso
          have h0 : b1 = b1 + s := (hBr x hxB).symm.trans hfx
          exact hs (by linear_combination -h0)
    dsimp [v]
    rw [hfilt]
    exact hr_div (b1 + s)
  have hv_dvd : ∀ s : ZMod r, r ∣ v s := by
    intro s
    by_cases hs : s = 0
    · subst hs
      have hsplit : v 0 + ∑ s ∈ univ.erase (0 : ZMod r), v s = q * r := by
        rw [add_sum_erase _ _ (mem_univ (0 : ZMod r)), hv_sum]
      have hd_rest : r ∣ ∑ s ∈ univ.erase (0 : ZMod r), v s :=
        dvd_sum fun s hs => hv_dvd_ne s (mem_erase.mp hs).1
      have hd_tot : r ∣ v 0 + ∑ s ∈ univ.erase (0 : ZMod r), v s := by
        rw [hsplit]; exact dvd_mul_left r q
      exact (Nat.dvd_add_left hd_rest).mp hd_tot
    · exact hv_dvd_ne s hs
  let A : ZMod q → ℕ := fun t => u t / q
  let B : ZMod r → ℕ := fun s => v s / r
  have hu_eq : ∀ t, u t = q * A t := fun t => (Nat.mul_div_cancel' (hu_dvd t)).symm
  have hv_eq : ∀ s, v s = r * B s := fun s => (Nat.mul_div_cancel' (hv_dvd s)).symm
  have hB_sum : ∑ s : ZMod r, B s = q := by
    have h1 : r * ∑ s : ZMod r, B s = r * q := by
      rw [mul_sum]
      calc
        ∑ s : ZMod r, r * B s = ∑ s : ZMod r, v s := sum_congr rfl fun s _ => (hv_eq s).symm
        _ = q * r := hv_sum
        _ = r * q := mul_comm q r
    exact Nat.eq_of_mul_eq_mul_left hr.pos h1
  have hAB : ∀ (t : ZMod q) (s : ZMod r), t ≠ 0 → s ≠ 0 →
      A (-t) * B s + A t * B (-s) = 2 := by
    intro t s ht hs
    let P := (S ×ˢ S).filter fun z => fq (z.1 - z.2) = t ∧ fr (z.1 - z.2) = s
    have hP_side1 : P.card = u (-t) * v s + u t * v (-s) := by
      let P1 := (SA.filter fun x => fr x = b1 + s) ×ˢ (SB.filter fun y => fq y = a0 + -t)
      let P2 := (SB.filter fun x => fq x = a0 + t) ×ˢ (SA.filter fun y => fr y = b1 + -s)
      have hdisjP : Disjoint P1 P2 := by
        rw [disjoint_left]
        intro ⟨x, y⟩ hp1 hp2
        have hxA : x ∈ SA := (mem_filter.mp (mem_product.mp hp1).1).1
        have hxB : x ∈ SB := (mem_filter.mp (mem_product.mp hp2).1).1
        exact disjoint_left.mp hdisj hxA hxB
      have hP_eq : P = P1 ∪ P2 := by
        ext ⟨x, y⟩
        simp only [P, P1, P2, mem_filter, mem_product, mem_union, map_sub]
        constructor
        · rintro ⟨⟨hxS, hyS⟩, hfq, hfr⟩
          rcases mem_union.mp (hunion.symm ▸ hxS) with hxA | hxB <;>
            rcases mem_union.mp (hunion.symm ▸ hyS) with hyA | hyB
          · exfalso
            rw [hAq x hxA, hAq y hyA, sub_self] at hfq
            exact ht hfq.symm
          · left
            refine ⟨⟨hxA, ?_⟩, ⟨hyB, ?_⟩⟩
            · rw [hBr y hyB] at hfr; linear_combination hfr
            · rw [hAq x hxA] at hfq; linear_combination -hfq
          · right
            refine ⟨⟨hxB, ?_⟩, ⟨hyA, ?_⟩⟩
            · rw [hAq y hyA] at hfq; linear_combination hfq
            · rw [hBr x hxB] at hfr; linear_combination -hfr
          · exfalso
            rw [hBr x hxB, hBr y hyB, sub_self] at hfr
            exact hs hfr.symm
        · rintro (⟨⟨hxA, hfrx⟩, ⟨hyB, hfqy⟩⟩ | ⟨⟨hxB, hfqx⟩, ⟨hyA, hfry⟩⟩)
          · refine ⟨⟨hunion ▸ mem_union_left _ hxA, hunion ▸ mem_union_right _ hyB⟩, ?_, ?_⟩
            · rw [hAq x hxA, hfqy]; ring
            · rw [hfrx, hBr y hyB]; ring
          · refine ⟨⟨hunion ▸ mem_union_right _ hxB, hunion ▸ mem_union_left _ hyA⟩, ?_, ?_⟩
            · rw [hfqx, hAq y hyA]; ring
            · rw [hBr x hxB, hfry]; ring
      rw [hP_eq, card_union_of_disjoint hdisjP, card_product, card_product]
      dsimp [u, v]
      ring
    have hP_side2 : P.card = 2 * q * r := by
      let D : Finset (ZMod N) := univ.filter fun d => (f2 d, fq d, fr d) = (1, t, s)
      have hsub2 : ∀ a b : ZMod 2, a ≠ b → a - b = 1 := by decide
      have hP_fib : ∀ z ∈ P, z.1 - z.2 ∈ D := by
        intro ⟨x, y⟩ hxy
        simp only [P, mem_filter, mem_product] at hxy
        simp only [D, mem_filter, mem_univ, true_and, Prod.mk.injEq]
        refine ⟨?_, hxy.2.1, hxy.2.2⟩
        rcases mem_union.mp (hunion.symm ▸ hxy.1.1) with hxA | hxB <;>
          rcases mem_union.mp (hunion.symm ▸ hxy.1.2) with hyA | hyB
        · exfalso
          have h0 : fq (x - y) = 0 := by rw [map_sub, hAq x hxA, hAq y hyA, sub_self]
          exact ht (hxy.2.1.symm.trans h0)
        · rw [map_sub, hA2 x hxA, hB2 y hyB]
          exact hsub2 cA cB hc_ne
        · rw [map_sub, hB2 x hxB, hA2 y hyA]
          exact hsub2 cB cA hc_ne.symm
        · exfalso
          have h0 : fr (x - y) = 0 := by rw [map_sub, hBr x hxB, hBr y hyB, sub_self]
          exact hs (hxy.2.2.symm.trans h0)
      rw [card_eq_sum_card_fiberwise (f := fun z : ZMod N × ZMod N => z.1 - z.2)
        (s := P) (t := D) hP_fib]
      have hterm : ∀ d ∈ D, (P.filter fun z => z.1 - z.2 = d).card = 1 := by
        intro d hd
        have hd_eq : (f2 d, fq d, fr d) = (1, t, s) := (mem_filter.mp hd).2
        have hd2 : f2 d = 1 := congrArg Prod.fst hd_eq
        have hdq : fq d = t := congrArg (fun p => p.2.1) hd_eq
        have hdr : fr d = s := congrArg (fun p => p.2.2) hd_eq
        have hfilt_eq : P.filter (fun z => z.1 - z.2 = d) =
            (S ×ˢ S).filter (fun z => d = z.1 - z.2) := by
          ext z
          simp only [P, mem_filter]
          constructor
          · rintro ⟨⟨hzS, _⟩, hzd⟩; exact ⟨hzS, hzd.symm⟩
          · rintro ⟨hzS, hzd⟩; exact ⟨⟨hzS, hzd.symm ▸ hdq, hzd.symm ▸ hdr⟩, hzd.symm⟩
        rw [hfilt_eq]
        change nu S d = 1
        have hnd2 : ¬ 2 ∣ d.val := fun h => by
          have := (dvd_val_iff_cast_eq_zero h2N d).mp h
          rw [hd2] at this; exact one_ne_zero this
        have hndq : ¬ q ∣ d.val := fun h => ht (hdq.symm.trans ((dvd_val_iff_cast_eq_zero hqN d).mp h))
        have hndr : ¬ r ∣ d.val := fun h => hs (hdr.symm.trans ((dvd_val_iff_cast_eq_zero hrN d).mp h))
        have hcop_2qr : d.val.Coprime (2 * q * r) := by
          have c2 : d.val.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hnd2).symm
          have cq : d.val.Coprime q := (hq.coprime_iff_not_dvd.mpr hndq).symm
          have cr : d.val.Coprime r := (hr.coprime_iff_not_dvd.mpr hndr).symm
          exact (c2.mul_right cq).mul_right cr
        have hcopN : d.val.Coprime N := by
          have h := hcop_2qr.pow_right 2
          rwa [← hN] at h
        have hunit : IsUnit d := by
          rw [← ZMod.natCast_zmod_val d]
          exact (ZMod.isUnit_iff_coprime d.val N).mpr hcopN
        have horb := horbit hunit.unit 1
        rw [mul_one, hunit.unit_spec, hnuS1] at horb
        exact horb
      calc
        ∑ d ∈ D, (P.filter fun z => z.1 - z.2 = d).card = ∑ _d ∈ D, 1 := sum_congr rfl hterm
        _ = D.card := by simp
        _ = 2 * q * r := triple_fiber_card hq hr hq2 hqr hN h2N hqN hrN (1, t, s)
    have hmul : (q * r) * (A (-t) * B s + A t * B (-s)) = (q * r) * 2 := by
      have h1 : u (-t) * v s + u t * v (-s) = 2 * q * r := hP_side1.symm.trans hP_side2
      rw [hu_eq (-t), hu_eq t, hv_eq s, hv_eq (-s)] at h1
      linarith
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hq.pos hr.pos) hmul
  have hsym : ∀ (t : ZMod q) (s : ZMod r), t ≠ 0 → s ≠ 0 →
      (A t + A (-t)) * (B s + B (-s)) = 4 := by
    intro t s ht hs
    have h1 := hAB t s ht hs
    have h2 := hAB (-t) s (neg_ne_zero.mpr ht) hs
    rw [neg_neg] at h2
    nlinarith
  have h1q : (1 : ZMod q) ≠ 0 := by
    have : Fact q.Prime := ⟨hq⟩
    exact one_ne_zero
  have h1r : (1 : ZMod r) ≠ 0 := by
    have : Fact r.Prime := ⟨hr⟩
    exact one_ne_zero
  set CA : ℕ := A 1 + A (-1)
  set CB : ℕ := B 1 + B (-1)
  have hCACB : CA * CB = 4 := hsym 1 1 h1q h1r
  have hCA_pos : 0 < CA := by
    by_contra h0
    have : CA = 0 := by omega
    rw [this, zero_mul] at hCACB
    omega
  have hCB_pos : 0 < CB := by
    by_contra h0
    have : CB = 0 := by omega
    rw [this, mul_zero] at hCACB
    omega
  have hB_const : ∀ s : ZMod r, s ≠ 0 → B s + B (-s) = CB := by
    intro s hs
    have h1 : CA * (B s + B (-s)) = CA * CB := (hsym 1 s h1q hs).trans hCACB.symm
    exact Nat.eq_of_mul_eq_mul_left hCA_pos h1
  have hCB_bound : (r - 1) * CB ≤ 2 * q := by
    have hsum_er : ∑ s ∈ univ.erase (0 : ZMod r), (B s + B (-s)) = (r - 1) * CB := by
      calc
        ∑ s ∈ univ.erase (0 : ZMod r), (B s + B (-s))
            = ∑ _s ∈ univ.erase (0 : ZMod r), CB :=
              sum_congr rfl fun s hs => hB_const s (mem_erase.mp hs).1
        _ = (univ.erase (0 : ZMod r)).card * CB := by rw [sum_const, smul_eq_mul]
        _ = (r - 1) * CB := by rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    have hneg_sum : ∑ s ∈ univ.erase (0 : ZMod r), B (-s) =
        ∑ s ∈ univ.erase (0 : ZMod r), B s := by
      refine sum_bij (fun s _ => -s) ?_ ?_ ?_ ?_
      · intro s hs
        exact mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp hs).1, mem_univ _⟩
      · intro a _ b _ h; exact neg_inj.mp h
      · intro b hb
        exact ⟨-b, mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp hb).1, mem_univ _⟩, neg_neg b⟩
      · intro _ _; rfl
    have hle_all : ∑ s ∈ univ.erase (0 : ZMod r), B s ≤ q := by
      rw [← hB_sum]
      exact sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    rw [← hsum_er, sum_add_distrib, hneg_sum]
    omega
  have hr_ge : q + 2 ≤ r := by
    have hq_odd : q % 2 = 1 := by
      rcases hq.eq_two_or_odd with h2 | hodd
      · omega
      · exact hodd
    have hr_odd : r % 2 = 1 := by
      rcases hr.eq_two_or_odd with h2 | hodd
      · omega
      · exact hodd
    omega
  have hCB_eq1 : CB = 1 := by
    have hCB_lt : CB < 2 := by
      by_contra hge
      have h2le : 2 ≤ CB := by omega
      have h1 : (r - 1) * 2 ≤ (r - 1) * CB := Nat.mul_le_mul_left (r - 1) h2le
      omega
    omega
  have hB1_cases : (B 1 = 1 ∧ B (-1) = 0) ∨ (B 1 = 0 ∧ B (-1) = 1) := by
    dsimp [CB] at hCB_eq1
    omega
  have hA_eq2 : ∀ t : ZMod q, t ≠ 0 → A t = 2 := by
    intro t ht
    rcases hB1_cases with ⟨hb1, hbm1⟩ | ⟨hb1, hbm1⟩
    · have h := hAB (-t) 1 (neg_ne_zero.mpr ht) h1r
      rw [neg_neg, hb1, hbm1] at h
      omega
    · have h := hAB t 1 ht h1r
      rw [hb1, hbm1] at h
      omega
  let w : ZMod q → ℕ := fun i => (S.filter fun x => fq x = i).card
  have hw_ne : ∀ i : ZMod q, i ≠ a0 → w i = 2 * q := by
    intro i hi
    have ht : i - a0 ≠ 0 := sub_ne_zero.mpr hi
    have hfilt : S.filter (fun x => fq x = i) = SB.filter (fun x => fq x = a0 + (i - a0)) := by
      ext x
      simp only [mem_filter]
      have hi_eq : a0 + (i - a0) = i := add_sub_cancel a0 i
      rw [hi_eq]
      constructor
      · intro ⟨hx, hfx⟩
        rcases mem_union.mp (hunion.symm ▸ hx) with hxA | hxB
        · exfalso; exact hi ((hAq x hxA).symm.trans hfx).symm
        · exact ⟨hxB, hfx⟩
      · intro ⟨hxB, hfx⟩
        exact ⟨hunion ▸ mem_union_right _ hxB, hfx⟩
    dsimp [w]
    rw [hfilt]
    change u (i - a0) = 2 * q
    rw [hu_eq (i - a0), hA_eq2 (i - a0) ht]
    ring
  have hw_sum : ∑ i : ZMod q, w i = 2 * q * r := by
    have h1 := card_eq_sum_card_fiberwise (f := fq) (s := S) (t := (univ : Finset (ZMod q)))
      (fun _ _ => mem_univ _)
    rw [hSc] at h1
    exact h1.symm
  have hw_a0 : w a0 + 2 * q * (q - 1) = 2 * q * r := by
    have h1 : w a0 + ∑ i ∈ univ.erase a0, w i = 2 * q * r := by
      rw [add_sum_erase _ _ (mem_univ a0), hw_sum]
    have hrest : ∑ i ∈ univ.erase a0, w i = 2 * q * (q - 1) := by
      calc
        ∑ i ∈ univ.erase a0, w i = ∑ _i ∈ univ.erase a0, (2 * q) :=
          sum_congr rfl fun i hi => hw_ne i (mem_erase.mp hi).1
        _ = (univ.erase a0).card * (2 * q) := by rw [sum_const, smul_eq_mul]
        _ = (q - 1) * (2 * q) := by rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
        _ = 2 * q * (q - 1) := mul_comm _ _
    rw [hrest] at h1
    exact h1
  let Pq := (S ×ˢ S).filter fun z => fq z.1 - fq z.2 = 1
  have hPq_sum : Pq.card = ∑ i : ZMod q, w i * w (i - 1) := by
    rw [card_eq_sum_card_fiberwise (f := fun z => fq z.1) (s := Pq)
      (t := (univ : Finset (ZMod q))) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun i _ => ?_
    have hfilt : Pq.filter (fun z => fq z.1 = i) =
        (S.filter fun x => fq x = i) ×ˢ (S.filter fun y => fq y = i - 1) := by
      ext ⟨x, y⟩
      simp only [Pq, mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨hx, hy⟩, hdiff⟩, hfx⟩
        refine ⟨⟨hx, hfx⟩, ⟨hy, ?_⟩⟩
        rw [hfx] at hdiff
        linear_combination -hdiff
      · rintro ⟨⟨hx, hfx⟩, ⟨hy, hfy⟩⟩
        refine ⟨⟨⟨hx, hy⟩, ?_⟩, hfx⟩
        rw [hfx, hfy]
        ring
    rw [hfilt, card_product]
  have ha01_ne : a0 + 1 ≠ a0 := by
    intro h
    exact h1q (by linear_combination h)
  have ha0m1_ne : a0 - 1 ≠ a0 := by
    intro h
    have : (-1 : ZMod q) = 0 := by linear_combination h
    exact h1q (neg_eq_zero.mp this)
  have hPq_val : Pq.card = 4 * q * w a0 + (q - 2) * (4 * q ^ 2) := by
    rw [hPq_sum]
    rw [← add_sum_erase _ _ (mem_univ a0)]
    have hmem1 : a0 + 1 ∈ univ.erase a0 := mem_erase.mpr ⟨ha01_ne, mem_univ _⟩
    rw [← add_sum_erase _ _ hmem1]
    have hterm0 : w a0 * w (a0 - 1) = 2 * q * w a0 := by
      rw [hw_ne (a0 - 1) ha0m1_ne, mul_comm]
    have hterm1 : w (a0 + 1) * w (a0 + 1 - 1) = 2 * q * w a0 := by
      rw [add_sub_cancel_right, hw_ne (a0 + 1) ha01_ne]
    have hrest : ∑ i ∈ (univ.erase a0).erase (a0 + 1), w i * w (i - 1) = (q - 2) * (4 * q ^ 2) := by
      have hterm_r : ∀ i ∈ (univ.erase a0).erase (a0 + 1), w i * w (i - 1) = 4 * q ^ 2 := by
        intro i hi
        have hi1 : i ≠ a0 + 1 := (mem_erase.mp hi).1
        have hi0 : i ≠ a0 := (mem_erase.mp (mem_erase.mp hi).2).1
        have him1 : i - 1 ≠ a0 := fun h => hi1 (by linear_combination h)
        rw [hw_ne i hi0, hw_ne (i - 1) him1]
        ring
      calc
        ∑ i ∈ (univ.erase a0).erase (a0 + 1), w i * w (i - 1)
            = ∑ _i ∈ (univ.erase a0).erase (a0 + 1), (4 * q ^ 2) := sum_congr rfl hterm_r
        _ = ((univ.erase a0).erase (a0 + 1)).card * (4 * q ^ 2) := by rw [sum_const, smul_eq_mul]
        _ = (q - 2) * (4 * q ^ 2) := by
          rw [card_erase_of_mem hmem1, card_erase_of_mem (mem_univ a0), card_univ, ZMod.card]
          have : q - 1 - 1 = q - 2 := by omega
          rw [this]
    rw [hterm0, hterm1, hrest]
    ring
  have hPq_id : Pq.card + 4 * q ^ 3 = 8 * q ^ 2 * r := by
    have h1 : (w a0 : ℤ) + 2 * (q : ℤ) * ((q : ℤ) - 1) = 2 * (q : ℤ) * (r : ℤ) := by
      have h := congrArg (Nat.cast (R := ℤ)) hw_a0
      push_cast [Nat.cast_sub (show 1 ≤ q by omega)] at h
      exact h
    have h2 : (Pq.card : ℤ) = 4 * (q : ℤ) * (w a0 : ℤ) + ((q : ℤ) - 2) * (4 * (q : ℤ) ^ 2) := by
      have h := congrArg (Nat.cast (R := ℤ)) hPq_val
      push_cast [Nat.cast_sub (show 2 ≤ q by omega)] at h
      exact h
    have h3 : (Pq.card : ℤ) + 4 * (q : ℤ) ^ 3 = 8 * (q : ℤ) ^ 2 * (r : ℤ) := by
      linear_combination h2 + 4 * (q : ℤ) * h1
    exact_mod_cast h3
  have hr_dvd_Pq : r ∣ Pq.card := by
    have hS_dvd : 2 * q * r ∣ Pq.card := by simpa only [hSc] using hPq_div
    exact (dvd_mul_left r (2 * q)).trans hS_dvd
  have hr_dvd_sum : r ∣ Pq.card + 4 * q ^ 3 := by
    rw [hPq_id]
    exact dvd_mul_left r (8 * q ^ 2)
  have hr_dvd_4q3 : r ∣ 4 * q ^ 3 := (Nat.dvd_add_right hr_dvd_Pq).mp hr_dvd_sum
  rcases hr.dvd_mul.mp hr_dvd_4q3 with hr4 | hrq3
  · have : r ≤ 4 := Nat.le_of_dvd (by decide) hr4
    omega
  · have hrq : r ∣ q := hr.dvd_of_dvd_pow hrq3
    have : r ≤ q := Nat.le_of_dvd hq.pos hrq
    omega

theorem solve :
    ∀ (N q r : ℕ) [NeZero N], q.Prime → r.Prime → 2 < q → q < r → N = (2 * q * r) ^ 2 → 5 ≤ q →
      ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
      S.card = 2 * q * r → T.card = 2 * q * r → S.card * T.card = N → nu S 1 = 1 → nu T 1 = 1 →
      (∀ X ∈ [S, T], ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu X (↑u * y) = nu X y) →
      (∀ X ∈ [S, T], ∀ l : ℕ, l.Prime → 2 < l → l ^ 2 ∣ N → l ∣ X.card →
        ∀ i : ℕ, l ∣ (X.filter fun x => x.val % l = i).card) →
      (∀ X ∈ [S, T], ∀ (M k : ℕ) [NeZero M], M.Coprime k → X.card = M * k → ∀ d : M ∣ N,
        let f := ZMod.castHom d (ZMod M)
        X.card ∣ ((X ×ˢ X).filter fun z => f z.1 - f z.2 = 1).card) →
      (∀ X Y : Finset (ZMod N), ((X = S ∧ Y = T) ∨ (X = T ∧ Y = S)) →
        ∀ (l k : ℕ) [NeZero l], l.Prime → 2 < l → l.Coprime k → X.card = l * k → ∀ d : l ∣ N,
        let f := ZMod.castHom d (ZMod l)
        ∃ a : ℕ, 0 < a ∧ a < k ∧ l ∣ k - a ∧ nu Y (↑(N / l : ℕ)) = l * a ∧
          ∀ u : ZMod l, u ≠ 0 → ((X ×ˢ X).filter fun z => f z.1 - f z.2 = u).card = X.card * (k - a)) →
      (∀ x ∈ S, ∀ y ∈ S, 2 ∣ (x - y).val → q ∣ (x - y).val ∨ r ∣ (x - y).val) →
      False := by
  intro N q r _ hq hr hq2 hqr hN hq5 S T hd _ _ hSc hTc _ hnuS1 _ horbit hldiv hdiv hpar hsep
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero r := ⟨hr.ne_zero⟩
  have h2N : 2 ∣ N := by rw [hN]; exact ⟨2 * q ^ 2 * r ^ 2, by ring⟩
  have hq2N : q ^ 2 ∣ N := by rw [hN]; exact ⟨4 * r ^ 2, by ring⟩
  have hr2N : r ^ 2 ∣ N := by rw [hN]; exact ⟨4 * q ^ 2, by ring⟩
  have hqN : q ∣ N := (dvd_pow_self q (by decide : 2 ≠ 0)).trans hq2N
  have hrN : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans hr2N
  let f2 := ZMod.castHom h2N (ZMod 2)
  let fq := ZMod.castHom hqN (ZMod q)
  let fr := ZMod.castHom hrN (ZMod r)
  let S0 := S.filter fun x => f2 x = 0
  let S1 := S.filter fun x => f2 x = 1
  have ⟨hS0c, hS1c⟩ := parity_cards_eq hq hr hq2 hqr h2N S T hd hSc hTc hnuS1
  have hdisj : Disjoint S0 S1 := by
    rw [disjoint_left]
    intro x hx0 hx1
    have h0 : f2 x = 0 := (mem_filter.mp hx0).2
    have h1 : f2 x = 1 := (mem_filter.mp hx1).2
    rw [h0] at h1
    exact zero_ne_one h1
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hunion : S0 ∪ S1 = S := by
    ext x
    simp only [S0, S1, mem_union, mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases hz2 (f2 x) with h0 | h1
      · exact Or.inl ⟨hx, h0⟩
      · exact Or.inr ⟨hx, h1⟩
  have hS0_ne : S0.Nonempty := card_pos.mp (by rw [hS0c]; exact Nat.mul_pos hq.pos hr.pos)
  have hS1_ne : S1.Nonempty := card_pos.mp (by rw [hS1c]; exact Nat.mul_pos hq.pos hr.pos)
  have hS0_lines := grid_constant_line S0 hS0_ne fq fr fun x hx y hy => by
    have h2xy : 2 ∣ (x - y).val := (dvd_sub_val_iff h2N x y).mpr
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    rcases hsep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 h2xy with hqxy | hrxy
    · exact Or.inl ((dvd_sub_val_iff hqN x y).mp hqxy)
    · exact Or.inr ((dvd_sub_val_iff hrN x y).mp hrxy)
  have hS1_lines := grid_constant_line S1 hS1_ne fq fr fun x hx y hy => by
    have h2xy : 2 ∣ (x - y).val := (dvd_sub_val_iff h2N x y).mpr
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    rcases hsep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 h2xy with hqxy | hrxy
    · exact Or.inl ((dvd_sub_val_iff hqN x y).mp hqxy)
    · exact Or.inr ((dvd_sub_val_iff hrN x y).mp hrxy)
  have hS_pos : 0 < S.card := by
    rw [hSc]; exact Nat.mul_pos (Nat.mul_pos (by decide) hq.pos) hr.pos
  have hcop_q_2r : q.Coprime (2 * r) :=
    ((Nat.coprime_primes hq Nat.prime_two).mpr (by omega)).mul_right
      ((Nat.coprime_primes hq hr).mpr (by omega))
  have hcop_r_2q : r.Coprime (2 * q) :=
    ((Nat.coprime_primes hr Nat.prime_two).mpr (by omega)).mul_right
      ((Nat.coprime_primes hr hq).mpr (by omega))
  have hpar_q : ∃ a : ℕ, 0 < a ∧ a < 2 * r ∧ q ∣ 2 * r - a ∧
      ∀ u : ZMod q, u ≠ 0 →
        ((S ×ˢ S).filter fun z => fq z.1 - fq z.2 = u).card = S.card * (2 * r - a) := by
    obtain ⟨a, ha1, ha2, ha3, _, ha5⟩ := hpar S T (Or.inl ⟨rfl, rfl⟩) q (2 * r) hq hq2
      hcop_q_2r (by rw [hSc]; ring) hqN
    exact ⟨a, ha1, ha2, ha3, ha5⟩
  have hpar_r : ∃ a : ℕ, 0 < a ∧ a < 2 * q ∧ r ∣ 2 * q - a ∧
      ∀ u : ZMod r, u ≠ 0 →
        ((S ×ˢ S).filter fun z => fr z.1 - fr z.2 = u).card = S.card * (2 * q - a) := by
    obtain ⟨a, ha1, ha2, ha3, _, ha5⟩ := hpar S T (Or.inl ⟨rfl, rfl⟩) r (2 * q) hr (by omega)
      hcop_r_2q (by rw [hSc]; ring) hrN
    exact ⟨a, ha1, ha2, ha3, ha5⟩
  have horbS : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y :=
    horbit S (by simp)
  have hq_divS : ∀ i : ZMod q, q ∣ (S.filter fun x => fq x = i).card := by
    intro i
    rw [filter_cast_eq_filter_mod hqN S i]
    exact hldiv S (by simp) q hq hq2 hq2N ⟨2 * r, by rw [hSc]; ring⟩ i.val
  have hr_divS : ∀ j : ZMod r, r ∣ (S.filter fun x => fr x = j).card := by
    intro j
    rw [filter_cast_eq_filter_mod hrN S j]
    exact hldiv S (by simp) r hr (by omega) hr2N ⟨2 * q, by rw [hSc]; ring⟩ j.val
  have hPq_div : S.card ∣ ((S ×ˢ S).filter fun z => fq z.1 - fq z.2 = 1).card :=
    hdiv S (by simp) q (2 * r) hcop_q_2r (by rw [hSc]; ring) hqN
  rcases hS0_lines with ⟨a0, h0q⟩ | ⟨b0, h0r⟩ <;> rcases hS1_lines with ⟨a1, h1q⟩ | ⟨b1, h1r⟩
  · exact same_orient_absurd hq5 hqN S S0 S1 hunion hS_pos hpar_q a0 a1 h0q h1q
  · exact opposite_orient_absurd hq hr hq2 hqr hq5 hN h2N hqN hrN S S0 S1 hdisj hunion
      hSc hS0c hS1c hnuS1 horbS hq_divS hr_divS hPq_div 0 1 zero_ne_one
      (fun x hx => (mem_filter.mp hx).2) (fun x hx => (mem_filter.mp hx).2) a0 h0q b1 h1r
  · exact opposite_orient_absurd hq hr hq2 hqr hq5 hN h2N hqN hrN S S1 S0 hdisj.symm
      (by rw [union_comm, hunion]) hSc hS1c hS0c hnuS1 horbS hq_divS hr_divS hPq_div 1 0
      one_ne_zero (fun x hx => (mem_filter.mp hx).2) (fun x hx => (mem_filter.mp hx).2)
      a1 h1q b0 h0r
  · exact same_orient_absurd (by omega) hrN S S0 S1 hunion hS_pos hpar_r b0 b1 h0r h1r

end EvenSquareFinal

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1.H4 := EvenSquareFinal.solve
