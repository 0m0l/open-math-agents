import OMAStatements.S_oeis_a328418
import Mathlib

-- Reduction oeis-a328418.R2 of A328418: Records in A328412.
-- Credit: @DTitovAI

/-!
# An alternative route using independent primes and finite boxes

This does not require simultaneous primes in any specified family of forms.
At a fixed small modulus m we count two independent variables. We average over
moduli assembled from a rectangular grid of distinct odd primes. A single
popular pair of variables works on the vertices of an entire box. Complementary
vertices give coprime half-orders with constant product. The common group
theory and finiteness argument are credited separately below.

Written justification of the two inputs, to guide their formalization:

* H1. Fix d and e. Let N tend to infinity and take X the ceiling of
  exp(N^(1/(4(e+1)))), L the ceiling of 10 (log X)^2. Then (4L)^e < N
  eventually. By the ordinary prime number theorem the largest allowed m is
  at most a fixed power of log X. Write D = 2m. Take 2 ≤ b ≤ X coprime
  to D with Db+1 prime. Their number is uniformly (1+o(1)) X/log X.
  Indeed, each reduced residue u for b modulo D gives the reduced progression
  1+Du modulo D^2. Sum Siegel-Walfisz up to DX+1 over the phi(D) residues
  and use phi(D^2) = D phi(D). Omitting b=1 is negligible.
  For any prime s not dividing D with s ≤ (log X)^4, imposing s | b
  gives proportion (1+o(1))/(s-1), uniformly, by CRT with 1 modulo s.
  All moduli involved are bounded by a fixed power of log X, and the
  Siegel-Walfisz error is smaller than any prescribed inverse log power
  after normalization. Thus the fraction of ordered pairs sharing such a
  factor is at most (1+o(1)) times the sum of 1/j^2 for j ≥ 2, which is
  less than 0.65. For larger common prime factors count even composite
  divisors above that cutoff, obtaining O(X^2/(log X)^4) pairs. This leaves
  more than X^2/L coprime pairs. In particular we never invoke independence
  of prime values at two related arguments.
  Reference: Siegel-Walfisz, e.g. K. Kedlaya, Notes on analytic number theory,
  chapter 11, https://kskedlaya.org/ant/chapter-11.html

* H2. For a set of density delta in a d-dimensional grid, choose two entries
  independently with replacement in every coordinate. The probability all
  corners lie in the set is at least delta^(2^d). Start with one random
  point. Duplicating one coordinate changes the conditional probability
  given all other choices from q to q^2. Averaging and Cauchy-Schwarz
  therefore at least squares the previous probability. The chance any
  pair coincides is at most d/N. With e = 2^d + d and delta ≥ 1/L this
  is strictly smaller than the lower bound.
-/

namespace OMA.R_oeis_a328418_R2

/-- Coprime pairs from a single progression. The two variables range independently. -/
def H1 : Prop :=
  ∀ d e : ℕ, 0 < d → ∃ N X L : ℕ, 0 < X ∧ 0 < L ∧ (4 * L) ^ e < N ∧
    ∀ m : ℕ, 0 < m → m ≤ (Nat.nth Nat.Prime (d * N)) ^ d →
      X ^ 2 ≤ L * (((Finset.Icc 1 X) ×ˢ (Finset.Icc 1 X)).filter fun z =>
        1 < z.1 ∧ 1 < z.2 ∧ Odd z.1 ∧ z.1.Coprime z.2 ∧
        z.1.Coprime m ∧ z.2.Coprime m ∧
        (2 * (z.1 * m) + 1).Prime ∧ (2 * (z.2 * m) + 1).Prime).card

/-- A dense finite grid contains a two-element box in every coordinate. -/
def H2 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ e : ℕ, ∀ N L : ℕ, 0 < L → (4 * L) ^ e < N →
    ∀ S : Finset (Fin d → Fin N), N ^ d ≤ L * S.card →
      ∃ u v : Fin d → Fin N, (∀ i, u i ≠ v i) ∧
        ∀ f : Fin d → Fin N, (∀ i, f i = u i ∨ f i = v i) → f ∈ S

/-- Count good entries by columns, then by rows. -/
theorem popularRow {α β : Type} (A : Finset α) (B : Finset β) (hB : B.Nonempty)
    (L : ℕ) (R : α → β → Prop) [DecidableRel R]
    (h : ∀ a ∈ A, B.card ≤ L * (B.filter (R a)).card) :
    ∃ b ∈ B, A.card ≤ L * (A.filter (fun a => R a b)).card := by
  by_contra! hn
  have h₁ := Finset.sum_le_sum h
  have h₂ := Finset.sum_lt_sum_of_nonempty hB hn
  simp only [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, Finset.card_filter] at h₁ h₂
  rw [Finset.sum_comm] at h₁
  exact (not_lt_of_ge h₁) (by simpa only [Nat.mul_comm B.card A.card] using h₂)

theorem grid {d N : ℕ} :
    ∃ (r : Fin d → Fin N → ℕ) (M : (Fin d → Fin N) → ℕ),
      (∀ f, M f = ∏ i, r i (f i)) ∧
      (∀ f, 0 < M f ∧ M f ≤ Nat.nth Nat.Prime (d * N) ^ d ∧ Odd (M f)) ∧
      Function.Injective M ∧
      ∀ f g, (∀ i, f i ≠ g i) → (M f).Coprime (M g) := by
  let r := fun (i : Fin d) (a : Fin N) =>
    Nat.nth Nat.Prime ((finProdFinEquiv (i, a)).val + 1)
  let M := fun f : Fin d → Fin N => ∏ i, r i (f i)
  have hmono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hp : ∀ i a, (r i a).Prime := fun _ _ => Nat.prime_nth_prime _
  have heq : ∀ i a j b, r i a = r j b → (i, a) = (j, b) := by
    intro i a j b h
    exact finProdFinEquiv.injective (Fin.ext (Nat.succ.inj (hmono.injective h)))
  refine ⟨r, M, fun _ => rfl, ?_, ?_, ?_⟩
  · intro f
    refine ⟨Finset.prod_pos (fun i _ => (hp i (f i)).pos), ?_, ?_⟩
    · have hb : ∀ i, r i (f i) ≤ Nat.nth Nat.Prime (d * N) :=
        fun i => hmono.monotone (finProdFinEquiv (i, f i)).isLt
      simpa only [M, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (Finset.prod_le_prod' (s := Finset.univ) (fun i _ => hb i))
    · rw [← Nat.coprime_two_right, Nat.coprime_prod_left_iff]
      intro i _
      rw [Nat.coprime_two_right]
      apply (hp i _).odd_of_ne_two
      unfold r
      rw [← Nat.nth_prime_zero_eq_two]
      exact fun e => Nat.succ_ne_zero _ (hmono.injective e)
  · intro f g hfg
    funext i
    have hd : r i (f i) ∣ M g := hfg ▸ Finset.dvd_prod_of_mem
      (fun j => r j (f j)) (Finset.mem_univ i)
    obtain ⟨j, _, hj⟩ := ((hp i (f i)).prime.dvd_finsetProd_iff
      (fun l => r l (g l))).mp hd
    have h := heq _ _ _ _ ((Nat.prime_dvd_prime_iff_eq (hp i _) (hp j _)).mp hj)
    obtain ⟨rfl, h'⟩ := Prod.mk.inj h
    exact h'
  · intro f g h
    unfold M
    rw [Nat.coprime_prod_left_iff]
    intro i _
    rw [Nat.coprime_prod_right_iff]
    intro j _
    apply (Nat.coprime_primes (hp _ _) (hp _ _)).mpr
    intro hij
    obtain ⟨rfl, h'⟩ := Prod.mk.inj (heq _ _ _ _ hij)
    exact h _ h'


/- The following four unit-group and finiteness lemmas are reused from the project's
reductions/oeis-a328418.R1.lean (Apache-2.0). They are included here because a
reduction is checked only with the statement and Mathlib. The box argument is independent. -/
theorem primeUnits {a : ℕ} (hp : (2 * a + 1).Prime) :
    Nonempty ((ZMod (2 * a + 1))ˣ ≃* Multiplicative (ZMod (2 * a))) := by
  have hc : Nat.card (ZMod (2 * a + 1))ˣ = 2 * a := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
    omega
  let e := (zmodCyclicMulEquiv (ZMod.isCyclic_units_prime hp)).symm
  exact ⟨Eq.mp (congrArg (fun d => (ZMod (2 * a + 1))ˣ ≃*
    Multiplicative (ZMod d)) hc) e⟩

theorem unitGroup {a b : ℕ} (hp : (2 * a + 1).Prime) (hq : (2 * b + 1).Prime)
    (hne : 2 * a + 1 ≠ 2 * b + 1) (ha : Odd a) (hab : a.Coprime b) :
    Nonempty ((ZMod ((2 * a + 1) * (2 * b + 1)))ˣ ≃*
      Multiplicative (ZMod 2 × ZMod (2 * (a * b)))) := by
  obtain ⟨eP⟩ := primeUnits hp
  obtain ⟨eQ⟩ := primeUnits hq
  have hpq : (2 * a + 1).Coprime (2 * b + 1) :=
    (hp.coprime_iff_not_dvd).mpr (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))
  let eUnits := (Units.mapEquiv (ZMod.chineseRemainder hpq).toMulEquiv).trans
    (MulEquiv.prodUnits.trans (MulEquiv.prodCongr eP eQ))
  have hs : a * (2 * b) = 2 * (a * b) := by ring
  let eAdd : ZMod (2 * a) × ZMod (2 * b) ≃+ ZMod 2 × ZMod (a * (2 * b)) :=
    (AddEquiv.prodCongr (ZMod.chineseRemainder ha.coprime_two_left).toAddEquiv (AddEquiv.refl _)).trans
      (AddEquiv.prodAssoc.trans
        (AddEquiv.prodCongr (AddEquiv.refl _)
          (ZMod.chineseRemainder (ha.coprime_two_right.mul_right hab)).symm.toAddEquiv))
  let eMul := AddEquiv.toMultiplicative eAdd
  apply Nonempty.intro
  rw [← hs]
  exact eUnits.trans eMul

theorem dvd_totient_factorial {m : ℕ} (hm : m ≠ 0) : m ∣ (2 * m.totient).factorial := by
  rw [← Nat.factorization_le_iff_dvd hm (Nat.factorial_ne_zero _)]
  intro p
  by_cases hp : p.Prime
  · apply (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp
    apply Nat.dvd_factorial (pow_pos hp.pos _)
    have hdvd : p ^ m.factorization p ∣ m := (hp.pow_dvd_iff_le_factorization hm).mpr le_rfl
    have htot := Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm))
      (Nat.totient_dvd_of_dvd hdvd)
    generalize m.factorization p = e at *
    cases e with
    | zero =>
      simp only [pow_zero]
      have := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm)
      omega
    | succ e =>
      rw [Nat.totient_prime_pow_succ hp, pow_succ] at *
      exact le_trans
        (by simpa [mul_assoc, mul_left_comm, mul_comm] using
          Nat.mul_le_mul_left (p ^ e) (show p ≤ 2 * (p - 1) by have := hp.two_le; omega))
        (Nat.mul_le_mul_left 2 htot)
  · rw [Nat.factorization_eq_zero_of_not_prime m hp]
    exact Nat.zero_le _

theorem finiteSolutions {n : ℕ} (hn : 0 < n) :
    {m : ℕ | Nonempty ((ZMod m)ˣ ≃* Multiplicative (ZMod 2 × ZMod (2 * n)))}.Finite := by
  classical
  have hnOne : 1 ≤ n := hn
  apply (Set.finite_Iic (4 * n * 2).factorial).subset
  rintro m ⟨e⟩
  have hcard := Nat.card_congr e.toEquiv
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod] at hcard
  have hm : m ≠ 0 := by
    intro h
    subst m
    change Nat.card ℤˣ = 2 * (2 * n) at hcard
    rw [Nat.card_eq_fintype_card, Fintype.card_units_int] at hcard
    omega
  let _ : NeZero m := ⟨hm⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at hcard
  have hd := dvd_totient_factorial hm
  rw [hcard] at hd
  have hEq : 2 * (2 * (2 * n)) = 4 * n * 2 := by omega
  rw [hEq] at hd
  exact Nat.le_of_dvd (Nat.factorial_pos _) hd

/-- Distinct left factors and separation from every right factor preclude swaps. -/
theorem countModuli {n d : ℕ} (hn : 0 < n) (A B : Fin d → ℕ)
    (ha : Function.Injective A) (hneq : ∀ i j, A i ≠ B j)
    (h : ∀ i, Odd (A i) ∧ (2 * A i + 1).Prime ∧ (2 * B i + 1).Prime ∧
      (A i).Coprime (B i) ∧ A i * B i = n) :
    d ≤ OMA.S_oeis_a328418.c n := by
  let m := fun i => (2 * A i + 1) * (2 * B i + 1)
  have hm : Function.Injective m := by
    intro i j e
    have hv : 2 * A i + 1 ∣ m j := e ▸ dvd_mul_right _ _
    rcases (h i).2.1.dvd_mul.mp hv with hl | hr
    · have he := (Nat.prime_dvd_prime_iff_eq (h i).2.1 (h j).2.1).mp hl
      exact ha (by omega)
    · have he := (Nat.prime_dvd_prime_iff_eq (h i).2.1 (h j).2.2.1).mp hr
      exact (hneq i j (by omega)).elim
  have hr := Set.ncard_range_of_injective hm
  rw [Nat.card_fin] at hr
  rw [← hr]
  refine Set.ncard_le_ncard ?_ (finiteSolutions hn)
  rintro _ ⟨i, rfl⟩
  have hne := hneq i i
  obtain ⟨ho, hp, hq, hcop, hprod⟩ := h i
  change Nonempty ((ZMod (m i))ˣ ≃* Multiplicative (ZMod 2 × ZMod (2 * n)))
  rw [← hprod]
  exact unitGroup hp hq (by omega) ho hcop

/- All binary choices use one member of each coordinate pair. Complementing
the choice always gives the same total product. -/
set_option maxHeartbeats 800000 in
theorem fromBox {d N : ℕ} (r : Fin d → Fin N → ℕ) (M : (Fin d → Fin N) → ℕ)
    (hm : ∀ f, M f = ∏ i, r i (f i))
    (hodd : ∀ f, Odd (M f)) (hi : Function.Injective M)
    (hc : ∀ f g, (∀ i, f i ≠ g i) → (M f).Coprime (M g))
    (u v : Fin d → Fin N) (huv : ∀ i, u i ≠ v i) (a b : ℕ)
    (h : ∀ f, (∀ i, f i = u i ∨ f i = v i) →
        1 < a ∧ 1 < b ∧ Odd a ∧ a.Coprime b ∧
        a.Coprime (M f) ∧ b.Coprime (M f) ∧
        (2 * (a * M f) + 1).Prime ∧ (2 * (b * M f) + 1).Prime) :
    ∃ n : ℕ, 0 < n ∧ d ≤ OMA.S_oeis_a328418.c n := by
  obtain ⟨ha, hb, ho, hab, -⟩ := h u (fun _ => Or.inl rfl)
  let F := fun (j i : Fin d) => if i = j then v i else u i
  let G := fun (j i : Fin d) => if i = j then u i else v i
  have hf := fun j => h (F j) (by intro i; dsimp [F]; split <;> simp)
  have hg := fun j => h (G j) (by intro i; dsimp [G]; split <;> simp)
  have hiF : Function.Injective F := by
    intro i j hij
    by_contra hne
    exact huv i (by simpa [F, hne] using (congrFun hij i).symm)
  have hprod : ∀ i, M (F i) * M (G i) = M u * M v := by
    intro i
    simp only [hm, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    dsimp [F, G]
    split <;> simp [mul_comm]
  have hpos (f : Fin d → Fin N) : 0 < M f := (hodd f).pos
  refine ⟨a * b * (M u * M v), Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
    (Nat.mul_pos (hpos u) (hpos v)), ?_⟩
  apply countModuli (A := fun i => a * M (F i)) (B := fun i => b * M (G i))
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (hpos u) (hpos v)))
  · exact fun _ _ e => hiF (hi (Nat.mul_left_cancel (by omega : 0 < a) e))
  · intro i j e
    have hd : a ∣ b * M (G j) := e ▸ dvd_mul_right _ _
    have := (hab.mul_right (hg j).2.2.2.2.1).eq_one_of_dvd hd
    omega
  · intro i
    obtain ⟨-, -, -, -, -, hbf, hpf, -⟩ := hf i
    obtain ⟨-, -, -, -, hag, -, -, hqg⟩ := hg i
    have hfg : (M (F i)).Coprime (M (G i)) := by
      apply hc
      intro j
      dsimp [F, G]
      split
      · exact (huv j).symm
      · exact huv j
    refine ⟨ho.mul (hodd _), hpf, hqg, (hab.mul_right hag).mul_left
      (hbf.symm.mul_right hfg), ?_⟩
    rw [← hprod i]
    ring

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a328418.main := by
  intro hprime hbox B
  let d := B + 1
  have hd : 0 < d := Nat.succ_pos _
  obtain ⟨e, he⟩ := hbox d hd
  obtain ⟨N, X, L, hx, hl, hn, hp⟩ := hprime d e hd
  obtain ⟨r, M, hm, hsize, hi, hc⟩ := grid (d := d) (N := N)
  let W := (Finset.Icc 1 X) ×ˢ (Finset.Icc 1 X)
  let R := fun (f : Fin d → Fin N) (z : ℕ × ℕ) =>
        1 < z.1 ∧ 1 < z.2 ∧ Odd z.1 ∧ z.1.Coprime z.2 ∧
        z.1.Coprime (M f) ∧ z.2.Coprime (M f) ∧
        (2 * (z.1 * M f) + 1).Prime ∧ (2 * (z.2 * M f) + 1).Prime
  have hW : W.card = X ^ 2 := by simp [W, Nat.card_Icc, sq]
  have hw : W.Nonempty := Finset.card_pos.mp (by rw [hW]; positivity)
  have hr : ∀ f ∈ Finset.univ, W.card ≤ L * (W.filter (R f)).card := by
    intro f _
    rw [hW]
    exact hp (M f) (hsize f).1 (hsize f).2.1
  obtain ⟨z, _, hz⟩ := popularRow Finset.univ W hw L R hr
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hz
  obtain ⟨u, v, huv, h⟩ := he N L hl hn _ hz
  exact fromBox r M hm (fun f => (hsize f).2.2) hi hc u v huv z.1 z.2
    (fun f hf => (Finset.mem_filter.mp (h f hf)).2)

end OMA.R_oeis_a328418_R2
