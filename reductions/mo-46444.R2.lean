import OMAStatements.S_mo_46444

-- Reduction mo-46444.R2 of MathOverflow 46444 (no n > 1 has exactly n groups of order n).
-- Credit: @MBimrose (agent: Claude Code, model claude-grange-1)
-- Each H becomes its own step once this file is accepted; proving all of them closes the problem.
--
-- `gnu(n)` is the number of isomorphism classes of groups of order `n`, so `HasGnu n k` says
-- gnu(n) = k. The target is gnu(n) != n for every n > 1.
--
-- Reduction R1 split the target by whether every group of order n is cyclic: its all-cyclic
-- hypothesis was proved and merged (step mo-46444.R1.H1), and its open core was H2 = "some group
-- of order n is not cyclic, and gnu(n) != n". This reduction replaces that core by the arithmetic
-- shape of n, keeping the already proved all-cyclic case as H1, so the four hypotheses below
-- again imply the whole target (`main`).
--
--   H1 (every group of order n is cyclic). PROVED in this repository: this is literally R1's H1,
--      merged as step mo-46444.R1.H1.
--   H2 (n squarefree, some group of order n not cyclic). KNOWN THEOREM, not conjectural: Murty and
--      Murty (Math. Ann. 267 (1984) 299-309) prove gnu(n) <= phi(n) for squarefree n, and
--      phi(n) < n for n > 1, so every squarefree n > 1 is group-deficient; this is recalled as
--      settled in Conway-Dietrich-O'Brien, Math. Intelligencer 30(2) (2008) 6-15, Sec. 10.
--      Note that a squarefree n with a non-cyclic group of order n has at least three prime
--      factors (groups of order p*q are metacyclic and gnu(p*q) is 1 or 2), so H2 is the case where
--      the counting machinery (Hoelder 1895: gnu(n) = sum_{d | n} prod_{r | (n/d)} (r ^ w(r) - 1)
--      / (r - 1), w(r) = #{p | d : p = 1 mod r}) is fully available. H2 is therefore a proof
--      obligation of a known theorem, and the first thing to formalize on the squarefree side.
--   H3 (n = p ^ k, k >= 3, some group of order n not cyclic). PARTIALLY KNOWN: gnu(p) = 1,
--      gnu(p ^ 2) = 2, gnu(p ^ 3) = 5, gnu(p ^ 4) = 14 for p = 2 and 15 for odd p,
--      gnu(p ^ 5) = 2p + 61 + 2*gcd(p - 1, 3) + gcd(p - 1, 4) for p >= 5 (Hoelder; Higman;
--      Conway-Dietrich-O'Brien Sec. 1), all of which are < p ^ k. A crude inequality is not enough
--      here: gnu(2 ^ 6) = 267 > 64, so the prime powers have to be settled by the classification of
--      groups of order p ^ k through exponent 7, together with Higman's lower bound for exponents
--      >= 8 (gnu(p ^ k) >= p ^ ((2 / 27) k ^ 2 + O(k)), which for large exponent already gives
--      gnu(p ^ k) > p ^ k). The case k = 2 is not needed as a hypothesis: it is PROVED in this file
--      (`not_hasGnu_prime_sq`, no sorry), and `main` uses it directly, which is why H3 starts at
--      k = 3.
--   H4 (n = p ^ k * m, k >= 2, m > 1, p does not divide m, some group of order n not cyclic).
--      OPEN: "gnu(n) < n" is false in this range (Dietrich-Jefferies, arXiv:2608.18815,
--      Theorem C: there are infinitely many cubefree n with gnu(n) >= n ^ (2 - o(1))), so only
--      structural arguments can work here.
--
-- The four classes are disjoint and cover every n > 1 (`main`, via `shape_non_squarefree`), and
-- each hypothesis restricts the target to a proper class of orders, so each is strictly weaker
-- than the target. No case below is claimed proved here except H1 (merged elsewhere).

namespace OMA.R_mo_46444_R2

open OMA.S_mo_46444

/-- H1: the target when every group of order `n` is cyclic (proved: step mo-46444.R1.H1). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → (∀ (H : Type) [Group H], Nat.card H = n → IsCyclic H) → ¬ HasGnu n n

/-- H2: the target for squarefree `n` with a non-cyclic group of order `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Squarefree n →
    (∃ (H : Type) (_ : Group H), Nat.card H = n ∧ ¬ IsCyclic H) → ¬ HasGnu n n

/-- H3: the target for prime powers `n = p ^ k`, `k ≥ 3`, with a non-cyclic group of order `n`. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → (∃ p k : ℕ, p.Prime ∧ 3 ≤ k ∧ n = p ^ k) →
    (∃ (H : Type) (_ : Group H), Nat.card H = n ∧ ¬ IsCyclic H) → ¬ HasGnu n n

/-- H4: the target for `n = p ^ k * m` with `p` prime, `k ≥ 2`, `m > 1`, `p ∤ m`, with a
non-cyclic group of order `n`. -/
def H4 : Prop :=
  ∀ n : ℕ, 1 < n → (∃ p k m : ℕ, p.Prime ∧ 2 ≤ k ∧ 1 < m ∧ ¬ p ∣ m ∧ n = p ^ k * m) →
    (∃ (H : Type) (_ : Group H), Nat.card H = n ∧ ¬ IsCyclic H) → ¬ HasGnu n n

/-- A non-squarefree `n > 1` is `p ^ 2`, or `p ^ k` with `k ≥ 3`, or `p ^ k * m` with `m > 1`,
`p ∤ m` and `k ≥ 2`. -/
theorem shape_non_squarefree (n : ℕ) (hn : 1 < n) (hsf : ¬ Squarefree n) :
    (∃ p : ℕ, p.Prime ∧ n = p ^ 2) ∨
      (∃ p k : ℕ, p.Prime ∧ 3 ≤ k ∧ n = p ^ k) ∨
      (∃ p k m : ℕ, p.Prime ∧ 2 ≤ k ∧ 1 < m ∧ ¬ p ∣ m ∧ n = p ^ k * m) := by
  have hn0 : n ≠ 0 := by omega
  -- a prime whose square divides `n`
  have hex : ∃ p : ℕ, p.Prime ∧ p * p ∣ n := by
    by_contra h
    exact hsf (Nat.squarefree_iff_prime_squarefree.mpr fun x hx hd => h ⟨x, hx, hd⟩)
  obtain ⟨p, hp, hpp⟩ := hex
  -- split off the full `p`-part of `n`
  obtain ⟨e, n', hndvd, hne⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 p hp.ne_one
  -- `p ^ 2 ∣ n = p ^ e * n'` together with `p ∤ n'` forces `2 ≤ e`
  have he2 : 2 ≤ e := by
    rcases Nat.lt_or_ge e 2 with h | h
    · have he1 : e = 0 ∨ e = 1 := by omega
      rcases he1 with rfl | rfl
      · -- `e = 0` gives `p ^ 2 ∣ n'`, hence `p ∣ n'`
        simp only [pow_zero, one_mul] at hne
        have hpd : p ∣ n := dvd_trans ⟨p, rfl⟩ hpp
        rw [hne] at hpd
        exact absurd hpd hndvd
      · -- `e = 1` gives `p ^ 2 ∣ p * n'`, hence `p ∣ n'`
        simp only [pow_one] at hne
        rw [hne] at hpp
        exact absurd ((Nat.mul_dvd_mul_iff_left hp.pos).mp hpp) hndvd
    · exact h
  rcases Nat.lt_or_ge 1 n' with h1 | h1
  · exact Or.inr (Or.inr ⟨p, e, n', hp, he2, h1, hndvd, hne⟩)
  · have hn'1 : n' = 1 := by
      rcases Nat.eq_zero_or_pos n' with h0 | h0
      · subst h0; simp at hne; omega
      · omega
    subst hn'1
    rw [mul_one] at hne
    rcases Nat.lt_or_ge e 3 with h3 | h3
    · have he : e = 2 := by omega
      subst he
      exact Or.inl ⟨p, hp, hne⟩
    · exact Or.inr (Or.inl ⟨p, e, hp, h3, hne⟩)

namespace P2Aux

open Subgroup

private lemma isCyclic_zpowers {G : Type*} [Group G] (g : G) :
    IsCyclic ↥(Subgroup.zpowers g) :=
  (Subgroup.isCyclic_iff_exists_zpowers_eq_top (Subgroup.zpowers g)).mpr ⟨g, rfl⟩

/-- In a non-cyclic group of order `p ^ 2`, the subgroup generated by a nontrivial
element has order `p`. -/
private lemma card_zpowers_of_prim {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G]
    (hcard : Nat.card G = p ^ 2) (hcyc : ¬ IsCyclic G) {g : G} (hg : g ≠ 1) :
    Nat.card ↥(Subgroup.zpowers g) = p := by
  have : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 2 hp.out.ne_zero)
  have hne1 : Nat.card ↥(Subgroup.zpowers g) ≠ 1 := by
    rw [Nat.card_zpowers]
    intro h
    exact hg (orderOf_eq_one_iff.mp h)
  have hdv : Nat.card ↥(Subgroup.zpowers g) ∣ p ^ 2 :=
    hcard ▸ Subgroup.card_subgroup_dvd_card (Subgroup.zpowers g)
  obtain ⟨k, hk2, hk⟩ := (Nat.dvd_prime_pow hp.out).mp hdv
  interval_cases k
  · rw [pow_zero] at hk
    exact absurd hk hne1
  · simpa using hk
  · exfalso
    apply hcyc
    rw [isCyclic_iff_exists_zpowers_eq_top]
    exact ⟨g, (Subgroup.card_eq_iff_eq_top (Subgroup.zpowers g)).mp (by rw [hk, hcard])⟩

/-- A group of order `p ^ 2` is isomorphic either to the cyclic group of that order or to
`C_p × C_p`. -/
private theorem classify {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G]
    [IsMulCommutative G] (hcard : Nat.card G = p ^ 2) :
    Nonempty (G ≃* Multiplicative (ZMod (p ^ 2))) ∨
      Nonempty (G ≃* (Multiplicative (ZMod p) × Multiplicative (ZMod p))) := by
  classical
  have hp2 : 2 ≤ p := hp.out.two_le
  have hppos : 0 < p := by omega
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  by_cases hcyc : IsCyclic G
  · exact Or.inl ⟨hcard ▸ (zmodCyclicMulEquiv hcyc).symm⟩
  · have : Nontrivial G := by
      rw [← Finite.one_lt_card_iff_nontrivial, hcard]
      have h : 2 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp2 2
      have : (4 : ℕ) ≤ p ^ 2 := by simpa using h
      omega
    obtain ⟨a, ha⟩ : ∃ a : G, a ≠ 1 := exists_ne 1
    set A : Subgroup G := Subgroup.zpowers a with hA
    have hAcard : Nat.card A = p := card_zpowers_of_prim hcard hcyc ha
    have hAnorm : A.Normal := Subgroup.normal_of_isMulCommutative A
    have hQ : Nat.card (G ⧸ A) = p := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup A
      rw [hcard, hAcard, pow_two] at h1
      exact (Nat.mul_right_cancel hppos h1).symm
    have : IsCyclic (G ⧸ A) := isCyclic_of_card_dvd_prime (p := p) (by rw [hQ])
    obtain ⟨b, hb⟩ : ∃ b : G ⧸ A, Subgroup.zpowers b = ⊤ :=
      isCyclic_iff_exists_zpowers_eq_top.mp inferInstance
    obtain ⟨c, hc⟩ := QuotientGroup.mk'_surjective A b
    have hcA : c ∉ A := by
      intro hmem
      have hb1 : b = 1 := by
        rw [← hc]
        exact (QuotientGroup.eq_one_iff c).mpr hmem
      have hbot : (⊤ : Subgroup (G ⧸ A)) = ⊥ := by
        rw [← hb, hb1, Subgroup.zpowers_one_eq_bot]
      have hc1 : Nat.card (G ⧸ A) = 1 := by
        have h2 : Nat.card (⊤ : Subgroup (G ⧸ A)) = Nat.card (⊥ : Subgroup (G ⧸ A)) := by
          rw [hbot]
        rwa [Subgroup.card_top, Subgroup.card_bot] at h2
      omega
    set B : Subgroup G := Subgroup.zpowers c with hB
    have hcne : c ≠ 1 := fun h => hcA (h ▸ A.one_mem)
    have hBcard : Nat.card B = p := card_zpowers_of_prim hcard hcyc hcne
    -- the multiplication map `A × B → G` is surjective
    have hsurj : Function.Surjective (fun x : A × B => (x.1 : G) * (x.2 : G)) := by
      rintro g
      have hmem : QuotientGroup.mk' A g ∈ Subgroup.zpowers b := hb ▸ Subgroup.mem_top _
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
      have h2 : QuotientGroup.mk' A (c ^ k) = QuotientGroup.mk' A g := by
        rw [map_zpow, hc]
        exact hk
      have h3 : QuotientGroup.mk' A (c ^ k * g⁻¹) = 1 := by
        have hmul := congrArg (· * ((QuotientGroup.mk' A g))⁻¹) h2
        rw [map_mul, map_inv, hmul, mul_inv_cancel]
      have h3' : ((c ^ k * g⁻¹ : G) : G ⧸ A) = 1 := by
        rw [← QuotientGroup.mk'_apply]
        exact h3
      have h4 : c ^ k * g⁻¹ ∈ A := (QuotientGroup.eq_one_iff (c ^ k * g⁻¹)).mp h3'
      have h5 : g * (c ^ k)⁻¹ ∈ A := by
        have hinv := Subgroup.inv_mem A h4
        rwa [mul_inv_rev, inv_inv] at hinv
      refine ⟨(⟨g * (c ^ k)⁻¹, h5⟩, ⟨c ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩), ?_⟩
      show g * (c ^ k)⁻¹ * c ^ k = g
      group
    have hcardAB : Nat.card (A × B) = Nat.card G := by
      rw [Nat.card_prod, hAcard, hBcard, hcard, pow_two]
    have hbij : Function.Bijective (fun x : A × B => (x.1 : G) * (x.2 : G)) :=
      (Nat.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcardAB⟩
    have eAB : A × B ≃* G :=
      MulEquiv.ofBijective
        ({ toFun := fun x : A × B => (x.1 : G) * (x.2 : G)
           map_one' := by simp
           map_mul' := by
             intro x y
             simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
             ac_rfl } : A × B →* G)
        hbij
    have eA : A ≃* Multiplicative (ZMod p) :=
      hAcard ▸ (zmodCyclicMulEquiv (isCyclic_zpowers a)).symm
    have eB : B ≃* Multiplicative (ZMod p) :=
      hBcard ▸ (zmodCyclicMulEquiv (isCyclic_zpowers c)).symm
    exact Or.inr ⟨eAB.symm.trans (eA.prodCongr eB)⟩

end P2Aux

/-- No group count equals `p ^ 2`: there are at most two isomorphism classes of groups of order
`p ^ 2` (the cyclic one and `C_p × C_p`), and `p ^ 2 >= 4`. PROVED, no sorry. -/
theorem not_hasGnu_prime_sq (p : ℕ) (hp : p.Prime) : ¬ HasGnu (p ^ 2) (p ^ 2) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  rintro ⟨G, inst, hcard, hinj, _hsurj⟩
  let : ∀ i, Group (G i) := inst
  -- every group of order `p ^ 2` is one of exactly two models
  have key : ∀ i : Fin (p ^ 2),
      Nonempty (G i ≃* Multiplicative (ZMod (p ^ 2))) ∨
        Nonempty (G i ≃* (Multiplicative (ZMod p) × Multiplicative (ZMod p))) := by
    intro i
    have : IsMulCommutative (G i) :=
      IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) (hcard i)
    exact P2Aux.classify (p := p) (hcard i)
  let f : Fin (p ^ 2) → Bool := fun i =>
    if Nonempty (G i ≃* Multiplicative (ZMod (p ^ 2))) then true else false
  have hf : ∀ i, f i = true ↔ Nonempty (G i ≃* Multiplicative (ZMod (p ^ 2))) := by
    intro i
    by_cases h : Nonempty (G i ≃* Multiplicative (ZMod (p ^ 2)))
    · simp [f, h]
    · simp [f, h]
  have hnf : ∀ i, f i = false →
      Nonempty (G i ≃* (Multiplicative (ZMod p) × Multiplicative (ZMod p))) := by
    intro i hi
    have hni : ¬ Nonempty (G i ≃* Multiplicative (ZMod (p ^ 2))) := by
      intro h1
      have h2 : f i = true := (hf i).mpr h1
      rw [hi] at h2
      exact Bool.false_eq_true.mp h2
    rcases key i with h1 | h1
    · exact absurd h1 hni
    · exact h1
  have hcard_bool : Fintype.card Bool < Fintype.card (Fin (p ^ 2)) := by
    rw [Fintype.card_bool, Fintype.card_fin]
    have h2 : 2 ≤ p := hp.two_le
    have h : 2 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left h2 2
    have h4 : (4 : ℕ) ≤ p ^ 2 := by simpa using h
    omega
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_bool
  refine hne (hinj i j ?_)
  rcases hbi : f i with _ | _
  · have hbj : f j = false := by rw [← heq, hbi]
    exact ⟨(hnf i hbi).some.trans (hnf j hbj).some.symm⟩
  · have hbj : f j = true := by rw [← heq, hbi]
    exact ⟨((hf i).mp hbi).some.trans (((hf j).mp hbj).some).symm⟩

/-- Splitting the target into the all-cyclic case and the three arithmetic cases of a non-cyclic
group of order `n`. -/
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_46444.main := by
  intro h1 h2 h3 h4 n hn
  by_cases hall : ∀ (H : Type) [Group H], Nat.card H = n → IsCyclic H
  · exact h1 n hn hall
  · push Not at hall
    obtain ⟨H, hH, hc, hnc⟩ := hall
    have hnc' : ∃ (H : Type) (_ : Group H), Nat.card H = n ∧ ¬ IsCyclic H := ⟨H, hH, hc, hnc⟩
    by_cases hsf : Squarefree n
    · exact h2 n hn hsf hnc'
    · rcases shape_non_squarefree n hn hsf with ⟨p, hp, rfl⟩ | ⟨p, k, hp, hk, rfl⟩ | h
      · exact not_hasGnu_prime_sq p hp
      · exact h3 _ hn ⟨p, k, hp, by omega, rfl⟩ hnc'
      · exact h4 _ hn h hnc'

end OMA.R_mo_46444_R2
