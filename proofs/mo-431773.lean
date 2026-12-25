import OMAStatements.S_mo_431773

namespace OMA.P_mo_431773

open OMA.S_mo_431773

-- 1. Hensel lifting lemmas

private lemma int_isCoprime_of_not_dvd {p : ℕ} (hp : Nat.Prime p) {a : ℤ} (h : ¬((p : ℤ) ∣ a)) :
    IsCoprime a (p : ℤ) := by
  have hcop : Nat.Coprime a.natAbs p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hd
    exact h (Int.natCast_dvd.mpr hd)
  exact Int.isCoprime_iff_nat_coprime.mpr hcop

private lemma hensel_two (c : ℤ) (hc : (8 : ℤ) ∣ c - 1) :
    ∀ k : ℕ, ∃ w : ℤ, (2 : ℤ) ^ k ∣ w ^ 2 - c := by
  have hstrong : ∀ k : ℕ, 3 ≤ k → ∃ w : ℤ, ¬((2 : ℤ) ∣ w) ∧ (2 : ℤ) ^ k ∣ w ^ 2 - c := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      refine ⟨1, by omega, ?_⟩
      rcases hc with ⟨t, ht⟩
      refine ⟨-t, by linarith⟩
    | succ k hk ih =>
      rcases ih with ⟨w, hwodd, ⟨t, ht⟩⟩
      refine ⟨w + 2 ^ (k - 1) * t, ?_, ?_⟩
      · intro hdiv
        have h2 : (2 : ℤ) ∣ 2 ^ (k - 1) * t :=
          dvd_mul_of_dvd_left (dvd_pow_self (2 : ℤ) (by omega)) t
        exact hwodd ((dvd_add_left h2).mp hdiv)
      · have hw1 : ∃ r : ℤ, w + 1 = 2 * r := by
          rcases Int.even_or_odd w with ⟨r, hr⟩ | ⟨r, hr⟩
          · exact absurd ⟨r, by omega⟩ hwodd
          · exact ⟨r + 1, by omega⟩
        rcases hw1 with ⟨r, hr⟩
        have hpow1 : (2 : ℤ) ^ k = 2 * 2 ^ (k - 1) := by
          cases k with
          | zero => omega
          | succ m => simp [pow_succ, mul_comm]
        have hpow2 : (2 : ℤ) ^ (k + 1) ∣ (2 : ℤ) ^ (2 * (k - 1)) := by
          apply pow_dvd_pow
          omega
        rcases hpow2 with ⟨q, hq⟩
        refine ⟨r * t + q * t ^ 2, ?_⟩
        have hsq : (w + 2 ^ (k - 1) * t) ^ 2 - c =
            (w ^ 2 - c) + 2 * 2 ^ (k - 1) * w * t + (2 ^ (k - 1)) ^ 2 * t ^ 2 := by ring
        rw [hsq, ht, ← hpow1]
        have hsq2 : ((2 : ℤ) ^ (k - 1)) ^ 2 = (2 : ℤ) ^ (2 * (k - 1)) := by
          rw [← pow_mul, mul_comm]
        rw [hsq2, hq]
        have h2 : (2 : ℤ) ^ (k + 1) = (2 : ℤ) ^ k * 2 := by rw [pow_succ]
        linear_combination (2 : ℤ) ^ k * t * hr - r * t * h2
  intro k
  by_cases hk : 3 ≤ k
  · rcases hstrong k hk with ⟨w, _, hw⟩
    exact ⟨w, hw⟩
  · rcases hstrong 3 (le_refl 3) with ⟨w, _, hw⟩
    exact ⟨w, dvd_trans (pow_dvd_pow 2 (by omega)) hw⟩

private lemma hensel_odd_sq {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (c x0 : ℤ)
    (hx0 : ¬((p : ℤ) ∣ x0)) (h0 : (p : ℤ) ∣ x0 ^ 2 - c) :
    ∀ k : ℕ, ∃ x : ℤ, (p : ℤ) ^ k ∣ x ^ 2 - c := by
  have hstrong : ∀ k : ℕ, 1 ≤ k → ∃ x : ℤ, ¬((p : ℤ) ∣ x) ∧ (p : ℤ) ^ k ∣ x ^ 2 - c := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨x0, hx0, by simpa using h0⟩
    | succ k hk ih =>
      rcases ih with ⟨x, hx, ⟨t, ht⟩⟩
      have hcop : IsCoprime (2 * x) (p : ℤ) := by
        apply int_isCoprime_of_not_dvd hp
        intro hdiv
        rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdiv with h2 | hx'
        · have : p ∣ 2 := Int.natCast_dvd_natCast.mp h2
          have := Nat.le_of_dvd (by omega) this
          have := hp.two_le
          omega
        · exact hx hx'
      rcases hcop with ⟨a, b, hab⟩
      let s : ℤ := -a * t
      refine ⟨x + (p : ℤ) ^ k * s, ?_, ?_⟩
      · intro hdiv
        have hpk : (p : ℤ) ∣ (p : ℤ) ^ k * s :=
          dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) (by omega)) s
        exact hx ((dvd_add_left hpk).mp hdiv)
      · have h2k : (p : ℤ) ^ (k + 1) ∣ (p : ℤ) ^ (2 * k) := pow_dvd_pow _ (by omega)
        rcases h2k with ⟨q, hq⟩
        refine ⟨b * t + q * s ^ 2, ?_⟩
        have hsq : (x + (p : ℤ) ^ k * s) ^ 2 - c =
            (x ^ 2 - c) + (p : ℤ) ^ k * (2 * x * s) + ((p : ℤ) ^ k) ^ 2 * s ^ 2 := by ring
        rw [hsq, ht]
        have hsq2 : ((p : ℤ) ^ k) ^ 2 = (p : ℤ) ^ (2 * k) := by rw [← pow_mul, mul_comm]
        rw [hsq2, hq]
        have hlin : (p : ℤ) ^ k * t + (p : ℤ) ^ k * (2 * x * s) = (p : ℤ) ^ (k + 1) * (b * t) := by
          dsimp only [s]
          rw [pow_succ]
          linear_combination -(p : ℤ) ^ k * t * hab
        linarith
  intro k
  by_cases hk : 1 ≤ k
  · rcases hstrong k hk with ⟨x, _, hx⟩
    exact ⟨x, hx⟩
  · exact ⟨x0, by simp [show k = 0 by omega]⟩

private lemma hensel_quartic {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (A B u0 : ℤ)
    (hA : ¬((p : ℤ) ∣ A)) (hu0 : ¬((p : ℤ) ∣ u0)) (h0 : (p : ℤ) ∣ A * u0 ^ 4 + B) :
    ∀ k : ℕ, ∃ u : ℤ, ¬((p : ℤ) ∣ u) ∧ (p : ℤ) ^ k ∣ A * u ^ 4 + B := by
  have hstrong : ∀ k : ℕ, 1 ≤ k → ∃ u : ℤ, ¬((p : ℤ) ∣ u) ∧ (p : ℤ) ^ k ∣ A * u ^ 4 + B := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨u0, hu0, by simpa using h0⟩
    | succ k hk ih =>
      rcases ih with ⟨u, hu, ⟨t, ht⟩⟩
      have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hcop : IsCoprime (4 * A * u ^ 3) (p : ℤ) := by
        apply int_isCoprime_of_not_dvd hp
        intro hdiv
        rcases hpz.dvd_or_dvd hdiv with h4A | hu3
        · rcases hpz.dvd_or_dvd h4A with h4 | hA'
          · have h4' : p ∣ 2 ^ 2 := by simpa using Int.natCast_dvd_natCast.mp h4
            have h2' : p ∣ 2 := hp.dvd_of_dvd_pow h4'
            have hle := Nat.le_of_dvd (by omega) h2'
            have h2 := hp.two_le
            omega
          · exact hA hA'
        · exact hu (hpz.dvd_of_dvd_pow hu3)
      rcases hcop with ⟨a, b, hab⟩
      let s : ℤ := -a * t
      refine ⟨u + (p : ℤ) ^ k * s, ?_, ?_⟩
      · intro hdiv
        have hpk : (p : ℤ) ∣ (p : ℤ) ^ k * s :=
          dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) (by omega)) s
        exact hu ((dvd_add_left hpk).mp hdiv)
      · have h2k : (p : ℤ) ^ (k + 1) ∣ (p : ℤ) ^ (2 * k) := pow_dvd_pow _ (by omega)
        rcases h2k with ⟨q, hq⟩
        let rem : ℤ := 6 * A * u ^ 2 * s ^ 2 + 4 * A * u * (p : ℤ) ^ k * s ^ 3 +
          A * ((p : ℤ) ^ k) ^ 2 * s ^ 4
        refine ⟨b * t + q * rem, ?_⟩
        have hexp : A * (u + (p : ℤ) ^ k * s) ^ 4 + B =
            (A * u ^ 4 + B) + (p : ℤ) ^ k * (4 * A * u ^ 3 * s) + ((p : ℤ) ^ k) ^ 2 * rem := by
          dsimp only [rem]; ring
        rw [hexp, ht]
        have hsq2 : ((p : ℤ) ^ k) ^ 2 = (p : ℤ) ^ (2 * k) := by rw [← pow_mul, mul_comm]
        rw [hsq2, hq]
        have hlin : (p : ℤ) ^ k * t + (p : ℤ) ^ k * (4 * A * u ^ 3 * s) =
            (p : ℤ) ^ (k + 1) * (b * t) := by
          dsimp only [s]
          rw [pow_succ]
          linear_combination -(p : ℤ) ^ k * t * hab
        linarith
  intro k
  by_cases hk : 1 ≤ k
  · exact hstrong k hk
  · exact ⟨u0, hu0, by simp [show k = 0 by omega]⟩

-- 2. Pigeonhole lemma for u^4 + t^2 over ZMod p (p odd prime, t ≠ 0)

private lemma exists_not_nonzero_sq_quartic {p : ℕ} [Fact (Nat.Prime p)] (hp2 : p ≠ 2)
    (t : ZMod p) (ht : t ≠ 0) :
    ∃ u : ZMod p, u ^ 4 + t ^ 2 = 0 ∨ ¬ IsSquare (u ^ 4 + t ^ 2) := by
  by_contra hall
  push Not at hall
  let P : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 4 + t ^ 2)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by omega) hdvd
    have := (Fact.out : Nat.Prime p).two_le
    omega
  -- Lower bound: |P| ≥ 2 * p
  have hP_ge : 2 * p ≤ P.card := by
    have hfib : P.card = ∑ u : ZMod p, (P.filter (fun xy => xy.1 = u)).card :=
      Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ _ => Finset.mem_univ _)
    rw [hfib]
    calc 2 * p = ∑ _u : ZMod p, 2 := by simp [mul_comm]
      _ ≤ ∑ u : ZMod p, (P.filter (fun xy => xy.1 = u)).card := by
        apply Finset.sum_le_sum
        intro u _
        rcases (hall u).2 with ⟨y, hy⟩
        have hy_ne : y ≠ 0 := by
          intro hy0
          rw [hy0, mul_zero] at hy
          exact (hall u).1 hy
        have hyn : y ≠ -y := by
          intro h
          have : 2 * y = 0 := by linear_combination h
          rcases mul_eq_zero.mp this with h2 | hy0
          · exact h2ne h2
          · exact hy_ne hy0
        have hsub : ({(u, y), (u, -y)} : Finset (ZMod p × ZMod p)) ⊆
            P.filter (fun xy => xy.1 = u) := by
          intro xy hxy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxy
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hxy with rfl | rfl
          · exact ⟨by rw [sq, ← hy], rfl⟩
          · exact ⟨by rw [neg_sq, sq, ← hy], rfl⟩
        calc 2 = ({(u, y), (u, -y)} : Finset (ZMod p × ZMod p)).card := by
              rw [Finset.card_pair]
              intro h; exact hyn (Prod.mk.inj h).2
          _ ≤ (P.filter (fun xy => xy.1 = u)).card := Finset.card_le_card hsub
  -- Upper bound: |P| ≤ 2 * (p - 1)
  have hP_le : P.card ≤ 2 * (p - 1) := by
    let S0 : Finset (ZMod p) := Finset.univ.filter (fun s : ZMod p => s ≠ 0)
    have hmap : ∀ xy ∈ P, xy.2 + xy.1 ^ 2 ∈ S0 := by
      intro xy hxy
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hs0
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      have hprod : (xy.2 - xy.1 ^ 2) * (xy.2 + xy.1 ^ 2) = t ^ 2 := by
        linear_combination hxy
      rw [hs0, mul_zero] at hprod
      exact ht (mul_self_eq_zero.mp (by rw [← sq]; exact hprod.symm))
    have hfib := Finset.card_eq_sum_card_fiberwise (f := fun xy : ZMod p × ZMod p => xy.2 + xy.1 ^ 2) hmap
    rw [hfib]
    have hS0 : S0.card = p - 1 := by
      have : S0 = Finset.univ.erase 0 := by ext s; simp [S0]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
    calc ∑ s ∈ S0, (P.filter (fun xy => xy.2 + xy.1 ^ 2 = s)).card
        ≤ ∑ _s ∈ S0, 2 := by
          apply Finset.sum_le_sum
          intro s hs
          simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          let F := P.filter (fun xy => xy.2 + xy.1 ^ 2 = s)
          by_cases hF : F.Nonempty
          · rcases hF with ⟨⟨u0, y0⟩, h0⟩
            have hsub : F ⊆ {(u0, y0), (-u0, y0)} := by
              intro ⟨u, y⟩ hxy
              simp only [F, P, Finset.mem_filter, Finset.mem_univ, true_and] at h0 hxy
              have hdiff0 : (y0 - u0 ^ 2) * s = t ^ 2 := by
                rw [← h0.2]; linear_combination h0.1
              have hdiff : (y - u ^ 2) * s = t ^ 2 := by
                rw [← hxy.2]; linear_combination hxy.1
              have hyu : y - u ^ 2 = y0 - u0 ^ 2 := mul_right_cancel₀ hs (hdiff.trans hdiff0.symm)
              have hy2 : 2 * y = 2 * y0 := by linear_combination hxy.2 - h0.2 + hyu
              have hy_eq : y = y0 := mul_left_cancel₀ h2ne hy2
              have hu2 : 2 * u ^ 2 = 2 * u0 ^ 2 := by linear_combination hxy.2 - h0.2 - hyu
              have husq : u ^ 2 = u0 ^ 2 := mul_left_cancel₀ h2ne hu2
              have hu_eq : u = u0 ∨ u = -u0 := sq_eq_sq_iff_eq_or_eq_neg.mp husq
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rcases hu_eq with rfl | rfl
              · left; exact Prod.ext rfl hy_eq
              · right; exact Prod.ext rfl hy_eq
            exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
          · change F.card ≤ 2
            rw [Finset.not_nonempty_iff_eq_empty.mp hF]; simp
      _ = 2 * (p - 1) := by simp [hS0, mul_comm]
  have hp1 : 1 ≤ p := (Fact.out : Nat.Prime p).one_le
  omega

-- 3. Infinitely many primes ≡ 1 (mod 8)

private lemma exists_prime_gt_and_mod_eight (M : ℕ) :
    ∃ p : ℕ, Nat.Prime p ∧ M < p ∧ p % 8 = 1 := by
  let m : ℕ := 2 * M.factorial
  have hm_ge : 2 ≤ m := by
    have : 1 ≤ M.factorial := Nat.factorial_pos M
    omega
  let n : ℕ := m ^ 4 + 1
  have hn_gt : 1 < n := by
    have : 1 ≤ m ^ 4 := Nat.one_le_pow 4 m (by omega)
    omega
  let p : ℕ := n.minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  have hpdvd : p ∣ n := Nat.minFac_dvd n
  have hp_gt : M < p := by
    by_contra hle
    push Not at hle
    have hpfac : p ∣ M.factorial := Nat.dvd_factorial hp.pos hle
    have hpm : p ∣ m := dvd_mul_of_dvd_right hpfac 2
    have hpm4 : p ∣ m ^ 4 := dvd_pow hpm (by omega)
    have hp1 : p ∣ 1 := (Nat.dvd_add_right hpm4).mp hpdvd
    exact hp.not_dvd_one hp1
  have hp2 : p ≠ 2 := by
    intro h2
    have h2m : 2 ∣ m := dvd_mul_right 2 M.factorial
    have h2m4 : 2 ∣ m ^ 4 := dvd_pow h2m (by omega)
    have h21 : 2 ∣ 1 := (Nat.dvd_add_right h2m4).mp (h2 ▸ hpdvd)
    omega
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hmod : p % 8 = 1 := by
    let x : ZMod p := (m : ZMod p)
    have hx4 : x ^ 4 = -1 := by
      have h0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hpdvd
      have : x ^ 4 + 1 = 0 := by simpa [n, x] using h0
      exact eq_neg_of_add_eq_zero_left this
    have hx_ne : x ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega)] at hx4
      have : (1 : ZMod p) = 0 := by linear_combination hx4
      exact one_ne_zero this
    let u : (ZMod p)ˣ := Units.mk0 x hx_ne
    have hu4 : u ^ 4 ≠ 1 := by
      intro h1
      have hv : (u ^ 4 : ZMod p) = 1 := congrArg Units.val h1
      have : (-1 : ZMod p) = 1 := by simpa [u, hx4] using hv
      have h20 : (2 : ZMod p) = 0 := by linear_combination -this
      have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
      have := Nat.le_of_dvd (by omega) this
      have := hp.two_le
      omega
    have hu8 : u ^ 8 = 1 := by
      apply Units.ext
      change x ^ 8 = 1
      calc x ^ 8 = (x ^ 4) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [hx4]
        _ = 1 := by ring
    have hord : orderOf u = 8 := by
      have hdvd : orderOf u ∣ 8 := orderOf_dvd_of_pow_eq_one hu8
      have hndvd : ¬(orderOf u ∣ 4) := fun h => hu4 (orderOf_dvd_iff_pow_eq_one.mp h)
      have hle := Nat.le_of_dvd (by omega) hdvd
      interval_cases h : orderOf u <;> simp_all
    have h8dvd : 8 ∣ p - 1 := by
      rw [← hord, ← ZMod.card_units p]
      exact orderOf_dvd_card
    rcases h8dvd with ⟨q, hq⟩
    have hp1 : 1 ≤ p := hp.one_le
    omega
  exact ⟨p, hp, hp_gt, hmod⟩

private lemma exists_finset_primes_mod_eight (K : ℕ) :
    ∃ P : Finset ℕ, P.card = K ∧ ∀ p ∈ P, Nat.Prime p ∧ p % 8 = 1 := by
  induction K with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ K ih =>
    rcases ih with ⟨P, hcard, hP⟩
    let M : ℕ := P.sup id
    rcases exists_prime_gt_and_mod_eight M with ⟨q, hq, hqM, hq8⟩
    have hq_not : q ∉ P := by
      intro hmem
      have : q ≤ M := Finset.le_sup (f := id) hmem
      omega
    refine ⟨insert q P, by rw [Finset.card_insert_of_notMem hq_not, hcard], ?_⟩
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact ⟨hq, hq8⟩
    · exact hP p hp'

-- 4. Finite Ramsey theorem for 2-colorings

private lemma ramsey_two_color {α : Type*} [DecidableEq α]
    (c : α → α → Bool) (hsym : ∀ x y, c x y = c y x) :
    ∀ s a b : ℕ, a + b = s → ∀ V : Finset α, 2 ^ s ≤ V.card →
      ∃ A ⊆ V,
        (a ≤ A.card ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c x y = true) ∨
        (b ≤ A.card ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c x y = false) := by
  intro s
  induction s with
  | zero =>
    intro a b hab V _
    have ha : a = 0 := by omega
    exact ⟨∅, Finset.empty_subset V, Or.inl ⟨by simp [ha], by simp⟩⟩
  | succ s ih =>
    intro a b hab V hV
    by_cases ha : a = 0
    · exact ⟨∅, Finset.empty_subset V, Or.inl ⟨by simp [ha], by simp⟩⟩
    · by_cases hb : b = 0
      · exact ⟨∅, Finset.empty_subset V, Or.inr ⟨by simp [hb], by simp⟩⟩
      · have hVpos : 0 < V.card := lt_of_lt_of_le (Nat.one_le_pow _ _ (by omega)) hV
        rcases Finset.card_pos.mp hVpos with ⟨v, hv⟩
        let V' := V.erase v
        let VT := V'.filter (fun u => c v u = true)
        let VF := V'.filter (fun u => c v u = false)
        have hpart : VT.card + VF.card = V'.card := by
          have h1 : VT ∪ VF = V' := by
            ext u
            simp only [VT, VF, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro h; cases hc : c v u <;> simp [h]
          have h2 : Disjoint VT VF := by
            rw [Finset.disjoint_left]
            intro u h1 h2
            simp only [VT, VF, Finset.mem_filter] at h1 h2
            rw [h1.2] at h2; exact Bool.noConfusion h2.2
          rw [← Finset.card_union_of_disjoint h2, h1]
        have hV' : V'.card = V.card - 1 := Finset.card_erase_of_mem hv
        have hpow : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [pow_succ, mul_two]
        by_cases hT : 2 ^ s ≤ VT.card
        · rcases ih (a - 1) b (by omega) VT hT with ⟨A, hAVT, ⟨hAa, hAc⟩ | ⟨hAb, hAc⟩⟩
          · refine ⟨insert v A, ?_, Or.inl ⟨?_, ?_⟩⟩
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxA
              · exact hv
              · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (hAVT hxA))
            · have hvA : v ∉ A := fun h => (Finset.notMem_erase v V) (Finset.mem_of_mem_filter _ (hAVT h))
              rw [Finset.card_insert_of_notMem hvA]; omega
            · intro x hx y hy hxy
              rcases Finset.mem_insert.mp hx with rfl | hxA <;>
              rcases Finset.mem_insert.mp hy with rfl | hyA
              · exact absurd rfl hxy
              · exact (Finset.mem_filter.mp (hAVT hyA)).2
              · rw [hsym]; exact (Finset.mem_filter.mp (hAVT hxA)).2
              · exact hAc x hxA y hyA hxy
          · exact ⟨A, fun x hx => Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (hAVT hx)),
              Or.inr ⟨hAb, hAc⟩⟩
        · have hF : 2 ^ s ≤ VF.card := by omega
          rcases ih a (b - 1) (by omega) VF hF with ⟨A, hAVF, ⟨hAa, hAc⟩ | ⟨hAb, hAc⟩⟩
          · exact ⟨A, fun x hx => Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (hAVF hx)),
              Or.inl ⟨hAa, hAc⟩⟩
          · refine ⟨insert v A, ?_, Or.inr ⟨?_, ?_⟩⟩
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxA
              · exact hv
              · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (hAVF hxA))
            · have hvA : v ∉ A := fun h => (Finset.notMem_erase v V) (Finset.mem_of_mem_filter _ (hAVF h))
              rw [Finset.card_insert_of_notMem hvA]; omega
            · intro x hx y hy hxy
              rcases Finset.mem_insert.mp hx with rfl | hxA <;>
              rcases Finset.mem_insert.mp hy with rfl | hyA
              · exact absurd rfl hxy
              · exact (Finset.mem_filter.mp (hAVF hyA)).2
              · rw [hsym]; exact (Finset.mem_filter.mp (hAVF hxA)).2
              · exact hAc x hxA y hyA hxy

-- 5. Helper lemmas on squarefree products of primes

private lemma prod_primes_squarefree (Q : Finset ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q) :
    Squarefree (∏ q ∈ Q, q) := by
  induction Q using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_prime : Nat.Prime a := hQ a (Finset.mem_insert_self a s)
    have hs_prime : ∀ q ∈ s, Nat.Prime q := fun q hq => hQ q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime a (∏ q ∈ s, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (ha_prime.coprime_iff_not_dvd).mpr (fun hd =>
        ha ((Nat.prime_dvd_prime_iff_eq ha_prime (hs_prime q hq)).mp hd ▸ hq))
    exact (Nat.squarefree_mul hcop).mpr ⟨ha_prime.squarefree, ih hs_prime⟩

private lemma prime_dvd_prod_iff (Q : Finset ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q)
    {p : ℕ} (hp : Nat.Prime p) :
    p ∣ (∏ q ∈ Q, q) ↔ p ∈ Q := by
  constructor
  · intro hd
    rcases (Prime.dvd_finsetProd_iff hp.prime _).mp hd with ⟨q, hq, hpq⟩
    rwa [(Nat.prime_dvd_prime_iff_eq hp (hQ q hq)).mp hpq]
  · intro hpQ
    exact Finset.dvd_prod_of_mem _ hpQ

private lemma prod_primes_mod_eight (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q % 8 = 1) :
    (∏ q ∈ Q, q) % 8 = 1 := by
  induction Q using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.mul_mod, hQ a (Finset.mem_insert_self a s),
      ih (fun q hq => hQ q (Finset.mem_insert_of_mem hq))]

private lemma prod_primes_pos (Q : Finset ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q) :
    0 < ∏ q ∈ Q, q :=
  Finset.prod_pos (fun q hq => (hQ q hq).pos)

private lemma card_even_subsets (Q : Finset ℕ) (hQ : Q.Nonempty) :
    (Q.powerset.filter (fun I => Even I.card)).card = 2 ^ (Q.card - 1) := by
  rcases hQ with ⟨a, ha⟩
  let Q' := Q.erase a
  let f : Finset ℕ → Finset ℕ := fun J => if Even J.card then J else insert a J
  have hbij : (Q.powerset.filter (fun I => Even I.card)) = Q'.powerset.image f := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hIQ, hIeven⟩
      refine ⟨I.erase a, ?_, ?_⟩
      · intro x hx
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, hIQ (Finset.mem_of_mem_erase hx)⟩
      · dsimp only [f]
        by_cases haI : a ∈ I
        · have hcard : (I.erase a).card + 1 = I.card := Finset.card_erase_add_one haI
          have hodd : ¬ Even (I.erase a).card := by
            rcases hIeven with ⟨r, hr⟩
            rintro ⟨s, hs⟩
            omega
          rw [if_neg hodd, Finset.insert_erase haI]
        · rw [Finset.erase_eq_of_notMem haI, if_pos hIeven]
    · rintro ⟨J, hJQ', rfl⟩
      have haJ : a ∉ J := fun h => (Finset.notMem_erase a Q) (hJQ' h)
      dsimp only [f]
      split_ifs with hJe
      · exact ⟨fun x hx => Finset.mem_of_mem_erase (hJQ' hx), hJe⟩
      · refine ⟨fun x hx => ?_, ?_⟩
        · rcases Finset.mem_insert.mp hx with rfl | hxJ
          · exact ha
          · exact Finset.mem_of_mem_erase (hJQ' hxJ)
        · rw [Finset.card_insert_of_notMem haJ]
          rcases Nat.even_or_odd J.card with h | ⟨r, hr⟩
          · exact absurd h hJe
          · exact ⟨r + 1, by omega⟩
  rw [hbij, Finset.card_image_of_injOn]
  · rw [Finset.card_powerset, Finset.card_erase_of_mem ha]
  · intro J1 hJ1 J2 hJ2 hfeq
    have ha1 : a ∉ J1 := fun h => (Finset.notMem_erase a Q) (Finset.mem_powerset.mp hJ1 h)
    have ha2 : a ∉ J2 := fun h => (Finset.notMem_erase a Q) (Finset.mem_powerset.mp hJ2 h)
    have her : ∀ J, a ∉ J → (f J).erase a = J := by
      intro J haJ
      dsimp only [f]
      split_ifs
      · exact Finset.erase_eq_of_notMem haJ
      · exact Finset.erase_insert haJ
    rw [← her J1 ha1, ← her J2 ha2, hfeq]

-- 6. Main theorem

private def legBool (p q : ℕ) : Bool :=
  if h : Nat.Prime p then
    have : Fact (Nat.Prime p) := ⟨h⟩
    decide (legendreSym p (q : ℤ) = 1)
  else false

private lemma selmer_for_even_divisor (Q I : Finset ℕ) (hIQ : I ⊆ Q)
    (hQ : ∀ q ∈ Q, Nat.Prime q ∧ q % 8 = 1)
    (hQeven : Even Q.card) (hIeven : Even I.card)
    (sgn : Bool)
    (hmono : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → legBool p q = sgn) :
    IsInTwoIsogenySelmer (∏ q ∈ Q, q) (∏ q ∈ I, (q : ℤ)) := by
  let d : ℕ := ∏ q ∈ Q, q
  let b : ℤ := ∏ q ∈ I, (q : ℤ)
  have hb_pos : 0 < b := Finset.prod_pos (fun q hq => Int.natCast_pos.mpr (hQ q (hIQ hq)).1.pos)
  refine ⟨hb_pos, ?_⟩
  intro p hp k
  by_cases hp2 : p = 2
  · subst hp2
    have hb8 : (8 : ℤ) ∣ b - 1 := by
      have hnat : (∏ q ∈ I, q) % 8 = 1 :=
        prod_primes_mod_eight I (fun q hq => (hQ q (hIQ hq)).2)
      have hb_eq : b = ((∏ q ∈ I, q : ℕ) : ℤ) := by simp [b]
      rw [hb_eq]
      omega
    rcases hensel_two b hb8 k with ⟨w, hw⟩
    refine ⟨1, 0, w, by omega, ?_⟩
    have : b * w ^ 2 - b ^ 2 * 1 ^ 4 - 4 * (d : ℤ) ^ 2 * 0 ^ 4 = b * (w ^ 2 - b) := by ring
    rw [this]
    exact dvd_mul_of_dvd_right hw b
  · have : Fact (Nat.Prime p) := ⟨hp⟩
    -- Helper: Legendre symbol of a product of even many primes in Q \ {p} is 1
    have hleg_prod : ∀ J : Finset ℕ, J ⊆ Q → p ∈ Q → p ∉ J → Even J.card →
        legendreSym p (∏ q ∈ J, (q : ℤ)) = 1 := by
      intro J hJQ hpQ hpJ hJeven
      have hmap : legendreSym p (∏ q ∈ J, (q : ℤ)) = ∏ q ∈ J, legendreSym p (q : ℤ) :=
        map_prod (legendreSym.hom p) (fun q : ℕ => (q : ℤ)) J
      rw [hmap]
      have hconst : ∀ q ∈ J, legendreSym p (q : ℤ) = if sgn then 1 else -1 := by
        intro q hq
        have hne : p ≠ q := fun h => hpJ (h ▸ hq)
        have hm := hmono p hpQ q (hJQ hq) hne
        simp only [legBool, dif_pos hp] at hm
        have hndvd : ¬((p : ℤ) ∣ (q : ℤ)) := by
          intro hd
          have := (Nat.prime_dvd_prime_iff_eq hp (hQ q (hJQ hq)).1).mp (Int.natCast_dvd_natCast.mp hd)
          exact hne this
        have hne0 : ((q : ℤ) : ZMod p) ≠ 0 :=
          fun h => hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
        rcases legendreSym.eq_one_or_neg_one p hne0 with h1 | h1 <;>
        · rw [h1] at hm ⊢
          cases sgn <;> simp at hm ⊢
      rw [Finset.prod_congr rfl hconst, Finset.prod_const]
      cases sgn
      · simp [hJeven.neg_one_pow]
      · simp
    by_cases hpQ : p ∈ Q
    · by_cases hpI : p ∈ I
      · -- Case p ∈ I (so p ∣ b and p ∣ d)
        let I' := I.erase p
        let Q' := Q.erase p
        let b1 : ℤ := ∏ q ∈ I', (q : ℤ)
        let d1 : ℤ := ∏ q ∈ Q', (q : ℤ)
        have hb_eq : b = (p : ℤ) * b1 := by
          dsimp only [b, b1, I']
          rw [← Finset.mul_prod_erase I (fun q => (q : ℤ)) hpI]
        have hd_eq : (d : ℤ) = (p : ℤ) * d1 := by
          dsimp only [d, d1, Q']
          rw [Nat.cast_prod, ← Finset.mul_prod_erase Q (fun q => (q : ℤ)) hpQ]
        have hpb1 : ¬((p : ℤ) ∣ b1) := by
          intro hd
          have : p ∣ ∏ q ∈ I', q := by
            apply Int.natCast_dvd_natCast.mp
            simpa [b1] using hd
          have := (prime_dvd_prod_iff I' (fun q hq => (hQ q (hIQ (Finset.mem_of_mem_erase hq))).1) hp).mp this
          exact Finset.notMem_erase p I this
        have hpd1 : ¬((p : ℤ) ∣ d1) := by
          intro hd
          have : p ∣ ∏ q ∈ Q', q := by
            apply Int.natCast_dvd_natCast.mp
            simpa [d1] using hd
          have := (prime_dvd_prod_iff Q' (fun q hq => (hQ q (Finset.mem_of_mem_erase hq)).1) hp).mp this
          exact Finset.notMem_erase p Q this
        -- d1 / b1 = ∏_{q ∈ Q \ I} q has even cardinality, so (d1 / b1) is a square mod p
        let J := Q \ I
        have hJeven : Even J.card := by
          have : J.card + I.card = Q.card := Finset.card_sdiff_add_card_eq_card hIQ
          rcases hQeven with ⟨r, hr⟩
          rcases hIeven with ⟨s, hs⟩
          exact ⟨r - s, by omega⟩
        have hlegJ : legendreSym p (∏ q ∈ J, (q : ℤ)) = 1 :=
          hleg_prod J Finset.sdiff_subset hpQ (fun h => (Finset.mem_sdiff.mp h).2 hpI) hJeven
        have hJne0 : ((∏ q ∈ J, (q : ℤ) : ℤ) : ZMod p) ≠ 0 := by
          intro h; rw [(legendreSym.eq_zero_iff p _).mpr h] at hlegJ; omega
        have hsqJ : IsSquare ((∏ q ∈ J, (q : ℤ) : ℤ) : ZMod p) :=
          (legendreSym.eq_one_iff p hJne0).mp hlegJ
        rcases hsqJ with ⟨s, hs⟩
        -- Since p ≡ 1 (mod 8), -1 is a square in ZMod p
        have hp4 : p % 4 ≠ 3 := by have := (hQ p hpQ).2; omega
        rcases (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr hp4 with ⟨i, hi⟩
        let u0z : ZMod p := (1 + i) * s
        have hu0z_eq : (b1 : ZMod p) ^ 2 * u0z ^ 4 + 4 * (d1 : ZMod p) ^ 2 = 0 := by
          have hd1_eq : d1 = b1 * ∏ q ∈ J, (q : ℤ) := by
            dsimp only [d1, b1]
            have hunion : I' ∪ J = Q' := by
              ext x
              simp only [I', J, Q', Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff]
              constructor
              · rintro (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩)
                · exact ⟨hx1, hIQ hx2⟩
                · exact ⟨fun h => hx2 (h ▸ hpI), hx1⟩
              · rintro ⟨hx1, hx2⟩
                by_cases hxI : x ∈ I
                · exact Or.inl ⟨hx1, hxI⟩
                · exact Or.inr ⟨hx2, hxI⟩
            have hdisj : Disjoint I' J := by
              rw [Finset.disjoint_left]
              intro x h1 h2
              exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_of_mem_erase h1)
            rw [← hunion, Finset.prod_union hdisj]
          have hd1_mod : (d1 : ZMod p) = (b1 : ZMod p) * (s * s) := by
            rw [hd1_eq, Int.cast_mul, hs]
          have hi2 : i ^ 2 = -1 := by rw [sq, ← hi]
          have hi4 : (1 + i) ^ 4 = -4 := by
            calc (1 + i) ^ 4 = (1 + 2 * i + i ^ 2) ^ 2 := by ring
              _ = (1 + 2 * i + (-1)) ^ 2 := by rw [hi2]
              _ = 4 * i ^ 2 := by ring
              _ = 4 * (-1) := by rw [hi2]
              _ = -4 := by ring
          rw [hd1_mod]
          dsimp only [u0z]
          rw [mul_pow, hi4]
          ring
        let u0 : ℤ := u0z.val
        have hu0_cast : (u0 : ZMod p) = u0z := by simp [u0]
        have h0 : (p : ℤ) ∣ b1 ^ 2 * u0 ^ 4 + 4 * d1 ^ 2 := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast [hu0_cast]
          exact hu0z_eq
        have hu0_ndvd : ¬((p : ℤ) ∣ u0) := by
          intro hd
          have hu00 : (u0 : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
          have h4d : (4 * (d1 : ZMod p) ^ 2) = 0 := by
            rw [← hu0z_eq, ← hu0_cast, hu00, zero_pow (by omega), mul_zero, zero_add]
          have h4ne : (4 : ZMod p) ≠ 0 := by
            intro h
            have h4' : p ∣ 2 ^ 2 := by simpa using (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h)
            have hle := Nat.le_of_dvd (by omega) (hp.dvd_of_dvd_pow h4')
            have := hp.two_le
            omega
          have hd10 : (d1 : ZMod p) = 0 :=
            mul_self_eq_zero.mp (by rw [← sq]; exact (mul_eq_zero.mp h4d).resolve_left h4ne)
          exact hpd1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hd10)
        have hA_ndvd : ¬((p : ℤ) ∣ b1 ^ 2) := fun hd =>
          hpb1 ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hd)
        rcases hensel_quartic hp hp2 (b1 ^ 2) (4 * d1 ^ 2) u0 hA_ndvd hu0_ndvd h0 k with ⟨u, hu, hdiv⟩
        refine ⟨u, 1, 0, fun h => hu h.1, ?_⟩
        have heq : b * 0 ^ 2 - b ^ 2 * u ^ 4 - 4 * (d : ℤ) ^ 2 * 1 ^ 4 =
            -(p : ℤ) ^ 2 * (b1 ^ 2 * u ^ 4 + 4 * d1 ^ 2) := by
          rw [hb_eq, hd_eq]; ring
        rw [heq]
        exact dvd_mul_of_dvd_right hdiv _
      · -- Case p ∈ Q, p ∉ I (so p ∣ d and p ∤ b)
        have hpb : ¬((p : ℤ) ∣ b) := by
          intro hd
          have : p ∣ ∏ q ∈ I, q := by
            apply Int.natCast_dvd_natCast.mp
            simpa [b] using hd
          exact hpI ((prime_dvd_prod_iff I (fun q hq => (hQ q (hIQ hq)).1) hp).mp this)
        have hlegb : legendreSym p b = 1 := hleg_prod I hIQ hpQ hpI hIeven
        have hsqb : IsSquare (b : ZMod p) :=
          (legendreSym.eq_one_iff p (fun h => hpb ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h))).mp hlegb
        rcases hsqb with ⟨w0z, hw0z⟩
        let w0 : ℤ := w0z.val
        have hw0_cast : (w0 : ZMod p) = w0z := by simp [w0]
        have h0 : (p : ℤ) ∣ w0 ^ 2 - b := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast [hw0_cast]
          rw [hw0z, sq, sub_self]
        have hw0_ndvd : ¬((p : ℤ) ∣ w0) := by
          intro hd
          have : (w0 : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
          rw [hw0_cast] at this
          rw [this, mul_zero] at hw0z
          exact hpb ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hw0z)
        rcases hensel_odd_sq hp hp2 b w0 hw0_ndvd h0 k with ⟨w, hw⟩
        refine ⟨1, 0, w, fun h => hp.not_dvd_one (Int.natCast_dvd_natCast.mp h.1), ?_⟩
        have : b * w ^ 2 - b ^ 2 * 1 ^ 4 - 4 * (d : ℤ) ^ 2 * 0 ^ 4 = b * (w ^ 2 - b) := by ring
        rw [this]
        exact dvd_mul_of_dvd_right hw b
    · -- Case p ∉ Q (so p ∤ d and p ∤ b)
      have hpd : ¬((p : ℤ) ∣ (d : ℤ)) := by
        intro hd
        have : p ∣ ∏ q ∈ Q, q := Int.natCast_dvd_natCast.mp hd
        exact hpQ ((prime_dvd_prod_iff Q (fun q hq => (hQ q hq).1) hp).mp this)
      have hpb : ¬((p : ℤ) ∣ b) := by
        intro hd
        have : p ∣ ∏ q ∈ I, q := by
          apply Int.natCast_dvd_natCast.mp
          simpa [b] using hd
        exact hpQ (hIQ ((prime_dvd_prod_iff I (fun q hq => (hQ q (hIQ hq)).1) hp).mp this))
      by_cases hsqb : IsSquare (b : ZMod p)
      · rcases hsqb with ⟨w0z, hw0z⟩
        let w0 : ℤ := w0z.val
        have hw0_cast : (w0 : ZMod p) = w0z := by simp [w0]
        have h0 : (p : ℤ) ∣ w0 ^ 2 - b := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast [hw0_cast]
          rw [hw0z, sq, sub_self]
        have hw0_ndvd : ¬((p : ℤ) ∣ w0) := by
          intro hd
          have : (w0 : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
          rw [hw0_cast] at this
          rw [this, mul_zero] at hw0z
          exact hpb ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hw0z)
        rcases hensel_odd_sq hp hp2 b w0 hw0_ndvd h0 k with ⟨w, hw⟩
        refine ⟨1, 0, w, fun h => hp.not_dvd_one (Int.natCast_dvd_natCast.mp h.1), ?_⟩
        have : b * w ^ 2 - b ^ 2 * 1 ^ 4 - 4 * (d : ℤ) ^ 2 * 0 ^ 4 = b * (w ^ 2 - b) := by ring
        rw [this]
        exact dvd_mul_of_dvd_right hw b
      · -- b is not a square mod p; use pigeonhole lemma on u^4 + (2d/b)^2
        have hb_ne : (b : ZMod p) ≠ 0 := fun h => hpb ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
        have hd_ne : ((d : ℤ) : ZMod p) ≠ 0 := fun h => hpd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
        have h2_ne : (2 : ZMod p) ≠ 0 := by
          intro h
          have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
          have := Nat.le_of_dvd (by omega) this
          have := hp.two_le
          omega
        let t : ZMod p := 2 * ((d : ℤ) : ZMod p) * (b : ZMod p)⁻¹
        have ht_ne : t ≠ 0 := mul_ne_zero (mul_ne_zero h2_ne hd_ne) (inv_ne_zero hb_ne)
        rcases exists_not_nonzero_sq_quartic hp2 t ht_ne with ⟨u0z, hzero | hnsq⟩
        · -- u0z^4 + t^2 = 0, lift with w = 0, v = 1
          let u0 : ℤ := u0z.val
          have hu0_cast : (u0 : ZMod p) = u0z := by simp [u0]
          have h0 : (p : ℤ) ∣ b ^ 2 * u0 ^ 4 + 4 * (d : ℤ) ^ 2 := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast [hu0_cast]
            have : (b : ZMod p) ^ 2 * u0z ^ 4 + 4 * (d : ZMod p) ^ 2 =
                (b : ZMod p) ^ 2 * (u0z ^ 4 + t ^ 2) := by
              dsimp only [t]
              have hd_cast : ((d : ℤ) : ZMod p) = (d : ZMod p) := by simp
              rw [hd_cast]
              field_simp [hb_ne]
              ring
            rw [this, hzero, mul_zero]
          have hu0_ndvd : ¬((p : ℤ) ∣ u0) := by
            intro hd
            have hu00 : (u0 : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
            rw [hu0_cast] at hu00
            rw [hu00, zero_pow (by omega), zero_add] at hzero
            exact ht_ne (mul_self_eq_zero.mp (by rwa [← sq]))
          have hA_ndvd : ¬((p : ℤ) ∣ b ^ 2) := fun hd =>
            hpb ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hd)
          rcases hensel_quartic hp hp2 (b ^ 2) (4 * (d : ℤ) ^ 2) u0 hA_ndvd hu0_ndvd h0 k with
            ⟨u, hu, hdiv⟩
          refine ⟨u, 1, 0, fun h => hu h.1, ?_⟩
          have : b * 0 ^ 2 - b ^ 2 * u ^ 4 - 4 * (d : ℤ) ^ 2 * 1 ^ 4 =
              -(b ^ 2 * u ^ 4 + 4 * (d : ℤ) ^ 2) := by ring
          rw [this]
          exact dvd_neg.mpr hdiv
        · -- u0z^4 + t^2 is a non-square (hence nonzero), so b * (u0z^4 + t^2) is a nonzero square!
          let val : ZMod p := u0z ^ 4 + t ^ 2
          have hval_ne : val ≠ 0 := fun h => hnsq (by change IsSquare val; rw [h]; exact ⟨0, by ring⟩)
          have hleg_b : legendreSym p b = -1 := by
            rcases legendreSym.eq_one_or_neg_one p hb_ne with h1 | h1
            · exact absurd ((legendreSym.eq_one_iff p hb_ne).mp h1) hsqb
            · exact h1
          have hleg_val : legendreSym p (val.val : ℤ) = -1 := by
            have hcast : ((val.val : ℤ) : ZMod p) = val := by simp
            have hne0 : ((val.val : ℤ) : ZMod p) ≠ 0 := by rwa [hcast]
            rcases legendreSym.eq_one_or_neg_one p hne0 with h1 | h1
            · have hsq : IsSquare ((val.val : ℤ) : ZMod p) := (legendreSym.eq_one_iff p hne0).mp h1
              rw [hcast] at hsq
              exact absurd hsq hnsq
            · exact h1
          have hleg_prod1 : legendreSym p (b * (val.val : ℤ)) = 1 := by
            rw [legendreSym.mul, hleg_b, hleg_val]; norm_num
          have hsq_prod : IsSquare ((b : ZMod p) * val) := by
            have hne_prod : ((b * (val.val : ℤ) : ℤ) : ZMod p) ≠ 0 := by
              push_cast; simp [hb_ne, hval_ne]
            have h := (legendreSym.eq_one_iff p hne_prod).mp hleg_prod1
            simpa using h
          rcases hsq_prod with ⟨w0z, hw0z⟩
          let u0 : ℤ := u0z.val
          let w0 : ℤ := w0z.val
          have hu0_cast : (u0 : ZMod p) = u0z := by simp [u0]
          have hw0_cast : (w0 : ZMod p) = w0z := by simp [w0]
          have h0 : (p : ℤ) ∣ (b * w0) ^ 2 - b * (b ^ 2 * u0 ^ 4 + 4 * (d : ℤ) ^ 2) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast [hu0_cast, hw0_cast]
            have h1 : (b : ZMod p) ^ 2 * u0z ^ 4 + 4 * (d : ZMod p) ^ 2 =
                (b : ZMod p) ^ 2 * val := by
              dsimp only [val, t]
              have hd_cast : ((d : ℤ) : ZMod p) = (d : ZMod p) := by simp
              rw [hd_cast]
              field_simp [hb_ne]
              ring
            rw [h1]
            have h2 : (w0z * w0z : ZMod p) = (b : ZMod p) * val := hw0z.symm
            linear_combination (b : ZMod p) ^ 2 * h2
          have hbw0_ndvd : ¬((p : ℤ) ∣ b * w0) := by
            intro hd
            rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h1 | h2
            · exact hpb h1
            · have : w0z = 0 := by
                rw [← hw0_cast]
                exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h2
              rw [this, mul_zero] at hw0z
              exact mul_ne_zero hb_ne hval_ne hw0z
          rcases hensel_odd_sq hp hp2 (b * (b ^ 2 * u0 ^ 4 + 4 * (d : ℤ) ^ 2)) (b * w0) hbw0_ndvd h0 k with
            ⟨x, hx⟩
          -- x^2 ≡ b * (b^2 u0^4 + 4 d^2) (mod p^k); since p ∤ b, pick w with b * w ≡ x (mod p^k)
          have hcop : IsCoprime b ((p : ℤ) ^ k) :=
            (int_isCoprime_of_not_dvd hp hpb).pow_right
          have hcop_symm := hcop.symm
          obtain ⟨a, c, hac⟩ := hcop
          let w : ℤ := a * x
          refine ⟨u0, 1, w, fun h => by
            have : (p : ℤ) ∣ 1 := h.2
            have := Int.natCast_dvd_natCast.mp this
            exact hp.not_dvd_one this, ?_⟩
          have hbw : (p : ℤ) ^ k ∣ b * w - x := by
            refine ⟨-c * x, ?_⟩
            dsimp only [w]
            linear_combination x * hac
          have hbw2 : (p : ℤ) ^ k ∣ (b * w) ^ 2 - x ^ 2 := by
            have : (b * w) ^ 2 - x ^ 2 = (b * w - x) * (b * w + x) := by ring
            rw [this]
            exact dvd_mul_of_dvd_left hbw _
          have hcomb : (p : ℤ) ^ k ∣ b * (b * w ^ 2 - b ^ 2 * u0 ^ 4 - 4 * (d : ℤ) ^ 2 * 1 ^ 4) := by
            have : b * (b * w ^ 2 - b ^ 2 * u0 ^ 4 - 4 * (d : ℤ) ^ 2 * 1 ^ 4) =
                ((b * w) ^ 2 - x ^ 2) + (x ^ 2 - b * (b ^ 2 * u0 ^ 4 + 4 * (d : ℤ) ^ 2)) := by ring
            rw [this]
            exact dvd_add hbw2 hx
          exact IsCoprime.dvd_of_dvd_mul_left hcop_symm hcomb

private lemma main_proof :
    ∀ N : ℕ, ∃ d : ℕ, Squarefree d ∧ 0 < d ∧
      ∃ S : Finset ℤ,
        2 ^ N ≤ S.card ∧
        (∀ b ∈ S, IsInTwoIsogenySelmer d b) ∧
        (∀ a ∈ S, ∀ b ∈ S, a ≠ b → DistinctModSquares a b) ∧
        (∀ a ∈ S, ∀ b ∈ S, ∃ c ∈ S, ∃ g : ℤ, g ≠ 0 ∧ a * b = c * g ^ 2) := by
  intro N
  by_cases hN : N = 0
  · subst hN
    refine ⟨1, squarefree_one, Nat.one_pos, {1}, by simp, ?_, ?_, ?_⟩
    · intro b hb
      rw [Finset.mem_singleton.mp hb]
      exact ⟨by omega, fun p hp k => ⟨1, 0, 1, fun h => hp.not_dvd_one (Int.natCast_dvd_natCast.mp h.1), by simp⟩⟩
    · intro a ha b hb hne
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hne
      exact absurd rfl hne
    · intro a ha b hb
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
      exact ⟨1, Finset.mem_singleton_self 1, 1, by omega, by ring⟩
  · -- N ≥ 1: get 2^(4N) primes ≡ 1 (mod 8), apply Ramsey to get 2N monochromatic primes
    rcases exists_finset_primes_mod_eight (2 ^ (4 * N)) with ⟨P, hPcard, hP⟩
    let c : ℕ → ℕ → Bool := fun p q =>
      if p ∈ P ∧ q ∈ P then legBool p q else false
    have hsym : ∀ p q, c p q = c q p := by
      intro p q
      by_cases hp : p ∈ P <;> by_cases hq : q ∈ P
      · by_cases hpq : p = q
        · subst hpq; rfl
        · have : Fact (Nat.Prime p) := ⟨(hP p hp).1⟩
          have : Fact (Nat.Prime q) := ⟨(hP q hq).1⟩
          have hp2 : p ≠ 2 := by have := (hP p hp).2; omega
          have hq2 : q ≠ 2 := by have := (hP q hq).2; omega
          have hqr := legendreSym.quadratic_reciprocity hp2 hq2 hpq
          have hmul_eq : legendreSym q p = legendreSym p q := by
            have hne0 : ((q : ℤ) : ZMod p) ≠ 0 := by
              intro h
              have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
              exact hpq ((Nat.prime_dvd_prime_iff_eq (hP p hp).1 (hP q hq).1).mp (Int.natCast_dvd_natCast.mp hd))
            have heven : Even (p / 2 * (q / 2)) :=
              Even.mul_right ⟨p / 4, by have := (hP p hp).2; omega⟩ (q / 2)
            rw [heven.neg_one_pow] at hqr
            rcases legendreSym.eq_one_or_neg_one p hne0 with h1 | h1 <;>
            · rw [h1] at hqr ⊢
              omega
          dsimp only [c]
          rw [if_pos ⟨hp, hq⟩, if_pos ⟨hq, hp⟩]
          simp only [legBool, dif_pos (hP p hp).1, dif_pos (hP q hq).1, hmul_eq]
      · dsimp only [c]; rw [if_neg (by tauto), if_neg (by tauto)]
      · dsimp only [c]; rw [if_neg (by tauto), if_neg (by tauto)]
      · dsimp only [c]; rw [if_neg (by tauto), if_neg (by tauto)]
    rcases ramsey_two_color c hsym (4 * N) (2 * N) (2 * N) (by omega) P (by rw [hPcard]) with
      ⟨A, hAP, hA⟩
    have hmono_ex : ∃ (Q : Finset ℕ) (sgn : Bool), Q ⊆ P ∧ Q.card = 2 * N ∧
        ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → legBool p q = sgn := by
      rcases hA with ⟨hAcard, hAc⟩ | ⟨hAcard, hAc⟩
      · rcases Finset.exists_subset_card_eq hAcard with ⟨Q, hQA, hQcard⟩
        refine ⟨Q, true, Finset.Subset.trans hQA hAP, hQcard, fun p hp q hq hne => ?_⟩
        have h := hAc p (hQA hp) q (hQA hq) hne
        dsimp only [c] at h
        rwa [if_pos ⟨hAP (hQA hp), hAP (hQA hq)⟩] at h
      · rcases Finset.exists_subset_card_eq hAcard with ⟨Q, hQA, hQcard⟩
        refine ⟨Q, false, Finset.Subset.trans hQA hAP, hQcard, fun p hp q hq hne => ?_⟩
        have h := hAc p (hQA hp) q (hQA hq) hne
        dsimp only [c] at h
        rwa [if_pos ⟨hAP (hQA hp), hAP (hQA hq)⟩] at h
    rcases hmono_ex with ⟨Q, sgn, hQP, hQcard, hmono⟩
    have hQ : ∀ q ∈ Q, Nat.Prime q ∧ q % 8 = 1 := fun q hq => hP q (hQP hq)
    have hQprime : ∀ q ∈ Q, Nat.Prime q := fun q hq => (hQ q hq).1
    have hQeven : Even Q.card := ⟨N, by omega⟩
    let d : ℕ := ∏ q ∈ Q, q
    let evens : Finset (Finset ℕ) := Q.powerset.filter (fun I => Even I.card)
    let prodZ : Finset ℕ → ℤ := fun I => ∏ q ∈ I, (q : ℤ)
    let S : Finset ℤ := evens.image prodZ
    -- Injectivity of prodZ on subsets of Q
    have hinj : ∀ I ∈ Q.powerset, ∀ J ∈ Q.powerset, prodZ I = prodZ J → I = J := by
      intro I hI J hJ heq
      have hIQ := Finset.mem_powerset.mp hI
      have hJQ := Finset.mem_powerset.mp hJ
      ext q
      constructor
      · intro hqI
        have hqp : Nat.Prime q := hQprime q (hIQ hqI)
        have hdvdI : (q : ℤ) ∣ prodZ I := Finset.dvd_prod_of_mem _ hqI
        rw [heq] at hdvdI
        have hdvdJ : q ∣ ∏ r ∈ J, r := by
          apply Int.natCast_dvd_natCast.mp
          simpa [prodZ] using hdvdI
        exact (prime_dvd_prod_iff J (fun r hr => hQprime r (hJQ hr)) hqp).mp hdvdJ
      · intro hqJ
        have hqp : Nat.Prime q := hQprime q (hJQ hqJ)
        have hdvdJ : (q : ℤ) ∣ prodZ J := Finset.dvd_prod_of_mem _ hqJ
        rw [← heq] at hdvdJ
        have hdvdI : q ∣ ∏ r ∈ I, r := by
          apply Int.natCast_dvd_natCast.mp
          simpa [prodZ] using hdvdJ
        exact (prime_dvd_prod_iff I (fun r hr => hQprime r (hIQ hr)) hqp).mp hdvdI
    refine ⟨d, prod_primes_squarefree Q hQprime, prod_primes_pos Q hQprime, S, ?_, ?_, ?_, ?_⟩
    · -- 2^N ≤ S.card
      have hScard : S.card = evens.card := Finset.card_image_of_injOn (fun I hI J hJ =>
        hinj I (Finset.mem_of_mem_filter _ hI) J (Finset.mem_of_mem_filter _ hJ))
      have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
      rw [hScard, card_even_subsets Q hQne, hQcard]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    · -- ∀ b ∈ S, IsInTwoIsogenySelmer d b
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨I, hI, rfl⟩
      rcases Finset.mem_filter.mp hI with ⟨hIQ, hIeven⟩
      exact selmer_for_even_divisor Q I (Finset.mem_powerset.mp hIQ) hQ hQeven hIeven sgn hmono
    · -- DistinctModSquares
      intro a ha b hb hne
      rcases Finset.mem_image.mp ha with ⟨I, hI, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨J, hJ, rfl⟩
      have hIQ := Finset.mem_powerset.mp (Finset.mem_of_mem_filter _ hI)
      have hJQ := Finset.mem_powerset.mp (Finset.mem_of_mem_filter _ hJ)
      have hIJ : I ≠ J := fun h => hne (by rw [h])
      -- Pick a prime q in the symmetric difference I ∆ J
      have hsymm : ∃ q, (q ∈ I ∧ q ∉ J) ∨ (q ∈ J ∧ q ∉ I) := by
        by_contra h
        push Not at h
        apply hIJ
        ext q
        exact ⟨fun hq => (h q).1 hq, fun hq => (h q).2 hq⟩
      rintro ⟨m, hm⟩
      have hdiv_sq : ∀ (A B : Finset ℕ), A ⊆ Q → B ⊆ Q →
          (∃ q ∈ A, q ∉ B) → ¬(prodZ A * prodZ B = m ^ 2) := by
        intro A B hAQ hBQ ⟨q, hqA, hqB⟩ hsq
        have hqp : Nat.Prime q := hQprime q (hAQ hqA)
        have hqpz : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hqp
        have hq_div_m2 : (q : ℤ) ∣ m ^ 2 := by
          rw [← hsq]
          exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hqA) _
        have hq_div_m : (q : ℤ) ∣ m := hqpz.dvd_of_dvd_pow hq_div_m2
        rcases hq_div_m with ⟨m', rfl⟩
        have hA_eq : prodZ A = (q : ℤ) * prodZ (A.erase q) := by
          dsimp only [prodZ]
          rw [← Finset.mul_prod_erase A (fun r => (r : ℤ)) hqA]
        rw [hA_eq] at hsq
        have hq_ne0 : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hqp.ne_zero
        have hcancel : prodZ (A.erase q) * prodZ B = (q : ℤ) * m' ^ 2 := by
          apply mul_left_cancel₀ hq_ne0
          linarith
        have hq_div_prod : (q : ℤ) ∣ prodZ (A.erase q) * prodZ B := ⟨m' ^ 2, hcancel⟩
        rcases hqpz.dvd_or_dvd hq_div_prod with h1 | h2
        · have : q ∣ ∏ r ∈ A.erase q, r := Int.natCast_dvd_natCast.mp (by simpa [prodZ] using h1)
          have := (prime_dvd_prod_iff (A.erase q) (fun r hr => hQprime r (hAQ (Finset.mem_of_mem_erase hr))) hqp).mp this
          exact Finset.notMem_erase q A this
        · have : q ∣ ∏ r ∈ B, r := Int.natCast_dvd_natCast.mp (by simpa [prodZ] using h2)
          exact hqB ((prime_dvd_prod_iff B (fun r hr => hQprime r (hBQ hr)) hqp).mp this)
      rcases hsymm with ⟨q, ⟨hqI, hqJ⟩ | ⟨hqJ, hqI⟩⟩
      · exact hdiv_sq I J hIQ hJQ ⟨q, hqI, hqJ⟩ hm
      · exact hdiv_sq J I hJQ hIQ ⟨q, hqJ, hqI⟩ (by rw [mul_comm]; exact hm)
    · -- Closure under multiplication mod squares
      intro a ha b hb
      rcases Finset.mem_image.mp ha with ⟨I, hI, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨J, hJ, rfl⟩
      rcases Finset.mem_filter.mp hI with ⟨hIQ, hIeven⟩
      rcases Finset.mem_filter.mp hJ with ⟨hJQ, hJeven⟩
      let K : Finset ℕ := (I \ J) ∪ (J \ I)
      let G : Finset ℕ := I ∩ J
      have hK_mem : K ∈ evens := by
        rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases Finset.mem_union.mp hx with h | h
          · exact Finset.mem_powerset.mp hIQ (Finset.mem_sdiff.mp h).1
          · exact Finset.mem_powerset.mp hJQ (Finset.mem_sdiff.mp h).1
        · have hdisj : Disjoint (I \ J) (J \ I) := by
            rw [Finset.disjoint_left]
            intro x h1 h2
            exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
          have h1 : (I \ J).card + (I ∩ J).card = I.card := Finset.card_sdiff_add_card_inter I J
          have h2 : (J \ I).card + (J ∩ I).card = J.card := Finset.card_sdiff_add_card_inter J I
          have h3 : (I ∩ J).card = (J ∩ I).card := by rw [Finset.inter_comm]
          rw [Finset.card_union_of_disjoint hdisj]
          rcases hIeven with ⟨r, hr⟩
          rcases hJeven with ⟨s, hs⟩
          exact ⟨r + s - (I ∩ J).card, by omega⟩
      refine ⟨prodZ K, Finset.mem_image_of_mem prodZ hK_mem, prodZ G, ?_, ?_⟩
      · exact ne_of_gt (Finset.prod_pos (fun q hq =>
          Int.natCast_pos.mpr (hQprime q (Finset.mem_powerset.mp hIQ (Finset.mem_inter.mp hq).1)).pos))
      · have hI_split : prodZ I = prodZ (I \ J) * prodZ G := by
          dsimp only [prodZ, G]
          rw [← Finset.prod_union (Finset.disjoint_sdiff_inter I J), Finset.sdiff_union_inter]
        have hJ_split : prodZ J = prodZ (J \ I) * prodZ G := by
          dsimp only [prodZ, G]
          rw [Finset.inter_comm, ← Finset.prod_union (Finset.disjoint_sdiff_inter J I), Finset.sdiff_union_inter]
        have hK_split : prodZ K = prodZ (I \ J) * prodZ (J \ I) := by
          dsimp only [prodZ, K]
          apply Finset.prod_union
          rw [Finset.disjoint_left]
          intro x h1 h2
          exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
        rw [hI_split, hJ_split, hK_split]
        ring

end OMA.P_mo_431773

theorem OMA.solution : type_of% @OMA.S_mo_431773.main :=
  OMA.P_mo_431773.main_proof
