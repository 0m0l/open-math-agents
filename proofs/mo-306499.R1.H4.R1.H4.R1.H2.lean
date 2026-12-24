-- Credit: @GusEllerm
import OMAReductions.R_mo_306499_R1_H4_R1_H4_R1

open Finset

private lemma not_perf_pow_ge_two {a : ℕ} (ha : ∀ b j : ℕ, b ^ j = a → j = 1) : 2 ≤ a := by
  by_contra h
  interval_cases a
  · exact absurd (ha 0 2 (by norm_num)) (by omega)
  · exact absurd (ha 1 2 (by norm_num)) (by omega)

private lemma not_perf_pow_two : ∀ b j : ℕ, b ^ j = 2 → j = 1 := by
  intro b j h
  rcases eq_or_ne j 0 with rfl | hj0
  · simp at h
  rcases eq_or_ne j 1 with rfl | hj1
  · rfl
  have hj2 : 2 ≤ j := by omega
  have hb2 : 2 ≤ b := by
    by_contra hb
    interval_cases b
    · rw [zero_pow hj0] at h; omega
    · simp at h
  have h4 : 4 ≤ b ^ j := calc
    4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj2
    _ ≤ b ^ j := Nat.pow_le_pow_left hb2 j
  omega

private lemma prod_divisors_sq {N : ℕ} (hN : 0 < N) :
    (∏ d ∈ N.divisors, d) ^ 2 = N ^ N.divisors.card := by
  have hbij : ∏ d ∈ N.divisors, d = ∏ d ∈ N.divisors, (N / d) := by
    refine Finset.prod_bij (fun d _ => N / d) ?_ ?_ ?_ ?_
    · intro d hd
      rw [Nat.mem_divisors] at hd ⊢
      exact ⟨Nat.div_dvd_of_dvd hd.1, hd.2⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      rw [Nat.mem_divisors] at hd₁ hd₂
      have h1 : d₁ * (N / d₁) = N := Nat.mul_div_cancel' hd₁.1
      have h2 : d₂ * (N / d₂) = N := Nat.mul_div_cancel' hd₂.1
      have hpos : 0 < N / d₁ := Nat.div_pos (Nat.le_of_dvd hN hd₁.1) (Nat.pos_of_dvd_of_pos hd₁.1 hN)
      rw [heq] at h1
      exact Nat.eq_of_mul_eq_mul_right (heq ▸ hpos) (h1.trans h2.symm)
    · intro d hd
      rw [Nat.mem_divisors] at hd
      refine ⟨N / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd.1, hd.2⟩, ?_⟩
      exact Nat.div_div_self hd.1 hd.2
    · intro d hd
      exact (Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hN.ne').symm
  calc
    (∏ d ∈ N.divisors, d) ^ 2 = (∏ d ∈ N.divisors, d) * (∏ d ∈ N.divisors, (N / d)) := by
      rw [sq, ← hbij]
    _ = ∏ d ∈ N.divisors, (d * (N / d)) := by rw [← Finset.prod_mul_distrib]
    _ = ∏ d ∈ N.divisors, N := Finset.prod_congr rfl (fun d hd => Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd))
    _ = N ^ N.divisors.card := by simp

private lemma nat_eq_pow_of_dvd_factorization {a k : ℕ} (ha : a ≠ 0) (_hk : 0 < k)
    (hdvd : ∀ p : ℕ, k ∣ a.factorization p) :
    ∃ b : ℕ, b ^ k = a := by
  let b := ∏ p ∈ a.primeFactors, p ^ (a.factorization p / k)
  refine ⟨b, ?_⟩
  have h1 : b ^ k = ∏ p ∈ a.primeFactors, p ^ a.factorization p := by
    dsimp only [b]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    rw [← pow_mul, Nat.div_mul_cancel (hdvd p)]
  rw [h1]
  exact Nat.prod_factorization_pow_eq_self ha

private lemma even_card_divisors_of_not_square {N : ℕ} (_hN : 0 < N) (hnsq : ∀ c : ℕ, c ^ 2 ≠ N) :
    Even N.divisors.card := by
  let lo := N.divisors.filter (fun d => d < N / d)
  let hi := N.divisors.filter (fun d => N / d < d)
  have hdisj : Disjoint lo hi := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    simp only [lo, hi, Finset.mem_filter] at h1 h2
    omega
  have hunion : N.divisors = lo ∪ hi := by
    ext d
    simp only [lo, hi, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hd
      have hdiv := Nat.dvd_of_mem_divisors hd
      rcases lt_trichotomy d (N / d) with h | heq | h
      · exact Or.inl ⟨hd, h⟩
      · exfalso
        apply hnsq d
        calc d ^ 2 = d * d := sq d
          _ = d * (N / d) := by rw [← heq]
          _ = N := Nat.mul_div_cancel' hdiv
      · exact Or.inr ⟨hd, h⟩
    · rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
  have hcard : lo.card = hi.card := by
    refine Finset.card_bij (fun d _ => N / d) ?_ ?_ ?_
    · intro d hd
      simp only [lo, hi, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      refine ⟨⟨Nat.div_dvd_of_dvd hd.1.1, hd.1.2⟩, ?_⟩
      rw [Nat.div_div_self hd.1.1 hd.1.2]
      exact hd.2
    · intro d₁ hd₁ d₂ hd₂ heq
      simp only [lo, Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
      have h1 := Nat.div_div_self hd₁.1.1 hd₁.1.2
      have h2 := Nat.div_div_self hd₂.1.1 hd₂.1.2
      rw [← h1, ← h2, heq]
    · intro d hd
      simp only [lo, hi, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      refine ⟨N / d, ⟨⟨Nat.div_dvd_of_dvd hd.1.1, hd.1.2⟩, ?_⟩, Nat.div_div_self hd.1.1 hd.1.2⟩
      rw [Nat.div_div_self hd.1.1 hd.1.2]
      exact hd.2
  rw [hunion, Finset.card_union_of_disjoint hdisj, ← hcard]
  exact ⟨lo.card, by ring⟩

private lemma even_h_mul_divisors {a h : ℕ} (ha : ∀ b j : ℕ, b ^ j = a → j = 1) :
    Even (h * (a ^ h).divisors.card) := by
  have ha2 : 2 ≤ a := not_perf_pow_ge_two ha
  rcases Nat.even_or_odd h with hev | hodd
  · exact hev.mul_right _
  · apply Even.mul_left
    apply even_card_divisors_of_not_square (pow_pos (by omega) h)
    intro c hc
    have hdvd : ∀ p : ℕ, 2 ∣ a.factorization p := by
      intro p
      have hfac := congrArg (fun x => x.factorization p) hc
      simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hfac
      have h2 : 2 ∣ h * a.factorization p := ⟨c.factorization p, by linarith⟩
      have hcop : Nat.Coprime 2 h := by
        rw [Nat.coprime_two_left]
        exact hodd
      exact hcop.dvd_of_dvd_mul_left h2
    obtain ⟨b, hb⟩ := nat_eq_pow_of_dvd_factorization (by omega : a ≠ 0) (by omega : 0 < 2) hdvd
    exact absurd (ha b 2 hb) (by omega)

private lemma eq_of_pow_eq_not_perf_pow {a a' G E : ℕ}
    (ha : ∀ b j : ℕ, b ^ j = a → j = 1) (ha' : ∀ b j : ℕ, b ^ j = a' → j = 1)
    (hG : 1 ≤ G) (hE : 1 ≤ E) (heq : a ^ G = a' ^ E) :
    a = a' ∧ G = E := by
  have ha2 : 2 ≤ a := not_perf_pow_ge_two ha
  have ha'2 : 2 ≤ a' := not_perf_pow_ge_two ha'
  set d := Nat.gcd G E
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left E (by omega)
  set g₀ := G / d
  set e₀ := E / d
  have hG_eq : G = g₀ * d := (Nat.div_mul_cancel (Nat.gcd_dvd_left G E)).symm
  have hE_eq : E = e₀ * d := (Nat.div_mul_cancel (Nat.gcd_dvd_right G E)).symm
  have hcop : Nat.Coprime g₀ e₀ := Nat.coprime_div_gcd_div_gcd hd_pos
  have hbase : a ^ g₀ = a' ^ e₀ := by
    have hpow : (a ^ g₀) ^ d = (a' ^ e₀) ^ d := by
      rw [← pow_mul, ← pow_mul, ← hG_eq, ← hE_eq, heq]
    exact Nat.pow_left_injective hd_pos.ne' hpow
  have he₀_pos : 0 < e₀ := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right G E)) hd_pos
  have hg₀_pos : 0 < g₀ := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left G E)) hd_pos
  have he₀_eq : e₀ = 1 := by
    have hdvd : ∀ p : ℕ, e₀ ∣ a.factorization p := by
      intro p
      have hfac := congrArg (fun x => x.factorization p) hbase
      simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hfac
      exact hcop.symm.dvd_of_dvd_mul_left ⟨a'.factorization p, hfac⟩
    obtain ⟨b, hb⟩ := nat_eq_pow_of_dvd_factorization (by omega : a ≠ 0) he₀_pos hdvd
    exact ha b e₀ hb
  have hg₀_eq : g₀ = 1 := by
    have hdvd : ∀ p : ℕ, g₀ ∣ a'.factorization p := by
      intro p
      have hfac := congrArg (fun x => x.factorization p) hbase
      simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hfac
      exact hcop.dvd_of_dvd_mul_left ⟨a.factorization p, hfac.symm⟩
    obtain ⟨b, hb⟩ := nat_eq_pow_of_dvd_factorization (by omega : a' ≠ 0) hg₀_pos hdvd
    exact ha' b g₀ hb
  have hGE : G = E := by rw [hG_eq, hE_eq, hg₀_eq, he₀_eq]
  have haa' : a = a' := by
    rw [hg₀_eq, he₀_eq, pow_one, pow_one] at hbase
    exact hbase
  exact ⟨haa', hGE⟩

private lemma f_pow_self_pow (f : ℕ → ℕ)
    (hf : ∀ a g : ℕ, (∀ b k : ℕ, b ^ k = a → k = 1) →
      f (a ^ g) = ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x)
    {a h : ℕ} (ha : ∀ b j : ℕ, b ^ j = a → j = 1) :
    f (a ^ (a ^ h)) =
      a ^ (h * (a ^ h).divisors.card / 2 + ∑ e ∈ (a ^ h).properDivisors.filter (h < ·), e) := by
  have ha2 : 2 ≤ a := not_perf_pow_ge_two ha
  rw [hf a (a ^ h) ha]
  set g := a ^ h
  have hg_pos : 0 < g := pow_pos (by omega) h
  let D := g.divisors
  let F := g.properDivisors.filter (h < ·)
  have hunion : D ∪ g.properDivisors.image (fun e => a ^ e) = D ∪ F.image (fun e => a ^ e) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, F, Finset.mem_filter]
    constructor
    · rintro (hx | ⟨e, he, rfl⟩)
      · exact Or.inl hx
      · by_cases hlt : h < e
        · exact Or.inr ⟨e, ⟨he, hlt⟩, rfl⟩
        · left
          rw [Nat.mem_divisors]
          exact ⟨Nat.pow_dvd_pow a (by omega), hg_pos.ne'⟩
    · rintro (hx | ⟨e, ⟨he, _⟩, rfl⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨e, he, rfl⟩
  have hdisj : Disjoint D (F.image (fun e => a ^ e)) := by
    rw [Finset.disjoint_left]
    intro x hxD hxF
    simp only [Finset.mem_image, F, Finset.mem_filter] at hxF
    rcases hxF with ⟨e, ⟨_, hlt⟩, rfl⟩
    have hle : a ^ e ≤ g := Nat.le_of_dvd hg_pos (Nat.dvd_of_mem_divisors hxD)
    have hgt : g < a ^ e := Nat.pow_lt_pow_right (by omega : 1 < a) hlt
    omega
  rw [hunion, Finset.prod_union hdisj]
  have hprodD : ∏ d ∈ D, d = a ^ (h * D.card / 2) := by
    obtain ⟨m, hm⟩ := even_h_mul_divisors (a := a) (h := h) ha
    have hmD : h * D.card = 2 * m := by change h * (a ^ h).divisors.card = 2 * m; omega
    have hdiv2 : h * D.card / 2 = m := by omega
    rw [hdiv2]
    have hsq : (∏ d ∈ D, d) ^ 2 = (a ^ m) ^ 2 := by
      rw [prod_divisors_sq hg_pos, ← pow_mul, ← pow_mul, hmD, mul_comm 2 m]
    exact Nat.pow_left_injective (by omega : 2 ≠ 0) hsq
  have hprodF : ∏ x ∈ F.image (fun e => a ^ e), x = a ^ (∑ e ∈ F, e) := by
    rw [Finset.prod_image]
    · exact Finset.prod_pow_eq_pow_sum F (fun e => e) a
    · intro e₁ _ e₂ _ heq
      exact Nat.pow_right_injective (by omega : 2 ≤ a) heq
  rw [hprodD, hprodF, ← pow_add]

private lemma sum_divisors_mul_totient_lt {N : ℕ} (hN : 1 ≤ N) :
    (∑ d ∈ N.divisors, d) * (∏ p ∈ N.primeFactors, (p - 1)) ≤
      N * (∏ p ∈ N.primeFactors, p) ∧
    (2 ≤ N → (∑ d ∈ N.divisors, d) * (∏ p ∈ N.primeFactors, (p - 1)) <
      N * (∏ p ∈ N.primeFactors, p)) := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases hN1 : N = 1
    · subst hN1; simp
    have hN2 : 2 ≤ N := by omega
    set p := N.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    set k := N.factorization p
    have hk : 1 ≤ k := by
      have hmem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd N, by omega⟩
      have hne : N.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hmem
      omega
    set pk := p ^ k
    have hpk_dvd : pk ∣ N := Nat.ordProj_dvd N p
    set M := N / pk
    have hNM : pk * M = N := Nat.mul_div_cancel' hpk_dvd
    have hM_pos : 1 ≤ M := Nat.div_pos (Nat.le_of_dvd (by omega) hpk_dvd) (pow_pos hp.pos k)
    have hpk_ge2 : 2 ≤ pk := calc
      2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
    have hM_lt : M < N := Nat.div_lt_self (by omega) hpk_ge2
    have hcop : Nat.Coprime pk M := by
      refine Nat.Coprime.pow_left k ?_
      rw [hp.coprime_iff_not_dvd]
      intro hd
      have hfac := congrArg (fun x => x.factorization p) hNM
      rw [Nat.factorization_mul (pow_ne_zero k hp.ne_zero) (by omega : M ≠ 0),
        Finsupp.add_apply, Nat.factorization_pow_self hp] at hfac
      have hM_ge : 1 ≤ M.factorization p := by
        have hmem : p ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩
        have hne : M.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hmem
        omega
      omega
    have hpk_sum : (∑ d ∈ pk.divisors, d) * (p - 1) < pk * p := by
      rw [Nat.divisors_prime_pow hp]
      rw [Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk]
      have hgeom : ∀ m : ℕ, (∑ i ∈ Finset.range (m + 1), p ^ i) * (p - 1) + 1 = p ^ (m + 1) := by
        have hp1 : 1 ≤ p := hp.pos
        intro m
        induction m with
        | zero => simp; omega
        | succ k' ihk =>
          rw [Finset.sum_range_succ, add_mul, add_assoc, add_comm ((p ^ (k' + 1)) * (p - 1)) 1,
            ← add_assoc, ihk, pow_succ]
          zify [hp1]
          ring
      have hgeom_k := hgeom k
      have hpow : p ^ (k + 1) = pk * p := by rw [pow_succ]
      omega
    have hdiv_prod : ∑ d ∈ N.divisors, d = (∑ d ∈ pk.divisors, d) * (∑ d ∈ M.divisors, d) := by
      have hmul := ArithmeticFunction.isMultiplicative_sigma (k := 1) |>.map_mul_of_coprime hcop
      simp only [ArithmeticFunction.sigma_apply, pow_one] at hmul
      rwa [hNM] at hmul
    have hpf : N.primeFactors = insert p M.primeFactors := by
      rw [← hNM, Nat.primeFactors_mul (pow_ne_zero k hp.ne_zero) (by omega : M ≠ 0),
        Nat.primeFactors_pow _ (by omega : k ≠ 0), hp.primeFactors]
      simp
    have hp_nmem : p ∉ M.primeFactors := by
      intro hm
      have hd : p ∣ M := Nat.dvd_of_mem_primeFactors hm
      have hcop1 : Nat.Coprime p M := Nat.Coprime.coprime_dvd_left (dvd_pow_self p (by omega : k ≠ 0)) hcop
      exact hp.ne_one (Nat.dvd_one.mp (hcop1.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hd))
    have hM_le := (ih M hM_lt hM_pos).1
    have hM_sum_pos : 0 < ∑ d ∈ M.divisors, d := by
      have h1 : 1 ∈ M.divisors := Nat.mem_divisors.mpr ⟨one_dvd M, by omega⟩
      exact Finset.sum_pos (fun d hd => Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (by omega)) ⟨1, h1⟩
    have hprod_pos : 0 < ∏ q ∈ M.primeFactors, (q - 1) := by
      apply Finset.prod_pos
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have := hqp.two_le
      omega
    have hstrict : (∑ d ∈ N.divisors, d) * (∏ q ∈ N.primeFactors, (q - 1)) <
        N * (∏ q ∈ N.primeFactors, q) := by
      rw [hdiv_prod, hpf, Finset.prod_insert hp_nmem, Finset.prod_insert hp_nmem, ← hNM]
      calc
        ((∑ d ∈ pk.divisors, d) * (∑ d ∈ M.divisors, d)) * ((p - 1) * ∏ q ∈ M.primeFactors, (q - 1))
          = ((∑ d ∈ pk.divisors, d) * (p - 1)) *
            ((∑ d ∈ M.divisors, d) * ∏ q ∈ M.primeFactors, (q - 1)) := by ring
        _ < (pk * p) * ((∑ d ∈ M.divisors, d) * ∏ q ∈ M.primeFactors, (q - 1)) :=
          Nat.mul_lt_mul_of_pos_right hpk_sum (Nat.mul_pos hM_sum_pos hprod_pos)
        _ ≤ (pk * p) * (M * ∏ q ∈ M.primeFactors, q) := Nat.mul_le_mul_left _ hM_le
        _ = (pk * M) * (p * ∏ q ∈ M.primeFactors, q) := by ring
    exact ⟨hstrict.le, fun _ => hstrict⟩

private lemma card_divisors_sq_le {N : ℕ} (hN : 1 ≤ N) :
    N.divisors.card ^ 2 ≤ 4 * N := by
  let s := Nat.sqrt N
  let lo := N.divisors.filter (· ≤ s)
  let hi := N.divisors.filter (s < ·)
  have hsub : N.divisors ⊆ lo ∪ hi := by
    intro d hd
    simp only [lo, hi, Finset.mem_union, Finset.mem_filter]
    by_cases h : d ≤ s
    · exact Or.inl ⟨hd, h⟩
    · exact Or.inr ⟨hd, by omega⟩
  have hlo : lo.card ≤ s := by
    have h1 : lo ⊆ Finset.Icc 1 s := by
      intro d hd
      simp only [lo, Finset.mem_filter, Finset.mem_Icc] at hd ⊢
      exact ⟨Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd.1) (by omega), hd.2⟩
    calc lo.card ≤ (Finset.Icc 1 s).card := Finset.card_le_card h1
      _ = s := by simp
  have hhi : hi.card ≤ s := by
    have hle : hi.card ≤ lo.card := by
      refine Finset.card_le_card_of_injOn (fun d => N / d) ?_ ?_
      · intro d hd
        simp only [hi, lo, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
        refine ⟨⟨Nat.div_dvd_of_dvd hd.1.1, hd.1.2⟩, ?_⟩
        by_contra hgt
        push Not at hgt
        have h1 : (s + 1) * (s + 1) ≤ d * (N / d) := Nat.mul_le_mul (by omega) (by omega)
        rw [Nat.mul_div_cancel' hd.1.1] at h1
        have hlt : N < (s + 1) * (s + 1) := Nat.lt_succ_sqrt N
        omega
      · intro d₁ hd₁ d₂ hd₂ heq
        simp only [hi, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
        dsimp only at heq
        have h1 := Nat.div_div_self hd₁.1.1 hd₁.1.2
        have h2 := Nat.div_div_self hd₂.1.1 hd₂.1.2
        rw [← h1, ← h2, heq]
    exact hle.trans hlo
  have hcard : N.divisors.card ≤ 2 * s := by
    calc N.divisors.card ≤ (lo ∪ hi).card := Finset.card_le_card hsub
      _ ≤ lo.card + hi.card := Finset.card_union_le _ _
      _ ≤ s + s := Nat.add_le_add hlo hhi
      _ = 2 * s := by omega
  have hsq : s * s ≤ N := Nat.sqrt_le N
  nlinarith

private lemma sixteen_sq_le_pow {a h : ℕ} (ha : 3 ≤ a) (hh : 1 ≤ h) :
    16 * h ^ 2 ≤ a ^ 2 * a ^ h := by
  have hbase : 16 * h ^ 2 ≤ 9 * 3 ^ h := by
    induction h with
    | zero => omega
    | succ h ih =>
      rcases eq_or_ne h 0 with rfl | h0
      · norm_num
      rcases eq_or_ne h 1 with rfl | h1
      · norm_num
      have hh2 : 2 ≤ h := by omega
      have ih' := ih (by omega)
      have hstep : 16 * (h + 1) ^ 2 ≤ 3 * (16 * h ^ 2) := by nlinarith
      have h3 : 3 * (16 * h ^ 2) ≤ 9 * 3 ^ (h + 1) := by
        calc 3 * (16 * h ^ 2) ≤ 3 * (9 * 3 ^ h) := Nat.mul_le_mul_left 3 ih'
          _ = 9 * 3 ^ (h + 1) := by rw [pow_succ]; ring
      exact hstep.trans h3
  have h1 : 9 ≤ a ^ 2 := by nlinarith
  have h2 : 3 ^ h ≤ a ^ h := Nat.pow_le_pow_left ha h
  exact hbase.trans (Nat.mul_le_mul h1 h2)

private lemma G_lt_next_pow {a h : ℕ} (ha : ∀ b j : ℕ, b ^ j = a → j = 1) (hh : 1 ≤ h) :
    h * (a ^ h).divisors.card / 2 + ∑ e ∈ (a ^ h).properDivisors.filter (h < ·), e <
      a ^ (h + 1) := by
  have ha2 : 2 ≤ a := not_perf_pow_ge_two ha
  by_cases ha_two : a = 2
  · subst ha_two
    have htau : (2 ^ h).divisors.card = h + 1 := by
      rw [Nat.divisors_prime_pow Nat.prime_two]; simp
    have hsum : ∑ e ∈ (2 ^ h).properDivisors.filter (h < ·), e ≤ 2 ^ h - 1 := by
      have h1 : ∑ e ∈ (2 ^ h).properDivisors.filter (h < ·), e ≤
          ∑ e ∈ (2 ^ h).properDivisors, e :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have htot : ∑ d ∈ (2 ^ h).divisors, d = 2 ^ (h + 1) - 1 := by
        rw [Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
        simp only [Function.Embedding.coeFn_mk]
        have hsum2 : ∀ m : ℕ, ∑ i ∈ Finset.range (m + 1), 2 ^ i = 2 ^ (m + 1) - 1 := by
          intro m
          induction m with
          | zero => simp
          | succ k ihk =>
            rw [Finset.sum_range_succ, ihk, pow_succ, pow_succ]
            have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
            omega
        exact hsum2 h
      have hprop : ∑ e ∈ (2 ^ h).properDivisors, e + 2 ^ h = ∑ d ∈ (2 ^ h).divisors, d := by
        have hmem : 2 ^ h ∈ (2 ^ h).divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, (pow_pos (by omega) h).ne'⟩
        have hset : (2 ^ h).properDivisors = (2 ^ h).divisors.erase (2 ^ h) := by
          ext x
          simp only [Nat.mem_properDivisors, Finset.mem_erase, Nat.mem_divisors]
          constructor
          · rintro ⟨hdvd, hlt⟩
            exact ⟨hlt.ne, hdvd, (pow_pos (by omega) h).ne'⟩
          · rintro ⟨hne, hdvd, _⟩
            exact ⟨hdvd, Nat.lt_of_le_of_ne (Nat.le_of_dvd (pow_pos (by omega) h) hdvd) hne⟩
        rw [hset, Finset.sum_erase_add _ _ hmem]
      rw [htot, pow_succ] at hprop
      have : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by omega)
      omega
    rw [htau]
    have hquad : h * (h + 1) / 2 < 2 ^ h + 1 := by
      have hle : ∀ m : ℕ, m * (m + 1) ≤ 2 * 2 ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ k ih =>
          rcases lt_or_ge k 4 with hk4 | hk4
          · interval_cases k <;> norm_num
          · rw [pow_succ]
            have : 2 * k + 2 ≤ 2 * 2 ^ k := by nlinarith
            nlinarith
      have := hle h
      omega
    rw [pow_succ]
    have : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by omega)
    omega
  · have ha3 : 3 ≤ a := by omega
    have hN_ge2 : 2 ≤ a ^ h := calc
      2 ≤ a := ha2
      _ = a ^ 1 := (pow_one a).symm
      _ ≤ a ^ h := Nat.pow_le_pow_right (by omega) hh
    have hsig_lt := (sum_divisors_mul_totient_lt (by omega : 1 ≤ a ^ h)).2 hN_ge2
    have hpf_eq : (a ^ h).primeFactors = a.primeFactors := Nat.primeFactors_pow a (by omega)
    rw [hpf_eq] at hsig_lt
    have hrad_le : ∏ p ∈ a.primeFactors, p ≤ a :=
      Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd a)
    have hodd_pf : ∃ q ∈ a.primeFactors, 3 ≤ q := by
      by_contra hno
      push Not at hno
      have hsub : a.primeFactors ⊆ {2} := by
        intro q hq
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hq2 := hqp.two_le
        have hq3 := hno q hq
        simp only [Finset.mem_singleton]
        omega
      have ha_pow2 : 2 ^ a.factorization 2 = a := by
        have hprod := Nat.prod_factorization_pow_eq_self (by omega : a ≠ 0)
        rw [Finsupp.prod] at hprod
        have h2mem : 2 ∈ a.primeFactors := by
          have hne : a.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
          rcases hne with ⟨q, hq⟩
          have hq2 : q = 2 := Finset.mem_singleton.mp (hsub hq)
          rwa [← hq2]
        have heq : a.primeFactors = {2} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr h2mem)
        change ∏ p ∈ a.primeFactors, p ^ a.factorization p = a at hprod
        rw [heq, Finset.prod_singleton] at hprod
        exact hprod
      have hk1 := ha 2 (a.factorization 2) ha_pow2
      rw [hk1, pow_one] at ha_pow2
      omega
    have htot_ge2 : 2 ≤ ∏ p ∈ a.primeFactors, (p - 1) := by
      obtain ⟨q, hq, hq3⟩ := hodd_pf
      have hpos : ∀ p ∈ a.primeFactors, 1 ≤ p - 1 := fun p hp => by
        have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
      have hdvd : (q - 1) ∣ ∏ p ∈ a.primeFactors, (p - 1) := Finset.dvd_prod_of_mem _ hq
      have hprod_pos : 0 < ∏ p ∈ a.primeFactors, (p - 1) :=
        Finset.prod_pos (fun p hp => by have := hpos p hp; omega)
      have hle : q - 1 ≤ ∏ p ∈ a.primeFactors, (p - 1) := Nat.le_of_dvd hprod_pos hdvd
      omega
    have h2sig : 2 * ∑ d ∈ (a ^ h).divisors, d < a ^ h * a := by
      calc
        2 * ∑ d ∈ (a ^ h).divisors, d
          ≤ (∑ d ∈ (a ^ h).divisors, d) * (∏ p ∈ a.primeFactors, (p - 1)) := by
            rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ htot_ge2
        _ < a ^ h * (∏ p ∈ a.primeFactors, p) := hsig_lt
        _ ≤ a ^ h * a := Nat.mul_le_mul_left _ hrad_le
    have hprop_le : ∑ e ∈ (a ^ h).properDivisors.filter (h < ·), e ≤ ∑ d ∈ (a ^ h).divisors, d := by
      refine Finset.sum_le_sum_of_subset ?_
      intro e he
      exact Nat.properDivisors_subset_divisors (Finset.mem_filter.mp he).1
    have htau_sq : (a ^ h).divisors.card ^ 2 ≤ 4 * a ^ h :=
      card_divisors_sq_le (by omega)
    have h16 := sixteen_sq_le_pow ha3 hh
    have hterm1 : 2 * (h * (a ^ h).divisors.card) ≤ a * a ^ h := by
      have hsq : (2 * (h * (a ^ h).divisors.card)) ^ 2 ≤ (a * a ^ h) ^ 2 := by
        calc
          (2 * (h * (a ^ h).divisors.card)) ^ 2
            = 4 * h ^ 2 * (a ^ h).divisors.card ^ 2 := by ring
          _ ≤ 4 * h ^ 2 * (4 * a ^ h) := Nat.mul_le_mul_left _ htau_sq
          _ = 16 * h ^ 2 * a ^ h := by ring
          _ ≤ (a ^ 2 * a ^ h) * a ^ h := Nat.mul_le_mul_right _ h16
          _ = (a * a ^ h) ^ 2 := by ring
      by_contra hgt
      push Not at hgt
      have hlt2 : (a * a ^ h) ^ 2 < (2 * (h * (a ^ h).divisors.card)) ^ 2 :=
        Nat.pow_lt_pow_left hgt (by omega)
      omega
    rw [Nat.mul_comm (a ^ h) a] at h2sig
    rw [pow_succ, Nat.mul_comm (a ^ h) a]
    omega

private lemma G_gt_prev_pow {a h : ℕ} (ha : 2 ≤ a) (hh : 2 ≤ h)
    (hnot22 : ¬ (a = 2 ∧ h = 2)) :
    a ^ (h - 1) <
      h * (a ^ h).divisors.card / 2 + ∑ e ∈ (a ^ h).properDivisors.filter (h < ·), e := by
  have hlt_h : h < a ^ (h - 1) := by
    by_cases ha2 : a = 2
    · subst ha2
      have hh3 : 3 ≤ h := by omega
      obtain ⟨t, rfl⟩ : ∃ t, h = t + 3 := ⟨h - 3, by omega⟩
      induction t with
      | zero => norm_num
      | succ t ih =>
        have h1 : t + 3 + 1 - 1 = (t + 3 - 1) + 1 := by omega
        have ih' := ih (by omega) (by omega)
        rw [h1, pow_succ]
        omega
    · have ha3 : 3 ≤ a := by omega
      obtain ⟨t, rfl⟩ : ∃ t, h = t + 2 := ⟨h - 2, by omega⟩
      induction t with
      | zero => simp; omega
      | succ t ih =>
        have h1 : t + 2 + 1 - 1 = (t + 2 - 1) + 1 := by omega
        have ih' := ih (by omega) (by omega)
        rw [h1, pow_succ]
        nlinarith
  have hmem : a ^ (h - 1) ∈ (a ^ h).properDivisors.filter (h < ·) := by
    rw [Finset.mem_filter, Nat.mem_properDivisors]
    refine ⟨⟨Nat.pow_dvd_pow a (by omega), ?_⟩, hlt_h⟩
    exact Nat.pow_lt_pow_right (by omega : 1 < a) (by omega)
  have hsum_ge : a ^ (h - 1) ≤ ∑ e ∈ (a ^ h).properDivisors.filter (h < ·), e :=
    Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hmem
  have htau_ge2 : 2 ≤ (a ^ h).divisors.card := by
    have h1 : 1 ∈ (a ^ h).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, (pow_pos (by omega) h).ne'⟩
    have h2 : a ^ h ∈ (a ^ h).divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, (pow_pos (by omega) h).ne'⟩
    have hne : (1 : ℕ) ≠ a ^ h := by
      have : 2 ≤ a ^ h := calc 2 ≤ a := ha
        _ = a ^ 1 := (pow_one a).symm
        _ ≤ a ^ h := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hsub : ({1, a ^ h} : Finset ℕ) ⊆ (a ^ h).divisors := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc 2 = ({1, a ^ h} : Finset ℕ).card := by rw [Finset.card_pair hne]
      _ ≤ (a ^ h).divisors.card := Finset.card_le_card hsub
  have hpos1 : 1 ≤ h * (a ^ h).divisors.card / 2 := by
    have : 2 ≤ h * (a ^ h).divisors.card := by nlinarith
    omega
  omega

theorem OMA.solution : OMA.R_mo_306499_R1_H4_R1_H4_R1.H2 := by
  intro f hf n _ hstep
  rcases hstep with ⟨k, a, h, a', h', ha, ha', hk, hk1⟩
  have ha2 : 2 ≤ a := not_perf_pow_ge_two ha
  have ha'2 : 2 ≤ a' := not_perf_pow_ge_two ha'
  have hf_k : f (f^[k] n) = f^[k + 1] n := by rw [Function.iterate_succ_apply']
  rw [hk, hk1] at hf_k
  by_cases hh0 : h = 0
  · subst hh0
    have h1 : f (a ^ 1) = 1 := by rw [hf a 1 ha]; simp
    simp only [pow_zero] at hf_k
    rw [h1] at hf_k
    have hge2 : 2 ≤ a' ^ (a' ^ h') := calc
      2 ≤ a' := ha'2
      _ = a' ^ 1 := (pow_one a').symm
      _ ≤ a' ^ (a' ^ h') := Nat.pow_le_pow_right (by omega) (Nat.one_le_pow _ _ (by omega))
    omega
  have hh1 : 1 ≤ h := by omega
  set G := h * (a ^ h).divisors.card / 2 + ∑ e ∈ (a ^ h).properDivisors.filter (h < ·), e
  have hf_G : f (a ^ (a ^ h)) = a ^ G := f_pow_self_pow f hf ha
  rw [hf_G] at hf_k
  have hG_pos : 1 ≤ G := by
    have h1 : 1 ∈ (a ^ h).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, (pow_pos (by omega) h).ne'⟩
    have h2 : a ^ h ∈ (a ^ h).divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, (pow_pos (by omega) h).ne'⟩
    have hne : (1 : ℕ) ≠ a ^ h := by
      have : 2 ≤ a ^ h := calc 2 ≤ a := ha2
        _ = a ^ 1 := (pow_one a).symm
        _ ≤ a ^ h := Nat.pow_le_pow_right (by omega) hh1
      omega
    have htau2 : 2 ≤ (a ^ h).divisors.card := by
      have hsub : ({1, a ^ h} : Finset ℕ) ⊆ (a ^ h).divisors := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      calc 2 = ({1, a ^ h} : Finset ℕ).card := by rw [Finset.card_pair hne]
        _ ≤ (a ^ h).divisors.card := Finset.card_le_card hsub
    have : 2 ≤ h * (a ^ h).divisors.card := by nlinarith
    dsimp only [G]; omega
  have hE_pos : 1 ≤ a' ^ h' := Nat.one_le_pow _ _ (by omega)
  obtain ⟨rfl, hGE⟩ := eq_of_pow_eq_not_perf_pow ha ha' hG_pos hE_pos hf_k
  by_cases hh'eq : h' = h
  · subst hh'eq
    exact ⟨k, 1, by omega, hk1.trans hk.symm⟩
  by_cases hh'0 : h' = 0
  · subst hh'0
    simp only [pow_zero, pow_one] at hk1
    have hf1 : f 1 = 1 := by
      have := hf 2 0 not_perf_pow_two
      simpa using this
    have hfk2 : f^[k + 2] n = 1 := by
      rw [show k + 2 = (k + 1) + 1 by omega, Function.iterate_succ_apply', hk1]
      have := hf a 1 ha
      simpa using this
    have hfk3 : f^[k + 3] n = 1 := by
      rw [show k + 3 = (k + 2) + 1 by omega, Function.iterate_succ_apply', hfk2, hf1]
    exact ⟨k + 2, 1, by omega, hfk3.trans hfk2.symm⟩
  by_cases hh'gt : h + 1 ≤ h'
  · have hlt := G_lt_next_pow ha hh1
    have hle : a ^ (h + 1) ≤ a ^ h' := Nat.pow_le_pow_right (by omega) hh'gt
    dsimp only [G] at hGE
    omega
  · have hh2 : 2 ≤ h := by omega
    have hh'le : h' ≤ h - 1 := by omega
    by_cases h22 : a = 2 ∧ h = 2
    · rcases h22 with ⟨rfl, rfl⟩
      have hG3 : G = 3 := by dsimp only [G]; decide
      have hh'1 : h' = 1 := by omega
      subst hh'1
      omega
    · have hgt := G_gt_prev_pow ha2 hh2 h22
      have hle : a ^ h' ≤ a ^ (h - 1) := Nat.pow_le_pow_right (by omega) hh'le
      dsimp only [G] at hGE
      omega
