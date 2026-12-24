import OMAReductions.R_oeis_a172287_R1

/-!
Proof of `oeis-a172287.R1.H2`:
Uniform upper bound `n^3 * #{p ∈ [2^n, 2^(n+1)) : p, 2p-3, 3p-2 all prime} ≤ C * 2^n`
for all `n : ℕ`, proved via an elementary Selberg sieve over squarefree moduli coprime to 30.
-/

open Finset BigOperators

namespace Proof_oeis_a172287_R1_H2

/-- Numbers that are squarefree and coprime to 30 (so all prime factors are ≥ 7). -/
private def Good (d : ℕ) : Prop := Squarefree d ∧ Nat.Coprime d 30

private instance : DecidablePred Good := fun d => by
  unfold Good; infer_instance

private lemma good_pos {d : ℕ} (hd : Good d) : 0 < d :=
  Nat.pos_of_ne_zero hd.1.ne_zero

private lemma good_one : Good 1 := ⟨squarefree_one, Nat.coprime_one_left 30⟩

private lemma prime_ge_seven {d p : ℕ} (hd : Good d) (hp : p ∈ d.primeFactors) : 7 ≤ p := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
  have hcop : Nat.Coprime p 30 := hd.2.coprime_dvd_left hp_dvd
  have h2 : p ≠ 2 := by
    rintro rfl
    have : 2 ∣ Nat.gcd 2 30 := Nat.dvd_gcd dvd_rfl (by decide)
    rw [hcop.gcd_eq_one] at this; omega
  have h3 : p ≠ 3 := by
    rintro rfl
    have : 3 ∣ Nat.gcd 3 30 := Nat.dvd_gcd dvd_rfl (by decide)
    rw [hcop.gcd_eq_one] at this; omega
  have h5 : p ≠ 5 := by
    rintro rfl
    have : 5 ∣ Nat.gcd 5 30 := Nat.dvd_gcd dvd_rfl (by decide)
    rw [hcop.gcd_eq_one] at this; omega
  have hge2 : 2 ≤ p := hp_prime.two_le
  have h4 : p ≠ 4 := by rintro rfl; exact absurd hp_prime (by decide)
  have h6 : p ≠ 6 := by rintro rfl; exact absurd hp_prime (by decide)
  omega

private lemma good_of_dvd {a d : ℕ} (hd : Good d) (had : a ∣ d) : Good a :=
  ⟨hd.1.squarefree_of_dvd had, hd.2.coprime_dvd_left had⟩

private lemma good_mul {a b : ℕ} (ha : Good a) (hb : Good b) (hcop : Nat.Coprime a b) :
    Good (a * b) :=
  ⟨(Nat.squarefree_mul hcop).2 ⟨ha.1, hb.1⟩, ha.2.mul_left hb.2⟩

private lemma good_lcm {a b : ℕ} (ha : Good a) (hb : Good b) : Good (Nat.lcm a b) := by
  refine ⟨?_, ?_⟩
  · rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hsq
    have hne : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha.1.ne_zero hb.1.ne_zero
    have hle : 2 ≤ (Nat.lcm a b).factorization p :=
      (hp.pow_dvd_iff_le_factorization hne).1 (by rwa [sq])
    rw [Nat.factorization_lcm ha.1.ne_zero hb.1.ne_zero, Finsupp.sup_apply] at hle
    rcases le_max_iff.mp hle with h | h
    · exact (Nat.squarefree_iff_prime_squarefree.1 ha.1 p hp)
        (by rw [← sq]; exact (hp.pow_dvd_iff_le_factorization ha.1.ne_zero).2 h)
    · exact (Nat.squarefree_iff_prime_squarefree.1 hb.1 p hp)
        (by rw [← sq]; exact (hp.pow_dvd_iff_le_factorization hb.1.ne_zero).2 h)
  · exact (ha.2.mul_left hb.2).coprime_dvd_left (Nat.lcm_dvd_mul a b)

private lemma primeFactors_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_prime : a.Prime := hS a (mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
    rw [prod_insert ha, Nat.primeFactors_mul ha_prime.ne_zero]
    · rw [ha_prime.primeFactors, ih hs_prime, insert_eq]
    · exact Finset.prod_ne_zero_iff.2 (fun p hp => (hs_prime p hp).ne_zero)

private lemma sum_divisors_eq_prod_one_add {d : ℕ} (hd : Squarefree d) (φ : ℕ → ℝ) :
    ∑ r ∈ d.divisors, (∏ p ∈ r.primeFactors, φ p) = ∏ p ∈ d.primeFactors, (1 + φ p) := by
  classical
  rw [Finset.prod_one_add]
  refine Finset.sum_bij (fun r _ => r.primeFactors) ?_ ?_ ?_ ?_
  · intro r hr
    rw [mem_powerset]
    exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hr) hd.ne_zero
  · intro r₁ hr₁ r₂ hr₂ h
    have hsq1 : Squarefree r₁ := hd.squarefree_of_dvd (Nat.dvd_of_mem_divisors hr₁)
    have hsq2 : Squarefree r₂ := hd.squarefree_of_dvd (Nat.dvd_of_mem_divisors hr₂)
    rw [← Nat.prod_primeFactors_of_squarefree hsq1, ← Nat.prod_primeFactors_of_squarefree hsq2, h]
  · intro S hS
    have hS_sub : S ⊆ d.primeFactors := mem_powerset.1 hS
    have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hS_sub hp)
    refine ⟨∏ p ∈ S, p, ?_, primeFactors_prod_primes hS_prime⟩
    rw [Nat.mem_divisors]
    refine ⟨?_, hd.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hd]
    exact Finset.prod_dvd_prod_of_subset S d.primeFactors id hS_sub
  · intro r _; rfl

private noncomputable def f (d : ℕ) : ℝ := (d : ℝ) / (3 : ℝ) ^ d.primeFactors.card
private noncomputable def g (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, (3 : ℝ) / ((p : ℝ) - 3)
private noncomputable def h (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, ((p : ℝ) - 3) / 3
private noncomputable def μ (d : ℕ) : ℝ := (-1 : ℝ) ^ d.primeFactors.card

private lemma f_pos {d : ℕ} (hd : Good d) : 0 < f d := by
  unfold f
  exact div_pos (Nat.cast_pos.2 (good_pos hd)) (by positivity)

private lemma g_pos {d : ℕ} (hd : Good d) : 0 < g d := by
  unfold g
  refine Finset.prod_pos fun p hp => ?_
  have hp7 : (7 : ℝ) ≤ p := by exact_mod_cast prime_ge_seven hd hp
  have hp3 : (0 : ℝ) < (p : ℝ) - 3 := by linarith
  positivity

private lemma h_mul_g {d : ℕ} (hd : Good d) : h d * g d = 1 := by
  unfold h g
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun p hp => ?_
  have hp7 : (7 : ℝ) ≤ p := by exact_mod_cast prime_ge_seven hd hp
  have hp3 : (p : ℝ) - 3 ≠ 0 := by linarith
  field_simp

private lemma f_one : f 1 = 1 := by simp [f]
private lemma g_one : g 1 = 1 := by simp [g]
private lemma μ_one : μ 1 = 1 := by simp [μ]
private lemma μ_sq (d : ℕ) : μ d * μ d = 1 := by
  unfold μ; rw [← pow_add, ← two_mul, pow_mul]; norm_num

private lemma g_mul {a b : ℕ} (ha : Good a) (hb : Good b) (hcop : Nat.Coprime a b) :
    g (a * b) = g a * g b := by
  unfold g
  rw [Nat.primeFactors_mul ha.1.ne_zero hb.1.ne_zero,
      Finset.prod_union hcop.disjoint_primeFactors]

private lemma μ_mul {a b : ℕ} (ha : Good a) (hb : Good b) (hcop : Nat.Coprime a b) :
    μ (a * b) = μ a * μ b := by
  unfold μ
  rw [Nat.primeFactors_mul ha.1.ne_zero hb.1.ne_zero,
      Finset.card_union_of_disjoint hcop.disjoint_primeFactors, pow_add]

private lemma sum_divisors_h {d : ℕ} (hd : Good d) : ∑ r ∈ d.divisors, h r = f d := by
  have key := sum_divisors_eq_prod_one_add hd.1 (fun p => ((p : ℝ) - 3) / 3)
  rw [show (∑ r ∈ d.divisors, ∏ p ∈ r.primeFactors, ((p : ℝ) - 3) / 3) = ∑ r ∈ d.divisors, h r from rfl] at key
  rw [key]
  have h1 : ∀ p ∈ d.primeFactors, (1 : ℝ) + ((p : ℝ) - 3) / 3 = (p : ℝ) / 3 := fun p _ => by ring
  rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib, Finset.prod_const]
  unfold f
  congr 1
  rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd.1]

private lemma sum_divisors_g {d : ℕ} (hd : Good d) : ∑ r ∈ d.divisors, g r = f d * g d := by
  have key := sum_divisors_eq_prod_one_add hd.1 (fun p => (3 : ℝ) / ((p : ℝ) - 3))
  rw [show (∑ r ∈ d.divisors, ∏ p ∈ r.primeFactors, (3 : ℝ) / ((p : ℝ) - 3)) = ∑ r ∈ d.divisors, g r from rfl] at key
  rw [key]
  have h1 : ∀ p ∈ d.primeFactors, (1 : ℝ) + 3 / ((p : ℝ) - 3) = (p : ℝ) / ((p : ℝ) - 3) := by
    intro p hp
    have hp7 : (7 : ℝ) ≤ p := by exact_mod_cast prime_ge_seven hd hp
    have hp3 : (p : ℝ) - 3 ≠ 0 := by linarith
    field_simp; ring
  rw [Finset.prod_congr rfl h1]
  unfold f g
  have hprod : (∏ p ∈ d.primeFactors, (p : ℝ)) = (d : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd.1]
  rw [← hprod, ← Finset.prod_const, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp7 : (7 : ℝ) ≤ p := by exact_mod_cast prime_ge_seven hd hp
  have hp3 : (p : ℝ) - 3 ≠ 0 := by linarith
  field_simp

private lemma sum_divisors_μ {d : ℕ} (hd : Squarefree d) :
    ∑ r ∈ d.divisors, μ r = if d = 1 then 1 else 0 := by
  have key := sum_divisors_eq_prod_one_add hd (fun _ => (-1 : ℝ))
  have hlhs : (∑ r ∈ d.divisors, ∏ p ∈ r.primeFactors, (-1 : ℝ)) = ∑ r ∈ d.divisors, μ r := by
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [μ]
  rw [hlhs] at key
  rw [key]
  split_ifs with h1
  · subst h1; simp
  · have hne : d.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 (by
      have := hd.ne_zero; omega)
    obtain ⟨p, hp⟩ := hne
    exact Finset.prod_eq_zero hp (by ring)

private lemma f_lcm_mul_f_gcd {a b : ℕ} (ha : Good a) (hb : Good b) :
    f (Nat.lcm a b) * f (Nat.gcd a b) = f a * f b := by
  unfold f
  have hlcm_pf : (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_union, Nat.lcm_ne_zero ha.1.ne_zero hb.1.ne_zero,
      ha.1.ne_zero, hb.1.ne_zero, ne_eq, not_false_eq_true, and_true]
    exact ⟨fun ⟨hp, h⟩ => by
      have h1 : p ∣ a * b := h.trans (Nat.lcm_dvd_mul a b)
      rcases hp.dvd_mul.1 h1 with h2 | h2
      · exact Or.inl ⟨hp, h2⟩
      · exact Or.inr ⟨hp, h2⟩,
      fun h => by
        rcases h with ⟨hp, h⟩ | ⟨hp, h⟩
        · exact ⟨hp, h.trans (Nat.dvd_lcm_left a b)⟩
        · exact ⟨hp, h.trans (Nat.dvd_lcm_right a b)⟩⟩
  have hgcd_pf : (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_inter,
      Nat.gcd_ne_zero_left ha.1.ne_zero, ha.1.ne_zero, hb.1.ne_zero, ne_eq, not_false_eq_true,
      and_true, Nat.dvd_gcd_iff]
    tauto
  have hcard : (Nat.lcm a b).primeFactors.card + (Nat.gcd a b).primeFactors.card =
      a.primeFactors.card + b.primeFactors.card := by
    rw [hlcm_pf, hgcd_pf]
    exact Finset.card_union_add_card_inter a.primeFactors b.primeFactors
  have hmul : ((Nat.lcm a b : ℝ) * (Nat.gcd a b : ℝ)) = (a : ℝ) * (b : ℝ) := by
    exact_mod_cast Nat.lcm_mul_gcd a b
  rw [div_mul_div_comm, div_mul_div_comm, hmul, ← pow_add, ← pow_add, hcard]

private lemma three_pow_omega_le {d : ℕ} (hd : Good d) :
    (3 : ℝ) ^ d.primeFactors.card ≤ (d : ℝ) := by
  have hprod : (∏ p ∈ d.primeFactors, (p : ℝ)) = (d : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd.1]
  rw [← hprod, ← Finset.prod_const]
  refine Finset.prod_le_prod (fun _ _ => by norm_num) (fun p hp => ?_)
  have hp7 : (7 : ℝ) ≤ p := by exact_mod_cast prime_ge_seven hd hp
  linarith

/-! ### Part 2: Roots of `x * (2x - 3) * (3x - 2) = 0` in `ZMod D` -/

private def roots (D : ℕ) [NeZero D] : Finset (ZMod D) :=
  Finset.univ.filter (fun x : ZMod D => x * (2 * x - 3) * (3 * x - 2) = 0)

private lemma card_roots_prime {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    (roots p).card = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h; have := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h)
    have := Nat.le_of_dvd (by norm_num) this; omega
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h; have := (ZMod.natCast_eq_zero_iff 3 p).1 (by simpa using h)
    have := Nat.le_of_dvd (by norm_num) this; omega
  have h5ne : (5 : ZMod p) ≠ 0 := by
    intro h; have := (ZMod.natCast_eq_zero_iff 5 p).1 (by simpa using h)
    have := Nat.le_of_dvd (by norm_num) this; omega
  let r1 : ZMod p := 3 * (2 : ZMod p)⁻¹
  let r2 : ZMod p := 2 * (3 : ZMod p)⁻¹
  have hset : roots p = {0, r1, r2} := by
    ext x
    simp only [roots, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      rcases mul_eq_zero.1 hx with h12 | h3
      · rcases mul_eq_zero.1 h12 with h1 | h2
        · exact Or.inl h1
        · right; left
          have : 2 * x = 3 := sub_eq_zero.1 h2
          calc x = (2 : ZMod p)⁻¹ * (2 * x) := by rw [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
            _ = (2 : ZMod p)⁻¹ * 3 := by rw [this]
            _ = r1 := by ring
      · right; right
        have : 3 * x = 2 := sub_eq_zero.1 h3
        calc x = (3 : ZMod p)⁻¹ * (3 * x) := by rw [← mul_assoc, inv_mul_cancel₀ h3ne, one_mul]
          _ = (3 : ZMod p)⁻¹ * 2 := by rw [this]
          _ = r2 := by ring
    · rintro (rfl | rfl | rfl)
      · simp
      · have : 2 * r1 = 3 := by
          dsimp [r1]; rw [mul_left_comm, mul_inv_cancel₀ h2ne, mul_one]
        simp [this]
      · have : 3 * r2 = 2 := by
          dsimp [r2]; rw [mul_left_comm, mul_inv_cancel₀ h3ne, mul_one]
        simp [this]
  rw [hset]
  have h01 : (0 : ZMod p) ≠ r1 := by
    intro h; apply h3ne
    have : 2 * r1 = 3 := by dsimp [r1]; rw [mul_left_comm, mul_inv_cancel₀ h2ne, mul_one]
    rw [← h, mul_zero] at this; exact this.symm
  have h02 : (0 : ZMod p) ≠ r2 := by
    intro h; apply h2ne
    have : 3 * r2 = 2 := by dsimp [r2]; rw [mul_left_comm, mul_inv_cancel₀ h3ne, mul_one]
    rw [← h, mul_zero] at this; exact this.symm
  have h12 : r1 ≠ r2 := by
    intro h; apply h5ne
    have h6 : (6 : ZMod p) * r1 = 9 := by
      dsimp [r1]
      calc (6 : ZMod p) * (3 * (2 : ZMod p)⁻¹) = 9 * ((2 : ZMod p) * (2 : ZMod p)⁻¹) := by ring
        _ = 9 := by rw [mul_inv_cancel₀ h2ne, mul_one]
    have h6' : (6 : ZMod p) * r2 = 4 := by
      dsimp [r2]
      calc (6 : ZMod p) * (2 * (3 : ZMod p)⁻¹) = 4 * ((3 : ZMod p) * (3 : ZMod p)⁻¹) := by ring
        _ = 4 := by rw [mul_inv_cancel₀ h3ne, mul_one]
    rw [h] at h6
    have : (9 : ZMod p) = 4 := h6.symm.trans h6'
    calc (5 : ZMod p) = 9 - 4 := by norm_num
      _ = 4 - 4 := by rw [this]
      _ = 0 := sub_self 4
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h12]
  · simp [h01, h02]

private lemma card_roots_mul {a b : ℕ} [NeZero a] [NeZero b] (hcop : Nat.Coprime a b) :
    (roots (a * b)).card = (roots a).card * (roots b).card := by
  haveI : NeZero (a * b) := ⟨mul_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  let e := ZMod.chineseRemainder hcop
  have hcard : (roots (a * b)).card = ((roots a) ×ˢ (roots b)).card := by
    refine Finset.card_bij (fun x _ => (e x).1 |> fun u => (u, (e x).2)) ?_ ?_ ?_
    · intro x hx
      simp only [roots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hx ⊢
      have hmap : e (x * (2 * x - 3) * (3 * x - 2)) = 0 := by rw [hx, map_zero]
      have h1 : (e (x * (2 * x - 3) * (3 * x - 2))).1 = 0 := congrArg Prod.fst hmap
      have h2 : (e (x * (2 * x - 3) * (3 * x - 2))).2 = 0 := congrArg Prod.snd hmap
      simp only [map_mul, map_sub, map_ofNat, Prod.fst_mul, Prod.fst_sub, Prod.snd_mul,
        Prod.snd_sub] at h1 h2
      exact ⟨h1, h2⟩
    · intro x₁ _ x₂ _ h
      exact e.injective (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    · intro ⟨u, v⟩ huv
      simp only [roots, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at huv
      refine ⟨e.symm (u, v), ?_, by simp⟩
      simp only [roots, Finset.mem_filter, Finset.mem_univ, true_and]
      apply e.injective
      rw [map_zero]
      apply Prod.ext
      · simp only [map_mul, map_sub, map_ofNat, RingEquiv.apply_symm_apply, Prod.fst_mul,
          Prod.fst_sub, Prod.fst_ofNat, Prod.fst_zero, huv.1]
      · simp only [map_mul, map_sub, map_ofNat, RingEquiv.apply_symm_apply, Prod.snd_mul,
          Prod.snd_sub, Prod.snd_ofNat, Prod.snd_zero, huv.2]
  rw [hcard, Finset.card_product]

private lemma card_roots_eq {a b : ℕ} [NeZero a] [NeZero b] (h : a = b) :
    (roots a).card = (roots b).card := by subst h; rfl

private lemma card_roots_good {D : ℕ} (hD : Good D) :
    letI : NeZero D := ⟨hD.1.ne_zero⟩
    (roots D).card = 3 ^ D.primeFactors.card := by
  have haux : ∀ S : Finset ℕ, (hS : ∀ p ∈ S, p.Prime ∧ 7 ≤ p) →
      let d := ∏ p ∈ S, p
      letI : NeZero d := ⟨Finset.prod_ne_zero_iff.2 fun p hp => (hS p hp).1.ne_zero⟩
      (roots d).card = 3 ^ S.card := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
      exact (by decide : (roots 1).card = 1)
    | insert p s hps ih =>
      intro hps'
      have hp : p.Prime ∧ 7 ≤ p := hps' p (mem_insert_self p s)
      have hs : ∀ q ∈ s, q.Prime ∧ 7 ≤ q := fun q hq => hps' q (mem_insert_of_mem hq)
      have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hqp : p ≠ q := fun h => hps (h ▸ hq)
        exact (Nat.coprime_primes hp.1 (hs q hq).1).2 hqp
      have : NeZero p := ⟨hp.1.ne_zero⟩
      have : NeZero (∏ q ∈ s, q) :=
        ⟨Finset.prod_ne_zero_iff.2 fun q hq => (hs q hq).1.ne_zero⟩
      have hprod_ins : ∏ q ∈ insert p s, q = p * ∏ q ∈ s, q := Finset.prod_insert hps
      have : NeZero (p * ∏ q ∈ s, q) := ⟨mul_ne_zero hp.1.ne_zero (NeZero.ne _)⟩
      have : NeZero (∏ q ∈ insert p s, q) := ⟨hprod_ins ▸ NeZero.ne _⟩
      have hcard_ins : (insert p s).card = s.card + 1 := Finset.card_insert_of_notMem hps
      have hih := ih hs
      dsimp only at hih ⊢
      rw [card_roots_eq hprod_ins, card_roots_mul hcop, card_roots_prime hp.1 hp.2, hih, hcard_ins, pow_succ']
  have hpf : ∀ p ∈ D.primeFactors, p.Prime ∧ 7 ≤ p :=
    fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, prime_ge_seven hD hp⟩
  have heq : ∏ p ∈ D.primeFactors, p = D := Nat.prod_primeFactors_of_squarefree hD.1
  have hres := haux D.primeFactors hpf
  dsimp only at hres
  have : NeZero D := ⟨hD.1.ne_zero⟩
  have : NeZero (∏ p ∈ D.primeFactors, p) := ⟨by rw [heq]; exact hD.1.ne_zero⟩
  rw [card_roots_eq heq.symm]
  exact hres

/-! ### Part 3: Counting multiples in `Ico N (2 * N)` -/

private lemma card_mod_Ico_len {a D r0 : ℕ} (hD : 0 < D) (hr0 : r0 < D) :
    ((Finset.Ico a (a + D)).filter (fun m => m % D = r0)).card = 1 := by
  let x := a + (r0 + D - a % D) % D
  have hx_mem : x ∈ (Finset.Ico a (a + D)).filter (fun m => m % D = r0) := by
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt _ hD) _⟩, ?_⟩
    have hle : a % D ≤ r0 + D := le_trans (le_of_lt (Nat.mod_lt a hD)) (Nat.le_add_left D r0)
    have h1 : (a + (r0 + D - a % D)) % D = r0 := by
      have hdiv := Nat.div_add_mod a D
      have hmul : D * (a / D) = (a / D) * D := mul_comm _ _
      have : a + (r0 + D - a % D) = (a / D) * D + r0 + D := by omega
      rw [this, show (a / D) * D + r0 + D = r0 + (a / D + 1) * D by ring,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr0]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h1]
  rw [Finset.card_eq_one]
  refine ⟨x, Finset.eq_singleton_iff_unique_mem.2 ⟨hx_mem, fun y hy => ?_⟩⟩
  rw [Finset.mem_filter, Finset.mem_Ico] at hy hx_mem
  have hdvd : (D : ℤ) ∣ (y : ℤ) - (x : ℤ) := by
    rw [Int.dvd_iff_emod_eq_zero]
    have h1 : (y : ℤ) % (D : ℤ) = (r0 : ℤ) := by exact_mod_cast hy.2
    have h2 : (x : ℤ) % (D : ℤ) = (r0 : ℤ) := by exact_mod_cast hx_mem.2
    rw [Int.sub_emod, h1, h2, sub_self, Int.zero_emod]
  obtain ⟨k, hk⟩ := hdvd
  have hlt1 : (y : ℤ) - (x : ℤ) < (D : ℤ) := by omega
  have hlt2 : -(D : ℤ) < (y : ℤ) - (x : ℤ) := by omega
  have hk0 : k = 0 := by nlinarith
  rw [hk0, mul_zero] at hk
  omega

private lemma card_mod_Ico_mul {a q D r0 : ℕ} (hD : 0 < D) (hr0 : r0 < D) :
    ((Finset.Ico a (a + q * D)).filter (fun m => m % D = r0)).card = q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : Finset.Ico a (a + (q + 1) * D) =
        Finset.Ico a (a + q * D) ∪ Finset.Ico (a + q * D) (a + q * D + D) := by
      rw [show a + (q + 1) * D = a + q * D + D by ring]
      exact (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right _ _) (Nat.le_add_right _ _)).symm
    have hdisj : Disjoint (Finset.Ico a (a + q * D)) (Finset.Ico (a + q * D) (a + q * D + D)) :=
      Finset.Ico_disjoint_Ico_consecutive a (a + q * D) (a + q * D + D)
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _)),
        ih, card_mod_Ico_len hD hr0]

private lemma card_mod_Ico_short {a b D r0 : ℕ} (hD : 0 < D) (hab : a ≤ b) (hba : b ≤ a + D) :
    ((Finset.Ico a b).filter (fun m => m % D = r0)).card ≤ 1 := by
  by_cases hr0 : r0 < D
  · calc ((Finset.Ico a b).filter (fun m => m % D = r0)).card
        ≤ ((Finset.Ico a (a + D)).filter (fun m => m % D = r0)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right hba))
      _ = 1 := card_mod_Ico_len hD hr0
  · have : (Finset.Ico a b).filter (fun m => m % D = r0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro m _ hm
      exact hr0 (hm ▸ Nat.mod_lt m hD)
    rw [this]; simp

private lemma card_zmod_Ico_bounds {N D : ℕ} (hD : 0 < D) (r : ZMod D) :
    letI : NeZero D := ⟨hD.ne'⟩
    N / D ≤ ((Finset.Ico N (2 * N)).filter (fun m : ℕ => (m : ZMod D) = r)).card ∧
    ((Finset.Ico N (2 * N)).filter (fun m : ℕ => (m : ZMod D) = r)).card ≤ N / D + 1 := by
  have : NeZero D := ⟨hD.ne'⟩
  have hfilt : (Finset.Ico N (2 * N)).filter (fun m : ℕ => (m : ZMod D) = r) =
      (Finset.Ico N (2 * N)).filter (fun m : ℕ => m % D = r.val) := by
    refine Finset.filter_congr fun m _ => ?_
    constructor
    · intro h; rw [← h, ZMod.val_natCast]
    · intro h
      have h1 : ((m % D : ℕ) : ZMod D) = (r.val : ZMod D) := congrArg Nat.cast h
      rw [ZMod.natCast_mod, ZMod.natCast_zmod_val] at h1
      exact h1
  rw [hfilt]
  set q := N / D with hq_def
  have hq : N + q * D ≤ 2 * N := by
    have h1 := Nat.div_mul_le_self N D
    rw [← hq_def] at h1; omega
  have hq2 : 2 * N ≤ N + q * D + D := by
    have h1 := Nat.div_add_mod N D
    have h2 := Nat.mod_lt N hD
    have h3 : D * (N / D) = q * D := by rw [hq_def, mul_comm]
    omega
  have hsplit : Finset.Ico N (2 * N) =
      Finset.Ico N (N + q * D) ∪ Finset.Ico (N + q * D) (2 * N) :=
    (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right _ _) hq).symm
  have hdisj : Disjoint (Finset.Ico N (N + q * D)) (Finset.Ico (N + q * D) (2 * N)) :=
    Finset.Ico_disjoint_Ico_consecutive N (N + q * D) (2 * N)
  rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _)),
      card_mod_Ico_mul hD (ZMod.val_lt r)]
  have hshort := card_mod_Ico_short hD hq hq2 (r0 := r.val)
  omega

private def F (m : ℕ) : ℕ := m * (2 * m - 3) * (3 * m - 2)

private lemma dvd_F_iff_mem_roots {N D m : ℕ} (hN : 2 ≤ N) (hD : 0 < D) (hm : m ∈ Finset.Ico N (2 * N)) :
    letI : NeZero D := ⟨hD.ne'⟩
    D ∣ F m ↔ (m : ZMod D) ∈ roots D := by
  haveI : NeZero D := ⟨hD.ne'⟩
  have hm2 : 2 ≤ m := le_trans hN (Finset.mem_Ico.1 hm).1
  simp only [roots, Finset.mem_filter, Finset.mem_univ, true_and, F]
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast [Nat.cast_sub (show 3 ≤ 2 * m by omega), Nat.cast_sub (show 2 ≤ 3 * m by omega)]
  rfl

private lemma card_dvd_F_approx {N D : ℕ} (hN : 2 ≤ N) (hD : Good D) :
    |(((Finset.Ico N (2 * N)).filter (fun m => D ∣ F m)).card : ℝ) - (N : ℝ) / f D| ≤
      (3 : ℝ) ^ D.primeFactors.card := by
  have hDpos : 0 < D := good_pos hD
  have : NeZero D := ⟨hDpos.ne'⟩
  have hcard_eq : ((Finset.Ico N (2 * N)).filter (fun m => D ∣ F m)).card =
      ∑ r ∈ roots D, ((Finset.Ico N (2 * N)).filter (fun m : ℕ => (m : ZMod D) = r)).card := by
    have h1 : (Finset.Ico N (2 * N)).filter (fun m => D ∣ F m) =
        (roots D).biUnion (fun r => (Finset.Ico N (2 * N)).filter (fun m : ℕ => (m : ZMod D) = r)) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · intro ⟨hm, hdvd⟩
        exact ⟨(m : ZMod D), (dvd_F_iff_mem_roots hN hDpos hm).1 hdvd, hm, rfl⟩
      · rintro ⟨r, hr, hm, hmr⟩
        exact ⟨hm, (dvd_F_iff_mem_roots hN hDpos hm).2 (hmr ▸ hr)⟩
    rw [h1, Finset.card_biUnion]
    intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.2 fun m hm1 hm2 => hne ?_
    rw [← (Finset.mem_filter.1 hm1).2, (Finset.mem_filter.1 hm2).2]
  have hroots : (roots D).card = 3 ^ D.primeFactors.card := card_roots_good hD
  have hND : (N : ℝ) / f D = ∑ _r ∈ roots D, ((N : ℝ) / (D : ℝ)) := by
    rw [Finset.sum_const, nsmul_eq_mul, hroots]
    unfold f
    have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hDpos.ne'
    push_cast; field_simp
  rw [hcard_eq, hND, Nat.cast_sum, ← Finset.sum_sub_distrib]
  calc |∑ r ∈ roots D, ((((Finset.Ico N (2 * N)).filter (fun m : ℕ => (m : ZMod D) = r)).card : ℝ) -
          (N : ℝ) / (D : ℝ))|
      ≤ ∑ r ∈ roots D, |((((Finset.Ico N (2 * N)).filter (fun m : ℕ => (m : ZMod D) = r)).card : ℝ) -
          (N : ℝ) / (D : ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ roots D, (1 : ℝ) := by
        refine Finset.sum_le_sum fun r _ => ?_
        obtain ⟨hlo, hhi⟩ := card_zmod_Ico_bounds hDpos r
        have hlo' : ((N / D : ℕ) : ℝ) ≤ (((Finset.Ico N (2 * N)).filter (fun m : ℕ => (m : ZMod D) = r)).card : ℝ) :=
          by exact_mod_cast hlo
        have hhi' : (((Finset.Ico N (2 * N)).filter (fun m : ℕ => (m : ZMod D) = r)).card : ℝ) ≤ ((N / D : ℕ) : ℝ) + 1 :=
          by exact_mod_cast hhi
        have hq1 : ((N / D : ℕ) : ℝ) ≤ (N : ℝ) / (D : ℝ) := by
          rw [le_div_iff₀ (Nat.cast_pos.2 hDpos)]
          exact_mod_cast Nat.div_mul_le_self N D
        have hq2 : (N : ℝ) / (D : ℝ) ≤ ((N / D : ℕ) : ℝ) + 1 := by
          rw [div_le_iff₀ (Nat.cast_pos.2 hDpos)]
          have : N ≤ (N / D + 1) * D := by
            have := Nat.div_add_mod N D
            have := Nat.mod_lt N hDpos
            nlinarith
          exact_mod_cast this
        rw [abs_le]
        constructor <;> linarith
    _ = (3 : ℝ) ^ D.primeFactors.card := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, hroots]; norm_cast

/-! ### Part 4: Selberg Sieve Weights and Main Bound -/

private def Dz (z : ℕ) : Finset ℕ := (Finset.Icc 1 z).filter Good

private lemma mem_Dz {z d : ℕ} : d ∈ Dz z ↔ 1 ≤ d ∧ d ≤ z ∧ Good d := by
  simp [Dz, Finset.mem_Icc, and_assoc]

private noncomputable def Sz (z : ℕ) : ℝ := ∑ r ∈ Dz z, g r

private lemma Sz_pos {z : ℕ} (hz : 1 ≤ z) : 0 < Sz z := by
  unfold Sz
  refine Finset.sum_pos (fun r hr => g_pos (mem_Dz.1 hr).2.2) ⟨1, mem_Dz.2 ⟨le_rfl, hz, good_one⟩⟩

private noncomputable def lam (z d : ℕ) : ℝ :=
  (f d / Sz z) * ∑ m ∈ (Dz z).filter (fun m => d ∣ m), μ (m / d) * μ m * g m

private lemma lam_one {z : ℕ} (hz : 1 ≤ z) : lam z 1 = 1 := by
  unfold lam
  rw [f_one]
  have hfilt : (Dz z).filter (fun m => 1 ∣ m) = Dz z :=
    Finset.filter_true_of_mem fun m _ => one_dvd m
  rw [hfilt]
  have hsum : ∑ m ∈ Dz z, μ (m / 1) * μ m * g m = Sz z := by
    unfold Sz
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Nat.div_one, μ_sq, one_mul]
  rw [hsum, one_div, inv_mul_cancel₀ (Sz_pos hz).ne']

private lemma sum_lam_div_f {z r : ℕ} (hz : 1 ≤ z) (hr : r ∈ Dz z) :
    ∑ d ∈ (Dz z).filter (fun d => r ∣ d), lam z d / f d = μ r * g r / Sz z := by
  have h1 : ∀ d ∈ (Dz z).filter (fun d => r ∣ d),
      lam z d / f d = (1 / Sz z) * ∑ m ∈ (Dz z).filter (fun m => d ∣ m), μ (m / d) * μ m * g m := by
    intro d hd
    have hfd : f d ≠ 0 := (f_pos (mem_Dz.1 (Finset.mem_filter.1 hd).1).2.2).ne'
    unfold lam
    field_simp
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  have hswap : ∑ d ∈ (Dz z).filter (fun d => r ∣ d),
      ∑ m ∈ (Dz z).filter (fun m => d ∣ m), μ (m / d) * μ m * g m =
      ∑ m ∈ (Dz z).filter (fun m => r ∣ m),
        (μ m * g m) * ∑ d ∈ (Dz z).filter (fun d => r ∣ d ∧ d ∣ m), μ (m / d) := by
    trans ∑ d ∈ Dz z, ∑ m ∈ Dz z,
      if r ∣ d ∧ d ∣ m then μ (m / d) * μ m * g m else 0
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with hrd
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp [hrd]
      · simp [hrd]
    · rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs with hrm
      · rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => ?_
        split_ifs <;> ring
      · refine Finset.sum_eq_zero fun d _ => ?_
        split_ifs with h
        · exact absurd (dvd_trans h.1 h.2) hrm
        · rfl
  rw [hswap]
  have hinner : ∀ m ∈ (Dz z).filter (fun m => r ∣ m),
      (μ m * g m) * ∑ d ∈ (Dz z).filter (fun d => r ∣ d ∧ d ∣ m), μ (m / d) =
        if m = r then μ r * g r else 0 := by
    intro m hm
    obtain ⟨hmDz, hrm⟩ := Finset.mem_filter.1 hm
    obtain ⟨_, hmle, hmgood⟩ := mem_Dz.1 hmDz
    obtain ⟨u, rfl⟩ := hrm
    have hu_good : Good u := good_of_dvd hmgood (dvd_mul_left u r)
    have hr_pos : 0 < r := good_pos (mem_Dz.1 hr).2.2
    have hbij : ∑ d ∈ (Dz z).filter (fun d => r ∣ d ∧ d ∣ r * u), μ ((r * u) / d) =
        ∑ t ∈ u.divisors, μ t := by
      refine Finset.sum_bij (fun d _ => (r * u) / d) ?_ ?_ ?_ ?_
      · intro d hd
        obtain ⟨_, hrd, hdmu⟩ := Finset.mem_filter.1 hd
        obtain ⟨k, rfl⟩ := hrd
        rw [Nat.mem_divisors]
        have hk : k ∣ u := (Nat.mul_dvd_mul_iff_left hr_pos).1 hdmu
        have hdiv : (r * u) / (r * k) = u / k := Nat.mul_div_mul_left u k hr_pos
        rw [hdiv]
        exact ⟨Nat.div_dvd_of_dvd hk, hu_good.1.ne_zero⟩
      · intro d₁ hd₁ d₂ hd₂ heq
        obtain ⟨_, _, h1⟩ := Finset.mem_filter.1 hd₁
        obtain ⟨_, _, h2⟩ := Finset.mem_filter.1 hd₂
        have hne : r * u ≠ 0 := hmgood.1.ne_zero
        have hd1_ne : d₁ ≠ 0 := fun h0 => hne (by rw [h0] at h1; exact zero_dvd_iff.1 h1)
        have hd2_ne : d₂ ≠ 0 := fun h0 => hne (by rw [h0] at h2; exact zero_dvd_iff.1 h2)
        have := Nat.div_mul_cancel h1
        have := Nat.div_mul_cancel h2
        rw [heq] at ‹(r * u) / d₁ * d₁ = r * u›
        have hpos : 0 < (r * u) / d₂ := Nat.div_pos (Nat.le_of_dvd (good_pos hmgood) h2) (Nat.pos_of_ne_zero hd2_ne)
        exact Nat.eq_of_mul_eq_mul_left hpos (by linarith)
      · intro t ht
        have htu : t ∣ u := Nat.dvd_of_mem_divisors ht
        have ht_pos : 0 < t := Nat.pos_of_dvd_of_pos htu (good_pos hu_good)
        let d := r * (u / t)
        have hd_dvd : d ∣ r * u := Nat.mul_dvd_mul_left r (Nat.div_dvd_of_dvd htu)
        have hd_good : Good d := good_of_dvd hmgood hd_dvd
        refine ⟨d, Finset.mem_filter.2 ⟨mem_Dz.2 ⟨good_pos hd_good, le_trans (Nat.le_of_dvd (good_pos hmgood) hd_dvd) hmle, hd_good⟩, dvd_mul_right r _, hd_dvd⟩, ?_⟩
        dsimp [d]
        rw [Nat.mul_div_mul_left u (u / t) hr_pos, Nat.div_div_self htu hu_good.1.ne_zero]
      · intro d _; rfl
    rw [hbij, sum_divisors_μ hu_good.1]
    by_cases hu1 : u = 1
    · subst hu1; simp
    · have hru : r * u ≠ r := fun h => hu1 (Nat.eq_of_mul_eq_mul_left hr_pos (by simpa using h))
      simp [hu1, hru]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  have hrmem : r ∈ (Dz z).filter (fun m => r ∣ m) := Finset.mem_filter.2 ⟨hr, dvd_refl r⟩
  simp [hrmem, div_eq_inv_mul]

private lemma abs_lam_le_one {z d : ℕ} (hz : 1 ≤ z) (hd : d ∈ Dz z) :
    |lam z d| ≤ 1 := by
  obtain ⟨_, hdle, hdgood⟩ := mem_Dz.1 hd
  have hSz : 0 < Sz z := Sz_pos hz
  have hfd : 0 < f d := f_pos hdgood
  have hgd : 0 < g d := g_pos hdgood
  -- Rewrite lam z d using m = d * u with Coprime d u
  have hsum_eq : ∑ m ∈ (Dz z).filter (fun m => d ∣ m), μ (m / d) * μ m * g m =
      μ d * g d * ∑ u ∈ (Dz z).filter (fun u => d * u ≤ z ∧ Nat.Coprime d u), g u := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m _ => m / d) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hmDz, hdm⟩ := Finset.mem_filter.1 hm
      obtain ⟨_, hmle, hmgood⟩ := mem_Dz.1 hmDz
      obtain ⟨u, rfl⟩ := hdm
      rw [Nat.mul_div_cancel_left u (good_pos hdgood)]
      have hugood : Good u := good_of_dvd hmgood (dvd_mul_left u d)
      have hcop : Nat.Coprime d u := Nat.coprime_of_squarefree_mul hmgood.1
      exact Finset.mem_filter.2 ⟨mem_Dz.2 ⟨good_pos hugood, le_trans (Nat.le_mul_of_pos_left u (good_pos hdgood)) hmle, hugood⟩, hmle, hcop⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 := Nat.mul_div_cancel' (Finset.mem_filter.1 hm₁).2
      have h2 := Nat.mul_div_cancel' (Finset.mem_filter.1 hm₂).2
      rw [← h1, ← h2, heq]
    · intro u hu
      obtain ⟨huDz, hdu, hcop⟩ := Finset.mem_filter.1 hu
      obtain ⟨_, _, hugood⟩ := mem_Dz.1 huDz
      have hdugood : Good (d * u) := good_mul hdgood hugood hcop
      refine ⟨d * u, Finset.mem_filter.2 ⟨mem_Dz.2 ⟨good_pos hdugood, hdu, hdugood⟩, dvd_mul_right d u⟩,
        Nat.mul_div_cancel_left u (good_pos hdgood)⟩
    · intro m hm
      obtain ⟨hmDz, hdm⟩ := Finset.mem_filter.1 hm
      obtain ⟨_, _, hmgood⟩ := mem_Dz.1 hmDz
      obtain ⟨u, rfl⟩ := hdm
      rw [Nat.mul_div_cancel_left u (good_pos hdgood)]
      have hugood : Good u := good_of_dvd hmgood (dvd_mul_left u d)
      have hcop : Nat.Coprime d u := Nat.coprime_of_squarefree_mul hmgood.1
      rw [μ_mul hdgood hugood hcop, g_mul hdgood hugood hcop]
      have hsq : μ u * μ u = 1 := μ_sq u
      calc μ u * (μ d * μ u) * (g d * g u) = (μ u * μ u) * (μ d * g d * g u) := by ring
        _ = μ d * g d * g u := by rw [hsq, one_mul]
  have hprod_le : (f d * g d) * ∑ u ∈ (Dz z).filter (fun u => d * u ≤ z ∧ Nat.Coprime d u), g u ≤ Sz z := by
    rw [← sum_divisors_g hdgood, Finset.sum_mul_sum]
    unfold Sz
    let U := (Dz z).filter (fun u => d * u ≤ z ∧ Nat.Coprime d u)
    calc ∑ t ∈ d.divisors, ∑ u ∈ U, g t * g u
        = ∑ p ∈ d.divisors ×ˢ U, g (p.1 * p.2) := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun u hu => ?_
          have htd : t ∣ d := Nat.dvd_of_mem_divisors ht
          have htgood : Good t := good_of_dvd hdgood htd
          have hugood : Good u := (mem_Dz.1 (Finset.mem_filter.1 hu).1).2.2
          have hcop : Nat.Coprime t u := (Finset.mem_filter.1 hu).2.2.coprime_dvd_left htd
          exact (g_mul htgood hugood hcop).symm
      _ ≤ ∑ r ∈ Dz z, g r := by
          have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) (d.divisors ×ˢ U : Finset (ℕ × ℕ)) := by
            intro ⟨t₁, u₁⟩ h₁ ⟨t₂, u₂⟩ h₂ heq
            dsimp only at heq
            simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at h₁ h₂
            have ht₁d : t₁ ∣ d := Nat.dvd_of_mem_divisors h₁.1
            have ht₂d : t₂ ∣ d := Nat.dvd_of_mem_divisors h₂.1
            have hcop₁ : Nat.Coprime d u₁ := (Finset.mem_filter.1 h₁.2).2.2
            have hcop₂ : Nat.Coprime d u₂ := (Finset.mem_filter.1 h₂.2).2.2
            have h12 : t₁ ∣ t₂ := (hcop₂.coprime_dvd_left ht₁d).dvd_of_dvd_mul_right (heq ▸ dvd_mul_right t₁ u₁)
            have h21 : t₂ ∣ t₁ := (hcop₁.coprime_dvd_left ht₂d).dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right t₂ u₂)
            have ht : t₁ = t₂ := Nat.dvd_antisymm h12 h21
            subst ht
            have htpos : 0 < t₁ := Nat.pos_of_dvd_of_pos ht₁d (good_pos hdgood)
            exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left htpos heq)
          rw [← Finset.sum_image (f := g) hinj]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun r hr _ => le_of_lt (g_pos (mem_Dz.1 hr).2.2))
          intro r hr
          obtain ⟨⟨t, u⟩, htu, rfl⟩ := Finset.mem_image.1 hr
          rw [Finset.mem_product] at htu
          have htd : t ∣ d := Nat.dvd_of_mem_divisors htu.1
          have htgood : Good t := good_of_dvd hdgood htd
          have huDz : u ∈ Dz z := (Finset.mem_filter.1 htu.2).1
          have hdu : d * u ≤ z := (Finset.mem_filter.1 htu.2).2.1
          have hcop : Nat.Coprime t u := (Finset.mem_filter.1 htu.2).2.2.coprime_dvd_left htd
          have htle : t ≤ d := Nat.le_of_dvd (good_pos hdgood) htd
          have hgood : Good (t * u) := good_mul htgood (mem_Dz.1 huDz).2.2 hcop
          exact mem_Dz.2 ⟨good_pos hgood, le_trans (Nat.mul_le_mul_right u htle) hdu, hgood⟩
  unfold lam
  rw [hsum_eq, abs_mul, abs_div, abs_of_pos hfd, abs_of_pos hSz]
  have hμ1 : |μ d| = 1 := by unfold μ; simp
  have hnn : 0 ≤ ∑ u ∈ (Dz z).filter (fun u => d * u ≤ z ∧ Nat.Coprime d u), g u :=
    Finset.sum_nonneg fun u hu => le_of_lt (g_pos (mem_Dz.1 (Finset.mem_filter.1 hu).1).2.2)
  rw [abs_mul, abs_mul, hμ1, one_mul, abs_of_pos hgd, abs_of_nonneg hnn]
  rw [div_mul_eq_mul_div, div_le_one hSz]
  linarith

private lemma selberg_quad_form {z : ℕ} (hz : 1 ≤ z) :
    ∑ d₁ ∈ Dz z, ∑ d₂ ∈ Dz z, lam z d₁ * lam z d₂ / f (Nat.lcm d₁ d₂) = 1 / Sz z := by
  have hstep1 : ∀ d₁ ∈ Dz z, ∀ d₂ ∈ Dz z,
      lam z d₁ * lam z d₂ / f (Nat.lcm d₁ d₂) =
        ∑ r ∈ Dz z, if r ∣ d₁ ∧ r ∣ d₂ then h r * (lam z d₁ / f d₁) * (lam z d₂ / f d₂) else 0 := by
    intro d₁ hd₁ d₂ hd₂
    have hg1 : Good d₁ := (mem_Dz.1 hd₁).2.2
    have hg2 : Good d₂ := (mem_Dz.1 hd₂).2.2
    have hgcd_good : Good (Nat.gcd d₁ d₂) := good_of_dvd hg1 (Nat.gcd_dvd_left d₁ d₂)
    have hflcm : f (Nat.lcm d₁ d₂) ≠ 0 := (f_pos (good_lcm hg1 hg2)).ne'
    have hf1 : f d₁ ≠ 0 := (f_pos hg1).ne'
    have hf2 : f d₂ ≠ 0 := (f_pos hg2).ne'
    have hrat : lam z d₁ * lam z d₂ / f (Nat.lcm d₁ d₂) =
        f (Nat.gcd d₁ d₂) * ((lam z d₁ / f d₁) * (lam z d₂ / f d₂)) := by
      have hfg := f_lcm_mul_f_gcd hg1 hg2
      field_simp
      calc lam z d₁ * lam z d₂ * f d₁ * f d₂
          = lam z d₁ * lam z d₂ * (f d₁ * f d₂) := by ring
        _ = lam z d₁ * lam z d₂ * (f (Nat.lcm d₁ d₂) * f (Nat.gcd d₁ d₂)) := by rw [← hfg]
        _ = lam z d₁ * lam z d₂ * f (Nat.lcm d₁ d₂) * f (Nat.gcd d₁ d₂) := by ring
    rw [hrat, ← sum_divisors_h hgcd_good, Finset.sum_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun r _ => by ring)
    ext r
    simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff, ne_eq,
      hgcd_good.1.ne_zero, not_false_eq_true, and_true, mem_Dz]
    constructor
    · rintro ⟨hr1, hr2⟩
      have hrg : Good r := good_of_dvd hg1 hr1
      exact ⟨⟨good_pos hrg, le_trans (Nat.le_of_dvd (good_pos hg1) hr1) (mem_Dz.1 hd₁).2.1, hrg⟩, hr1, hr2⟩
    · rintro ⟨_, hr1, hr2⟩
      exact ⟨hr1, hr2⟩
  calc ∑ d₁ ∈ Dz z, ∑ d₂ ∈ Dz z, lam z d₁ * lam z d₂ / f (Nat.lcm d₁ d₂)
      = ∑ d₁ ∈ Dz z, ∑ d₂ ∈ Dz z,
          ∑ r ∈ Dz z, if r ∣ d₁ ∧ r ∣ d₂ then h r * (lam z d₁ / f d₁) * (lam z d₂ / f d₂) else 0 :=
        Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => hstep1 d₁ hd₁ d₂ hd₂
    _ = ∑ r ∈ Dz z, h r * ((∑ d₁ ∈ (Dz z).filter (fun d => r ∣ d), lam z d₁ / f d₁) *
          (∑ d₂ ∈ (Dz z).filter (fun d => r ∣ d), lam z d₂ / f d₂)) := by
        rw [Finset.sum_comm]
        trans ∑ d₂ ∈ Dz z, ∑ r ∈ Dz z, ∑ d₁ ∈ Dz z,
          if r ∣ d₁ ∧ r ∣ d₂ then h r * (lam z d₁ / f d₁) * (lam z d₂ / f d₂) else 0
        · refine Finset.sum_congr rfl fun d₂ _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          trans ∑ d₂ ∈ Dz z, ∑ d₁ ∈ Dz z,
            if r ∣ d₁ ∧ r ∣ d₂ then h r * (lam z d₁ / f d₁) * (lam z d₂ / f d₂) else 0
          · rfl
          · rw [Finset.sum_comm, Finset.sum_filter]
            refine Finset.sum_congr rfl fun d₁ _ => ?_
            split_ifs with h1
            · rw [Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun d₂ _ => ?_
              by_cases h2 : r ∣ d₂
              · simp only [h1, h2, and_self, ite_true]; ring
              · simp only [h1, h2, and_false, ite_false]
            · simp [h1]
    _ = ∑ r ∈ Dz z, h r * ((μ r * g r / Sz z) * (μ r * g r / Sz z)) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [sum_lam_div_f hz hr]
    _ = (1 / (Sz z) ^ 2) * ∑ r ∈ Dz z, g r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hhg : h r * g r = 1 := h_mul_g (mem_Dz.1 hr).2.2
        have hμ : μ r * μ r = 1 := μ_sq r
        have hSz : Sz z ≠ 0 := (Sz_pos hz).ne'
        field_simp
        calc h r * μ r ^ 2 * g r ^ 2 = (h r * g r) * (μ r * μ r) * g r := by ring
          _ = g r := by rw [hhg, hμ, one_mul, one_mul]
    _ = 1 / Sz z := by
        change (1 / (Sz z) ^ 2) * Sz z = 1 / Sz z
        have hSz : Sz z ≠ 0 := (Sz_pos hz).ne'
        field_simp

private lemma selberg_sieve_bound {N z : ℕ} (hN : 2 ≤ N) (hz1 : 1 ≤ z) (hzN : z < N) :
    (((Finset.Ico N (2 * N)).filter
      (fun p : ℕ => p.Prime ∧ (2 * p - 3).Prime ∧ (3 * p - 2).Prime)).card : ℝ) ≤
      (N : ℝ) / Sz z + (z : ℝ) ^ 4 := by
  let Pset := (Finset.Ico N (2 * N)).filter
    (fun p : ℕ => p.Prime ∧ (2 * p - 3).Prime ∧ (3 * p - 2).Prime)
  have h1 : (Pset.card : ℝ) ≤
      ∑ m ∈ Finset.Ico N (2 * N), (∑ d ∈ (Dz z).filter (fun d => d ∣ F m), lam z d) ^ 2 := by
    have hle : ∑ _m ∈ Pset, (1 : ℝ) ≤
        ∑ m ∈ Finset.Ico N (2 * N), (∑ d ∈ (Dz z).filter (fun d => d ∣ F m), lam z d) ^ 2 := by
      calc ∑ _m ∈ Pset, (1 : ℝ)
          ≤ ∑ m ∈ Pset, (∑ d ∈ (Dz z).filter (fun d => d ∣ F m), lam z d) ^ 2 := by
            refine Finset.sum_le_sum fun p hp => ?_
            obtain ⟨hpIco, hp1, hp2, hp3⟩ := Finset.mem_filter.1 hp
            have hpN : N ≤ p := (Finset.mem_Ico.1 hpIco).1
            have hfilt : (Dz z).filter (fun d => d ∣ F p) = {1} := by
              ext d
              simp only [Finset.mem_filter, Finset.mem_singleton]
              constructor
              · rintro ⟨hdDz, hdFp⟩
                by_contra hd1
                obtain ⟨_, hdle, hdgood⟩ := mem_Dz.1 hdDz
                obtain ⟨q, hqprime, hqd⟩ := Nat.exists_prime_and_dvd hd1
                have hqle : q ≤ z := le_trans (Nat.le_of_dvd (good_pos hdgood) hqd) hdle
                have hqFp : q ∣ F p := dvd_trans hqd hdFp
                unfold F at hqFp
                rcases hqprime.dvd_mul.1 hqFp with h12 | h3
                · rcases hqprime.dvd_mul.1 h12 with h1 | h2
                  · have := (Nat.prime_dvd_prime_iff_eq hqprime hp1).1 h1; omega
                  · have := (Nat.prime_dvd_prime_iff_eq hqprime hp2).1 h2; omega
                · have := (Nat.prime_dvd_prime_iff_eq hqprime hp3).1 h3; omega
              · rintro rfl
                exact ⟨mem_Dz.2 ⟨le_rfl, hz1, good_one⟩, one_dvd _⟩
            rw [hfilt, Finset.sum_singleton, lam_one hz1]; norm_num
        _ ≤ ∑ m ∈ Finset.Ico N (2 * N), (∑ d ∈ (Dz z).filter (fun d => d ∣ F m), lam z d) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    simpa using hle
  have hexpand : ∑ m ∈ Finset.Ico N (2 * N), (∑ d ∈ (Dz z).filter (fun d => d ∣ F m), lam z d) ^ 2 =
      ∑ d₁ ∈ Dz z, ∑ d₂ ∈ Dz z,
        lam z d₁ * lam z d₂ * (((Finset.Ico N (2 * N)).filter (fun m => Nat.lcm d₁ d₂ ∣ F m)).card : ℝ) := by
    calc ∑ m ∈ Finset.Ico N (2 * N), (∑ d ∈ (Dz z).filter (fun d => d ∣ F m), lam z d) ^ 2
        = ∑ m ∈ Finset.Ico N (2 * N),
            ∑ d₁ ∈ Dz z, ∑ d₂ ∈ Dz z,
              if Nat.lcm d₁ d₂ ∣ F m then lam z d₁ * lam z d₂ else 0 := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [sq, Finset.sum_mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          split_ifs with h1
          · rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun d₂ _ => ?_
            simp [Nat.lcm_dvd_iff, h1]
          · simp [Nat.lcm_dvd_iff, h1]
      _ = ∑ d₁ ∈ Dz z, ∑ d₂ ∈ Dz z,
            ∑ m ∈ Finset.Ico N (2 * N),
              if Nat.lcm d₁ d₂ ∣ F m then lam z d₁ * lam z d₂ else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_comm
      _ = ∑ d₁ ∈ Dz z, ∑ d₂ ∈ Dz z,
            lam z d₁ * lam z d₂ * (((Finset.Ico N (2 * N)).filter (fun m => Nat.lcm d₁ d₂ ∣ F m)).card : ℝ) := by
          refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hmain_err : ∑ d₁ ∈ Dz z, ∑ d₂ ∈ Dz z,
        lam z d₁ * lam z d₂ * (((Finset.Ico N (2 * N)).filter (fun m => Nat.lcm d₁ d₂ ∣ F m)).card : ℝ) ≤
      (N : ℝ) * (∑ d₁ ∈ Dz z, ∑ d₂ ∈ Dz z, lam z d₁ * lam z d₂ / f (Nat.lcm d₁ d₂)) +
      ∑ d₁ ∈ Dz z, ∑ d₂ ∈ Dz z, |lam z d₁| * |lam z d₂| * (3 : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d₁ hd₁ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d₂ hd₂ => ?_
    have hlcm_good : Good (Nat.lcm d₁ d₂) := good_lcm (mem_Dz.1 hd₁).2.2 (mem_Dz.1 hd₂).2.2
    have happ := card_dvd_F_approx hN hlcm_good
    set C := (((Finset.Ico N (2 * N)).filter (fun m => Nat.lcm d₁ d₂ ∣ F m)).card : ℝ)
    have hdiff : |lam z d₁ * lam z d₂ * (C - (N : ℝ) / f (Nat.lcm d₁ d₂))| ≤
        |lam z d₁| * |lam z d₂| * (3 : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left happ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have hle := le_trans (le_abs_self _) hdiff
    have heq : (N : ℝ) * (lam z d₁ * lam z d₂ / f (Nat.lcm d₁ d₂)) =
        lam z d₁ * lam z d₂ * ((N : ℝ) / f (Nat.lcm d₁ d₂)) := by ring
    linarith
  have herr_le : ∑ d₁ ∈ Dz z, ∑ d₂ ∈ Dz z,
        |lam z d₁| * |lam z d₂| * (3 : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card ≤ (z : ℝ) ^ 4 := by
    calc ∑ d₁ ∈ Dz z, ∑ d₂ ∈ Dz z,
          |lam z d₁| * |lam z d₂| * (3 : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card
        ≤ ∑ d₁ ∈ Dz z, ∑ d₂ ∈ Dz z, (d₁ : ℝ) * (d₂ : ℝ) := by
          refine Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => ?_
          have h1 : |lam z d₁| ≤ 1 := abs_lam_le_one hz1 hd₁
          have h2 : |lam z d₂| ≤ 1 := abs_lam_le_one hz1 hd₂
          have h12 : |lam z d₁| * |lam z d₂| ≤ 1 :=
            mul_le_one₀ h1 (abs_nonneg _) h2
          have hg1 := (mem_Dz.1 hd₁).2.2
          have hg2 := (mem_Dz.1 hd₂).2.2
          have hcard : (Nat.lcm d₁ d₂).primeFactors.card ≤ d₁.primeFactors.card + d₂.primeFactors.card := by
            have hsub : (Nat.lcm d₁ d₂).primeFactors ⊆ d₁.primeFactors ∪ d₂.primeFactors := by
              intro p hp
              rw [Nat.mem_primeFactors] at hp
              rw [Finset.mem_union, Nat.mem_primeFactors, Nat.mem_primeFactors]
              rcases hp.1.dvd_mul.1 (hp.2.1.trans (Nat.lcm_dvd_mul d₁ d₂)) with h | h
              · exact Or.inl ⟨hp.1, h, hg1.1.ne_zero⟩
              · exact Or.inr ⟨hp.1, h, hg2.1.ne_zero⟩
            exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
          have hpow : (3 : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card ≤
              (3 : ℝ) ^ d₁.primeFactors.card * (3 : ℝ) ^ d₂.primeFactors.card := by
            rw [← pow_add]
            exact pow_le_pow_right₀ (by norm_num) hcard
          have hd12 : (3 : ℝ) ^ d₁.primeFactors.card * (3 : ℝ) ^ d₂.primeFactors.card ≤ (d₁ : ℝ) * (d₂ : ℝ) :=
            mul_le_mul (three_pow_omega_le hg1) (three_pow_omega_le hg2) (by positivity) (by positivity)
          calc |lam z d₁| * |lam z d₂| * (3 : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card
              ≤ 1 * ((3 : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card) :=
                mul_le_mul_of_nonneg_right h12 (by positivity)
            _ = (3 : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card := one_mul _
            _ ≤ (d₁ : ℝ) * (d₂ : ℝ) := le_trans hpow hd12
      _ = (∑ d ∈ Dz z, (d : ℝ)) ^ 2 := by rw [sq, Finset.sum_mul_sum]
      _ ≤ ((z : ℝ) ^ 2) ^ 2 := by
          have hsumz : ∑ d ∈ Dz z, (d : ℝ) ≤ (z : ℝ) ^ 2 := by
            calc ∑ d ∈ Dz z, (d : ℝ)
                ≤ ∑ _d ∈ Dz z, (z : ℝ) := Finset.sum_le_sum fun d hd => by exact_mod_cast (mem_Dz.1 hd).2.1
              _ = ((Dz z).card : ℝ) * (z : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (z : ℝ) * (z : ℝ) := by
                  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg z)
                  have hcard : (Dz z).card ≤ (Finset.Icc 1 z).card := Finset.card_le_card (Finset.filter_subset _ _)
                  rw [Nat.card_Icc] at hcard
                  have : (Dz z).card ≤ z := by omega
                  exact_mod_cast this
              _ = (z : ℝ) ^ 2 := by ring
          have hnn : 0 ≤ ∑ d ∈ Dz z, (d : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
          exact pow_le_pow_left₀ hnn hsumz 2
      _ = (z : ℝ) ^ 4 := by ring
  calc (Pset.card : ℝ)
      ≤ ∑ d₁ ∈ Dz z, ∑ d₂ ∈ Dz z,
          lam z d₁ * lam z d₂ * (((Finset.Ico N (2 * N)).filter (fun m => Nat.lcm d₁ d₂ ∣ F m)).card : ℝ) := by
        rw [← hexpand]; exact h1
    _ ≤ (N : ℝ) * (1 / Sz z) + (z : ℝ) ^ 4 := by
        rw [← selberg_quad_form hz1]
        exact add_le_add le_rfl herr_le |> le_trans hmain_err
    _ = (N : ℝ) / Sz z + (z : ℝ) ^ 4 := by ring

/-! ### Part 5: Elementary Lower Bound `Sz (B^3) ≥ (H30 B)^3` -/

private def TB (B : ℕ) : Finset ℕ := (Finset.Icc 1 B).filter (fun m => Nat.Coprime m 30)

private noncomputable def H30 (B : ℕ) : ℝ := ∑ m ∈ TB B, (1 : ℝ) / (m : ℝ)

private def rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

private lemma rad_good {m : ℕ} (hm : 1 ≤ m) (hcop : Nat.Coprime m 30) : Good (rad m) := by
  have hmne : m ≠ 0 := by omega
  have hdvd : rad m ∣ m := by
    unfold rad
    have := Nat.prod_primeFactors_dvd m
    exact this
  refine ⟨?_, hcop.coprime_dvd_left hdvd⟩
  unfold rad
  exact Nat.squarefree_iff_prime_squarefree.2 fun p hp hsq => by
    have hpf : (∏ q ∈ m.primeFactors, q).primeFactors = m.primeFactors :=
      primeFactors_prod_primes (fun q hq => Nat.prime_of_mem_primeFactors hq)
    have hne : ∏ q ∈ m.primeFactors, q ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero
    have hle : 2 ≤ (∏ q ∈ m.primeFactors, q).factorization p :=
      (hp.pow_dvd_iff_le_factorization hne).1 (by rwa [sq])
    have hfac : (∏ q ∈ m.primeFactors, q).factorization p = if p ∈ m.primeFactors then 1 else 0 := by
      rw [Nat.factorization_prod (fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero)]
      simp only [Finsupp.finsetSum_apply]
      have h1 : ∀ q ∈ m.primeFactors, q.factorization p = if q = p then 1 else 0 := by
        intro q hq
        have hqp := Nat.prime_of_mem_primeFactors hq
        rw [hqp.factorization, Finsupp.single_apply]
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
    rw [hfac] at hle
    split_ifs at hle <;> omega

private lemma rad_le {m : ℕ} (hm : 1 ≤ m) : rad m ≤ m :=
  Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)

private lemma rad_primeFactors {m : ℕ} : (rad m).primeFactors = m.primeFactors :=
  primeFactors_prod_primes (fun q hq => Nat.prime_of_mem_primeFactors hq)

private lemma geom_sum_inv_le {p : ℕ} (hp : 2 ≤ p) (B : ℕ) :
    ∑ a ∈ Finset.range (B + 1), ((p : ℝ)⁻¹) ^ a ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hne : (p : ℝ)⁻¹ ≠ 1 := by
    intro h; have : (p : ℝ) = 1 := by field_simp at h; linarith
    linarith
  rw [geom_sum_eq hne]
  have hden : (p : ℝ)⁻¹ - 1 < 0 := by
    have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    linarith
  have hnum : (p : ℝ)⁻¹ ^ (B + 1) - 1 ≥ -1 := by
    have : (0 : ℝ) ≤ (p : ℝ)⁻¹ ^ (B + 1) := by positivity
    linarith
  have h1 : ((p : ℝ)⁻¹ ^ (B + 1) - 1) / ((p : ℝ)⁻¹ - 1) ≤ (-1) / ((p : ℝ)⁻¹ - 1) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right hnum (inv_nonpos.2 (le_of_lt hden))
  have h2 : (-1 : ℝ) / ((p : ℝ)⁻¹ - 1) = (p : ℝ) / ((p : ℝ) - 1) := by
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h1mp : (1 : ℝ) - p ≠ 0 := by linarith
    field_simp; ring
  linarith

private lemma cube_sub_one_le_g {p : ℕ} (hp7 : 7 ≤ p) :
    ((p : ℝ) / ((p : ℝ) - 1)) ^ 3 - 1 ≤ 3 / ((p : ℝ) - 3) := by
  have hp : (7 : ℝ) ≤ p := by exact_mod_cast hp7
  have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have h3 : (0 : ℝ) < (p : ℝ) - 3 := by linarith
  rw [div_pow, sub_le_iff_le_add]
  have hmul : ((p : ℝ) ^ 3 - ((p : ℝ) - 1) ^ 3) * ((p : ℝ) - 3) ≤ 3 * ((p : ℝ) - 1) ^ 3 := by
    nlinarith
  have hdiv : ((p : ℝ) ^ 3 - ((p : ℝ) - 1) ^ 3) / ((p : ℝ) - 1) ^ 3 ≤ 3 / ((p : ℝ) - 3) := by
    rw [div_le_div_iff₀ (pow_pos h1 3) h3]
    exact hmul
  have heq : (p : ℝ) ^ 3 / ((p : ℝ) - 1) ^ 3 - 1 = ((p : ℝ) ^ 3 - ((p : ℝ) - 1) ^ 3) / ((p : ℝ) - 1) ^ 3 := by
    field_simp
  linarith

private lemma H30_cube_le_Sz {B : ℕ} (hB : 1 ≤ B) :
    (H30 B) ^ 3 ≤ Sz (B ^ 3) := by
  classical
  have hcube : (H30 B) ^ 3 = ∑ t ∈ (TB B) ×ˢ ((TB B) ×ˢ (TB B)),
      (1 : ℝ) / ((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) := by
    unfold H30
    rw [pow_three, Finset.sum_mul_sum, Finset.sum_mul_sum]
    simp_rw [Finset.mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    push_cast; ring
  rw [hcube]
  have hmaps : ∀ t ∈ (TB B) ×ˢ ((TB B) ×ˢ (TB B)), rad (t.1 * t.2.1 * t.2.2) ∈ Dz (B ^ 3) := by
    intro ⟨u, v, w⟩ ht
    simp only [Finset.mem_product, TB, Finset.mem_filter, Finset.mem_Icc] at ht
    obtain ⟨⟨⟨hu1, huB⟩, hucop⟩, ⟨⟨hv1, hvB⟩, hvcop⟩, ⟨⟨hw1, hwB⟩, hwcop⟩⟩ := ht
    have hpos : 1 ≤ u * v * w := Nat.mul_pos (Nat.mul_pos hu1 hv1) hw1
    have hle : u * v * w ≤ B ^ 3 := by
      calc u * v * w ≤ B * B * B := Nat.mul_le_mul (Nat.mul_le_mul huB hvB) hwB
        _ = B ^ 3 := by ring
    have hcop : Nat.Coprime (u * v * w) 30 := (hucop.mul_left hvcop).mul_left hwcop
    have hrg : Good (rad (u * v * w)) := rad_good hpos hcop
    exact mem_Dz.2 ⟨good_pos hrg, le_trans (rad_le hpos) hle, hrg⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  unfold Sz
  refine Finset.sum_le_sum fun d hd => ?_
  have hdgood : Good d := (mem_Dz.1 hd).2.2
  let E : Finset (ℕ × ℕ × ℕ) :=
    ((Finset.range (B + 1)) ×ˢ ((Finset.range (B + 1)) ×ˢ (Finset.range (B + 1)))).erase (0, 0, 0)
  let Φ : (ℕ × ℕ × ℕ) → (d.primeFactors → (ℕ × ℕ × ℕ)) :=
    fun t p => (t.1.factorization p.1, t.2.1.factorization p.1, t.2.2.factorization p.1)
  let fib := ((TB B) ×ˢ ((TB B) ×ˢ (TB B))).filter (fun t => rad (t.1 * t.2.1 * t.2.2) = d)
  let box : Finset (d.primeFactors → (ℕ × ℕ × ℕ)) := Fintype.piFinset (fun _ => E)
  have hfib_maps : ∀ t ∈ fib, Φ t ∈ box := by
    intro ⟨u, v, w⟩ ht
    rw [Finset.mem_filter] at ht
    obtain ⟨hmem, hrad⟩ := ht
    simp only [Finset.mem_product, TB, Finset.mem_filter, Finset.mem_Icc] at hmem
    obtain ⟨⟨⟨hu1, huB⟩, _⟩, ⟨⟨hv1, hvB⟩, _⟩, ⟨⟨hw1, hwB⟩, _⟩⟩ := hmem
    rw [Fintype.mem_piFinset]
    intro ⟨p, hp⟩
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hfac_lt : ∀ m : ℕ, 1 ≤ m → m ≤ B → m.factorization p < B + 1 := by
      intro m hm1 hmB
      have hpow : p ^ (m.factorization p) ≤ m :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p)
      have h2 : m.factorization p < 2 ^ (m.factorization p) := Nat.lt_two_pow_self
      have h2p : 2 ^ (m.factorization p) ≤ p ^ (m.factorization p) :=
        Nat.pow_le_pow_left hp_prime.two_le _
      omega
    have hne0 : (u.factorization p, v.factorization p, w.factorization p) ≠ (0, 0, 0) := by
      intro h0
      have hu0 : u.factorization p = 0 := congrArg Prod.fst h0
      have hv0 : v.factorization p = 0 := congrArg (fun x => x.2.1) h0
      have hw0 : w.factorization p = 0 := congrArg (fun x => x.2.2) h0
      have hpf : p ∈ (u * v * w).primeFactors := by
        rw [← rad_primeFactors, hrad]; exact hp
      have hne : (u * v * w).factorization p ≠ 0 :=
        Finsupp.mem_support_iff.1 (by rwa [Nat.support_factorization])
      rw [Nat.factorization_mul (Nat.mul_ne_zero (by omega) (by omega)) (by omega),
          Nat.factorization_mul (by omega) (by omega),
          Finsupp.add_apply, Finsupp.add_apply, hu0, hv0, hw0] at hne
      exact hne rfl
    exact Finset.mem_erase.2 ⟨hne0, Finset.mem_product.2 ⟨Finset.mem_range.2 (hfac_lt u hu1 huB),
      Finset.mem_product.2 ⟨Finset.mem_range.2 (hfac_lt v hv1 hvB),
        Finset.mem_range.2 (hfac_lt w hw1 hwB)⟩⟩⟩
  have hfib_inj : Set.InjOn Φ (fib : Set (ℕ × ℕ × ℕ)) := by
    intro ⟨u₁, v₁, w₁⟩ h₁ ⟨u₂, v₂, w₂⟩ h₂ heq
    have hrecover : ∀ m : ℕ, 1 ≤ m → m.primeFactors ⊆ d.primeFactors →
        m = ∏ p ∈ d.primeFactors, p ^ (m.factorization p) := by
      intro m hm1 hsub
      calc m = ∏ p ∈ m.primeFactors, p ^ (m.factorization p) := by
            have hprod := Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)
            conv_lhs => rw [← hprod, Finsupp.prod, Nat.support_factorization]
        _ = ∏ p ∈ d.primeFactors, p ^ (m.factorization p) := by
            refine Finset.prod_subset hsub fun p _ hpnot => ?_
            have : m.factorization p = 0 := by
              by_contra h
              exact hpnot (Nat.support_factorization m ▸ Finsupp.mem_support_iff.2 h)
            rw [this, pow_zero]
    have hsub_of : ∀ t ∈ fib, t.1.primeFactors ⊆ d.primeFactors ∧
        t.2.1.primeFactors ⊆ d.primeFactors ∧ t.2.2.primeFactors ⊆ d.primeFactors ∧
        1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2 := by
      intro ⟨u, v, w⟩ ht
      rw [Finset.mem_filter] at ht
      obtain ⟨hmem, hrad⟩ := ht
      simp only [Finset.mem_product, TB, Finset.mem_filter, Finset.mem_Icc] at hmem
      obtain ⟨⟨⟨hu1, _⟩, _⟩, ⟨⟨hv1, _⟩, _⟩, ⟨⟨hw1, _⟩, _⟩⟩ := hmem
      have hd_eq : (u * v * w).primeFactors = d.primeFactors := by rw [← rad_primeFactors, hrad]
      refine ⟨?_, ?_, ?_, hu1, hv1, hw1⟩
      · rw [← hd_eq]; exact Nat.primeFactors_mono (dvd_mul_of_dvd_left (dvd_mul_right u v) w) (by positivity)
      · rw [← hd_eq]; exact Nat.primeFactors_mono (dvd_mul_of_dvd_left (dvd_mul_left v u) w) (by positivity)
      · rw [← hd_eq]; exact Nat.primeFactors_mono (dvd_mul_left w (u * v)) (by positivity)
    obtain ⟨hu1s, hv1s, hw1s, hu1p, hv1p, hw1p⟩ := hsub_of _ (Finset.mem_coe.1 h₁)
    obtain ⟨hu2s, hv2s, hw2s, hu2p, hv2p, hw2p⟩ := hsub_of _ (Finset.mem_coe.1 h₂)
    have hpt : ∀ p ∈ d.primeFactors,
        u₁.factorization p = u₂.factorization p ∧
        v₁.factorization p = v₂.factorization p ∧
        w₁.factorization p = w₂.factorization p := by
      intro p hp
      have := congrFun heq ⟨p, hp⟩
      exact ⟨congrArg Prod.fst this, congrArg (fun x => x.2.1) this, congrArg (fun x => x.2.2) this⟩
    have hu : u₁ = u₂ := by
      rw [hrecover u₁ hu1p hu1s, hrecover u₂ hu2p hu2s]
      exact Finset.prod_congr rfl fun p hp => by rw [(hpt p hp).1]
    have hv : v₁ = v₂ := by
      rw [hrecover v₁ hv1p hv1s, hrecover v₂ hv2p hv2s]
      exact Finset.prod_congr rfl fun p hp => by rw [(hpt p hp).2.1]
    have hw : w₁ = w₂ := by
      rw [hrecover w₁ hw1p hw1s, hrecover w₂ hw2p hw2s]
      exact Finset.prod_congr rfl fun p hp => by rw [(hpt p hp).2.2]
    exact Prod.ext hu (Prod.ext hv hw)
  have hval : ∀ t ∈ fib, (1 : ℝ) / ((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) =
      ∏ p : d.primeFactors, ((p.1 : ℝ)⁻¹) ^ ((Φ t p).1 + (Φ t p).2.1 + (Φ t p).2.2) := by
    intro ⟨u, v, w⟩ ht
    rw [Finset.mem_filter] at ht
    obtain ⟨hmem, hrad⟩ := ht
    simp only [Finset.mem_product, TB, Finset.mem_filter, Finset.mem_Icc] at hmem
    obtain ⟨⟨⟨hu1, _⟩, _⟩, ⟨⟨hv1, _⟩, _⟩, ⟨⟨hw1, _⟩, _⟩⟩ := hmem
    have hprod : u * v * w = ∏ p ∈ d.primeFactors, p ^ (u.factorization p + v.factorization p + w.factorization p) := by
      have h1 := Nat.prod_factorization_pow_eq_self (by positivity : u * v * w ≠ 0)
      rw [← h1, Finsupp.prod, Nat.support_factorization, ← rad_primeFactors, hrad]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [Nat.factorization_mul (Nat.mul_ne_zero (by omega) (by omega)) (by omega),
          Nat.factorization_mul (by omega) (by omega),
          Finsupp.add_apply, Finsupp.add_apply]
    rw [hprod, one_div]
    push_cast
    rw [← Finset.prod_inv_distrib, ← Finset.prod_attach]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [inv_pow]
  let W : (d.primeFactors → (ℕ × ℕ × ℕ)) → ℝ :=
    fun c => ∏ p : d.primeFactors, ((p.1 : ℝ)⁻¹) ^ ((c p).1 + (c p).2.1 + (c p).2.2)
  calc ∑ t ∈ fib, (1 : ℝ) / ((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ)
      = ∑ t ∈ fib, W (Φ t) := Finset.sum_congr rfl hval
    _ = ∑ c ∈ fib.image Φ, W c := (Finset.sum_image hfib_inj).symm
    _ ≤ ∑ c ∈ box, W c := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun c _ _ => Finset.prod_nonneg fun p _ => by positivity)
        intro c hc
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hc
        exact hfib_maps t ht
    _ = ∏ p : d.primeFactors, ∑ e ∈ E, ((p.1 : ℝ)⁻¹) ^ (e.1 + e.2.1 + e.2.2) := by
        dsimp [box, W]
        exact (Finset.prod_univ_sum (t := fun _ : d.primeFactors => E)
          (f := fun p e => ((p.1 : ℝ)⁻¹) ^ (e.1 + e.2.1 + e.2.2))).symm
    _ ≤ ∏ p ∈ d.primeFactors, (3 : ℝ) / ((p : ℝ) - 3) := by
        rw [← Finset.prod_attach (s := d.primeFactors) (f := fun p => (3 : ℝ) / ((p : ℝ) - 3))]
        refine Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun e _ => by positivity) (fun p _ => ?_)
        have hp7 : 7 ≤ p.1 := prime_ge_seven hdgood p.2
        have hEsum : ∑ e ∈ E, ((p.1 : ℝ)⁻¹) ^ (e.1 + e.2.1 + e.2.2) =
            (∑ a ∈ Finset.range (B + 1), ((p.1 : ℝ)⁻¹) ^ a) ^ 3 - 1 := by
          dsimp [E]
          have h0mem : (0, 0, 0) ∈ (Finset.range (B + 1)) ×ˢ ((Finset.range (B + 1)) ×ˢ (Finset.range (B + 1))) := by
            simp
          rw [Finset.sum_erase_eq_sub h0mem]
          simp only [add_zero, pow_zero]
          congr 1
          rw [pow_three, Finset.sum_mul_sum, Finset.sum_mul_sum]
          simp_rw [Finset.mul_sum, Finset.sum_product]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
          rw [pow_add, pow_add, mul_assoc]
        rw [hEsum]
        have hgeom := geom_sum_inv_le (by omega : 2 ≤ p.1) B
        have hnn : 0 ≤ ∑ a ∈ Finset.range (B + 1), ((p.1 : ℝ)⁻¹) ^ a :=
          Finset.sum_nonneg fun _ _ => by positivity
        calc (∑ a ∈ Finset.range (B + 1), ((p.1 : ℝ)⁻¹) ^ a) ^ 3 - 1
            ≤ ((p.1 : ℝ) / ((p.1 : ℝ) - 1)) ^ 3 - 1 := sub_le_sub_right (pow_le_pow_left₀ hnn hgeom 3) 1
          _ ≤ 3 / ((p.1 : ℝ) - 3) := cube_sub_one_le_g hp7

/-! ### Part 6: Harmonic Lower Bound and Final Proof -/

private lemma harmonic_dyadic_ge (r : ℕ) :
    (r : ℝ) / 2 ≤ ∑ t ∈ Finset.range (2 ^ r), (1 : ℝ) / ((t : ℝ) + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsplit : Finset.range (2 ^ (r + 1)) =
        Finset.range (2 ^ r) ∪ Finset.Ico (2 ^ r) (2 ^ (r + 1)) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      have : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r)
      omega
    have hdisj : Disjoint (Finset.range (2 ^ r)) (Finset.Ico (2 ^ r) (2 ^ (r + 1))) :=
      Finset.disjoint_left.2 fun x hx1 hx2 => by
        rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hblock : (1 : ℝ) / 2 ≤ ∑ t ∈ (Finset.Ico (2 ^ r) (2 ^ (r + 1)) : Finset ℕ), (1 : ℝ) / ((t : ℝ) + 1) := by
      calc (1 : ℝ) / 2
          = ((2 ^ r : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) := by
            push_cast; rw [pow_succ]; field_simp
        _ = ∑ _t ∈ (Finset.Ico (2 ^ r) (2 ^ (r + 1)) : Finset ℕ), (1 : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ) := by
            rw [Finset.sum_const, Nat.card_Ico, show 2 ^ (r + 1) - 2 ^ r = 2 ^ r by rw [pow_succ]; omega, nsmul_eq_mul]
        _ ≤ ∑ t ∈ (Finset.Ico (2 ^ r) (2 ^ (r + 1)) : Finset ℕ), (1 : ℝ) / ((t : ℝ) + 1) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have htlt : t + 1 ≤ 2 ^ (r + 1) := (Finset.mem_Ico.1 ht).2
            have htpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
            exact one_div_le_one_div_of_le htpos (by exact_mod_cast htlt)
    push_cast
    linarith

private lemma H30_pow2_ge {k : ℕ} (hk : 10 ≤ k) :
    (k : ℝ) / 120 ≤ H30 (2 ^ k) := by
  unfold H30
  let img := (Finset.range (2 ^ (k - 5))).image (fun t => 30 * t + 1)
  have hsub : img ⊆ TB (2 ^ k) := by
    intro m hm
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hm
    rw [Finset.mem_range] at ht
    simp only [TB, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · have hpow : 2 ^ k = 32 * 2 ^ (k - 5) := by
        have hk5 : k = (k - 5) + 5 := by omega
        conv_lhs => rw [hk5, pow_add]
        ring
      omega
    · rw [Nat.coprime_comm]
      exact (Nat.coprime_mul_left_add_right 30 1 t).2 (Nat.coprime_one_right 30)
  have hinj : Set.InjOn (fun t : ℕ => 30 * t + 1) (Finset.range (2 ^ (k - 5)) : Set ℕ) := by
    intro a _ b _ h; dsimp only at h; omega
  calc (k : ℝ) / 120
      ≤ ((k - 5 : ℕ) : ℝ) / 60 := by
        have hk' : ((k - 5 : ℕ) : ℝ) = (k : ℝ) - 5 := Nat.cast_sub (by omega)
        rw [hk']
        have hk10 : (10 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
    _ = (1 / 30 : ℝ) * (((k - 5 : ℕ) : ℝ) / 2) := by ring
    _ ≤ (1 / 30 : ℝ) * ∑ t ∈ Finset.range (2 ^ (k - 5)), (1 : ℝ) / ((t : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (harmonic_dyadic_ge (k - 5)) (by norm_num)
    _ = ∑ t ∈ Finset.range (2 ^ (k - 5)), (1 : ℝ) / (30 * ((t : ℝ) + 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by
          have ht : (t : ℝ) + 1 ≠ 0 := by positivity
          field_simp
    _ ≤ ∑ t ∈ Finset.range (2 ^ (k - 5)), (1 : ℝ) / ((30 * t + 1 : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun t _ => ?_
        have hpos : (0 : ℝ) < ((30 * t + 1 : ℕ) : ℝ) := by positivity
        refine one_div_le_one_div_of_le hpos ?_
        push_cast; linarith
    _ = ∑ m ∈ img, (1 : ℝ) / (m : ℝ) := (Finset.sum_image (f := fun m : ℕ => (1 : ℝ) / (m : ℝ)) hinj).symm
    _ ≤ ∑ m ∈ TB (2 ^ k), (1 : ℝ) / (m : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

private lemma n_cube_le_two_pow_half {n : ℕ} (hn : 240 ≤ n) :
    n ^ 3 ≤ 2 ^ (n / 2) := by
  have haux : ∀ m : ℕ, 15 ≤ m → (2 * m + 1) ^ 3 ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hge : 31 ≤ 2 * m + 1 := by omega
      have h1 : (2 * (m + 1) + 1) ^ 3 ≤ 2 * (2 * m + 1) ^ 3 := by
        have hstep : 6 * (2 * m + 1) ^ 2 + 12 * (2 * m + 1) + 8 ≤ (2 * m + 1) ^ 3 := by
          have ha : 31 * (2 * m + 1) ^ 2 ≤ (2 * m + 1) ^ 3 := by
            calc 31 * (2 * m + 1) ^ 2 ≤ (2 * m + 1) * (2 * m + 1) ^ 2 := Nat.mul_le_mul_right _ hge
              _ = (2 * m + 1) ^ 3 := by ring
          have hb : 12 * (2 * m + 1) ≤ (2 * m + 1) ^ 2 := by
            rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
          have hc : 8 ≤ (2 * m + 1) ^ 2 := by nlinarith
          omega
        have hexp : (2 * (m + 1) + 1) ^ 3 = (2 * m + 1) ^ 3 + 6 * (2 * m + 1) ^ 2 + 12 * (2 * m + 1) + 8 := by ring
        omega
      calc (2 * (m + 1) + 1) ^ 3 ≤ 2 * (2 * m + 1) ^ 3 := h1
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1) := by ring
  have hm : 15 ≤ n / 2 := by omega
  have hle : n ≤ 2 * (n / 2) + 1 := by omega
  calc n ^ 3 ≤ (2 * (n / 2) + 1) ^ 3 := Nat.pow_le_pow_left hle 3
    _ ≤ 2 ^ (n / 2) := haux (n / 2) hm

private theorem main_proof : OMA.R_oeis_a172287_R1.H2 := by
  refine ⟨3240 ^ 3 + 240 ^ 3 + 1, fun n => ?_⟩
  by_cases hn : n < 240
  · have hcard : ((Finset.Ico (2 ^ n) (2 ^ (n + 1))).filter
        (fun p : ℕ => p.Prime ∧ (2 * p - 3).Prime ∧ (3 * p - 2).Prime)).card ≤ 2 ^ n := by
      calc ((Finset.Ico (2 ^ n) (2 ^ (n + 1))).filter _).card
          ≤ (Finset.Ico (2 ^ n) (2 ^ (n + 1))).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 ^ n := by rw [Nat.card_Ico, pow_succ]; omega
    have hn3 : n ^ 3 ≤ 3240 ^ 3 + 240 ^ 3 + 1 := by
      have : n ^ 3 ≤ 240 ^ 3 := Nat.pow_le_pow_left (le_of_lt hn) 3
      omega
    exact Nat.mul_le_mul hn3 hcard
  · have hn : 240 ≤ n := Nat.le_of_not_lt hn
    set k := n / 24
    have hk10 : 10 ≤ k := by omega
    have hnk : n ≤ 27 * k := by omega
    set B := 2 ^ k
    set z := B ^ 3
    have hB1 : 1 ≤ B := Nat.one_le_two_pow
    have hz1 : 1 ≤ z := one_le_pow₀ hB1
    have hN2 : 2 ≤ 2 ^ n := by
      have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this
    have hzN : z < 2 ^ n := by
      have h3k : 3 * k < n := by omega
      have : z = 2 ^ (3 * k) := by dsimp [z, B]; rw [← pow_mul, mul_comm]
      rw [this]
      exact Nat.pow_lt_pow_right (by norm_num) h3k
    have hsieve := selberg_sieve_bound hN2 hz1 hzN
    have hSz_ge : ((n : ℝ) / 3240) ^ 3 ≤ Sz z := by
      have h1 : (n : ℝ) / 3240 ≤ H30 B := by
        have hnk' : (n : ℝ) ≤ 27 * (k : ℝ) := by exact_mod_cast hnk
        have hH := H30_pow2_ge hk10
        linarith
      exact le_trans (pow_le_pow_left₀ (by positivity) h1 3) (H30_cube_le_Sz hB1)
    have hSz_pos : 0 < ((n : ℝ) / 3240) ^ 3 := by
      have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      positivity
    have hdiv : ((2 ^ n : ℕ) : ℝ) / Sz z ≤ ((2 ^ n : ℕ) : ℝ) / ((n : ℝ) / 3240) ^ 3 :=
      div_le_div_of_nonneg_left (by positivity) hSz_pos hSz_ge
    have hz4_le : z ^ 4 ≤ 2 ^ (n / 2) := by
      have h12k : 12 * k ≤ n / 2 := by omega
      have : z ^ 4 = 2 ^ (12 * k) := by dsimp [z, B]; rw [← pow_mul, ← pow_mul]; ring_nf
      rw [this]
      exact Nat.pow_le_pow_right (by norm_num) h12k
    have herr : (n : ℝ) ^ 3 * (z : ℝ) ^ 4 ≤ ((2 ^ n : ℕ) : ℝ) := by
      have hnat : n ^ 3 * z ^ 4 ≤ 2 ^ n := by
        calc n ^ 3 * z ^ 4 ≤ 2 ^ (n / 2) * 2 ^ (n / 2) :=
              Nat.mul_le_mul (n_cube_le_two_pow_half hn) hz4_le
          _ = 2 ^ (n / 2 + n / 2) := (pow_add 2 _ _).symm
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast hnat
    have hreal : ((n ^ 3 * ((Finset.Ico (2 ^ n) (2 ^ (n + 1))).filter
        (fun p : ℕ => p.Prime ∧ (2 * p - 3).Prime ∧ (3 * p - 2).Prime)).card : ℕ) : ℝ) ≤
        (((3240 ^ 3 + 240 ^ 3 + 1) * 2 ^ n : ℕ) : ℝ) := by
      push_cast
      have hmul := mul_le_mul_of_nonneg_left (le_trans hsieve (add_le_add hdiv le_rfl))
        (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 3)
      have hmain_term : (n : ℝ) ^ 3 * ((2 : ℝ) ^ n / ((n : ℝ) / 3240) ^ 3) = 3240 ^ 3 * (2 : ℝ) ^ n := by
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        field_simp
      have h2n : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; rfl
      rw [h2n] at hmul herr
      rw [show 2 ^ (n + 1) = 2 * 2 ^ n by ring]
      linarith [mul_add ((n : ℝ) ^ 3) ((2 : ℝ) ^ n / ((n : ℝ) / 3240) ^ 3) ((z : ℝ) ^ 4)]
    exact_mod_cast hreal

end Proof_oeis_a172287_R1_H2


theorem OMA.solution : OMA.R_oeis_a172287_R1.H2 := Proof_oeis_a172287_R1_H2.main_proof
