import OMAReductions.R_arxiv_2106_00335_R1

-- Credit: @dynamicwebpaige

/-!
# Strong n-Massey Vanishing for Abelian 1-Cyclotomic Oriented Groups (arXiv:2106.00335, R1.H1)

We prove `OMA.R_arxiv_2106_00335_R1.H1`: for every prime `p`, every abelian group `G` equipped
with a torsion-free 1-cyclotomic orientation `θ : G →* ℤ_[p]ˣ`, and every `n ≥ 3`, the group `G`
satisfies the strong `n`-Massey vanishing property `StrongMasseyVanishing p n G`.

The proof proceeds in four modular stages:
1. **Consecutive linear dependence** (`proportional_of_cupProductVanishes`): over an abelian group,
   vanishing of the cup product `α ⌣ β` forces `α g * β h = α h * β g`, so whenever `α ≠ 0`, `β`
   is a `ZMod p`-scalar multiple of `α`.
2. **Abelian Kummerian untwisted lift** (`exists_untwisted_lift`): every continuous character
   `χ : G → ZMod p` lifts to a continuous untwisted homomorphism `φ : G → ZMod (p ^ r)` for every
   `r ≥ 1`. When `θ a = 1` on a point with `χ a ≠ 0`, commutativity forces `θ ≡ 1 (mod p^r)` so
   the twisted 1-cocycle is already untwisted; when `θ a ≠ 1`, the torsion-free condition gives
   `m = v_p(θ a - 1) ≥ 1` (and `m ≥ 2` when `p = 2`), and a `p`-adic lifting-the-exponent
   discrete logarithm pulls `θ mod p^(m+r)` back to a continuous untwisted lift of `χ`.
3. **Freshman's dream unipotent representation** (`massey_of_proportional`): for any strictly
   upper-triangular matrix `N` over `ZMod p` of size `d × d`, `N ^ d = 0` and
   `(1 + N) ^ (p ^ d) = 1 + N ^ (p ^ d) = 1`, so `g ↦ (1 + N) ^ (φ g).val` defines a continuous
   unipotent upper-triangular representation realizing any proportional tuple of characters.
4. **Block-diagonal assembly** (`massey_of_abelian`): strong induction on `n` splits across any
   zero character using block-diagonal matrices, reducing to the all-nonzero proportional case.
-/

namespace OMA.P_arxiv_2106_00335_R1_H1

open OMA.S_arxiv_2106_00335

/-! ### Stage 1: Consecutive characters are linearly dependent -/

private lemma proportional_of_cupProductVanishes {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [TopologicalSpace G]
    (hab : ∀ g h : G, g * h = h * g) {α β : G → ZMod p}
    (hα : α ≠ 0) (hcup : CupProductVanishes p α β) :
    ∃ c : ZMod p, ∀ g : G, β g = c * α g := by
  have hex : ∃ a : G, α a ≠ 0 := by
    by_contra h
    push Not at h
    exact hα (funext h)
  obtain ⟨a, ha⟩ := hex
  obtain ⟨f, _, hf⟩ := hcup
  refine ⟨β a * (α a)⁻¹, fun g => ?_⟩
  have hsym : α a * β g = α g * β a := by
    rw [hf a g, hf g a, add_comm (f a) (f g), hab a g]
  calc β g = (α a)⁻¹ * (α a * β g) := (inv_mul_cancel_left₀ ha (β g)).symm
    _ = (α a)⁻¹ * (α g * β a) := by rw [hsym]
    _ = β a * (α a)⁻¹ * α g := by ring

/-! ### Stage 2: Lifting the exponent and abelian Kummerian untwisted lifting -/

private lemma continuous_toZModPow {p : ℕ} [hp : Fact p.Prime] (k : ℕ) :
    Continuous (PadicInt.toZModPow k : ℤ_[p] → ZMod (p ^ k)) := by
  rw [continuous_def]
  intro s _
  rw [Metric.isOpen_iff]
  intro x hx
  refine ⟨(p : ℝ) ^ (-(k : ℤ)), zpow_pos (mod_cast hp.out.pos) _, fun x' hx' => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hx'
  have hmem : x' - x ∈ Ideal.span {(p : ℤ_[p]) ^ k} :=
    (PadicInt.norm_le_pow_iff_mem_span_pow (x' - x) k).mp (le_of_lt hx')
  rw [← PadicInt.ker_toZModPow k, RingHom.mem_ker, map_sub, sub_eq_zero] at hmem
  show PadicInt.toZModPow k x' ∈ s
  rw [hmem]
  exact hx

private lemma isUnit_of_val_cast_ne_zero {p k : ℕ} [hp : Fact p.Prime]
    {x : ZMod (p ^ k)} (hx : (x.val : ZMod p) ≠ 0) : IsUnit x := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero (p ^ k) := NeZero.pow
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
  refine Nat.Coprime.pow_right k ?_
  rw [Nat.coprime_comm, hp.out.coprime_iff_not_dvd]
  intro hdvd
  exact hx ((ZMod.natCast_eq_zero_iff x.val p).mpr hdvd)

private lemma kummerian_top {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    {θ : G →* ℤ_[p]ˣ} (hcyc : IsOneCyclotomic p θ)
    {χ : G → ZMod p} (hχ : IsCharacter p χ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ c : G → ZMod (p ^ k), Continuous c ∧
      (∀ g h : G, c (g * h) = c g + PadicInt.toZModPow k (θ g : ℤ_[p]) * c h) ∧
      ∀ g : G, ((c g).val : ZMod p) = χ g := by
  have htop : IsClosed ((⊤ : Subgroup G) : Set G) := by
    simp
  obtain ⟨c', hc'_cont, hc'_coc, hc'_red⟩ :=
    hcyc ⊤ htop k hk (fun x : (⊤ : Subgroup G) => χ x.1)
      (hχ.1.comp continuous_subtype_val) (fun a b => hχ.2 a.1 b.1)
  refine ⟨fun g => c' ⟨g, Subgroup.mem_top g⟩,
    hc'_cont.comp (continuous_id.subtype_mk fun g => Subgroup.mem_top g),
    fun g h => hc'_coc ⟨g, Subgroup.mem_top g⟩ ⟨h, Subgroup.mem_top h⟩,
    fun g => hc'_red ⟨g, Subgroup.mem_top g⟩⟩

private lemma one_add_pow_prime_pow {p m : ℕ} [hp : Fact p.Prime]
    (hm1 : 1 ≤ m) (hm2 : p = 2 → 2 ≤ m) :
    ∀ s : ℕ, ∃ u : ℕ, p.Coprime u ∧ (1 + p ^ m) ^ (p ^ s) = 1 + p ^ (m + s) * u := by
  intro s
  induction s with
  | zero =>
    exact ⟨1, Nat.coprime_one_right p, by simp⟩
  | succ s ih =>
    obtain ⟨u, hu, hpow⟩ := ih
    set k : ℕ := m + s
    have hk1 : 1 ≤ k := by omega
    have hk2 : p = 2 → 2 ≤ k := fun hp2 => by have := hm2 hp2; omega
    have hp2 : 2 ≤ p := hp.out.two_le
    have hstep : (1 + p ^ m) ^ (p ^ (s + 1)) = (p ^ k * u + 1) ^ p := by
      rw [pow_succ, pow_mul, hpow, add_comm]
    let f : ℕ → ℕ := fun j => (p ^ k * u) ^ j * 1 ^ (p - j) * p.choose j
    have hsplit : ∑ j ∈ Finset.range (p + 1), f j =
        (∑ j ∈ Finset.range (p - 1), f (j + 2)) + f 1 + f 0 := by
      rw [Finset.sum_range_succ']
      have hp_eq : p = (p - 1) + 1 := by omega
      conv_lhs => arg 1; rw [hp_eq]
      rw [Finset.sum_range_succ']
    have hsum_eq : (1 + p ^ m) ^ (p ^ (s + 1)) =
        (∑ j ∈ Finset.range (p - 1), f (j + 2)) + f 1 + f 0 := by
      rw [hstep, add_pow]
      exact hsplit
    have hf0 : f 0 = 1 := by simp [f]
    have hf1 : f 1 = p ^ (k + 1) * u := by
      simp only [f, one_pow, mul_one, Nat.choose_one_right, pow_succ]
      ring
    have hdvd_sum : p ^ (k + 2) ∣ ∑ j ∈ Finset.range (p - 1), f (j + 2) := by
      apply Finset.dvd_sum
      intro j hj
      have hjlt : j < p - 1 := Finset.mem_range.mp hj
      set i : ℕ := j + 2
      have hi2 : 2 ≤ i := by omega
      have hip : i ≤ p := by omega
      have hfi : f i = p ^ (k * i) * u ^ i * p.choose i := by
        simp only [f, one_pow, mul_one, mul_pow, ← pow_mul]
      rw [hfi]
      by_cases hilt : i < p
      · have hch : p ∣ p.choose i := hp.out.dvd_choose_self (by omega) hilt
        have hexp : k + 1 ≤ k * i := by nlinarith
        have hpk : p ^ (k + 1) ∣ p ^ (k * i) := pow_dvd_pow p hexp
        have hprod : p ^ (k + 1) * p ∣ p ^ (k * i) * p.choose i := mul_dvd_mul hpk hch
        rw [← pow_succ] at hprod
        have hmul : p ^ (k + 2) ∣ p ^ (k * i) * p.choose i * u ^ i := dvd_mul_of_dvd_left hprod _
        simpa [mul_assoc, mul_comm, mul_left_comm] using hmul
      · have hieq : i = p := by omega
        have hexp : k + 2 ≤ k * i := by
          rw [hieq]
          by_cases hpeq2 : p = 2
          · have := hk2 hpeq2
            subst hpeq2
            omega
          · have hp3 : 3 ≤ p := by omega
            nlinarith
        have hpk : p ^ (k + 2) ∣ p ^ (k * i) := pow_dvd_pow p hexp
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpk _) _
    obtain ⟨W, hW⟩ := hdvd_sum
    refine ⟨u + p * W, ?_, ?_⟩
    · rw [hp.out.coprime_iff_not_dvd]
      intro hdvd
      have hpu : p ∣ u := (Nat.dvd_add_left (dvd_mul_right p W)).mp hdvd
      exact (hp.out.coprime_iff_not_dvd.mp hu) hpu
    · rw [hsum_eq, hW, hf1, hf0]
      have hms : m + (s + 1) = k + 1 := by omega
      rw [hms]
      have hpow2 : p ^ (k + 2) = p ^ (k + 1) * p := pow_succ p (k + 1)
      rw [hpow2]
      ring

private lemma one_add_pow_expansion (p m n : ℕ) :
    ∃ q : ℕ, (1 + p ^ m) ^ n = 1 + p ^ m * n + p ^ (2 * m) * q := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨n + q + q * p ^ m, ?_⟩
    rw [pow_succ, hq]
    have h2m : p ^ (2 * m) = p ^ m * p ^ m := by rw [two_mul, pow_add]
    rw [h2m]
    ring

private lemma one_add_pow_zmod_form {p m r : ℕ} (n : ℕ) :
    ∃ w : ZMod (p ^ (m + r)),
      (1 + (p ^ m : ZMod (p ^ (m + r)))) ^ n = 1 + (p ^ m : ZMod (p ^ (m + r))) * w := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w + 1 + (p ^ m : ZMod (p ^ (m + r))) * w, ?_⟩
    rw [pow_succ, hw]
    ring

private lemma lte_discrete_log_props {p m r : ℕ} [hp : Fact p.Prime]
    (hm1 : 1 ≤ m) (hm2 : p = 2 → 2 ≤ m) (hr : 1 ≤ r) :
    let expPow : ZMod (p ^ r) → ZMod (p ^ (m + r)) :=
      fun t => (1 + (p ^ m : ZMod (p ^ (m + r)))) ^ t.val
    (∀ t₁ t₂ : ZMod (p ^ r), expPow (t₁ + t₂) = expPow t₁ * expPow t₂) ∧
    Function.Injective expPow ∧
    (∀ w : ZMod (p ^ (m + r)),
      ∃ t : ZMod (p ^ r), expPow t = 1 + (p ^ m : ZMod (p ^ (m + r))) * w) ∧
    (∀ (t : ZMod (p ^ r)) (w : ZMod (p ^ (m + r))),
      expPow t = 1 + (p ^ m : ZMod (p ^ (m + r))) * w →
      (t.val : ZMod p) = (w.val : ZMod p)) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero (p ^ r) := NeZero.pow
  have : NeZero (p ^ (m + r)) := NeZero.pow
  set b : ZMod (p ^ (m + r)) := 1 + (p ^ m : ZMod (p ^ (m + r)))
  let expPow : ZMod (p ^ r) → ZMod (p ^ (m + r)) := fun t => b ^ t.val
  have hb_pow : b ^ (p ^ r) = 1 := by
    obtain ⟨u, _, hu⟩ := one_add_pow_prime_pow hm1 hm2 r
    have hcast : (((1 + p ^ m) ^ (p ^ r) : ℕ) : ZMod (p ^ (m + r))) =
        ((1 + p ^ (m + r) * u : ℕ) : ZMod (p ^ (m + r))) := congrArg Nat.cast hu
    simpa [b, ZMod.natCast_self] using hcast
  have hexp_add : ∀ t₁ t₂ : ZMod (p ^ r), expPow (t₁ + t₂) = expPow t₁ * expPow t₂ := by
    intro t₁ t₂
    dsimp only [expPow]
    rw [← pow_add, ZMod.val_add]
    set q : ℕ := (t₁.val + t₂.val) / p ^ r
    have hdiv : (t₁.val + t₂.val) % p ^ r + p ^ r * q = t₁.val + t₂.val :=
      Nat.mod_add_div (t₁.val + t₂.val) (p ^ r)
    conv_rhs => rw [← hdiv]
    rw [pow_add b, pow_mul, hb_pow, one_pow, mul_one]
  have hord : orderOf b = p ^ r := by
    have hdvd : orderOf b ∣ p ^ r := orderOf_dvd_of_pow_eq_one hb_pow
    obtain ⟨s, hsr, hs⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
    by_contra hne
    have hslt : s < r := lt_of_le_of_ne hsr (fun h => hne (by rw [hs, h]))
    have hsle : s ≤ r - 1 := by omega
    have hpow_prev : b ^ (p ^ (r - 1)) = 1 := by
      rw [← orderOf_dvd_iff_pow_eq_one, hs]
      exact pow_dvd_pow p hsle
    obtain ⟨u, hu_cop, hu_eq⟩ := one_add_pow_prime_pow hm1 hm2 (r - 1)
    have hcast : b ^ (p ^ (r - 1)) =
        1 + ((p ^ (m + (r - 1)) * u : ℕ) : ZMod (p ^ (m + r))) := by
      have h1 : (((1 + p ^ m) ^ (p ^ (r - 1)) : ℕ) : ZMod (p ^ (m + r))) =
          ((1 + p ^ (m + (r - 1)) * u : ℕ) : ZMod (p ^ (m + r))) := congrArg Nat.cast hu_eq
      simpa [b] using h1
    rw [hpow_prev] at hcast
    have hzero : ((p ^ (m + (r - 1)) * u : ℕ) : ZMod (p ^ (m + r))) = 0 := by
      have := congrArg (fun z : ZMod (p ^ (m + r)) => z - 1) hcast.symm
      simpa using this
    have hdvd_mr : p ^ (m + r) ∣ p ^ (m + (r - 1)) * u :=
      (ZMod.natCast_eq_zero_iff _ _).mp hzero
    have hmr_eq : m + r = (m + (r - 1)) + 1 := by omega
    rw [hmr_eq, pow_succ] at hdvd_mr
    have hpu : p ∣ u := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hp.out.pos) hdvd_mr
    exact (hp.out.coprime_iff_not_dvd.mp hu_cop) hpu
  have hexp_eq_one : ∀ t : ZMod (p ^ r), expPow t = 1 → t = 0 := by
    intro t ht
    have hdvd0 : orderOf b ∣ t.val := orderOf_dvd_of_pow_eq_one ht
    have hdvd : p ^ r ∣ t.val := by
      rw [hord] at hdvd0
      exact hdvd0
    have hval0 : t.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt t)
    exact (ZMod.val_eq_zero t).mp hval0
  have hexp_inj : Function.Injective expPow := by
    intro t₁ t₂ h
    have hinv : expPow t₂ * expPow (-t₂) = 1 := by
      rw [← hexp_add, add_neg_cancel]
      simp [expPow]
    have hsub : expPow (t₁ + (-t₂)) = 1 := by
      rw [hexp_add, h, hinv]
    have h0 : t₁ + (-t₂) = 0 := hexp_eq_one (t₁ + (-t₂)) hsub
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)
  have hexp_surj : ∀ w : ZMod (p ^ (m + r)),
      ∃ t : ZMod (p ^ r), expPow t = 1 + (p ^ m : ZMod (p ^ (m + r))) * w := by
    let lin : ZMod (p ^ r) → ZMod (p ^ (m + r)) :=
      fun y => 1 + (p ^ m : ZMod (p ^ (m + r))) * (y.val : ZMod (p ^ (m + r)))
    have hmem_lin : ∀ w : ZMod (p ^ (m + r)),
        1 + (p ^ m : ZMod (p ^ (m + r))) * w ∈ Finset.univ.image lin := by
      intro w
      refine Finset.mem_image.mpr ⟨(w.val : ZMod (p ^ r)), Finset.mem_univ _, ?_⟩
      dsimp only [lin]
      congr 1
      have hmod : (w.val : ZMod (p ^ r)).val = w.val % p ^ r := ZMod.val_natCast (n := p ^ r) w.val
      rw [hmod]
      have hdiv : w.val % p ^ r + p ^ r * (w.val / p ^ r) = w.val := Nat.mod_add_div w.val (p ^ r)
      have hw : w = ((w.val % p ^ r + p ^ r * (w.val / p ^ r) : ℕ) : ZMod (p ^ (m + r))) := by
        rw [hdiv, ZMod.natCast_zmod_val]
      conv_rhs => rw [hw]
      push_cast
      rw [mul_add, ← mul_assoc, ← pow_add]
      have hpmr : ((p : ZMod (p ^ (m + r))) ^ (m + r)) = 0 := by
        exact_mod_cast ZMod.natCast_self (p ^ (m + r))
      rw [hpmr, zero_mul, add_zero]
    have hsub_img : Finset.univ.image expPow ⊆ Finset.univ.image lin := by
      intro z hz
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨w, hw⟩ := one_add_pow_zmod_form (p := p) (m := m) (r := r) t.val
      change b ^ t.val ∈ Finset.univ.image lin
      rw [show b ^ t.val = 1 + (p ^ m : ZMod (p ^ (m + r))) * w from hw]
      exact hmem_lin w
    have hcard_exp : (Finset.univ.image expPow).card = (Finset.univ : Finset (ZMod (p ^ r))).card :=
      Finset.card_image_of_injective Finset.univ hexp_inj
    have hcard_lin : (Finset.univ.image lin).card ≤ (Finset.univ : Finset (ZMod (p ^ r))).card :=
      Finset.card_image_le
    have himg_eq : Finset.univ.image expPow = Finset.univ.image lin :=
      Finset.eq_of_subset_of_card_le hsub_img (by omega)
    intro w
    have hw_mem : 1 + (p ^ m : ZMod (p ^ (m + r))) * w ∈ Finset.univ.image expPow :=
      himg_eq ▸ hmem_lin w
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hw_mem
    exact ⟨t, ht⟩
  have hexp_mod_p : ∀ (t : ZMod (p ^ r)) (w : ZMod (p ^ (m + r))),
      expPow t = 1 + (p ^ m : ZMod (p ^ (m + r))) * w →
      (t.val : ZMod p) = (w.val : ZMod p) := by
    intro t w htw
    have hnat : (((1 + p ^ m) ^ t.val : ℕ) : ZMod (p ^ (m + r))) =
        ((1 + p ^ m * w.val : ℕ) : ZMod (p ^ (m + r))) := by
      have h1 : (((1 + p ^ m) ^ t.val : ℕ) : ZMod (p ^ (m + r))) = expPow t := by
        simp [expPow, b]
      rw [h1, htw]
      push_cast
      rw [ZMod.natCast_zmod_val]
    have hmod_mr : (1 + p ^ m) ^ t.val ≡ 1 + p ^ m * w.val [MOD p ^ (m + r)] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp hnat
    have hmod_m1 : (1 + p ^ m) ^ t.val ≡ 1 + p ^ m * w.val [MOD p ^ (m + 1)] :=
      hmod_mr.of_dvd (pow_dvd_pow p (by omega))
    obtain ⟨q, hq⟩ := one_add_pow_expansion p m t.val
    rw [hq] at hmod_m1
    have hq_mod : 1 + p ^ m * t.val + p ^ (2 * m) * q ≡ 1 + p ^ m * t.val [MOD p ^ (m + 1)] := by
      have hdvd2 : p ^ (m + 1) ∣ p ^ (2 * m) * q :=
        dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) q
      simpa using (Nat.ModEq.add_left (1 + p ^ m * t.val) (Nat.modEq_zero_iff_dvd.mpr hdvd2))
    have hlin_mod : 1 + p ^ m * t.val ≡ 1 + p ^ m * w.val [MOD p ^ (m + 1)] :=
      hq_mod.symm.trans hmod_m1
    have hint_mod : ((1 + p ^ m * t.val : ℕ) : ℤ) ≡ ((1 + p ^ m * w.val : ℕ) : ℤ)
        [ZMOD ((p ^ (m + 1) : ℕ) : ℤ)] :=
      Int.natCast_modEq_iff.mpr hlin_mod
    have hdvd_int : ((p ^ (m + 1) : ℕ) : ℤ) ∣
        ((1 + p ^ m * w.val : ℕ) : ℤ) - ((1 + p ^ m * t.val : ℕ) : ℤ) :=
      Int.modEq_iff_dvd.mp hint_mod
    have hsimp_dvd : ((p ^ m : ℕ) : ℤ) * (p : ℤ) ∣
        ((p ^ m : ℕ) : ℤ) * ((w.val : ℤ) - (t.val : ℤ)) := by
      convert hdvd_int using 1
      · push_cast
        rw [pow_succ]
      · push_cast
        ring
    have hpm_ne : ((p ^ m : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (Nat.pow_pos hp.out.pos).ne'
    have hp_dvd : (p : ℤ) ∣ (w.val : ℤ) - (t.val : ℤ) :=
      (mul_dvd_mul_iff_left hpm_ne).mp hsimp_dvd
    have heq_z : ((t.val : ℤ) : ZMod p) = ((w.val : ℤ) : ZMod p) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub (t.val : ℤ) (w.val : ℤ) p).mpr hp_dvd
    simpa using heq_z
  exact ⟨hexp_add, hexp_inj, hexp_surj, hexp_mod_p⟩

private lemma exists_untwisted_lift {p : ℕ} [hp : Fact p.Prime]
    {G : Type*} [Group G] [TopologicalSpace G]
    (hab : ∀ g h : G, g * h = h * g)
    {θ : G →* ℤ_[p]ˣ} (htf : IsTorsionFreeOrientation p θ)
    (hcyc : IsOneCyclotomic p θ)
    {χ : G → ZMod p} (hχ : IsCharacter p χ) {r : ℕ} (hr : 1 ≤ r) :
    ∃ φ : G → ZMod (p ^ r), Continuous φ ∧
      (∀ g h : G, φ (g * h) = φ g + φ h) ∧
      ∀ g : G, ((φ g).val : ZMod p) = χ g := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero (p ^ r) := NeZero.pow
  by_cases hχ0 : ∀ g : G, χ g = 0
  · refine ⟨fun _ => 0, continuous_const, fun _ _ => by simp, fun g => by simp [hχ0 g]⟩
  push Not at hχ0
  obtain ⟨a, hχa⟩ := hχ0
  by_cases hθa : (θ a : ℤ_[p]) = 1
  · obtain ⟨c, hc_cont, hc_coc, hc_red⟩ := kummerian_top hcyc hχ hr
    have hca_unit : IsUnit (c a) := isUnit_of_val_cast_ne_zero (by rw [hc_red a]; exact hχa)
    have hθ_triv : ∀ g : G, PadicInt.toZModPow r (θ g : ℤ_[p]) = 1 := by
      intro g
      have hcomm : c (g * a) = c (a * g) := congrArg c (hab g a)
      rw [hc_coc g a, hc_coc a g, hθa, map_one, one_mul] at hcomm
      have hzero : (PadicInt.toZModPow r (θ g : ℤ_[p]) - 1) * c a = 0 := by
        linear_combination hcomm
      have hsub : PadicInt.toZModPow r (θ g : ℤ_[p]) - 1 = 0 :=
        hca_unit.mul_left_eq_zero.mp hzero
      exact sub_eq_zero.mp hsub
    refine ⟨c, hc_cont, fun g h => ?_, hc_red⟩
    rw [hc_coc g h, hθ_triv g, one_mul]
  · set x₀ : ℤ_[p] := (θ a : ℤ_[p]) - 1
    have hx₀ : x₀ ≠ 0 := sub_ne_zero.mpr hθa
    set m : ℕ := x₀.valuation
    have hm1 : 1 ≤ m := by
      have hdvd : (p : ℤ_[p]) ∣ x₀ := htf.2.1 a
      have hmem : x₀ ∈ Ideal.span {(p : ℤ_[p]) ^ 1} := by
        rw [pow_one, Ideal.mem_span_singleton]
        exact hdvd
      exact (PadicInt.mem_span_pow_iff_le_valuation x₀ hx₀ 1).mp hmem
    have hm2 : p = 2 → 2 ≤ m := by
      intro hp2
      have hdvd4 : (4 : ℤ_[p]) ∣ x₀ := htf.2.2 hp2 a
      have h4eq : (4 : ℤ_[p]) = (p : ℤ_[p]) ^ 2 := by
        have hnat : (4 : ℕ) = p ^ 2 := by rw [hp2]; rfl
        exact_mod_cast hnat
      have hmem : x₀ ∈ Ideal.span {(p : ℤ_[p]) ^ 2} := by
        rw [Ideal.mem_span_singleton, ← h4eq]
        exact hdvd4
      exact (PadicInt.mem_span_pow_iff_le_valuation x₀ hx₀ 2).mp hmem
    have : NeZero (p ^ (m + r)) := NeZero.pow
    obtain ⟨c, _, hc_coc, hc_red⟩ := kummerian_top hcyc hχ (by omega : 1 ≤ m + r)
    have hca_unit : IsUnit (c a) := isUnit_of_val_cast_ne_zero (by rw [hc_red a]; exact hχa)
    let ca_u : (ZMod (p ^ (m + r)))ˣ := hca_unit.unit
    have hca_u : (ca_u : ZMod (p ^ (m + r))) = c a := hca_unit.unit_spec
    let u₀_padic : ℤ_[p]ˣ := PadicInt.unitCoeff hx₀
    let u₀ : (ZMod (p ^ (m + r)))ˣ :=
      Units.map (PadicInt.toZModPow (m + r)).toMonoidHom u₀_padic
    have hx₀_spec : x₀ = (u₀_padic : ℤ_[p]) * (p : ℤ_[p]) ^ m := PadicInt.unitCoeff_spec hx₀
    have hθa_mod : PadicInt.toZModPow (m + r) (θ a : ℤ_[p]) - 1 =
        (p ^ m : ZMod (p ^ (m + r))) * (u₀ : ZMod (p ^ (m + r))) := by
      have h1 : PadicInt.toZModPow (m + r) (θ a : ℤ_[p]) - 1 =
          PadicInt.toZModPow (m + r) x₀ := by
        simp [x₀, map_sub, map_one]
      rw [h1, hx₀_spec, map_mul, map_pow, map_natCast]
      change (u₀ : ZMod (p ^ (m + r))) * (p ^ m : ZMod (p ^ (m + r))) = _
      ring
    let lam_mr : (ZMod (p ^ (m + r)))ˣ := u₀ * ca_u⁻¹
    have hθ_form : ∀ g : G,
        PadicInt.toZModPow (m + r) (θ g : ℤ_[p]) =
          1 + (p ^ m : ZMod (p ^ (m + r))) * ((lam_mr : ZMod (p ^ (m + r))) * c g) := by
      intro g
      have hcomm : c (g * a) = c (a * g) := congrArg c (hab g a)
      rw [hc_coc g a, hc_coc a g] at hcomm
      have hmul_eq : (PadicInt.toZModPow (m + r) (θ g : ℤ_[p]) - 1) * (ca_u : ZMod (p ^ (m + r))) =
          (p ^ m : ZMod (p ^ (m + r))) * (u₀ : ZMod (p ^ (m + r))) * c g := by
        rw [hca_u, ← hθa_mod]
        linear_combination hcomm
      have hsub_eq : PadicInt.toZModPow (m + r) (θ g : ℤ_[p]) - 1 =
          (p ^ m : ZMod (p ^ (m + r))) * ((lam_mr : ZMod (p ^ (m + r))) * c g) := by
        have h1 := congrArg
          (fun z : ZMod (p ^ (m + r)) => z * ((ca_u⁻¹ : (ZMod (p ^ (m + r)))ˣ) : ZMod (p ^ (m + r))))
          hmul_eq
        rw [mul_assoc, ca_u.mul_inv, mul_one] at h1
        rw [h1]
        change (p ^ m : ZMod (p ^ (m + r))) * (u₀ : ZMod (p ^ (m + r))) * c g *
            ((ca_u⁻¹ : (ZMod (p ^ (m + r)))ˣ) : ZMod (p ^ (m + r))) =
          (p ^ m : ZMod (p ^ (m + r))) *
            (((u₀ : ZMod (p ^ (m + r))) *
              ((ca_u⁻¹ : (ZMod (p ^ (m + r)))ˣ) : ZMod (p ^ (m + r)))) * c g)
        ring
      exact eq_add_of_sub_eq' hsub_eq
    obtain ⟨hexp_add, hexp_inj, hexp_surj, hexp_mod_p⟩ := lte_discrete_log_props hm1 hm2 hr
    let expPow : ZMod (p ^ r) → ZMod (p ^ (m + r)) :=
      fun t => (1 + (p ^ m : ZMod (p ^ (m + r)))) ^ t.val
    let ψ : G → ZMod (p ^ r) :=
      fun g => Function.invFun expPow (PadicInt.toZModPow (m + r) (θ g : ℤ_[p]))
    have hψ_spec : ∀ g : G, expPow (ψ g) = PadicInt.toZModPow (m + r) (θ g : ℤ_[p]) := by
      intro g
      have hmem : ∃ t : ZMod (p ^ r), expPow t = PadicInt.toZModPow (m + r) (θ g : ℤ_[p]) := by
        rw [hθ_form g]
        exact hexp_surj ((lam_mr : ZMod (p ^ (m + r))) * c g)
      exact Function.invFun_eq hmem
    have hψ_hom : ∀ g h : G, ψ (g * h) = ψ g + ψ h := by
      intro g h
      apply hexp_inj
      rw [hexp_add]
      change expPow (ψ (g * h)) = expPow (ψ g) * expPow (ψ h)
      rw [hψ_spec, hψ_spec, hψ_spec, map_mul, Units.val_mul, map_mul]
    have hψ_cont : Continuous ψ := by
      have hθ_val : Continuous (fun g : G => (θ g : ℤ_[p])) :=
        Units.continuous_val.comp htf.1
      have hmod_cont : Continuous (fun g : G => PadicInt.toZModPow (m + r) (θ g : ℤ_[p])) :=
        (continuous_toZModPow (m + r)).comp hθ_val
      change Continuous
        ((Function.invFun expPow) ∘ fun g : G => PadicInt.toZModPow (m + r) (θ g : ℤ_[p]))
      exact continuous_of_discreteTopology.comp hmod_cont
    let red_r : ZMod (p ^ r) →+* ZMod p :=
      ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p)
    let red_mr : ZMod (p ^ (m + r)) →+* ZMod p :=
      ZMod.castHom (dvd_pow_self p (by omega : m + r ≠ 0)) (ZMod p)
    let proj : ZMod (p ^ (m + r)) →+* ZMod (p ^ r) :=
      ZMod.castHom (pow_dvd_pow p (Nat.le_add_left r m)) (ZMod (p ^ r))
    have hred_r : ∀ z : ZMod (p ^ r), red_r z = (z.val : ZMod p) := by
      intro z
      conv_lhs => rw [← ZMod.natCast_zmod_val z]
      exact map_natCast red_r z.val
    have hred_mr : ∀ z : ZMod (p ^ (m + r)), red_mr z = (z.val : ZMod p) := by
      intro z
      conv_lhs => rw [← ZMod.natCast_zmod_val z]
      exact map_natCast red_mr z.val
    have hred_comp : ∀ z : ZMod (p ^ (m + r)), red_r (proj z) = red_mr z := by
      intro z
      conv_lhs => rw [← ZMod.natCast_zmod_val z]
      conv_rhs => rw [← ZMod.natCast_zmod_val z]
      rw [map_natCast, map_natCast, map_natCast]
    let μ : (ZMod (p ^ r))ˣ := Units.map proj.toMonoidHom lam_mr
    let φ : G → ZMod (p ^ r) :=
      fun g => ((μ⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * ψ g
    refine ⟨φ, continuous_const.mul hψ_cont, fun g h => ?_, fun g => ?_⟩
    · dsimp only [φ]
      rw [hψ_hom g h, mul_add]
    · rw [← hred_r (φ g)]
      dsimp only [φ]
      rw [map_mul, hred_r (ψ g)]
      have hψ_mod : ((ψ g).val : ZMod p) =
          (((lam_mr : ZMod (p ^ (m + r))) * c g).val : ZMod p) :=
        hexp_mod_p (ψ g) ((lam_mr : ZMod (p ^ (m + r))) * c g)
          ((hψ_spec g).trans (hθ_form g))
      rw [hψ_mod, ← hred_mr, map_mul, hred_mr (c g), hc_red g, ← hred_comp]
      change red_r ((μ⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) *
          (red_r (μ : ZMod (p ^ r)) * χ g) = χ g
      rw [← mul_assoc, ← map_mul, μ.inv_mul, map_one, one_mul]

/-! ### Stage 3: Freshman's dream unipotent matrix representation -/

private lemma strictlyUpper_pow_zero_of_lt {d : ℕ} {R : Type*} [Semiring R]
    (N : Matrix (Fin d) (Fin d) R) (hN : ∀ i j : Fin d, j ≤ i → N i j = 0) :
    ∀ (k : ℕ) (i j : Fin d), j.val < i.val + k → (N ^ k) i j = 0 := by
  intro k
  induction k with
  | zero =>
    intro i j hij
    have hne : i ≠ j := fun h => by subst h; omega
    simp [Matrix.one_apply_ne hne]
  | succ k ih =>
    intro i j hij
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : l.val < i.val + k
    · rw [ih i l hl, zero_mul]
    · have hjl : j ≤ l := by
        change j.val ≤ l.val
        omega
      rw [hN l j hjl, mul_zero]

private lemma strictlyUpper_pow_dim_eq_zero {d : ℕ} {R : Type*} [Semiring R]
    (N : Matrix (Fin d) (Fin d) R) (hN : ∀ i j : Fin d, j ≤ i → N i j = 0) :
    N ^ d = 0 := by
  ext i j
  exact strictlyUpper_pow_zero_of_lt N hN d i j (by omega)

private lemma one_add_pow_prime_pow_matrix {p d : ℕ} [hp : Fact p.Prime]
    (N : Matrix (Fin d) (Fin d) (ZMod p)) (r : ℕ) :
    (1 + N) ^ (p ^ r) = 1 + N ^ (p ^ r) := by
  obtain ⟨q, hq⟩ := (Commute.one_left N).exists_add_pow_prime_pow_eq hp.out r
  have hp0 : ((p : ℕ) : Matrix (Fin d) (Fin d) (ZMod p)) = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.natCast_apply]
    · simp [Matrix.natCast_apply, hij]
  rw [hq, one_pow, hp0, zero_mul, zero_mul, zero_mul, add_zero]

private lemma one_add_strictlyUpper_pow_entries {p d : ℕ}
    (N : Matrix (Fin d) (Fin d) (ZMod p)) (hN : ∀ i j : Fin d, j ≤ i → N i j = 0) :
    ∀ k : ℕ,
      (∀ i j : Fin d, j < i → ((1 + N) ^ k) i j = 0) ∧
      (∀ i : Fin d, ((1 + N) ^ k) i i = 1) ∧
      (∀ i j : Fin d, j.val = i.val + 1 → ((1 + N) ^ k) i j = (k : ZMod p) * N i j) := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun i j hij => ?_, fun i => by simp, fun i j hij => ?_⟩
    · have hne : i ≠ j := ne_of_gt hij
      simp [Matrix.one_apply_ne hne]
    · have hne : i ≠ j := fun h => by subst h; omega
      simp [Matrix.one_apply_ne hne]
  | succ k ih =>
    rcases ih with ⟨ih_low, ih_diag, ih_sup⟩
    have hstep : (1 + N) ^ (k + 1) = (1 + N) ^ k + (1 + N) ^ k * N := by
      rw [pow_succ, mul_add, mul_one]
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      rw [hstep, Matrix.add_apply, ih_low i j hij, zero_add, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro l _
      by_cases hl : l < i
      · rw [ih_low i l hl, zero_mul]
      · have hjl : j ≤ l := le_trans (le_of_lt hij) (not_lt.mp hl)
        rw [hN l j hjl, mul_zero]
    · intro i
      rw [hstep, Matrix.add_apply, ih_diag i, Matrix.mul_apply]
      have hsum0 : ∑ l : Fin d, ((1 + N) ^ k) i l * N l i = 0 := by
        apply Finset.sum_eq_zero
        intro l _
        by_cases hl : l < i
        · rw [ih_low i l hl, zero_mul]
        · rw [hN l i (not_lt.mp hl), mul_zero]
      rw [hsum0, add_zero]
    · intro i j hij
      rw [hstep, Matrix.add_apply, ih_sup i j hij, Matrix.mul_apply]
      have hsum : ∑ l : Fin d, ((1 + N) ^ k) i l * N l j = N i j := by
        rw [Finset.sum_eq_single i]
        · rw [ih_diag i, one_mul]
        · intro l _ hli
          rcases lt_or_gt_of_ne hli with hlt | hgt
          · rw [ih_low i l hlt, zero_mul]
          · have hjl : j ≤ l := by
              change j.val ≤ l.val
              have : i.val < l.val := hgt
              omega
            rw [hN l j hjl, mul_zero]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      rw [hsum, Nat.cast_succ, add_mul, one_mul]

private lemma massey_of_proportional {p n : ℕ} [hp : Fact p.Prime]
    {G : Type*} [Group G] [TopologicalSpace G]
    (hab : ∀ g h : G, g * h = h * g)
    {θ : G →* ℤ_[p]ˣ} (htf : IsTorsionFreeOrientation p θ)
    (hcyc : IsOneCyclotomic p θ)
    {α : Fin n → G → ZMod p} {χ : G → ZMod p} (hχ : IsCharacter p χ)
    (lam : Fin n → ZMod p) (hα_eq : ∀ (h : Fin n) (g : G), α h g = lam h * χ g) :
    MasseyProductVanishes p n α := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero (p ^ (n + 1)) := NeZero.pow
  obtain ⟨φ, hφ_cont, hφ_hom, hφ_red⟩ :=
    exists_untwisted_lift hab htf hcyc hχ (Nat.succ_pos n)
  let N : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p) :=
    fun i j => if h : i.val + 1 = j.val then lam ⟨i.val, by omega⟩ else 0
  have hN_upper : ∀ i j : Fin (n + 1), j ≤ i → N i j = 0 := by
    intro i j hji
    dsimp only [N]
    rw [dif_neg]
    have : j.val ≤ i.val := hji
    omega
  have hN_sup : ∀ h : Fin n, N h.castSucc h.succ = lam h := by
    intro h
    dsimp only [N]
    rw [dif_pos (by simp)]
    congr 1
  have hN_pow_zero : N ^ (p ^ (n + 1)) = 0 := by
    have hle : n + 1 ≤ p ^ (n + 1) := le_of_lt (Nat.lt_pow_self hp.out.one_lt)
    have hsplit : p ^ (n + 1) = (n + 1) + (p ^ (n + 1) - (n + 1)) := by omega
    rw [hsplit, pow_add, strictlyUpper_pow_dim_eq_zero N hN_upper, zero_mul]
  have h1N_pow : (1 + N) ^ (p ^ (n + 1)) = 1 := by
    rw [one_add_pow_prime_pow_matrix N (n + 1), hN_pow_zero, add_zero]
  have hφ1 : φ 1 = 0 := by
    have h := hφ_hom 1 1
    rw [mul_one] at h
    exact left_eq_add.mp h
  let ρ : G →* Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p) :=
    { toFun := fun g => (1 + N) ^ (φ g).val
      map_one' := by simp [hφ1]
      map_mul' := fun g h => by
        rw [hφ_hom g h, ← pow_add, ZMod.val_add]
        set q : ℕ := ((φ g).val + (φ h).val) / p ^ (n + 1)
        have hdiv : ((φ g).val + (φ h).val) % p ^ (n + 1) + p ^ (n + 1) * q =
            (φ g).val + (φ h).val := Nat.mod_add_div _ _
        conv_rhs => rw [← hdiv]
        rw [pow_add, pow_mul, h1N_pow, one_pow, mul_one] }
  refine ⟨ρ, ?_, ?_, ?_, ?_⟩
  · intro i j
    have hfun : (fun g : G => ρ g i j) =
        (fun t : ZMod (p ^ (n + 1)) => ((1 + N) ^ t.val) i j) ∘ φ := rfl
    rw [hfun]
    exact continuous_of_discreteTopology.comp hφ_cont
  · intro g i j hji
    exact (one_add_strictlyUpper_pow_entries N hN_upper (φ g).val).1 i j hji
  · intro g i
    exact (one_add_strictlyUpper_pow_entries N hN_upper (φ g).val).2.1 i
  · intro h g
    change ((1 + N) ^ (φ g).val) h.castSucc h.succ = α h g
    rw [(one_add_strictlyUpper_pow_entries N hN_upper (φ g).val).2.2 h.castSucc h.succ (by simp),
      hN_sup h, hφ_red g, hα_eq h g, mul_comm]

/-! ### Stage 4: Block-diagonal assembly across zero characters -/

private lemma massey_block_split {p n : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    (α : Fin n → G → ZMod p) (m : Fin n) (hm : ∀ g : G, α m g = 0)
    (hleft : MasseyProductVanishes p m.val (fun i : Fin m.val => α ⟨i.val, by omega⟩))
    (hright : MasseyProductVanishes p (n - 1 - m.val)
      (fun i : Fin (n - 1 - m.val) => α ⟨m.val + 1 + i.val, by omega⟩)) :
    MasseyProductVanishes p n α := by
  set n₁ : ℕ := m.val
  set n₂ : ℕ := n - 1 - m.val
  have hdim : (n₁ + 1) + (n₂ + 1) = n + 1 := by omega
  obtain ⟨ρ₁, hρ₁_cont, hρ₁_low, hρ₁_diag, hρ₁_sup⟩ := hleft
  obtain ⟨ρ₂, hρ₂_cont, hρ₂_low, hρ₂_diag, hρ₂_sup⟩ := hright
  let e : Fin (n + 1) ≃ Fin (n₁ + 1) ⊕ Fin (n₂ + 1) :=
    { toFun := fun i =>
        if hi : i.val < n₁ + 1 then Sum.inl ⟨i.val, hi⟩
        else Sum.inr ⟨i.val - (n₁ + 1), by omega⟩
      invFun := fun s =>
        match s with
        | Sum.inl a => ⟨a.val, by omega⟩
        | Sum.inr b => ⟨n₁ + 1 + b.val, by omega⟩
      left_inv := fun i => by
        dsimp only
        split_ifs with hi
        · ext; rfl
        · ext; dsimp; omega
      right_inv := fun s => by
        cases s with
        | inl a => simp [a.isLt]
        | inr b =>
          dsimp only
          rw [dif_neg (by omega)]
          congr 1
          ext
          dsimp
          omega }
  let ρ : G →* Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p) :=
    { toFun := fun g => (Matrix.fromBlocks (ρ₁ g) 0 0 (ρ₂ g)).submatrix e e
      map_one' := by
        simp [map_one, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
      map_mul' := fun g h => by
        simp [map_mul, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply] }
  refine ⟨ρ, ?_, ?_, ?_, ?_⟩
  · intro i j
    change Continuous fun g => Matrix.fromBlocks (ρ₁ g) 0 0 (ρ₂ g) (e i) (e j)
    cases h1 : e i with
    | inl a =>
      cases h2 : e j with
      | inl b => simpa [Matrix.fromBlocks] using hρ₁_cont a b
      | inr b => simpa [Matrix.fromBlocks] using (continuous_const : Continuous fun _ : G => (0 : ZMod p))
    | inr a =>
      cases h2 : e j with
      | inl b => simpa [Matrix.fromBlocks] using (continuous_const : Continuous fun _ : G => (0 : ZMod p))
      | inr b => simpa [Matrix.fromBlocks] using hρ₂_cont a b
  · intro g i j hji
    change Matrix.fromBlocks (ρ₁ g) 0 0 (ρ₂ g) (e i) (e j) = 0
    have hjilt : j.val < i.val := hji
    dsimp only [e, Equiv.coe_fn_mk]
    split_ifs with hi hj hj
    · exact hρ₁_low g ⟨i.val, hi⟩ ⟨j.val, hj⟩ hjilt
    · omega
    · simp [Matrix.fromBlocks]
    · exact hρ₂_low g ⟨i.val - (n₁ + 1), by omega⟩ ⟨j.val - (n₁ + 1), by omega⟩
        (show j.val - (n₁ + 1) < i.val - (n₁ + 1) by omega)
  · intro g i
    change Matrix.fromBlocks (ρ₁ g) 0 0 (ρ₂ g) (e i) (e i) = 1
    dsimp only [e, Equiv.coe_fn_mk]
    split_ifs with hi
    · exact hρ₁_diag g ⟨i.val, hi⟩
    · exact hρ₂_diag g ⟨i.val - (n₁ + 1), by omega⟩
  · intro h g
    change Matrix.fromBlocks (ρ₁ g) 0 0 (ρ₂ g) (e h.castSucc) (e h.succ) = α h g
    dsimp only [e, Equiv.coe_fn_mk]
    by_cases hlt : h.val < n₁
    · rw [dif_pos (by simp; omega), dif_pos (by simp; omega)]
      have hspec := hρ₁_sup ⟨h.val, hlt⟩ g
      simpa using hspec
    · by_cases heq : h.val = n₁
      · rw [dif_pos (by simp; omega), dif_neg (by simp; omega)]
        simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        have hhm : h = m := Fin.ext heq
        rw [hhm, hm g]
      · rw [dif_neg (by simp; omega), dif_neg (by simp; omega)]
        have hgt : n₁ < h.val := by omega
        let k : Fin n₂ := ⟨h.val - (n₁ + 1), by omega⟩
        have hspec := hρ₂_sup k g
        have hidx : (⟨m.val + 1 + k.val, by omega⟩ : Fin n) = h := by
          ext; dsimp [k, n₁]; omega
        have hk1 : (⟨h.castSucc.val - (n₁ + 1), by omega⟩ : Fin (n₂ + 1)) = k.castSucc := by
          ext; simp [k]
        have hk2 : (⟨h.succ.val - (n₁ + 1), by omega⟩ : Fin (n₂ + 1)) = k.succ := by
          ext; simp [k]; omega
        rw [hk1, hk2, Matrix.fromBlocks_apply₂₂]
        dsimp only at hspec
        rw [hidx] at hspec
        exact hspec

private lemma massey_of_abelian {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [TopologicalSpace G]
    (hab : ∀ g h : G, g * h = h * g)
    {θ : G →* ℤ_[p]ˣ} (htf : IsTorsionFreeOrientation p θ)
    (hcyc : IsOneCyclotomic p θ) :
    ∀ n : ℕ, StrongMasseyVanishing p n G := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro α hα hcup
    by_cases hzero : ∃ m : Fin n, ∀ g : G, α m g = 0
    · obtain ⟨m, hm⟩ := hzero
      have hleft : MasseyProductVanishes p m.val (fun i : Fin m.val => α ⟨i.val, by omega⟩) := by
        apply ih m.val m.isLt
        · intro i
          exact hα ⟨i.val, by omega⟩
        · intro i j hij
          exact hcup ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij
      have hright : MasseyProductVanishes p (n - 1 - m.val)
          (fun i : Fin (n - 1 - m.val) => α ⟨m.val + 1 + i.val, by omega⟩) := by
        apply ih (n - 1 - m.val) (by omega)
        · intro i
          exact hα ⟨m.val + 1 + i.val, by omega⟩
        · intro i j hij
          exact hcup ⟨m.val + 1 + i.val, by omega⟩ ⟨m.val + 1 + j.val, by omega⟩ (by dsimp; omega)
      exact massey_block_split α m hm hleft hright
    · push Not at hzero
      have hne : ∀ m : Fin n, α m ≠ 0 := by
        intro m h0
        obtain ⟨g, hg⟩ := hzero m
        exact hg (congrFun h0 g)
      cases n with
      | zero =>
        refine ⟨1, fun _ _ => continuous_const, fun _ i j hji => ?_, fun _ i => by simp,
          fun h => Fin.elim0 h⟩
        omega
      | succ n' =>
        set χ : G → ZMod p := α ⟨0, Nat.succ_pos n'⟩
        have hprop_all : ∀ (k : ℕ) (hk : k < n' + 1), ∃ c : ZMod p, ∀ g : G, α ⟨k, hk⟩ g = c * χ g := by
          intro k
          induction k with
          | zero =>
            intro hk
            exact ⟨1, fun g => by simp [χ]⟩
          | succ k ihk =>
            intro hk
            obtain ⟨c₀, hc₀⟩ := ihk (by omega)
            obtain ⟨c₁, hc₁⟩ := proportional_of_cupProductVanishes hab
              (hne ⟨k, by omega⟩) (hcup ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl)
            refine ⟨c₁ * c₀, fun g => ?_⟩
            rw [hc₁ g, hc₀ g, mul_assoc]
        let lam : Fin (n' + 1) → ZMod p := fun h => (hprop_all h.val h.isLt).choose
        have hα_eq : ∀ (h : Fin (n' + 1)) (g : G), α h g = lam h * χ g :=
          fun h g => (hprop_all h.val h.isLt).choose_spec g
        exact massey_of_proportional hab htf hcyc (hα ⟨0, Nat.succ_pos n'⟩) lam hα_eq

end OMA.P_arxiv_2106_00335_R1_H1

theorem OMA.solution : OMA.R_arxiv_2106_00335_R1.H1 := by
  intro p _ G _ _ hab θ htf hcyc n _
  exact OMA.P_arxiv_2106_00335_R1_H1.massey_of_abelian hab htf hcyc n
