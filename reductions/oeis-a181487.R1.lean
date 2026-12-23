import OMAStatements.S_oeis_a181487

-- Reduction oeis-a181487.R1 of A181487: Numbers k such that Sum_{d|k, d<k, d not occurring before} d > k.
-- Credit: @mwiederrecht
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of De Koninck and Ivić's density conjecture for S-abundant numbers (OEIS A181487)

Let `T` be the S-abundant set (`k ∈ T ↔ k < ∑_{d ∣ k, d < k, d ∉ T} d`) and let `T*` be its
non-strict limit set (`m ∈ T* ↔ 1 ≤ m ∧ m ≤ ∑_{d ∣ m, d < m, d ∉ T*} d`).

We prove unconditionally:
1. Existence of `T*` by strong recursion.
2. The **Stabilization Lemma**: if `n = m * r` with `m ≥ 1`, `r > 1`, `Nat.Coprime m r`,
   `σ(n) / n ≤ B`, `(σ(r) - r) / r < η / B`, and no divisor `d ∣ n` outside `T*` satisfies
   `∑_{u ∣ d, u < d, u ∉ T*} u > (1 - η) * d`, then `n ∈ T ↔ m ∈ T*`.
3. Convergence of the reciprocal sum over `y`-smooth integers and exact asymptotic density for
   finite unions of `y`-smooth-part fibers (via periodicity modulo `m * ∏_{p ≤ y} p`).
4. Reduction of the existence of the asymptotic density of `T` (via the Cauchy criterion in `ℝ`) to:
   - `H1`: the abundancy / `y`-rough divisor tail estimate;
   - `H2`: vanishing upper density of multiples of near-`T*`-perfect numbers.
-/

namespace OMA.R_oeis_a181487_R1

open Finset Filter
open scoped BigOperators Classical

/-- Abundancy and `y`-rough divisor tail estimate: for every `ε > 0` there is `B > 0` such that for
every `δ > 0` there is `y > 0` with at most `ε * x` integers `n ∈ [1, x]` having either
`σ(n) > B * n` or `∑_{v ∣ n, v > 1, all prime factors of v exceed y} 1 / v ≥ δ`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ B : ℝ, 0 < B ∧
      ∀ δ : ℝ, 0 < δ →
        ∃ y : ℕ, 0 < y ∧
          ∀ᶠ x : ℕ in Filter.atTop,
            (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ x ∧
              (B * (n : ℝ) < (∑ d ∈ n.divisors, (d : ℝ)) ∨
                δ ≤ ∑ v ∈ n.divisors.filter (fun v => 1 < v ∧ ∀ p ∈ v.primeFactors, y < p),
                  (1 : ℝ) / (v : ℝ))} : ℝ) ≤ ε * (x : ℝ)

/-- Vanishing upper density of multiples of near-`T*`-perfect numbers, where `T*` is the non-strict
limit set `m ∈ T* ↔ 1 ≤ m ∧ m ≤ ∑_{d ∣ m, d < m, d ∉ T*} d`. -/
def H2 : Prop :=
  ∀ Tstar : Set ℕ,
    (∀ m : ℕ, m ∈ Tstar ↔ 1 ≤ m ∧ m ≤ ∑ d ∈ m.properDivisors.filter (fun d => d ∉ Tstar), d) →
    ∀ ε : ℝ, 0 < ε →
      ∃ η : ℝ, 0 < η ∧
        ∀ᶠ x : ℕ in Filter.atTop,
          (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ x ∧
            ∃ d : ℕ, d ∣ n ∧ d ∉ Tstar ∧
              (1 - η) * (d : ℝ) < (∑ u ∈ d.properDivisors.filter (fun u => u ∉ Tstar), (u : ℝ))} : ℝ)
            ≤ ε * (x : ℝ)

section Helpers

private lemma exists_limit_set :
    ∃ Tstar : Set ℕ, ∀ m : ℕ, m ∈ Tstar ↔
      1 ≤ m ∧ m ≤ ∑ d ∈ m.properDivisors.filter (fun d => d ∉ Tstar), d := by
  let f : ℕ → Bool := WellFounded.fix Nat.lt_wfRel.wf fun m ih =>
    decide (1 ≤ m ∧ m ≤ ∑ d ∈ m.properDivisors.attach.filter
      (fun d => !(ih d.1 (Nat.mem_properDivisors.mp d.2).2)), d.1)
  have hf : ∀ m : ℕ, f m = decide (1 ≤ m ∧ m ≤ ∑ d ∈ m.properDivisors.attach.filter
      (fun d => !(f d.1)), d.1) := fun m => by
    conv_lhs => dsimp only [f]; rw [WellFounded.fix_eq]
  refine ⟨{m | f m = true}, fun m => ?_⟩
  change f m = true ↔ _
  rw [hf m, decide_eq_true_eq]
  have hsum : (∑ d ∈ m.properDivisors.attach.filter (fun d => !(f d.1)), d.1) =
      ∑ d ∈ m.properDivisors.filter (fun d => d ∉ {k | f k = true}), d := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_attach m.properDivisors]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Set.mem_setOf_eq, Bool.not_eq_true']
    cases h : f d.1 <;> simp
  rw [hsum]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by convert h2⟩

private lemma not_mem_zero {T : Set ℕ} (hT : OMA.S_oeis_a181487.IsSAbundantSet T) : 0 ∉ T := by
  rw [hT 0]
  simp

private lemma not_mem_one {T : Set ℕ} (hT : OMA.S_oeis_a181487.IsSAbundantSet T) : 1 ∉ T := by
  rw [hT 1]
  simp

private lemma sum_divisors_div_le_of_dvd {d n : ℕ} (hdn : d ∣ n) (hn : n ≠ 0) :
    (∑ a ∈ d.divisors, (a : ℝ)) / (d : ℝ) ≤ (∑ b ∈ n.divisors, (b : ℝ)) / (n : ℝ) := by
  obtain ⟨w, rfl⟩ := hdn
  have hd0 : d ≠ 0 := left_ne_zero_of_mul hn
  have hw0 : w ≠ 0 := right_ne_zero_of_mul hn
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
  have hwpos : (0 : ℝ) < w := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hw0)
  rw [Nat.cast_mul, div_le_div_iff₀ hdpos (mul_pos hdpos hwpos)]
  have hsum : (∑ a ∈ d.divisors, (a : ℝ)) * (w : ℝ) ≤ ∑ b ∈ (d * w).divisors, (b : ℝ) := by
    rw [Finset.sum_mul]
    calc
      ∑ a ∈ d.divisors, (a : ℝ) * (w : ℝ)
          = ∑ b ∈ d.divisors.image (· * w), (b : ℝ) := by
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun a _ => by simp
            · intro x _ y _ hxy
              exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hw0) hxy
      _ ≤ ∑ b ∈ (d * w).divisors, (b : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
            intro b hb
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
            exact Nat.mem_divisors.mpr ⟨mul_dvd_mul_right (Nat.dvd_of_mem_divisors ha) w, hn⟩
  nlinarith

private lemma sum_properDivisors_div_le_of_dvd {u r : ℕ} (hur : u ∣ r) (hr : r ≠ 0) :
    (∑ a ∈ u.properDivisors, (a : ℝ)) / (u : ℝ) ≤
      (∑ b ∈ r.properDivisors, (b : ℝ)) / (r : ℝ) := by
  obtain ⟨v, rfl⟩ := hur
  have hu0 : u ≠ 0 := left_ne_zero_of_mul hr
  have hv0 : v ≠ 0 := right_ne_zero_of_mul hr
  have hupos : (0 : ℝ) < u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hu0)
  have hvpos : (0 : ℝ) < v := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv0)
  rw [Nat.cast_mul, div_le_div_iff₀ hupos (mul_pos hupos hvpos)]
  have hsum : (∑ a ∈ u.properDivisors, (a : ℝ)) * (v : ℝ) ≤
      ∑ b ∈ (u * v).properDivisors, (b : ℝ) := by
    rw [Finset.sum_mul]
    calc
      ∑ a ∈ u.properDivisors, (a : ℝ) * (v : ℝ)
          = ∑ b ∈ u.properDivisors.image (· * v), (b : ℝ) := by
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun a _ => by simp
            · intro x _ y _ hxy
              exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hv0) hxy
      _ ≤ ∑ b ∈ (u * v).properDivisors, (b : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
            intro b hb
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
            obtain ⟨had, halt⟩ := Nat.mem_properDivisors.mp ha
            exact Nat.mem_properDivisors.mpr
              ⟨mul_dvd_mul_right had v, Nat.mul_lt_mul_of_pos_right halt (Nat.pos_of_ne_zero hv0)⟩
  nlinarith

private lemma sum_properDivisors_div_eq_roughTail {y n m r : ℕ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hmnr : m * r = n)
    (hsmooth : ∀ p ∈ m.primeFactors, p ≤ y)
    (hrough : ∀ p ∈ r.primeFactors, y < p) :
    (∑ u ∈ r.properDivisors, (u : ℝ)) / (r : ℝ) =
      ∑ v ∈ n.divisors.filter (fun v => 1 < v ∧ ∀ p ∈ v.primeFactors, y < p),
        (1 : ℝ) / (v : ℝ) := by
  have hr0 : r ≠ 0 := by omega
  have hn0 : n ≠ 0 := by subst hmnr; exact mul_ne_zero (by omega) hr0
  have hcop : Nat.Coprime m r := by
    refine Nat.coprime_of_dvd fun p hp hpm hpr => ?_
    have h1 : p ≤ y := hsmooth p (Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩)
    have h2 : y < p := hrough p (Nat.mem_primeFactors.mpr ⟨hp, hpr, hr0⟩)
    omega
  have hfilt : n.divisors.filter (fun v => 1 < v ∧ ∀ p ∈ v.primeFactors, y < p) =
      r.divisors.filter (1 < ·) := by
    ext v
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hvn, _⟩, hv1, hvp⟩
      refine ⟨⟨?_, hr0⟩, hv1⟩
      have hcopvm : Nat.Coprime v m := by
        refine Nat.coprime_of_dvd fun p hp hpv hpm => ?_
        have h1 : y < p := hvp p (Nat.mem_primeFactors.mpr ⟨hp, hpv, by omega⟩)
        have h2 : p ≤ y := hsmooth p (Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩)
        omega
      rw [← hmnr] at hvn
      exact hcopvm.dvd_of_dvd_mul_left hvn
    · rintro ⟨⟨hvr, _⟩, hv1⟩
      refine ⟨⟨hvr.trans (hmnr ▸ dvd_mul_left r m), hn0⟩, hv1, fun p hp => ?_⟩
      obtain ⟨hpr, hpv, _⟩ := Nat.mem_primeFactors.mp hp
      exact hrough p (Nat.mem_primeFactors.mpr ⟨hpr, hpv.trans hvr, hr0⟩)
  rw [hfilt, Finset.sum_div]
  refine Finset.sum_bij (fun u _ => r / u) ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨hur, hult⟩ := Nat.mem_properDivisors.mp hu
    have hu0 : 0 < u := Nat.pos_of_dvd_of_pos hur (by omega)
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hur, hr0⟩, ?_⟩
    exact (Nat.lt_div_iff_mul_lt' hur 1).mpr (by omega)
  · intro u₁ hu₁ u₂ hu₂ h
    have h1 := Nat.mul_div_cancel' (Nat.mem_properDivisors.mp hu₁).1
    have h2 := Nat.mul_div_cancel' (Nat.mem_properDivisors.mp hu₂).1
    have hpos : 0 < r / u₁ := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.mem_properDivisors.mp hu₁).1)
      (Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hu₁).1 (by omega))
    rw [← h] at h2
    exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm)
  · intro v hv
    obtain ⟨hv', hv1⟩ := Finset.mem_filter.mp hv
    have hvr : v ∣ r := (Nat.mem_divisors.mp hv').1
    refine ⟨r / v, Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd hvr, Nat.div_lt_self (by omega) hv1⟩, ?_⟩
    exact Nat.div_div_self hvr hr0
  · intro u hu
    obtain ⟨hur, _⟩ := Nat.mem_properDivisors.mp hu
    have hu0 : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hur (by omega)).ne'
    have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr0
    have hmul : (u : ℝ) * ((r / u : ℕ) : ℝ) = (r : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hur
    have hdiv0 : ((r / u : ℕ) : ℝ) ≠ 0 := by
      intro hz; rw [hz, mul_zero] at hmul; exact hrR hmul.symm
    rw [div_eq_div_iff hrR hdiv0, one_mul, hmul]

private lemma properDivisors_mul_split {d u : ℕ} (hcop : Nat.Coprime d u) (hd : 1 ≤ d) (hu : 1 ≤ u) :
    (d * u).properDivisors =
      (d.properDivisors.image (· * u)) ∪
      ((d.divisors ×ˢ u.properDivisors).image (fun p => p.1 * p.2)) := by
  have hd0 : d ≠ 0 := by omega
  have hu0 : u ≠ 0 := by omega
  have hdu0 : d * u ≠ 0 := mul_ne_zero hd0 hu0
  ext x
  simp only [Nat.mem_properDivisors, Finset.mem_union, Finset.mem_image, Finset.mem_product,
    Nat.mem_divisors]
  constructor
  · rintro ⟨hx, hxlt⟩
    have hxmem : x ∈ (d * u).divisors := Nat.mem_divisors.mpr ⟨hx, hdu0⟩
    rw [hcop.divisors_mul, Finset.mem_map] at hxmem
    obtain ⟨⟨⟨a, b⟩, hab⟩, _, rfl⟩ := hxmem
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    obtain ⟨had, _⟩ := Nat.mem_divisors.mp ha
    obtain ⟨hbu, _⟩ := Nat.mem_divisors.mp hb
    have hale : a ≤ d := Nat.le_of_dvd (by omega) had
    have hble : b ≤ u := Nat.le_of_dvd (by omega) hbu
    by_cases hbu_eq : b = u
    · left
      subst hbu_eq
      refine ⟨a, ⟨had, ?_⟩, rfl⟩
      by_contra! hge
      have : a = d := le_antisymm hale hge
      subst this
      exact lt_irrefl _ hxlt
    · right
      exact ⟨(a, b), ⟨⟨had, hd0⟩, ⟨hbu, lt_of_le_of_ne hble hbu_eq⟩⟩, rfl⟩
  · rintro (⟨a, ⟨had, halt⟩, rfl⟩ | ⟨⟨a, b⟩, ⟨⟨had, _⟩, ⟨hbu, hblt⟩⟩, rfl⟩)
    · exact ⟨mul_dvd_mul_right had u, Nat.mul_lt_mul_of_pos_right halt (by omega)⟩
    · refine ⟨mul_dvd_mul had hbu, ?_⟩
      exact Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_dvd (by omega) had) hblt (by omega)

private lemma properDivisors_mul_disjoint {d u : ℕ} (hcop : Nat.Coprime d u) :
    Disjoint (d.properDivisors.image (· * u))
      ((d.divisors ×ˢ u.properDivisors).image (fun p => p.1 * p.2)) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx1
  obtain ⟨⟨a', b'⟩, hp, hab⟩ := Finset.mem_image.mp hx2
  obtain ⟨ha', hb'⟩ := Finset.mem_product.mp hp
  have ha'd : a' ∣ d := (Nat.mem_divisors.mp ha').1
  have hb'u : b' < u := (Nat.mem_properDivisors.mp hb').2
  have hu_dvd : u ∣ a' * b' := ⟨a, by linarith⟩
  have hcop_u_a' : Nat.Coprime u a' := hcop.symm.coprime_dvd_right ha'd
  have hu_b' : u ∣ b' := hcop_u_a'.dvd_of_dvd_mul_left hu_dvd
  have hb'pos : 0 < b' := Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hb').1
    (lt_of_le_of_lt (Nat.zero_le _) hb'u)
  exact not_lt_of_ge (Nat.le_of_dvd hb'pos hu_b') hb'u

private lemma stabilization {T Tstar : Set ℕ}
    (hT : OMA.S_oeis_a181487.IsSAbundantSet T)
    (hTs : ∀ m : ℕ, m ∈ Tstar ↔ 1 ≤ m ∧ m ≤ ∑ d ∈ m.properDivisors.filter (fun d => d ∉ Tstar), d)
    {m r : ℕ} {B η : ℝ} (hm : 1 ≤ m) (hr : 1 < r) (hcop : Nat.Coprime m r)
    (hB : 0 < B) (hη : 0 < η)
    (hσ : (∑ d ∈ (m * r).divisors, (d : ℝ)) ≤ B * ((m * r : ℕ) : ℝ))
    (hrough : (∑ u ∈ r.properDivisors, (u : ℝ)) / (r : ℝ) < η / B)
    (hgap : ∀ d : ℕ, d ∣ m * r → d ∉ Tstar →
      (∑ u ∈ d.properDivisors.filter (fun u => u ∉ Tstar), (u : ℝ)) ≤ (1 - η) * (d : ℝ)) :
    m * r ∈ T ↔ m ∈ Tstar := by
  have hmain : ∀ k : ℕ, ∀ d u : ℕ, d * u = k → d ∣ m → u ∣ r → 1 < u →
      (d * u ∈ T ↔ d ∈ Tstar) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro d u hdu hdm hur hu1
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdm (by omega)
      have hu0 : 1 ≤ u := by omega
      have hcop_du : Nat.Coprime d u := (hcop.coprime_dvd_left hdm).coprime_dvd_right hur
      have hsplit := properDivisors_mul_split hcop_du hd1 hu0
      have hdisj := properDivisors_mul_disjoint hcop_du
      have hfilter_sum :
          (∑ x ∈ (d * u).properDivisors.filter (· ∉ T), x) =
            (∑ x ∈ (d.properDivisors.image (· * u)).filter (· ∉ T), x) +
            (∑ x ∈ ((d.divisors ×ˢ u.properDivisors).image (fun p => p.1 * p.2)).filter (· ∉ T), x) := by
        rw [hsplit, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj)]
      have htop : (∑ x ∈ (d.properDivisors.image (· * u)).filter (· ∉ T), x) =
          (∑ d' ∈ d.properDivisors.filter (· ∉ Tstar), d') * u := by
        have himg : (d.properDivisors.image (· * u)).filter (· ∉ T) =
            (d.properDivisors.filter (· ∉ Tstar)).image (· * u) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨d', hd', rfl⟩, hnotT⟩
            refine ⟨d', ⟨hd', ?_⟩, rfl⟩
            have hd'm : d' ∣ m := (Nat.mem_properDivisors.mp hd').1.trans hdm
            have hlt : d' * u < k := by
              rw [← hdu]
              exact Nat.mul_lt_mul_of_pos_right (Nat.mem_properDivisors.mp hd').2 (by omega)
            exact fun hmem => hnotT ((ih (d' * u) hlt d' u rfl hd'm hur hu1).mpr hmem)
          · rintro ⟨d', ⟨hd', hnotTs⟩, rfl⟩
            refine ⟨⟨d', hd', rfl⟩, ?_⟩
            have hd'm : d' ∣ m := (Nat.mem_properDivisors.mp hd').1.trans hdm
            have hlt : d' * u < k := by
              rw [← hdu]
              exact Nat.mul_lt_mul_of_pos_right (Nat.mem_properDivisors.mp hd').2 (by omega)
            exact fun hmem => hnotTs ((ih (d' * u) hlt d' u rfl hd'm hur hu1).mp hmem)
        rw [himg, Finset.sum_image, Finset.sum_mul]
        intro a _ b _ hab
        exact Nat.eq_of_mul_eq_mul_right (by omega) hab
      set Slow := ∑ x ∈ ((d.divisors ×ˢ u.properDivisors).image (fun p => p.1 * p.2)).filter (· ∉ T), x
      have hSlow_pos : 1 ≤ Slow := by
        have h1mem : 1 ∈ ((d.divisors ×ˢ u.properDivisors).image (fun p => p.1 * p.2)).filter (· ∉ T) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(1, 1), ?_, one_mul 1⟩, not_mem_one hT⟩
          exact Finset.mem_product.mpr ⟨Nat.one_mem_divisors.mpr (by omega),
            Nat.mem_properDivisors.mpr ⟨one_dvd u, hu1⟩⟩
        exact Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) h1mem
      have hSlow_le : Slow ≤ (∑ a ∈ d.divisors, a) * (∑ b ∈ u.properDivisors, b) := by
        calc
          Slow ≤ ∑ x ∈ (d.divisors ×ˢ u.properDivisors).image (fun p => p.1 * p.2), x :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ ≤ ∑ p ∈ d.divisors ×ˢ u.properDivisors, p.1 * p.2 := Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
          _ = (∑ a ∈ d.divisors, a) * (∑ b ∈ u.properDivisors, b) := by
            rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
      have hSlow_lt_real : (Slow : ℝ) < η * ((d * u : ℕ) : ℝ) := by
        have h1 : (Slow : ℝ) ≤ (∑ a ∈ d.divisors, (a : ℝ)) * (∑ b ∈ u.properDivisors, (b : ℝ)) := by
          simpa only [Nat.cast_mul, Nat.cast_sum] using (Nat.cast_le (α := ℝ)).mpr hSlow_le
        have hdn : d ∣ m * r := hdm.trans (dvd_mul_right m r)
        have hmr0 : m * r ≠ 0 := mul_ne_zero (by omega) (by omega)
        have hd_div : (∑ a ∈ d.divisors, (a : ℝ)) / (d : ℝ) ≤ B := by
          have hsub := sum_divisors_div_le_of_dvd hdn hmr0
          have hmrpos : (0 : ℝ) < ((m * r : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hmr0)
          exact hsub.trans ((div_le_iff₀ hmrpos).mpr hσ)
        have hu_div : (∑ b ∈ u.properDivisors, (b : ℝ)) / (u : ℝ) < η / B :=
          (sum_properDivisors_div_le_of_dvd hur (by omega)).trans_lt hrough
        have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
        have hupos : (0 : ℝ) < u := Nat.cast_pos.mpr (by omega)
        have hdu_pos : (0 : ℝ) < ((d * u : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
        have hmul_lt : ((∑ a ∈ d.divisors, (a : ℝ)) / (d : ℝ)) *
            ((∑ b ∈ u.properDivisors, (b : ℝ)) / (u : ℝ)) < B * (η / B) := by
          have ha_nn : 0 ≤ (∑ a ∈ d.divisors, (a : ℝ)) / (d : ℝ) :=
            div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hdpos.le
          have hb_nn : 0 ≤ (∑ b ∈ u.properDivisors, (b : ℝ)) / (u : ℝ) :=
            div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hupos.le
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hd_div hb_nn)
            (mul_lt_mul_of_pos_left hu_div hB)
        rw [mul_div_cancel₀ _ hB.ne'] at hmul_lt
        have hdiv_eq : ((∑ a ∈ d.divisors, (a : ℝ)) * (∑ b ∈ u.properDivisors, (b : ℝ))) /
            ((d * u : ℕ) : ℝ) < η := by
          simpa [Nat.cast_mul, div_mul_div_comm] using hmul_lt
        exact lt_of_le_of_lt h1 ((div_lt_iff₀ hdu_pos).mp hdiv_eq)
      rw [hT (d * u), hfilter_sum, htop]
      constructor
      · intro hlt
        by_contra hnotTs
        have hdn : d ∣ m * r := hdm.trans (dvd_mul_right m r)
        have htop_le : (∑ d' ∈ d.properDivisors.filter (· ∉ Tstar), (d' : ℝ)) ≤ (1 - η) * (d : ℝ) :=
          hgap d hdn hnotTs
        have hupos : (0 : ℝ) < u := Nat.cast_pos.mpr (by omega)
        have htop_u : (((∑ d' ∈ d.properDivisors.filter (· ∉ Tstar), d') * u : ℕ) : ℝ) ≤
            (1 - η) * ((d * u : ℕ) : ℝ) := by
          push_cast
          nlinarith
        have htot_lt : (((∑ d' ∈ d.properDivisors.filter (· ∉ Tstar), d') * u + Slow : ℕ) : ℝ) <
            ((d * u : ℕ) : ℝ) := by
          rw [Nat.cast_add]
          linarith
        have htot_lt_nat : (∑ d' ∈ d.properDivisors.filter (· ∉ Tstar), d') * u + Slow < d * u := by
          exact_mod_cast htot_lt
        omega
      · intro hTs_mem
        have hle : d ≤ ∑ d' ∈ d.properDivisors.filter (· ∉ Tstar), d' := ((hTs d).mp hTs_mem).2
        have hmul_le : d * u ≤ (∑ d' ∈ d.properDivisors.filter (· ∉ Tstar), d') * u :=
          Nat.mul_le_mul_right u hle
        omega
  exact hmain (m * r) m r rfl dvd_rfl dvd_rfl hr

private lemma smooth_rough_decomp (y n : ℕ) (hn : 1 ≤ n) :
    let m := ∏ p ∈ n.primeFactors.filter (· ≤ y), p ^ (n.factorization p)
    let r := ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ y), p ^ (n.factorization p)
    1 ≤ m ∧ 1 ≤ r ∧ m * r = n ∧ Nat.Coprime m r ∧
    (∀ p ∈ m.primeFactors, p ≤ y) ∧ (∀ p ∈ r.primeFactors, y < p) := by
  intro m r
  have hn0 : n ≠ 0 := by omega
  have hmr : m * r = n := by
    dsimp [m, r]
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact (Nat.prod_primeFactors_pow_factorization hn0).symm
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hmr.symm ▸ hn0))
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hmr.symm ▸ hn0))
  have hsmooth : ∀ p ∈ m.primeFactors, p ≤ y := by
    intro p hp
    obtain ⟨hpr, hpm, _⟩ := Nat.mem_primeFactors.mp hp
    have hmem : ∃ q ∈ n.primeFactors.filter (· ≤ y), p ∣ q ^ (n.factorization q) :=
      (Prime.dvd_finset_prod_iff hpr.prime _).mp hpm
    obtain ⟨q, hq, hpq⟩ := hmem
    obtain ⟨hqn, hqy⟩ := Finset.mem_filter.mp hq
    have hqpr : q.Prime := (Nat.mem_primeFactors.mp hqn).1
    have hpq' : p ∣ q := hpr.dvd_of_dvd_pow hpq
    rwa [(Nat.prime_dvd_prime_iff_eq hpr hqpr).mp hpq']
  have hrough : ∀ p ∈ r.primeFactors, y < p := by
    intro p hp
    obtain ⟨hpr, hpr_dvd, _⟩ := Nat.mem_primeFactors.mp hp
    have hmem : ∃ q ∈ n.primeFactors.filter (fun q => ¬ q ≤ y), p ∣ q ^ (n.factorization q) :=
      (Prime.dvd_finset_prod_iff hpr.prime _).mp hpr_dvd
    obtain ⟨q, hq, hpq⟩ := hmem
    obtain ⟨hqn, hqy⟩ := Finset.mem_filter.mp hq
    have hqpr : q.Prime := (Nat.mem_primeFactors.mp hqn).1
    have hpq' : p ∣ q := hpr.dvd_of_dvd_pow hpq
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpr hqpr).mp hpq'
    omega
  have hcop : Nat.Coprime m r := by
    refine Nat.coprime_of_dvd fun p hp hpm hpr => ?_
    have h1 := hsmooth p (Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩)
    have h2 := hrough p (Nat.mem_primeFactors.mpr ⟨hp, hpr, by omega⟩)
    omega
  exact ⟨hm1, hr1, hmr, hcop, hsmooth, hrough⟩

private lemma smooth_part_eq_iff {y m n : ℕ} (hm1 : 1 ≤ m) (hn1 : 1 ≤ n)
    (hsmooth : ∀ p ∈ m.primeFactors, p ≤ y) :
    (∏ p ∈ n.primeFactors.filter (· ≤ y), p ^ (n.factorization p)) = m ↔
      m ∣ n ∧ Nat.Coprime (n / m) (∏ p ∈ (Finset.range (y + 1)).filter Nat.Prime, p) := by
  set P := ∏ p ∈ (Finset.range (y + 1)).filter Nat.Prime, p
  set m' := ∏ p ∈ n.primeFactors.filter (· ≤ y), p ^ (n.factorization p)
  set r' := ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ y), p ^ (n.factorization p)
  obtain ⟨hm'1, hr'1, hmr', hcop', hsm', hrg'⟩ := smooth_rough_decomp y n hn1
  constructor
  · intro heq
    have hmn : m ∣ n := ⟨r', by rw [← heq, hmr']⟩
    have hdiv : n / m = r' := by
      have hmr_eq : m * r' = n := by rwa [← heq]
      rw [← hmr_eq, Nat.mul_div_cancel_left _ (by omega)]
    refine ⟨hmn, ?_⟩
    rw [hdiv]
    refine Nat.coprime_of_dvd fun p hp hpr hpP => ?_
    have h1 : y < p := hrg' p (Nat.mem_primeFactors.mpr ⟨hp, hpr, by omega⟩)
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finset_prod_iff hp.prime _).mp hpP
    obtain ⟨hqy, hqpr⟩ := Finset.mem_filter.mp hq
    have heq' : p = q := (Nat.prime_dvd_prime_iff_eq hp hqpr).mp hpq
    have hqy' : q ≤ y := Nat.lt_succ_iff.mp (Finset.mem_range.mp hqy)
    omega
  · rintro ⟨hmn, hcop_div⟩
    set r := n / m
    have hmr : m * r = n := Nat.mul_div_cancel' hmn
    have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hmr.symm ▸ (by omega : n ≠ 0)))
    have hrg : ∀ p ∈ r.primeFactors, y < p := by
      intro p hp
      obtain ⟨hpr, hpr_dvd, _⟩ := Nat.mem_primeFactors.mp hp
      by_contra! hle
      have hpP : p ∣ P := Finset.dvd_prod_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hpr⟩)
      exact hpr.ne_one (Nat.dvd_one.mp (hcop_div ▸ Nat.dvd_gcd hpr_dvd hpP))
    have hcop_mr : Nat.Coprime m r := by
      refine Nat.coprime_of_dvd fun p hp hpm hpr => ?_
      have h1 := hsmooth p (Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩)
      have h2 := hrg p (Nat.mem_primeFactors.mpr ⟨hp, hpr, by omega⟩)
      omega
    have h1 : m' ∣ m := by
      have hm'_dvd : m' ∣ m * r := ⟨r', by rw [hmr, hmr']⟩
      have hcop_m'r : Nat.Coprime m' r := by
        refine Nat.coprime_of_dvd fun p hp hpm' hpr => ?_
        have ha := hsm' p (Nat.mem_primeFactors.mpr ⟨hp, hpm', by omega⟩)
        have hb := hrg p (Nat.mem_primeFactors.mpr ⟨hp, hpr, by omega⟩)
        omega
      exact hcop_m'r.dvd_of_dvd_mul_right hm'_dvd
    have h2 : m ∣ m' := by
      have hm_dvd : m ∣ m' * r' := ⟨r, by rw [hmr', hmr]⟩
      have hcop_mr' : Nat.Coprime m r' := by
        refine Nat.coprime_of_dvd fun p hp hpm hpr' => ?_
        have ha := hsmooth p (Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩)
        have hb := hrg' p (Nat.mem_primeFactors.mpr ⟨hp, hpr', by omega⟩)
        omega
      exact hcop_mr'.dvd_of_dvd_mul_right hm_dvd
    exact Nat.dvd_antisymm h1 h2

private lemma smooth_reciprocal_bounded (y : ℕ) :
    ∃ C : ℝ, ∀ N : ℕ,
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m => ∀ p ∈ m.primeFactors, p ≤ y), (1 : ℝ) / (m : ℝ) ≤ C := by
  set ps := (Finset.range (y + 1)).filter Nat.Prime
  refine ⟨∏ p ∈ ps, ((p : ℝ) / ((p : ℝ) - 1)), fun N => ?_⟩
  have hgeom : ∀ (s : Finset ℕ), (∀ p ∈ s, p.Prime) → ∀ K : ℕ,
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ s ∧ m.factorization p ≤ K),
        (1 : ℝ) / (m : ℝ) ≤
      ∏ p ∈ s, ∑ e ∈ Finset.range (K + 1), ((p : ℝ) ^ e)⁻¹ := by
    intro s hs K
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      have hsub : (Finset.Icc 1 N).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ (∅ : Finset ℕ) ∧ m.factorization p ≤ K) ⊆ {1} := by
        intro m hm
        obtain ⟨hmI, hmf⟩ := Finset.mem_filter.mp hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmI).1
        have hne : m ≠ 0 := by omega
        have hemp : m.primeFactors = ∅ := by
          ext p; simp only [Finset.notMem_empty, iff_false]
          intro hp; exact Finset.notMem_empty p (hmf p hp).1
        have : m = 1 := by
          rw [Nat.prod_primeFactors_pow_factorization hne, hemp, Finset.prod_empty]
        exact Finset.mem_singleton.mpr this
      calc
        ∑ m ∈ (Finset.Icc 1 N).filter _, (1 : ℝ) / (m : ℝ)
            ≤ ∑ m ∈ ({1} : Finset ℕ), (1 : ℝ) / (m : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = 1 := by simp
    | @insert q s hqs ih =>
      have hq : q.Prime := hs q (Finset.mem_insert_self q s)
      have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
      rw [Finset.prod_insert hqs, Finset.sum_mul]
      set S := (Finset.Icc 1 N).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ insert q s ∧ m.factorization p ≤ K)
      set T := (Finset.Icc 1 N).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ s ∧ m.factorization p ≤ K)
      have hstep : ∑ m ∈ S, (1 : ℝ) / (m : ℝ) ≤
          ∑ e ∈ Finset.range (K + 1), ((q : ℝ) ^ e)⁻¹ * ∑ t ∈ T, (1 : ℝ) / (t : ℝ) := by
        rw [← Finset.sum_mul]
        have himg : S ⊆ (Finset.range (K + 1) ×ˢ T).image (fun p => q ^ p.1 * p.2) := by
          intro m hm
          obtain ⟨hmI, hmf⟩ := Finset.mem_filter.mp hm
          obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hmI
          have hm0 : m ≠ 0 := by omega
          set e := m.factorization q
          set t := m / q ^ e
          have hqe_dvd : q ^ e ∣ m := Nat.ordProj_dvd m q
          have hmt : q ^ e * t = m := Nat.mul_div_cancel' hqe_dvd
          have ht1 : 1 ≤ t := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hmt.symm ▸ hm0))
          have htN : t ≤ N := (Nat.le_of_dvd (by omega) ⟨q ^ e, by linarith⟩).trans hmN
          have he_le : e ≤ K := by
            by_cases hqm : q ∈ m.primeFactors
            · exact (hmf q hqm).2
            · simp [e, Nat.factorization_eq_zero_of_not_dvd (fun h => hqm (Nat.mem_primeFactors.mpr ⟨hq, h, hm0⟩))]
          have hqnt : ¬ q ∣ t := by
            intro hqt
            have h1 : q ^ (e + 1) ∣ m := by
              rw [← hmt, pow_succ]
              exact mul_dvd_mul_left (q ^ e) hqt
            have h2 := (hq.pow_dvd_iff_le_factorization hm0).mp h1
            omega
          have ht_mem : t ∈ T := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, htN⟩, fun p hp => ?_⟩
            obtain ⟨hpr, hpt, _⟩ := Nat.mem_primeFactors.mp hp
            have hpm : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr, hpt.trans ⟨q ^ e, by linarith⟩, hm0⟩
            have hne_pq : p ≠ q := fun h => hqnt (h ▸ hpt)
            have hp_in_s : p ∈ s := by
              rcases Finset.mem_insert.mp (hmf p hpm).1 with rfl | hps
              · exact absurd rfl hne_pq
              · exact hps
            have hpf : t.factorization p ≤ m.factorization p :=
              (Nat.factorization_le_iff_dvd (by omega) hm0).mpr ⟨q ^ e, by linarith⟩ p
            exact ⟨hp_in_s, hpf.trans (hmf p hpm).2⟩
          exact Finset.mem_image.mpr ⟨(e, t), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le he_le), ht_mem⟩, hmt⟩
        calc
          ∑ m ∈ S, (1 : ℝ) / (m : ℝ)
              ≤ ∑ m ∈ (Finset.range (K + 1) ×ˢ T).image (fun p : ℕ × ℕ => q ^ p.1 * p.2), (1 : ℝ) / (m : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
          _ ≤ ∑ p ∈ Finset.range (K + 1) ×ˢ T, (1 : ℝ) / ((q ^ p.1 * p.2 : ℕ) : ℝ) :=
                Finset.sum_image_le_of_nonneg (f := fun m : ℕ => (1 : ℝ) / (m : ℝ)) (fun _ _ => by positivity)
          _ = (∑ e ∈ Finset.range (K + 1), ((q : ℝ) ^ e)⁻¹) * ∑ t ∈ T, (1 : ℝ) / (t : ℝ) := by
                rw [Finset.sum_product, Finset.sum_mul]
                refine Finset.sum_congr rfl fun e _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun t _ => ?_
                push_cast
                ring
      refine hstep.trans ?_
      refine Finset.sum_le_sum fun e _ => ?_
      exact mul_le_mul_of_nonneg_left (ih hs') (by positivity)
  have h1 := hgeom ps (fun p hp => (Finset.mem_filter.mp hp).2) N
  have hsub : (Finset.Icc 1 N).filter (fun m => ∀ p ∈ m.primeFactors, p ≤ y) ⊆
      (Finset.Icc 1 N).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ ps ∧ m.factorization p ≤ N) := by
    intro m hm
    obtain ⟨hmI, hmf⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hmI
    refine Finset.mem_filter.mpr ⟨hmI, fun p hp => ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hmf p hp)),
        (Nat.mem_primeFactors.mp hp).1⟩
    · have hpr : p.Prime := (Nat.mem_primeFactors.mp hp).1
      have hpow : p ^ m.factorization p ≤ m :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p)
      have hlt : m.factorization p < p ^ m.factorization p := Nat.lt_pow_self hpr.one_lt
      omega
  have h2 : ∑ m ∈ (Finset.Icc 1 N).filter (fun m => ∀ p ∈ m.primeFactors, p ≤ y), (1 : ℝ) / (m : ℝ) ≤
      ∏ p ∈ ps, ∑ e ∈ Finset.range (N + 1), ((p : ℝ) ^ e)⁻¹ :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans h1
  refine h2.trans ?_
  refine Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun _ _ => by positivity) fun p hp => ?_
  have hpr : p.Prime := (Finset.mem_filter.mp hp).2
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
  have hinv_lt : ((p : ℝ)⁻¹) < 1 := inv_lt_one_of_one_lt₀ hp1
  have hgeom_sum : ∑ e ∈ Finset.range (N + 1), ((p : ℝ) ^ e)⁻¹ =
      (1 - ((p : ℝ)⁻¹) ^ (N + 1)) / (1 - (p : ℝ)⁻¹) := by
    simp_rw [← inv_pow]
    rw [geom_sum_eq hinv_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
  rw [hgeom_sum]
  have hden : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr hinv_lt
  have hnum : 1 - ((p : ℝ)⁻¹) ^ (N + 1) ≤ 1 := by
    have : 0 ≤ ((p : ℝ)⁻¹) ^ (N + 1) := by positivity
    linarith
  calc
    (1 - ((p : ℝ)⁻¹) ^ (N + 1)) / (1 - (p : ℝ)⁻¹) ≤ 1 / (1 - (p : ℝ)⁻¹) :=
      div_le_div_of_nonneg_right hnum hden.le
    _ = (p : ℝ) / ((p : ℝ) - 1) := by
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1' : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp

private lemma smooth_tail_small (y : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ x : ℕ,
      (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ x ∧
        M < ∏ p ∈ n.primeFactors.filter (· ≤ y), p ^ (n.factorization p)} : ℝ) ≤ ε * (x : ℝ) := by
  let a : ℕ → ℝ := fun N =>
    ∑ m ∈ (Finset.Icc 1 N).filter (fun m => ∀ p ∈ m.primeFactors, p ≤ y), (1 : ℝ) / (m : ℝ)
  have hmono : Monotone a := by
    intro i j hij
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hij))
      (fun _ _ _ => by positivity)
  obtain ⟨C, hC⟩ := smooth_reciprocal_bounded y
  have hbdd : BddAbove (Set.range a) := ⟨C, by rintro _ ⟨N, rfl⟩; exact hC N⟩
  have hconv : Tendsto a atTop (nhds (⨆ N, a N)) := tendsto_atTop_ciSup hmono hbdd
  have hcauchy : CauchySeq a := hconv.cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy
  obtain ⟨M, hM⟩ := hcauchy ε hε
  refine ⟨M, fun x => ?_⟩
  by_cases hxM : x ≤ M
  · have hemp : {n : ℕ | 1 ≤ n ∧ n ≤ x ∧
        M < ∏ p ∈ n.primeFactors.filter (· ≤ y), p ^ (n.factorization p)} = ∅ := by
      ext n
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hn1 hnx
      obtain ⟨_, _, hmr, _, _, _⟩ := smooth_rough_decomp y n hn1
      have hle : ∏ p ∈ n.primeFactors.filter (· ≤ y), p ^ (n.factorization p) ≤ n :=
        Nat.le_of_dvd (by omega) ⟨_, hmr.symm⟩
      omega
    rw [hemp, Set.ncard_empty, Nat.cast_zero]
    positivity
  · push Not at hxM
    set S := (Finset.Icc 1 x).filter (fun n =>
      M < ∏ p ∈ n.primeFactors.filter (· ≤ y), p ^ (n.factorization p))
    have hset : {n : ℕ | 1 ≤ n ∧ n ≤ x ∧
        M < ∏ p ∈ n.primeFactors.filter (· ≤ y), p ^ (n.factorization p)} = (S : Set ℕ) := by
      ext n; simp [S, and_assoc]
    rw [hset, Set.ncard_coe_finset]
    set sm := fun n : ℕ => ∏ p ∈ n.primeFactors.filter (· ≤ y), p ^ (n.factorization p)
    set Ms := (Finset.Ioc M x).filter (fun m => ∀ p ∈ m.primeFactors, p ≤ y)
    have hmaps : ∀ n ∈ S, sm n ∈ Ms := by
      intro n hn
      obtain ⟨hnI, hgt⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hnx⟩ := Finset.mem_Icc.mp hnI
      obtain ⟨_, _, hmr, _, hsm, _⟩ := smooth_rough_decomp y n hn1
      have hle : sm n ≤ n := Nat.le_of_dvd (by omega) ⟨_, hmr.symm⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, hle.trans hnx⟩, hsm⟩
    have hcard_le : (S.card : ℝ) ≤ ∑ m ∈ Ms, ((x / m : ℕ) : ℝ) := by
      have hnat : S.card ≤ ∑ m ∈ Ms, x / m := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_le_sum fun m hm => ?_
        rw [Finset.sum_const, smul_eq_mul, mul_one]
        have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1; omega
        have hsub : S.filter (fun n => sm n = m) ⊆ (Finset.Icc 1 (x / m)).image (m * ·) := by
          intro n hn
          obtain ⟨hnS, hsm_eq⟩ := Finset.mem_filter.mp hn
          obtain ⟨hnI, _⟩ := Finset.mem_filter.mp hnS
          obtain ⟨hn1, hnx⟩ := Finset.mem_Icc.mp hnI
          obtain ⟨_, _, hmr, _, _, _⟩ := smooth_rough_decomp y n hn1
          have hmn : m ∣ n := ⟨_, by rw [← hsm_eq, hmr]⟩
          refine Finset.mem_image.mpr ⟨n / m, Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hnx⟩,
            Nat.mul_div_cancel' hmn⟩
          exact Nat.div_pos (Nat.le_of_dvd (by omega) hmn) (by omega)
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
      exact_mod_cast hnat
    have hdiv_le : ∑ m ∈ Ms, ((x / m : ℕ) : ℝ) ≤ (∑ m ∈ Ms, (1 : ℝ) / (m : ℝ)) * (x : ℝ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun m hm => ?_
      have hmpos : (0 : ℝ) < m := by
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1
        exact_mod_cast (by omega : 0 < m)
      rw [one_div_mul_eq_div, le_div_iff₀ hmpos]
      exact_mod_cast Nat.div_mul_le_self x m
    have hdiff : ∑ m ∈ Ms, (1 : ℝ) / (m : ℝ) = a x - a M := by
      have hunion : (Finset.Icc 1 x).filter (fun m => ∀ p ∈ m.primeFactors, p ≤ y) =
          (Finset.Icc 1 M).filter (fun m => ∀ p ∈ m.primeFactors, p ≤ y) ∪ Ms := by
        ext m
        simp only [Ms, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨h1, hx⟩, hsm⟩
          by_cases hMle : m ≤ M
          · exact Or.inl ⟨⟨h1, hMle⟩, hsm⟩
          · exact Or.inr ⟨⟨by omega, hx⟩, hsm⟩
        · rintro (⟨⟨h1, hMle⟩, hsm⟩ | ⟨⟨hMlt, hx⟩, hsm⟩)
          · exact ⟨⟨h1, hMle.trans hxM.le⟩, hsm⟩
          · exact ⟨⟨by omega, hx⟩, hsm⟩
      have hdisj : Disjoint ((Finset.Icc 1 M).filter (fun m => ∀ p ∈ m.primeFactors, p ≤ y)) Ms := by
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm1).1).2
        have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm2).1).1
        omega
      have hax : a x = a M + ∑ m ∈ Ms, (1 : ℝ) / (m : ℝ) := by
        dsimp [a]
        rw [hunion, Finset.sum_union hdisj]
      linarith
    have hax_sub : a x - a M ≤ ε := by
      have hdist := hM x hxM.le M le_rfl
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmono hxM.le))] at hdist
      exact hdist.le
    calc
      (S.card : ℝ) ≤ (∑ m ∈ Ms, (1 : ℝ) / (m : ℝ)) * (x : ℝ) := hcard_le.trans hdiv_le
      _ = (a x - a M) * (x : ℝ) := by rw [hdiff]
      _ ≤ ε * (x : ℝ) := mul_le_mul_of_nonneg_right hax_sub (Nat.cast_nonneg _)

private lemma periodic_density {q : ℕ} (hq : 0 < q) (P : ℕ → Prop)
    (hper : ∀ n : ℕ, 1 ≤ n → (P (n + q) ↔ P n)) :
    Tendsto (fun x : ℕ => (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ P n} : ℝ) / (x : ℝ))
      atTop (nhds ((((Finset.Icc 1 q).filter P).card : ℝ) / (q : ℝ))) := by
  set c := ((Finset.Icc 1 q).filter P).card
  have hshift : ∀ k : ℕ, ((Finset.Icc (k * q + 1) ((k + 1) * q)).filter P).card = c := by
    intro k
    induction k with
    | zero => simp [c]
    | succ k ih =>
      rw [← ih]
      refine Finset.card_bij (fun n _ => n - q) ?_ ?_ ?_
      · intro n hn
        obtain ⟨hnI, hnP⟩ := Finset.mem_filter.mp hn
        obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hnI
        have hge : k * q + 1 ≤ n - q := by
          have : (k + 1) * q = k * q + q := by ring
          omega
        have hle : n - q ≤ (k + 1) * q := by
          have : (k + 1 + 1) * q = (k + 1) * q + q := by ring
          omega
        have hsub : n - q + q = n := by
          have : (k + 1) * q = k * q + q := by ring
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hge, hle⟩,
          (hper (n - q) (by omega)).mp (hsub.symm ▸ hnP)⟩
      · intro a ha b hb hab
        have ha1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
        have hb1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
        have : (k + 1) * q = k * q + q := by ring
        omega
      · intro b hb
        obtain ⟨hbI, hbP⟩ := Finset.mem_filter.mp hb
        obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hbI
        have h1 : (k + 1) * q + 1 ≤ b + q := by
          have : (k + 1) * q = k * q + q := by ring
          omega
        have h2 : b + q ≤ (k + 1 + 1) * q := by
          have : (k + 1 + 1) * q = (k + 1) * q + q := by ring
          omega
        exact ⟨b + q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩,
          (hper b (by omega)).mpr hbP⟩, Nat.add_sub_cancel b q⟩
  have hblock : ∀ k : ℕ, ((Finset.Icc 1 (k * q)).filter P).card = k * c := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hunion : Finset.Icc 1 ((k + 1) * q) = Finset.Icc 1 (k * q) ∪ Finset.Icc (k * q + 1) ((k + 1) * q) := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_union]
        have : (k + 1) * q = k * q + q := by ring
        omega
      have hdisj : Disjoint (Finset.Icc 1 (k * q)) (Finset.Icc (k * q + 1) ((k + 1) * q)) := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        have := (Finset.mem_Icc.mp h1).2
        have := (Finset.mem_Icc.mp h2).1
        omega
      rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
        ih, hshift k]
      ring
  have hbounds : ∀ x : ℕ, (x / q) * c ≤ Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ P n} ∧
      Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ P n} ≤ (x / q + 1) * c := by
    intro x
    have hset : {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ P n} = (((Finset.Icc 1 x).filter P : Finset ℕ) : Set ℕ) := by
      ext n; simp [and_assoc]
    rw [hset, Set.ncard_coe_finset]
    have hlo : (x / q) * q ≤ x := by rw [mul_comm]; exact Nat.mul_div_le x q
    have hhi : x ≤ (x / q + 1) * q := by
      have := Nat.lt_mul_div_succ x hq
      rw [mul_comm] at this
      omega
    constructor
    · rw [← hblock (x / q)]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hlo))
    · rw [← hblock (x / q + 1)]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hhi))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * (c : ℝ) + 1) / ε)
  refine ⟨max N 1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := (le_max_right N 1).trans hx
  have hxN : N ≤ x := (le_max_left N 1).trans hx
  have hxpos : (0 : ℝ) < x := Nat.cast_pos.mpr (by omega)
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  obtain ⟨hlo, hhi⟩ := hbounds x
  have hloR : ((x / q : ℕ) : ℝ) * (c : ℝ) ≤ (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ P n} : ℝ) := by
    exact_mod_cast hlo
  have hhiR : (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ P n} : ℝ) ≤ (((x / q : ℕ) : ℝ) + 1) * (c : ℝ) := by
    exact_mod_cast hhi
  have hdiv_le : ((x / q : ℕ) : ℝ) * (q : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast (show (x / q) * q ≤ x by rw [mul_comm]; exact Nat.mul_div_le x q)
  have hdiv_gt : (x : ℝ) < (((x / q : ℕ) : ℝ) + 1) * (q : ℝ) := by
    have := Nat.lt_mul_div_succ x hq
    rw [mul_comm] at this
    exact_mod_cast this
  have hupper : (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ P n} : ℝ) / (x : ℝ) - (c : ℝ) / (q : ℝ) ≤ (c : ℝ) / (x : ℝ) := by
    have h1 : (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ P n} : ℝ) ≤ (x : ℝ) / (q : ℝ) * (c : ℝ) + (c : ℝ) := by
      have : ((x / q : ℕ) : ℝ) ≤ (x : ℝ) / (q : ℝ) := (le_div_iff₀ hqpos).mpr hdiv_le
      nlinarith [Nat.cast_nonneg (α := ℝ) c]
    rw [sub_le_iff_le_add, div_le_iff₀ hxpos]
    have h2 : ((c : ℝ) / (q : ℝ) + (c : ℝ) / (x : ℝ)) * (x : ℝ) = (x : ℝ) / (q : ℝ) * (c : ℝ) + (c : ℝ) := by
      field_simp
    linarith
  have hlower : -((c : ℝ) / (x : ℝ)) ≤ (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ P n} : ℝ) / (x : ℝ) - (c : ℝ) / (q : ℝ) := by
    have h1 : (x : ℝ) / (q : ℝ) * (c : ℝ) - (c : ℝ) ≤ (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ P n} : ℝ) := by
      have : (x : ℝ) / (q : ℝ) - 1 ≤ ((x / q : ℕ) : ℝ) := by
        rw [sub_le_iff_le_add, div_le_iff₀ hqpos]; linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) c]
    rw [le_sub_iff_add_le, add_comm, ← sub_eq_add_neg, le_div_iff₀ hxpos]
    have h2 : ((c : ℝ) / (q : ℝ) - (c : ℝ) / (x : ℝ)) * (x : ℝ) = (x : ℝ) / (q : ℝ) * (c : ℝ) - (c : ℝ) := by
      field_simp
    linarith
  rw [Real.dist_eq, abs_lt]
  have hcx : (c : ℝ) / (x : ℝ) < ε := by
    rw [div_lt_iff₀ hxpos]
    have hlt : (2 * (c : ℝ) + 1) / ε < (x : ℝ) := hN.trans_le (Nat.cast_le.mpr hxN)
    have h2 := (div_lt_iff₀ hε).mp hlt
    linarith [Nat.cast_nonneg (α := ℝ) c]
  exact ⟨by linarith, by linarith⟩

private lemma smooth_fiber_periodic {y m : ℕ} (hm1 : 1 ≤ m) (hsm : ∀ p ∈ m.primeFactors, p ≤ y) :
    let q := m * (∏ p ∈ (Finset.range (y + 1)).filter Nat.Prime, p)
    0 < q ∧ ∀ n : ℕ, 1 ≤ n →
      ((∏ p ∈ (n + q).primeFactors.filter (· ≤ y), p ^ ((n + q).factorization p)) = m ↔
       (∏ p ∈ n.primeFactors.filter (· ≤ y), p ^ (n.factorization p)) = m) := by
  set P := ∏ p ∈ (Finset.range (y + 1)).filter Nat.Prime, p
  have hPpos : 0 < P := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  refine ⟨Nat.mul_pos (by omega) hPpos, fun n hn => ?_⟩
  rw [smooth_part_eq_iff hm1 (by omega) hsm, smooth_part_eq_iff hm1 hn hsm]
  have hdvd : m ∣ n + m * P ↔ m ∣ n := Nat.dvd_add_left (dvd_mul_right m P)
  constructor
  · rintro ⟨h1, h2⟩
    have hmn : m ∣ n := hdvd.mp h1
    refine ⟨hmn, ?_⟩
    have hdiv : (n + m * P) / m = n / m + P := by
      rw [Nat.add_mul_div_left _ _ (by omega)]
    rw [hdiv] at h2
    exact (Nat.coprime_add_self_left.mp h2)
  · rintro ⟨hmn, hcop⟩
    refine ⟨hdvd.mpr hmn, ?_⟩
    have hdiv : (n + m * P) / m = n / m + P := by
      rw [Nat.add_mul_div_left _ _ (by omega)]
    rw [hdiv]
    exact Nat.coprime_add_self_left.mpr hcop

private lemma ncard_symmDiff_sub_abs_le {A B : Set ℕ} (hA : A.Finite) (hB : B.Finite) :
    |(A.ncard : ℝ) - (B.ncard : ℝ)| ≤ ((A \ B).ncard : ℝ) + ((B \ A).ncard : ℝ) := by
  have h1 : A ⊆ B ∪ (A \ B) := fun x hx => by
    by_cases h : x ∈ B
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  have h2 : B ⊆ A ∪ (B \ A) := fun x hx => by
    by_cases h : x ∈ A
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  have hc1 : A.ncard ≤ B.ncard + (A \ B).ncard :=
    (Set.ncard_le_ncard h1 (hB.union (hA.subset Set.diff_subset))).trans (Set.ncard_union_le B (A \ B))
  have hc2 : B.ncard ≤ A.ncard + (B \ A).ncard :=
    (Set.ncard_le_ncard h2 (hA.union (hB.subset Set.diff_subset))).trans (Set.ncard_union_le A (B \ A))
  have hc1R : (A.ncard : ℝ) ≤ (B.ncard : ℝ) + ((A \ B).ncard : ℝ) := by exact_mod_cast hc1
  have hc2R : (B.ncard : ℝ) ≤ (A.ncard : ℝ) + ((B \ A).ncard : ℝ) := by exact_mod_cast hc2
  rw [abs_le]
  exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) (A \ B).ncard],
         by linarith [Nat.cast_nonneg (α := ℝ) (B \ A).ncard]⟩

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a181487.main := by
  intro h1 h2 T hT
  obtain ⟨Tstar, hTs⟩ := exists_limit_set
  let a : ℕ → ℝ := fun x => (Set.ncard {k : ℕ | k ≤ x ∧ k ∈ T} : ℝ) / (x : ℝ)
  suffices hc : CauchySeq a from cauchySeq_tendsto_of_complete hc
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hε6 : 0 < ε / 6 := by linarith
  -- Choose B from H1 with ε/12
  obtain ⟨B, hBpos, hB⟩ := h1 (ε / 12) (by linarith)
  -- Choose η from H2 with ε/12
  obtain ⟨η, hηpos, hH2ev⟩ := h2 Tstar hTs (ε / 12) (by linarith)
  -- Choose y from H1 for δ = η / B
  obtain ⟨y, hypos, hH1ev⟩ := hB (η / B) (div_pos hηpos hBpos)
  -- Choose M for y-smooth tail with ε/12
  obtain ⟨M, hMtail⟩ := smooth_tail_small y (show (0 : ℝ) < ε / 12 by linarith)
  -- Define the finite set F of y-smooth m ≤ M in Tstar
  let sm : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors.filter (· ≤ y), p ^ (n.factorization p)
  let F : Finset ℕ := (Finset.Icc 1 M).filter (fun m => (∀ p ∈ m.primeFactors, p ≤ y) ∧ m ∈ Tstar)
  -- Each fiber {n ∈ [1, x] : sm n = m} has an asymptotic density δ_m
  have hfib : ∀ m ∈ F, ∃ δ : ℝ,
      Tendsto (fun x : ℕ => (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ sm n = m} : ℝ) / (x : ℝ))
        atTop (nhds δ) := by
    intro m hm
    obtain ⟨hmI, hsm, _⟩ := Finset.mem_filter.mp hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmI).1
    obtain ⟨hqpos, hper⟩ := smooth_fiber_periodic hm1 hsm
    exact ⟨_, periodic_density hqpos (fun n => sm n = m) hper⟩
  choose δf hδf using hfib
  let δG : ℝ := ∑ m ∈ F.attach, δf m.1 m.2
  -- The sum of fiber densities converges to δG
  have hG_tendsto : Tendsto
      (fun x : ℕ => (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ sm n ∈ F} : ℝ) / (x : ℝ))
      atTop (nhds δG) := by
    have hsum_t : Tendsto
        (fun x : ℕ => ∑ m ∈ F.attach, (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ sm n = m.1} : ℝ) / (x : ℝ))
        atTop (nhds δG) :=
      tendsto_finset_sum _ fun m _ => hδf m.1 m.2
    refine hsum_t.congr fun x => ?_
    rw [← Finset.sum_div]
    congr 1
    have hset : {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ sm n ∈ F} =
        (((Finset.Icc 1 x).filter (fun n => sm n ∈ F) : Finset ℕ) : Set ℕ) := by
      ext n; simp [and_assoc]
    rw [hset, Set.ncard_coe_finset]
    have hnat : ((Finset.Icc 1 x).filter (fun n => sm n ∈ F)).card =
        ∑ m ∈ F.attach, Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ sm n = m.1} := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (t := F)
        (g := sm) (fun n hn => (Finset.mem_filter.mp hn).2), ← Finset.sum_attach F]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_const, smul_eq_mul, mul_one]
      have hsub : ((Finset.Icc 1 x).filter (fun n => sm n ∈ F)).filter (fun n => sm n = m.1) =
          (Finset.Icc 1 x).filter (fun n => sm n = m.1) := by
        ext n
        simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ m.2⟩, h.2⟩⟩
      rw [hsub]
      have hset' : {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ sm n = m.1} =
          (((Finset.Icc 1 x).filter (fun n => sm n = m.1) : Finset ℕ) : Set ℕ) := by
        ext n; simp [and_assoc]
      rw [hset', Set.ncard_coe_finset]
    exact_mod_cast hnat.symm
  -- Eventually |G_x / x - δG| < ε / 6
  have hG_ev : ∀ᶠ x : ℕ in atTop,
      |(Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ sm n ∈ F} : ℝ) / (x : ℝ) - δG| < ε / 6 := by
    rw [Metric.tendsto_atTop] at hG_tendsto
    obtain ⟨N, hN⟩ := hG_tendsto (ε / 6) hε6
    exact eventually_atTop.mpr ⟨N, fun x hx => by simpa [Real.dist_eq] using hN x hx⟩
  -- Eventually M / x ≤ ε / 12
  have hM_ev : ∀ᶠ x : ℕ in atTop, (M : ℝ) ≤ (ε / 12) * (x : ℝ) := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((M : ℝ) / (ε / 12))
    exact eventually_atTop.mpr ⟨N, fun x hx => by
      have hlt : (M : ℝ) / (ε / 12) < (x : ℝ) := hN.trans_le (Nat.cast_le.mpr hx)
      have hmul := (div_lt_iff₀ (show (0 : ℝ) < ε / 12 by linarith)).mp hlt
      linarith⟩
  -- Combine all eventually conditions
  have hall : ∀ᶠ x : ℕ in atTop, |a x - δG| < ε / 2 := by
    filter_upwards [hH1ev, hH2ev, hG_ev, hM_ev, eventually_ge_atTop 1] with x hx1 hx2 hxG hxM hxpos1
    have hxpos : (0 : ℝ) < x := Nat.cast_pos.mpr (by omega)
    let Aset : Set ℕ := {k : ℕ | 1 ≤ k ∧ k ≤ x ∧ k ∈ T}
    let Gset : Set ℕ := {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ sm n ∈ F}
    have hA_eq : {k : ℕ | k ≤ x ∧ k ∈ T} = Aset := by
      ext k
      simp only [Set.mem_setOf_eq, Aset]
      exact ⟨fun ⟨hle, hkT⟩ => ⟨Nat.pos_of_ne_zero (fun h0 => not_mem_zero hT (h0 ▸ hkT)), hle, hkT⟩,
        fun ⟨_, hle, hkT⟩ => ⟨hle, hkT⟩⟩
    -- Bad sets covering (Aset \ Gset) ∪ (Gset \ Aset)
    let B1 : Set ℕ := {n : ℕ | 1 ≤ n ∧ n ≤ x ∧
      (B * (n : ℝ) < (∑ d ∈ n.divisors, (d : ℝ)) ∨
        η / B ≤ ∑ v ∈ n.divisors.filter (fun v => 1 < v ∧ ∀ p ∈ v.primeFactors, y < p),
          (1 : ℝ) / (v : ℝ))}
    let B2 : Set ℕ := {n : ℕ | 1 ≤ n ∧ n ≤ x ∧
      ∃ d : ℕ, d ∣ n ∧ d ∉ Tstar ∧
        (1 - η) * (d : ℝ) < (∑ u ∈ d.properDivisors.filter (fun u => u ∉ Tstar), (u : ℝ))}
    let B3 : Set ℕ := {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ M < sm n}
    let B4 : Set ℕ := {n : ℕ | 1 ≤ n ∧ n ≤ M}
    have hfinI : ∀ S : Set ℕ, (∀ n ∈ S, n ≤ x) → S.Finite := fun S hS =>
      (Set.finite_le_nat x).subset hS
    have hfinA : Aset.Finite := hfinI Aset (fun _ h => h.2.1)
    have hfinG : Gset.Finite := hfinI Gset (fun _ h => h.2.1)
    have hfinB1 : B1.Finite := hfinI B1 (fun _ h => h.2.1)
    have hfinB2 : B2.Finite := hfinI B2 (fun _ h => h.2.1)
    have hfinB3 : B3.Finite := hfinI B3 (fun _ h => h.2.1)
    have hfinB4 : B4.Finite := (Set.finite_le_nat M).subset (fun _ h => h.2)
    have hcover : ∀ n : ℕ, 1 ≤ n → n ≤ x → n ∉ B1 → n ∉ B2 → n ∉ B3 → n ∉ B4 →
        (n ∈ T ↔ sm n ∈ F) := by
      intro n hn1 hnx hn1' hn2' hn3' hn4'
      obtain ⟨hm1, hr1, hmr, hcop, hsm, hrg⟩ := smooth_rough_decomp y n hn1
      set m := sm n
      set r := ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ y), p ^ (n.factorization p)
      have hmle : m ≤ M := by
        by_contra! hgt
        exact hn3' ⟨hn1, hnx, hgt⟩
      have hr_gt1 : 1 < r := by
        by_contra! hrle
        have hreq : r = 1 := by omega
        have hnm : n = m := by rw [← hmr, hreq, mul_one]
        exact hn4' ⟨hn1, hnm ▸ hmle⟩
      have hσ : (∑ d ∈ (m * r).divisors, (d : ℝ)) ≤ B * ((m * r : ℕ) : ℝ) := by
        rw [hmr]
        by_contra! hgt
        exact hn1' ⟨hn1, hnx, Or.inl hgt⟩
      have hrt : (∑ u ∈ r.properDivisors, (u : ℝ)) / (r : ℝ) < η / B := by
        rw [sum_properDivisors_div_eq_roughTail hm1 hr1 hmr hsm hrg]
        by_contra! hge
        exact hn1' ⟨hn1, hnx, Or.inr hge⟩
      have hgap : ∀ d : ℕ, d ∣ m * r → d ∉ Tstar →
          (∑ u ∈ d.properDivisors.filter (fun u => u ∉ Tstar), (u : ℝ)) ≤ (1 - η) * (d : ℝ) := by
        intro d hd hnotTs
        by_contra! hgt
        exact hn2' ⟨hn1, hnx, d, hmr ▸ hd, hnotTs, hgt⟩
      have hstab : n ∈ T ↔ m ∈ Tstar := by
        rw [← hmr]
        exact stabilization hT hTs hm1 hr_gt1 hcop hBpos hηpos hσ hrt hgap
      rw [hstab]
      simp only [F, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun h => ⟨⟨hm1, hmle⟩, hsm, h⟩, fun h => h.2.2⟩
    have hdiff_sub : ∀ S : Set ℕ, (S = Aset \ Gset ∨ S = Gset \ Aset) →
        S ⊆ B1 ∪ B2 ∪ B3 ∪ B4 := by
      intro S hS n hn
      have hn1 : 1 ≤ n := by rcases hS with rfl | rfl; exact hn.1.1; exact hn.1.1
      have hnx : n ≤ x := by rcases hS with rfl | rfl; exact hn.1.2.1; exact hn.1.2.1
      by_contra hnot
      simp only [Set.mem_union, not_or] at hnot
      obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4⟩ := hnot
      have hiff := hcover n hn1 hnx hb1 hb2 hb3 hb4
      rcases hS with rfl | rfl
      · exact hn.2 ⟨hn1, hnx, hiff.mp hn.1.2.2⟩
      · exact hn.2 ⟨hn1, hnx, hiff.mpr hn.1.2.2⟩
    have hB_card : ((B1 ∪ B2 ∪ B3 ∪ B4).ncard : ℝ) ≤ (ε / 3) * (x : ℝ) := by
      have hle1 : (B1 ∪ B2 ∪ B3 ∪ B4).ncard ≤ B1.ncard + B2.ncard + B3.ncard + B4.ncard := by
        calc
          (B1 ∪ B2 ∪ B3 ∪ B4).ncard ≤ (B1 ∪ B2 ∪ B3).ncard + B4.ncard := Set.ncard_union_le _ _
          _ ≤ (B1 ∪ B2).ncard + B3.ncard + B4.ncard := by linarith [Set.ncard_union_le (B1 ∪ B2) B3]
          _ ≤ B1.ncard + B2.ncard + B3.ncard + B4.ncard := by linarith [Set.ncard_union_le B1 B2]
      have hB4c : B4.ncard ≤ M := by
        have hsub : B4 = ((Finset.Icc 1 M : Finset ℕ) : Set ℕ) := by ext n; simp [B4]
        rw [hsub, Set.ncard_coe_finset]
        simp
      have hle1R : ((B1 ∪ B2 ∪ B3 ∪ B4).ncard : ℝ) ≤
          (B1.ncard : ℝ) + (B2.ncard : ℝ) + (B3.ncard : ℝ) + (B4.ncard : ℝ) := by exact_mod_cast hle1
      have hB3c : (B3.ncard : ℝ) ≤ (ε / 12) * (x : ℝ) := hMtail x
      have hB4R : (B4.ncard : ℝ) ≤ (M : ℝ) := by exact_mod_cast hB4c
      linarith
    have hfinU : (B1 ∪ B2 ∪ B3 ∪ B4).Finite := ((hfinB1.union hfinB2).union hfinB3).union hfinB4
    have hAG : ((Aset \ Gset).ncard : ℝ) ≤ ((B1 ∪ B2 ∪ B3 ∪ B4).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard (hdiff_sub _ (Or.inl rfl)) hfinU
    have hGA : ((Gset \ Aset).ncard : ℝ) ≤ ((B1 ∪ B2 ∪ B3 ∪ B4).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard (hdiff_sub _ (Or.inr rfl)) hfinU
    have habs_diff : |a x - (Gset.ncard : ℝ) / (x : ℝ)| ≤ 2 * (ε / 3) := by
      dsimp [a]
      rw [hA_eq, ← sub_div, abs_div, abs_of_pos hxpos, div_le_iff₀ hxpos]
      have hsd := ncard_symmDiff_sub_abs_le hfinA hfinG
      linarith
    -- Actually tighten ε/12 -> ε/24? Wait: 2*(ε/3) + ε/6 = 5ε/6; wait we want < ε/2!
    -- Notice (A \ G) and (G \ A) are DISJOINT subsets of U, so (A\G).ncard + (G\A).ncard ≤ U.ncard!
    have hdisj_diff : Disjoint (Aset \ Gset) (Gset \ Aset) :=
      Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.1
    have hsum_diff : ((Aset \ Gset).ncard : ℝ) + ((Gset \ Aset).ncard : ℝ) ≤
        ((B1 ∪ B2 ∪ B3 ∪ B4).ncard : ℝ) := by
      have hnat : (Aset \ Gset).ncard + (Gset \ Aset).ncard ≤ (B1 ∪ B2 ∪ B3 ∪ B4).ncard := by
        rw [← Set.ncard_union_eq hdisj_diff (hfinA.subset Set.diff_subset) (hfinG.subset Set.diff_subset)]
        exact Set.ncard_le_ncard (Set.union_subset (hdiff_sub _ (Or.inl rfl)) (hdiff_sub _ (Or.inr rfl))) hfinU
      exact_mod_cast hnat
    have habs_tight : |a x - (Gset.ncard : ℝ) / (x : ℝ)| ≤ ε / 3 := by
      dsimp [a]
      rw [hA_eq, ← sub_div, abs_div, abs_of_pos hxpos, div_le_iff₀ hxpos]
      exact (ncard_symmDiff_sub_abs_le hfinA hfinG).trans (hsum_diff.trans hB_card)
    have htri : |a x - δG| ≤ |a x - (Gset.ncard : ℝ) / (x : ℝ)| + |(Gset.ncard : ℝ) / (x : ℝ) - δG| := by
      simpa using abs_sub_le (a x) ((Gset.ncard : ℝ) / (x : ℝ)) δG
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp hall
  refine ⟨N, fun i hi j hj => ?_⟩
  rw [Real.dist_eq]
  have h1 := hN i hi
  have h2 := hN j hj
  have htri : |a i - a j| ≤ |a i - δG| + |a j - δG| := by
    have := abs_sub_le (a i) δG (a j)
    rwa [abs_sub_comm δG (a j)] at this
  linarith

end OMA.R_oeis_a181487_R1
