import FormalConjectures.ErdosProblems.«536»

/-!
# Erdős Problem 536

The discrete transfer below is reproduced from reductions/Erdos536.erdos_536.R1.lean
in open-math-agents (Apache-2.0, contribution by @AndrewG179).
https://www.apache.org/licenses/LICENSE-2.0

The balanced pair-product cube approach is due to S. Wang, *A Proposed Complete
Solution to Erdős Problem 536*, Sections 4–7. Here a finite count of reduced residue
blocks transfers an average vertex overlap to ordinary counting with explicit error.
-/

namespace OMA.R_Erdos536_erdos_536_R1

open Finset Filter
open scoped BigOperators

/-- Arbitrarily good coverage of the reduced-residue divisor law by balanced LCM cubes. -/
def H1 : Prop :=
  ∀ (h : ℕ) (η : ℝ), 0 < η →
    let W := Fin h → ZMod 3
    ∃ (Q : ℕ) (C : Finset (W → ℕ)) (mass : (W → ℕ) → ℝ), 0 < Q ∧
      (∀ c ∈ C, Function.Injective c ∧ (∀ w, c w ∣ Q) ∧
        (∀ w, c w ≤ 2 * c 0 ∧ c 0 ≤ 2 * c w) ∧
        (∀ x y z, x + y = z + z →
          (c x).lcm (c z) = (c z).lcm (c y) ∧
          (c z).lcm (c y) = (c x).lcm (c y))) ∧
      (∀ c ∈ C, 0 ≤ mass c) ∧ (∑ c ∈ C, mass c) ≤ 1 ∧
      1 - η ≤ ∑ d ∈ Q.divisors, min
        (((Icc 1 Q).filter (fun r => r.Coprime Q)).card / ((d : ℝ) * Q))
        (∑ c ∈ C, ∑ w : W, if c w = d then mass c / (Fintype.card W : ℝ) else 0)

/-- The addition-table density bound needed in the cube sections. -/
def H2 : Prop :=
  ∀ α : ℝ, 0 < α → ∃ h : ℕ, ∀ B : Finset (Fin h → ZMod 3),
    ThreeAPFree (B : Set (Fin h → ZMod 3)) →
      (B.card : ℝ) ≤ α * Fintype.card (Fin h → ZMod 3)

theorem roth_bound : H2 := by
  intro α hα
  let h := cornersTheoremBound α
  have hh : cornersTheoremBound α ≤ Fintype.card (Fin h → ZMod 3) := by
    simpa [Fintype.card_fun, ZMod.card, h] using
      (Nat.lt_pow_self (a := 3) (n := h) (by decide)).le
  exact ⟨h, fun B hfree =>
    le_of_not_ge fun hB => roth_3ap_theorem α hα hh B hB hfree⟩

/-- Counting in complete reduced-residue blocks gives an error independent of the cutoff N. -/
theorem discrete_transfer {W : Type*} [Fintype W] [DecidableEq W] [Zero W] [Nonempty W]
    {Q N : ℕ} (hQ : 0 < Q) {C : Finset (W → ℕ)} {mass : (W → ℕ) → ℝ}
    (hDvd : ∀ c ∈ C, ∀ w, c w ∣ Q)
    (hBalance : ∀ c ∈ C, ∀ w, c w ≤ 2 * c 0 ∧ c 0 ≤ 2 * c w)
    (hm : ∀ c ∈ C, 0 ≤ mass c) (hmass : ∑ c ∈ C, mass c ≤ 1)
    (α η : ℝ) (hα : 0 < α)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 N)
    (hsection : ∀ c ∈ C, ∀ m : ℕ, 0 < m →
      ((univ.filter fun w => m * c w ∈ A).card : ℝ) ≤ α * Fintype.card W) :
    let Residues := fun Q : ℕ => (Icc 1 Q).filter fun r => r.Coprime Q
    let rootMass := fun Q d : ℕ => ((Residues Q).card : ℝ) / (↑d * ↑Q)
    let q := fun d : ℕ => ∑ c ∈ C, ∑ w : W,
      if c w = d then mass c / (Fintype.card W : ℝ) else 0
    1 - η ≤ ∑ d ∈ Q.divisors, min (rootMass Q d) (q d) →
    (A.card : ℝ) ≤ (η + 4 * α) * N + Q.divisors.card * (Residues Q).card := by
  classical
  intro Residues rootMass q hcover
  let atPoint (Q d : ℕ) (v : ℕ × ℕ) : ℕ := d * (Q * v.1 + v.2)
  let rect (Q d N : ℕ) : Finset (ℕ × ℕ) := range (N / (d * Q)) ×ˢ Residues Q
  let inside (Q d N : ℕ) (A : Finset ℕ) : Finset (ℕ × ℕ) :=
    (rect Q d N).filter fun v => atPoint Q d v ∈ A
  let missing (Q d N : ℕ) (A : Finset ℕ) : Finset (ℕ × ℕ) :=
    (rect Q d N).filter fun v => atPoint Q d v ∉ A
  let scale (Q d N : ℕ) (A : Finset ℕ) : ℝ :=
    ((d : ℝ) * Q / (Residues Q).card) * (inside Q d N A).card
  have residue_pos {Q : ℕ} (hQ : 0 < Q) : 0 < (Residues Q).card := by
    apply card_pos.mpr
    exact ⟨1, by simp [Residues, Nat.succ_le_of_lt hQ]⟩

  -- The divisor is recovered by a gcd, then the reduced residue and block are unique.
  have point_injective {Q : ℕ} (hQ : 0 < Q) :
      Set.InjOn (fun v : ℕ × (ℕ × ℕ) => atPoint Q v.1 v.2)
        {v | v.1 ∣ Q ∧ v.2.2 ∈ Residues Q} := by
    rintro ⟨d,k,r⟩ hd ⟨e,l,s⟩ he heq
    obtain ⟨hd, hr⟩ := hd
    obtain ⟨he, hs⟩ := he
    obtain ⟨hr, hrc⟩ := mem_filter.mp hr
    obtain ⟨hs, hsc⟩ := mem_filter.mp hs
    have hk : (Q * k + r).Coprime Q := by
      exact (Nat.coprime_mul_left_add_left r Q k).mpr hrc
    have hl : (Q * l + s).Coprime Q := by
      exact (Nat.coprime_mul_left_add_left s Q l).mpr hsc
    change d * (Q * k + r) = e * (Q * l + s) at heq
    have hde : d = e := by
      have hg := congrArg (fun t => t.gcd Q) heq
      simpa [Nat.mul_comm d, Nat.mul_comm e, Nat.gcd_mul_of_coprime_of_dvd hk hd,
        Nat.gcd_mul_of_coprime_of_dvd hl he] using hg
    subst e
    have hd0 := Nat.pos_of_dvd_of_pos hd hQ
    have hkl := Nat.eq_of_mul_eq_mul_left hd0 heq
    obtain ⟨hr₁, hr₂⟩ := mem_Icc.mp hr
    obtain ⟨hs₁, hs₂⟩ := mem_Icc.mp hs
    have hle {x y a b : ℕ} (hxy : x < y) (ha : a ≤ Q) (hb : 1 ≤ b) :
        Q * x + a < Q * y + b := by
      calc
        Q * x + a ≤ Q * (x + 1) := by rw [mul_add, mul_one]; omega
        _ ≤ Q * y := Nat.mul_le_mul_left _ (by omega)
        _ < Q * y + b := by omega
    have : k = l := by
      rcases lt_trichotomy k l with h | h | h
      · exact False.elim ((hle h hr₂ hs₁).ne hkl)
      · exact h
      · exact False.elim ((hle h hs₂ hr₁).ne hkl.symm)
    subst l
    congr 2
    omega

  have point_mem {Q N d : ℕ} (hQ : 0 < Q) (hd : d ∣ Q)
      {v : ℕ × ℕ} (hv : v ∈ rect Q d N) : atPoint Q d v ∈ Icc 1 N := by
    obtain ⟨hk, hr⟩ := mem_product.mp hv
    have hr := mem_Icc.mp (mem_filter.mp hr).1
    have hd0 := Nat.pos_of_dvd_of_pos hd hQ
    have hm : v.1 + 1 ≤ N / (d * Q) := mem_range.mp hk
    have hbound := (Nat.le_div_iff_mul_le (Nat.mul_pos hd0 hQ)).mp hm
    apply mem_Icc.mpr
    constructor
    · unfold atPoint
      have : 0 < Q * v.1 + v.2 := by omega
      exact Nat.mul_pos hd0 this
    · calc
        atPoint Q d v ≤ d * (Q * (v.1 + 1)) := by
          unfold atPoint
          apply Nat.mul_le_mul_left
          rw [mul_add, mul_one]
          omega
        _ ≤ N := by simpa only [mul_assoc, mul_left_comm, mul_comm] using hbound

  -- Missing points across distinct divisors are disjoint members of the complement of A.
  have missing_bound {Q N : ℕ} (hQ : 0 < Q) (A : Finset ℕ) (hA : A ⊆ Icc 1 N) :
      (∑ d ∈ Q.divisors, (missing Q d N A).card) + A.card ≤ N := by
    let B := Q.divisors.sigma (fun d => missing Q d N A)
    have hsub : ∀ v ∈ B, atPoint Q v.1 v.2 ∈ (Icc 1 N) \ A := by
      rintro ⟨d,v⟩ hv
      obtain ⟨hd, hv⟩ := mem_sigma.mp hv
      obtain ⟨hv, hn⟩ := mem_filter.mp hv
      exact mem_sdiff.mpr ⟨point_mem hQ (Nat.mem_divisors.mp hd).1 hv, hn⟩
    have hinj : Set.InjOn (fun v : Σ _ : ℕ, ℕ × ℕ => atPoint Q v.1 v.2) B := by
      rintro ⟨d,v⟩ hd ⟨e,w⟩ he h
      obtain ⟨hd, hv⟩ := mem_sigma.mp hd
      obtain ⟨he, hw⟩ := mem_sigma.mp he
      have hp := point_injective hQ
        (x₁ := (d,v)) (x₂ := (e,w))
        ⟨(Nat.mem_divisors.mp hd).1, (mem_product.mp (mem_filter.mp hv).1).2⟩
        ⟨(Nat.mem_divisors.mp he).1, (mem_product.mp (mem_filter.mp hw).1).2⟩ h
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      rfl
    have hB := card_le_card_of_injOn (fun v : Σ _ : ℕ, ℕ × ℕ => atPoint Q v.1 v.2)
      hsub hinj
    rw [show B.card = _ from card_sigma .., card_sdiff_of_subset hA, Nat.card_Icc] at hB
    have hcard := card_le_card hA
    rw [Nat.card_Icc] at hcard
    omega

  have inside_add_missing (Q d N : ℕ) (A : Finset ℕ) :
      (inside Q d N A).card + (missing Q d N A).card =
        (N / (d * Q)) * (Residues Q).card := by
    unfold inside missing
    rw [card_filter_add_card_filter_not]
    simp [rect]

  -- Compare the complete blocks for all words with one common larger rectangle.
  have scale_bound {c : W → ℕ} (hC : c ∈ C) :
      (∑ w : W, scale Q (c w) N A) ≤
        (Fintype.card (W) : ℝ) * (4 * α * N) := by
    let L := 2 * N / (c 0 * Q)
    let B := range L ×ˢ Residues Q
    have hc0 : 0 < c 0 := Nat.pos_of_dvd_of_pos (hDvd c hC 0) hQ
    have hR : (0 : ℝ) < (Residues Q).card := by exact_mod_cast residue_pos hQ
    have hsub (w : W) : inside Q (c w) N A ⊆ B := by
      intro v hv
      obtain ⟨hv, _⟩ := mem_filter.mp hv
      obtain ⟨hv, hr⟩ := mem_product.mp hv
      have hw0 := Nat.pos_of_dvd_of_pos (hDvd c hC w) hQ
      have hkv := (Nat.le_div_iff_mul_le (Nat.mul_pos hw0 hQ)).mp
        (show v.1 + 1 ≤ N / (c w * Q) from mem_range.mp hv)
      apply mem_product.mpr
      refine ⟨mem_range.mpr ((Nat.le_div_iff_mul_le (Nat.mul_pos hc0 hQ)).mpr ?_), hr⟩
      calc
        (v.1 + 1) * (c 0 * Q) ≤ (v.1 + 1) * ((2 * c w) * Q) := by gcongr; exact (hBalance c hC w).2
        _ = 2 * ((v.1 + 1) * (c w * Q)) := by ac_rfl
        _ ≤ 2 * N := Nat.mul_le_mul_left _ hkv
    have hswap : (∑ w : W, ((inside Q (c w) N A).card : ℝ)) =
        ∑ v ∈ B, ((univ.filter fun w => v ∈ inside Q (c w) N A).card : ℝ) := by
      simp_rw [← sum_boole]
      rw [sum_comm]
      apply sum_congr rfl
      intro w _
      rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr (hsub w)]
    have hcount : (∑ w : W, ((inside Q (c w) N A).card : ℝ)) ≤
        (L : ℝ) * (Residues Q).card * (α * Fintype.card (W)) := by
      rw [hswap]
      calc
        _ ≤ ∑ _v ∈ B, α * (Fintype.card (W) : ℝ) := by
          apply sum_le_sum
          intro v hv
          have hr := mem_Icc.mp (mem_filter.mp (mem_product.mp hv).2).1
          have hm : 0 < Q * v.1 + v.2 := by omega
          have hcard : (univ.filter fun w => v ∈ inside Q (c w) N A).card ≤
              (univ.filter fun w => (Q * v.1 + v.2) * c w ∈ A).card :=
            card_le_card fun w hw => by
              have hp := (mem_filter.mp (mem_filter.mp hw).2).2
              exact mem_filter.mpr ⟨mem_univ _, by simpa [atPoint, Nat.mul_comm] using hp⟩
          exact (Nat.cast_le.mpr hcard).trans (hsection c hC _ hm)
        _ = _ := by simp [B]
    have hL : (L : ℝ) * ((c 0 : ℝ) * Q) ≤ 2 * N := by
      exact_mod_cast Nat.div_mul_le_self (2 * N) (c 0 * Q)
    have hcoef : 0 ≤ (2 * (c 0 : ℝ) * Q) / (Residues Q).card := by positivity
    calc
      (∑ w : W, scale Q (c w) N A) ≤
          ∑ w : W, ((2 * (c 0 : ℝ) * Q) / (Residues Q).card) *
            ((inside Q (c w) N A).card : ℝ) := by
        apply sum_le_sum
        intro w _
        unfold scale
        gcongr
        exact_mod_cast (hBalance c hC w).1
      _ ≤ ((2 * (c 0 : ℝ) * Q) / (Residues Q).card) *
            ((L : ℝ) * (Residues Q).card * (α * Fintype.card (W))) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hcount hcoef
      _ = 2 * ((L : ℝ) * ((c 0 : ℝ) * Q)) * (α * Fintype.card (W)) := by
        field_simp
      _ ≤ 2 * (2 * (N : ℝ)) * (α * Fintype.card (W)) := by
        gcongr
      _ = _ := by ring

  -- The minimum of the two masses lets us count omissions with coefficient at most one.
  have mass_point_bound {Q d N : ℕ} (hQ : 0 < Q) (hd : d ∣ Q)
      (A : Finset ℕ) (q : ℝ) (hq : 0 ≤ q) :
      (N : ℝ) * min (rootMass Q d) q ≤
        (missing Q d N A).card + (Residues Q).card + q * scale Q d N A := by
    let r : ℝ := (Residues Q).card
    let v : ℝ := (d : ℝ) * Q
    have hr : 0 < r := Nat.cast_pos.mpr (residue_pos hQ)
    have hv : 0 < v := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos hd hQ)) (Nat.cast_pos.mpr hQ)
    have hdiv : (N : ℝ) < (((N / (d * Q) : ℕ) : ℝ) + 1) * v := by
      have hnat := (Nat.div_lt_iff_lt_mul (Nat.mul_pos (Nat.pos_of_dvd_of_pos hd hQ) hQ)).mp
        (Nat.lt_succ_self (N / (d * Q)))
      have hreal : (N : ℝ) < (((N / (d * Q)).succ * (d * Q) : ℕ) : ℝ) :=
        Nat.cast_lt.mpr hnat
      simpa only [Nat.cast_mul, Nat.cast_succ, v] using hreal
    have h₁ : (N : ℝ) * (r / v) ≤ (inside Q d N A).card + (missing Q d N A).card + r := by
      have he : ((inside Q d N A).card : ℝ) + (missing Q d N A).card =
          ((N / (d * Q) : ℕ) : ℝ) * r := by
        dsimp only [r]
        exact_mod_cast inside_add_missing Q d N A
      rw [he, ← mul_div_assoc, div_le_iff₀ hv]
      convert mul_le_mul_of_nonneg_right hdiv.le hr.le using 1
      ring
    let k := min (rootMass Q d) q / (r / v)
    have hk : 0 ≤ k := div_nonneg (le_min (div_nonneg hr.le hv.le) hq) (div_nonneg hr.le hv.le)
    have hk₁ : k ≤ 1 := (div_le_iff₀ (div_pos hr hv)).mpr (by rw [one_mul]; exact min_le_left _ _)
    have hk₂ : k ≤ q * (v / r) := by
      apply (div_le_iff₀ (div_pos hr hv)).mpr
      have hcancel : q * (v / r) * (r / v) = q := by field_simp
      rw [hcancel]
      exact min_le_right _ _
    calc
      (N : ℝ) * min (rootMass Q d) q = k * ((N : ℝ) * (r / v)) := by
        dsimp only [k]
        field_simp
      _ ≤ k * ((inside Q d N A).card + (missing Q d N A).card + r) :=
        mul_le_mul_of_nonneg_left h₁ hk
      _ = k * (inside Q d N A).card + k * ((missing Q d N A).card + r) := by ring
      _ ≤ (q * (v / r)) * (inside Q d N A).card + 1 * ((missing Q d N A).card + r) :=
        add_le_add (mul_le_mul_of_nonneg_right hk₂ (by positivity))
          (mul_le_mul_of_nonneg_right hk₁ (by positivity))
      _ = _ := by unfold scale; change _ = _ + r + q * (v / r * _); ring

  have vertexMass_nonneg (d : ℕ) : 0 ≤ q d := by
    unfold q
    apply sum_nonneg
    intro c hc
    apply sum_nonneg
    intro w _
    split_ifs
    · exact div_nonneg (hm c hc) (by positivity)
    · rfl

  have vertex_sum (f : ℕ → ℝ) :
      (∑ d ∈ Q.divisors, q d * f d) =
        ∑ c ∈ C, (mass c / Fintype.card (W)) * ∑ w : W, f (c w) := by
    simp only [q, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro c hc
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro w _
    have hd := Nat.mem_divisors.mpr ⟨hDvd c hc w, hQ.ne'⟩
    simp_rw [ite_mul, zero_mul]
    rw [sum_eq_single_of_mem (c w) hd]
    · simp
    · intro d _ hne
      rw [if_neg hne.symm]

  let err : ℝ := Q.divisors.card * (Residues Q).card
  have hcap : (∑ d ∈ Q.divisors, q d * scale Q d N A) ≤ 4 * α * N := by
    calc
      _ = ∑ c ∈ C, (mass c / Fintype.card (W)) * ∑ w : W, scale Q (c w) N A :=
        vertex_sum _
      _ ≤ ∑ c ∈ C, (mass c / Fintype.card (W)) *
          ((Fintype.card (W) : ℝ) * (4 * α * N)) := by
        apply sum_le_sum
        intro c hc
        exact mul_le_mul_of_nonneg_left (scale_bound hc)
          (by positivity [hm c hc])
      _ = (∑ c ∈ C, mass c) * (4 * α * N) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro c _
        have hW : (Fintype.card (W) : ℝ) ≠ 0 := by positivity
        field_simp
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hmass (by positivity : 0 ≤ 4 * α * N)
  have hmissing : (∑ d ∈ Q.divisors, ((missing Q d N A).card : ℝ)) + (A.card : ℝ) ≤ N := by
    exact_mod_cast missing_bound hQ A hA
  have hfull : (N : ℝ) * (1 - η) ≤
      (∑ d ∈ Q.divisors, ((missing Q d N A).card : ℝ)) + err + 4 * α * N := by
    calc
      _ ≤ ∑ d ∈ Q.divisors, (N : ℝ) * min (rootMass Q d) (q d) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hcover (by positivity)
      _ ≤ ∑ d ∈ Q.divisors,
          (((missing Q d N A).card : ℝ) + (Residues Q).card + q d * scale Q d N A) := by
        apply sum_le_sum
        intro d hd
        exact mass_point_bound hQ (Nat.mem_divisors.mp hd).1 A _ (vertexMass_nonneg d)
      _ ≤ _ := by
        simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
        exact add_le_add_right hcap _
  dsimp [err] at hfull
  linarith


theorem main : H1 → H2 → type_of% @Erdos536.erdos_536 := by
  intro h₁ h₂ ε hε
  let α := ε / 16
  have hα : 0 < α := by positivity
  obtain ⟨h, hroth⟩ := h₂ α hα
  obtain ⟨Q, C, mass, hQ, hC, hm, hmass, hc⟩ := h₁ h (ε / 4) (by positivity)
  let r := ((Icc 1 Q).filter fun t => t.Coprime Q).card
  let err : ℝ := Q.divisors.card * r
  filter_upwards [eventually_ge_atTop (⌊2 * err / ε⌋₊ + 1)] with N hN A hA hAε
  by_contra hfree
  have hsection (c : (Fin h → ZMod 3) → ℕ) (hmem : c ∈ C) (m : ℕ) (hm : 0 < m) :
      ((univ.filter fun w => m * c w ∈ A).card : ℝ) ≤ α * Fintype.card (Fin h → ZMod 3) := by
    apply hroth
    intro x hx z hz y hy hline
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hx hz hy
    obtain ⟨h₁, h₂⟩ := (hC c hmem).2.2.2 x y z hline
    have he₁ : (m * c x).lcm (m * c z) = (m * c z).lcm (m * c y) := by
      simp only [Nat.lcm_mul_left, h₁]
    have he₂ : (m * c z).lcm (m * c y) = (m * c x).lcm (m * c y) := by
      simp only [Nat.lcm_mul_left, h₂]
    have hneq : m * c x = m * c z ∨ m * c z = m * c y ∨ m * c x = m * c y := by
      by_contra hc'
      push Not at hc'
      exact hfree ⟨_, hx, _, hz, _, hy, by simp [hc'.1, hc'.2.1, hc'.2.2], he₁, he₂⟩
    have hcancel {a b : Fin h → ZMod 3} (he : m * c a = m * c b) : a = b :=
      (hC c hmem).1 (Nat.eq_of_mul_eq_mul_left hm he)
    rcases hneq with he | he | he
    · exact hcancel he
    · exact add_right_cancel ((hcancel he).symm ▸ hline)
    · have hxy := hcancel he
      have ht : (2 : ZMod 3) * 2 = 1 := by decide
      have heval : ∀ i, x i + x i = z i + z i := fun i => congrFun (hxy.symm ▸ hline) i
      funext i
      calc
        x i = (2 : ZMod 3) * (x i + x i) := by rw [← two_mul, ← mul_assoc, ht, one_mul]
        _ = (2 : ZMod 3) * (z i + z i) := by rw [heval i]
        _ = z i := by rw [← two_mul, ← mul_assoc, ht, one_mul]
  have hsmall := discrete_transfer hQ (fun c h => (hC c h).2.1)
    (fun c h => (hC c h).2.2.1) hm hmass α (ε / 4) hα A hA hsection hc
  have herr : err < ε * (N : ℝ) / 2 := by
    have hh' := (Nat.floor_lt (by positivity : 0 ≤ 2 * err / ε)).mp
      (show ⌊2 * err / ε⌋₊ < N by omega)
    have := (div_lt_iff₀ hε).mp hh'
    linarith
  change (A.card : ℝ) ≤ (ε / 4 + 4 * (ε / 16)) * N + err at hsmall
  linarith

end OMA.R_Erdos536_erdos_536_R1

noncomputable section
open Finset Filter
open scoped Classical

namespace E536

/- ## 2. Dyadic shells and finite divisor laws -/

def primes (u : ℕ) := Nat.primesLE (2 ^ u)
def band (s u : ℕ) := primes u \ primes s
def bits (p : ℕ) := Nat.clog 2 p
def d (S : Finset ℕ) := ∏ p ∈ S, p
def Zb (b : ℝ) (P : Finset ℕ) := ∏ p ∈ P, (1 + 1 / (b * p))
def Z := Zb 1
def raw (b : ℝ) (S : Finset ℕ) := ∏ p ∈ S, 1 / (b * p)
def ν (b : ℝ) (P S : Finset ℕ) := raw b S / Zb b P

variable {P S E : Finset ℕ} {p s u k : ℕ}

lemma primes_mono : Monotone primes := fun _ _ h =>
  Nat.primesLE_mono (Nat.pow_le_pow_right (by decide) h)

lemma mem_band : p ∈ band s u ↔ p.Prime ∧ 2 ^ s < p ∧ p ≤ 2 ^ u := by
  rw [band, primes, primes, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
  grind

lemma d_pos (h : ∀ p ∈ S, Nat.Prime p) : 0 < d S :=
  prod_pos fun p hp => (h p hp).pos

lemma d_le (S : Finset ℕ) : d S ≤ 2 ^ (∑ p ∈ S, bits p) := by
  rw [← prod_pow_eq_pow_sum]
  exact prod_le_prod' fun p _ => Nat.le_pow_clog (by decide) p

lemma shell_card (k : ℕ) : k * (band k (k+1)).card ≤ 2 ^ k + 2 ^ k := by
  let n := 2 ^ k
  have hprod : d (band k (k+1)) * primorial n = primorial (n+n) := by
    rw [show n+n = 2^(k+1) by simp [pow_succ, n, mul_two]]
    exact prod_sdiff (f := id) (primes_mono (Nat.le_succ k))
  have hd : d (band k (k+1)) ≤ (n+n).choose n := by
    apply Nat.le_of_mul_le_mul_left _ (primorial_pos n)
    rw [mul_comm, hprod]
    exact primorial_add_le le_rfl
  apply (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp
  rw [pow_mul, ← prod_const]
  exact le_trans (prod_le_prod' fun p hp => (mem_band.mp hp).2.1.le)
    (hd.trans (Nat.choose_le_two_pow _ _))

lemma shell_sum (hk : 1 ≤ k) :
    ∑ p ∈ band k (k+1), (1 : ℝ) / p ≤ 2 / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  calc
    _ ≤ ∑ _p ∈ band k (k+1), (1 : ℝ) / 2^k := by
      refine sum_le_sum fun p hp => one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast (mem_band.mp hp).2.1.le
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) hk']
      rw [mul_comm, two_mul]
      exact_mod_cast shell_card k

lemma band_sum (hs : 1 ≤ s) (hsk : s ≤ k) (a : ℕ) :
    ∑ p ∈ band k (k+a), (1 : ℝ) / p ≤ 2 * a / s := by
  induction a with
  | zero => simp [band]
  | succ a ih =>
    have he : band k (k+(a+1)) = band (k+a) (k+a+1) ∪ band k (k+a) := by
      ext p
      simp only [mem_union, mem_band, ← add_assoc]
      have := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show k ≤ k+a by omega)
      have := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.le_succ (k+a))
      grind
    have hd : Disjoint (band (k+a) (k+a+1)) (band k (k+a)) :=
      disjoint_left.mpr fun _ hp h => (mem_band.mp hp).2.1.not_ge (mem_band.mp h).2.2
    rw [he, sum_union hd]
    have hx := (shell_sum (show 1 ≤ k+a by omega)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hs : (0 : ℝ) < s)
        (by exact_mod_cast (show s ≤ k+a by omega)))
    push_cast
    rw [mul_add, add_div, mul_one, add_comm (2 * (a : ℝ) / s)]
    exact add_le_add hx ih

/-- Reciprocal estimate for any multiplicative interval, including sparse subsets. -/
lemma ratio_sum (hs : 1 ≤ s) (a : ℕ) (hp : ∀ p ∈ P, Nat.Prime p ∧ 2^s < p)
    (hr : ∀ p ∈ P, ∀ r ∈ P, p ≤ 2^a * r) :
    ∑ p ∈ P, (1 : ℝ) / p ≤ 2 * ((a : ℝ)+1) / s := by
  by_cases h : P.Nonempty
  · let r := P.min' h
    have hm : r ∈ P := min'_mem _ _
    have hc {y : ℕ} : bits r ≤ y ↔ r ≤ 2^y := Nat.clog_le_iff_le_pow (by decide)
    have hsr : s < bits r := lt_of_not_ge fun hf => (hp r hm).2.not_ge (hc.mp hf)
    let k := bits r - 1
    have he : k + 1 = bits r := by unfold k; omega
    have hl : 2^k < r := lt_of_not_ge fun hf => by
      have : bits r ≤ k := hc.mpr hf
      omega
    have hsub : P ⊆ band k (k+(a+1)) := by
      intro p hmem
      refine mem_band.mpr ⟨(hp p hmem).1, hl.trans_le (min'_le _ _ hmem), ?_⟩
      rw [show k+(a+1) = a + bits r by omega, pow_add]
      exact (hr p hmem r hm).trans (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) r))
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    simpa using band_sum hs (show s ≤ k by omega) (a+1)
  · simp only [not_nonempty_iff_eq_empty.mp h, sum_empty]
    positivity

lemma bits_sum (u : ℕ) : ∑ p ∈ primes u, (bits p : ℝ) / p ≤ 4 * u := by
  induction u with
  | zero => norm_num [primes, Nat.primesLE]
  | succ k ih =>
    rw [← sum_sdiff (primes_mono (Nat.le_succ k))]
    have hstep : ∑ p ∈ band k (k+1), (bits p : ℝ) / p ≤ 4 := by
      by_cases hk : k = 0
      · subst k
        have he : band 0 1 = {2} := by
          ext p
          rw [mem_band, mem_singleton]
          norm_num
          exact ⟨fun h => by omega, by rintro rfl; exact ⟨Nat.prime_two, by decide, le_rfl⟩⟩
        rw [he, sum_singleton, show bits 2 = 1 by decide]
        norm_num
      have hk' : (0 : ℝ) < k := by positivity
      calc
        _ ≤ ∑ p ∈ band k (k+1), ((k : ℝ)+1) * (1 / p) := by
          apply sum_le_sum
          intro p hp
          rw [← mul_div_assoc, mul_one]
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact_mod_cast (Nat.clog_le_iff_le_pow (by decide : 1 < (2 : ℕ))).mpr
            (mem_band.mp hp).2.2
        _ ≤ ((k : ℝ)+1) * (2 / k) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (shell_sum (by omega)) (by positivity)
        _ ≤ 4 := by
          rw [← mul_div_assoc, div_le_iff₀ hk']
          linarith [show (1 : ℝ) ≤ k by exact_mod_cast (show 1 ≤ k by omega)]
    push_cast
    unfold band at hstep
    linarith

lemma Zb_pos {b : ℝ} (hb : 0 ≤ b) (P : Finset ℕ) : 0 < Zb b P :=
  prod_pos fun _ _ => by positivity

lemma Z_pos (P : Finset ℕ) : 0 < Z P := Zb_pos zero_le_one P

lemma raw_one (S : Finset ℕ) : raw 1 S = 1 / (d S : ℝ) := by
  simp [raw, d, one_div, prod_inv_distrib]

lemma raw_nonneg {b : ℝ} (hb : 0 ≤ b) (S : Finset ℕ) : 0 ≤ raw b S :=
  prod_nonneg fun _ _ => by positivity

lemma ν_nonneg {b : ℝ} (hb : 0 ≤ b) (P S : Finset ℕ) : 0 ≤ ν b P S :=
  div_nonneg (raw_nonneg hb S) (Zb_pos hb P).le

lemma raw_sum (b : ℝ) (P : Finset ℕ) : ∑ S ∈ P.powerset, raw b S = Zb b P :=
  (prod_one_add P (f := fun p : ℕ => 1 / (b * p))).symm

lemma ν_sum {b : ℝ} (hb : 0 ≤ b) (P : Finset ℕ) : ∑ S ∈ P.powerset, ν b P S = 1 := by
  rw [show ν b P = fun S => raw b S / Zb b P by rfl, ← sum_div, raw_sum,
    div_self (Zb_pos hb P).ne']

lemma raw_moment {b : ℝ} (hb : 1 ≤ b) (P : Finset ℕ) :
    ∑ S ∈ P.powerset, raw b S * (∑ p ∈ S, (bits p : ℝ)) ≤
      Zb b P * ∑ p ∈ P, (bits p : ℝ) / p := by
  have hb' : 0 < b := by linarith
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    let x : ℝ := 1 / (b * p)
    have hx : 0 ≤ x := by unfold x; positivity
    have hle : x * bits p ≤ (1 + x) * ((bits p : ℝ) / p) := by
      have hxp : x ≤ 1 / (p : ℝ) := by
        by_cases h : p = 0
        · simp [x, h]
        exact one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_left (by positivity) hb)
      calc
        _ ≤ 1 / (p : ℝ) * bits p := mul_le_mul_of_nonneg_right hxp (by positivity)
        _ = (bits p : ℝ) / p := by ring
        _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith)
    have hZ : Zb b (insert p P) = (1 + x) * Zb b P := prod_insert hp
    rw [sum_powerset_insert hp, hZ, sum_insert hp]
    have hi (S : Finset ℕ) (hS : S ∈ P.powerset) :
        raw b (insert p S) * (∑ r ∈ insert p S, (bits r : ℝ)) =
          x * bits p * raw b S + x * (raw b S * ∑ r ∈ S, (bits r : ℝ)) := by
      have h : p ∉ S := fun hh => hp (mem_powerset.mp hS hh)
      rw [show raw b (insert p S) = x * raw b S from prod_insert h, sum_insert h]
      ring
    rw [sum_congr rfl hi, sum_add_distrib, ← mul_sum, ← mul_sum, raw_sum]
    linarith only [mul_le_mul_of_nonneg_right hle (Zb_pos hb'.le P).le,
      mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1+x)]

def small (u : ℕ) (P : Finset ℕ) := P.powerset.filter fun S => ∑ p ∈ S, bits p ≤ 8*u

lemma small_mass {b : ℝ} (hb : 1 ≤ b) (u : ℕ) :
    Zb b (primes u) / 2 ≤ ∑ S ∈ small u (primes u), raw b S := by
  have hb' : 0 ≤ b := by linarith
  by_cases hu : u = 0
  · subst u
    have he : primes 0 = ∅ := by norm_num [primes, Nat.primesLE]
    rw [he, show small 0 ∅ = {∅} by ext S; simp [small]; grind]
    norm_num [Zb, raw]
  have hm := (raw_moment hb (primes u)).trans
    (mul_le_mul_of_nonneg_left (bits_sum u) (Zb_pos hb' _).le)
  have hc : (8 * (u : ℝ)) * (∑ S ∈ (primes u).powerset \ small u (primes u), raw b S) ≤
      ∑ S ∈ (primes u).powerset, raw b S * (∑ p ∈ S, (bits p : ℝ)) := by
    rw [mul_sum]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg sdiff_subset
      fun S _ _ => mul_nonneg (raw_nonneg hb' S) (by positivity))
    intro S hS
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hS
    have h : 8*u < ∑ p ∈ S, bits p := lt_of_not_ge fun h => h2 (mem_filter.mpr ⟨h1,h⟩)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h.le) (raw_nonneg hb' S)
  have he := sum_sdiff (show small u (primes u) ⊆ (primes u).powerset from filter_subset _ _)
    (f := raw b)
  rw [raw_sum] at he
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (u : ℝ))
  linarith only [hc, hm, congrArg (fun z : ℝ => (u : ℝ) * z) he]

def harmonic (n : ℕ) := ∑ i ∈ Ioc 0 n, (1 : ℝ) / i

lemma harmonic_bounds (u : ℕ) :
    (u : ℝ)/2 ≤ harmonic (2^u) ∧ harmonic (2^u) ≤ 1 + u := by
  induction u with
  | zero => norm_num [harmonic]
  | succ u ih =>
    let n := 2^u
    have hn : 0 < n := by unfold n; positivity
    have hn' : (0 : ℝ) < n := by positivity
    have he : harmonic (2^(u+1)) = harmonic (2^u) + ∑ i ∈ Ioc n (n+n), (1 : ℝ)/i := by
      rw [pow_succ, mul_two]
      exact (sum_Ioc_consecutive _ (Nat.zero_le n) (Nat.le_add_right _ _)).symm
    have hcard : #(Ioc n (n+n)) = n := by rw [Nat.card_Ioc]; omega
    have lo : (1 : ℝ)/2 ≤ ∑ i ∈ Ioc n (n+n), (1 : ℝ)/i := by
      calc
        _ = ∑ _i ∈ Ioc n (n+n), (1 : ℝ)/(n+n : ℝ) := by
          rw [sum_const, nsmul_eq_mul, hcard]
          field_simp
          ring
        _ ≤ _ := sum_le_sum fun i hi => one_div_le_one_div_of_le
          (by exact_mod_cast hn.trans (mem_Ioc.mp hi).1) (by exact_mod_cast (mem_Ioc.mp hi).2)
    have hi : ∑ i ∈ Ioc n (n+n), (1 : ℝ)/i ≤ 1 := by
      calc
        _ ≤ ∑ _i ∈ Ioc n (n+n), (1 : ℝ)/n := sum_le_sum fun i hi =>
          one_div_le_one_div_of_le hn' (by exact_mod_cast (mem_Ioc.mp hi).1.le)
        _ = _ := by rw [sum_const, nsmul_eq_mul, hcard]; field_simp
    rw [he]
    push_cast
    constructor <;> linarith

lemma square_tail {N : ℕ} (hN : 0 < N) (hP : ∀ p ∈ P, N < p) :
    ∑ p ∈ P, (1 : ℝ) / (p : ℝ)^2 ≤ 1 / (N : ℝ) := by
  suffices ∀ n ≥ N, ∑ i ∈ Ioc N n, (1 : ℝ) / (i : ℝ)^2 ≤ 1 / (N : ℝ) - 1 / n by
    let n := N + P.sup id
    have hsub : P ⊆ Ioc N n := fun p hp => mem_Ioc.mpr ⟨hP p hp,
      le_trans (show p ≤ P.sup id from le_sup (f := id) hp) (Nat.le_add_left _ _)⟩
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      ((this n (Nat.le_add_right _ _)).trans (sub_le_self _ (by positivity)))
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [← sum_Ioc_consecutive _ hn (Nat.le_succ n), Nat.Ioc_succ_singleton, sum_singleton]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hN.trans_le hn
    push_cast
    have h : (1 : ℝ)/((n : ℝ)+1)^2 ≤ 1 / n - 1 / ((n : ℝ)+1) := by
      field_simp
      nlinarith
    linarith

lemma square_sum (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ Ioc 0 n, (1 : ℝ) / (i : ℝ)^2 ≤ 2 := by
  rw [← sum_Ioc_consecutive _ (show 0 ≤ 1 by decide) hn]
  have h := square_tail (P := Ioc 1 n) (by decide : 0 < 1) (fun _ hi => (mem_Ioc.mp hi).1)
  norm_num at h ⊢
  linarith

lemma Z_lower (u : ℕ) : (u : ℝ) / 4 ≤ Z (primes u) := by
  let n := 2^u
  let B := Ioc 0 n ×ˢ (primes u).powerset
  let f := fun z : ℕ × Finset ℕ => z.1^2 * d z.2
  have hs : Ioc 0 n ⊆ B.image f := by
    intro i hi
    obtain ⟨hi, hin⟩ := mem_Ioc.mp hi
    obtain ⟨a,b,ha,hb,he,hq⟩ := Nat.sq_mul_squarefree_of_pos hi
    have hbn : b ≤ n := (Nat.le_self_pow (by decide : 2 ≠ 0) b).trans
      ((Nat.le_mul_of_pos_right _ ha).trans (he.le.trans hin))
    have han : a ≤ n := (Nat.le_mul_of_pos_left _ (by positivity : 0 < b^2)).trans (he.le.trans hin)
    refine mem_image.mpr ⟨(b,a.primeFactors), mem_product.mpr
      ⟨mem_Ioc.mpr ⟨hb,hbn⟩, mem_powerset.mpr ?_⟩, ?_⟩
    · intro p hp
      obtain ⟨hpp,hpa,_⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd ha hpa).trans han,hpp⟩
    · simpa only [f, d, Nat.prod_primeFactors_of_squarefree hq] using he
  have h : harmonic n ≤ 2 * Z (primes u) := by
    calc
      _ ≤ ∑ i ∈ B.image f, (1 : ℝ) / i :=
        sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity
      _ ≤ ∑ z ∈ B, (1 : ℝ) / f z := sum_image_le_of_nonneg fun _ _ => by positivity
      _ = (∑ i ∈ Ioc 0 n, (1 : ℝ) / (i : ℝ)^2) * Z (primes u) := by
        unfold B Z
        rw [sum_product, ← raw_sum, sum_mul]
        apply sum_congr rfl
        intro i _
        rw [mul_sum]
        exact sum_congr rfl fun S _ => by simp [f, raw_one, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right (square_sum n (Nat.one_le_pow _ _ (by decide))) (Z_pos _).le
  unfold n at h
  linarith [(harmonic_bounds u).1]

lemma Z_upper (hu : 1 ≤ u) : Z (primes u) ≤ 18 * u := by
  let A := small u (primes u)
  have hp (S : Finset ℕ) (hS : S ∈ A) : ∀ p ∈ S, Nat.Prime p :=
    fun _ h => (Nat.mem_primesLE.mp (mem_powerset.mp (mem_filter.mp hS).1 h)).2
  have hinj : Set.InjOn d A := by
    intro S hS T hT h
    exact (Nat.primeFactors_prod (hp S hS)).symm.trans
      ((congrArg Nat.primeFactors h).trans (Nat.primeFactors_prod (hp T hT)))
  have hsub : A.image d ⊆ Ioc 0 (2^(8*u)) := by
    rintro _ hi
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hi
    exact mem_Ioc.mpr ⟨d_pos (hp S hS), (d_le S).trans
      (Nat.pow_le_pow_right (by decide) (mem_filter.mp hS).2)⟩
  have h : Z (primes u) / 2 ≤ 1 + ((8*u : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ S ∈ A, raw 1 S := small_mass le_rfl _
      _ = ∑ i ∈ A.image d, (1 : ℝ) / i := by rw [sum_image hinj]; simp only [raw_one]
      _ ≤ harmonic (2^(8*u)) := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ _ := (harmonic_bounds _).2
  push_cast at h
  linarith [show (1 : ℝ) ≤ u by exact_mod_cast hu]

lemma Z_band (hs : 1 ≤ s) (hu : s ≤ u) :
    (u : ℝ) / (72*s) ≤ Z (band s u) ∧ Z (band s u) ≤ 72 * u / s := by
  have he : Z (band s u) * Z (primes s) = Z (primes u) :=
    prod_sdiff (f := fun p : ℕ => (1 : ℝ) + 1 / (1 * p : ℝ)) (primes_mono hu)
  have hz := (Z_pos (band s u)).le
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  rw [div_le_iff₀ (by positivity), le_div_iff₀ hs']
  constructor
  · linarith only [he, Z_lower u, mul_le_mul_of_nonneg_left (Z_upper hs) hz]
  · linarith only [he, Z_upper (hs.trans hu), mul_le_mul_of_nonneg_left (Z_lower s) hz]

lemma complement_prod (v : ℕ → ℝ) (hv : ∀ i ∈ P, 0 ≤ v i ∧ v i ≤ 1) :
    1 - ∑ i ∈ P, v i ≤ ∏ i ∈ P, (1 - v i) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    have hh := hv p (mem_insert_self _ _)
    have ht : ∀ i ∈ P, 0 ≤ v i ∧ v i ≤ 1 := fun i hi => hv i (mem_insert_of_mem hi)
    rw [sum_insert hp, prod_insert hp]
    have hsum := sum_nonneg fun i hi => (ht i hi).1
    linarith only [mul_le_mul_of_nonneg_left (ih ht) (sub_nonneg.mpr hh.2), mul_nonneg hh.1 hsum]

lemma prod_shift (hp : ∀ p ∈ P, Nat.Prime p) :
    Z P / 2 ≤ ∏ p ∈ P, (1 + 1 / ((p : ℝ)+1)) := by
  let v := fun p : ℕ => (1 : ℝ) / ((p : ℝ)+1)^2
  have hv : ∀ i ∈ P, 0 ≤ v i ∧ v i ≤ 1 := by
    intro i _
    unfold v
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (one_le_pow₀ (by simp))⟩
  have ht := square_tail (P := P.image Nat.succ) (by decide : 0 < 2) (by
    intro i hi
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hi
    exact Nat.lt_succ_of_le (hp p hp').two_le)
  rw [sum_image (fun _ _ _ _ h => Nat.succ.inj h)] at ht
  push_cast at ht
  have hc : (1 : ℝ)/2 ≤ ∏ i ∈ P, (1 - v i) := by
    refine le_trans ?_ (complement_prod v hv)
    unfold v
    linarith
  calc
    _ = Z P * (1 / 2) := by ring
    _ ≤ Z P * ∏ i ∈ P, (1 - v i) := mul_le_mul_of_nonneg_left hc (Z_pos _).le
    _ = _ := by
      unfold Z Zb
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro p h
      have : (0 : ℝ) < p := by exact_mod_cast (hp p h).pos
      unfold v
      field_simp
      ring

end E536

namespace E536

/- ## 3. Scales, regularity and anchors -/

def q : ℝ := 15/16
def t : ℝ := 23/24
def w : ℝ := 24/25
def ρ : ℝ := w^17
def β (m : ℕ) : ℝ := 1 / (1024 * m)
def G (m : ℕ) : ℝ := 2^18 / β m
def K (m : ℕ) : ℝ := G m ^ 17

lemma constants : 1 < 3*q^17 ∧ 1 < 2*t^16 ∧ 2*ρ < 1 ∧ t/w = 575/576 := by
  norm_num [q, t, ρ, w]

def T (J : ℕ) := 2*J
def L (J : ℕ) := T J * 2^J
def D : ℕ := 144
def P (J : ℕ) := band (T J) (L J)
def R (J : ℕ) := band (L J) (D * L J)
def scale (J j : ℕ) := T J * 2^(J-j)
def E (J j : ℕ) := band (scale J j) (L J)
def level (J j : ℕ) := E J (j+1) \ E J j

variable {J j m : ℕ}

lemma β_pos (hm : 0 < m) : 0 < β m := by unfold β; positivity
lemma G_pos (hm : 0 < m) : 0 < G m := by
  have := β_pos hm
  unfold G
  positivity

lemma scale_mul (hj : j ≤ J) : scale J j * 2^j = L J := by
  rw [scale, mul_assoc, ← pow_add, Nat.sub_add_cancel hj, L]

lemma T_le_scale (J j : ℕ) : T J ≤ scale J j :=
  Nat.le_mul_of_pos_right _ (by positivity)

lemma scale_le_L (J j : ℕ) : scale J j ≤ L J :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

lemma L_pos (hJ : 2 ≤ J) : 0 < L J := by
  have : 0 < J := by omega
  unfold L T
  positivity

lemma E_sub (J j : ℕ) : E J j ⊆ P J :=
  sdiff_subset_sdiff (Subset.refl _) (primes_mono (T_le_scale J j))

lemma E_last (J : ℕ) : E J J = P J := by simp [E, scale, P]

def GoodScale (m Y J : ℕ) : Prop :=
  2 ≤ J ∧ Y < 2^T J ∧ (L J : ℝ) * ρ^J ≤ 1 ∧
    7 * (L J : ℝ) / 2^T J ≤ β m / 18

lemma choose_scale (hm : 0 < m) (Y : ℕ) : ∃ J, GoodScale m Y J := by
  have hρ : 0 ≤ 2 * ρ := by norm_num [ρ, w]
  have hr := tendsto_pow_const_mul_const_pow_of_lt_one 1 hρ constants.2.2.1
  have hs := tendsto_pow_const_mul_const_pow_of_lt_one 1
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  have hb := β_pos hm
  obtain ⟨J,hJ,hY,h₁,h₂⟩ := ((eventually_ge_atTop 2).and
    ((eventually_ge_atTop Y).and ((hr.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))).and
      (hs.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < β m / 252)))))).exists
  refine ⟨J,hJ,lt_of_le_of_lt (show Y ≤ T J by unfold T; omega)
    (Nat.lt_pow_self (by decide)), ?_, ?_⟩
  · simp only [pow_one, mul_pow] at h₁
    unfold L T
    push_cast
    linarith
  · have he : 7 * (L J : ℝ) / 2^T J = 14 * ((J : ℝ)^1 * (1/2 : ℝ)^J) := by
      unfold L T
      push_cast
      rw [two_mul J, pow_add, div_pow, one_pow]
      field_simp
      ring
    rw [he]
    linarith

def regular (m J : ℕ) (S : Finset ℕ) : Prop :=
  ∀ j ≤ J, q ^ (S ∩ E J j).card ≤ G m * w^j

lemma prefix_decay (m : ℕ) {n : ℕ} (h : q^n ≤ G m * w^j) :
    (1/3 : ℝ)^n ≤ K m * ρ^j := by
  calc
    _ ≤ (q^17)^n := pow_le_pow_left₀ (by norm_num) (by linarith [constants.1]) _
    _ = (q^n)^17 := by rw [← pow_mul, mul_comm, pow_mul]
    _ ≤ (G m * w^j)^17 := pow_le_pow_left₀ (by unfold q; positivity) h _
    _ = _ := by rw [K, ρ, mul_pow, ← pow_mul, mul_comm j, pow_mul]

def factor (p : ℕ) : ℝ := 1 - (1 / ((p : ℝ)+1)) / 16

lemma factor_nonneg (p : ℕ) : 0 ≤ factor p := by
  have h : (1 : ℝ)/((p : ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  unfold factor
  linarith

lemma factor_bound (p : ℕ) : factor p ^ 16 * (1 + 1 / ((p : ℝ)+1)) ≤ 1 := by
  let x := (1 : ℝ)/((p : ℝ)+1)
  have hx : 0 ≤ x := by unfold x; positivity
  have h : 1 + x ≤ (1 + x/16)^16 := by
    have hh := one_add_mul_le_pow (by linarith : -2 ≤ x/16) 16
    norm_num at hh
    linarith
  calc
    _ ≤ factor p ^ 16 * (1+x/16)^16 := mul_le_mul_of_nonneg_left h (by positivity)
    _ = (factor p * (1+x/16))^16 := (mul_pow _ _ _).symm
    _ ≤ 1 := by
      apply pow_le_one₀ (mul_nonneg (factor_nonneg _) (by positivity))
      change (1-x/16) * (1+x/16) ≤ 1
      nlinarith [sq_nonneg x]

lemma prefix_moment {A B : Finset ℕ} (h : B ⊆ A) (hp : ∀ p ∈ A, Nat.Prime p) :
    (∑ S ∈ A.powerset, ν 1 A S * q ^ (S ∩ B).card) = ∏ p ∈ B, factor p := by
  let g := fun p : ℕ => if p ∈ B then q else 1
  have hg (S : Finset ℕ) : ∏ p ∈ S, g p = q ^ (S ∩ B).card := by
    unfold g
    rw [← prod_filter, prod_const]
    congr 2
  have he : B = A.filter (· ∈ B) := by ext p; simp; exact fun h' => h h'
  calc
    _ = (∑ S ∈ A.powerset, ∏ p ∈ S, (1 / (1 * p : ℝ)) * g p) / Z A := by
      rw [sum_div]
      apply sum_congr rfl
      intro S _
      rw [prod_mul_distrib, hg, ν, div_mul_eq_mul_div]
      rfl
    _ = _ := by
      rw [← prod_one_add, div_eq_iff (Z_pos _).ne', he, prod_filter]
      unfold Z Zb
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro p hmem
      have : 0 < (p : ℝ) := by exact_mod_cast (hp p hmem).pos
      unfold g
      by_cases hB : p ∈ B
      · rw [if_pos hB, if_pos hB]
        unfold factor q
        field_simp
        ring
      · simp [hB]

lemma prefix_mean (hJ : 2 ≤ J) (hj : j ≤ J) :
    (∑ S ∈ (P J).powerset, ν 1 (P J) S * q ^ (S ∩ E J j).card) ≤ 2 * t^j := by
  have hp : ∀ p ∈ P J, Nat.Prime p := fun _ h => (mem_band.mp h).1
  rw [prefix_moment (E_sub J j) hp]
  let F := ∏ p ∈ E J j, factor p
  have hF : F^16 * (∏ p ∈ E J j, (1 + 1 / ((p : ℝ)+1))) ≤ 1 := by
    unfold F
    rw [← prod_pow, ← prod_mul_distrib]
    exact prod_le_one (fun p _ => mul_nonneg (by positivity) (by positivity))
      (fun p _ => factor_bound p)
  have hs : 1 ≤ scale J j := le_trans (show 1 ≤ T J by unfold T; omega) (T_le_scale J j)
  have hs' : (0 : ℝ) < scale J j := by exact_mod_cast hs
  have hl : (2 : ℝ)^j / 144 ≤ ∏ p ∈ E J j, (1 + 1 / ((p : ℝ)+1)) := by
    have he : (scale J j : ℝ) * 2^j = L J := by exact_mod_cast scale_mul hj
    apply le_trans _ (prod_shift (P := E J j) fun p h => hp p (E_sub J j h))
    have hz : (L J : ℝ) / (72 * scale J j) ≤ Z (E J j) := (Z_band hs (scale_le_L J j)).1
    rw [← he, mul_comm 72, mul_div_mul_left _ _ hs'.ne'] at hz
    linarith
  have hb : F^16 * 2^j ≤ 144 := by
    linarith only [hF, mul_le_mul_of_nonneg_left hl (show 0 ≤ F^16 by positivity)]
  have ht : (1 : ℝ) ≤ (2*t^16)^j := one_le_pow₀ constants.2.1.le
  apply le_of_pow_le_pow_left₀ (by decide : 16 ≠ 0) (by unfold t; positivity)
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < 2^j)
  rw [mul_pow 2 (t^j), ← pow_mul, mul_comm j 16, pow_mul]
  rw [mul_pow] at ht
  change F^16 * 2^j ≤ _
  linarith only [hb,ht]

lemma irregular_mass (hm : 0 < m) (hJ : 2 ≤ J) :
    ∑ S ∈ (P J).powerset with ¬ regular m J S, ν 1 (P J) S ≤ 1152 / G m := by
  have hg := G_pos hm
  have hw : 0 < w := by norm_num [w]
  have hq : 0 < q := by norm_num [q]
  let cost := fun (S : Finset ℕ) (j : ℕ) =>
    ν 1 (P J) S * q ^ (S ∩ E J j).card / (G m * w^j)
  have hc (S : Finset ℕ) (j : ℕ) : 0 ≤ cost S j :=
    div_nonneg (mul_nonneg (ν_nonneg zero_le_one _ _) (by positivity)) (by positivity)
  calc
    _ ≤ ∑ S ∈ (P J).powerset, ∑ j ∈ range (J+1), cost S j := by
      rw [sum_filter]
      apply sum_le_sum
      intro S _
      split_ifs with h
      · exact sum_nonneg fun j _ => hc S j
      · unfold regular at h
        push Not at h
        obtain ⟨j,hj,hfail⟩ := h
        refine le_trans ?_ (single_le_sum (f := cost S) (fun j _ => hc S j)
          (mem_range.mpr (Nat.lt_succ_of_le hj)))
        exact (le_div_iff₀ (by positivity : 0 < G m * w^j)).mpr
          (mul_le_mul_of_nonneg_left hfail.le (ν_nonneg zero_le_one _ _))
    _ ≤ ∑ j ∈ range (J+1), 2 / G m * (t/w)^j := by
      rw [sum_comm]
      apply sum_le_sum
      intro j hj
      unfold cost
      rw [← sum_div, div_pow, div_mul_div_comm]
      exact div_le_div_of_nonneg_right (prefix_mean hJ (Nat.le_of_lt_succ (mem_range.mp hj)))
        (by positivity)
    _ ≤ _ := by
      rw [← mul_sum, constants.2.2.2]
      have h : ∑ j ∈ range (J+1), (575/576 : ℝ)^j ≤ 576 := by
        linarith only [mul_neg_geom_sum (575/576 : ℝ) (J+1),
          show (0 : ℝ) ≤ (575/576 : ℝ)^(J+1) by positivity]
      exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2/G m)).trans (by
        rw [div_mul_eq_mul_div]; norm_num)

end E536

namespace E536

variable {J m : ℕ}

def M (J : ℕ) := ∑ p ∈ R J, (1 : ℝ) / p
def π (J p : ℕ) := (1 / (p : ℝ)) / M J
def bin (m x : ℕ) := Nat.log 2 (x^m)

lemma Z_anchors (hJ : 2 ≤ J) : 2 ≤ Z (R J) ∧ Z (R J) ≤ 72 * D := by
  have hl := L_pos hJ
  have hl' : (0 : ℝ) < L J := by positivity
  obtain ⟨h₁,h₂⟩ := Z_band hl (show L J ≤ D * L J from Nat.le_mul_of_pos_left _ (by decide))
  unfold R
  push_cast at h₁ h₂
  constructor
  · apply le_trans _ h₁
    rw [le_div_iff₀ (by positivity)]
    norm_num [D]
    linarith
  · apply h₂.trans
    rw [div_le_iff₀ hl']
    exact le_of_eq (by ring)

lemma M_lower (hJ : 2 ≤ J) : 1/2 ≤ M J := by
  have hv (p : ℕ) (hp : p ∈ R J) : 0 ≤ (1 : ℝ)/p ∧ (1 : ℝ)/p ≤ 1 := by
    have h : (1 : ℝ) ≤ p := by exact_mod_cast (mem_band.mp hp).1.pos
    exact ⟨by positivity, (div_le_one (by linarith)).mpr h⟩
  have he : (∏ p ∈ R J, (1 - 1 / (p : ℝ))) * Z (R J) ≤ 1 := by
    unfold Z Zb
    rw [← prod_mul_distrib]
    refine prod_le_one (fun p hp => mul_nonneg (sub_nonneg.mpr (hv p hp).2) (by positivity)) ?_
    intro p _
    rw [one_mul]
    nlinarith [sq_nonneg (1 / (p : ℝ))]
  have hb := mul_le_mul_of_nonneg_left (Z_anchors hJ).1
    (prod_nonneg fun p hp => sub_nonneg.mpr (hv p hp).2)
  unfold M
  linarith only [hb,he,complement_prod (fun p => 1 / (p : ℝ)) hv]

lemma M_pos (hJ : 2 ≤ J) : 0 < M J := lt_of_lt_of_le (by norm_num) (M_lower hJ)

lemma anchor_sum (hJ : 2 ≤ J) : ∑ p ∈ R J, π J p = 1 := by
  unfold π
  rw [← sum_div]
  exact div_self (M_pos hJ).ne'

lemma bin_close {x y : ℕ} (hy : 0 < y) (he : bin m x = bin m y) :
    x^m < 2 * y^m := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) (x^m)
  unfold bin at he
  rw [he, pow_succ, mul_comm] at h
  exact h.trans_le (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by positivity)))

lemma bin_ratio (hm : 0 < m) {x y : ℕ} (hy : 0 < y) (he : bin m x = bin m y) :
    x ≤ 2*y := by
  apply (pow_le_pow_iff_left₀ (Nat.zero_le x) (Nat.zero_le (2*y)) hm.ne').mp
  rw [mul_pow]
  exact (bin_close hy he).le.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow hm.ne' 2))

/-- One random anchor, with an arbitrary fixed target bin. -/
lemma anchor_collision (hJ : 2 ≤ J) (hm : 0 < m) {x : ℕ} (hx : 0 < x) (k : ℕ) :
    ∑ a ∈ R J with bin m (a*x) = k, π J a ≤ 12 / L J := by
  let A := (R J).filter fun a => bin m (a*x) = k
  have hp (a : ℕ) (ha : a ∈ A) : Nat.Prime a ∧ 2^L J < a := by
    have h := mem_band.mp (mem_filter.mp ha).1
    exact ⟨h.1,h.2.1⟩
  have hr (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ A) : a ≤ 2^2*b := by
    have he := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    have h := bin_ratio hm (Nat.mul_pos (hp b hb).1.pos hx) he
    rw [← mul_assoc] at h
    exact (Nat.le_of_mul_le_mul_right h hx).trans (Nat.mul_le_mul_right _ (by decide))
  have hh := ratio_sum (L_pos hJ) 2 hp hr
  have hl : (0 : ℝ) < L J := by exact_mod_cast L_pos hJ
  unfold π
  rw [← sum_div, div_le_iff₀ (M_pos hJ)]
  refine hh.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (M_lower hJ) (by positivity)))
  norm_num
  exact le_of_eq (by ring)

end E536

namespace E536

/- Sections 4–6. A label is zero for the common factor, one for X and two for Y. -/

def labelled (S : Finset ℕ) (σ : ↥S → Fin 3) (i : Fin 3) :=
  ∏ p : ↥S, if σ p = i then p.val else 1

def f (m : ℕ) (S : Finset ℕ) (a b : ℕ) : ℝ :=
  (∑ σ : ↥S → Fin 3, if bin m (a * labelled S σ 1) = bin m (b * labelled S σ 2)
    then (1 : ℝ) else 0) / 3^S.card

def C (m : ℕ) : ℝ := 12 * K m * (1 + 20 / (1 - 2*ρ))

def SecondMoment : Prop :=
  ∀ (m J : ℕ), 0 < m → 2 ≤ J → (L J : ℝ) * ρ^J ≤ 1 →
    (∑ S ∈ (P J).powerset with regular m J S, ν 1 (P J) S *
      ∑ a ∈ R J, π J a * ∑ b ∈ R J, π J b * f m S a b ^ 2) ≤ C m / (L J : ℝ)^2

def readLab {S : Finset ℕ} (σ : ↥S → Fin 3) (p : ℕ) :=
  if h : p ∈ S then σ ⟨p,h⟩ else 0

variable {S : Finset ℕ} {p m J j : ℕ}

abbrev Lab (S : Finset ℕ) := ↥S → Fin 3

def addLab (hp : p ∉ S) : Lab S × Fin 3 ≃ Lab (insert p S) where
  toFun z x := if x.val = p then z.2 else readLab z.1 x.val
  invFun σ := (fun x => σ ⟨x.val, mem_insert_of_mem x.property⟩, σ ⟨p,mem_insert_self ..⟩)
  left_inv := by
    rintro ⟨σ,u⟩
    refine Prod.ext (funext fun x => ?_) (by simp)
    have h : x.val ≠ p := fun he => hp (he ▸ x.property)
    simp [h, readLab, x.property]
  right_inv := by
    intro σ
    funext ⟨x,hx⟩
    by_cases h : x = p
    · subst x
      simp
    · simp [h,readLab,(mem_insert.mp hx).resolve_left h]

lemma read_add (hp : p ∉ S) (σ : Lab S) (u : Fin 3) (r : ℕ) :
    readLab (addLab hp (σ,u)) r = if r = p then u else readLab σ r := by
  by_cases h : r = p
  · subst r
    simp [readLab,addLab]
  · by_cases hr : r ∈ S <;> simp [readLab,addLab,h,hr]

lemma labelled_eq (σ : Lab S) (i : Fin 3) :
    labelled S σ i = ∏ p ∈ S, if readLab σ p = i then p else 1 := by
  rw [← prod_coe_sort]
  exact prod_congr rfl fun x _ => by simp [readLab,x.property]

lemma labelled_add (hp : p ∉ S) (σ : Lab S) (u i : Fin 3) :
    labelled _ (addLab hp (σ,u)) i = (if u = i then p else 1) * labelled S σ i := by
  rw [labelled_eq, prod_insert hp, read_add, if_pos rfl, labelled_eq]
  congr 1
  exact prod_congr rfl fun r hr => by
    rw [read_add, if_neg (show r ≠ p from fun h => hp (h ▸ hr))]

lemma lab_pos (hS : S ⊆ P J) (σ : Lab S) (i : Fin 3) : 0 < labelled S σ i := by
  apply prod_pos
  intro x _
  split
  · exact (mem_band.mp (hS x.property)).1.pos
  · exact Nat.one_pos

def avg₂ (S : Finset ℕ) (g : Lab S → Lab S → ℝ) :=
  (∑ σ, ∑ τ, g σ τ) / 9^S.card

lemma avg_add (hp : p ∉ S) (g : Lab (insert p S) → Lab (insert p S) → ℝ) :
    avg₂ (insert p S) g = avg₂ S fun σ τ =>
      (∑ u, ∑ v, g (addLab hp (σ,u)) (addLab hp (τ,v))) / 9 := by
  unfold avg₂
  rw [← Equiv.sum_comp (addLab hp), Fintype.sum_prod_type, card_insert_of_notMem hp, pow_succ]
  simp_rw [← Equiv.sum_comp (addLab hp) (g _), Fintype.sum_prod_type, ← sum_div]
  rw [div_div, mul_comm (9 : ℝ)]
  congr 1
  apply sum_congr rfl
  intro σ _
  rw [sum_comm]

def ind (A : Prop) : ℝ := if A then 1 else 0
lemma ind_nn (A : Prop) : 0 ≤ ind A := by unfold ind; split <;> norm_num
lemma ind_yes {A : Prop} (h : A) : ind A = 1 := if_pos h
lemma ind_no {A : Prop} (h : ¬A) : ind A = 0 := if_neg h

def agree (B : Finset ℕ) (σ τ : Lab S) : Prop :=
  ∀ r ∈ S, r ∈ B → readLab σ r = readLab τ r

lemma agree_add (hp : p ∉ S) (B : Finset ℕ) (σ τ : Lab S) (u v : Fin 3) :
    agree B (addLab hp (σ,u)) (addLab hp (τ,v)) ↔
      agree B σ τ ∧ (p ∈ B → u = v) := by
  simp only [agree, mem_insert, read_add]
  grind

lemma agree_avg (B : Finset ℕ) (S : Finset ℕ) :
    (avg₂ S fun σ τ => ind (agree B σ τ)) = (1/3 : ℝ)^(S ∩ B).card := by
  induction S using Finset.induction_on with
  | empty =>
    have he (σ τ : Lab ∅) : agree B σ τ := by simp [agree]
    simp [avg₂,ind,he]
  | @insert p S hp ih =>
    rw [avg_add hp]
    by_cases hb : p ∈ B
    · rw [show insert p S ∩ B = insert p (S ∩ B) by ext; simp; grind,
        card_insert_of_notMem (by simp [hp]), pow_succ, ← ih]
      unfold avg₂
      rw [div_mul_eq_mul_div, sum_mul]
      congr 1
      apply sum_congr rfl
      intro σ _
      rw [sum_mul]
      apply sum_congr rfl
      intro τ _
      by_cases h : agree B σ τ <;> norm_num [ind,agree_add,h,hb]
    · rw [show insert p S ∩ B = S ∩ B by ext; simp; grind, ← ih]
      unfold avg₂
      congr 1
      apply sum_congr rfl
      intro σ _
      apply sum_congr rfl
      intro τ _
      by_cases h : agree B σ τ <;> norm_num [ind,agree_add,h,hb]

def near (x y : ℕ) : Prop := x ≤ 4*y ∧ y ≤ 4*x

def cross (σ τ : Lab S) := labelled S σ 1 * labelled S τ 2

def hit (x y : ℕ) (u v : Fin 3) (p : ℕ) : Prop :=
  u ≠ v ∧ near ((if u = 1 then p else 1) * (if v = 2 then p else 1) * x)
    ((if v = 1 then p else 1) * (if u = 2 then p else 1) * y)

lemma hit_ratio {x y r : ℕ} (hx : 0 < x) (hy : 0 < y) {u v : Fin 3}
    (hp : hit x y u v p) (hr : hit x y u v r) : p ≤ 2^4*r := by
  have h₁ {a b : ℕ} (ha : 0 < a) (h : near (p*a) b) (k : near (r*a) b) :
      p ≤ 2^4*r := by
    apply Nat.le_of_mul_le_mul_right _ ha
    rw [mul_assoc]
    unfold near at *
    omega
  have h₂ {a b : ℕ} (ha : 0 < a) (h : near (p*p*a) b) (k : near (r*r*a) b) :
      p ≤ 2^4*r := by
    have ht : p*p ≤ 16*(r*r) := by
      apply Nat.le_of_mul_le_mul_right _ ha
      rw [mul_assoc 16]
      unfold near at h k
      omega
    nlinarith
  have h₃ {a b : ℕ} (h : near a b) : near b a := ⟨h.2,h.1⟩
  fin_cases u <;> fin_cases v <;> norm_num [hit] at hp <;> norm_num [hit] at hr
  all_goals first | exact h₁ hx hp hr | exact h₁ hy (h₃ hp) (h₃ hr)
                  | exact h₂ hx hp hr | exact h₂ hy (h₃ hp) (h₃ hr)

lemma hit_sum (hJ : 2 ≤ J) (j : ℕ) {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (u v : Fin 3) :
    ∑ p ∈ level J j, 1 / (p : ℝ) * ind (hit x y u v p) ≤ 10 / scale J (j+1) := by
  have hs := le_trans (show 1 ≤ T J by unfold T; omega) (T_le_scale J (j+1))
  let A := (level J j).filter (hit x y u v)
  have hp (p : ℕ) (h : p ∈ A) : p.Prime ∧ 2^scale J (j+1) < p := by
    have ht := mem_band.mp (mem_sdiff.mp (mem_filter.mp h).1).1
    exact ⟨ht.1,ht.2.1⟩
  have hh := ratio_sum hs 4 hp fun _ h _ k => hit_ratio hx hy (mem_filter.mp h).2 (mem_filter.mp k).2
  unfold A at hh
  rw [sum_filter] at hh
  norm_num [ind,mul_ite] at hh ⊢
  exact hh

abbrev Test := (S : Finset ℕ) → Lab S → Lab S → ℝ

def law (J : ℕ) (g : Test) :=
  ∑ S ∈ (P J).powerset, ν 1 (P J) S * avg₂ S (g S)

lemma law_le {g h : Test}
    (he : ∀ S, S ⊆ P J → ∀ σ τ, g S σ τ ≤ h S σ τ) : law J g ≤ law J h := by
  apply sum_le_sum
  intro S hS
  apply mul_le_mul_of_nonneg_left _ (ν_nonneg zero_le_one _ _)
  exact div_le_div_of_nonneg_right (sum_le_sum fun σ _ =>
    sum_le_sum fun τ _ => he S (mem_powerset.mp hS) σ τ) (by positivity)

lemma law_sum {α : Type} (J : ℕ) (A : Finset α) (g : α → Test) :
    law J (fun S σ τ => ∑ p ∈ A, g p S σ τ) = ∑ p ∈ A, law J (g p) := by
  unfold law avg₂
  rw [sum_comm (s := A)]
  apply sum_congr rfl
  intro S _
  rw [← mul_sum, ← sum_div, sum_comm (s := A)]
  congr 2
  apply sum_congr rfl
  intro σ _
  rw [sum_comm]

lemma law_add (J : ℕ) (g h : Test) :
    law J (fun S σ τ => g S σ τ + h S σ τ) = law J g + law J h := by
  simp only [law, avg₂, sum_add_distrib, add_div, mul_add]

lemma law_mul (J : ℕ) (c : ℝ) (g : Test) :
    law J (fun S σ τ => c * g S σ τ) = c * law J g := by
  simp only [law,avg₂,← mul_sum,← mul_div_assoc]
  rw [mul_sum]
  apply sum_congr rfl
  intro S _
  ring

def gate (m J j : ℕ) (S : Finset ℕ) (σ τ : Lab S) : Prop :=
  q^(S ∩ E J j).card ≤ G m * w^j ∧ agree (E J j) σ τ

lemma gate_bound (m J j : ℕ) :
    law J (fun S σ τ => ind (gate m J j S σ τ)) ≤ K m * ρ^j := by
  have hρ : 0 ≤ ρ := by norm_num [ρ,w]
  have hk : 0 ≤ K m := by unfold K G β; positivity
  calc
    _ ≤ ∑ S ∈ (P J).powerset, ν 1 (P J) S * (K m * ρ^j) := by
      apply sum_le_sum
      intro S _
      apply mul_le_mul_of_nonneg_left _ (ν_nonneg zero_le_one _ _)
      by_cases h : q^(S ∩ E J j).card ≤ G m * w^j
      · simp only [gate,h,true_and,agree_avg]
        exact prefix_decay m h
      · simp only [gate,h,false_and,avg₂,ind,if_false,sum_const_zero,zero_div]
        positivity
    _ = _ := by rw [← sum_mul, ν_sum zero_le_one, one_mul]

def marked (m J j p : ℕ) : Test := fun S σ τ =>
  ind (p ∈ S ∧ readLab σ p ≠ readLab τ p ∧ gate m J j S σ τ ∧
    near (cross σ τ) (cross τ σ))

def reinsert (m J j p : ℕ) : Test := fun S σ τ =>
  ((∑ u : Fin 3, ∑ v : Fin 3, 1 / (p : ℝ) * ind (hit (cross σ τ) (cross τ σ) u v p)) / 9) *
    ind (gate m J j S σ τ)

lemma marked_add (hp : p ∉ S) (he : p ∉ E J j) (σ τ : Lab S) (u v : Fin 3) :
    marked m J j p _ (addLab hp (σ,u)) (addLab hp (τ,v)) =
      ind (hit (cross σ τ) (cross τ σ) u v p) * ind (gate m J j S σ τ) := by
  have hI : insert p S ∩ E J j = S ∩ E J j := by ext; simp; grind
  have hc (σ τ : Lab S) (u v : Fin 3) :
      cross (addLab hp (σ,u)) (addLab hp (τ,v)) =
        (if u = 1 then p else 1) * (if v = 2 then p else 1) * cross σ τ := by
    rw [cross,labelled_add,labelled_add,cross]
    ring
  simp only [marked, mem_insert_self, true_and, read_add, if_true, gate, hI, agree_add,
    he, false_implies, and_true, hc, hit]
  unfold ind
  split_ifs <;> norm_num
  all_goals grind

lemma reinsert_nn (m J j p : ℕ) (S : Finset ℕ) (σ τ : Lab S) :
    0 ≤ reinsert m J j p S σ τ :=
  mul_nonneg (div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (by positivity) (ind_nn _)) (by norm_num)) (ind_nn _)

lemma delete_mark (m : ℕ) (hp : p ∈ level J j) :
    law J (marked m J j p) ≤ law J (reinsert m J j p) := by
  have he := (mem_sdiff.mp hp).2
  have hP := E_sub J (j+1) (mem_sdiff.mp hp).1
  let A := (P J).erase p
  have ha : p ∉ A := by simp [A]
  have hs (S : Finset ℕ) (hS : S ∈ A.powerset) : p ∉ S := fun h => ha (mem_powerset.mp hS h)
  have hzero : (∑ S ∈ A.powerset, ν 1 (P J) S * avg₂ S (marked m J j p S)) = 0 := by
    apply sum_eq_zero
    intro S hS
    simp [avg₂,marked,hs S hS,ind]
  unfold law
  conv_lhs =>
    arg 1
    rw [show P J = insert p A from (insert_erase hP).symm]
  rw [sum_powerset_insert ha,hzero,zero_add]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (powerset_mono.mpr (show A ⊆ P J from erase_subset ..)) ?_)
  · apply sum_le_sum
    intro S hS
    have h := hs S hS
    rw [avg_add h]
    have hv : ν 1 (P J) (insert p S) = 1 / (p : ℝ) * ν 1 (P J) S := by
      rw [ν,raw,prod_insert h,one_mul,ν,raw,← mul_div_assoc]
    rw [hv,mul_comm _ (ν 1 (P J) S),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (ν_nonneg zero_le_one _ _)
    unfold avg₂
    rw [← mul_div_assoc,mul_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro σ _
    rw [mul_sum]
    apply sum_le_sum
    intro τ _
    simp only [marked_add h he,reinsert,← mul_div_assoc,div_mul_eq_mul_div,mul_sum,sum_mul,
      mul_assoc,le_refl]
  · intro S _ _
    exact mul_nonneg (ν_nonneg zero_le_one _ _) (div_nonneg
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => reinsert_nn ..) (by positivity))

lemma level_bound (m : ℕ) (hJ : 2 ≤ J) (j : ℕ) :
    (∑ p ∈ level J j, law J (marked m J j p)) ≤ 10 / (scale J (j+1) : ℝ) * (K m * ρ^j) := by
  refine (sum_le_sum fun _ hp => delete_mark m hp).trans ?_
  rw [← law_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (gate_bound m J j) (by positivity))
  rw [← law_mul]
  apply law_le
  intro S hS σ τ
  unfold reinsert
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (ind_nn _)
  rw [← sum_div, sum_comm]
  have hc (σ τ : Lab S) : 0 < cross σ τ := Nat.mul_pos (lab_pos hS σ 1) (lab_pos hS τ 2)
  calc
    _ ≤ (∑ _u : Fin 3, ∑ _v : Fin 3, 10 / (scale J (j+1) : ℝ)) / 9 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply sum_le_sum
      intro u _
      rw [sum_comm]
      exact sum_le_sum fun v _ => hit_sum hJ j (hc σ τ) (hc τ σ) u v
    _ = _ := by simp; ring

def survive (m J j : ℕ) : Test := fun S σ τ =>
  ind (regular m J S ∧ near (cross σ τ) (cross τ σ) ∧ agree (E J j) σ τ)

lemma step_survive (m : ℕ) (hJ : 2 ≤ J) (hj : j < J) :
    law J (survive m J j) - law J (survive m J (j+1)) ≤
      20 * K m / L J * (2*ρ)^j := by
  have he : (scale J (j+1) : ℝ) * 2^(j+1) = L J := by exact_mod_cast scale_mul hj
  have hs : 0 < (scale J (j+1) : ℝ) := by
    exact_mod_cast le_trans (show 1 ≤ T J by unfold T; omega) (T_le_scale J (j+1))
  have hb := level_bound m hJ j
  rw [show 10 / (scale J (j+1) : ℝ) * (K m * ρ^j) =
      20 * K m / L J * (2*ρ)^j by rw [← he,mul_pow,pow_succ]; field_simp; ring] at hb
  refine le_trans (sub_le_iff_le_add.mpr ?_) hb
  rw [← law_sum,← law_add]
  apply law_le
  intro S _ σ τ
  have hp (p : ℕ) : 0 ≤ marked m J j p S σ τ := ind_nn _
  have hn := sum_nonneg (s := level J j) (fun p _ => hp p)
  have hnext : 0 ≤ survive m J (j+1) S σ τ := ind_nn _
  unfold survive
  by_cases h : regular m J S ∧ near (cross σ τ) (cross τ σ) ∧ agree (E J j) σ τ
  · rw [ind_yes h]
    by_cases ha : agree (E J (j+1)) σ τ
    · rw [ind_yes (And.intro h.1 (And.intro h.2.1 ha))]
      exact le_add_of_nonneg_left hn
    unfold agree at ha
    push Not at ha
    obtain ⟨p,hpS,hpE,hne⟩ := ha
    have hl : p ∈ level J j := mem_sdiff.mpr ⟨hpE,fun h' => hne (h.2.2 p hpS h')⟩
    have heq : marked m J j p S σ τ = 1 :=
      ind_yes ⟨hpS,hne,⟨h.1 j hj.le,h.2.2⟩,h.2.1⟩
    exact (heq.ge.trans (single_le_sum (fun p _ => hp p) hl)).trans
      (le_add_of_nonneg_right hnext)
  · rw [ind_no h]
    exact add_nonneg hn hnext

lemma survive_bound (hm : 0 < m) (hJ : 2 ≤ J) (hsmall : (L J : ℝ) * ρ^J ≤ 1) :
    law J (survive m J 0) ≤ K m / L J * (1 + 20 / (1-2*ρ)) := by
  have hl : (0 : ℝ) < L J := by exact_mod_cast L_pos hJ
  have hk : 0 < K m := pow_pos (G_pos hm) _
  have hr : 0 < 1-2*ρ := sub_pos.mpr constants.2.2.1
  have hd : law J (survive m J J) ≤ K m / L J := by
    refine (le_trans ?_ (gate_bound m J J)).trans ?_
    · apply law_le
      intro S _ σ τ
      unfold survive gate ind
      split_ifs with h h'
      · exact le_rfl
      · exact False.elim (h' ⟨h.1 J le_rfl,h.2.2⟩)
      all_goals norm_num
    · rw [le_div_iff₀ hl]
      linarith only [mul_le_mul_of_nonneg_left hsmall hk.le]
  have hs := sum_le_sum (s := range J) fun j hj => step_survive m hJ (mem_range.mp hj)
  rw [sum_range_sub', ← mul_sum] at hs
  have hgeom : ∑ j ∈ range J, (2*ρ)^j ≤ 1 / (1-2*ρ) := by
    rw [le_div_iff₀ hr]
    have hρ : 0 ≤ ρ := by norm_num [ρ,w]
    linarith only [mul_neg_geom_sum (2*ρ) J, show 0 ≤ (2*ρ)^J by positivity]
  have hstep := hs.trans (mul_le_mul_of_nonneg_left hgeom (by positivity))
  exact ((sub_le_iff_le_add.mp hstep).trans (add_le_add le_rfl hd)).trans (le_of_eq (by ring))

lemma π_nn (hJ : 2 ≤ J) (a : ℕ) : 0 ≤ π J a :=
  div_nonneg (by positivity) (M_pos hJ).le

def matchesBin (m a b : ℕ) (σ : Lab S) : Prop :=
  bin m (a * labelled S σ 1) = bin m (b * labelled S σ 2)

lemma two_matches (hm : 0 < m) (hS : S ⊆ P J) {a b : ℕ} (ha : a ∈ R J) (hb : b ∈ R J)
    {σ τ : Lab S} (hσ : matchesBin m a b σ) (hτ : matchesBin m a b τ) :
    cross σ τ ≤ 4 * cross τ σ := by
  have h₁ := (mem_band.mp ha).1.pos
  have h₂ := (mem_band.mp hb).1.pos
  have hx := bin_ratio hm (Nat.mul_pos h₂ (lab_pos hS σ 2)) hσ
  have hy := bin_ratio hm (Nat.mul_pos h₁ (lab_pos hS τ 1)) (Eq.symm hτ)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos h₁ h₂)
  unfold cross
  convert Nat.mul_le_mul hx hy using 1 <;> ring

lemma anchor_pair (hm : 0 < m) (hJ : 2 ≤ J) (hS : S ⊆ P J)
    {b : ℕ} (hb : b ∈ R J) (σ τ : Lab S) :
    ∑ a ∈ R J, π J a * (ind (matchesBin m a b σ) * ind (matchesBin m a b τ)) ≤
      12 / (L J : ℝ) * ind (near (cross σ τ) (cross τ σ)) := by
  by_cases h : near (cross σ τ) (cross τ σ)
  · rw [ind_yes h,mul_one]
    refine le_trans ?_ (anchor_collision hJ hm (lab_pos hS σ 1) (bin m (b*labelled S σ 2)))
    rw [sum_filter]
    apply sum_le_sum
    intro a _
    have hn := π_nn hJ a
    unfold matchesBin ind
    split_ifs <;> simp [hn]
  · rw [ind_no h,mul_zero]
    apply sum_nonpos
    intro a ha
    by_cases hσ : matchesBin m a b σ
    · have hτ : ¬ matchesBin m a b τ := fun ht =>
        h ⟨two_matches hm hS ha hb hσ ht,two_matches hm hS ha hb ht hσ⟩
      simp [ind_no hτ]
    · simp [ind_no hσ]

lemma f_sq (m a b : ℕ) (S : Finset ℕ) :
    f m S a b ^ 2 = avg₂ S fun σ τ => ind (matchesBin m a b σ) * ind (matchesBin m a b τ) := by
  unfold f avg₂
  rw [div_pow, ← pow_mul, mul_comm S.card, pow_mul, show (3 : ℝ)^2 = 9 by norm_num,
    sq, sum_mul]
  simp_rw [mul_sum]
  apply congrArg (· / (9:ℝ)^S.card)
  apply sum_congr rfl
  intro σ _
  apply sum_congr rfl
  intro τ _
  unfold ind matchesBin
  split_ifs <;> rfl

lemma f_sq_avg (hm : 0 < m) (hJ : 2 ≤ J) (hS : S ⊆ P J) (hr : regular m J S) :
    (∑ a ∈ R J, π J a * ∑ b ∈ R J, π J b * f m S a b ^ 2) ≤
      12 / (L J : ℝ) * avg₂ S (survive m J 0 S) := by
  have he : E J 0 = ∅ := by simp [E, band, scale, L]
  have hag (σ τ : Lab S) : agree (E J 0) σ τ := by simp [agree,he]
  simp only [mul_sum]
  conv_lhs => enter [2, a, 2, b]; rw [mul_left_comm]
  rw [sum_comm]
  calc
    _ ≤ ∑ b ∈ R J, π J b * (12 / (L J : ℝ) * avg₂ S (survive m J 0 S)) := by
      apply sum_le_sum
      intro b hb
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (π_nn hJ b)
      simp only [f_sq, avg₂, ← mul_div_assoc, ← sum_div, survive,hr,true_and,hag,and_true]
      apply div_le_div_of_nonneg_right _ (by positivity)
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_le_sum
      intro σ _
      rw [sum_comm]
      exact sum_le_sum fun τ _ => anchor_pair hm hJ hS hb σ τ
    _ = _ := by rw [← sum_mul,anchor_sum hJ,one_mul]

theorem second_moment : SecondMoment := by
  intro m J hm hJ hsmall
  have hl : (0 : ℝ) < L J := by exact_mod_cast L_pos hJ
  calc
    _ ≤ 12 / (L J : ℝ) * law J (survive m J 0) := by
      rw [sum_filter,law,mul_sum]
      apply sum_le_sum
      intro S hS
      rw [mul_left_comm]
      by_cases h : regular m J S
      · rw [if_pos h]
        exact mul_le_mul_of_nonneg_left (f_sq_avg hm hJ (mem_powerset.mp hS) h)
          (ν_nonneg zero_le_one _ _)
      · rw [if_neg h]
        exact mul_nonneg (ν_nonneg zero_le_one _ _) (mul_nonneg (by positivity)
          (div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nn _) (by positivity)))
    _ ≤ _ := (mul_le_mul_of_nonneg_left (survive_bound hm hJ hsmall) (by positivity :
      0 ≤ 12 / (L J : ℝ))).trans (le_of_eq (by unfold C; ring))


abbrev Triple := ZMod 3 → ℕ

def Balanced (m : ℕ) (A : Finset ℕ) (v : Triple) : Prop :=
  Function.Injective v ∧ (∀ i, v i ∣ d A) ∧ (∀ i j, v i ^ m ≤ 2 * v j ^ m) ∧
    (v 0).lcm (v 1) = (v 1).lcm (v 2) ∧ (v 1).lcm (v 2) = (v 0).lcm (v 2)

def vertex (V : Finset Triple) (mass : Triple → ℝ) (n : ℕ) : ℝ :=
  ∑ v ∈ V, ∑ i : ZMod 3, if v i = n then mass v / 3 else 0

def LocalLemma : Prop :=
  ∀ m : ℕ, 0 < m → ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∀ Y : ℕ,
    ∃ (A : Finset ℕ) (V : Finset Triple) (mass : Triple → ℝ),
      (∀ p ∈ A, Nat.Prime p ∧ Y < p) ∧ (∀ v ∈ V, Balanced m A v ∧ 0 ≤ mass v) ∧
      θ ≤ ∑ v ∈ V, mass v ∧ (∀ S ∈ A.powerset, vertex V mass (d S) ≤ ν 1 A S)

/- Pair and triple measures. The pair law below is unrestricted until the
   indicator of an equal bin is applied. -/

abbrev Sub := Finset ℕ
abbrev Obj := ℕ × Sub
abbrev Config := Sub × Sub × Sub
abbrev PairFn := Sub → Obj → Obj → ℝ

def ws {α : Type} (A : Finset α) (w : α → ℝ) (g : α → ℝ) := ∑ i ∈ A, w i * g i

section
variable {α δ : Type} {A : Finset α} {B : Finset δ} {r : α → ℝ} {s : δ → ℝ}

lemma ws_comm (g : α → δ → ℝ) :
    ws A r (fun x => ws B s (g x)) = ws B s (fun y => ws A r (fun x => g x y)) := by
  simp only [ws,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

lemma ws_mul (c : ℝ) (g : α → ℝ) : ws A r (fun i => c * g i) = c * ws A r g := by
  rw [ws,ws,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

lemma ws_rmul (c : ℝ) (g : α → ℝ) : ws A r (fun i => g i * c) = ws A r g * c := by
  simp only [ws,sum_mul,mul_assoc]

lemma ws_add (g h : α → ℝ) : ws A r (fun i => g i + h i) = ws A r g + ws A r h := by
  simp only [ws,mul_add,sum_add_distrib]

lemma ws_const (h : ∑ x ∈ A, r x = 1) (c : ℝ) : ws A r (fun _ => c) = c := by
  rw [ws,← sum_mul,h,one_mul]

lemma ws_le {g h : α → ℝ} (hn : ∀ x ∈ A, 0 ≤ r x) (hl : ∀ x ∈ A, g x ≤ h x) :
    ws A r g ≤ ws A r h := sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hl x hx) (hn x hx)

lemma ws_sum (g : α → δ → ℝ) :
    ws A r (fun x => ∑ y ∈ B, g x y) = ∑ y ∈ B, ws A r (fun x => g x y) := by
  simp only [ws,mul_sum]
  rw [sum_comm]

lemma ws_prod (g : α × δ → ℝ) :
    ws (A ×ˢ B) (fun z => r z.1 * s z.2) g = ws A r fun i => ws B s fun k => g (i,k) := by
  simp only [ws,sum_product,mul_sum,mul_assoc]

lemma ws_ind (A : Finset α) (r : α → ℝ) (B : α → Prop) [DecidablePred B] :
    ws A r (fun i => ind (B i)) = ∑ i ∈ A with B i, r i := by
  rw [ws,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : B i <;> simp [ind,h]
end

def subs (J : ℕ) := (P J).powerset
def μ (J : ℕ) := ν 3 (P J)
def objs (J : ℕ) := R J ×ˢ subs J
def wt (J : ℕ) (x : Obj) := π J x.1 * μ J x.2
def valO (x : Obj) := x.1 * d x.2
def key (m : ℕ) (x : Obj) := bin m (valO x)
def W (m J k : ℕ) := ws (objs J) (wt J) fun x => ind (key m x = k)
def pair (J : ℕ) (g : PairFn) :=
  ws (subs J) (μ J) fun U => ws (objs J) (wt J) fun x => ws (objs J) (wt J) (g U x)

lemma μsum (J : ℕ) : ∑ S ∈ subs J, μ J S = 1 := ν_sum (by norm_num : (0:ℝ) ≤ 3) _
lemma μnn (J : ℕ) (S : Sub) : 0 ≤ μ J S := ν_nonneg (by norm_num) _ _
lemma wnn (hJ : 2 ≤ J) (x : Obj) : 0 ≤ wt J x := mul_nonneg (π_nn hJ _) (μnn ..)
lemma Wnn (m : ℕ) (hJ : 2 ≤ J) (k : ℕ) : 0 ≤ W m J k :=
  sum_nonneg fun x _ => mul_nonneg (wnn hJ x) (ind_nn _)

lemma wo (J : ℕ) (g : Obj → ℝ) :
    ws (objs J) (wt J) g = ws (R J) (π J) fun a => ws (subs J) (μ J) fun X => g (a,X) :=
  ws_prod g

lemma pair_le (hJ : 2 ≤ J) {g h : PairFn}
    (he : ∀ U ∈ subs J, ∀ x ∈ objs J, ∀ y ∈ objs J, g U x y ≤ h U x y) :
    pair J g ≤ pair J h :=
  ws_le (fun _ _ => μnn ..) fun U hu => ws_le (fun _ _ => wnn hJ _) fun x hx =>
    ws_le (fun _ _ => wnn hJ _) (he U hu x hx)

lemma pair_add (J : ℕ) (g h : PairFn) :
    pair J (fun U x y => g U x y + h U x y) = pair J g + pair J h := by
  simp only [pair,ws_add]

lemma pair_expand (J : ℕ) (g : PairFn) :
    pair J g = ws (R J) (π J) fun a => ws (R J) (π J) fun b =>
      ws (subs J) (μ J) fun U => ws (subs J) (μ J) fun X =>
        ws (subs J) (μ J) fun Y => g U (a,X) (b,Y) := by
  unfold pair
  simp only [wo]
  rw [ws_comm]
  apply congrArg (ws _ _)
  funext a
  conv_lhs => enter [3,U]; rw [ws_comm]
  rw [ws_comm]

lemma small_μ (hJ : 2 ≤ J) :
    1/2 ≤ ∑ X ∈ small (L J) (P J), μ J X := by
  have hl : (0 : ℝ) < L J := by exact_mod_cast L_pos hJ
  have hz := Zb_pos (by norm_num : (0:ℝ) ≤ 3) (P J)
  have hb : ∑ p ∈ P J, (bits p : ℝ)/p ≤ 4 * L J :=
    (sum_le_sum_of_subset_of_nonneg (show P J ⊆ primes (L J) from sdiff_subset)
      fun _ _ _ => by positivity).trans (bits_sum _)
  have hm := (raw_moment (by norm_num : (1:ℝ) ≤ 3) (P J)).trans
    (mul_le_mul_of_nonneg_left hb hz.le)
  have hc : (8 * (L J : ℝ)) * (∑ S ∈ (P J).powerset \ small (L J) (P J), raw 3 S) ≤
      ∑ S ∈ (P J).powerset, raw 3 S * (∑ p ∈ S, (bits p : ℝ)) := by
    rw [mul_sum]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg sdiff_subset
      fun S _ _ => mul_nonneg (raw_nonneg (by norm_num) S) (by positivity))
    intro S hS
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hS
    have h : 8*L J < ∑ p ∈ S, bits p := lt_of_not_ge fun h => h2 (mem_filter.mpr ⟨h1,h⟩)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h.le) (raw_nonneg (by norm_num) S)
  have he := sum_sdiff (show small (L J) (P J) ⊆ (P J).powerset from filter_subset _ _)
    (f := raw 3)
  rw [raw_sum] at he
  unfold μ ν
  rw [← sum_div,le_div_iff₀ hz]
  apply le_of_mul_le_mul_left _ hl
  linarith only [hc,hm,congrArg (fun z : ℝ => (L J : ℝ) * z) he]

lemma bin_mass (hm : 0 < m) (hJ : 2 ≤ J) :
    β m / L J ≤ pair J (fun _ x y => ind (key m x = key m y)) := by
  let n := (D+8)*L J*m+1
  have hmem (a : ℕ) (ha : a ∈ R J) (X : Sub) (hx : X ∈ small (L J) (P J)) :
      key m (a,X) ∈ range n := by
    have h : a*d X ≤ 2^((D+8)*L J) := by
      rw [add_mul,pow_add]
      exact Nat.mul_le_mul (mem_band.mp ha).2.2 ((d_le X).trans
        (Nat.pow_le_pow_right (by decide) (mem_filter.mp hx).2))
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    change Nat.log 2 ((a*d X)^m) ≤ _
    rw [← Nat.log_pow (by decide : 1 < 2) ((D+8)*L J*m),pow_mul]
    exact Nat.log_mono_right (Nat.pow_le_pow_left h _)
  have hw : 1/2 ≤ ∑ k ∈ range n, W m J k := by
    have hs := small_μ hJ
    calc
      _ ≤ ∑ z ∈ R J ×ˢ small (L J) (P J), wt J z := by
        simp only [sum_product,wt,← mul_sum,← sum_mul,anchor_sum hJ,one_mul]
        exact hs
      _ ≤ _ := by
        simp only [W,ws]
        rw [sum_comm]
        refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show R J ×ˢ small (L J) (P J) ⊆
          objs J from product_subset_product (Subset.refl _) (filter_subset ..))
          fun _ _ _ => sum_nonneg fun _ _ => mul_nonneg (wnn hJ _) (ind_nn _))
        apply sum_le_sum
        rintro ⟨a,X⟩ hz
        obtain ⟨ha,hx⟩ := mem_product.mp hz
        simp [ind,hmem a ha X hx]
  have hc : ∑ k ∈ range n, W m J k ^ 2 ≤ pair J (fun _ x y => ind (key m x = key m y)) := by
    unfold pair
    rw [ws_const (μsum J)]
    have he (k : ℕ) : W m J k ^ 2 = ws (objs J) (wt J) (fun x =>
        ws (objs J) (wt J) fun y => ind (key m x = k) * ind (key m y = k)) := by
      simp only [W,sq,ws_mul,ws_rmul]
    simp_rw [he]
    rw [← ws_sum]
    apply ws_le (fun _ _ => wnn hJ _)
    intro x _
    rw [← ws_sum]
    apply ws_le (fun _ _ => wnn hJ _)
    intro y _
    simp [ind,eq_comm]
    split_ifs <;> norm_num
  have hcs : (∑ k ∈ range n, W m J k)^2 ≤ (n:ℝ) * ∑ k ∈ range n, W m J k ^ 2 := by
    simpa only [card_range] using (sq_sum_le_card_mul_sum_sq (s := range n) (f := W m J))
  have hh := (pow_le_pow_left₀ (by norm_num) hw 2).trans
    (hcs.trans (mul_le_mul_of_nonneg_left hc (by positivity)))
  have hl : (1:ℝ) ≤ L J := by exact_mod_cast L_pos hJ
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hn : (n:ℝ) ≤ 256 * m * L J := by
    unfold n D
    push_cast
    nlinarith
  have hpos := L_pos hJ
  rw [β,div_div,div_le_iff₀ (by positivity)]
  have hn' : (0:ℝ) < n := by unfold n; positivity
  have hnn := nonneg_of_mul_nonneg_right (le_trans (by norm_num) hh) hn'
  linarith only [hh,mul_le_mul_of_nonneg_right hn hnn]

def apart (U X Y : Sub) : Prop := Disjoint U X ∧ Disjoint U Y ∧ Disjoint X Y
def clean (U : Sub) (x y : Obj) : Prop := x.1 ≠ y.1 ∧ apart U x.2 y.2

lemma incl_bound (hp : p ∈ P J) :
    ws (subs J) (μ J) (fun X => ind (p ∈ X)) ≤ 1 / (p : ℝ) := by
  let A := (P J).erase p
  have ha : p ∉ A := by simp [A]
  have hs (S : Sub) (hS : S ∈ A.powerset) : p ∉ S := fun h => ha (mem_powerset.mp hS h)
  have hsum : ∑ S ∈ A.powerset, μ J S ≤ 1 := by
    exact (sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr (erase_subset ..))
      fun _ _ _ => μnn ..).trans_eq (μsum J)
  unfold ws subs
  conv_lhs => arg 1; rw [show P J = insert p A from (insert_erase hp).symm]
  rw [sum_powerset_insert ha, sum_eq_zero (fun S hS => by simp [ind,hs S hS]),zero_add]
  calc
    _ = (1 / (3*p : ℝ)) * ∑ S ∈ A.powerset, μ J S := by
      rw [mul_sum]
      apply sum_congr rfl
      intro S hS
      simp [ind,μ,ν,raw,prod_insert (hs S hS),mul_div_assoc]
    _ ≤ 1 / (3*p : ℝ) := mul_le_of_le_one_right (by positivity) hsum
    _ ≤ _ := one_div_le_one_div_of_le (by exact_mod_cast (mem_band.mp hp).1.pos) (by linarith)

lemma overlap (J : ℕ) :
    ws (subs J) (μ J) (fun X => ws (subs J) (μ J) fun Y => ind (¬ Disjoint X Y)) ≤
      1 / (2:ℝ)^T J := by
  have ht := square_tail (P := P J) (by positivity : 0 < 2^T J) fun _ h => (mem_band.mp h).2.1
  push_cast at ht
  calc
    _ ≤ ws (subs J) (μ J) (fun X => ws (subs J) (μ J) fun Y =>
          ∑ p ∈ P J, ind (p ∈ X) * ind (p ∈ Y)) := by
      apply ws_le (fun _ _ => μnn ..)
      intro X hx
      apply ws_le (fun _ _ => μnn ..)
      intro Y _
      have hn (p : ℕ) : 0 ≤ ind (p ∈ X) * ind (p ∈ Y) := mul_nonneg (ind_nn _) (ind_nn _)
      by_cases h : Disjoint X Y
      · rw [ind_no (not_not.mpr h)]
        exact sum_nonneg (fun p _ => hn p)
      obtain ⟨p,hp,hq⟩ := not_disjoint_iff.mp h
      refine le_trans ?_ (single_le_sum (fun p _ => hn p) (mem_powerset.mp hx hp))
      simp [ind,h,hp,hq]
    _ ≤ _ := by
      simp only [ws_sum,ws_mul,ws_rmul]
      refine le_trans (sum_le_sum ?_) ht
      intro p hp
      have hn : 0 ≤ ws (subs J) (μ J) (fun X => ind (p ∈ X)) :=
        sum_nonneg fun _ _ => mul_nonneg (μnn ..) (ind_nn _)
      simpa only [sq,div_mul_div_comm,one_mul] using
        mul_self_le_mul_self hn (incl_bound hp)

lemma anchor_repeat (hJ : 2 ≤ J) :
    ws (R J) (π J) (fun a => ws (R J) (π J) fun b => ind (a = b)) ≤ 4 / (2:ℝ)^T J := by
  have hl := (T_le_scale J 0).trans (scale_le_L J 0)
  have ht := square_tail (P := R J) (by positivity : 0 < 2^T J) fun _ h =>
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hl) (mem_band.mp h).2.1
  push_cast at ht
  calc
    _ ≤ ∑ a ∈ R J, 4 * (1 / (a:ℝ)^2) := by
      apply sum_le_sum
      intro a ha
      simp [ws,ind,ha]
      have hm := M_pos hJ
      have hb : π J a ≤ 2 / (a:ℝ) := by
        rw [π,div_le_iff₀ hm]
        exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (M_lower hJ) (by positivity))
      exact (mul_self_le_mul_self (π_nn hJ a) hb).trans (le_of_eq (by ring))
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 4)).trans (le_of_eq (by ring))

lemma dirty_bound {Y : ℕ} (hg : GoodScale m Y J) :
    pair J (fun U x y => ind (¬ clean U x y)) ≤ β m / (18 * L J) := by
  have hJ := hg.1
  calc
    _ ≤ pair J (fun U x y => ind (x.1 = y.1) + ind (¬ Disjoint U x.2) +
          ind (¬ Disjoint U y.2) + ind (¬ Disjoint x.2 y.2)) := by
      apply pair_le hJ
      intro U _ x _ y _
      unfold ind clean apart
      split_ifs <;> norm_num
      grind
    _ ≤ _ := by
      simp only [pair_expand,ws_add,ws_const (μsum J),ws_const (anchor_sum hJ)]
      have hl : (0:ℝ) < L J := by exact_mod_cast L_pos hJ
      rw [← div_div,le_div_iff₀ hl]
      have hb : 4 / (2:ℝ)^T J + 1 / (2:ℝ)^T J + 1 / (2:ℝ)^T J + 1 / (2:ℝ)^T J =
          7 / (2:ℝ)^T J := by ring
      refine le_trans (mul_le_mul_of_nonneg_right
        (add_le_add (add_le_add (add_le_add (anchor_repeat hJ) (overlap J)) (overlap J))
          (overlap J)) hl.le) ?_
      rw [hb,div_mul_eq_mul_div]
      exact hg.2.2.2

def part (σ : Lab S) (i : Fin 3) := S.filter fun p => readLab σ p = i
def parts (S : Sub) (σ : Lab S) : Config := (part σ 0,part σ 1,part σ 2)
def join (U X Y : Sub) := U ∪ X ∪ Y

lemma part_d (σ : Lab S) (i : Fin 3) : d (part σ i) = labelled S σ i := by
  rw [labelled_eq,d,part,prod_filter]

lemma part_apart (σ : Lab S) : apart (part σ 0) (part σ 1) (part σ 2) := by
  simp only [apart,disjoint_left,part,mem_filter]
  grind

lemma part_join (σ : Lab S) : join (part σ 0) (part σ 1) (part σ 2) = S := by
  ext p
  simp only [join,part,mem_union,mem_filter]
  generalize readLab σ p = i
  fin_cases i <;> simp

lemma parts_cover (U X Y : Sub) (h : apart U X Y) :
    ∃ σ : Lab (join U X Y), parts _ σ = (U,X,Y) := by
  let σ : Lab (join U X Y) := fun p => if p.val ∈ U then 0 else if p.val ∈ X then 1 else 2
  have he (i : Fin 3) (p : ℕ) : p ∈ part σ i ↔
      p ∈ join U X Y ∧ (if p ∈ U then (0:Fin 3) else if p ∈ X then 1 else 2) = i := by
    by_cases hp : p ∈ join U X Y <;> simp [part,readLab,hp,σ]
  simp only [apart,disjoint_left] at h
  refine ⟨σ,Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  all_goals
    ext p
    simp only [parts]
    rw [he]
    simp only [join,mem_union]
    grind

lemma norm_three (A : Sub) : Zb 1 A ≤ Zb 3 A ^ 3 := by
  unfold Zb
  rw [← prod_pow]
  apply prod_le_prod (fun _ _ => by positivity)
  intro p _
  rw [one_mul]
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/(3*p:ℝ) by
    exact le_trans (by norm_num : (-2:ℝ) ≤ 0) (by positivity)) 3
  exact le_trans (le_of_eq (by push_cast; ring)) h

lemma triple_weight {U X Y : Sub} (h : apart U X Y) (J : ℕ) :
    μ J U * (μ J X * μ J Y) ≤ ν 1 (P J) (join U X Y) / 3^(join U X Y).card := by
  have hr : raw 3 (join U X Y) = raw 3 U * (raw 3 X * raw 3 Y) := by
    unfold raw join
    rw [prod_union (disjoint_union_left.mpr ⟨h.2.1,h.2.2⟩),prod_union h.1,mul_assoc]
  have he (S : Sub) : raw 3 S = raw 1 S / 3^S.card := by
    rw [← prod_const (s := S),raw,raw,← prod_div_distrib]
    exact prod_congr rfl fun p _ => by ring
  unfold μ ν
  rw [div_mul_div_comm,div_mul_div_comm,← hr,he,div_div,div_div,
    show Zb 3 (P J) * (Zb 3 (P J) * Zb 3 (P J)) = Zb 3 (P J)^3 by ring,
    mul_comm (Zb 1 (P J))]
  exact div_le_div_of_nonneg_left (raw_nonneg zero_le_one _)
    (mul_pos (by positivity) (Zb_pos zero_le_one _))
    (mul_le_mul_of_nonneg_left (norm_three _) (by positivity))

def liftPair (m : ℕ) (c : Sub → ℕ → ℕ → ℝ) : PairFn := fun U x y =>
  ind (apart U x.2 y.2 ∧ key m x = key m y) * c (join U x.2 y.2) x.1 y.1

lemma lift_fixed (m J a b : ℕ) {c : Sub → ℕ → ℕ → ℝ} (hc : ∀ S a b, 0 ≤ c S a b) :
    (ws (subs J) (μ J) fun U => ws (subs J) (μ J) fun X =>
      ws (subs J) (μ J) fun Y => liftPair m c U (a,X) (b,Y)) ≤
    ws (subs J) (ν 1 (P J)) fun S => f m S a b * c S a b := by
  let A := (subs J).sigma (fun S => (univ : Finset (Lab S)))
  let F := fun z : (Σ S : Sub, Lab S) => parts z.1 z.2
  let B := (subs J ×ˢ subs J ×ˢ subs J).filter fun z => apart z.1 z.2.1 z.2.2
  let g := fun z : Config => μ J z.1 * (μ J z.2.1 * μ J z.2.2) *
    liftPair m c z.1 (a,z.2.1) (b,z.2.2)
  have hn (z : Config) : 0 ≤ g z := mul_nonneg
    (mul_nonneg (μnn ..) (mul_nonneg (μnn ..) (μnn ..))) (mul_nonneg (ind_nn _) (hc ..))
  have hsub : B ⊆ A.image F := by
    rintro ⟨U,X,Y⟩ hz
    obtain ⟨hz,ha⟩ := mem_filter.mp hz
    simp only [mem_product,subs,mem_powerset] at hz
    obtain ⟨σ,hσ⟩ := parts_cover U X Y ha
    exact mem_image.mpr ⟨⟨_,σ⟩,mem_sigma.mpr ⟨mem_powerset.mpr
      (union_subset (union_subset hz.1 hz.2.1) hz.2.2),mem_univ _⟩,hσ⟩
  calc
    _ = ∑ z ∈ B, g z := by
      unfold B
      rw [sum_filter,sum_product]
      simp only [sum_product,ws,mul_sum]
      apply sum_congr rfl
      intro U _
      apply sum_congr rfl
      intro X _
      apply sum_congr rfl
      intro Y _
      by_cases h : apart U X Y <;> simp [g,liftPair,ind,h,mul_assoc]
    _ ≤ ∑ z ∈ A.image F, g z := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hn _
    _ ≤ ∑ z ∈ A, g (F z) := sum_image_le_of_nonneg (fun z _ => hn z)
    _ ≤ _ := by
      unfold A ws
      rw [sum_sigma]
      apply sum_le_sum
      intro S _
      change (∑ σ : Lab S, g (parts S σ)) ≤ ν 1 (P J) S * (f m S a b * c S a b)
      rw [f,sum_div,sum_mul,mul_sum]
      apply sum_le_sum
      intro σ _
      simp only [g,parts,liftPair,part_join,part_apart,true_and,key,valO,part_d]
      by_cases h : bin m (a * labelled S σ 1) = bin m (b * labelled S σ 2)
      · rw [ind_yes h,one_mul,if_pos h]
        exact (mul_le_mul_of_nonneg_right (triple_weight (part_apart σ) J) (hc ..)).trans
          (le_of_eq (by rw [part_join]; ring))
      · simp [ind,h]

def byState (J : ℕ) (g : Sub → ℕ → ℕ → ℝ) :=
  ws (subs J) (ν 1 (P J)) fun S => ws (R J) (π J) fun a => ws (R J) (π J) (g S a)

lemma pair_lift (m : ℕ) (hJ : 2 ≤ J) {c : Sub → ℕ → ℕ → ℝ} (hc : ∀ S a b, 0 ≤ c S a b) :
    pair J (liftPair m c) ≤ byState J (fun S a b => f m S a b * c S a b) := by
  rw [pair_expand,byState,ws_comm (A := subs J)]
  apply ws_le (fun _ _ => π_nn hJ _)
  intro a _
  rw [ws_comm (A := subs J)]
  exact ws_le (fun _ _ => π_nn hJ _) fun b _ => lift_fixed m J a b hc

lemma f_nn (m : ℕ) (S : Sub) (a b : ℕ) : 0 ≤ f m S a b :=
  div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)

lemma f_mean (hm : 0 < m) (hJ : 2 ≤ J) (hS : S ⊆ P J) :
    ws (R J) (π J) (fun a => ws (R J) (π J) (f m S a)) ≤ 12 / L J := by
  rw [ws_comm]
  refine le_trans (ws_le (fun _ _ => π_nn hJ _) ?_) (ws_const (anchor_sum hJ) (12/L J)).le
  intro b _
  simp only [ws,f,← mul_div_assoc,← sum_div,mul_sum]
  rw [sum_comm,div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ _σ : Lab S, 12 / (L J : ℝ) := by
      apply sum_le_sum
      intro σ _
      have h := anchor_collision hJ hm (lab_pos hS σ 1) (bin m (b*labelled S σ 2))
      simpa only [sum_filter,mul_ite,mul_one,mul_zero] using h
    _ = _ := by simp [Lab,mul_comm]

def Bstar (m : ℕ) := 18 * C m / β m
def Hcap : ℝ := 8 * 72 * D

lemma Bpos (hm : 0 < m) : 0 < Bstar m := by
  have hk := G_pos hm
  have hb := β_pos hm
  have hr := sub_pos.mpr constants.2.2.1
  unfold Bstar C K
  positivity

def cut (m J : ℕ) (S : Sub) (a b : ℕ) : Prop :=
  regular m J S ∧ f m S a b ≤ Bstar m / L J

def good (m J : ℕ) (U : Sub) (x y : Obj) : Prop :=
  clean U x y ∧ cut m J (join U x.2 y.2) x.1 y.1

lemma cut_loss (hs : SecondMoment) (hm : 0 < m) {Y : ℕ} (hg : GoodScale m Y J) :
    byState J (fun S a b => f m S a b * ind (¬ cut m J S a b)) ≤
      β m / (18 * L J) + β m / (18 * L J) := by
  have hj := hg.1
  have hl : (0:ℝ) < L J := by exact_mod_cast L_pos hj
  have hb := β_pos hm
  have hc := Bpos hm
  let g := fun S => ws (R J) (π J) fun a => ws (R J) (π J) fun b =>
    f m S a b * ind (¬ cut m J S a b)
  let v := ν 1 (P J)
  let A := subs J
  change (∑ S ∈ A, v S * g S) ≤ _
  rw [← sum_filter_add_sum_filter_not A (fun S => regular m J S), add_comm]
  apply add_le_add
  · calc
      _ ≤ (∑ S ∈ A with ¬ regular m J S, v S) * (12 / L J) := by
        rw [sum_mul]
        apply sum_le_sum
        intro S hS
        have hr := (mem_filter.mp hS).2
        apply mul_le_mul_of_nonneg_left _ (ν_nonneg zero_le_one _ _)
        simp only [g,cut,hr,false_and,not_false_eq_true,ind,if_true,mul_one]
        exact f_mean hm hj (mem_powerset.mp (mem_filter.mp hS).1)
      _ ≤ _ := (mul_le_mul_of_nonneg_right (irregular_mass hm hj)
        (by positivity : (0:ℝ) ≤ 12 / L J)).trans (by
          unfold G
          field_simp
          norm_num)
  · refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left (hs m J hm hj hg.2.2.1)
      (by positivity : (0:ℝ) ≤ L J / Bstar m)) ?_)
    · rw [mul_sum]
      apply sum_le_sum
      intro S hS
      have hr := (mem_filter.mp hS).2
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (ν_nonneg zero_le_one _ _)
      change g S ≤ _ * ws (R J) (π J) (fun a => ws (R J) (π J) (fun b => f m S a b ^ 2))
      rw [← ws_mul]
      apply ws_le (fun _ _ => π_nn hj _)
      intro a _
      rw [← ws_mul]
      apply ws_le (fun _ _ => π_nn hj _)
      intro b _
      by_cases h : cut m J S a b
      · rw [ind_no (not_not.mpr h),mul_zero]
        positivity
      · rw [ind_yes h,mul_one]
        have hf : Bstar m / L J ≤ f m S a b := le_of_not_ge fun h' => h ⟨hr,h'⟩
        have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ hl).mp hf) (f_nn m S a b)
        rw [div_mul_eq_mul_div,le_div_iff₀ hc]
        linarith only [hh]
    · have he : 0 < C m := by
        have hk := G_pos hm
        have hr := sub_pos.mpr constants.2.2.1
        unfold C K
        positivity
      unfold Bstar
      field_simp
      exact le_rfl

lemma pair_loss (hs : SecondMoment) (hm : 0 < m) {Y : ℕ} (hg : GoodScale m Y J) :
    pair J (fun U x y => ind (key m x = key m y) * ind (¬ good m J U x y)) ≤
      3 * (β m / (18 * L J)) := by
  let c := fun S a b => ind (¬ cut m J S a b)
  calc
    _ ≤ pair J (fun U x y => ind (¬ clean U x y) + liftPair m c U x y) := by
      apply pair_le hg.1
      intro U _ x _ y _
      unfold liftPair c good clean ind
      split_ifs <;> norm_num <;> grind
    _ ≤ _ := by
      rw [pair_add]
      have hc : ∀ S a b, 0 ≤ c S a b := fun _ _ _ => ind_nn _
      exact (add_le_add (dirty_bound hg) ((pair_lift m hg.1 hc).trans (cut_loss hs hm hg))).trans
        (le_of_eq (by ring))

def block (J : ℕ) := P J ∪ R J
def supp (S : Sub) (a b : ℕ) := insert a (insert b S)
def edge (U : Sub) (x y : Obj) := supp (join U x.2 y.2) x.1 y.1

lemma separate (J : ℕ) : Disjoint (P J) (R J) := by
  rw [disjoint_left]
  exact fun _ h k => (mem_band.mp k).2.1.not_ge (mem_band.mp h).2.2

lemma block_prime (J : ℕ) : ∀ p ∈ block J, Nat.Prime p := by
  intro p hp
  rcases mem_union.mp hp with h|h <;> exact (mem_band.mp h).1

lemma support_eq {A B : Sub} (ha : A ⊆ block J) (hb : B ⊆ block J) (h : d A = d B) :
    A = B :=
  (Nat.primeFactors_prod (fun _ h => block_prime J _ (ha h))).symm.trans
    ((congrArg Nat.primeFactors h).trans (Nat.primeFactors_prod (fun _ h => block_prime J _ (hb h))))

lemma supp_sub {a b : ℕ} (hS : S ∈ subs J) (ha : a ∈ R J) (hb : b ∈ R J) :
    supp S a b ⊆ block J := by
  have hs := mem_powerset.mp hS
  unfold supp block
  grind

lemma supp_unique {A : Sub} {a b c e : ℕ} (hS : S ∈ subs J) (ha : a ∈ R J) (hb : b ∈ R J)
    (hA : A ∈ subs J) (hc : c ∈ R J) (he : e ∈ R J) (hab : a ≠ b)
    (h : supp S a b = supp A c e) :
    S = A ∧ ((a = c ∧ b = e) ∨ (a = e ∧ b = c)) := by
  have hs := mem_powerset.mp hS
  have ht := mem_powerset.mp hA
  have hd := disjoint_left.mp (separate J)
  have hh (p : ℕ) : (p = a ∨ p = b ∨ p ∈ S) ↔ (p = c ∨ p = e ∨ p ∈ A) := by
    simpa only [supp,mem_insert] using (show p ∈ supp S a b ↔ p ∈ supp A c e by rw [h])
  constructor
  · ext p
    specialize hh p
    grind
  · have h₁ := hh a
    have h₂ := hh b
    grind

lemma supp_weight {a b : ℕ} (hJ : 2 ≤ J) (hS : S ∈ subs J) (ha : a ∈ R J)
    (hb : b ∈ R J) (hab : a ≠ b) :
    2 * (ν 1 (P J) S * (π J a * π J b)) ≤ Hcap * ν 1 (block J) (supp S a b) := by
  have hs := mem_powerset.mp hS
  have hd := disjoint_left.mp (separate J)
  have hn : b ∉ S := fun h => hd (hs h) hb
  have hn' : a ∉ insert b S := by simp [hab,show a ∉ S from fun h => hd (hs h) ha]
  have hr : raw 1 (supp S a b) = (1/(a:ℝ)) * (1/(b:ℝ)) * raw 1 S := by
    rw [supp,raw,prod_insert hn',prod_insert hn,one_mul,one_mul,mul_assoc,raw]
  have hz : Zb 1 (block J) = Zb 1 (P J) * Zb 1 (R J) := prod_union (separate J)
  have hbp : 0 < Zb 1 (P J) := Z_pos _
  have hbr : 0 < Zb 1 (R J) := Z_pos _
  have hm := M_pos hJ
  have hh : 2 * Zb 1 (R J) ≤ Hcap * M J ^ 2 := by
    have h := (Z_anchors hJ).2
    unfold Z D at h
    unfold Hcap D
    norm_num at h ⊢
    nlinarith [M_lower hJ]
  rw [ν,ν,hr,hz,π,π]
  have hc := mul_le_mul_of_nonneg_right hh
    (show 0 ≤ raw 1 S * (1/(a:ℝ)) * (1/(b:ℝ)) from
      mul_nonneg (mul_nonneg (raw_nonneg zero_le_one _) (by positivity)) (by positivity))
  rw [div_mul_div_comm,div_mul_div_comm,← mul_div_assoc 2,← mul_div_assoc Hcap,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hc hbp.le]

def point (S : Sub) (a b : ℕ) (A : Sub) (c e : ℕ) :=
  ind (A = S) * (ind (c = a) * ind (e = b))

lemma point_sum {a b : ℕ} (hS : S ∈ subs J) (ha : a ∈ R J) (hb : b ∈ R J) :
    byState J (point S a b) = ν 1 (P J) S * (π J a * π J b) := by
  simp [byState,ws,point,ind,hS,ha,hb,mul_ite]

lemma state_le (hJ : 2 ≤ J) {g h : Sub → ℕ → ℕ → ℝ}
    (he : ∀ S ∈ subs J, ∀ a ∈ R J, ∀ b ∈ R J, g S a b ≤ h S a b) :
    byState J g ≤ byState J h :=
  ws_le (fun _ _ => ν_nonneg zero_le_one _ _) fun S hS => ws_le (fun _ _ => π_nn hJ _)
    fun a ha => ws_le (fun _ _ => π_nn hJ _) (he S hS a ha)

def allowed (m J : ℕ) (A S : Sub) (a b : ℕ) :=
  a ≠ b ∧ d (supp S a b) = d A ∧ cut m J S a b

lemma state_cap (hm : 0 < m) (hJ : 2 ≤ J) {A : Sub} (hA : A ∈ (block J).powerset) :
    byState J (fun S a b => f m S a b * ind (allowed m J A S a b)) ≤
      Hcap * (Bstar m / L J) * ν 1 (block J) A := by
  have hc := Bpos hm
  have hn : 0 ≤ Hcap := by unfold Hcap; positivity
  by_cases h : ∃ S ∈ subs J, ∃ a ∈ R J, ∃ b ∈ R J, allowed m J A S a b
  · obtain ⟨S,hS,a,ha,b,hb,hab,he,_⟩ := h
    have heq := support_eq (supp_sub hS ha hb) (mem_powerset.mp hA) he
    calc
      _ ≤ byState J (fun X r s => Bstar m / L J *
          (point S a b X r s + point S b a X r s)) := by
        apply state_le hJ
        intro X hX r hr s hs
        by_cases h : allowed m J A X r s
        · rw [ind_yes h,mul_one]
          have h' := support_eq (supp_sub hX hr hs) (mem_powerset.mp hA) h.2.1
          obtain ⟨rfl,ho⟩ := supp_unique hS ha hb hX hr hs hab (heq.trans h'.symm)
          refine h.2.2.2.trans ?_
          rcases ho with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [point,ind,hab,Ne.symm hab]
        · rw [ind_no h,mul_zero]
          unfold point
          exact mul_nonneg (by positivity) (add_nonneg
            (mul_nonneg (ind_nn _) (mul_nonneg (ind_nn _) (ind_nn _)))
            (mul_nonneg (ind_nn _) (mul_nonneg (ind_nn _) (ind_nn _))))
      _ = Bstar m / L J * (byState J (point S a b) + byState J (point S b a)) := by
        simp only [byState,ws_mul,ws_add]
      _ ≤ _ := by
        rw [point_sum hS ha hb,point_sum hS hb ha,← heq]
        rw [mul_comm (π J b) (π J a), ← two_mul]
        exact (mul_le_mul_of_nonneg_left (supp_weight hJ hS ha hb hab)
          (by positivity : 0 ≤ Bstar m / L J)).trans (le_of_eq (by ring))
  · push Not at h
    refine le_trans (b := byState J (fun _ _ _ => 0)) (state_le hJ ?_) ?_
    · intro S hS a ha b hb
      simp [ind_no (h S hS a ha b hb)]
    · simp only [byState,ws,mul_zero,sum_const_zero]
      exact mul_nonneg (by positivity) (ν_nonneg zero_le_one _ _)

def score (m J : ℕ) (A : Sub) : PairFn := fun U x y =>
  ind (good m J U x y ∧ d (edge U x y) = d A)

lemma pair_cap (hm : 0 < m) (hJ : 2 ≤ J) {A : Sub} (hA : A ∈ (block J).powerset) :
    pair J (fun U x y => ind (key m x = key m y) * score m J A U x y) ≤
      Hcap * (Bstar m / L J) * ν 1 (block J) A := by
  refine le_trans (pair_le hJ ?_) ((pair_lift m hJ
    (show ∀ S a b, 0 ≤ ind (allowed m J A S a b) from fun _ _ _ => ind_nn _)).trans
      (state_cap hm hJ hA))
  intro U _ x _ y _
  unfold score liftPair allowed good clean edge ind
  split_ifs <;> norm_num <;> grind

abbrev Row := Sub × Obj × Obj × Obj
def rows (J : ℕ) := subs J ×ˢ objs J ×ˢ objs J ×ˢ objs J
def rot (r : Row) : Row := (r.1,r.2.2.1,r.2.2.2,r.2.1)
def firstTwo (g : PairFn) (r : Row) := g r.1 r.2.1 r.2.2.1
def same (m : ℕ) (r : Row) :=
  key m r.2.1 = key m r.2.2.1 ∧ key m r.2.2.2 = key m r.2.1
def tri (m J : ℕ) (r : Row) :=
  μ J r.1 * wt J r.2.1 * wt J r.2.2.1 * wt J r.2.2.2 * ind (same m r) /
    W m J (key m r.2.1)

lemma tri_nn (m : ℕ) (hJ : 2 ≤ J) (r : Row) : 0 ≤ tri m J r :=
  div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (μnn ..)
    (wnn hJ _)) (wnn hJ _)) (wnn hJ _)) (ind_nn _)) (Wnn _ hJ _)

lemma rot_mem {r : Row} (hr : r ∈ rows J) : rot r ∈ rows J := by
  simp only [rot,rows,mem_product] at *
  exact ⟨hr.1,hr.2.2.1,hr.2.2.2,hr.2.1⟩

lemma tri_rot (m J : ℕ) (r : Row) : tri m J (rot r) = tri m J r := by
  have he : same m (rot r) ↔ same m r := by unfold same rot; simp only; grind
  by_cases h : same m r
  · rw [tri,tri,ind_yes (he.mpr h),ind_yes h]
    simp only [rot,h.1]
    ring
  · simp [tri,ind_no h,ind_no (mt he.mp h)]

lemma rotate_ws (m J : ℕ) (g : Row → ℝ) :
    ws (rows J) (tri m J) (fun r => g (rot r)) = ws (rows J) (tri m J) g := by
  unfold ws
  refine sum_bij (fun r _ => rot r) (fun r h => rot_mem h) ?_ ?_ ?_
  · intro x _ y _ h
    exact congrArg (fun z => rot (rot z)) h
  · intro y hy
    exact ⟨_,rot_mem (rot_mem hy),rfl⟩
  · intro x _
    rw [tri_rot]

lemma marginal (m : ℕ) (hJ : 2 ≤ J) (g : PairFn) :
    ws (rows J) (tri m J) (firstTwo g) =
      pair J (fun U x y => ind (key m x = key m y) * g U x y) := by
  simp only [rows,ws,pair,sum_product,mul_sum]
  apply sum_congr rfl
  intro U _
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y _
  have hW : wt J x ≤ W m J (key m x) := by
    refine le_trans ?_ (single_le_sum (f := fun z => wt J z * ind (key m z = key m x))
      (fun z _ => mul_nonneg (wnn hJ _) (ind_nn _)) hx)
    simp [ind]
  by_cases hx0 : wt J x = 0
  · simp [tri,hx0]
  have hw := lt_of_lt_of_le (lt_of_le_of_ne (wnn hJ x) (Ne.symm hx0)) hW
  by_cases h : key m x = key m y
  · rw [ind_yes h]
    calc
      _ = μ J U * (wt J x * (wt J y * (1 * g U x y))) / W m J (key m x) *
          W m J (key m x) := by
        conv_rhs => arg 2; unfold W ws
        rw [mul_sum]
        apply sum_congr rfl
        intro z _
        simp only [tri,same,h,true_and,firstTwo]
        ring
      _ = _ := div_mul_cancel₀ _ hw.ne'
  · simp [tri,same,h,ind]

def keep (m J : ℕ) (r : Row) : Prop :=
  same m r ∧ good m J r.1 r.2.1 r.2.2.1 ∧ good m J r.1 r.2.2.1 r.2.2.2 ∧
    good m J r.1 r.2.2.2 r.2.1
def kept (m J : ℕ) := (rows J).filter (keep m J)

lemma kept_mass (hs : SecondMoment) (hm : 0 < m) {Y : ℕ} (hg : GoodScale m Y J) :
    β m / (2 * L J) ≤ ∑ r ∈ kept m J, tri m J r := by
  have hj := hg.1
  let bad := firstTwo (fun U x y => ind (¬ good m J U x y))
  let t := tri m J
  have loss : ws (rows J) t bad ≤ 3 * (β m / (18 * L J)) := by
    rw [show t = tri m J by rfl, show bad = firstTwo (fun U x y => ind (¬ good m J U x y))
      by rfl, marginal m hj]
    exact pair_loss hs hm hg
  have tot : β m / L J ≤ ws (rows J) t (fun _ => 1) := by
    have h := marginal m hj (fun _ _ _ => 1)
    simp only [mul_one] at h
    exact (bin_mass hm hj).trans_eq h.symm
  have hbound : β m / L J ≤ ws (rows J) t (fun r =>
      ind (keep m J r) + bad r + bad (rot r) + bad (rot (rot r))) := by
    refine tot.trans ?_
    unfold ws
    apply sum_le_sum
    intro r _
    by_cases h : same m r
    · apply mul_le_mul_of_nonneg_left _ (tri_nn m hj r)
      simp only [keep,h,true_and,bad,firstTwo,rot,ind]
      split_ifs <;> norm_num
      grind
    · simp [t,tri,ind_no h]
  simp only [ws_add,t,rotate_ws] at hbound
  rw [rotate_ws m J (fun r => bad (rot r)),rotate_ws,ws_ind] at hbound
  change β m / (2 * L J) ≤ ∑ r ∈ rows J with keep m J r, tri m J r
  unfold t at loss
  rw [mul_comm 2,← div_div]
  rw [mul_comm 18,← div_div] at loss
  linarith only [loss,hbound]

lemma d_sub {A B : Sub} (h : A ⊆ B) : d A ∣ d B := prod_dvd_prod_of_subset _ _ _ h

lemma d_union_lcm {A B : Sub} (ha : A ⊆ block J) (hb : B ⊆ block J) :
    (d A).lcm (d B) = d (A ∪ B) := by
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd (d_sub subset_union_left) (d_sub subset_union_right)
  · apply prod_primes_dvd _ (fun _ h => Nat.prime_iff.mp (block_prime J _ (union_subset ha hb h)))
    intro p hp
    rcases mem_union.mp hp with h|h
    · exact (dvd_prod_of_mem (fun p => p) h).trans (Nat.dvd_lcm_left ..)
    · exact (dvd_prod_of_mem (fun p => p) h).trans (Nat.dvd_lcm_right ..)

lemma obj_pos {x : Obj} (hx : x ∈ objs J) : 0 < valO x :=
  Nat.mul_pos (mem_band.mp (mem_product.mp hx).1).1.pos
    (d_pos fun _ h => (mem_band.mp (mem_powerset.mp (mem_product.mp hx).2 h)).1)

lemma edge_sub {U : Sub} {x y : Obj} (hu : U ∈ subs J) (hx : x ∈ objs J) (hy : y ∈ objs J) :
    edge U x y ⊆ block J :=
  supp_sub (mem_powerset.mpr (union_subset (union_subset (mem_powerset.mp hu)
    (mem_powerset.mp (mem_product.mp hx).2)) (mem_powerset.mp (mem_product.mp hy).2)))
      (mem_product.mp hx).1 (mem_product.mp hy).1

lemma d_edge {U : Sub} {x y : Obj} (hu : U ∈ subs J) (hx : x ∈ objs J) (hy : y ∈ objs J)
    (h : clean U x y) : d (edge U x y) = d U * valO x * valO y := by
  have hs : join U x.2 y.2 ⊆ P J := union_subset (union_subset (mem_powerset.mp hu)
    (mem_powerset.mp (mem_product.mp hx).2)) (mem_powerset.mp (mem_product.mp hy).2)
  have hd := disjoint_left.mp (separate J)
  have ha : x.1 ∉ join U x.2 y.2 := fun k => hd (hs k) (mem_product.mp hx).1
  have hb : y.1 ∉ join U x.2 y.2 := fun k => hd (hs k) (mem_product.mp hy).1
  unfold edge supp d valO
  rw [prod_insert (by simp [h.1,ha]),prod_insert hb,join,
    prod_union (disjoint_union_left.mpr ⟨h.2.2.1,h.2.2.2⟩),prod_union h.2.1,d,d]
  ring

def make3 (a b c : ℕ) : Triple := fun i => if i = 0 then a else if i = 1 then b else c

def out (r : Row) := make3 (d (edge r.1 r.2.1 r.2.2.1))
  (d (edge r.1 r.2.2.1 r.2.2.2)) (d (edge r.1 r.2.2.2 r.2.1))

lemma zcases (i : ZMod 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  revert i
  decide

lemma edge_neq {U : Sub} {x y z : Obj} (hu : U ∈ subs J) (hx : x ∈ objs J)
    (hy : y ∈ objs J) (hz : z ∈ objs J) (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1) :
    d (edge U x y) ≠ d (edge U y z) := by
  intro h
  have he := support_eq (edge_sub hu hx hy) (edge_sub hu hy hz) h
  have ha : x.1 ∈ edge U y z := he ▸ (show x.1 ∈ edge U x y from mem_insert_self ..)
  have hs : join U y.2 z.2 ⊆ P J := union_subset (union_subset (mem_powerset.mp hu)
    (mem_powerset.mp (mem_product.mp hy).2)) (mem_powerset.mp (mem_product.mp hz).2)
  simp only [edge,supp,mem_insert,hxy,hxz,false_or] at ha
  exact disjoint_left.mp (separate J) (hs ha) (mem_product.mp hx).1

lemma edge_ratio {U : Sub} {x y z : Obj} (hu : U ∈ subs J) (hx : x ∈ objs J)
    (hy : y ∈ objs J) (hz : z ∈ objs J) (hxy : clean U x y) (hyz : clean U y z)
    (he : key m x = key m z) :
    d (edge U x y)^m ≤ 2 * d (edge U y z)^m ∧ d (edge U y z)^m ≤ 2 * d (edge U x y)^m := by
  rw [d_edge hu hx hy hxy,d_edge hu hy hz hyz]
  constructor
  · convert Nat.mul_le_mul_left ((d U)^m * (valO y)^m) (bin_close (obj_pos hz) he).le
      using 1
    all_goals simp only [mul_pow]
    all_goals ring
  · convert Nat.mul_le_mul_left ((d U)^m * (valO y)^m) (bin_close (obj_pos hx) (Eq.symm he)).le
      using 1
    all_goals simp only [mul_pow]
    all_goals ring

lemma edge_unions (U : Sub) (x y z : Obj) :
    edge U x y ∪ edge U y z = edge U y z ∪ edge U z x ∧
    edge U y z ∪ edge U z x = edge U x y ∪ edge U z x := by
  constructor <;> ext p <;> simp only [edge,supp,join,mem_union,mem_insert] <;> grind only

lemma out_balanced {r : Row} (hr : r ∈ kept m J) : Balanced m (block J) (out r) := by
  rcases r with ⟨U,x,y,z⟩
  simp only [kept,mem_filter,rows,mem_product,keep,same,out] at hr ⊢
  obtain ⟨⟨hu,hx,hy,hz⟩,⟨h1,h2⟩,hxy,hyz,hzx⟩ := hr
  have ha := edge_sub hu hx hy
  have hb := edge_sub hu hy hz
  have hc := edge_sub hu hz hx
  have hn := edge_neq hu hx hy hz hxy.1.1 (Ne.symm hzx.1.1)
  have hn' := edge_neq hu hy hz hx hyz.1.1 (Ne.symm hxy.1.1)
  have hn'' := edge_neq hu hz hx hy hzx.1.1 (Ne.symm hyz.1.1)
  have h₁ := edge_ratio hu hx hy hz hxy.1 hyz.1 h2.symm
  have h₂ := edge_ratio hu hy hz hx hyz.1 hzx.1 h1.symm
  have h₃ := edge_ratio hu hz hx hy hzx.1 hxy.1 (h2.trans h1)
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    rcases zcases i with rfl|rfl|rfl <;> rcases zcases j with rfl|rfl|rfl <;>
      norm_num [make3] <;> grind
  · intro i
    unfold make3
    split_ifs <;> first | exact d_sub ha | exact d_sub hb | exact d_sub hc
  · intro i j
    unfold make3
    split_ifs <;> omega
  · norm_num [make3,show (2 : ZMod 3) ≠ 0 by decide,show (2 : ZMod 3) ≠ 1 by decide,
      d_union_lcm ha hb,d_union_lcm hb hc,d_union_lcm ha hc]
    exact ⟨congrArg d (edge_unions U x y z).1,congrArg d (edge_unions U x y z).2⟩

lemma kept_cap (hm : 0 < m) (hJ : 2 ≤ J) {A : Sub} (hA : A ∈ (block J).powerset)
    (i : ZMod 3) :
    ws (kept m J) (tri m J) (fun r => ind (out r i = d A)) ≤
      Hcap * (Bstar m / L J) * ν 1 (block J) A := by
  let g := firstTwo (score m J A)
  have hn (r : Row) : 0 ≤ g r := ind_nn _
  have hb : ws (rows J) (tri m J) g ≤ Hcap * (Bstar m / L J) * ν 1 (block J) A := by
    unfold g
    rw [marginal m hJ]
    exact pair_cap hm hJ hA
  have aux (k : Row → Row) (he : ws (rows J) (tri m J) (fun r => g (k r)) =
      ws (rows J) (tri m J) g)
      (hk : ∀ r ∈ kept m J, ind (out r i = d A) = g (k r)) :
      ws (kept m J) (tri m J) (fun r => ind (out r i = d A)) ≤
        Hcap * (Bstar m / L J) * ν 1 (block J) A := by
    rw [← he] at hb
    refine le_trans ?_ hb
    unfold ws
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show kept m J ⊆ rows J from filter_subset ..)
      fun r _ _ => mul_nonneg (tri_nn m hJ r) (hn _))
    exact sum_le_sum fun r hr => le_of_eq (congrArg (tri m J r * ·) (hk r hr))
  rcases zcases i with rfl|rfl|rfl
  · apply aux id rfl
    intro r h
    have ht := (mem_filter.mp h).2.2.1
    simp [out,make3,g,firstTwo,score,ht]
  · apply aux rot (rotate_ws m J g)
    intro r h
    have ht := (mem_filter.mp h).2.2.2.1
    simp [out,make3,g,firstTwo,score,rot,ht]
  · apply aux (fun r => rot (rot r)) ((rotate_ws m J (fun r => g (rot r))).trans (rotate_ws m J g))
    intro r h
    have ht := (mem_filter.mp h).2.2.2.2
    simp [out,make3,g,firstTwo,score,rot,ht,show (2 : ZMod 3) ≠ 0 by decide,
      show (2 : ZMod 3) ≠ 1 by decide]

/- Collect repeated outputs by summing over their fibers. -/
def pushWt {α δ : Type} [DecidableEq δ] (A : Finset α) (w : α → ℝ) (g : α → δ) (v : δ) :=
  ∑ r ∈ A with g r = v, w r

lemma push_sum {α δ : Type} [DecidableEq δ] (A : Finset α) (w : α → ℝ) (g : α → δ)
    (h : δ → ℝ) : ws (A.image g) (pushWt A w g) h = ws A w (fun r => h (g r)) := by
  unfold ws pushWt
  conv_rhs =>
    rw [← sum_fiberwise_of_maps_to (show ∀ r ∈ A, g r ∈ A.image g from
      fun _ hr => mem_image_of_mem g hr)]
  apply sum_congr rfl
  intro v _
  rw [sum_mul]
  exact sum_congr rfl fun r hr => congrArg (fun z => w r * h z) (mem_filter.mp hr).2.symm

lemma push_mass {α δ : Type} [DecidableEq δ] (A : Finset α) (w : α → ℝ) (g : α → δ) :
    ∑ v ∈ A.image g, pushWt A w g v = ∑ r ∈ A, w r := by
  simpa only [ws,mul_one] using push_sum A w g (fun _ => 1)

lemma vertex_bound {V : Finset Triple} {mass : Triple → ℝ} {n : ℕ} {c : ℝ}
    (h : ∀ i : ZMod 3, ws V mass (fun v => ind (v i = n)) ≤ c) :
    vertex V mass n ≤ c := by
  unfold vertex
  rw [sum_comm]
  calc
    _ ≤ ∑ _i : ZMod 3, c / 3 := by
      apply sum_le_sum
      intro i _
      have hh := div_le_div_of_nonneg_right (h i) (by norm_num : (0:ℝ) ≤ 3)
      rw [ws,sum_div] at hh
      refine le_trans ?_ hh
      exact sum_le_sum fun v _ => by by_cases he : v i = n <;> simp [he,ind]
    _ = _ := by simp [ZMod.card]; ring

def theta (m : ℕ) := β m / (2 * Hcap * Bstar m)

lemma Hpos : 0 < Hcap := by unfold Hcap D; norm_num

lemma theta_le (hm : 0 < m) : theta m ≤ 1 := by
  have hb := β_pos hm
  have hβ : β m ≤ 1 := by
    rw [β,div_le_one (by positivity)]
    linarith [show (1:ℝ) ≤ m by exact_mod_cast hm]
  have hk : 1 ≤ K m := by
    apply one_le_pow₀
    rw [G,le_div_iff₀ hb]
    linarith
  have hc : 1 ≤ C m := by
    have hr := sub_pos.mpr constants.2.2.1
    exact le_trans (by linarith : 1 ≤ 12 * K m)
      (le_mul_of_one_le_right (by linarith) (le_add_of_nonneg_right (by positivity)))
  have hB : 1 ≤ Bstar m := by
    rw [Bstar,le_div_iff₀ hb]
    linarith
  have hH : 1 ≤ 2 * Hcap := by norm_num [Hcap,D]
  exact (div_le_one (by have := Hpos; have := Bpos hm; positivity)).mpr
    (hβ.trans (one_le_mul_of_one_le_of_one_le hH hB))

theorem local_lemma : SecondMoment → LocalLemma := by
  intro hs m hm
  have hb := β_pos hm
  have hc := Bpos hm
  have hh := Hpos
  refine ⟨theta m,by unfold theta; positivity,theta_le hm,?_⟩
  intro Y
  obtain ⟨J,hg⟩ := choose_scale hm Y
  have hj := hg.1
  have hl : (0:ℝ) < L J := by exact_mod_cast L_pos hj
  let c := (L J : ℝ) / (Hcap * Bstar m)
  have hcp : 0 < c := by unfold c; positivity
  let mass := fun r => c * tri m J r
  refine ⟨block J,(kept m J).image out,pushWt (kept m J) mass out,?_,?_,?_,?_⟩
  · intro p hp
    refine ⟨block_prime J p hp,hg.2.1.trans ?_⟩
    rcases mem_union.mp hp with h|h
    · exact (mem_band.mp h).2.1
    · exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide)
        ((T_le_scale J 0).trans (scale_le_L J 0))) (mem_band.mp h).2.1
  · intro v hv
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hv
    exact ⟨out_balanced hr,sum_nonneg fun _ _ => mul_nonneg hcp.le (tri_nn m hj _)⟩
  · rw [push_mass]
    unfold mass
    rw [← mul_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (kept_mass hs hm hg) hcp.le)
    exact le_of_eq (by unfold c theta; field_simp)
  · intro A hA
    apply vertex_bound
    intro i
    rw [push_sum]
    calc
      _ = c * ws (kept m J) (tri m J) (fun r => ind (out r i = d A)) := by
        simp only [mass,ws,mul_sum,mul_assoc]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (kept_cap hm hj hA i) hcp.le).trans
        (le_of_eq (by unfold c; field_simp))

/- Section 7. Amplify the local mass by residual products, then form the cube. -/

variable {A B : Sub} {Y h : ℕ}

def Above (Y : ℕ) (A : Sub) := ∀ p ∈ A, Nat.Prime p ∧ Y < p

lemma Above.pr (ha : Above Y A) : ∀ p ∈ A, Nat.Prime p := fun p hp => (ha p hp).1

lemma Above.extend (ha : Above Y A) (hb : Above (max Y (A.sup id)) B) :
    Above Y (A ∪ B) ∧ Disjoint A B := by
  constructor
  · intro p hp
    rcases mem_union.mp hp with hp|hp
    · exact ha p hp
    · exact ⟨hb.pr p hp,lt_of_le_of_lt (le_max_left ..) (hb p hp).2⟩
  · exact disjoint_left.mpr fun p hp hq => (hb p hq).2.not_ge
      (le_trans (le_sup (f := id) hp) (le_max_right ..))

lemma Above.rep (ha : Above Y A) {n : ℕ} (hn : n ∣ d A) :
    n.primeFactors ∈ A.powerset ∧ d n.primeFactors = n := by
  have hs : Squarefree (d A) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun _ hp _ hq hpq => ?_)
      fun _ hp => (ha.pr _ hp).squarefree
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (ha.pr _ hp) (ha.pr _ hq)).mpr hpq)
  refine ⟨mem_powerset.mpr ?_,Nat.prod_primeFactors_of_squarefree (hs.squarefree_of_dvd hn)⟩
  simpa only [d,Nat.primeFactors_prod ha.pr] using Nat.primeFactors_mono hn hs.ne_zero

def integrateD (A : Sub) (f : ℕ → ℝ) := ws A.powerset (ν 1 A) fun S => f (d S)

lemma integrateD_one (A : Sub) : integrateD A (fun _ => 1) = 1 :=
  ws_const (ν_sum zero_le_one A) _

lemma integrateD_mul (hab : Disjoint A B) (f : ℕ → ℝ) :
    integrateD (A ∪ B) f = integrateD A (fun a => integrateD B fun b => f (a*b)) := by
  unfold integrateD
  rw [← ws_prod (g := fun z : Sub × Sub => f (d z.1 * d z.2))]
  symm
  apply sum_bij (fun z _ => z.1 ∪ z.2)
  · intro z hz
    obtain ⟨hs,ht⟩ := mem_product.mp hz
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp hs) (mem_powerset.mp ht))
  · rintro ⟨s,t⟩ hst ⟨u,v⟩ huv he
    simp only [mem_product,mem_powerset] at hst huv
    change s ∪ t = u ∪ v at he
    have hd := disjoint_left.mp hab
    have hu (p : ℕ) : p ∈ s ∨ p ∈ t ↔ p ∈ u ∨ p ∈ v := by rw [← mem_union,he,mem_union]
    apply Prod.ext <;> ext p <;> simp only <;> specialize hu p <;> grind
  · intro s hs
    refine ⟨(s ∩ A,s ∩ B),mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩,?_⟩
    change s ∩ A ∪ s ∩ B = s
    rw [← inter_union_distrib_left,inter_eq_left.mpr (mem_powerset.mp hs)]
  · rintro ⟨s,t⟩ hst
    obtain ⟨hs,ht⟩ := mem_product.mp hst
    have hd := Disjoint.mono (mem_powerset.mp hs) (mem_powerset.mp ht) hab
    simp only [ν,raw,Zb,d,prod_union hd,prod_union hab,div_mul_div_comm]

/- Test functions let us carry the averaged vertex bound through both products. -/
def uni {X : Type} [Fintype X] (g : X → ℝ) :=
  ws univ (fun _ : X => 1 / (Fintype.card X : ℝ)) g

lemma uni_one (X : Type) [Fintype X] [Nonempty X] : uni (fun _ : X => 1) = 1 := by
  apply ws_const
  simp [nsmul_eq_mul,Fintype.card_ne_zero]

variable {X : Type} [Fintype X]

def test (C : Finset (X → ℕ)) (w : (X → ℕ) → ℝ) (f : ℕ → ℝ) :=
  ws C w fun c => uni fun x => f (c x)

lemma test_one [Nonempty X] (C : Finset (X → ℕ)) (w : (X → ℕ) → ℝ) :
    test C w (fun _ => 1) = ∑ c ∈ C, w c := by simp only [test,uni_one,ws,mul_one]

lemma test_nn {C : Finset (X → ℕ)} {w : (X → ℕ) → ℝ} {f : ℕ → ℝ}
    (hw : ∀ c ∈ C, 0 ≤ w c) (hf : ∀ n, 0 ≤ f n) : 0 ≤ test C w f :=
  sum_nonneg fun c hc => mul_nonneg (hw c hc)
    (sum_nonneg fun x _ => mul_nonneg (by positivity) (hf _))

lemma test_at (C : Finset (X → ℕ)) (w : (X → ℕ) → ℝ) (n : ℕ) :
    test C w (fun k => ind (k = n)) =
      ∑ c ∈ C, ∑ x : X, if c x = n then w c / (Fintype.card X : ℝ) else 0 := by
  unfold test uni ws
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by by_cases he : c x = n <;> simp [he,ind,div_eq_mul_inv]

lemma sum_at (ha : Above Y A) {n : ℕ} (hn : n ∣ d A) (g : Sub → ℝ) :
    (∑ S ∈ A.powerset, g S * ind (n = d S)) = g n.primeFactors := by
  obtain ⟨hs,he⟩ := ha.rep hn
  rw [sum_eq_single_of_mem _ hs,ind_yes he.symm,mul_one]
  intro t ht hne
  rw [ind_no,mul_zero]
  rintro rfl
  exact hne (Nat.primeFactors_prod (fun _ hp => ha.pr _ (mem_powerset.mp ht hp))).symm

lemma local_test (ha : Above Y A) {V : Finset Triple} {w : Triple → ℝ}
    (hv : ∀ v ∈ V, Balanced m A v ∧ 0 ≤ w v) (f : ℕ → ℝ) :
    test V w f = ws A.powerset (fun S => vertex V w (d S)) (fun S => f (d S)) := by
  have he (n : ℕ) : vertex V w n = test V w (fun k => ind (k = n)) := by
    rw [test_at]
    simp [vertex,ZMod.card]
  simp only [he,test,uni,ws,sum_mul]
  rw [sum_comm (s := A.powerset)]
  refine sum_congr rfl fun v hv' => ?_
  simp only [mul_sum,sum_mul]
  rw [sum_comm (s := A.powerset)]
  refine sum_congr rfl fun i _ => ?_
  have hn := (hv v hv').1.2.1 i
  have hh := sum_at ha hn (fun S => w v * (1 / (Fintype.card (ZMod 3) : ℝ)) * f (d S))
  rw [(ha.rep hn).2] at hh
  refine Eq.trans ?_ (hh.symm.trans (sum_congr rfl fun S _ => ?_)) <;> ring

lemma residual (ha : Above Y A) {V : Finset Triple} {w : Triple → ℝ}
    (hv : ∀ v ∈ V, Balanced m A v ∧ 0 ≤ w v) (f : ℕ → ℝ) :
    test V w f + ws A.powerset (fun S => ν 1 A S - vertex V w (d S)) (fun S => f (d S)) =
      integrateD A f := by
  rw [local_test ha hv]
  simp only [integrateD,ws,sub_mul,sum_sub_distrib]
  ring

lemma Balanced.scale {v : Triple} (hv : Balanced m A v) (hab : Disjoint A B)
    {n : ℕ} (hn : n ∣ d B) (hp : 0 < n) :
    Balanced m (A ∪ B) (fun i => v i * n) := by
  obtain ⟨hi,hd,hr,he,hf⟩ := hv
  refine ⟨fun i j hij => hi (Nat.eq_of_mul_eq_mul_right hp hij),fun i => ?_,fun i j => ?_,?_⟩
  · rw [show d (A ∪ B) = d A * d B from prod_union hab]
    exact Nat.mul_dvd_mul (hd i) hn
  · rw [mul_pow,mul_pow,← mul_assoc]
    exact Nat.mul_le_mul_right _ (hr i j)
  · simp only [Nat.lcm_mul_right,he,hf,and_self]

def Dominated (A : Sub) (C : Finset (X → ℕ)) (w : (X → ℕ) → ℝ) :=
  ∀ f : ℕ → ℝ, (∀ n, 0 ≤ f n) → test C w f ≤ integrateD A f

def GroupCover (m Y : ℕ) (t : ℝ) :=
  ∃ (A : Sub) (V : Finset Triple) (w : Triple → ℝ), Above Y A ∧
    (∀ v ∈ V, Balanced m A v ∧ 0 ≤ w v) ∧
    1 - t ≤ ∑ v ∈ V, w v ∧ Dominated A V w

/- The first block contributes λ ⊗ ν, and the remaining blocks contribute
   (ν - λ) tensored with their cover. The uncovered mass therefore multiplies. -/
lemma group_step {θ t : ℝ} (ht : 0 ≤ t) (ha : Above Y A)
    {V : Finset Triple} {w : Triple → ℝ}
    (hv : ∀ v ∈ V, Balanced m A v ∧ 0 ≤ w v) (hw : θ ≤ ∑ v ∈ V, w v)
    (hc : ∀ S ∈ A.powerset, vertex V w (d S) ≤ ν 1 A S)
    (next : GroupCover m (max Y (A.sup id)) t) : GroupCover m Y (t * (1 - θ)) := by
  obtain ⟨B,U,u,hb,hu,hm,hdom⟩ := next
  obtain ⟨hp,hab⟩ := ha.extend hb
  let e := fun S => ν 1 A S - vertex V w (d S)
  have en : ∀ S ∈ A.powerset, 0 ≤ e S := fun S hs => sub_nonneg.mpr (hc S hs)
  let T := (V ×ˢ B.powerset).disjSum (A.powerset ×ˢ U)
  let r : (Triple × Sub) ⊕ (Sub × Triple) → ℝ :=
    Sum.elim (fun z => w z.1 * ν 1 B z.2) (fun z => e z.1 * u z.2)
  let g : (Triple × Sub) ⊕ (Sub × Triple) → Triple :=
    Sum.elim (fun z i => z.1 i * d z.2) (fun z i => d z.1 * z.2 i)
  have hg : ∀ z ∈ T, Balanced m (A ∪ B) (g z) ∧ 0 ≤ r z := by
    rintro (⟨v,S⟩|⟨S,v⟩) hz
    · obtain ⟨h1,h2⟩ := mem_product.mp (inl_mem_disjSum.mp hz)
      have hs := mem_powerset.mp h2
      exact ⟨(hv v h1).1.scale hab (d_sub hs) (d_pos fun _ h => hb.pr _ (hs h)),
        mul_nonneg (hv v h1).2 (ν_nonneg zero_le_one _ _)⟩
    · obtain ⟨h1,h2⟩ := mem_product.mp (inr_mem_disjSum.mp hz)
      have hs := mem_powerset.mp h1
      refine ⟨?_,mul_nonneg (en S h1) (hu v h2).2⟩
      change Balanced m (A ∪ B) (fun i => d S * v i)
      rw [union_comm]
      simpa only [mul_comm (d S)] using
        (hu v h2).1.scale hab.symm (d_sub hs) (d_pos fun _ h => ha.pr _ (hs h))
  refine ⟨A ∪ B,T.image g,pushWt T r g,hp,?_,?_,?_⟩
  · intro v h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact ⟨(hg z hz).1,sum_nonneg fun a h => (hg a (mem_filter.mp h).1).2⟩
  · have he := residual ha hv (fun _ => 1)
    rw [test_one,integrateD_one] at he
    change (∑ v ∈ V, w v) + ws A.powerset e (fun _ => 1) = 1 at he
    simp only [ws,mul_one] at he
    have hn := sum_nonneg en
    rw [push_mass]
    simp only [T,r,sum_disjSum,Sum.elim_inl,Sum.elim_inr,sum_product,← mul_sum,
      ν_sum zero_le_one,mul_one,← sum_mul]
    nlinarith only [he,mul_le_mul_of_nonneg_left hm hn,
      mul_le_mul_of_nonneg_left (show ∑ S ∈ A.powerset, e S ≤ 1 - θ by linarith) ht]
  · intro f hf
    let F := fun a => integrateD B fun b => f (a*b)
    rw [integrateD_mul hab,← residual ha hv F]
    unfold test
    rw [push_sum]
    simp only [T,r,g,ws,sum_disjSum,Sum.elim_inl,Sum.elim_inr,sum_product]
    apply add_le_add
    · apply le_of_eq
      refine sum_congr rfl fun v _ => ?_
      simp only [F,integrateD,uni,ws,mul_sum,mul_assoc]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun S _ => by ring
    · refine sum_le_sum fun S hs => ?_
      simp only [mul_assoc,← mul_sum]
      exact mul_le_mul_of_nonneg_left (hdom (fun b => f (d S*b)) (fun _ => hf _)) (en S hs)

lemma amplify (hl : LocalLemma) (hm : 0 < m) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∀ r Y : ℕ, GroupCover m Y ((1 - θ)^r) := by
  obtain ⟨θ,hθ,ht,hloc⟩ := hl m hm
  refine ⟨θ,hθ,ht,?_⟩
  intro r
  induction r with
  | zero =>
    intro Y
    refine ⟨∅,∅,fun _ => 0,by simp [Above],by simp,by simp,?_⟩
    intro f hf
    simp [test,ws,integrateD,ν,raw,Zb,d,hf]
  | succ r ih =>
    intro Y
    obtain ⟨A,V,w,ha,hv,hw,hc⟩ := hloc Y
    rw [pow_succ]
    exact group_step (pow_nonneg (sub_nonneg.mpr ht) _) ha hv hw hc (ih _)

lemma Balanced.line {v : Triple} (hv : Balanced m A v) (x y z : ZMod 3) (he : x+y=z+z) :
    (v x).lcm (v z) = (v z).lcm (v y) ∧ (v z).lcm (v y) = (v x).lcm (v y) := by
  have cases3 : ∀ a b c : ZMod 3, a+b=c+c →
      (a=b ∧ b=c) ∨ (a=0 ∧ b=1 ∧ c=2) ∨ (a=0 ∧ b=2 ∧ c=1) ∨
      (a=1 ∧ b=0 ∧ c=2) ∨ (a=1 ∧ b=2 ∧ c=0) ∨
      (a=2 ∧ b=0 ∧ c=1) ∨ (a=2 ∧ b=1 ∧ c=0) := by
    intro a b c h
    fin_cases a <;> fin_cases b <;> fin_cases c <;> first
      | exact absurd h (by decide)
      | exact Or.inl ⟨rfl,rfl⟩
      | exact Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl,rfl,rfl⟩))))))
  obtain ⟨h1,h2⟩ := hv.2.2.2
  rcases cases3 x y z he with ⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    simp only [Nat.lcm_comm (v 2) (v 0),Nat.lcm_comm (v 2) (v 1),
      Nat.lcm_comm (v 1) (v 0),h1,h2,and_self]

lemma lcm_tensor {a b c e : ℕ} (hp : (d A).Coprime (d B))
    (ha : a ∣ d A) (hb : b ∣ d A) (hc : c ∣ d B) (he : e ∣ d B) :
    (a*c).lcm (b*e) = a.lcm b * c.lcm e := by
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd (Nat.mul_dvd_mul (Nat.dvd_lcm_left ..) (Nat.dvd_lcm_left ..))
      (Nat.mul_dvd_mul (Nat.dvd_lcm_right ..) (Nat.dvd_lcm_right ..))
  · apply (hp.of_dvd (Nat.lcm_dvd ha hb) (Nat.lcm_dvd hc he)).mul_dvd_of_dvd_of_dvd
    · exact Nat.lcm_dvd ((dvd_mul_right ..).trans (Nat.dvd_lcm_left ..))
        ((dvd_mul_right ..).trans (Nat.dvd_lcm_right ..))
    · exact Nat.lcm_dvd ((dvd_mul_left ..).trans (Nat.dvd_lcm_left ..))
        ((dvd_mul_left ..).trans (Nat.dvd_lcm_right ..))

abbrev Word3 (h : ℕ) := Fin h → ZMod 3
abbrev Cube (h : ℕ) := Word3 h → ℕ

def Valid (m : ℕ) (A : Sub) (c : Cube h) :=
  Function.Injective c ∧ (∀ x, c x ∣ d A) ∧ (∀ x y, c x ^ m ≤ 2 ^ h * c y ^ m) ∧
    ∀ x y z, x+y=z+z → (c x).lcm (c z) = (c z).lcm (c y) ∧
      (c z).lcm (c y) = (c x).lcm (c y)

def attach3 (v : Triple) (c : Cube h) : Cube (h+1) := fun x => v (x 0) * c (Fin.tail x)

lemma valid_attach {v : Triple} {c : Cube h}
    (hp : Above Y (A ∪ B)) (hab : Disjoint A B)
    (hv : Balanced m A v) (hc : Valid m B c) : Valid m (A ∪ B) (attach3 v c) := by
  have co : (d A).Coprime (d B) := by
    apply Nat.Coprime.prod_left
    intro p h1
    apply Nat.Coprime.prod_right
    intro q h2
    exact (Nat.coprime_primes (hp.pr p (mem_union_left _ h1))
      (hp.pr q (mem_union_right _ h2))).mpr (fun he => disjoint_left.mp hab h1 (he.symm ▸ h2))
  obtain ⟨hi,hd,hr,hl⟩ := hc
  have vd := hv.2.1
  unfold Valid attach3
  refine ⟨?_,fun x => ?_,fun x y => ?_,fun x y z he => ?_⟩
  · intro x y he
    have dv (x y : Word3 (h+1)) (he : v (x 0) * c (Fin.tail x) = v (y 0) * c (Fin.tail y)) :
        v (x 0) ∣ v (y 0) :=
      (co.of_dvd (vd _) (hd (Fin.tail y))).dvd_of_dvd_mul_right
        (he ▸ dvd_mul_right (v (x 0)) (c (Fin.tail x)))
    have eq := Nat.dvd_antisymm (dv x y he) (dv y x he.symm)
    change v (x 0) * c (Fin.tail x) = v (y 0) * c (Fin.tail y) at he
    rw [eq] at he
    have vp := Nat.pos_of_dvd_of_pos (vd (y 0)) (d_pos fun p h => hp.pr p (mem_union_left _ h))
    have et := hi (Nat.eq_of_mul_eq_mul_left vp he)
    funext i
    exact Fin.cases (hv.1 eq) (fun j => congrFun et j) i
  · rw [show d (A ∪ B) = d A * d B from prod_union hab]
    exact Nat.mul_dvd_mul (vd _) (hd _)
  · rw [mul_pow,mul_pow,pow_succ']
    exact (Nat.mul_le_mul (hv.2.2.1 (x 0) (y 0)) (hr (Fin.tail x) (Fin.tail y))).trans_eq
      (by ring)
  · have hv' := hv.line (x 0) (y 0) (z 0) (congrFun he 0)
    have hc' := hl (Fin.tail x) (Fin.tail y) (Fin.tail z) (congrArg Fin.tail he)
    simp only [lcm_tensor co (vd _) (vd _) (hd _) (hd _),hv'.1,hv'.2,hc'.1,hc'.2,and_self]

lemma uni_attach (v : Triple) (c : Cube h) (f : ℕ → ℝ) :
    uni (fun x => f (attach3 v c x)) =
      uni (fun i => uni (fun x => f (v i * c x))) := by
  let e : ZMod 3 × Word3 h ≃ Word3 (h+1) := Fin.consEquiv (fun _ => ZMod 3)
  unfold uni ws
  rw [← e.sum_comp, Fintype.sum_prod_type,← Fintype.card_congr e,Fintype.card_prod]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have he : Fin.tail (e (i,x)) = x := congrArg Prod.snd (e.symm_apply_apply (i,x))
  have hi : e (i,x) 0 = i := congrArg Prod.fst (e.symm_apply_apply (i,x))
  simp only [attach3,he,hi,Nat.cast_mul]
  ring

lemma tensor_test {D : Type} [Fintype D] [DecidableEq (D → ℕ)]
    (V : Finset Triple) (w : Triple → ℝ) (C : Finset (X → ℕ))
    (u : (X → ℕ) → ℝ) (f : ℕ → ℝ) (combine : Triple → (X → ℕ) → D → ℕ)
    (hs : ∀ v c, uni (fun x => f (combine v c x)) =
      uni (fun i => uni (fun x => f (v i * c x)))) :
    let T := V ×ˢ C
    let r := fun z : Triple × (X → ℕ) => w z.1 * u z.2
    let g := fun z : Triple × (X → ℕ) => combine z.1 z.2
    test (T.image g) (pushWt T r g) f =
      test V w (fun a => test C u (fun b => f (a*b))) := by
  dsimp only
  unfold test
  rw [push_sum,ws_prod]
  refine sum_congr rfl fun v _ => congrArg (fun x => w v * x) ?_
  simp only [hs]
  exact ws_comm (A := C) (B := univ) (r := u) (s := fun _ : ZMod 3 => 1 / (Fintype.card (ZMod 3) : ℝ))
    (fun c i => uni fun x => f (v i * c x))

lemma tensor {t : ℝ} (ht : t ≤ 1) (hg : ∀ Y, GroupCover m Y t) (h Y : ℕ) :
    ∃ (A : Sub) (C : Finset (Cube h)) (u : Cube h → ℝ), Above Y A ∧
      (∀ c ∈ C, Valid m A c ∧ 0 ≤ u c) ∧
      (1-t)^h ≤ ∑ c ∈ C, u c ∧ Dominated A C u := by
  induction h generalizing Y with
  | zero =>
    refine ⟨∅,{fun _ => 1},fun _ => 1,by simp [Above],?_,by simp,?_⟩
    · intro c hc
      obtain rfl := mem_singleton.mp hc
      exact ⟨⟨fun _ _ _ => Subsingleton.elim ..,by simp,by simp,by simp⟩,zero_le_one⟩
    · intro f _
      have huni : uni (fun _ : Word3 0 => f 1) = f 1 := by
        apply ws_const
        simp
      unfold test
      simp only [ws,sum_singleton,one_mul,huni]
      simp [integrateD,ws,d,ν,raw,Zb]
  | succ h ih =>
    obtain ⟨A,V,w,ha,hv,hw,h1⟩ := hg Y
    obtain ⟨B,C,u,hb,hc,hu,h2⟩ := ih (max Y (A.sup id))
    obtain ⟨hp,hab⟩ := ha.extend hb
    let T := V ×ˢ C
    let r := fun z : Triple × Cube h => w z.1 * u z.2
    let g := fun z : Triple × Cube h => attach3 z.1 z.2
    refine ⟨A ∪ B,T.image g,pushWt T r g,hp,?_,?_,?_⟩
    · intro b hmem
      obtain ⟨⟨v,c⟩,hz,rfl⟩ := mem_image.mp hmem
      obtain ⟨hv',hc'⟩ := mem_product.mp hz
      refine ⟨valid_attach hp hab (hv v hv').1 (hc c hc').1,?_⟩
      apply sum_nonneg
      intro z hz
      obtain ⟨h3,h4⟩ := mem_product.mp (mem_filter.mp hz).1
      exact mul_nonneg (hv _ h3).2 (hc _ h4).2
    · rw [push_mass,pow_succ']
      simp only [T,r,sum_product,← mul_sum,← sum_mul]
      exact mul_le_mul hw hu (pow_nonneg (sub_nonneg.mpr ht) _) (sum_nonneg fun _ h => (hv _ h).2)
    · intro f hf
      rw [tensor_test V w C u f attach3 (fun v c => uni_attach v c f),integrateD_mul hab]
      apply le_trans (h1 _ fun a => test_nn (fun _ h => (hc _ h).2) (fun b => hf (a*b)))
      exact ws_le (fun _ _ => ν_nonneg zero_le_one _ _) fun S _ =>
        h2 (fun b => f (d S*b)) (fun _ => hf _)

/- The totient correction for the normalized divisor distribution. -/
lemma correction (ha : Above Y A) (n : ℕ) (hn : n ∣ d A) :
    (((Icc 1 (d A)).filter (fun r => r.Coprime (d A))).card : ℝ) / ((n : ℝ) * d A) =
      (∏ p ∈ A, (1 - 1 / (p : ℝ)^2)) * ν 1 A n.primeFactors := by
  have hcard (Q : ℕ) : ((Icc 1 Q).filter (fun r => r.Coprime Q)).card = Q.totient := by
    rw [← Nat.filter_coprime_Ico_eq_totient Q 1]
    congr 1
    ext r
    simp only [mem_filter,mem_Ico,mem_Icc]
    rw [Nat.coprime_comm]
    omega
  have hp : 0 < (d A : ℝ) := by exact_mod_cast d_pos ha.pr
  have hz := Zb_pos (by norm_num : (0:ℝ) ≤ 1) A
  have he := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors (d A))
  change ((↑(d A).totient : ℚ) : ℝ) = _ at he
  push_cast at he
  rw [show (d A).primeFactors = A from Nat.primeFactors_prod ha.pr] at he
  have hprod : (∏ p ∈ A, (1 - 1 / (p : ℝ)^2)) =
      (∏ p ∈ A, (1 - (p : ℝ)⁻¹)) * Zb 1 A := by
    rw [Zb,← prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    simp only [one_mul,one_div,← inv_pow]
    ring
  rw [hcard,he,hprod,ν,raw_one,(ha.rep hn).2]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_dvd_of_pos hn (d_pos ha.pr)
  field_simp

lemma total_test [Nonempty X] {C : Finset (X → ℕ)} {w : (X → ℕ) → ℝ}
    {Q : ℕ} (hq : 0 < Q) (hd : ∀ c ∈ C, ∀ x, c x ∣ Q) :
    ∑ n ∈ Q.divisors, test C w (fun k => ind (k = n)) = ∑ c ∈ C, w c := by
  rw [← test_one]
  unfold test uni
  rw [← ws_sum]
  refine sum_congr rfl fun c hc => ?_
  dsimp only
  rw [← ws_sum]
  refine congrArg (fun z => w c * z) (sum_congr rfl fun x _ => ?_)
  have hx := Nat.mem_divisors.mpr ⟨hd c hc x,hq.ne'⟩
  dsimp only
  rw [sum_eq_single_of_mem _ hx,ind_yes rfl]
  exact fun n _ h => ind_no (Ne.symm h)

lemma reduced_overlap [Nonempty X] {C : Finset (X → ℕ)} {w : (X → ℕ) → ℝ}
    {γ : ℝ} (hγ : 0 < γ) (hg : γ ≤ 1) (hy : 0 < Y) (hy' : 1 / (Y : ℝ) ≤ γ)
    (ha : Above Y A) (hd : ∀ c ∈ C, ∀ x, c x ∣ d A) (hw : ∀ c ∈ C, 0 ≤ w c)
    (hdom : Dominated A C w) :
    (1 - γ) * (∑ c ∈ C, w c) ≤ ∑ n ∈ (d A).divisors, min
      (((Icc 1 (d A)).filter (fun r => r.Coprime (d A))).card / ((n : ℝ) * d A))
      (∑ c ∈ C, ∑ x : X, if c x = n then w c / (Fintype.card X : ℝ) else 0) := by
  have hprod : 1 - γ ≤ ∏ p ∈ A, (1 - 1 / (p : ℝ)^2) := by
    refine (sub_le_sub_left ((square_tail hy (fun p hp => (ha p hp).2)).trans hy') 1).trans
      (complement_prod _ ?_)
    intro p hp
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (ha.pr p hp).one_le
    exact ⟨by positivity,one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hp' (n := 2)) |>.trans
      (by norm_num)⟩
  rw [← total_test (w := w) (d_pos ha.pr) hd,mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hn' := Nat.dvd_of_mem_divisors hn
  rw [correction ha n hn',← test_at]
  have ht : test C w (fun k => ind (k = n)) ≤ ν 1 A n.primeFactors := by
    refine (hdom _ (fun k => ind_nn (k = n))).trans_eq ?_
    unfold integrateD ws
    simpa only [eq_comm] using sum_at ha hn' (ν 1 A)
  have hn0 := test_nn hw (fun k => ind_nn (k = n))
  exact le_min ((mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hg)).trans
    (mul_le_mul_of_nonneg_right hprod (ν_nonneg zero_le_one _ _)))
    (mul_le_of_le_one_left hn0 (by linarith))

theorem cover : LocalLemma → OMA.R_Erdos536_erdos_536_R1.H1 := by
  intro hl h η hη
  let γ := min (η/2) (1/2)
  have hγ : 0 < γ := lt_min (by positivity) (by norm_num)
  have hg : γ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt hγ
  obtain ⟨θ,hθ,ht,groups⟩ := amplify hl (Nat.succ_pos h)
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr ht)
    (show 1 - θ < 1 by linarith)).const_mul (h : ℝ)
  rw [mul_zero] at hlim
  obtain ⟨r,hr⟩ := (hlim.eventually (gt_mem_nhds hγ)).exists
  let t := (1 - θ)^r
  have ht' : t ≤ 1 := pow_le_one₀ (sub_nonneg.mpr ht) (by linarith)
  have hmass : 1 - γ ≤ (1 - t)^h := by
    change (h : ℝ) * t < γ at hr
    rw [sub_eq_add_neg (1 : ℝ) t]
    exact le_trans (by linarith) (one_add_mul_le_pow (by linarith : -2 ≤ -t) h)
  obtain ⟨A,C,w,ha,hc,hw,hdom⟩ := tensor ht' (groups r) h (N+1)
  refine ⟨d A,C,w,d_pos ha.pr,?_,fun c h => (hc c h).2,?_,?_⟩
  · intro c hmem
    obtain ⟨hi,hd,hp,he⟩ := (hc c hmem).1
    have hbound (x y : Word3 h) : c x ≤ 2 * c y := by
      apply (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero h)).mp
      rw [mul_pow]
      exact (hp x y).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
        (Nat.le_succ h)))
    exact ⟨hi,hd,fun x => ⟨hbound x 0,hbound 0 x⟩,he⟩
  · simpa only [test_one,integrateD_one] using hdom (fun _ => 1) (fun _ => zero_le_one)
  · have hsmall : γ ≤ η/2 := min_le_left _ _
    have hy : 1 / ((N+1 : ℕ) : ℝ) ≤ γ := by simpa using hN.le
    exact le_trans (show 1 - η ≤ (1 - γ) * (1 - γ) by nlinarith [sq_nonneg γ])
      ((mul_le_mul_of_nonneg_left (hmass.trans hw) (sub_nonneg.mpr hg)).trans
        (reduced_overlap hγ hg (Nat.succ_pos N) hy ha (fun c h => (hc c h).1.2.1)
          (fun c h => (hc c h).2) hdom))

end E536

theorem OMA.solution : type_of% @Erdos536.erdos_536 :=
  OMA.R_Erdos536_erdos_536_R1.main (E536.cover (E536.local_lemma E536.second_moment))
    OMA.R_Erdos536_erdos_536_R1.roth_bound
