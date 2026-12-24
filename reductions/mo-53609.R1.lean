import OMAStatements.S_mo_53609

/-!
This reduction uses two disjoint certificates. The positive certificate is a finite
test over bounded integer linear forms and real quantifier elimination. The
negative certificate is an orthogonal flag of scales, with every annihilating
integer form taking an integral value at its finite offset. Empty flags include
ordinary lattice points in the closure.

H1 is the real-algebraic finite test.
H2 is the semidecision of the flag test by real algebraic witnesses.
H3 is the semialgebraic curve and torus equidistribution implication.
H4 is the subsequence extraction of a flag in finite dimension.

Source: https://mathoverflow.net/questions/53609
Credit: @treybeathard-jpg
-/

namespace OMA.R_mo_53609_R1

open OMA.S_mo_53609 Filter
open scoped BigOperators Topology

private theorem separation_from_bounded_readings (input : SystemCode) (B : ℕ)
    (hB : 0 < B)
    (h : ∀ x : Fin input.1 → ℝ,
      (∀ polynomial ∈ input.2, evaluate polynomial x = 0) →
      ∃ l : Fin input.1 → ℤ,
        (∀ i, |(l i : ℝ)| ≤ (B : ℝ)) ∧
        |∑ i, (l i : ℝ) * x i| ≤ (B : ℝ) ∧
        ∀ z : ℤ, 1 / (B : ℝ) ≤ |(∑ i, (l i : ℝ) * x i) - (z : ℝ)|) :
    SeparatedFromLattice input := by
  have hBreal : 0 < (B : ℝ) := by exact_mod_cast hB
  have hsize : 0 < ((input.1 : ℝ) + 1) * (B : ℝ) ^ 2 := by positivity
  refine ⟨1 / (((input.1 : ℝ) + 1) * (B : ℝ) ^ 2), div_pos zero_lt_one hsize, ?_⟩
  intro x hx z
  obtain ⟨l, hl, _, hgap⟩ := h x hx
  let d : ℝ := Real.sqrt (∑ i, (x i - (z i : ℝ)) ^ 2)
  have hdsq : d ^ 2 = ∑ i, (x i - (z i : ℝ)) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hcoord (i : Fin input.1) : |x i - (z i : ℝ)| ≤ d := by
    apply (sq_le_sq₀ (abs_nonneg _) hd).mp
    rw [sq_abs, hdsq]
    exact Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg (x j - (z j : ℝ)))
      (Finset.mem_univ i)
  have hgap' : 1 / (B : ℝ) ≤ |∑ i, (l i : ℝ) * (x i - (z i : ℝ))| := by
    convert hgap (∑ i, l i * z i) using 1
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hle : 1 / (B : ℝ) ≤ (input.1 : ℝ) * ((B : ℝ) * d) := by
    calc
      _ ≤ _ := hgap'
      _ ≤ ∑ i, |(l i : ℝ) * (x i - (z i : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin input.1, (B : ℝ) * d := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul]
        exact mul_le_mul (hl i) (hcoord i) (abs_nonneg _) hBreal.le
      _ = _ := by simp
  rw [← hdsq]
  apply (sq_le_sq₀ (div_pos zero_lt_one hsize).le hd).mpr
  apply (div_le_iff₀ hsize).mpr
  have hle' := (div_le_iff₀ hBreal).mp hle
  have hnonneg : 0 ≤ d * (B : ℝ) ^ 2 := by positivity
  nlinarith

private theorem integral_limit_of_small_errors
    {u bound : ℕ → ℝ} {a : ℝ}
    (hu : Tendsto u atTop (𝓝 a)) (hb : Tendsto bound atTop atTop)
    (h : ∀ᶠ j in atTop, ∃ z : ℤ, |u j - (z : ℝ)| < 1 / bound j) :
    ∃ z : ℤ, a = (z : ℝ) := by
  have ha : a ∈ closure (Set.range fun z : ℤ => (z : ℝ)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hev : ∀ᶠ j in atTop, dist (u j) a < ε / 2 :=
      Metric.tendsto_nhds.1 hu _ (half_pos hε)
    have hbig : ∀ᶠ j in atTop, max 0 (2 / ε) < bound j :=
      hb.eventually (eventually_gt_atTop _)
    have hw : ∀ᶠ j in atTop,
        (∃ z : ℤ, |u j - (z : ℝ)| < 1 / bound j) ∧
        dist (u j) a < ε / 2 ∧ max 0 (2 / ε) < bound j :=
      h.and (hev.and hbig)
    obtain ⟨j, hj⟩ := hw.exists
    obtain ⟨⟨z, hz⟩, hd, hlarge⟩ := hj
    refine ⟨(z : ℝ), ⟨z, rfl⟩, ?_⟩
    have hbpos : 0 < bound j := (le_max_left _ _).trans_lt hlarge
    have hbgt : 2 / ε < bound j := (le_max_right _ _).trans_lt hlarge
    have hinv : 1 / bound j < ε / 2 := by
      apply (div_lt_iff₀ hbpos).2
      have hp := (div_lt_iff₀ hε).1 hbgt
      nlinarith
    have hd' : dist (u j) (z : ℝ) < ε / 2 := by
      rw [Real.dist_eq]
      exact hz.trans hinv
    calc
      dist a (z : ℝ) ≤ dist a (u j) + dist (u j) (z : ℝ) := dist_triangle _ _ _
      _ < ε := by rw [dist_comm a (u j)]; linarith
  rw [Int.isClosedEmbedding_coe_real.isClosed_range.closure_eq] at ha
  obtain ⟨z, hz⟩ := ha
  exact ⟨z, hz.symm⟩

private theorem enumerable_exists_bound {P : SystemCode × ℕ → Prop}
    (h : ComputablePred P) : REPred fun input => ∃ B, P (input, B) := by
  classical
  have hp : Partrec (fun input : SystemCode =>
      Nat.rfind fun B => Part.some (decide (P (input, B)))) :=
    Partrec.rfind h.decide.partrec
  apply hp.dom_re.of_eq
  intro input
  exact (Nat.rfind_dom (p := fun B => Part.some (decide (P (input, B))))).trans (by
    constructor
    · rintro ⟨B, hB, _⟩
      exact ⟨B, of_decide_eq_true (Part.mem_some_iff.mp hB).symm⟩
    · rintro ⟨B, hB⟩
      exact ⟨B, Part.mem_some_iff.mpr (decide_eq_true hB).symm, fun _ => Part.some_dom _⟩)

/-- A finite test by quantifier elimination. Invalid inputs are accepted by convention.
For a fixed bound, the coefficient box is finite. The bound on the reading lets
one test the gap against a finite interval of integers. -/
def H1 : Prop :=
  ComputablePred fun p : SystemCode × ℕ =>
    ¬ ValidSystem p.1 ∨
      (0 < p.2 ∧ ∀ x : Fin p.1.1 → ℝ,
        (∀ polynomial ∈ p.1.2, evaluate polynomial x = 0) →
        ∃ l : Fin p.1.1 → ℤ,
          (∀ i, |(l i : ℝ)| ≤ (p.2 : ℝ)) ∧
          |∑ i, (l i : ℝ) * x i| ≤ (p.2 : ℝ) ∧
          ∀ z : ℤ, 1 / (p.2 : ℝ) ≤ |(∑ i, (l i : ℝ) * x i) - (z : ℝ)|)

/-- Existence of an integral flag is semidecidable. Real algebraic flags can be
enumerated and tested. Specialization in an analytic algebraic coordinate chart
preserves the original flag's rational linear relations. -/
def H2 : Prop :=
  REPred fun input : SystemCode =>
    ValidSystem input ∧
      ∃ (k : ℕ) (v : Fin k → Fin input.1 → ℝ) (c : Fin input.1 → ℝ),
        k ≤ input.1 ∧
        (∀ i j, (∑ l, v i l * v j l) = if i = j then 1 else 0) ∧
        (∀ i, ∑ l, v i l * c l = 0) ∧
        (∀ T : ℝ, 1 < T →
          ∃ (x : Fin input.1 → ℝ) (t : Fin k → ℝ),
            (∀ polynomial ∈ input.2, evaluate polynomial x = 0) ∧
            (∑ l, (x l - c l - ∑ i, t i * v i l) ^ 2) < (1 / T) ^ 2 ∧
            (∀ i, T < t i) ∧
            ∀ i j, i.val + 1 = j.val → T * t j < t i) ∧
        ∀ l : Fin input.1 → ℤ, (∀ i, ∑ j, (l j : ℝ) * v i j = 0) →
          ∃ z : ℤ, ∑ j, (l j : ℝ) * c j = (z : ℝ)

/-- Realizable integral flags approach the lattice. Semialgebraic choice
realizes the flag by an arc. Along the arc, the integer characters that do not
annihilate the directions have vanishing averages. -/
def H3 : Prop :=
  ∀ (input : SystemCode) (k : ℕ)
    (v : Fin k → Fin input.1 → ℝ) (c : Fin input.1 → ℝ),
    ValidSystem input → k ≤ input.1 →
    (∀ i j, (∑ l, v i l * v j l) = if i = j then 1 else 0) →
    (∀ i, ∑ l, v i l * c l = 0) →
    (∀ T : ℝ, 1 < T →
      ∃ (x : Fin input.1 → ℝ) (t : Fin k → ℝ),
        (∀ polynomial ∈ input.2, evaluate polynomial x = 0) ∧
        (∑ l, (x l - c l - ∑ i, t i * v i l) ^ 2) < (1 / T) ^ 2 ∧
        (∀ i, T < t i) ∧
        ∀ i j, i.val + 1 = j.val → T * t j < t i) →
    (∀ l : Fin input.1 → ℤ, (∀ i, ∑ j, (l j : ℝ) * v i j = 0) →
      ∃ z : ℤ, ∑ j, (l j : ℝ) * c j = (z : ℝ)) →
    ¬ SeparatedFromLattice input

/-- Every sequence of solutions admits a subsequence with an orthogonal flag.
Extract the successive dominant directions and subtract them, until the
orthogonal residual converges. Integer forms annihilating the directions
converge to their readings at the final offset. -/
def H4 : Prop :=
  ∀ (input : SystemCode) (x : ℕ → Fin input.1 → ℝ),
    (∀ j polynomial, polynomial ∈ input.2 → evaluate polynomial (x j) = 0) →
    ∃ (k : ℕ) (v : Fin k → Fin input.1 → ℝ) (c : Fin input.1 → ℝ),
      k ≤ input.1 ∧
      (∀ i j, (∑ l, v i l * v j l) = if i = j then 1 else 0) ∧
      (∀ i, ∑ l, v i l * c l = 0) ∧
      (∀ T : ℝ, 1 < T →
        ∃ (y : Fin input.1 → ℝ) (t : Fin k → ℝ),
          (∀ polynomial ∈ input.2, evaluate polynomial y = 0) ∧
          (∑ l, (y l - c l - ∑ i, t i * v i l) ^ 2) < (1 / T) ^ 2 ∧
          (∀ i, T < t i) ∧
          ∀ i j, i.val + 1 = j.val → T * t j < t i) ∧
      ∃ u : ℕ → ℕ, StrictMono u ∧
        ∀ l : Fin input.1 → ℤ, (∀ i, ∑ j, (l j : ℝ) * v i j = 0) →
          Tendsto (fun r => ∑ j, (l j : ℝ) * x (u r) j) atTop
            (𝓝 (∑ j, (l j : ℝ) * c j))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_53609.main := by
  intro h₁ h₂ h₃ h₄
  classical
  let positive : SystemCode × ℕ → Prop := fun p =>
    ¬ ValidSystem p.1 ∨
      (0 < p.2 ∧ ∀ x : Fin p.1.1 → ℝ,
        (∀ polynomial ∈ p.1.2, evaluate polynomial x = 0) →
        ∃ l : Fin p.1.1 → ℤ,
          (∀ i, |(l i : ℝ)| ≤ (p.2 : ℝ)) ∧
          |∑ i, (l i : ℝ) * x i| ≤ (p.2 : ℝ) ∧
          ∀ z : ℤ, 1 / (p.2 : ℝ) ≤ |(∑ i, (l i : ℝ) * x i) - (z : ℝ)|)
  let negative : SystemCode → Prop := fun input =>
    ValidSystem input ∧
      ∃ (k : ℕ) (v : Fin k → Fin input.1 → ℝ) (c : Fin input.1 → ℝ),
        k ≤ input.1 ∧
        (∀ i j, (∑ l, v i l * v j l) = if i = j then 1 else 0) ∧
        (∀ i, ∑ l, v i l * c l = 0) ∧
        (∀ T : ℝ, 1 < T →
          ∃ (x : Fin input.1 → ℝ) (t : Fin k → ℝ),
            (∀ polynomial ∈ input.2, evaluate polynomial x = 0) ∧
            (∑ l, (x l - c l - ∑ i, t i * v i l) ^ 2) < (1 / T) ^ 2 ∧
            (∀ i, T < t i) ∧
            ∀ i j, i.val + 1 = j.val → T * t j < t i) ∧
        ∀ l : Fin input.1 → ℤ, (∀ i, ∑ j, (l j : ℝ) * v i j = 0) →
          ∃ z : ℤ, ∑ j, (l j : ℝ) * c j = (z : ℝ)
  let answer : SystemCode → Prop := fun input => ¬ ValidSystem input ∨ SeparatedFromLattice input

  have positive_sound (input : SystemCode) (B : ℕ) (h : positive (input, B)) :
      answer input := by
    rcases h with hinvalid | ⟨hB, hcert⟩
    · exact Or.inl hinvalid
    · exact Or.inr (separation_from_bounded_readings input B hB hcert)
  have negative_sound (input : SystemCode) (h : negative input) : ¬ answer input := by
    obtain ⟨hvalid, k, v, c, hk, hortho, hperp, hclose, hinteger⟩ := h
    exact fun hy => hy.elim (fun hib => hib hvalid)
      (h₃ input k v c hvalid hk hortho hperp hclose hinteger)

  have negative_of_no_positive (input : SystemCode) (hfail : ¬ ∃ B, positive (input, B)) :
      negative input := by
    have hvalid : ValidSystem input := by
      by_contra hinvalid
      exact hfail ⟨0, Or.inl hinvalid⟩
    have hseq (j : ℕ) : ∃ x : Fin input.1 → ℝ,
        (∀ p ∈ input.2, evaluate p x = 0) ∧
        ∀ l : Fin input.1 → ℤ, (∀ i, |(l i : ℝ)| ≤ (j + 1 : ℕ)) →
          |∑ i, (l i : ℝ) * x i| ≤ (j + 1 : ℕ) →
          ∃ z : ℤ, |(∑ i, (l i : ℝ) * x i) - (z : ℝ)| < 1 / ((j + 1 : ℕ) : ℝ) := by
      have hfalse : ¬ (∀ x : Fin input.1 → ℝ,
          (∀ p ∈ input.2, evaluate p x = 0) →
          ∃ l : Fin input.1 → ℤ,
            (∀ i, |(l i : ℝ)| ≤ (j + 1 : ℕ)) ∧
            |∑ i, (l i : ℝ) * x i| ≤ (j + 1 : ℕ) ∧
            ∀ z : ℤ, 1 / ((j + 1 : ℕ) : ℝ) ≤ |(∑ i, (l i : ℝ) * x i) - (z : ℝ)|) :=
        fun ht => hfail ⟨j + 1, Or.inr ⟨Nat.succ_pos j, ht⟩⟩
      obtain ⟨x, hx⟩ := not_forall.mp hfalse
      have hxroot : ∀ p ∈ input.2, evaluate p x = 0 := by
        intro p hm
        by_contra hne
        exact hx (fun hr => (hne (hr p hm)).elim)
      refine ⟨x, hxroot, ?_⟩
      intro l hl hdot
      by_contra! hgap
      exact hx (fun _ => ⟨l, hl, hdot, hgap⟩)
    choose x hxroot hxreading using hseq
    obtain ⟨k, v, c, hk, hortho, hperp, hclose, u, hu, hlim⟩ := h₄ input x hxroot
    refine ⟨hvalid, k, v, c, hk, hortho, hperp, hclose, ?_⟩
    intro l hl
    let readings : ℕ → ℝ := fun j => ∑ i, (l i : ℝ) * x (u j) i
    let target : ℝ := ∑ i, (l i : ℝ) * c i
    let bounds : ℕ → ℝ := fun j => (u j + 1 : ℕ)
    have hreadings : Tendsto readings atTop (𝓝 target) := hlim l hl
    have hadd : StrictMono (fun j => u j + 1) := fun i j hij => Nat.add_lt_add_right (hu hij) 1
    have hbounds : Tendsto bounds atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hadd.tendsto_atTop
    apply integral_limit_of_small_errors hreadings hbounds
    let M : ℝ := (∑ i, |(l i : ℝ)|) + |target| + 1
    have hlarge : ∀ᶠ j in atTop, M ≤ bounds j := hbounds.eventually (eventually_ge_atTop M)
    have hnear : ∀ᶠ j in atTop, |readings j - target| < 1 := by
      simpa only [Real.dist_eq] using (Metric.tendsto_nhds.1 hreadings 1 zero_lt_one)
    filter_upwards [hlarge, hnear] with j hjlarge hjnear
    apply hxreading (u j) l
    · intro i
      change |(l i : ℝ)| ≤ bounds j
      have hs : |(l i : ℝ)| ≤ ∑ r, |(l r : ℝ)| :=
        Finset.single_le_sum (fun r (_ : r ∈ Finset.univ) => abs_nonneg (l r : ℝ))
          (Finset.mem_univ i)
      dsimp [M] at hjlarge
      linarith [abs_nonneg target]
    · change |readings j| ≤ bounds j
      have htri : |readings j| ≤ |readings j - target| + |target| := by
        simpa only [sub_add_cancel] using abs_add_le (readings j - target) target
      have hs : 0 ≤ ∑ i, |(l i : ℝ)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      dsimp [M] at hjlarge
      linarith

  have yes_iff (input : SystemCode) :
      (∃ B, positive (input, B)) ↔ answer input := by
    constructor
    · rintro ⟨B, hB⟩
      exact positive_sound input B hB
    · intro h
      by_contra hn
      exact (negative_sound input (negative_of_no_positive input hn)) h
  have no_iff (input : SystemCode) : negative input ↔ ¬ answer input := by
    refine ⟨negative_sound input, fun h => negative_of_no_positive input ?_⟩
    exact fun hy => h ((yes_iff input).1 hy)

  have hyes : REPred answer := (enumerable_exists_bound h₁).of_eq yes_iff
  have hno : REPred fun input => ¬ answer input := REPred.of_eq h₂ no_iff
  have hcomp : ComputablePred answer := ComputablePred.computable_iff_re_compl_re.2 ⟨hyes, hno⟩
  obtain ⟨f, hf, heq⟩ := ComputablePred.computable_iff.1 hcomp
  refine ⟨f, hf, ?_⟩
  intro input hvalid
  have hp : answer input ↔ f input = true := by rw [heq]
  simpa [answer, hvalid] using hp.symm

end OMA.R_mo_53609_R1
