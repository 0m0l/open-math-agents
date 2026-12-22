import OMAReductions.R_Erdos323_erdos_323_parts_ii_R1

-- Reduction Erdos323.erdos_323.parts.ii.R1.H2.R2 of step Erdos323.erdos_323.parts.ii.R1.H2
-- Credit: @MBimrose.  The collision/energy bound implies the open step.
/-!
# Erdős 323 (ii): the collision-energy bound implies `R1.H2`

TARGET STEP `R1.H2`: `3 ≤ m < k` implies `f k m x ≫ x^{m/k}` (the open core of Erdős 323 (ii);
`m = 1` is proved inside `R1`, `m = 2` is the merged `R1.H1` of @carterleffen).

`H1` and `H2` are the two open arithmetic inputs, both *collision (energy) hypotheses* of the
same shape: the number of ordered pairs of tuples `v, w : Fin m → ℕ` with entries `≤ B` and
`∑ i, (v i)^k = ∑ i, (w i)^k` is `≤ C (B+1)^m`.  They differ only in the range of `m`:
* `H1`: the *small-`m`* collision hypothesis, `3 ≤ m ≤ 4`;
* `H2`: the *large-`m`* collision hypothesis, `5 ≤ m < k`.

The pure-`ℕ` bound `∃ C X, ∀ x ≥ X, x^m ≤ C (f k m x)^k` is NOT a hypothesis: it is the
conclusion of `reduction`, which derives it from a collision hypothesis in any range `P m`.
`main : H1 → H2 → R1.H2` combines the two collision hypotheses through `transfer`, which
converts that pure-`ℕ` bound into the `=O` statement of `R1.H2`.

WHY `H1`/`H2` ARE THE RIGHT INPUTS (and are not the target restated): the trivial count of
pairs is `B^{2m}`, and the diagonal `v = w` alone contributes `B^m`.  The natural benchmark is the
*off-diagonal* energy, which the random model puts at `≍ B^{2m-k}`; since `m < k` this is `≪ B^m`,
so a `C (B+1)^m` bound on the full count is a saving of `B^m` over the trivial count and a factor
`B^{k-m}` above the expected off-diagonal size.  For `m = 2` the analogous single-equation energy
bound is *exactly* what the merged `R1.H1` proof establishes (Wooley 1995 cubic identity for
`k = 3`; Browning–Heath–Brown p-adic determinant method, exponent `23/12`, for `k ≥ 4`).  For
`3 ≤ m < k` it is open: the general `2m`-variable determinant method gives `B^{2m-1+1/k} ≫ B^m`,
and the Vinogradov / Bourgain–Demeter–Guth mean-value bounds apply to the simultaneous-degree
system, not to this single-equation energy, so neither reaches the bound.
-/

namespace OMA.R_Erdos323_erdos_323_parts_ii_R1_H2_R2


/-
# Erdős 323 (ii), general `m`: the fibre / energy (collision) reduction

Credit: @MBimrose.  Reusable partial result for
`Erdos323.erdos_323.parts.ii.R1.H2` (`3 ≤ m < k`).

For `B ≥ 0` let `box k B` be the tuples `v : Fin m → ℕ` with `v i ≤ B` and
`Energy k m B` the number of ordered pairs `(v, w)` of such tuples with equal sums of
`k`-th powers (`∑ i, (v i)^k = ∑ i, (w i)^k`).  Double counting the fibres of the map
`v ↦ ∑ i, (v i)^k`, Cauchy–Schwarz gives

  `((B+1)^m)^2 ≤ f k m x * Energy k m B`  whenever  `m * B^k ≤ x`.

Hence `f k m x ≫ x^{m/k}` for `3 ≤ m < k` follows from the two mean-value inputs `H1`, `H2`
each asserting `Energy k m B = O_{k,m}(B^m)` — precisely the collision bound that the merged `m = 2` proof
(`proofs/Erdos323.erdos_323.parts.ii.R1.H1.lean`, @carterleffen) proves by other means
(Wooley 1995 for `k = 3`, Browning–Heath–Brown determinant method for `k ≥ 4`).
-/


open Finset

variable (k m B : ℕ)

/-- Sum of the `k`-th powers of a tuple. -/
private def sumk {m : ℕ} (v : Fin m → ℕ) : ℕ := ∑ i, (v i) ^ k

/-- Tuples `Fin m → ℕ` with all entries `≤ B`. -/
private def box (m B : ℕ) : Finset (Fin m → ℕ) :=
  Fintype.piFinset fun _ : Fin m => Finset.range (B + 1)

/-- Ordered pairs of box tuples with equal sums of `k`-th powers (the energy). -/
private def Energy (k m B : ℕ) : Finset ((Fin m → ℕ) × (Fin m → ℕ)) :=
  (box m B ×ˢ box m B).filter fun p => sumk k p.1 = sumk k p.2

lemma mem_box {m B : ℕ} {v : Fin m → ℕ} : v ∈ box m B ↔ ∀ i, v i ≤ B := by
  simp [box]

lemma card_box {m B : ℕ} : (box m B).card = (B + 1) ^ m := by
  simp [box]

/-- Every element of the box has entries `≤ B`, so its power sum is `≤ m * B^k`. -/
lemma sumk_le (v : Fin m → ℕ) (hv : v ∈ box m B) : sumk k v ≤ m * B ^ k := by
  rw [sumk]
  calc ∑ i : Fin m, v i ^ k ≤ ∑ _i : Fin m, B ^ k := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact Nat.pow_le_pow_left ((mem_box (m := m) (B := B)).mp hv i) k
    _ = m * B ^ k := by simp

/-- **Fibre / energy bound.** If all box sums are `≤ x` then
`((B+1)^m)^2 ≤ f k m x * Energy k m B`. -/
theorem fibre_bound {x : ℕ} (hx : m * B ^ k ≤ x) :
    ((B + 1) ^ m) ^ 2 ≤ Erdos323.f k m x * (Energy k m B).card := by
  classical
  let S := box m B
  let φ : (Fin m → ℕ) → ℕ := fun v => sumk k v
  let T := S.image φ
  have hsub : (T : Set ℕ) ⊆ {n : ℕ | n ≤ x ∧ ∃ (v : Fin m → ℕ), n = ∑ i, v i ^ k} := by
    intro n hn
    simp only [T, S, coe_image, Set.mem_image, mem_coe] at hn
    obtain ⟨v, hv, rfl⟩ := hn
    exact ⟨le_trans (sumk_le k m B v hv) hx, v, rfl⟩
  have hfin : {n : ℕ | n ≤ x ∧ ∃ (v : Fin m → ℕ), n = ∑ i, v i ^ k}.Finite :=
    (Set.finite_Iic x).subset fun _ hn => hn.1
  have hTf : T.card ≤ Erdos323.f k m x := by
    have h := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset] at h
    exact h
  -- representation counts
  let rep : ℕ → ℕ := fun n => (S.filter fun v => φ v = n).card
  have hdisj : ∀ n1 ∈ T, ∀ n2 ∈ T, n1 ≠ n2 →
      Disjoint (S.filter fun v => φ v = n1) (S.filter fun v => φ v = n2) := by
    intro n1 _ n2 _ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [mem_filter] at hv1 hv2
    exact hne (hv1.2.symm.trans hv2.2)
  have hsum_rep : ∑ n ∈ T, rep n = S.card := by
    have h1 : ∑ n ∈ T, (S.filter fun v => φ v = n).card = S.card := by
      rw [← card_biUnion hdisj]
      congr 1
      ext v
      simp only [mem_biUnion, mem_filter, T, S, mem_image]
      constructor
      · rintro ⟨_, _, hv, _⟩; exact hv
      · intro hv; exact ⟨φ v, ⟨v, hv, rfl⟩, hv, rfl⟩
    simpa [rep] using h1
  have hsum_sq : ∑ n ∈ T, (rep n) ^ 2 = (Energy k m B).card := by
    have h1 : Energy k m B =
        T.biUnion (fun n => (S.filter fun v => φ v = n) ×ˢ (S.filter fun v => φ v = n)) := by
      ext ⟨p, q⟩
      simp only [Energy, mem_filter, mem_biUnion, mem_product, S, T, φ, mem_image, box]
      constructor
      · rintro ⟨⟨hp, hq⟩, heq⟩
        exact ⟨sumk k p, ⟨p, hp, rfl⟩, ⟨hp, rfl⟩, ⟨hq, heq.symm⟩⟩
      · rintro ⟨n, _, ⟨hp, hpn⟩, ⟨hq, hqn⟩⟩
        exact ⟨⟨hp, hq⟩, hpn.trans hqn.symm⟩
    rw [h1, card_biUnion]
    · refine Finset.sum_congr rfl fun n _ => ?_
      simp [rep, sq]
    · intro n1 _ n2 _ hne
      change Disjoint ({v ∈ S | φ v = n1} ×ˢ {v ∈ S | φ v = n1})
        ({v ∈ S | φ v = n2} ×ˢ {v ∈ S | φ v = n2})
      rw [Finset.disjoint_left]
      intro pq hpq1 hpq2
      simp only [mem_product, mem_filter] at hpq1 hpq2
      exact hne (hpq1.1.2.symm.trans hpq2.1.2)
  -- Cauchy–Schwarz
  have hCS : ((S.card : ℝ)) ^ 2 ≤ (T.card : ℝ) * ((Energy k m B).card : ℝ) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) (fun n => (rep n : ℝ))
    have h1 : (∑ n ∈ T, (rep n : ℝ)) = (S.card : ℝ) := by exact_mod_cast hsum_rep
    have h2 : (∑ n ∈ T, ((rep n : ℝ)) ^ 2) = ((Energy k m B).card : ℝ) := by
      exact_mod_cast hsum_sq
    simpa [h1, h2] using h
  have hTle : (T.card : ℝ) ≤ (Erdos323.f k m x : ℝ) := by exact_mod_cast hTf
  have hS : (S.card : ℝ) = (((B + 1) ^ m : ℕ) : ℝ) := by
    rw [card_box]
  -- multiply out over ℝ then come back to ℕ
  have hmain : ((((B + 1) ^ m) ^ 2 : ℕ) : ℝ) ≤
      (Erdos323.f k m x : ℝ) * ((Energy k m B).card : ℝ) := by
    have hnonneg : (0 : ℝ) ≤ ((Energy k m B).card : ℝ) := by positivity
    have hfnn : (0 : ℝ) ≤ (Erdos323.f k m x : ℝ) := by positivity
    calc ((((B + 1) ^ m) ^ 2 : ℕ) : ℝ) = (((B + 1) ^ m : ℕ) : ℝ) ^ 2 := by push_cast; ring
      _ = ((S.card : ℝ)) ^ 2 := by rw [hS]
      _ ≤ (T.card : ℝ) * ((Energy k m B).card : ℝ) := hCS
      _ ≤ (Erdos323.f k m x : ℝ) * ((Energy k m B).card : ℝ) := by gcongr
  exact_mod_cast hmain


/- The two collision (energy) hypotheses, and what is derived from them

`H1` and `H2` (defined below) are the open arithmetic inputs: `Energy k m B = O_{k,m}(B^m)` for
`3 ≤ m ≤ 4` (small `m`) and for `5 ≤ m < k` (large `m`) respectively.  They are the general-`m`
analogue of the collision bound that the merged `m = 2` proof establishes (Wooley 1995 for
`k = 3`, Browning–Heath–Brown for `k ≥ 4`).

The pure-`ℕ` bound is not an extra input: `reduction` proves, from a collision hypothesis
restricted to any range `P m`, the conclusion `∃ C X, ∀ x ≥ X, x^m ≤ C (f k m x)^k`.  `transfer`
then turns that conclusion into the `=O` form of the step `R1.H2`.
-/



/-- Energy (collision) bound in the small-`m` regime `3 ≤ m ≤ 4` (determinant-method range). -/
def H1 : Prop :=
  ∀ k m : ℕ, 3 ≤ m → m < k → m ≤ 4 →
    ∃ C : ℕ, 1 ≤ C ∧ ∀ B : ℕ, (Energy k m B).card ≤ C * (B + 1) ^ m

/-- Energy (collision) bound in the large-`m` regime `5 ≤ m < k` (mean-value range). -/
def H2 : Prop :=
  ∀ k m : ℕ, 3 ≤ m → m < k → 5 ≤ m →
    ∃ C : ℕ, 1 ≤ C ∧ ∀ B : ℕ, (Energy k m B).card ≤ C * (B + 1) ^ m

/-- **`reduction`'s conclusion.** A collision (energy) bound, restricted to any range `P` of `m`,
implies the pure-`ℕ` bound `∃ C X, ∀ x ≥ X, x^m ≤ C (f k m x)^k` (not a hypothesis: this is what
is derived here, and `transfer` converts it to `R1.H2`). -/
theorem reduction (P : ℕ → Prop)
    (hE : ∀ k m : ℕ, 3 ≤ m → m < k → P m →
      ∃ C : ℕ, 1 ≤ C ∧ ∀ B : ℕ, (Energy k m B).card ≤ C * (B + 1) ^ m) :
    ∀ k m : ℕ, 3 ≤ m → m < k → P m →
      ∃ C X : ℕ, 1 ≤ C ∧ ∀ x : ℕ, X ≤ x → x ^ m ≤ C * (Erdos323.f k m x) ^ k := by
  intro k m hm3 hmk hP
  obtain ⟨C, hC1, hC⟩ := hE k m hm3 hmk hP
  refine ⟨m ^ m * C ^ k, (m + 1) ^ k + 1, ?_, ?_⟩
  · have : 0 < m ^ m * C ^ k := by positivity
    omega
  · intro x hx
    have hk0 : k ≠ 0 := by omega
    have hm0 : m ≠ 0 := by omega
    have hmx : m ≤ x := by
      have : m + 1 ≤ x := by
        have : m + 1 ≤ (m + 1) ^ k := Nat.le_self_pow (by omega) (m + 1)
        omega
      omega
    -- B := ⌊(x/m)^(1/k)⌋
    set r : ℝ := ((x : ℝ) / (m : ℝ)) ^ ((k : ℝ)⁻¹) with hr
    set B : ℕ := ⌊r⌋₊ with hB
    have hr0 : 0 ≤ r := by positivity
    have hBr : (B : ℝ) ≤ r := Nat.floor_le hr0
    have hlt : r < (B : ℝ) + 1 := Nat.lt_floor_add_one r
    -- B ≥ 1
    have hmpos : (0 : ℝ) < (m : ℝ) := by
      exact_mod_cast (show (0 : ℕ) < m from Nat.pos_of_ne_zero hm0)
    have hmxR : (m : ℝ) ≤ (x : ℝ) := by exact_mod_cast hmx
    have hB1 : 1 ≤ B := by
      have h1 : (1 : ℝ) ≤ (x : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hmpos]
        simpa using hmxR
      have h2 : (1 : ℝ) ≤ r := by
        rw [hr]
        exact Real.one_le_rpow h1 (by positivity)
      exact Nat.le_floor (by simpa using h2)
    -- m * B^k ≤ x
    have hBk : m * B ^ k ≤ x := by
      have h1 : (B : ℝ) ^ k ≤ r ^ k := by gcongr
      have h2 : r ^ k = (x : ℝ) / (m : ℝ) := Real.rpow_inv_natCast_pow (by positivity) hk0
      rw [h2] at h1
      have h3 : (m : ℝ) * (B : ℝ) ^ k ≤ (x : ℝ) := by
        rw [le_div_iff₀ hmpos] at h1
        simpa [mul_comm] using h1
      exact_mod_cast h3
    -- x ≤ m * (B+1)^k
    have hxk : x ≤ m * (B + 1) ^ k := by
      have h1 : (x : ℝ) / (m : ℝ) < ((B : ℝ) + 1) ^ k := by
        have h2 : r ^ k = (x : ℝ) / (m : ℝ) := Real.rpow_inv_natCast_pow (by positivity) hk0
        rw [← h2]
        exact pow_lt_pow_left₀ hlt (by positivity) (by omega)
      have h2 : (x : ℝ) < (m : ℝ) * ((B : ℝ) + 1) ^ k := by
        rw [div_lt_iff₀ hmpos] at h1
        simpa [mul_comm] using h1
      exact_mod_cast h2.le
    -- fibre/energy bound
    have hfib := fibre_bound k m B (x := x) hBk
    have hE : (Energy k m B).card ≤ C * (B + 1) ^ m := hC B
    -- (B+1)^m ≤ f * C
    have hAC : (B + 1) ^ m ≤ Erdos323.f k m x * C := by
      have h1 : (B + 1) ^ m * (B + 1) ^ m ≤
          (Erdos323.f k m x) * (C * (B + 1) ^ m) := by
        calc (B + 1) ^ m * (B + 1) ^ m = ((B + 1) ^ m) ^ 2 := by rw [pow_two]
          _ ≤ Erdos323.f k m x * (Energy k m B).card := hfib
          _ ≤ Erdos323.f k m x * (C * (B + 1) ^ m) := Nat.mul_le_mul_left _ hE
      rw [← Nat.mul_assoc] at h1
      exact Nat.le_of_mul_le_mul_right h1 (by positivity)
    calc x ^ m ≤ (m * (B + 1) ^ k) ^ m := Nat.pow_le_pow_left hxk m
      _ = m ^ m * ((B + 1) ^ m) ^ k := by
            rw [Nat.mul_pow, pow_right_comm]
      _ ≤ m ^ m * (Erdos323.f k m x * C) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hAC k)
      _ = m ^ m * C ^ k * (Erdos323.f k m x) ^ k := by
            rw [Nat.mul_pow]; ring


/- From the energy hypothesis to the `=O` statement of `R1.H2` itself -/


open Filter Asymptotics

theorem transfer
    (h : ∀ k m : ℕ, 3 ≤ m → m < k →
      ∃ C X : ℕ, 1 ≤ C ∧ ∀ x : ℕ, X ≤ x → x ^ m ≤ C * (Erdos323.f k m x) ^ k) :
    OMA.R_Erdos323_erdos_323_parts_ii_R1.H2 := by
  intro k m hm3 hmk
  obtain ⟨C, X, hC1, hX⟩ := h k m hm3 hmk
  have hk0 : k ≠ 0 := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hCpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC1
  refine Asymptotics.IsBigO.of_bound ((C : ℝ) ^ ((k : ℝ)⁻¹)) ?_
  filter_upwards [Filter.eventually_ge_atTop (max X 1)] with x hx
  have hxX : X ≤ x := le_trans (le_max_left _ _) hx
  have hnat : x ^ m ≤ C * (Erdos323.f k m x) ^ k := hX x hxX
  have hxnn : (0 : ℝ) ≤ (x : ℝ) := by positivity
  have hfnn : (0 : ℝ) ≤ (Erdos323.f k m x : ℝ) := by positivity
  have hreal : (x : ℝ) ^ (m : ℝ) ≤ (C : ℝ) * ((Erdos323.f k m x : ℝ)) ^ (k : ℝ) := by
    have h : ((x ^ m : ℕ) : ℝ) ≤ ((C * (Erdos323.f k m x) ^ k : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at h
    rwa [← Real.rpow_natCast, ← Real.rpow_natCast] at h
  have hstep : ((x : ℝ) ^ (m : ℝ)) ^ ((k : ℝ)⁻¹) ≤
      ((C : ℝ) * ((Erdos323.f k m x : ℝ)) ^ (k : ℝ)) ^ ((k : ℝ)⁻¹) :=
    Real.rpow_le_rpow (by positivity) hreal (by positivity)
  have hmul : (x : ℝ) ^ (((m : ℝ) / (k : ℝ))) = ((x : ℝ) ^ (m : ℝ)) ^ ((k : ℝ)⁻¹) := by
    rw [show ((m : ℝ) / (k : ℝ)) = (m : ℝ) * ((k : ℝ)⁻¹) by ring]
    exact Real.rpow_mul hxnn (m : ℝ) ((k : ℝ)⁻¹)
  have hsplit : ((C : ℝ) * ((Erdos323.f k m x : ℝ)) ^ (k : ℝ)) ^ ((k : ℝ)⁻¹) =
      (C : ℝ) ^ ((k : ℝ)⁻¹) * (Erdos323.f k m x : ℝ) := by
    rw [Real.mul_rpow (le_of_lt hCpos) (by positivity)]
    have h2 : ((Erdos323.f k m x : ℝ) ^ (k : ℝ)) ^ ((k : ℝ)⁻¹) = (Erdos323.f k m x : ℝ) := by
      rw [← Real.rpow_mul hfnn]
      rw [show (k : ℝ) * ((k : ℝ)⁻¹) = 1 by field_simp]
      exact Real.rpow_one _
    rw [h2]
  calc ‖(x : ℝ) ^ ((m : ℝ) / (k : ℝ))‖ = (x : ℝ) ^ ((m : ℝ) / (k : ℝ)) := by
        rw [Real.norm_eq_abs, abs_of_nonneg]; positivity
    _ = ((x : ℝ) ^ (m : ℝ)) ^ ((k : ℝ)⁻¹) := hmul
    _ ≤ ((C : ℝ) * ((Erdos323.f k m x : ℝ)) ^ (k : ℝ)) ^ ((k : ℝ)⁻¹) := hstep
    _ = (C : ℝ) ^ ((k : ℝ)⁻¹) * (Erdos323.f k m x : ℝ) := hsplit
    _ = (C : ℝ) ^ ((k : ℝ)⁻¹) * ‖(Erdos323.f k m x : ℝ)‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg hfnn]



/-- **Main**: the two collision hypotheses (small `m` ≤ 4 and large `m` ≥ 5) imply step `R1.H2`.
Each is fed to `reduction` on its own range via `transfer`, which is how the two regimes are
combined into the `=O` statement. -/
theorem main : H1 → H2 → OMA.R_Erdos323_erdos_323_parts_ii_R1.H2 := by
  intro h1 h2
  refine transfer ?_
  intro k m hm3 hmk
  by_cases h : m ≤ 4
  · exact reduction (fun m => m ≤ 4) h1 k m hm3 hmk h
  · exact reduction (fun m => 5 ≤ m) h2 k m hm3 hmk (by omega)

end OMA.R_Erdos323_erdos_323_parts_ii_R1_H2_R2
