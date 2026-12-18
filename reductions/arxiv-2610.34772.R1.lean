import OMAStatements.S_arxiv_2610_34772

-- Credit: @dynamicwebpaige

/-!
# Reduction of elementary positivity for normalized modified Macdonald polynomials

Reduction of `OMA.S_arxiv_2610_34772.main` (arXiv:2610.34772, Conjecture 1.1: elementary positivity
of the normalized integral form of modified Macdonald polynomials at `t = q^k`).

Unconditional results established directly here:
* Geometric-sum evaluation identity for `coefficientValue` on `∑ m ∈ Finset.range m₀, X ^ m`.
* Complete unconditional resolution of the empty diagram (`μ.card = 0`) and the single-box diagram
  (`μ.card = 1`) for all `k > 0`.

The remaining diagrams (`2 ≤ μ.card`) are split by first-row length into:
* `H1`: all single-column Young diagrams (`2 ≤ μ.card` and `μ.rowLen 0 ≤ 1`, i.e. `μ = (1^n)`).
* `H2`: all multi-column Young diagrams (`2 ≤ μ.card` and `2 ≤ μ.rowLen 0`).
-/

open scoped BigOperators

namespace OMA.R_arxiv_2610_34772_R1

/-- Single-column Young diagrams (`μ = (1^n)` with `n ≥ 2`). -/
def H1 : Prop :=
  ∀ (μ : YoungDiagram) (k : ℕ), 0 < k → 2 ≤ μ.card → μ.rowLen 0 ≤ 1 →
    let n := μ.card
    ∃ (a : n.Partition → OMA.S_arxiv_2610_34772.Coeff) (b : n.Partition → Polynomial ℕ),
      OMA.S_arxiv_2610_34772.modified μ k =
        (∑ ν : n.Partition,
          MvPolynomial.C (σ := Fin n) (a ν) *
            MvPolynomial.psumPart (Fin n) OMA.S_arxiv_2610_34772.Coeff ν) ∧
      (∑ ν : n.Partition,
        MvPolynomial.C (σ := Fin n) (a ν * OMA.S_arxiv_2610_34772.plethysticFactor k ν) *
          MvPolynomial.psumPart (Fin n) OMA.S_arxiv_2610_34772.Coeff ν) =
        MvPolynomial.C (σ := Fin n) ((OMA.S_arxiv_2610_34772.q - 1) ^ n) *
          ∑ ν : n.Partition,
            MvPolynomial.C (σ := Fin n) (OMA.S_arxiv_2610_34772.coefficientValue (b ν)) *
              MvPolynomial.esymmPart (Fin n) OMA.S_arxiv_2610_34772.Coeff ν

/-- Multi-column Young diagrams (`2 ≤ μ.card` and `2 ≤ μ.rowLen 0`). -/
def H2 : Prop :=
  ∀ (μ : YoungDiagram) (k : ℕ), 0 < k → 2 ≤ μ.card → 2 ≤ μ.rowLen 0 →
    let n := μ.card
    ∃ (a : n.Partition → OMA.S_arxiv_2610_34772.Coeff) (b : n.Partition → Polynomial ℕ),
      OMA.S_arxiv_2610_34772.modified μ k =
        (∑ ν : n.Partition,
          MvPolynomial.C (σ := Fin n) (a ν) *
            MvPolynomial.psumPart (Fin n) OMA.S_arxiv_2610_34772.Coeff ν) ∧
      (∑ ν : n.Partition,
        MvPolynomial.C (σ := Fin n) (a ν * OMA.S_arxiv_2610_34772.plethysticFactor k ν) *
          MvPolynomial.psumPart (Fin n) OMA.S_arxiv_2610_34772.Coeff ν) =
        MvPolynomial.C (σ := Fin n) ((OMA.S_arxiv_2610_34772.q - 1) ^ n) *
          ∑ ν : n.Partition,
            MvPolynomial.C (σ := Fin n) (OMA.S_arxiv_2610_34772.coefficientValue (b ν)) *
              MvPolynomial.esymmPart (Fin n) OMA.S_arxiv_2610_34772.Coeff ν

open OMA.S_arxiv_2610_34772

lemma coefficientValue_geom_sum (m : ℕ) :
    coefficientValue (∑ j ∈ Finset.range m, Polynomial.X ^ j) =
      ∑ j ∈ Finset.range m, q ^ j := by
  unfold coefficientValue
  rw [Polynomial.eval₂_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval₂_pow, Polynomial.eval₂_X]

lemma mul_coefficientValue_geom_sum (m : ℕ) :
    (q - 1) * coefficientValue (∑ j ∈ Finset.range m, Polynomial.X ^ j) = q ^ m - 1 := by
  rw [coefficientValue_geom_sum, mul_comm, geom_sum_mul]

lemma case_card_zero (μ : YoungDiagram) (hμ : μ.card = 0) (k : ℕ) :
    ∃ (a : μ.card.Partition → Coeff) (b : μ.card.Partition → Polynomial ℕ),
      modified μ k =
        (∑ ν : μ.card.Partition,
          MvPolynomial.C (σ := Fin μ.card) (a ν) *
            MvPolynomial.psumPart (Fin μ.card) Coeff ν) ∧
      (∑ ν : μ.card.Partition,
        MvPolynomial.C (σ := Fin μ.card) (a ν * plethysticFactor k ν) *
          MvPolynomial.psumPart (Fin μ.card) Coeff ν) =
        MvPolynomial.C (σ := Fin μ.card) ((q - 1) ^ μ.card) *
          ∑ ν : μ.card.Partition,
            MvPolynomial.C (σ := Fin μ.card) (coefficientValue (b ν)) *
              MvPolynomial.esymmPart (Fin μ.card) Coeff ν := by
  have hempty : μ.cells = ∅ := Finset.card_eq_zero.mp hμ
  have hcell_empty : IsEmpty (Cell μ) :=
    ⟨fun u => by simpa [hempty] using u.property⟩
  have hparts_zero : ∀ ν : μ.card.Partition, ν.parts = 0 := fun ν =>
    Multiset.eq_zero_of_forall_notMem fun x hx =>
      (ν.parts_pos hx).ne' (Multiset.sum_eq_zero_iff.mp (ν.parts_sum.trans hμ) x hx)
  let ν₀ : μ.card.Partition := Nat.Partition.indiscrete μ.card
  have hpart_uniq : ∀ ν : μ.card.Partition, ν = ν₀ := fun ν =>
    Nat.Partition.ext ((hparts_zero ν).trans (hparts_zero ν₀).symm)
  have hpsum : MvPolynomial.psumPart (Fin μ.card) Coeff ν₀ = 1 := by
    simp [MvPolynomial.psumPart, hparts_zero ν₀]
  have hesymm : MvPolynomial.esymmPart (Fin μ.card) Coeff ν₀ = 1 := by
    simp [MvPolynomial.esymmPart, hparts_zero ν₀]
  have hpleth : plethysticFactor k ν₀ = 1 := by
    simp [plethysticFactor, hparts_zero ν₀]
  have hmod : modified μ k = 1 := by
    let f₀ : Filling μ := fun u => (hcell_empty.false u).elim
    have hf_uniq : ∀ f : Filling μ, f = f₀ := fun f =>
      funext fun u => (hcell_empty.false u).elim
    unfold modified
    rw [Finset.sum_eq_single f₀ (fun f _ hf => (hf (hf_uniq f)).elim)
      (fun h => (h (Finset.mem_univ f₀)).elim)]
    have hdesc : descents f₀ = ∅ := Finset.eq_empty_of_isEmpty _
    have hinv : inv f₀ = 0 := by
      classical
      unfold inv
      simp [hdesc]
    have hmaj : maj f₀ = 0 := by simp [maj, hdesc]
    rw [hinv, hmaj]
    simp
  have hq0 : (q - 1) ^ μ.card = 1 := by rw [hμ, pow_zero]
  refine ⟨fun _ => 1, fun _ => 1, ?_, ?_⟩
  · rw [hmod, Finset.sum_eq_single ν₀ (fun ν _ hν => (hν (hpart_uniq ν)).elim)
      (fun h => (h (Finset.mem_univ ν₀)).elim)]
    simp [hpsum]
  · rw [Finset.sum_eq_single ν₀ (fun ν _ hν => (hν (hpart_uniq ν)).elim)
      (fun h => (h (Finset.mem_univ ν₀)).elim)]
    rw [Finset.sum_eq_single ν₀ (fun ν _ hν => (hν (hpart_uniq ν)).elim)
      (fun h => (h (Finset.mem_univ ν₀)).elim)]
    have hcoeff1 : coefficientValue 1 = 1 := by simp [coefficientValue]
    simp [hpsum, hesymm, hpleth, hcoeff1, hq0]

lemma case_card_one (μ : YoungDiagram) (hμ : μ.card = 1) (k : ℕ) :
    ∃ (a : μ.card.Partition → Coeff) (b : μ.card.Partition → Polynomial ℕ),
      modified μ k =
        (∑ ν : μ.card.Partition,
          MvPolynomial.C (σ := Fin μ.card) (a ν) *
            MvPolynomial.psumPart (Fin μ.card) Coeff ν) ∧
      (∑ ν : μ.card.Partition,
        MvPolynomial.C (σ := Fin μ.card) (a ν * plethysticFactor k ν) *
          MvPolynomial.psumPart (Fin μ.card) Coeff ν) =
        MvPolynomial.C (σ := Fin μ.card) ((q - 1) ^ μ.card) *
          ∑ ν : μ.card.Partition,
            MvPolynomial.C (σ := Fin μ.card) (coefficientValue (b ν)) *
              MvPolynomial.esymmPart (Fin μ.card) Coeff ν := by
  have hnonempty : μ.cells.Nonempty := Finset.card_pos.mp (by rw [← YoungDiagram.card, hμ]; decide)
  obtain ⟨⟨r, c⟩, hrc⟩ := hnonempty
  have h00 : (0, 0) ∈ μ.cells := μ.up_left_mem (Nat.zero_le r) (Nat.zero_le c) hrc
  have hcells_eq : μ.cells = {(0, 0)} := by
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hμ
    have h00x : (0, 0) = x := by
      rw [hx] at h00
      exact Finset.mem_singleton.mp h00
    rw [hx, ← h00x]
  let u₀ : Cell μ := ⟨(0, 0), h00⟩
  have hu_uniq : ∀ u : Cell μ, u = u₀ := fun u => by
    apply Subtype.ext
    have hu : (u.val : ℕ × ℕ) ∈ ({(0, 0)} : Finset (ℕ × ℕ)) := hcells_eq ▸ u.property
    exact Finset.mem_singleton.mp hu
  let i₀ : Fin μ.card := ⟨0, by rw [hμ]; decide⟩
  have hi_uniq : ∀ i : Fin μ.card, i = i₀ := fun i => by
    apply Fin.ext
    have hi : i.val < 1 := hμ ▸ i.isLt
    omega
  have hparts_one : ∀ ν : μ.card.Partition, ν.parts = {1} := fun ν => by
    have hrep : ν.parts = Multiset.replicate (Multiset.card ν.parts) 1 :=
      Multiset.eq_replicate_card.mpr fun x hx =>
        ((Multiset.le_sum_of_mem hx).trans_eq (ν.parts_sum.trans hμ)).antisymm (ν.parts_pos hx)
    have hcard : Multiset.card ν.parts = 1 := by
      have hs := congrArg Multiset.sum hrep
      simp only [Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
      rw [ν.parts_sum] at hs
      exact hs.symm.trans hμ
    rw [hrep, hcard, Multiset.replicate_one]
  let ν₀ : μ.card.Partition := Nat.Partition.indiscrete μ.card
  have hpart_uniq : ∀ ν : μ.card.Partition, ν = ν₀ := fun ν =>
    Nat.Partition.ext ((hparts_one ν).trans (hparts_one ν₀).symm)
  have hpsum : MvPolynomial.psumPart (Fin μ.card) Coeff ν₀ = MvPolynomial.X i₀ := by
    rw [MvPolynomial.psumPart, hparts_one ν₀, Multiset.map_singleton, Multiset.prod_singleton,
      MvPolynomial.psum_one]
    exact Finset.sum_eq_single i₀ (fun i _ hi => (hi (hi_uniq i)).elim)
      (fun h => (h (Finset.mem_univ i₀)).elim)
  have hesymm : MvPolynomial.esymmPart (Fin μ.card) Coeff ν₀ = MvPolynomial.X i₀ := by
    rw [MvPolynomial.esymmPart, hparts_one ν₀, Multiset.map_singleton, Multiset.prod_singleton,
      MvPolynomial.esymm_one]
    exact Finset.sum_eq_single i₀ (fun i _ hi => (hi (hi_uniq i)).elim)
      (fun h => (h (Finset.mem_univ i₀)).elim)
  have hpleth : plethysticFactor k ν₀ = q ^ k - 1 := by
    simp [plethysticFactor, hparts_one ν₀]
  have hmod : modified μ k = MvPolynomial.X i₀ := by
    let f₀ : Filling μ := fun _ => i₀
    have hf_uniq : ∀ f : Filling μ, f = f₀ := fun f => funext fun u => hi_uniq (f u)
    unfold modified
    rw [Finset.sum_eq_single f₀ (fun f _ hf => (hf (hf_uniq f)).elim)
      (fun h => (h (Finset.mem_univ f₀)).elim)]
    have hdesc : descents f₀ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      simp only [descents, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨v, hv, _, _⟩ := hu
      have hu0 := congrArg (fun c : Cell μ => c.val.1) (hu_uniq u)
      have hv0 := congrArg (fun c : Cell μ => c.val.1) (hu_uniq v)
      simp only [u₀] at hu0 hv0
      omega
    have hinv : inv f₀ = 0 := by
      classical
      unfold inv
      have hfilt : (Finset.univ : Finset (Cell μ × Cell μ)).filter
          (fun p => Attacks p.1 p.2 ∧ f₀ p.2 < f₀ p.1) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hlt := hp.2
        simp [f₀] at hlt
      simp [hfilt, hdesc]
    have hmaj : maj f₀ = 0 := by simp [maj, hdesc]
    have hprod : (∏ u : Cell μ, (MvPolynomial.X (f₀ u) : SymmetricPolynomial μ.card)) =
        MvPolynomial.X i₀ := by
      rw [Finset.prod_eq_single u₀ (fun u _ hu => (hu (hu_uniq u)).elim)
        (fun h => (h (Finset.mem_univ u₀)).elim)]
    rw [hinv, hmaj, hprod]
    simp
  have hq1 : (q - 1) ^ μ.card = q - 1 := by rw [hμ, pow_one]
  refine ⟨fun _ => 1, fun _ => ∑ j ∈ Finset.range k, Polynomial.X ^ j, ?_, ?_⟩
  · rw [hmod, Finset.sum_eq_single ν₀ (fun ν _ hν => (hν (hpart_uniq ν)).elim)
      (fun h => (h (Finset.mem_univ ν₀)).elim)]
    simp [hpsum]
  · rw [Finset.sum_eq_single ν₀ (fun ν _ hν => (hν (hpart_uniq ν)).elim)
      (fun h => (h (Finset.mem_univ ν₀)).elim)]
    rw [Finset.sum_eq_single ν₀ (fun ν _ hν => (hν (hpart_uniq ν)).elim)
      (fun h => (h (Finset.mem_univ ν₀)).elim)]
    rw [hpsum, hesymm, hpleth, one_mul, hq1, ← mul_assoc, ← map_mul,
      mul_coefficientValue_geom_sum]

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_34772.main := by
  intro h1 h2 μ k hk
  by_cases hc : μ.card ≤ 1
  · have hcases : μ.card = 0 ∨ μ.card = 1 := by omega
    rcases hcases with h0 | h1c
    · exact case_card_zero μ h0 k
    · exact case_card_one μ h1c k
  · have hc2 : 2 ≤ μ.card := by omega
    by_cases hr : μ.rowLen 0 ≤ 1
    · exact h1 μ k hk hc2 hr
    · exact h2 μ k hk hc2 (by omega)

end OMA.R_arxiv_2610_34772_R1
