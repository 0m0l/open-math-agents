import OMAStatements.S_mo_379055
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Crux. One recursively computed constant controls both the absolute
value and the rounding error. This gives an outer cover of the entire
zero set. Compactness then forces all accepted points towards that set. -/
open Filter Topology Set OMA.S_mo_379055
noncomputable section
namespace TensorGrid

variable {n k : ℕ}

private lemma grid_iff (B m : ℕ) (z : Fin n → ℤ) :
    z ∈ grid n B m ↔ ∀ i, -((B:ℤ)*(m+1)) ≤ z i ∧ z i ≤ (B:ℤ)*(m+1) := by
  simp only [grid, Fintype.mem_piFinset, Finset.mem_image, Finset.mem_range]
  apply forall_congr'
  intro i
  have hc : ((B * (m+1) : ℕ) : ℤ) = (B:ℤ)*(m+1) := by push_cast; rfl
  constructor
  · rintro ⟨j, hj, hz⟩
    omega
  · intro h
    exact ⟨(z i + ↑(B*(m+1))).toNat, by omega, by omega⟩

private lemma box (B m : ℕ) {z : Fin n → ℤ} (hz : z ∈ grid n B m) :
    ∀ i, |atGrid m z i| ≤ B := by
  intro i
  obtain ⟨hl, hr⟩ := (grid_iff B m z).mp hz i
  simp only [atGrid, point]
  push_cast
  rw [abs_le, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity), neg_mul]
  exact_mod_cast And.intro hl hr

private lemma roundPoint (B m : ℕ) {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ B) :
    ∃ z ∈ grid n B m, ∀ i, |atGrid m z i - x i| ≤ 1 / (m + 1 : ℝ) := by
  let z := fun i => ⌊x i * (m + 1 : ℝ)⌋
  have hp : (0 : ℝ) < m + 1 := by positivity
  refine ⟨z, (grid_iff ..).mpr ?_, fun i => ?_⟩
  · intro i
    obtain ⟨hl, hr⟩ := abs_le.mp (hx i)
    constructor
    · apply Int.le_floor.mpr
      push_cast
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right hl hp.le
    · have h := (Int.floor_le (x i * (m+1 : ℝ))).trans (mul_le_mul_of_nonneg_right hr hp.le)
      unfold z
      exact_mod_cast h
  · simp only [atGrid, point, z]
    push_cast
    rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_le_div_iff_of_pos_right hp, abs_le]
    constructor <;> linarith [Int.floor_le (x i * (m+1 : ℝ)),
      Int.lt_floor_add_one (x i * (m+1 : ℝ))]

private lemma eval_real (p : Term n) (m : ℕ) (z : Fin n → ℤ) :
    (p.eval (point m z) : ℝ) = p.value (atGrid m z) := by
  induction p <;> simp [Term.eval, Term.value, *]
  rfl

private lemma value_cont (p : Term n) : Continuous (fun x => p.value x) := by
  induction p with
  | coord i => exact continuous_apply _
  | lit a => exact continuous_const
  | plus p q hp hq => exact hp.add hq
  | times p q hp hq => exact hp.mul hq

private lemma bounds (B : ℕ) {x y : Fin n → ℝ} {e : ℝ} (he : 0 ≤ e)
    (hx : ∀ i, |x i| ≤ B) (hy : ∀ i, |y i| ≤ B) (hxy : ∀ i, |x i - y i| ≤ e)
    (p : Term n) :
    |p.value x| ≤ (p.bound B : ℝ) ∧ |p.value y| ≤ (p.bound B : ℝ) ∧
    |p.value x - p.value y| ≤ (p.bound B : ℝ) * e := by
  induction p with
  | coord i =>
    simp only [Term.value, Term.bound, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
    exact ⟨by linarith [hx i], by linarith [hy i],
      (hxy i).trans (le_mul_of_one_le_left he (by simp))⟩
  | lit a =>
    simp [Term.value, Term.bound, mul_nonneg (abs_nonneg (a:ℝ)) he]
  | plus p q hp hq =>
    simp only [Term.value, Term.bound, Rat.cast_add]
    refine ⟨(abs_add_le ..).trans (add_le_add hp.1 hq.1),
      (abs_add_le ..).trans (add_le_add hp.2.1 hq.2.1), ?_⟩
    rw [add_sub_add_comm, add_mul]
    exact (abs_add_le ..).trans (add_le_add hp.2.2 hq.2.2)
  | times p q hp hq =>
    simp only [Term.value, Term.bound, Rat.cast_mul, Rat.cast_ofNat]
    have hP := (abs_nonneg _).trans hp.1
    have hQ := (abs_nonneg _).trans hq.1
    have double : (p.bound B : ℝ) * q.bound B ≤ 2 * p.bound B * q.bound B := by
      rw [mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg hP hQ) (by norm_num)
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_mul]
      exact (mul_le_mul hp.1 hq.1 (abs_nonneg _) hP).trans double
    · rw [abs_mul]
      exact (mul_le_mul hp.2.1 hq.2.1 (abs_nonneg _) hP).trans double
    · rw [show p.value x * q.value x - p.value y * q.value y =
        p.value x * (q.value x - q.value y) + (p.value x - p.value y) * q.value y by ring]
      apply (abs_add_le ..).trans
      rw [abs_mul, abs_mul]
      refine (add_le_add (mul_le_mul hp.1 hq.2.2 (abs_nonneg _) hP)
        (mul_le_mul hp.2.2 hq.2.1 (abs_nonneg _) (mul_nonneg hP he))).trans ?_
      exact le_of_eq (by ring)

private lemma accepted (B m : ℕ) (P : List (Term n)) (pin : Fin k → Fin n)
    (a : Fin k → ℚ) (z : Fin n → ℤ) :
    z ∈ search B m P pin a ↔ z ∈ grid n B m ∧
    (∀ p ∈ P, |p.value (atGrid m z)| ≤ (p.bound B : ℝ) / (m + 1)) ∧
    ∀ j, |atGrid m z (pin j) - a j| ≤ 2 / (m + 1 : ℝ) := by
  rw [search, Finset.mem_filter]
  refine and_congr_right fun _ => and_congr (forall_congr' fun p => forall_congr' fun _ => ?_)
    (forall_congr' fun j => ?_)
  · rw [← eval_real]
    norm_cast
  · unfold atGrid
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    rfl

private lemma squeeze {u : ℕ → ℝ} {a C : ℝ} {d : ℕ → ℕ}
    (hu : Tendsto u atTop (𝓝 a)) (hd : Tendsto d atTop atTop)
    (h : ∀ l, |u l| ≤ C / (d l + 1 : ℝ)) : a = 0 := by
  have H : Tendsto (fun l => C / (d l + 1 : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, div_eq_mul_inv] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hd).const_mul C
  exact abs_nonpos_iff.mp (le_of_tendsto_of_tendsto' hu.abs H h)

private lemma limitRoot (B : ℕ) (P : List (Term n)) (pin : Fin k → Fin n)
    (a : Fin k → ℝ) (approx : ℕ → Fin k → ℚ)
    (ha : ∀ m j, |(approx m j : ℝ) - a j| ≤ 1 / (m + 1 : ℝ))
    (d : ℕ → ℕ) (hd : Tendsto d atTop atTop) (z : ℕ → Fin n → ℤ)
    (hz : ∀ l, z l ∈ search B (d l) P pin (approx (d l)))
    (x : Fin n → ℝ) (hx : Tendsto (fun l => atGrid (d l) (z l)) atTop (𝓝 x)) :
    x ∈ solutions B P pin a := by
  have H (l : ℕ) := (accepted ..).mp (hz l)
  refine ⟨fun i => le_of_tendsto' (tendsto_pi_nhds.mp hx i).abs
    (fun l => box _ _ (H l).1 i), ?_, ?_⟩
  · intro p hp
    exact squeeze (((value_cont p).tendsto x).comp hx) hd (C := p.bound B)
      (fun l => (H l).2.1 p hp)
  · intro j
    apply sub_eq_zero.mp
    apply squeeze ((tendsto_pi_nhds.mp hx (pin j)).sub_const (a j)) hd (C := 3)
    intro l
    exact (abs_sub_le _ (approx (d l) j : ℝ) _).trans
      ((add_le_add ((H l).2.2 j) (ha _ j)).trans (by rw [← add_div]; norm_num))

end TensorGrid
open TensorGrid

theorem OMA.solution : type_of% @OMA.S_mo_379055.main := by
  intro n k B P pin a approx ha
  constructor
  · rintro m x ⟨hx, hP, hp⟩
    obtain ⟨z, hz, he⟩ := roundPoint B m hx
    refine ⟨z, (accepted ..).mpr ⟨hz, ?_, ?_⟩, he⟩
    · intro p h
      have H := (bounds B (by positivity) (box B m hz) hx he p).2.2
      rwa [hP p h, sub_zero, ← mul_div_assoc, mul_one] at H
    · intro j
      apply (abs_sub_le _ (a j) _).trans
      rw [← hp j, abs_sub_comm (x (pin j))]
      have H := ha m j
      rw [← hp j] at H
      exact (add_le_add (he _) H).trans (by rw [← add_div]; norm_num)
  · intro U hU hsol
    by_contra hn
    obtain ⟨d, hd, bad⟩ := Nat.exists_strictMono_subsequence
      (frequently_atTop'.mp (not_eventually.mp hn))
    push Not at bad
    choose z hz hout using bad
    let y := fun l => atGrid (d l) (z l)
    have inside (l : ℕ) : y l ∈ Icc (fun _ => -(B:ℝ)) (fun _ => (B:ℝ)) := by
      have hh := box B _ ((accepted ..).mp (hz l)).1
      exact ⟨fun i => (abs_le.mp (hh i)).1, fun i => (abs_le.mp (hh i)).2⟩
    obtain ⟨x, _, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq inside
    have root := limitRoot B P pin a approx ha (d ∘ φ)
      (hd.tendsto_atTop.comp hφ.tendsto_atTop) (z ∘ φ) (fun l => hz (φ l)) x hlim
    obtain ⟨l, hl⟩ := (hlim.eventually (hU.eventually_mem (hsol root))).exists
    exact hout (φ l) hl
