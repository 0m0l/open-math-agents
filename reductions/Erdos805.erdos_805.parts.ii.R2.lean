import FormalConjectures.ErdosProblems.«805»
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Analysis.Complex.Exponential

/-! # Reduction by block occupancy for Erdős 805, part ii -/

-- Credit: @bigdegenenergy
namespace OMA.R_Erdos805_erdos_805_parts_ii_R2

open Filter

/-- Number vertices consecutively, with `c` vertices per row and `r` rows per block.
`v.val / c / r` is the block number and `v.val / c` is the global row number.
The numbering by `Fin n` truncates the last block without adding vertices.
Eventually a full block fits, and its capacity covers a whole tested set whose
size exceeds the occupancy threshold. Every completion handles concentrated sets. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    let k := ⌈Real.log n⌉₊
    let r := k ^ 2 / 2
    let c := 4 * k
    let m := ⌊Real.log n ^ 3⌋₊
    let t := (k - 1) * max r c
    t < m ∧ m ≤ r * c ∧ r * c ≤ n ∧
    ∀ (G : SimpleGraph (Fin n)),
      (∀ u v : Fin n, u.val / c / r = v.val / c / r →
        (G.Adj u v ↔ u ≠ v ∧ u.val / c = v.val / c)) →
      ∀ S : Finset (Fin n), S.card = m →
        (∃ b : ℕ, t < (S.filter (fun v => v.val / c / r = b)).card) →
        (∃ C ⊆ S, k ≤ C.card ∧ G.IsClique (C : Set (Fin n))) ∧
        (∃ I ⊆ S, k ≤ I.card ∧ G.IsIndepSet (I : Set (Fin n)))

/-- The open remainder: choose a single completion that works simultaneously for
all tested sets with occupancy at most the threshold in every block. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    let k := ⌈Real.log n⌉₊
    let r := k ^ 2 / 2
    let c := 4 * k
    let m := ⌊Real.log n ^ 3⌋₊
    let t := (k - 1) * max r c
    ∃ G : SimpleGraph (Fin n),
      (∀ u v : Fin n, u.val / c / r = v.val / c / r →
        (G.Adj u v ↔ u ≠ v ∧ u.val / c = v.val / c)) ∧
      ∀ S : Finset (Fin n), S.card = m →
        (∀ b : ℕ, (S.filter (fun v => v.val / c / r = b)).card ≤ t) →
        (∃ C ⊆ S, k ≤ C.card ∧ G.IsClique (C : Set (Fin n))) ∧
        (∃ I ⊆ S, k ≤ I.card ∧ G.IsIndepSet (I : Set (Fin n)))

theorem concentrated {n k r c : ℕ} (hk : 0 < k) (hr : 0 < r) (hc : 0 < c)
    {G : SimpleGraph (Fin n)}
    (hG : ∀ u v : Fin n, u.val / c / r = v.val / c / r →
      (G.Adj u v ↔ u ≠ v ∧ u.val / c = v.val / c))
    (S : Finset (Fin n)) (b : ℕ)
    (hbig : (k - 1) * max r c < (S.filter (fun v => v.val / c / r = b)).card) :
    (∃ C ⊆ S, k ≤ C.card ∧ G.IsClique (C : Set (Fin n))) ∧
    (∃ I ⊆ S, k ≤ I.card ∧ G.IsIndepSet (I : Set (Fin n))) := by
  classical
  let B := S.filter (fun v => v.val / c / r = b)
  let row : Fin n → ℕ := fun v => (v.val / c) % r
  have hb {v : Fin n} (hv : v ∈ B) : v.val / c / r = b :=
    (Finset.mem_filter.mp hv).2
  have sameRow {u v : Fin n} (hu : u ∈ B) (hv : v ∈ B) (he : row u = row v) :
      u.val / c = v.val / c := by
    have hu' := Nat.mod_add_div (u.val / c) r
    have hv' := Nat.mod_add_div (v.val / c) r
    change (u.val / c) % r = (v.val / c) % r at he
    rw [hb hu, he] at hu'
    rw [hb hv] at hv'
    exact hu'.symm.trans hv'
  have rowBound : ∀ j : ℕ, (B.filter (fun v => row v = j)).card ≤ c := by
    intro j
    rw [← Finset.card_range c]
    apply Finset.card_le_card_of_injOn (fun v : Fin n => v.val % c)
    · intro v _
      exact Finset.mem_range.mpr (Nat.mod_lt _ hc)
    · intro u hu v hv he
      have hu' := Finset.mem_filter.mp (Finset.mem_coe.mp hu)
      have hv' := Finset.mem_filter.mp (Finset.mem_coe.mp hv)
      have hq := sameRow hu'.1 hv'.1 (hu'.2.trans hv'.2.symm)
      change u.val % c = v.val % c at he
      apply Fin.ext
      calc
        u.val = u.val % c + c * (u.val / c) := (Nat.mod_add_div _ _).symm
        _ = v.val % c + c * (v.val / c) := by rw [he, hq]
        _ = v.val := Nat.mod_add_div _ _
  have hB : B ⊆ S := Finset.filter_subset _ _
  have hrow : ∀ v ∈ B, row v ∈ Finset.range r := fun v _ =>
    Finset.mem_range.mpr (Nat.mod_lt _ hr)
  have hmul : (Finset.range r).card * (k - 1) < B.card := by
    rw [Finset.card_range, Nat.mul_comm]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (le_max_left r c)) hbig
  obtain ⟨j, -, hj⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hrow hmul
  constructor
  · refine ⟨B.filter (fun v => row v = j), (Finset.filter_subset _ _).trans hB, by omega, ?_⟩
    intro u hu v hv hne
    have hu' := Finset.mem_filter.mp (Finset.mem_coe.mp hu)
    have hv' := Finset.mem_filter.mp (Finset.mem_coe.mp hv)
    exact (hG u v ((hb hu'.1).trans (hb hv'.1).symm)).mpr
      ⟨hne, sameRow hu'.1 hv'.1 (hu'.2.trans hv'.2.symm)⟩
  · have himage : k ≤ (B.image row).card := by
      by_contra! hlt
      have hmaps : ∀ v ∈ B, row v ∈ B.image row := fun v hv => Finset.mem_image_of_mem row hv
      have hmul' : (B.image row).card * c < B.card := calc
        _ ≤ (k - 1) * c := Nat.mul_le_mul_right _ (by omega)
        _ ≤ (k - 1) * max r c := Nat.mul_le_mul_left _ (le_max_right r c)
        _ < B.card := hbig
      obtain ⟨i, -, hi⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hmul'
      exact (not_lt_of_ge (rowBound i)) hi
    have hsurj : (B : Set (Fin n)).SurjOn row (B.image row : Set ℕ) := by
      intro i hi
      obtain ⟨v, hv, he⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hi)
      exact ⟨v, hv, he⟩
    obtain ⟨I, hIB, hinj, hI⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ _ hsurj
    have hcard := Finset.card_image_of_injOn hinj
    rw [hI] at hcard
    refine ⟨I, fun v hv => hB (hIB hv), hcard ▸ himage, ?_⟩
    intro u hu v hv hne hadj
    have hu' := hIB hu
    have hv' := hIB hv
    have hq := ((hG u v ((hb hu').trans (hb hv').symm)).mp hadj).2
    exact hne (hinj hu hv (congrArg (fun w : ℕ => w % r) hq))

theorem block_concentrated : H1 := by
  unfold H1
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (400 : ℝ), eventually_ge_atTop (1 : ℕ)] with n hn hnpos
  dsimp only
  let x := Real.log (n : ℝ)
  let k := ⌈x⌉₊
  let r := k ^ 2 / 2
  let c := 4 * k
  let t := (k - 1) * max r c
  change 400 ≤ x at hn
  have hx : 0 ≤ x := by linarith
  have hxk : x ≤ (k : ℝ) := Nat.le_ceil x
  have hk : 10 ≤ k := by
    exact_mod_cast (show (10 : ℝ) ≤ (k : ℝ) by linarith)
  have hr : 0 < r := by
    have hsq : 10 ^ 2 ≤ k ^ 2 := by gcongr
    dsimp [r]
    omega
  have hupper : (k : ℝ) ≤ (6 / 5 : ℝ) * x := by
    linarith [Nat.ceil_lt_add_one hx]
  have hdiv : 2 * r ≤ k ^ 2 ∧ k ^ 2 ≤ 2 * r + 1 := by
    dsimp [r]
    omega
  have hrUpper : 2 * (r : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hdiv.1
  have hrLower : (k : ℝ) ^ 2 ≤ 2 * (r : ℝ) + 1 := by exact_mod_cast hdiv.2
  have hcReal : (c : ℝ) = 4 * (k : ℝ) := by simp [c]
  have hsqUpper : (k : ℝ) ^ 2 ≤ ((6 / 5 : ℝ) * x) ^ 2 := by gcongr
  have hxSq : 400 * x ≤ x ^ 2 := by nlinarith [mul_nonneg hx (sub_nonneg.mpr hn)]
  have hmax : (↑(max r c) : ℝ) ≤ 3 / 4 * x ^ 2 := by
    rw [Nat.cast_max, max_le_iff]
    constructor
    · nlinarith only [hrUpper, hsqUpper, sq_nonneg x]
    · linarith only [hcReal, hupper, hxSq, hx]
  have hprev : ((k - 1 : ℕ) : ℝ) ≤ x := by
    rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
    linarith [Nat.ceil_lt_add_one hx]
  have ht : (t : ℝ) ≤ 3 / 4 * x ^ 3 := by
    calc
      (t : ℝ) = ((k - 1 : ℕ) : ℝ) * (↑(max r c) : ℝ) := Nat.cast_mul _ _
      _ ≤ x * (3 / 4 * x ^ 2) := by gcongr
      _ = _ := by ring
  have hlarge : (4 : ℝ) ≤ x ^ 3 := by
    have : (400 : ℝ) ^ 3 ≤ x ^ 3 := by gcongr
    linarith
  have hstrict : t < ⌊x ^ 3⌋₊ := by
    apply Nat.lt_iff_add_one_le.mpr
    apply (Nat.le_floor_iff (pow_nonneg hx _)).mpr
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hcapacity : ⌊x ^ 3⌋₊ ≤ r * c := by
    apply Nat.floor_le_of_le
    have hsq : (2 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (400 : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by gcongr; exact hn.trans hxk
      linarith
    have hs : (k : ℝ) ^ 2 ≤ 4 * (r : ℝ) := by linarith only [hsq, hrLower]
    calc
      x ^ 3 ≤ (k : ℝ) ^ 3 := by gcongr
      _ = (k : ℝ) ^ 2 * (k : ℝ) := by ring
      _ ≤ (4 * (r : ℝ)) * (k : ℝ) := by gcongr
      _ = (↑(r * c) : ℝ) := by rw [Nat.cast_mul, hcReal]; ring
  have hfitsReal : (↑(r * c) : ℝ) ≤ (n : ℝ) := by
    have hcube : (k : ℝ) ^ 3 ≤ (2 * x) ^ 3 := by
      gcongr
      linarith only [hupper, hx]
    have hexp : x ^ 4 / (Nat.factorial 4 : ℝ) ≤ Real.exp x := by
      apply Real.pow_div_factorial_le_exp <;> assumption
    norm_num [Nat.factorial] at hexp
    have hxexp : Real.exp x = (n : ℝ) := by
      exact Real.exp_log (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hnpos))
    calc
      (↑(r * c) : ℝ) = (2 * (r : ℝ)) * (2 * (k : ℝ)) := by
        rw [Nat.cast_mul, hcReal]
        ring
      _ ≤ (k : ℝ) ^ 2 * (2 * (k : ℝ)) := by gcongr
      _ = 2 * (k : ℝ) ^ 3 := by ring
      _ ≤ 2 * (2 * x) ^ 3 := by gcongr
      _ ≤ x ^ 4 / 24 := by
        have hprod := mul_nonneg (pow_nonneg hx 3) (show 0 ≤ x - 384 by linarith)
        nlinarith only [hprod]
      _ ≤ Real.exp x := hexp
      _ = (n : ℝ) := hxexp
  have hfits : r * c ≤ n := by exact_mod_cast hfitsReal
  refine ⟨hstrict, hcapacity, hfits, ?_⟩
  intro G hG S _ hS
  obtain ⟨b, hb⟩ := hS
  exact concentrated (show 0 < k by omega) hr (show 0 < c by dsimp [c]; omega) hG S b hb

theorem main : H1 → H2 → type_of% @Erdos805.erdos_805.parts.ii := by
  intro h₁ h₂
  unfold H1 at h₁
  unfold H2 at h₂
  unfold Erdos805.HasRamseyGraphs
  filter_upwards [h₁, h₂] with n hcon hdisp
  obtain ⟨G, hG, hdisp⟩ := hdisp
  refine ⟨G, ?_⟩
  intro S hS
  by_cases h : ∃ b : ℕ, (⌈Real.log n⌉₊ - 1) * max (⌈Real.log n⌉₊ ^ 2 / 2)
      (4 * ⌈Real.log n⌉₊) < (S.filter (fun v =>
        v.val / (4 * ⌈Real.log n⌉₊) / (⌈Real.log n⌉₊ ^ 2 / 2) = b)).card
  · exact hcon.2.2.2 G hG S hS h
  · exact hdisp S hS (fun b => le_of_not_gt (fun hb => h ⟨b, hb⟩))

end OMA.R_Erdos805_erdos_805_parts_ii_R2
