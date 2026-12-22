import OMAReductions.R_oeis_a051602_R1
import Mathlib

/-!
Bounded order-preserving Freiman model. Sort `A` as `s 0 < ... < s m'`. The unknowns `y i`
(the new value of `s i`) must satisfy integer linear constraints with coefficients of absolute
value at most two: `y a + y b = y c + y d` whenever `s a + s b = s c + s d`, `y 0 = 0`, and
`y (i+1) - y i ≥ 1`. A scaled copy of `s` is feasible and the system contains no line, so
moving a feasible point until its tight rows have trivial kernel gives a vertex; `m` of those
rows form an invertible integer matrix. By Cramer's rule `det · y` is integral with entries
`det` of matrices with entries in `[-2, 2]`, hence at most `m! 2^m ≤ (2n)! 2^(2n)`.
-/

open Matrix Finset

namespace OMA.P_oeis_a051602_R1_H1

/-- Inside a polyhedron with no lines, move a feasible point until its tight rows have trivial
common kernel (a vertex). Each move keeps the old tight rows tight and makes one more tight. -/
theorem fm_vertex {ι : Type} [Fintype ι] {m : ℕ} (r : ι → Fin m → ℝ) (c : ι → ℝ)
    (hline : ∀ d : Fin m → ℝ, (∀ k, r k ⬝ᵥ d = 0) → d = 0) :
    ∀ N : ℕ, ∀ y : Fin m → ℝ, (∀ k, c k ≤ r k ⬝ᵥ y) →
      Fintype.card ι - (univ.filter fun k => r k ⬝ᵥ y = c k).card ≤ N →
      ∃ z : Fin m → ℝ, (∀ k, c k ≤ r k ⬝ᵥ z) ∧
        ∀ d : Fin m → ℝ, (∀ k, r k ⬝ᵥ z = c k → r k ⬝ᵥ d = 0) → d = 0 := by
  classical
  intro N
  induction N with
  | zero =>
    intro y hy hN
    refine ⟨y, hy, fun d hd => hline d fun k => hd k ?_⟩
    have hle := Finset.card_le_univ (univ.filter fun k => r k ⬝ᵥ y = c k)
    have hall : (univ.filter fun k => r k ⬝ᵥ y = c k) = univ :=
      Finset.eq_univ_of_card _ (by omega)
    have hk : k ∈ (univ.filter fun k => r k ⬝ᵥ y = c k) := by
      rw [hall]
      exact Finset.mem_univ k
    exact (Finset.mem_filter.mp hk).2
  | succ N ih =>
    intro y hy hN
    by_cases hv : ∀ d : Fin m → ℝ, (∀ k, r k ⬝ᵥ y = c k → r k ⬝ᵥ d = 0) → d = 0
    · exact ⟨y, hy, hv⟩
    push Not at hv
    obtain ⟨d0, hd0, hne⟩ := hv
    have hex : ∃ k, r k ⬝ᵥ d0 ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (hline d0 h)
    obtain ⟨d, hdt, hneg⟩ : ∃ d : Fin m → ℝ, (∀ k, r k ⬝ᵥ y = c k → r k ⬝ᵥ d = 0) ∧
        ∃ k, r k ⬝ᵥ d < 0 := by
      obtain ⟨k, hk⟩ := hex
      rcases lt_or_gt_of_ne hk with h | h
      · exact ⟨d0, hd0, k, h⟩
      · refine ⟨-d0, fun k' hk' => by rw [dotProduct_neg, hd0 k' hk', neg_zero], k, ?_⟩
        rw [dotProduct_neg]
        linarith
    have hKne : (univ.filter fun k => r k ⬝ᵥ d < 0).Nonempty := by
      obtain ⟨k, hk⟩ := hneg
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
    obtain ⟨k0, hk0K, hk0min⟩ := Finset.exists_min_image _
      (fun k => (r k ⬝ᵥ y - c k) / (-(r k ⬝ᵥ d))) hKne
    have hk0neg : r k0 ⬝ᵥ d < 0 := (Finset.mem_filter.mp hk0K).2
    set t := (r k0 ⬝ᵥ y - c k0) / (-(r k0 ⬝ᵥ d)) with ht
    have ht0 : 0 ≤ t := div_nonneg (by linarith [hy k0]) (by linarith)
    have hrz : ∀ k, r k ⬝ᵥ (y + t • d) = r k ⬝ᵥ y + t * (r k ⬝ᵥ d) := fun k => by
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hzf : ∀ k, c k ≤ r k ⬝ᵥ (y + t • d) := by
      intro k
      rw [hrz]
      by_cases hk : r k ⬝ᵥ d < 0
      · have h1 := hk0min k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
        rw [le_div_iff₀ (by linarith), mul_neg] at h1
        linarith
      · push Not at hk
        have := mul_nonneg ht0 hk
        linarith [hy k]
    apply ih (y + t • d) hzf
    have hsub : (univ.filter fun k => r k ⬝ᵥ y = c k) ⊂
        (univ.filter fun k => r k ⬝ᵥ (y + t • d) = c k) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨k0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have hb : -(r k0 ⬝ᵥ d) ≠ 0 := (by linarith : (0 : ℝ) < -(r k0 ⬝ᵥ d)).ne'
          have htd : t * (r k0 ⬝ᵥ d) = -(r k0 ⬝ᵥ y - c k0) := by
            rw [ht, div_mul_eq_mul_div, div_eq_iff hb]
            ring
          rw [hrz, htd]
          ring
        · intro hmem
          have := hdt k0 (Finset.mem_filter.mp hmem).2
          linarith
      · intro k hk
        have hk' := (Finset.mem_filter.mp hk).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hrz, hdt k hk', mul_zero, add_zero, hk']
    have h1 := Finset.card_lt_card hsub
    have h2 := Finset.card_le_univ (univ.filter fun k => r k ⬝ᵥ (y + t • d) = c k)
    omega

/-- If the rows satisfying `P` have trivial common kernel, some `m` of them form an invertible
square matrix. -/
theorem fm_square {ι : Type} [Fintype ι] {m : ℕ} (r : ι → Fin m → ℝ) (P : ι → Prop)
    (h : ∀ d : Fin m → ℝ, (∀ k, P k → r k ⬝ᵥ d = 0) → d = 0) :
    ∃ g : Fin m → ι, (∀ i, P (g i)) ∧ (Matrix.of fun i j => r (g i) j).det ≠ 0 := by
  classical
  let A : Matrix {k // P k} (Fin m) ℝ := Matrix.of fun k j => r k.1 j
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro d hd
    apply h d
    intro k hk
    have := congrFun hd ⟨k, hk⟩
    simpa [A, Matrix.mulVec, dotProduct] using this
  have hrank : A.rank = m := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℝ A.row
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = m := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli]
    unfold Set.finrank
    rw [hsp, ← Matrix.rank_eq_finrank_span_row, hrank]
  let e : Fin m ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i => (a (e i)).1, fun i => (a (e i)).2, ?_⟩
  have hli' : LinearIndependent ℝ (Matrix.of fun i j => r (a (e i)).1 j).row :=
    hli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hli')).ne_zero

theorem fm_cast_det {m : ℕ} (N : Matrix (Fin m) (Fin m) ℤ) :
    (N.map (Int.cast : ℤ → ℝ)).det = (N.det : ℝ) := by
  have := (Int.castRingHom ℝ).map_det N
  simpa [RingHom.mapMatrix_apply] using this.symm

theorem fm_cramer {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (b : Fin m → ℤ) (y : Fin m → ℝ)
    (hdet : M.det ≠ 0) (hy : ∀ i, ∑ j, (M i j : ℝ) * y j = b i) (i : Fin m) :
    (M.det : ℝ) * y i = ((M.updateCol i b).det : ℝ) := by
  have hdet' : (M.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    rw [fm_cast_det]
    exact_mod_cast hdet
  have hMy : M.map (Int.cast : ℤ → ℝ) *ᵥ y = fun i => (b i : ℝ) :=
    funext fun i => by simpa [Matrix.mulVec, dotProduct] using hy i
  have key : (M.map (Int.cast : ℤ → ℝ)).det • y =
      cramer (M.map (Int.cast : ℤ → ℝ)) (fun i => (b i : ℝ)) := by
    have h0 : M.map (Int.cast : ℤ → ℝ) *ᵥ ((M.map (Int.cast : ℤ → ℝ)).det • y -
        cramer (M.map (Int.cast : ℤ → ℝ)) (fun i => (b i : ℝ))) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hMy, Matrix.mulVec_cramer, sub_self]
    exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hdet' h0)
  have hi := congrFun key i
  rw [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] at hi
  have hupd : (M.map (Int.cast : ℤ → ℝ)).updateCol i (fun i => (b i : ℝ)) =
      (M.updateCol i b).map (Int.cast : ℤ → ℝ) := by
    ext p q
    simp only [Matrix.updateCol_apply, Matrix.map_apply]
    split_ifs <;> rfl
  rw [hupd, fm_cast_det, fm_cast_det] at hi
  exact hi

theorem fm_bound {m : ℕ} (N : Matrix (Fin m) (Fin m) ℤ) (h : ∀ i j, |N i j| ≤ 2) :
    N.det.natAbs ≤ m.factorial * 2 ^ m := by
  have hle := Matrix.det_le (abv := AbsoluteValue.abs) (x := (2 : ℤ))
    (fun i j => by simpa using h i j)
  simp only [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at hle
  have h2 : (N.det.natAbs : ℤ) ≤ ((m.factorial * 2 ^ m : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]
    push_cast
    exact hle
  exact_mod_cast h2

def fmE {m : ℕ} (a : Fin m) (j : Fin m) : ℤ := if j = a then 1 else 0

theorem fmE_cases {m : ℕ} (a j : Fin m) : fmE a j = 0 ∨ fmE a j = 1 := by
  unfold fmE
  split_ifs <;> simp

theorem fmE_dot {m : ℕ} (a : Fin m) (y : Fin m → ℝ) :
    ∑ j, ((fmE a j : ℤ) : ℝ) * y j = y a := by
  simp [fmE]

abbrev FmIdx (m' : ℕ) :=
  (Fin (m' + 1) × Fin (m' + 1) × Fin (m' + 1) × Fin (m' + 1)) ⊕ (Bool ⊕ Fin m')

noncomputable def fmR {m' : ℕ} (s : Fin (m' + 1) → ℝ) : FmIdx m' → Fin (m' + 1) → ℤ
  | Sum.inl (a, b, c, d) => fun j =>
      if s a + s b = s c + s d then fmE a j + fmE b j - fmE c j - fmE d j else 0
  | Sum.inr (Sum.inl true) => fun j => fmE 0 j
  | Sum.inr (Sum.inl false) => fun j => -fmE 0 j
  | Sum.inr (Sum.inr i) => fun j => fmE i.succ j - fmE i.castSucc j

def fmC {m' : ℕ} : FmIdx m' → ℤ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr _) => 1

noncomputable def fmr {m' : ℕ} (s : Fin (m' + 1) → ℝ) (k : FmIdx m') : Fin (m' + 1) → ℝ :=
  fun j => ((fmR s k j : ℤ) : ℝ)

noncomputable def fmc {m' : ℕ} (k : FmIdx m') : ℝ := ((fmC k : ℤ) : ℝ)

theorem fm_dot_quad {m' : ℕ} (s y : Fin (m' + 1) → ℝ) (a b c d : Fin (m' + 1)) :
    fmr s (Sum.inl (a, b, c, d)) ⬝ᵥ y =
      if s a + s b = s c + s d then y a + y b - y c - y d else 0 := by
  by_cases h : s a + s b = s c + s d
  · simp [fmr, dotProduct, fmR, h, add_mul, sub_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, fmE_dot]
  · simp [fmr, dotProduct, fmR, h]

theorem fm_dot_z1 {m' : ℕ} (s y : Fin (m' + 1) → ℝ) :
    fmr s (Sum.inr (Sum.inl true)) ⬝ᵥ y = y 0 := by
  simp [fmr, dotProduct, fmR, fmE_dot]

theorem fm_dot_z2 {m' : ℕ} (s y : Fin (m' + 1) → ℝ) :
    fmr s (Sum.inr (Sum.inl false)) ⬝ᵥ y = -y 0 := by
  simp [fmr, dotProduct, fmR, fmE_dot, Finset.sum_neg_distrib]

theorem fm_dot_gap {m' : ℕ} (s y : Fin (m' + 1) → ℝ) (i : Fin m') :
    fmr s (Sum.inr (Sum.inr i)) ⬝ᵥ y = y i.succ - y i.castSucc := by
  simp [fmr, dotProduct, fmR, sub_mul, Finset.sum_sub_distrib, fmE_dot]

theorem fm_c_quad {m' : ℕ} (q : Fin (m' + 1) × Fin (m' + 1) × Fin (m' + 1) × Fin (m' + 1)) :
    fmc (m' := m') (Sum.inl q) = 0 := by simp [fmc, fmC]

theorem fm_c_z {m' : ℕ} (σ : Bool) : fmc (m' := m') (Sum.inr (Sum.inl σ)) = 0 := by
  simp [fmc, fmC]

theorem fm_c_gap {m' : ℕ} (i : Fin m') : fmc (m' := m') (Sum.inr (Sum.inr i)) = 1 := by
  simp [fmc, fmC]

theorem fm_R_bound {m' : ℕ} (s : Fin (m' + 1) → ℝ) (k : FmIdx m') (j : Fin (m' + 1)) :
    |fmR s k j| ≤ 2 := by
  rcases k with ⟨a, b, c, d⟩ | (σ | i)
  · simp only [fmR]
    split_ifs
    · rcases fmE_cases a j with h1 | h1 <;> rcases fmE_cases b j with h2 | h2 <;>
        rcases fmE_cases c j with h3 | h3 <;> rcases fmE_cases d j with h4 | h4 <;>
        (rw [h1, h2, h3, h4]; norm_num)
    · norm_num
  · cases σ <;> simp only [fmR] <;> rcases fmE_cases 0 j with h | h <;> rw [h] <;> norm_num
  · simp only [fmR]
    rcases fmE_cases i.succ j with h1 | h1 <;> rcases fmE_cases i.castSucc j with h2 | h2 <;>
      (rw [h1, h2]; norm_num)

theorem fm_C_bound {m' : ℕ} (k : FmIdx m') : |fmC k| ≤ 2 := by
  rcases k with _ | (_ | _) <;> simp [fmC]

theorem fm_main (n : ℕ) (A : Finset ℝ) (hA : A.card ≤ 2 * n) : ∃ f : ℝ → ℝ,
    StrictMonoOn f (A : Set ℝ) ∧
    (∀ x ∈ A, f x ∈ (Finset.range ((2 * n).factorial * 2 ^ (2 * n) + 1)).image
      (Nat.cast : ℕ → ℝ)) ∧
    ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d → f a + f b = f c + f d := by
  classical
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos
  · rw [Finset.card_eq_zero] at h0
    subst h0
    exact ⟨fun _ => 0, fun x hx => by simp at hx, fun x hx => by simp at hx,
      fun a ha => by simp at ha⟩
  obtain ⟨m', hm'⟩ : ∃ m', A.card = m' + 1 := ⟨A.card - 1, by omega⟩
  have hsA : ∀ x ∈ A, ∃ i, A.orderEmbOfFin hm' i = x := by
    intro x hx
    have : x ∈ Set.range (A.orderEmbOfFin hm') := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    exact this
  set s := A.orderEmbOfFin hm' with hs
  have hgap : ∀ i : Fin m', 0 < s i.succ - s i.castSucc := fun i =>
    sub_pos.mpr (s.strictMono (Fin.castSucc_lt_succ (i := i)))
  set t : ℝ := ∑ i : Fin m', (s i.succ - s i.castSucc)⁻¹ with ht
  have ht1 : ∀ i : Fin m', 1 ≤ t * (s i.succ - s i.castSucc) := by
    intro i
    have hle : (s i.succ - s i.castSucc)⁻¹ ≤ t :=
      Finset.single_le_sum (f := fun i : Fin m' => (s i.succ - s i.castSucc)⁻¹)
        (fun j _ => (inv_pos.mpr (hgap j)).le) (Finset.mem_univ i)
    calc (1 : ℝ) = (s i.succ - s i.castSucc)⁻¹ * (s i.succ - s i.castSucc) :=
          (inv_mul_cancel₀ (hgap i).ne').symm
      _ ≤ t * (s i.succ - s i.castSucc) := mul_le_mul_of_nonneg_right hle (hgap i).le
  let y0 : Fin (m' + 1) → ℝ := fun j => t * (s j - s 0)
  have hy0 : ∀ k, fmc k ≤ fmr s k ⬝ᵥ y0 := by
    intro k
    rcases k with ⟨a, b, c, d⟩ | (σ | i)
    · rw [fm_dot_quad, fm_c_quad]
      split_ifs with h
      · have e : y0 a + y0 b - y0 c - y0 d = 0 := by
          simp only [y0]
          linear_combination t * h
        rw [e]
      · exact le_rfl
    · cases σ
      · rw [fm_dot_z2, fm_c_z]
        simp [y0]
      · rw [fm_dot_z1, fm_c_z]
        simp [y0]
    · rw [fm_dot_gap, fm_c_gap]
      have := ht1 i
      simp only [y0]
      linarith
  have hline : ∀ d : Fin (m' + 1) → ℝ, (∀ k, fmr s k ⬝ᵥ d = 0) → d = 0 := by
    intro d hd
    have h0 : d 0 = 0 := by
      have := hd (Sum.inr (Sum.inl true))
      rwa [fm_dot_z1] at this
    have hs' : ∀ i : Fin m', d i.succ = d i.castSucc := fun i => by
      have := hd (Sum.inr (Sum.inr i))
      rw [fm_dot_gap] at this
      linarith
    funext j
    simp only [Pi.zero_apply]
    induction j using Fin.induction with
    | zero => exact h0
    | succ i ih => rw [hs' i, ih]
  obtain ⟨z, hz, hzt⟩ := fm_vertex (fmr s) fmc hline (Fintype.card (FmIdx m')) y0 hy0
    (Nat.sub_le _ _)
  obtain ⟨g, hg, hdet⟩ := fm_square (fmr s) (fun k => fmr s k ⬝ᵥ z = fmc k) hzt
  let M : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℤ := Matrix.of fun i j => fmR s (g i) j
  let bv : Fin (m' + 1) → ℤ := fun i => fmC (g i)
  have hMdet : M.det ≠ 0 := by
    intro h0
    apply hdet
    have hmap : (Matrix.of fun i j => fmr s (g i) j) = M.map (Int.cast : ℤ → ℝ) := by
      ext i j
      simp [M, fmr]
    rw [hmap, fm_cast_det, h0, Int.cast_zero]
  have hMy : ∀ i, ∑ j, (M i j : ℝ) * z j = bv i := fun i => by
    have := hg i
    simpa [M, bv, fmr, fmc, dotProduct] using this
  have hcr : ∀ i, (M.det : ℝ) * z i = ((M.updateCol i bv).det : ℝ) :=
    fun i => fm_cramer M bv z hMdet hMy i
  have hz0 : z 0 = 0 := by
    have h1 := hz (Sum.inr (Sum.inl true))
    have h2 := hz (Sum.inr (Sum.inl false))
    rw [fm_dot_z1, fm_c_z] at h1
    rw [fm_dot_z2, fm_c_z] at h2
    linarith
  have hzgap : ∀ i : Fin m', z i.castSucc < z i.succ := by
    intro i
    have h1 := hz (Sum.inr (Sum.inr i))
    rw [fm_dot_gap, fm_c_gap] at h1
    linarith
  have hzmono : StrictMono z := Fin.strictMono_iff_lt_succ.mpr hzgap
  have hznn : ∀ i, 0 ≤ z i := fun i => by
    have := hzmono.monotone (Fin.zero_le i)
    rwa [hz0] at this
  set D : ℝ := |(M.det : ℝ)| with hD
  have hDpos : 0 < D := abs_pos.mpr (by exact_mod_cast hMdet)
  have hf : ∀ i, (D * ∑ j, if s j = s i then z j else 0) = D * z i := by
    intro i
    simp
  refine ⟨fun x => D * ∑ j, if s j = x then z j else 0, ?_, ?_, ?_⟩
  · intro x hx x' hx' hlt
    obtain ⟨i, rfl⟩ := hsA x hx
    obtain ⟨j, rfl⟩ := hsA x' hx'
    simp only [hf]
    exact mul_lt_mul_of_pos_left (hzmono (s.lt_iff_lt.mp hlt)) hDpos
  · intro x hx
    obtain ⟨i, rfl⟩ := hsA x hx
    rw [Finset.mem_image]
    refine ⟨((M.updateCol i bv).det).natAbs, Finset.mem_range.mpr ?_, ?_⟩
    · have hb := fm_bound (M.updateCol i bv) (fun p q => by
        rw [Matrix.updateCol_apply]
        split_ifs
        · exact fm_C_bound _
        · exact fm_R_bound _ _ _)
      have h1 : (m' + 1).factorial ≤ (2 * n).factorial := Nat.factorial_le (by omega)
      have h2 : 2 ^ (m' + 1) ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact Nat.lt_succ_of_le (hb.trans (Nat.mul_le_mul h1 h2))
    · simp only [hf]
      rw [Nat.cast_natAbs, Int.cast_abs, ← hcr i, abs_mul, abs_of_nonneg (hznn i)]
  · intro a ha b hb c hc d hd habcd
    obtain ⟨i1, rfl⟩ := hsA a ha
    obtain ⟨i2, rfl⟩ := hsA b hb
    obtain ⟨i3, rfl⟩ := hsA c hc
    obtain ⟨i4, rfl⟩ := hsA d hd
    have h1 := hz (Sum.inl (i1, i2, i3, i4))
    have h2 := hz (Sum.inl (i3, i4, i1, i2))
    rw [fm_dot_quad, fm_c_quad, if_pos habcd] at h1
    rw [fm_dot_quad, fm_c_quad, if_pos habcd.symm] at h2
    simp only [hf]
    have heq : z i1 + z i2 = z i3 + z i4 := by linarith
    linear_combination D * heq

end OMA.P_oeis_a051602_R1_H1

theorem OMA.solution : OMA.R_oeis_a051602_R1.H1 := by
  intro n A hA
  exact OMA.P_oeis_a051602_R1_H1.fm_main n A hA
