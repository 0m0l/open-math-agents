import OMAStatements.S_arxiv_2306_00274
import Mathlib

-- Problem: arxiv-2306.00274
-- Upstream: https://arxiv.org/abs/2306.00274
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_arxiv_2306_00274
open OMA.S_arxiv_2306_00274
open MeasureTheory Finset

private noncomputable def edge (n h : ℕ) : ℝ := (h : ℝ) / 2 ^ n

private theorem edge_mono (n : ℕ) : Monotone (edge n) := by
  intro a b hab
  unfold edge
  exact div_le_div_of_nonneg_right (by exact_mod_cast hab) (by positivity)

private theorem edge_nonneg (n h : ℕ) : 0 ≤ edge n h := by
  unfold edge
  positivity

private theorem edge_le_one (n h : ℕ) (hh : h ≤ 2 ^ n) : edge n h ≤ 1 := by
  unfold edge
  apply (div_le_iff₀ (by positivity)).2
  simpa using (show (h : ℝ) ≤ (2 : ℝ) ^ n by exact_mod_cast hh)

private theorem edge_lt (n h : ℕ) : edge n h < edge n (h+1) := by
  unfold edge
  apply div_lt_div_of_pos_right _ (by positivity)
  exact_mod_cast (Nat.lt_succ_self h)

private theorem edge_even (n h : ℕ) : edge (n+1) (2*h) = edge n h := by
  unfold edge
  push_cast
  rw [pow_succ]
  ring

private theorem edge_bounds (n h : ℕ) (hh : h < 2 ^ n) :
    Set.Icc (edge n h) (edge n (h+1)) ⊆ Set.Icc 0 1 := by
  intro x hx
  exact ⟨(edge_nonneg n h).trans hx.1, hx.2.trans (edge_le_one n (h+1) (by omega))⟩

private theorem dcell_eq (n h m : ℕ) :
    dcell n h m = Set.Ico (edge n h) (edge n (h+1)) ×ˢ
      Set.Ico (edge n m) (edge n (m+1)) := by
  simp [dcell, edge]

private theorem dcell_ne (n h m : ℕ) : (dcell n h m).Nonempty := by
  rw [dcell_eq]
  exact ⟨(edge n h, edge n m), ⟨le_rfl, edge_lt n h⟩, ⟨le_rfl, edge_lt n m⟩⟩

private theorem dcell_sub (n h m : ℕ) (hh : h < 2 ^ n) (hm : m < 2 ^ n) :
    dcell n h m ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc 0 1 := by
  rw [dcell_eq]
  intro x hx
  exact ⟨edge_bounds n h hh ⟨hx.1.1, hx.1.2.le⟩,
    edge_bounds n m hm ⟨hx.2.1, hx.2.2.le⟩⟩

private theorem dcell_refine (n h m : ℕ) :
    dcell (n+1) h m ⊆ dcell n (h/2) (m/2) := by
  rw [dcell_eq, dcell_eq]
  intro x hx
  constructor
  · constructor
    · rw [← edge_even]
      exact (edge_mono _ (show 2 * (h/2) ≤ h by omega)).trans hx.1.1
    · rw [← edge_even]
      exact hx.1.2.trans_le (edge_mono _ (show h+1 ≤ 2*(h/2+1) by omega))
  · constructor
    · rw [← edge_even]
      exact (edge_mono _ (show 2 * (m/2) ≤ m by omega)).trans hx.2.1
    · rw [← edge_even]
      exact hx.2.2.trans_le (edge_mono _ (show m+1 ≤ 2*(m/2+1) by omega))

private theorem mu_bdd (f : ℝ → ℝ → ℝ)
    (hc : ContinuousOn (fun q : ℝ × ℝ => f q.1 q.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hp : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < f x y)
    (n h m : ℕ) (hh : h < 2^n) (hm : m < 2^n) :
    0 < muStar f n h m ∧ BddBelow ((fun q : ℝ × ℝ => f q.1 q.2) '' dcell n h m) := by
  have hk : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hn : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).Nonempty :=
    ⟨(0,0), by simp⟩
  obtain ⟨x, hx, hmin⟩ := hk.exists_isMinOn hn hc
  have hl : ∀ b ∈ (fun q : ℝ × ℝ => f q.1 q.2) '' dcell n h m, f x.1 x.2 ≤ b := by
    rintro b ⟨y, hy, rfl⟩
    exact hmin (dcell_sub n h m hh hm hy)
  exact ⟨(hp x.1 hx.1 x.2 hx.2).trans_le
    (le_csInf ((dcell_ne n h m).image _) hl), ⟨_, hl⟩⟩

private theorem parent_lt (n h : ℕ) (hh : h < 2^(n+1)) : h/2 < 2^n := by
  rw [pow_succ] at hh
  omega

private theorem mu_refine (f : ℝ → ℝ → ℝ)
    (hc : ContinuousOn (fun q : ℝ × ℝ => f q.1 q.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hp : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < f x y)
    (n h m : ℕ) (hh : h < 2^(n+1)) (hm : m < 2^(n+1)) :
    muStar f n (h/2) (m/2) ≤ muStar f (n+1) h m := by
  unfold muStar
  exact csInf_le_csInf (mu_bdd f hc hp n _ _ (parent_lt n h hh) (parent_lt n m hm)).2
    ((dcell_ne _ _ _).image _) (Set.image_mono (dcell_refine n h m))

private theorem cell_eq (ξ : ℝ) (lam : ℝ → ℝ) (n h : ℕ) :
    cellLam ξ lam n h = (1/ξ) * ∫ x in edge n h..edge n (h+1), lam x := by
  simp [cellLam, edge]

private theorem cell_nonneg (ξ : ℝ) (lam : ℝ → ℝ) (hξ : 0 < ξ)
    (hl : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ lam x)
    (n h : ℕ) (hh : h < 2^n) : 0 ≤ cellLam ξ lam n h := by
  rw [cell_eq]
  exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (edge_lt n h).le
    (fun x hx => hl x (edge_bounds n h hh hx)))

private theorem cell_split (ξ : ℝ) (lam : ℝ → ℝ)
    (hi : IntervalIntegrable lam volume 0 1) (n h : ℕ) (hh : h < 2^n) :
    cellLam ξ lam (n+1) (2*h) + cellLam ξ lam (n+1) (2*h+1) = cellLam ξ lam n h := by
  have h₁ : 2*h < 2^(n+1) := by rw [pow_succ]; omega
  have h₂ : 2*h+1 < 2^(n+1) := by rw [pow_succ]; omega
  have integ (k : ℕ) (hk : k < 2^(n+1)) :
      IntervalIntegrable lam volume (edge (n+1) k) (edge (n+1) (k+1)) :=
    hi.mono_set (by
      rw [Set.uIcc_of_le (edge_lt _ _).le, Set.uIcc_of_le zero_le_one]
      exact edge_bounds _ _ hk)
  rw [cell_eq, cell_eq, cell_eq, ← mul_add,
    intervalIntegral.integral_add_adjacent_intervals (integ _ h₁) (integ _ h₂),
    edge_even, show 2*h+1+1 = 2*(h+1) by omega, edge_even]

private theorem sum_pairs (g : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ range (2*N), g i) = ∑ i ∈ range N, (g (2*i) + g (2*i+1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2*(N+1) = 2*N+1+1 by omega, sum_range_succ, sum_range_succ,
      ih, sum_range_succ]
    ring

end OMA.Aux_arxiv_2306_00274

namespace OMA.Aux_arxiv_2306_00274
open OMA.S_arxiv_2306_00274
open MeasureTheory Finset

private noncomputable def refineP (p : ℕ → ℕ → ℝ) (h m : ℕ) : ℝ :=
  p (h/2) (m/2) / 2

private theorem rho_refine (ξ : ℝ) (lam : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (hξ : 0 < ξ) (hi : IntervalIntegrable lam volume 0 1)
    (hl : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ lam x)
    (hc : ContinuousOn (fun q : ℝ × ℝ => f q.1 q.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hp : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < f x y)
    (n : ℕ) (p : ℕ → ℕ → ℝ) (pp : p ∈ P2 ξ lam f n)
    (m : ℕ) (hm : m < 2^(n+1)) :
    rhoM ξ lam f (n+1) (refineP p) m ≤ rhoM ξ lam f n p (m/2) := by
  have hm' := parent_lt n m hm
  have term (h : ℕ) (hh : h < 2^(n+1)) :
      refineP p h m * cellLam ξ lam (n+1) h / (muStar f (n+1) h m / 2^(n+1)) ≤
      p (h/2) (m/2) * cellLam ξ lam (n+1) h / (muStar f n (h/2) (m/2) / 2^n) := by
    have hh' := parent_lt n h hh
    have hpos := (mu_bdd f hc hp n _ _ hh' hm').1
    have hpos' := (mu_bdd f hc hp (n+1) h m hh hm).1
    have hle := mu_refine f hc hp n h m hh hm
    have hn : 0 ≤ p (h/2) (m/2) * cellLam ξ lam (n+1) h :=
      mul_nonneg (pp.1 _ hh' _ hm').1 (cell_nonneg ξ lam hξ hl _ _ hh)
    calc
      _ = p (h/2) (m/2) * cellLam ξ lam (n+1) h / (muStar f (n+1) h m / 2^n) := by
        unfold refineP
        rw [pow_succ]
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_left hn (by positivity)
        (div_le_div_of_nonneg_right hle (by positivity))
  unfold rhoM
  calc
    _ ≤ ∑ h ∈ range (2^(n+1)), p (h/2) (m/2) * cellLam ξ lam (n+1) h /
        (muStar f n (h/2) (m/2) / 2^n) :=
      sum_le_sum (fun h hh => term h (mem_range.mp hh))
    _ = _ := by
      rw [show 2^(n+1) = 2*2^n by rw [pow_succ, mul_comm], sum_pairs]
      apply sum_congr rfl
      intro h hh
      rw [show 2*h/2 = h by omega, show (2*h+1)/2 = h by omega,
        ← add_div, ← mul_add, cell_split ξ lam hi n h (mem_range.mp hh)]

private theorem refine_mem (ξ : ℝ) (lam : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (hξ : 0 < ξ) (hi : IntervalIntegrable lam volume 0 1)
    (hl : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ lam x)
    (hc : ContinuousOn (fun q : ℝ × ℝ => f q.1 q.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hp : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < f x y)
    (n : ℕ) (p : ℕ → ℕ → ℝ) (pp : p ∈ P2 ξ lam f n) :
    refineP p ∈ P2 ξ lam f (n+1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h hh m hm
    have h := pp.1 _ (parent_lt n h hh) _ (parent_lt n m hm)
    dsimp [refineP]
    constructor <;> linarith [h.1, h.2]
  · intro h hh
    rw [show 2^(n+1) = 2*2^n by rw [pow_succ, mul_comm], sum_pairs]
    calc
      _ = ∑ m ∈ range (2^n), p (h/2) m := by
        apply sum_congr rfl
        intro m _
        dsimp [refineP]
        rw [show 2*m/2 = m by omega, show (2*m+1)/2 = m by omega]
        ring
      _ = 1 := pp.2.1 _ (parent_lt n h hh)
  · intro m hm
    exact (rho_refine ξ lam f hξ hi hl hc hp n p pp m hm).trans_lt
      (pp.2.2 _ (parent_lt n m hm))

private noncomputable def cost (ξ : ℝ) (lam : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (n : ℕ) (p : ℕ → ℕ → ℝ) : ℝ :=
  (range (2^n)).sup' (nonempty_range_iff.mpr (by positivity)) (rhoM ξ lam f n p)

private theorem cost_bounds (ξ : ℝ) (lam : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (hξ : 0 < ξ) (hl : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ lam x)
    (hc : ContinuousOn (fun q : ℝ × ℝ => f q.1 q.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hp : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < f x y)
    (n : ℕ) (p : ℕ → ℕ → ℝ) (pp : p ∈ P2 ξ lam f n) :
    0 ≤ cost ξ lam f n p ∧ cost ξ lam f n p < 1 := by
  unfold cost
  constructor
  · have hz : 0 < (2:ℕ)^n := by positivity
    apply le_trans _ (le_sup' (rhoM ξ lam f n p) (mem_range.mpr hz))
    unfold rhoM
    apply sum_nonneg
    intro h hh
    have hh' := mem_range.mp hh
    have hmu := (mu_bdd f hc hp n h 0 hh' hz).1
    have hlam := cell_nonneg ξ lam hξ hl n h hh'
    have hpp := (pp.1 h hh' 0 hz).1
    positivity
  · exact (sup'_lt_iff _).2 (fun m hm => pp.2.2 m (mem_range.mp hm))

private theorem cost_refine (ξ : ℝ) (lam : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (hξ : 0 < ξ) (hi : IntervalIntegrable lam volume 0 1)
    (hl : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ lam x)
    (hc : ContinuousOn (fun q : ℝ × ℝ => f q.1 q.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hp : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < f x y)
    (n : ℕ) (p : ℕ → ℕ → ℝ) (pp : p ∈ P2 ξ lam f n) :
    cost ξ lam f (n+1) (refineP p) ≤ cost ξ lam f n p := by
  unfold cost
  apply sup'_le
  intro m hm
  exact (rho_refine ξ lam f hξ hi hl hc hp n p pp m (mem_range.mp hm)).trans
    (le_sup' _ (mem_range.mpr (parent_lt n m (mem_range.mp hm))))

end OMA.Aux_arxiv_2306_00274

open OMA.S_arxiv_2306_00274 OMA.Aux_arxiv_2306_00274 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_00274.main := by
  classical
  intro ξ lam f hξ hi hl hc hp n
  have bdd (k : ℕ) : BddBelow (cost ξ lam f k '' P2 ξ lam f k) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, pp, rfl⟩
    exact (cost_bounds ξ lam f hξ hl hc hp k p pp).1
  have eq_rho (k : ℕ) : rhoN ξ lam f k =
      if (P2 ξ lam f k).Nonempty then sInf (cost ξ lam f k '' P2 ξ lam f k) else 1 := by
    rfl
  rw [eq_rho, eq_rho]
  split_ifs with hfine hcoarse hcoarse
  · apply le_csInf (hcoarse.image _)
    rintro _ ⟨p, pp, rfl⟩
    exact (csInf_le (bdd _) ⟨refineP p, refine_mem ξ lam f hξ hi hl hc hp n p pp, rfl⟩).trans
      (cost_refine ξ lam f hξ hi hl hc hp n p pp)
  · obtain ⟨p, pp⟩ := hfine
    exact (csInf_le (bdd _) ⟨p, pp, rfl⟩).trans
      (cost_bounds ξ lam f hξ hl hc hp _ p pp).2.le
  · obtain ⟨p, pp⟩ := hcoarse
    exact False.elim (hfine ⟨refineP p, refine_mem ξ lam f hξ hi hl hc hp n p pp⟩)
  · rfl
