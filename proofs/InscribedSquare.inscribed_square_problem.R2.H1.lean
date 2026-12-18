import OMAReductions.R_InscribedSquare_inscribed_square_problem_R2
import Mathlib

/-!
Draft proof of R2.H1 (Jordan Curve Interior Existence):
Part 1: 2D Sperner's Lemma (ZMod 2) -> 2D Brouwer Fixed Point Theorem -> Crossbar Lemma.
Part 2: Complex logarithm lifting on convex compact sets + Tietze -> No Jordan arc separates C.
-/

namespace R2H1

open Filter Metric Set Topology
open scoped EuclideanGeometry

/- ### Part 1: 2D Sperner's Lemma, 2D Brouwer, and Crossbar Lemma -/

def door (a b : Fin 3) : ZMod 2 :=
  if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 1 else 0

lemma door_comm (a b : Fin 3) : door a b = door b a := by
  fin_cases a <;> fin_cases b <;> decide

lemma door_eq_zero_of_ne_zero {a b : Fin 3} (ha : a ≠ 0) (hb : b ≠ 0) : door a b = 0 := by
  fin_cases a <;> fin_cases b <;> simp_all [door]

lemma door_eq_zero_of_ne_one {a b : Fin 3} (ha : a ≠ 1) (hb : b ≠ 1) : door a b = 0 := by
  fin_cases a <;> fin_cases b <;> simp_all [door]

def isRainbow (a b c : Fin 3) : ZMod 2 :=
  if ({a, b, c} : Finset (Fin 3)) = Finset.univ then 1 else 0

lemma tri_door_sum (a b c : Fin 3) :
    door a b + door b c + door c a = isRainbow a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

lemma hyp_doors_sum : ∀ (n : ℕ) (f : ℕ → Fin 3),
    (∀ k ≤ n, f k ≠ 2) →
    (∑ k ∈ Finset.range n, door (f k) (f (k + 1))) = if f 0 = f n then 0 else 1 := by
  intro n
  induction n with
  | zero => intro f _; simp
  | succ n ih =>
    intro f hno
    rw [Finset.sum_range_succ, ih f (fun k hk => hno k (Nat.le_succ_of_le hk))]
    have h0 := hno 0 (Nat.zero_le _)
    have hn := hno n (Nat.le_succ _)
    have hns := hno (n + 1) (le_refl _)
    generalize h0' : f 0 = a0 at h0 ⊢
    generalize hn' : f n = an at hn ⊢
    generalize hns' : f (n + 1) = ans at hns ⊢
    fin_cases a0 <;> fin_cases an <;> fin_cases ans <;> simp_all [door] <;> decide

/-- 2D Sperner's Lemma on the triangulated N-grid simplex `{(i, j) | i + j ≤ N}`. -/
theorem sperner_2d {N : ℕ} (_hN : 0 < N) (c : ℕ → ℕ → Fin 3)
    (hleft : ∀ j ≤ N, c 0 j ≠ 0)
    (hbot : ∀ i ≤ N, c i 0 ≠ 1)
    (hhyp : ∀ i j, i + j = N → c i j ≠ 2) :
    (∃ i j, i + j < N ∧ ({c i j, c (i + 1) j, c i (j + 1)} : Finset (Fin 3)) = Finset.univ) ∨
    (∃ i j, i + j + 2 ≤ N ∧
      ({c (i + 1) (j + 1), c (i + 1) j, c i (j + 1)} : Finset (Fin 3)) = Finset.univ) := by
  let S_lo : Finset (ℕ × ℕ) :=
    (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N)
  let S_hi : Finset (ℕ × ℕ) :=
    (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 + 2 ≤ N)
  let H (p : ℕ × ℕ) : ZMod 2 := door (c p.1 p.2) (c (p.1 + 1) p.2)
  let V (p : ℕ × ℕ) : ZMod 2 := door (c p.1 p.2) (c p.1 (p.2 + 1))
  let D (p : ℕ × ℕ) : ZMod 2 := door (c (p.1 + 1) p.2) (c p.1 (p.2 + 1))
  have hH_sum : (∑ p ∈ S_lo, H p) + (∑ p ∈ S_hi, H (p.1, p.2 + 1)) = 0 := by
    have hshift : (∑ p ∈ S_hi, H (p.1, p.2 + 1)) =
        ∑ p ∈ S_lo.filter (fun p => 0 < p.2), H p := by
      refine Finset.sum_nbij (fun p => (p.1, p.2 + 1)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro ⟨i, j⟩ hp
        simp only [S_hi, S_lo, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
        omega
      · intro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (Nat.succ.inj h.2)
      · intro ⟨i, j⟩ hp
        simp only [Finset.mem_coe, S_lo, S_hi, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range, Set.mem_image] at hp ⊢
        refine ⟨(i, j - 1), ?_, Prod.ext rfl (by dsimp; omega)⟩
        omega
    rw [hshift]
    have hsplit : ∑ p ∈ S_lo, H p =
        (∑ p ∈ S_lo.filter (fun p => 0 < p.2), H p) +
        (∑ p ∈ S_lo.filter (fun p => ¬ 0 < p.2), H p) :=
      (Finset.sum_filter_add_sum_filter_not S_lo (fun p => 0 < p.2) H).symm
    rw [hsplit, add_right_comm, zmod2_add_self, zero_add]
    refine Finset.sum_eq_zero fun ⟨i, j⟩ hp => ?_
    simp only [S_lo, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    have hj : j = 0 := by omega
    subst hj
    exact door_eq_zero_of_ne_one (hbot i (by omega)) (hbot (i + 1) (by omega))
  have hV_sum : (∑ p ∈ S_lo, V p) + (∑ p ∈ S_hi, V (p.1 + 1, p.2)) = 0 := by
    have hshift : (∑ p ∈ S_hi, V (p.1 + 1, p.2)) =
        ∑ p ∈ S_lo.filter (fun p => 0 < p.1), V p := by
      refine Finset.sum_nbij (fun p => (p.1 + 1, p.2)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro ⟨i, j⟩ hp
        simp only [S_hi, S_lo, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
        omega
      · intro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Nat.succ.inj h.1) h.2
      · intro ⟨i, j⟩ hp
        simp only [Finset.mem_coe, S_lo, S_hi, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range, Set.mem_image] at hp ⊢
        refine ⟨(i - 1, j), ?_, Prod.ext (by dsimp; omega) rfl⟩
        omega
    rw [hshift]
    have hsplit : ∑ p ∈ S_lo, V p =
        (∑ p ∈ S_lo.filter (fun p => 0 < p.1), V p) +
        (∑ p ∈ S_lo.filter (fun p => ¬ 0 < p.1), V p) :=
      (Finset.sum_filter_add_sum_filter_not S_lo (fun p => 0 < p.1) V).symm
    rw [hsplit, add_right_comm, zmod2_add_self, zero_add]
    refine Finset.sum_eq_zero fun ⟨i, j⟩ hp => ?_
    simp only [S_lo, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    have hi : i = 0 := by omega
    subst hi
    exact door_eq_zero_of_ne_zero (hleft j (by omega)) (hleft (j + 1) (by omega))
  have hD_sum : (∑ p ∈ S_lo, D p) + (∑ p ∈ S_hi, D p) = 1 := by
    have hsub : S_hi = S_lo.filter (fun p => p.1 + p.2 + 2 ≤ N) := by
      ext ⟨i, j⟩
      simp only [S_hi, S_lo, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    have hsplit : ∑ p ∈ S_lo, D p =
        (∑ p ∈ S_lo.filter (fun p => p.1 + p.2 + 2 ≤ N), D p) +
        (∑ p ∈ S_lo.filter (fun p => ¬ (p.1 + p.2 + 2 ≤ N)), D p) :=
      (Finset.sum_filter_add_sum_filter_not S_lo (fun p => p.1 + p.2 + 2 ≤ N) D).symm
    rw [hsplit, hsub, add_right_comm, zmod2_add_self, zero_add]
    have hbij : (∑ p ∈ S_lo.filter (fun p => ¬ (p.1 + p.2 + 2 ≤ N)), D p) =
        ∑ k ∈ Finset.range N, door (c (N - k) k) (c (N - (k + 1)) (k + 1)) := by
      refine Finset.sum_nbij (fun p => p.2) ?_ ?_ ?_ ?_
      · intro ⟨i, j⟩ hp
        simp only [S_lo, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
        omega
      · intro ⟨i1, j1⟩ hp1 ⟨i2, j2⟩ hp2 h
        simp only [Finset.mem_coe, S_lo, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range] at hp1 hp2
        dsimp at h
        exact Prod.ext (by omega) h
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_range, Set.mem_image] at hk ⊢
        refine ⟨(N - 1 - k, k), ?_, rfl⟩
        simp only [S_lo, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      · intro ⟨i, j⟩ hp
        simp only [S_lo, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        have h1 : i + 1 = N - j := by omega
        have h2 : i = N - (j + 1) := by omega
        dsimp only [D]
        rw [h1, h2]
    rw [hbij]
    have hhyp_eq := hyp_doors_sum N (fun k => c (N - k) k) (fun k hk => hhyp (N - k) k (by omega))
    rw [hhyp_eq]
    have hc0 : c (N - 0) 0 = 0 := by
      have h1 := hbot N (le_refl N)
      have h2 := hhyp N 0 (by omega)
      simp only [Nat.sub_zero]
      generalize h : c N 0 = x at h1 h2 ⊢
      fin_cases x <;> simp_all
    have hcN : c (N - N) N = 1 := by
      have h1 := hleft N (le_refl N)
      have h2 := hhyp 0 N (by omega)
      simp only [Nat.sub_self]
      generalize h : c 0 N = x at h1 h2 ⊢
      fin_cases x <;> simp_all
    rw [hc0, hcN]; decide
  have htot :
      (∑ p ∈ S_lo, isRainbow (c p.1 p.2) (c (p.1 + 1) p.2) (c p.1 (p.2 + 1))) +
      (∑ p ∈ S_hi, isRainbow (c (p.1 + 1) (p.2 + 1)) (c (p.1 + 1) p.2) (c p.1 (p.2 + 1))) = 1 := by
    have hlo : (∑ p ∈ S_lo, isRainbow (c p.1 p.2) (c (p.1 + 1) p.2) (c p.1 (p.2 + 1))) =
        (∑ p ∈ S_lo, H p) + (∑ p ∈ S_lo, D p) + (∑ p ∈ S_lo, V p) := by
      simp_rw [← tri_door_sum, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun p _ => door_comm _ _
    have hhi : (∑ p ∈ S_hi, isRainbow (c (p.1 + 1) (p.2 + 1)) (c (p.1 + 1) p.2) (c p.1 (p.2 + 1))) =
        (∑ p ∈ S_hi, V (p.1 + 1, p.2)) + (∑ p ∈ S_hi, D p) + (∑ p ∈ S_hi, H (p.1, p.2 + 1)) := by
      simp_rw [← tri_door_sum, Finset.sum_add_distrib]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun p _ => door_comm _ _
    rw [hlo, hhi]
    calc ((∑ p ∈ S_lo, H p) + (∑ p ∈ S_lo, D p) + (∑ p ∈ S_lo, V p)) +
          ((∑ p ∈ S_hi, V (p.1 + 1, p.2)) + (∑ p ∈ S_hi, D p) + (∑ p ∈ S_hi, H (p.1, p.2 + 1)))
        = ((∑ p ∈ S_lo, H p) + (∑ p ∈ S_hi, H (p.1, p.2 + 1))) +
          ((∑ p ∈ S_lo, V p) + (∑ p ∈ S_hi, V (p.1 + 1, p.2))) +
          ((∑ p ∈ S_lo, D p) + (∑ p ∈ S_hi, D p)) := by ring
      _ = 0 + 0 + 1 := by rw [hH_sum, hV_sum, hD_sum]
      _ = 1 := by ring
  by_contra hnone
  push Not at hnone
  have hz1 : ∑ p ∈ S_lo, isRainbow (c p.1 p.2) (c (p.1 + 1) p.2) (c p.1 (p.2 + 1)) = 0 := by
    refine Finset.sum_eq_zero fun ⟨i, j⟩ hp => ?_
    simp only [S_lo, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    simp [isRainbow, hnone.1 i j hp.2]
  have hz2 : ∑ p ∈ S_hi, isRainbow (c (p.1 + 1) (p.2 + 1)) (c (p.1 + 1) p.2) (c p.1 (p.2 + 1)) = 0 := by
    refine Finset.sum_eq_zero fun ⟨i, j⟩ hp => ?_
    simp only [S_hi, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    simp [isRainbow, hnone.2 i j hp.2]
  rw [hz1, hz2, zero_add] at htot
  exact zero_ne_one htot

/-- 2D Brouwer Fixed Point Theorem on the standard 2-simplex `Δ = {(x, y) | 0 ≤ x, 0 ≤ y, x + y ≤ 1}`. -/
theorem brouwer_simplex (f : ℝ × ℝ → ℝ × ℝ)
    (hcont : ContinuousOn f {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1})
    (hmap : MapsTo f {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
      {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}) :
    ∃ p ∈ ({p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}), f p = p := by
  let Δ : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
  by_contra hnofix
  push Not at hnofix
  let col (p : ℝ × ℝ) : Fin 3 :=
    if (f p).1 < p.1 then 0
    else if (f p).2 < p.2 then 1
    else 2
  have hcol0 : ∀ p ∈ Δ, col p = 0 → (f p).1 < p.1 := by
    intro p _ h; dsimp [col] at h; split_ifs at h with h1 h2 <;> simp_all
  have hcol1 : ∀ p ∈ Δ, col p = 1 → (f p).2 < p.2 := by
    intro p _ h; dsimp [col] at h; split_ifs at h with h1 h2 <;> simp_all
  have hcol2 : ∀ p ∈ Δ, col p = 2 → 1 - (f p).1 - (f p).2 < 1 - p.1 - p.2 := by
    intro p hp h
    dsimp [col] at h
    split_ifs at h with h1 h2
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · push Not at h1 h2
      have hne : f p ≠ p := hnofix p hp
      have hgt : p.1 < (f p).1 ∨ p.2 < (f p).2 := by
        by_contra hle; push Not at hle
        exact hne (Prod.ext (le_antisymm hle.1 h1) (le_antisymm hle.2 h2))
      rcases hgt with hlt | hlt <;> linarith
  have hstep : ∀ n : ℕ, ∃ p0 p1 p2 : ℝ × ℝ,
      p0 ∈ Δ ∧ p1 ∈ Δ ∧ p2 ∈ Δ ∧
      col p0 = 0 ∧ col p1 = 1 ∧ col p2 = 2 ∧
      dist p0 p1 ≤ 2 / ((n : ℝ) + 1) ∧ dist p0 p2 ≤ 2 / ((n : ℝ) + 1) := by
    intro n
    let N : ℕ := n + 1
    have hNcast : (N : ℝ) = (n : ℝ) + 1 := by dsimp [N]; push_cast; rfl
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    let pt (i j : ℕ) : ℝ × ℝ := ((i : ℝ) / (N : ℝ), (j : ℝ) / (N : ℝ))
    have hpt_mem : ∀ i j, i + j ≤ N → pt i j ∈ Δ := by
      intro i j hij
      refine ⟨by positivity, by positivity, ?_⟩
      dsimp [pt]
      rw [← add_div, div_le_one hNpos]
      exact_mod_cast hij
    have hsp := sperner_2d (Nat.succ_pos n) (fun i j => col (pt i j))
      (fun j hj => by
        intro hc
        have hlt := hcol0 (pt 0 j) (hpt_mem 0 j (by omega)) hc
        have hm := (hmap (hpt_mem 0 j (by omega))).1
        have h0 : (pt 0 j).1 = 0 := by simp [pt]
        linarith)
      (fun i hi => by
        intro hc
        have hlt := hcol1 (pt i 0) (hpt_mem i 0 (by omega)) hc
        have hm := (hmap (hpt_mem i 0 (by omega))).2.1
        have h0 : (pt i 0).2 = 0 := by simp [pt]
        linarith)
      (fun i j hij => by
        intro hc
        have hlt := hcol2 (pt i j) (hpt_mem i j (by omega)) hc
        have hm := (hmap (hpt_mem i j (by omega))).2.2
        have hsum : (pt i j).1 + (pt i j).2 = 1 := by
          dsimp [pt]; rw [← add_div, div_eq_one_iff_eq hNpos.ne']; exact_mod_cast hij
        linarith)
    have hfrom_tri : ∀ a b c : ℝ × ℝ,
        a ∈ Δ → b ∈ Δ → c ∈ Δ →
        ({col a, col b, col c} : Finset (Fin 3)) = Finset.univ →
        dist a b ≤ 2 / ((n : ℝ) + 1) → dist b c ≤ 2 / ((n : ℝ) + 1) → dist a c ≤ 2 / ((n : ℝ) + 1) →
        ∃ p0 p1 p2, p0 ∈ Δ ∧ p1 ∈ Δ ∧ p2 ∈ Δ ∧
          col p0 = 0 ∧ col p1 = 1 ∧ col p2 = 2 ∧
          dist p0 p1 ≤ 2 / ((n : ℝ) + 1) ∧ dist p0 p2 ≤ 2 / ((n : ℝ) + 1) := by
      intro a b c ha hb hc huniv hab hbc hac
      have hd : ∀ x ∈ ({a, b, c} : Set (ℝ × ℝ)), ∀ y ∈ ({a, b, c} : Set (ℝ × ℝ)),
          dist x y ≤ 2 / ((n : ℝ) + 1) := by
        intro x hx y hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first | (rw [dist_self]; positivity) | exact hab | exact hbc | exact hac |
                (rw [dist_comm]; assumption)
      have hpick : ∀ k : Fin 3, k ∈ ({col a, col b, col c} : Finset (Fin 3)) →
          ∃ p ∈ ({a, b, c} : Set (ℝ × ℝ)), p ∈ Δ ∧ col p = k := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with h | h | h
        · exact ⟨a, Or.inl rfl, ha, h.symm⟩
        · exact ⟨b, Or.inr (Or.inl rfl), hb, h.symm⟩
        · exact ⟨c, Or.inr (Or.inr rfl), hc, h.symm⟩
      obtain ⟨p0, hp0s, hp0Δ, hp0c⟩ := hpick 0 (by rw [huniv]; simp)
      obtain ⟨p1, hp1s, hp1Δ, hp1c⟩ := hpick 1 (by rw [huniv]; simp)
      obtain ⟨p2, hp2s, hp2Δ, hp2c⟩ := hpick 2 (by rw [huniv]; simp)
      exact ⟨p0, p1, p2, hp0Δ, hp1Δ, hp2Δ, hp0c, hp1c, hp2c, hd p0 hp0s p1 hp1s, hd p0 hp0s p2 hp2s⟩
    have hdist_step : ∀ i1 j1 i2 j2 : ℕ,
        |(i1 : ℝ) - (i2 : ℝ)| ≤ 1 → |(j1 : ℝ) - (j2 : ℝ)| ≤ 1 →
        dist (pt i1 j1) (pt i2 j2) ≤ 2 / ((n : ℝ) + 1) := by
      intro i1 j1 i2 j2 hi hj
      rw [← hNcast, Prod.dist_eq, max_le_iff]
      constructor
      · rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hNpos]
        exact (div_le_div_iff_of_pos_right hNpos).mpr (by linarith)
      · rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hNpos]
        exact (div_le_div_iff_of_pos_right hNpos).mpr (by linarith)
    rcases hsp with ⟨i, j, hij, huniv⟩ | ⟨i, j, hij, huniv⟩
    · refine hfrom_tri (pt i j) (pt (i + 1) j) (pt i (j + 1))
        (hpt_mem i j (by omega)) (hpt_mem (i + 1) j (by omega)) (hpt_mem i (j + 1) (by omega))
        huniv ?_ ?_ ?_
      · exact hdist_step i j (i + 1) j (by push_cast; norm_num) (by simp)
      · exact hdist_step (i + 1) j i (j + 1) (by push_cast; norm_num) (by push_cast; norm_num)
      · exact hdist_step i j i (j + 1) (by simp) (by push_cast; norm_num)
    · refine hfrom_tri (pt (i + 1) (j + 1)) (pt (i + 1) j) (pt i (j + 1))
        (hpt_mem (i + 1) (j + 1) (by omega)) (hpt_mem (i + 1) j (by omega))
        (hpt_mem i (j + 1) (by omega)) huniv ?_ ?_ ?_
      · exact hdist_step (i + 1) (j + 1) (i + 1) j (by simp) (by push_cast; norm_num)
      · exact hdist_step (i + 1) j i (j + 1) (by push_cast; norm_num) (by push_cast; norm_num)
      · exact hdist_step (i + 1) (j + 1) i (j + 1) (by push_cast; norm_num) (by simp)
  choose p0 p1 p2 hp0 hp1 hp2 hc0 hc1 hc2 hd01 hd02 using hstep
  have hΔ_compact : IsCompact Δ := by
    have hclosed : IsClosed Δ := by
      have h1 : IsClosed {p : ℝ × ℝ | 0 ≤ p.1} := isClosed_le continuous_const continuous_fst
      have h2 : IsClosed {p : ℝ × ℝ | 0 ≤ p.2} := isClosed_le continuous_const continuous_snd
      have h3 : IsClosed {p : ℝ × ℝ | p.1 + p.2 ≤ 1} :=
        isClosed_le (continuous_fst.add continuous_snd) continuous_const
      exact h1.inter (h2.inter h3)
    have hbdd : Bornology.IsBounded Δ := by
      refine isBounded_iff_forall_norm_le.mpr ⟨1, fun p hp => ?_⟩
      have hp1 : 0 ≤ p.1 := hp.1
      have hp2 : 0 ≤ p.2 := hp.2.1
      have hp3 : p.1 + p.2 ≤ 1 := hp.2.2
      rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hp1, abs_of_nonneg hp2]
      exact ⟨by linarith, by linarith⟩
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  obtain ⟨p, hpΔ, φ, hφ, hp0_lim⟩ := hΔ_compact.tendsto_subseq hp0
  have htwo : Tendsto (fun n : ℕ => (2 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  have hp1_lim : Tendsto (fun n => p1 (φ n)) atTop (𝓝 p) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_triangle (p1 (φ n)) (p0 (φ n)) p).trans
        (add_le_add (dist_comm (p0 (φ n)) (p1 (φ n)) ▸ hd01 (φ n)) le_rfl)) ?_
    simpa using (htwo.comp hφ.tendsto_atTop).add (tendsto_iff_dist_tendsto_zero.mp hp0_lim)
  have hp2_lim : Tendsto (fun n => p2 (φ n)) atTop (𝓝 p) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_triangle (p2 (φ n)) (p0 (φ n)) p).trans
        (add_le_add (dist_comm (p0 (φ n)) (p2 (φ n)) ▸ hd02 (φ n)) le_rfl)) ?_
    simpa using (htwo.comp hφ.tendsto_atTop).add (tendsto_iff_dist_tendsto_zero.mp hp0_lim)
  have hf_lim : ∀ q : ℕ → ℝ × ℝ, (∀ n, q n ∈ Δ) → Tendsto q atTop (𝓝 p) →
      Tendsto (fun n => f (q n)) atTop (𝓝 (f p)) := fun q hq hql =>
    (hcont p hpΔ).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hql
      (Eventually.of_forall hq))
  have hle1 : (f p).1 ≤ p.1 :=
    le_of_tendsto_of_tendsto (continuous_fst.continuousAt.tendsto.comp
      (hf_lim _ (fun n => hp0 (φ n)) hp0_lim))
      (continuous_fst.continuousAt.tendsto.comp hp0_lim)
      (Eventually.of_forall fun n => (hcol0 _ (hp0 (φ n)) (hc0 (φ n))).le)
  have hle2 : (f p).2 ≤ p.2 :=
    le_of_tendsto_of_tendsto (continuous_snd.continuousAt.tendsto.comp
      (hf_lim _ (fun n => hp1 (φ n)) hp1_lim))
      (continuous_snd.continuousAt.tendsto.comp hp1_lim)
      (Eventually.of_forall fun n => (hcol1 _ (hp1 (φ n)) (hc1 (φ n))).le)
  have hle3 : 1 - (f p).1 - (f p).2 ≤ 1 - p.1 - p.2 := by
    have hcont3 : Continuous (fun q : ℝ × ℝ => (1 : ℝ) - q.1 - q.2) := by fun_prop
    have h1 := hcont3.continuousAt.tendsto.comp (hf_lim _ (fun n => hp2 (φ n)) hp2_lim)
    have h2 := hcont3.continuousAt.tendsto.comp hp2_lim
    exact le_of_tendsto_of_tendsto h1 h2
      (Eventually.of_forall fun n => (hcol2 _ (hp2 (φ n)) (hc2 (φ n))).le)
  exact hnofix p hpΔ (Prod.ext (by linarith) (by linarith))

/-- 2D Brouwer Fixed Point Theorem on the unit square `[0, 1] × [0, 1]` via retraction from `3·Δ`. -/
theorem brouwer_unit_square (f : ℝ × ℝ → ℝ × ℝ)
    (hcont : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hmap : MapsTo f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    ∃ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, f p = p := by
  let clamp (x : ℝ) : ℝ := max 0 (min 1 x)
  have hclamp_mem : ∀ x, clamp x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclamp_eq : ∀ x ∈ Icc (0 : ℝ) 1, clamp x = x := fun x hx => by
    dsimp [clamp]; rw [min_eq_right hx.2, max_eq_right hx.1]
  let g (p : ℝ × ℝ) : ℝ × ℝ :=
    let q := f (clamp (3 * p.1), clamp (3 * p.2))
    (q.1 / 3, q.2 / 3)
  have hg_cont : ContinuousOn g {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} := by
    have hcl : Continuous (fun p : ℝ × ℝ => (clamp (3 * p.1), clamp (3 * p.2))) := by
      refine Continuous.prodMk ?_ ?_ <;>
        exact continuous_const.max (continuous_const.min (continuous_const.mul (by fun_prop)))
    have hcomp : ContinuousOn (fun p : ℝ × ℝ => f (clamp (3 * p.1), clamp (3 * p.2)))
        {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} :=
      hcont.comp hcl.continuousOn (fun p _ => ⟨hclamp_mem _, hclamp_mem _⟩)
    exact ((continuous_fst.div_const 3).prodMk (continuous_snd.div_const 3)).comp_continuousOn hcomp
  have hg_map : MapsTo g {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
      {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} := by
    intro p _
    have hq := hmap (x := (clamp (3 * p.1), clamp (3 * p.2)))
      ⟨hclamp_mem (3 * p.1), hclamp_mem (3 * p.2)⟩
    dsimp [g]
    refine ⟨by linarith [hq.1.1], by linarith [hq.2.1], by linarith [hq.1.2, hq.2.2]⟩
  obtain ⟨p, _, hpfix⟩ := brouwer_simplex g hg_cont hg_map
  have hq := hmap (x := (clamp (3 * p.1), clamp (3 * p.2)))
    ⟨hclamp_mem (3 * p.1), hclamp_mem (3 * p.2)⟩
  have h3p : (3 * p.1, 3 * p.2) = f (clamp (3 * p.1), clamp (3 * p.2)) := by
    have h1 := congrArg Prod.fst hpfix
    have h2 := congrArg Prod.snd hpfix
    dsimp [g] at h1 h2
    exact Prod.ext (by linarith) (by linarith)
  have h3p_mem : (3 * p.1, 3 * p.2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := h3p ▸ hq
  refine ⟨(3 * p.1, 3 * p.2), h3p_mem, ?_⟩
  rw [hclamp_eq (3 * p.1) h3p_mem.1, hclamp_eq (3 * p.2) h3p_mem.2] at h3p
  exact h3p.symm

/-- Crossbar Lemma on a rectangle `[a, b] × [c, d]`: any left-to-right path meets any bottom-to-top path. -/
theorem crossbar {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (α β : ℝ → ℝ × ℝ)
    (hα_cont : ContinuousOn α (Icc 0 1)) (hβ_cont : ContinuousOn β (Icc 0 1))
    (hα_in : MapsTo α (Icc 0 1) (Icc a b ×ˢ Icc c d))
    (hβ_in : MapsTo β (Icc 0 1) (Icc a b ×ˢ Icc c d))
    (hα0 : (α 0).1 = a) (hα1 : (α 1).1 = b)
    (hβ0 : (β 0).2 = c) (hβ1 : (β 1).2 = d) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, α s = β t := by
  let clamp (x : ℝ) : ℝ := max 0 (min 1 x)
  let F (p : ℝ × ℝ) : ℝ × ℝ :=
    (clamp (p.1 + ((β p.2).1 - (α p.1).1) / (b - a)),
     clamp (p.2 + ((α p.1).2 - (β p.2).2) / (d - c)))
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdc : 0 < d - c := sub_pos.mpr hcd
  have hF_cont : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    have hαc : ContinuousOn (fun p : ℝ × ℝ => α p.1) (Icc 0 1 ×ˢ Icc 0 1) :=
      hα_cont.comp continuous_fst.continuousOn (fun _ hp => hp.1)
    have hβc : ContinuousOn (fun p : ℝ × ℝ => β p.2) (Icc 0 1 ×ˢ Icc 0 1) :=
      hβ_cont.comp continuous_snd.continuousOn (fun _ hp => hp.2)
    have h1 : ContinuousOn (fun p : ℝ × ℝ =>
        clamp (p.1 + ((β p.2).1 - (α p.1).1) / (b - a))) (Icc 0 1 ×ˢ Icc 0 1) := by
      have hi : ContinuousOn (fun p : ℝ × ℝ => p.1 + ((β p.2).1 - (α p.1).1) / (b - a))
          (Icc 0 1 ×ˢ Icc 0 1) :=
        continuous_fst.continuousOn.add
          (((continuous_fst.comp_continuousOn hβc).sub
            (continuous_fst.comp_continuousOn hαc)).div_const _)
      exact (continuous_const.max (continuous_const.min continuous_id)).comp_continuousOn hi
    have h2 : ContinuousOn (fun p : ℝ × ℝ =>
        clamp (p.2 + ((α p.1).2 - (β p.2).2) / (d - c))) (Icc 0 1 ×ˢ Icc 0 1) := by
      have hi : ContinuousOn (fun p : ℝ × ℝ => p.2 + ((α p.1).2 - (β p.2).2) / (d - c))
          (Icc 0 1 ×ˢ Icc 0 1) :=
        continuous_snd.continuousOn.add
          (((continuous_snd.comp_continuousOn hαc).sub
            (continuous_snd.comp_continuousOn hβc)).div_const _)
      exact (continuous_const.max (continuous_const.min continuous_id)).comp_continuousOn hi
    exact h1.prodMk h2
  have hF_map : MapsTo F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    intro p _
    exact ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
           ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  obtain ⟨⟨s, t⟩, ⟨hs, ht⟩, hfix⟩ := brouwer_unit_square F hF_cont hF_map
  have hfx := congrArg Prod.fst hfix
  have hfy := congrArg Prod.snd hfix
  dsimp [F, clamp] at hfx hfy
  have hx_eq : (α s).1 = (β t).1 := by
    set dx := ((β t).1 - (α s).1) / (b - a)
    have hdx_eq : dx = 0 := by
      by_cases hs0 : s = 0
      · subst hs0
        have hge : 0 ≤ dx := div_nonneg (by linarith [(hβ_in ht).1.1, hα0]) hba.le
        rcases min_cases (1 : ℝ) (0 + dx) with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h] at hfx
          have : max (0 : ℝ) 1 = 1 := max_eq_right zero_le_one
          linarith
        · rw [h] at hfx
          rcases max_cases (0 : ℝ) (0 + dx) with ⟨h', _⟩ | ⟨h', _⟩ <;> linarith
      · by_cases hs1 : s = 1
        · subst hs1
          have hle : dx ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [(hβ_in ht).1.2, hα1]) hba.le
          have hmin : min (1 : ℝ) (1 + dx) = 1 + dx := min_eq_right (by linarith)
          rw [hmin] at hfx
          rcases max_cases (0 : ℝ) (1 + dx) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
        · have hs_lt : 0 < s ∧ s < 1 := ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩
          rcases max_cases (0 : ℝ) (min 1 (s + dx)) with ⟨_, _⟩ | ⟨_, _⟩
          · linarith
          · rcases min_cases (1 : ℝ) (s + dx) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    have := (div_eq_zero_iff.mp hdx_eq).resolve_right hba.ne'
    linarith
  have hy_eq : (α s).2 = (β t).2 := by
    set dy := ((α s).2 - (β t).2) / (d - c)
    have hdy_eq : dy = 0 := by
      by_cases ht0 : t = 0
      · subst ht0
        have hge : 0 ≤ dy := div_nonneg (by linarith [(hα_in hs).2.1, hβ0]) hdc.le
        rcases min_cases (1 : ℝ) (0 + dy) with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h] at hfy
          have : max (0 : ℝ) 1 = 1 := max_eq_right zero_le_one
          linarith
        · rw [h] at hfy
          rcases max_cases (0 : ℝ) (0 + dy) with ⟨h', _⟩ | ⟨h', _⟩ <;> linarith
      · by_cases ht1 : t = 1
        · subst ht1
          have hle : dy ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [(hα_in hs).2.2, hβ1]) hdc.le
          have hmin : min (1 : ℝ) (1 + dy) = 1 + dy := min_eq_right (by linarith)
          rw [hmin] at hfy
          rcases max_cases (0 : ℝ) (1 + dy) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
        · have ht_lt : 0 < t ∧ t < 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
          rcases max_cases (0 : ℝ) (min 1 (t + dy)) with ⟨_, _⟩ | ⟨_, _⟩
          · linarith
          · rcases min_cases (1 : ℝ) (t + dy) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    have := (div_eq_zero_iff.mp hdy_eq).resolve_right hdc.ne'
    linarith
  exact ⟨s, hs, t, ht, Prod.ext hx_eq hy_eq⟩

/- ### Part 2: Complex Logarithm Lifting and No Jordan Arc Separates `ℂ` -/

/-- A continuous nonvanishing map on a compact convex set admits a continuous complex logarithm. -/
lemma exists_continuous_log_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) (hS_ne : S.Nonempty)
    (f : E → ℂ) (hf_cont : ContinuousOn f S) (hf_ne : ∀ x ∈ S, f x ≠ 0) :
    ∃ g : E → ℂ, ContinuousOn g S ∧ ∀ x ∈ S, Complex.exp (g x) = f x := by
  obtain ⟨x₀, hx₀⟩ := hS_ne
  let H : ℝ × E → ℂ := fun p => f ((1 - p.1) • x₀ + p.1 • p.2)
  have hH_maps : MapsTo (fun p : ℝ × E => (1 - p.1) • x₀ + p.1 • p.2) (Icc 0 1 ×ˢ S) S := by
    intro ⟨t, x⟩ ⟨ht, hx⟩
    exact hS_conv hx₀ hx (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ S) :=
    hf_cont.comp (by fun_prop) hH_maps
  have hH_ne : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ S, H p ≠ 0 := fun p hp => hf_ne _ (hH_maps hp)
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ S) := isCompact_Icc.prod hS_comp
  obtain ⟨p_min, hp_min, hmin⟩ := hK.exists_isMinOn
    (Set.Nonempty.prod ⟨0, left_mem_Icc.mpr zero_le_one⟩ ⟨x₀, hx₀⟩)
    (continuous_norm.comp_continuousOn hH_cont)
  set m : ℝ := ‖H p_min‖
  have hm : 0 < m := norm_pos_iff.mpr (hH_ne p_min hp_min)
  have hunif : UniformContinuousOn H (Icc (0 : ℝ) 1 ×ˢ S) :=
    hK.uniformContinuousOn_of_continuous hH_cont
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ, hδ_bound⟩ := hunif (m / 2) (half_pos hm)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hstep_lt : 1 / ((N : ℝ) + 1) < δ := by
    rw [div_lt_iff₀ hNpos]
    have h1 : 1 / δ < (N : ℝ) + 1 := lt_trans hN (lt_add_one _)
    have := (div_lt_iff₀ hδ).mp h1
    linarith
  have hind : ∀ k : ℕ, k ≤ N + 1 →
      ∃ g : E → ℂ, ContinuousOn g S ∧
        ∀ x ∈ S, Complex.exp (g x) = H ((k : ℝ) / ((N : ℝ) + 1), x) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => Complex.log (f x₀), continuousOn_const, fun x _ => ?_⟩
      simp [H, Complex.exp_log (hf_ne x₀ hx₀)]
    | succ k ih =>
      intro hk
      obtain ⟨gk, hgk_cont, hgk_exp⟩ := ih (Nat.le_of_succ_le hk)
      let t0 : ℝ := (k : ℝ) / ((N : ℝ) + 1)
      let t1 : ℝ := ((k + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)
      have ht0 : t0 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hNpos).mpr (by exact_mod_cast Nat.le_of_succ_le hk)⟩
      have ht1 : t1 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hNpos).mpr (by exact_mod_cast hk)⟩
      let q (x : E) : ℂ := H (t1, x) / H (t0, x)
      have hq_re : ∀ x ∈ S, 0 < (q x).re := by
        intro x hx
        have hdist : dist (t1, x) (t0, x) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
          have hsub : t1 - t0 = 1 / ((N : ℝ) + 1) := by
            dsimp [t0, t1]; push_cast; ring
          rw [hsub, abs_of_pos (by positivity)]
          exact hstep_lt
        have hHdiff : dist (H (t1, x)) (H (t0, x)) < m / 2 :=
          hδ_bound (t1, x) ⟨ht1, hx⟩ (t0, x) ⟨ht0, hx⟩ hdist
        have hnorm0 : m ≤ ‖H (t0, x)‖ := hmin ⟨ht0, hx⟩
        have hqdiff : ‖q x - 1‖ < 1 := by
          have hne0 : H (t0, x) ≠ 0 := hH_ne (t0, x) ⟨ht0, hx⟩
          have heq : q x - 1 = (H (t1, x) - H (t0, x)) / H (t0, x) := by
            dsimp [q]; field_simp [hne0]
          rw [heq, norm_div, div_lt_one (lt_of_lt_of_le hm hnorm0)]
          rw [dist_eq_norm] at hHdiff
          linarith
        have hre : |(q x).re - 1| ≤ ‖q x - 1‖ := by
          simpa using Complex.abs_re_le_norm (q x - 1)
        have hre_lt : |(q x).re - 1| < 1 := lt_of_le_of_lt hre hqdiff
        linarith [(abs_lt.mp hre_lt).1]
      refine ⟨fun x => gk x + Complex.log (q x), ?_, fun x hx => ?_⟩
      · have hq_cont : ContinuousOn q S := by
          have h1 : ContinuousOn (fun x => H (t1, x)) S :=
            hH_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨ht1, hx⟩)
          have h0 : ContinuousOn (fun x => H (t0, x)) S :=
            hH_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨ht0, hx⟩)
          exact h1.div h0 (fun x hx => hH_ne (t0, x) ⟨ht0, hx⟩)
        refine hgk_cont.add ?_
        intro x hx
        have hlog_at : ContinuousAt Complex.log (q x) :=
          continuousAt_clog (Or.inl (hq_re x hx))
        exact hlog_at.comp_continuousWithinAt (hq_cont x hx)
      · rw [Complex.exp_add, hgk_exp x hx, Complex.exp_log]
        · dsimp [q]; exact mul_div_cancel₀ _ (hH_ne (t0, x) ⟨ht0, hx⟩)
        · intro hqz
          have := hq_re x hx
          simp [hqz] at this
  obtain ⟨g, hg_cont, hg_exp⟩ := hind (N + 1) (le_refl _)
  refine ⟨g, hg_cont, fun x hx => ?_⟩
  have h1 : ((N + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) = 1 := by
    push_cast; exact div_self hNpos.ne'
  have := hg_exp x hx
  rw [h1] at this
  simpa [H] using this

/-- No continuous nonvanishing map on a closed disk can equal `z - a` on its boundary sphere. -/
lemma no_nonvanishing_disk_extension (a : ℂ) {R : ℝ} (hR : 0 < R)
    (H : ℂ → ℂ) (hH_cont : ContinuousOn H (closedBall a R))
    (hH_ne : ∀ z ∈ closedBall a R, H z ≠ 0)
    (hH_bd : ∀ z, dist z a = R → H z = z - a) : False := by
  obtain ⟨ψ, hψ_cont, hψ_exp⟩ := exists_continuous_log_of_convex
    (isCompact_closedBall a R) (convex_closedBall a R) ⟨a, mem_closedBall_self hR.le⟩
    H hH_cont hH_ne
  let c (t : ℝ) : ℂ := a + (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  have hc_mem : ∀ t : ℝ, dist (c t) a = R := fun t => by
    dsimp [c]
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  let diff (t : ℝ) : ℂ := (ψ (c t) - (Complex.log R + (t : ℂ) * Complex.I)) / (2 * Real.pi * Complex.I)
  have hdiff_int : ∀ t : ℝ, ∃ n : ℤ, diff t = (n : ℂ) := by
    intro t
    have hexp : Complex.exp (ψ (c t)) = Complex.exp (Complex.log R + (t : ℂ) * Complex.I) := by
      rw [hψ_exp (c t) (by rw [mem_closedBall, hc_mem t]), hH_bd (c t) (hc_mem t),
        Complex.exp_add, Complex.exp_log (Complex.ofReal_ne_zero.mpr hR.ne')]
      simp [c]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    refine ⟨n, ?_⟩
    dsimp [diff]
    rw [hn, add_sub_cancel_left]
    have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    exact mul_div_cancel_right₀ (n : ℂ) h2pi
  have hdiff_cont : Continuous diff := by
    have hc_cont : Continuous c := by fun_prop
    have hψc : Continuous (fun t => ψ (c t)) :=
      hψ_cont.comp_continuous hc_cont (fun t => by rw [mem_closedBall, hc_mem t])
    exact (hψc.sub (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).div_const _
  have hre_cont : Continuous (fun t => (diff t).re) := Complex.continuous_re.comp hdiff_cont
  have hre_eq : (diff 0).re = (diff (2 * Real.pi)).re := by
    let S : Set ℝ := {t | (diff t).re = (diff 0).re}
    have hopen : IsOpen S := by
      rw [isOpen_iff_mem_nhds]
      intro t ht
      have hnear : ∀ᶠ s in 𝓝 t, |(diff s).re - (diff t).re| < 1 / 2 :=
        Metric.tendsto_nhds.mp (hre_cont.tendsto t) (1 / 2) (by norm_num)
      filter_upwards [hnear] with s hs
      obtain ⟨ns, hns⟩ := hdiff_int s
      obtain ⟨nt, hnt⟩ := hdiff_int t
      have hsr : (diff s).re = (ns : ℝ) := by rw [hns]; simp
      have htr : (diff t).re = (nt : ℝ) := by rw [hnt]; simp
      rw [hsr, htr] at hs
      have heq_int : ns = nt := by
        have hzero : ns - nt = 0 := by
          by_contra hne
          rcases le_or_gt 0 (ns - nt) with hnn | hneg
          · have hge1 : (1 : ℝ) ≤ ((ns - nt : ℤ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ ns - nt)
            push_cast at hge1; linarith [(abs_lt.mp hs).2]
          · have hle1 : ((ns - nt : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : ns - nt ≤ -1)
            push_cast at hle1; linarith [(abs_lt.mp hs).1]
        omega
      show (diff s).re = (diff 0).re
      rw [hsr, heq_int, ← htr, ht]
    have hclosed : IsClosed S := isClosed_eq hre_cont continuous_const
    have huniv : S = univ := isClopen_iff.mp ⟨hclosed, hopen⟩ |>.resolve_left
      (Set.Nonempty.ne_empty ⟨0, rfl⟩)
    have : 2 * Real.pi ∈ S := huniv ▸ mem_univ _
    exact this.symm
  have hc_per : c (2 * Real.pi) = c 0 := by
    dsimp [c]; simp [Complex.exp_two_pi_mul_I]
  have hdiff_val : diff (2 * Real.pi) = diff 0 - 1 := by
    dsimp [diff]
    rw [hc_per]
    have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    field_simp [h2pi]
    push_cast; ring
  have hre_val : (diff (2 * Real.pi)).re = (diff 0).re - 1 := by
    rw [hdiff_val]; simp
  linarith

/-- The exterior `{z : ℂ | M < ‖z‖}` of any disk in `ℂ` is connected. -/
lemma exterior_isConnected (M : ℝ) (hM : 0 < M) : IsConnected {z : ℂ | M < ‖z‖} := by
  let ext : Set ℂ := {z | M < ‖z‖}
  have hR0 : M < M + 1 := lt_add_one M
  have hR0_pos : 0 < M + 1 := by linarith
  have hne : ext.Nonempty := ⟨((M + 1 : ℝ) : ℂ), by
    show M < ‖((M + 1 : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_of_nonneg hR0_pos.le]; exact hR0⟩
  let circ : Set ℂ := range (fun t : ℝ => ((M + 1 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
  have hcirc_conn : IsConnected circ := by
    simpa [circ, Set.image_univ] using isConnected_univ.image
      (fun t : ℝ => ((M + 1 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
      (by fun_prop : Continuous fun t : ℝ => ((M + 1 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)).continuousOn
  have hcirc_sub : circ ⊆ ext := by
    rintro _ ⟨t, rfl⟩
    show M < ‖((M + 1 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0_pos.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hR0
  have hcirc_mem : ((M + 1 : ℝ) : ℂ) ∈ circ := ⟨0, by simp⟩
  have hsub : ext ⊆ connectedComponentIn ext ((M + 1 : ℝ) : ℂ) := by
    intro z hz
    have hz_pos : 0 < ‖z‖ := lt_trans hM hz
    have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
    let w : ℂ := ((M + 1 : ℝ) : ℂ) * (z / (‖z‖ : ℂ))
    have hw_circ : w ∈ circ := by
      refine ⟨Complex.arg z, ?_⟩
      dsimp [w]
      congr 1
      have harg := Complex.norm_mul_exp_arg_mul_I z
      have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
      rw [eq_div_iff hnz, mul_comm]
      exact harg
    -- Radial segment from w to z lies in ext
    let seg : Set ℂ := (fun s : ℝ => ((((1 - s) * (M + 1) + s * ‖z‖ : ℝ) : ℂ)) * (z / (‖z‖ : ℂ))) '' Icc (0 : ℝ) 1
    have hseg_conn : IsPreconnected seg :=
      (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image _ (by fun_prop : Continuous _).continuousOn
    have hseg_sub : seg ⊆ ext := by
      rintro _ ⟨s, hs, rfl⟩
      show M < ‖(((1 - s) * (M + 1) + s * ‖z‖ : ℝ) : ℂ) * (z / (‖z‖ : ℂ))‖
      have hz' : M < ‖z‖ := hz
      have hpos : M < (1 - s) * (M + 1) + s * ‖z‖ := by
        have h1 : 0 ≤ s := hs.1
        have h2 : s ≤ 1 := hs.2
        have hmul : 0 ≤ s * (‖z‖ - M) := mul_nonneg h1 (by linarith)
        by_cases hs0 : s = 0
        · subst hs0; linarith
        · have hs_pos : 0 < s := lt_of_le_of_ne h1 (Ne.symm hs0)
          have : 0 < s * (‖z‖ - M) := mul_pos hs_pos (by linarith)
          linarith
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (lt_trans hM hpos).le,
        norm_div, Complex.norm_real, Real.norm_of_nonneg hz_pos.le, div_self hz_pos.ne', mul_one]
      exact hpos
    have hw_seg : w ∈ seg := ⟨0, left_mem_Icc.mpr zero_le_one, by simp [w]⟩
    have hz_seg : z ∈ seg := ⟨1, right_mem_Icc.mpr zero_le_one, by
      have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
      simp [mul_div_cancel₀ z hnz]⟩
    have hcirc_in : circ ⊆ connectedComponentIn ext ((M + 1 : ℝ) : ℂ) :=
      hcirc_conn.isPreconnected.subset_connectedComponentIn hcirc_mem hcirc_sub
    have hseg_in : seg ⊆ connectedComponentIn ext w :=
      hseg_conn.subset_connectedComponentIn hw_seg hseg_sub
    have heq : connectedComponentIn ext w = connectedComponentIn ext ((M + 1 : ℝ) : ℂ) :=
      (connectedComponentIn_eq (hcirc_in hw_circ)).symm
    exact heq ▸ hseg_in hz_seg
  have heq : ext = connectedComponentIn ext ((M + 1 : ℝ) : ℂ) :=
    Set.Subset.antisymm hsub (connectedComponentIn_subset ext _)
  change IsConnected ext
  rw [heq]
  exact isConnected_connectedComponentIn_iff.mpr (hcirc_sub hcirc_mem)

/-- No Jordan arc separates `ℂ`: for any continuous embedding `β : Icc 0 1 → ℂ`,
the complement `(Set.range β)ᶜ` is connected. -/
theorem jordan_arc_compl_connected (β : Icc (0 : ℝ) 1 → ℂ) (hβ : IsEmbedding β) :
    IsConnected (Set.range β)ᶜ := by
  classical
  let K : Set ℂ := Set.range β
  have hK_comp : IsCompact K := isCompact_range hβ.continuous
  have hK_closed : IsClosed K := hK_comp.isClosed
  have hKc_open : IsOpen Kᶜ := hK_closed.isOpen_compl
  obtain ⟨M, hK_sub⟩ := hK_comp.isBounded.subset_ball (0 : ℂ)
  have hM_pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let R0 : ℝ := max M 1 + 1
  have hR0_pos : 0 < R0 := by dsimp [R0]; linarith
  have hK_subR0 : K ⊆ closedBall (0 : ℂ) (max M 1) :=
    hK_sub.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (le_max_left _ _)))
  let ext : Set ℂ := {z | max M 1 < ‖z‖}
  have hext_sub : ext ⊆ Kᶜ := by
    intro z hz hzk
    have hle := mem_closedBall_zero_iff.mp (hK_subR0 hzk)
    exact not_lt_of_ge hle hz
  have hext_conn : IsConnected ext := exterior_isConnected (max M 1) hM_pos
  have hR0_ext : (R0 : ℂ) ∈ ext := by
    show max M 1 < ‖(R0 : ℂ)‖
    rw [Complex.norm_real, Real.norm_of_nonneg hR0_pos.le]
    dsimp [R0]; linarith
  have hR0_mem : (R0 : ℂ) ∈ Kᶜ := hext_sub hR0_ext
  let U_inf : Set ℂ := connectedComponentIn Kᶜ (R0 : ℂ)
  have hext_sub_inf : ext ⊆ U_inf :=
    hext_conn.isPreconnected.subset_connectedComponentIn hR0_ext hext_sub
  have hall : Kᶜ ⊆ U_inf := by
    intro a ha
    by_contra ha_not
    let U : Set ℂ := connectedComponentIn Kᶜ a
    have hU_open : IsOpen U := hKc_open.connectedComponentIn
    have hU_disj : Disjoint U U_inf := by
      rw [Set.disjoint_left]
      intro z hz1 hz2
      have heq : U = U_inf := (connectedComponentIn_eq hz1).trans (connectedComponentIn_eq hz2).symm
      exact ha_not (heq ▸ mem_connectedComponentIn ha)
    have hU_bdd : U ⊆ closedBall (0 : ℂ) (max M 1) := by
      intro z hz
      rw [mem_closedBall_zero_iff]
      by_contra hgt
      push Not at hgt
      exact Set.disjoint_left.mp hU_disj hz (hext_sub_inf hgt)
    have hβ_ne : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), β ⟨t, ht⟩ - a ≠ 0 := by
      intro t ht h0
      have : a = β ⟨t, ht⟩ := (sub_eq_zero.mp h0).symm
      exact ha ⟨⟨t, ht⟩, this.symm⟩
    let βext (t : ℝ) : ℂ := β ⟨max 0 (min 1 t), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
    have hβext_cont : ContinuousOn (fun t => βext t - a) (Icc (0 : ℝ) 1) := by
      have hclamp : Continuous (fun t : ℝ => (⟨max 0 (min 1 t),
          ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩ : Icc (0 : ℝ) 1)) := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_const.max (continuous_const.min continuous_id)
      exact ((hβ.continuous.comp hclamp).sub continuous_const).continuousOn
    have hβext_ne : ∀ t ∈ Icc (0 : ℝ) 1, βext t - a ≠ 0 := by
      intro t ht
      have h1 : max 0 (min 1 t) = t := by rw [min_eq_right ht.2, max_eq_right ht.1]
      dsimp [βext]
      have hsub : (⟨max 0 (min 1 t), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩ : Icc (0 : ℝ) 1) = ⟨t, ht⟩ :=
        Subtype.ext h1
      rw [hsub]
      exact hβ_ne t ht
    obtain ⟨ℓ, hℓ_cont, hℓ_exp⟩ := exists_continuous_log_of_convex
      isCompact_Icc (convex_Icc (0 : ℝ) 1) ⟨0, left_mem_Icc.mpr zero_le_one⟩
      (fun t => βext t - a) hβext_cont hβext_ne
    let e : Icc (0 : ℝ) 1 ≃ₜ K := hβ.toHomeomorph
    let gK : C(K, ℂ) :=
      ⟨fun z => ℓ (e.symm z).1,
        hℓ_cont.comp_continuous (continuous_subtype_val.comp e.symm.continuous)
          (fun z => (e.symm z).2)⟩
    obtain ⟨g, hg_eq⟩ := ContinuousMap.exists_restrict_eq hK_closed gK
    have hg_exp : ∀ z ∈ K, Complex.exp (g z) = z - a := by
      intro z hz
      have h1 : g z = gK ⟨z, hz⟩ := by
        have := congrFun (congrArg DFunLike.coe hg_eq) ⟨z, hz⟩
        simpa using this
      rw [h1]
      dsimp [gK]
      have h2 := hℓ_exp (e.symm ⟨z, hz⟩).1 (e.symm ⟨z, hz⟩).2
      have hcl : max 0 (min 1 (e.symm ⟨z, hz⟩).1) = (e.symm ⟨z, hz⟩).1 := by
        rw [min_eq_right (e.symm ⟨z, hz⟩).2.2, max_eq_right (e.symm ⟨z, hz⟩).2.1]
      have hsub : (⟨max 0 (min 1 (e.symm ⟨z, hz⟩).1), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩ : Icc (0 : ℝ) 1) = e.symm ⟨z, hz⟩ :=
        Subtype.ext hcl
      rw [h2]
      dsimp [βext]
      rw [hsub]
      have hez : β (e.symm ⟨z, hz⟩) = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)
      rw [hez]
    let H (z : ℂ) : ℂ := if z ∈ U then Complex.exp (g z) else z - a
    have hU_front : frontier U ⊆ K := by
      intro z hz
      by_contra hzk
      have hz_cl : z ∈ closure U := hz.1
      have hcl_sub : closure U ∩ Kᶜ ⊆ U := by
        intro w ⟨hwcl, hwKc⟩
        by_contra hwU
        have hW_open : IsOpen (connectedComponentIn Kᶜ w) := hKc_open.connectedComponentIn
        have hW_disj : Disjoint (connectedComponentIn Kᶜ w) U := by
          rw [Set.disjoint_left]
          intro y hy1 hy2
          have : U = connectedComponentIn Kᶜ w :=
            (connectedComponentIn_eq hy2).trans (connectedComponentIn_eq hy1).symm
          exact hwU (this ▸ mem_connectedComponentIn hwKc)
        have hW_nhds : connectedComponentIn Kᶜ w ∈ 𝓝 w :=
          hW_open.mem_nhds (mem_connectedComponentIn hwKc)
        obtain ⟨y, hyW, hyU⟩ := mem_closure_iff_nhds.mp hwcl _ hW_nhds
        exact Set.disjoint_left.mp hW_disj hyW hyU
      have hzU : z ∈ U := hcl_sub ⟨hz_cl, hzk⟩
      exact hz.2 (hU_open.interior_eq.symm ▸ hzU)
    have hH_cont : Continuous H := by
      rw [continuous_iff_continuousAt]
      intro z
      have hsub_cont : Continuous (fun w : ℂ => w - a) := continuous_id.sub continuous_const
      by_cases hzU : z ∈ U
      · refine ((Complex.continuous_exp.comp g.continuous).continuousAt).congr ?_
        filter_upwards [hU_open.mem_nhds hzU] with w hw
        simp [H, hw]
      · by_cases hzcl : z ∈ closure U
        · have hzK : z ∈ K := hU_front ⟨hzcl, fun h => hzU (interior_subset h)⟩
          have hval : Complex.exp (g z) = z - a := hg_exp z hzK
          rw [Metric.continuousAt_iff]
          intro ε hε
          obtain ⟨δ1, hδ1, h1⟩ := Metric.continuousAt_iff.mp ((Complex.continuous_exp.comp g.continuous).continuousAt (x := z)) ε hε
          obtain ⟨δ2, hδ2, h2⟩ := Metric.continuousAt_iff.mp (hsub_cont.continuousAt (x := z)) ε hε
          refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun w hw => ?_⟩
          simp only [H, hzU, ↓reduceIte]
          split_ifs with hwU
          · rw [← hval]; exact h1 (lt_of_lt_of_le hw (min_le_left _ _))
          · exact h2 (lt_of_lt_of_le hw (min_le_right _ _))
        · refine (hsub_cont.continuousAt).congr ?_
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hzcl] with w hw
          have hwU : w ∉ U := fun h => hw (subset_closure h)
          simp [H, hwU]
    have hH_ne : ∀ z, H z ≠ 0 := by
      intro z
      dsimp [H]
      split_ifs with hzU
      · exact Complex.exp_ne_zero _
      · intro h0
        have : z = a := sub_eq_zero.mp h0
        exact hzU (this ▸ mem_connectedComponentIn ha)
    let R : ℝ := ‖a‖ + max M 1 + 1
    have hR : 0 < R := by positivity
    have hH_bd : ∀ z, dist z a = R → H z = z - a := by
      intro z hz
      have hzU : z ∉ U := by
        intro hzU
        have hle := mem_closedBall_zero_iff.mp (hU_bdd hzU)
        have htri : dist z a ≤ ‖z‖ + ‖a‖ := by
          rw [dist_eq_norm]; exact norm_sub_le z a
        dsimp [R] at hz
        linarith
      simp [H, hzU]
    exact no_nonvanishing_disk_extension a hR H hH_cont.continuousOn (fun z _ => hH_ne z) hH_bd
  have hU_inf_eq : Kᶜ = U_inf := Set.Subset.antisymm hall (connectedComponentIn_subset Kᶜ (R0 : ℂ))
  rw [hU_inf_eq]
  exact isConnected_connectedComponentIn_iff.mpr hR0_mem

/- ### Part 3: Maehara (1984) Bounded Interior Construction and Frontier Equality -/

/-- A continuous injective map from a compact space to a T2 space is an embedding. -/
lemma isEmbedding_of_compact_injective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space Y] {f : X → Y} (hc : Continuous f) (hinj : Function.Injective f) :
    IsEmbedding f := by
  refine ⟨⟨?_⟩, hinj⟩
  refine TopologicalSpace.ext_isClosed fun s => ?_
  rw [isClosed_induced_iff]
  constructor
  · intro hs
    exact ⟨f '' s, hc.isClosedMap s hs, hinj.preimage_image s⟩
  · rintro ⟨t, ht, rfl⟩
    exact ht.preimage hc

lemma circle_exp_two_pi : Circle.exp (2 * Real.pi) = 1 := by
  apply Subtype.ext
  rw [Circle.coe_exp]
  push_cast
  exact Complex.exp_two_pi_mul_I

/-- `Circle.exp` is injective on any two angles strictly less than `2π` apart. -/
lemma circle_exp_inj_of_abs_sub_lt {a b : ℝ} (h : |a - b| < 2 * Real.pi)
    (heq : Circle.exp a = Circle.exp b) : a = b := by
  have hcoe : Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I) := by
    simpa [Circle.coe_exp] using congrArg (fun z : Circle => (z : ℂ)) heq
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hcoe
  have hreal : a - b = (n : ℝ) * (2 * Real.pi) := by
    have hmul := congrArg (fun z : ℂ => z.im) hn
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, sub_zero,
      Complex.add_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat] at hmul
    linarith
  have habs : |(n : ℝ)| * (2 * Real.pi) < 2 * Real.pi := by
    calc |(n : ℝ)| * (2 * Real.pi)
        = |(n : ℝ)| * |2 * Real.pi| := by rw [abs_of_pos Real.two_pi_pos]
      _ = |(n : ℝ) * (2 * Real.pi)| := (abs_mul _ _).symm
      _ = |a - b| := by rw [hreal]
      _ < 2 * Real.pi := h
  have hnlt : |(n : ℝ)| < 1 := by nlinarith [Real.two_pi_pos]
  have hn0 : n = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      have : (1 : ℤ) ≤ |n| := Int.one_le_abs hne
      exact_mod_cast this
    linarith
  rw [hn0] at hreal
  simp at hreal
  linarith

/-- Every point on `Circle` equals `Circle.exp θ` for some `θ ∈ (-π, π]`. -/
lemma circle_exists_angle (z : Circle) :
    ∃ θ ∈ Ioc (-Real.pi) Real.pi, Circle.exp θ = z := by
  refine ⟨Complex.arg (z : ℂ), Complex.arg_mem_Ioc (z : ℂ), ?_⟩
  apply Subtype.ext
  rw [Circle.coe_exp]
  have hnorm : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
  have := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  rw [hnorm, Complex.ofReal_one, one_mul] at this
  exact this

/-- Concatenation of two continuous paths on `[0, 1]` matching at the midpoint. -/
noncomputable def pathConcat (α β : ℝ → ℂ) (t : ℝ) : ℂ :=
  if t ≤ 1 / 2 then α (2 * t) else β (2 * t - 1)

lemma pathConcat_zero (α β : ℝ → ℂ) : pathConcat α β 0 = α 0 := by
  dsimp [pathConcat]; rw [if_pos (by norm_num)]; norm_num

lemma pathConcat_one (α β : ℝ → ℂ) : pathConcat α β 1 = β 1 := by
  dsimp [pathConcat]; rw [if_neg (by norm_num)]; norm_num

lemma pathConcat_cases (α β : ℝ → ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∃ r ∈ Icc (0 : ℝ) 1, pathConcat α β t = α r) ∨
    (∃ r ∈ Icc (0 : ℝ) 1, pathConcat α β t = β r) := by
  dsimp [pathConcat]
  split_ifs with h
  · exact Or.inl ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, rfl⟩
  · exact Or.inr ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, rfl⟩

lemma pathConcat_continuousOn {α β : ℝ → ℂ}
    (hα : ContinuousOn α (Icc 0 1)) (hβ : ContinuousOn β (Icc 0 1)) (hjoin : α 1 = β 0) :
    ContinuousOn (pathConcat α β) (Icc 0 1) := by
  have h1 : ContinuousOn (pathConcat α β) (Icc 0 (1 / 2)) := by
    have hc : ContinuousOn (fun t : ℝ => α (2 * t)) (Icc 0 (1 / 2)) :=
      hα.comp (continuous_const.mul continuous_id).continuousOn
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    exact hc.congr fun t ht => by dsimp [pathConcat]; rw [if_pos ht.2]
  have h2 : ContinuousOn (pathConcat α β) (Icc (1 / 2) 1) := by
    have hc : ContinuousOn (fun t : ℝ => β (2 * t - 1)) (Icc (1 / 2) 1) :=
      hβ.comp ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    refine hc.congr fun t ht => ?_
    dsimp [pathConcat]
    split_ifs with hle
    · have ht_eq : t = 1 / 2 := le_antisymm hle ht.1
      subst ht_eq
      norm_num [hjoin]
    · rfl
  have hunion : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
    (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  rw [hunion]
  exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc

/-- Straight line segment path from `p` to `q` in `ℂ` parameterized by `[0, 1]`. -/
def segPath (p q : ℂ) (t : ℝ) : ℂ := ((1 - t : ℝ) : ℂ) * p + (t : ℂ) * q

lemma segPath_zero (p q : ℂ) : segPath p q 0 = p := by simp [segPath]
lemma segPath_one (p q : ℂ) : segPath p q 1 = q := by simp [segPath]

lemma segPath_continuousOn (p q : ℂ) : ContinuousOn (segPath p q) (Icc 0 1) := by
  unfold segPath
  fun_prop

lemma segPath_re (p q : ℂ) (t : ℝ) : (segPath p q t).re = (1 - t) * p.re + t * q.re := by
  simp [segPath]

lemma segPath_im (p q : ℂ) (t : ℝ) : (segPath p q t).im = (1 - t) * p.im + t * q.im := by
  simp [segPath]

/-- Complex wrapper for the Crossbar Lemma on a rectangle `[a, b] × [c, d] ⊆ ℂ`. -/
lemma crossbar_complex {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (α β : ℝ → ℂ)
    (hα_cont : ContinuousOn α (Icc 0 1)) (hβ_cont : ContinuousOn β (Icc 0 1))
    (hα_in : ∀ t ∈ Icc (0 : ℝ) 1, a ≤ (α t).re ∧ (α t).re ≤ b ∧ c ≤ (α t).im ∧ (α t).im ≤ d)
    (hβ_in : ∀ t ∈ Icc (0 : ℝ) 1, a ≤ (β t).re ∧ (β t).re ≤ b ∧ c ≤ (β t).im ∧ (β t).im ≤ d)
    (hα0 : (α 0).re = a) (hα1 : (α 1).re = b)
    (hβ0 : (β 0).im = c) (hβ1 : (β 1).im = d) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, α s = β t := by
  have hα_prod : ContinuousOn (fun t => ((α t).re, (α t).im)) (Icc 0 1) :=
    (Complex.continuous_re.comp_continuousOn hα_cont).prodMk
      (Complex.continuous_im.comp_continuousOn hα_cont)
  have hβ_prod : ContinuousOn (fun t => ((β t).re, (β t).im)) (Icc 0 1) :=
    (Complex.continuous_re.comp_continuousOn hβ_cont).prodMk
      (Complex.continuous_im.comp_continuousOn hβ_cont)
  obtain ⟨s, hs, t, ht, heq⟩ := crossbar hab hcd
    (fun t => ((α t).re, (α t).im)) (fun t => ((β t).re, (β t).im))
    hα_prod hβ_prod
    (fun t ht => ⟨⟨(hα_in t ht).1, (hα_in t ht).2.1⟩, ⟨(hα_in t ht).2.2.1, (hα_in t ht).2.2.2⟩⟩)
    (fun t ht => ⟨⟨(hβ_in t ht).1, (hβ_in t ht).2.1⟩, ⟨(hβ_in t ht).2.2.1, (hβ_in t ht).2.2.2⟩⟩)
    hα0 hα1 hβ0 hβ1
  exact ⟨s, hs, t, ht, Complex.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)⟩

/-- Frontier of any connected component of the complement of a closed set `K` lies inside `K`. -/
lemma frontier_connectedComponentIn_compl_subset {K : Set ℂ} (hK : IsClosed K) (z₀ : ℂ) :
    frontier (connectedComponentIn Kᶜ z₀) ⊆ K := by
  let U := connectedComponentIn Kᶜ z₀
  have hU_open : IsOpen U := hK.isOpen_compl.connectedComponentIn
  intro z hz
  by_contra hzk
  have hcl_sub : closure U ∩ Kᶜ ⊆ U := by
    intro w ⟨hwcl, hwKc⟩
    by_contra hwU
    have hW_open : IsOpen (connectedComponentIn Kᶜ w) := hK.isOpen_compl.connectedComponentIn
    have hW_disj : Disjoint (connectedComponentIn Kᶜ w) U := by
      rw [Set.disjoint_left]
      intro y hy1 hy2
      have : U = connectedComponentIn Kᶜ w :=
        (connectedComponentIn_eq hy2).trans (connectedComponentIn_eq hy1).symm
      exact hwU (this ▸ mem_connectedComponentIn hwKc)
    have hW_nhds : connectedComponentIn Kᶜ w ∈ 𝓝 w :=
      hW_open.mem_nhds (mem_connectedComponentIn hwKc)
    obtain ⟨y, hyW, hyU⟩ := mem_closure_iff_nhds.mp hwcl _ hW_nhds
    exact Set.disjoint_left.mp hW_disj hyW hyU
  exact hz.2 (hU_open.interior_eq.symm ▸ hcl_sub ⟨hz.1, hzk⟩)

/-- Helper: `1 / (n + 2) → 0` as `n → ∞`. -/
lemma tendsto_one_div_add_two :
    Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  ring

/-- Maehara Claim A: The southern arc `Js` hits the midline `{0} × [-2, m.im]`. -/
lemma maehara_exists_south_below_m
    {J Jn Js : Set ℂ} {γs subArc : ℝ → ℂ} {l m : ℂ}
    (hγs_cont : Continuous γs) (hγs0 : γs 0 = -1) (hγs1 : γs 1 = 1)
    (hJs_def : Js = γs '' Icc 0 1) (hJn_sub : Jn ⊆ J) (hJs_sub : Js ⊆ J)
    (hJ_bounds : ∀ z ∈ J, -1 ≤ z.re ∧ z.re ≤ 1 ∧ -2 < z.im ∧ z.im < 2 ∧
      (z.re = -1 → z = -1) ∧ (z.re = 1 → z = 1))
    (hns_disj : ∀ z ∈ Jn, z ∈ Js → z = -1 ∨ z = 1)
    (hl_in_Jn : l ∈ Jn) (hl_re : l.re = 0) (hl_im_ge : -2 ≤ l.im) (hl_im_lt : l.im < 2)
    (hl_max : ∀ z ∈ J, z.re = 0 → -2 ≤ z.im → z.im ≤ 2 → z.im ≤ l.im)
    (hl_ne_pm1 : l ≠ -1 ∧ l ≠ 1)
    (hm_re : m.re = 0) (hm_im_gt : -2 < m.im) (hm_im_le : m.im ≤ 2)
    (hsubArc_cont : ContinuousOn subArc (Icc 0 1))
    (hsubArc_0 : subArc 0 = m) (hsubArc_1 : subArc 1 = l)
    (hsubArc_in_Jn : ∀ t ∈ Icc (0 : ℝ) 1, subArc t ∈ Jn)
    (hsubArc_not_Js : ∀ t ∈ Icc (0 : ℝ) 1, subArc t ∉ Js) :
    (Js ∩ {z : ℂ | z.re = 0 ∧ -2 ≤ z.im ∧ z.im ≤ m.im}).Nonempty := by
  let β_upper := pathConcat subArc (segPath l (2 * Complex.I))
  let β_full := pathConcat (segPath (-2 * Complex.I) m) β_upper
  have hβu_cont : ContinuousOn β_upper (Icc 0 1) :=
    pathConcat_continuousOn hsubArc_cont (segPath_continuousOn _ _)
      (hsubArc_1.trans (segPath_zero _ _).symm)
  have hβ_cont : ContinuousOn β_full (Icc 0 1) :=
    pathConcat_continuousOn (segPath_continuousOn _ _) hβu_cont
      (by dsimp only [β_upper]; rw [segPath_one, pathConcat_zero, hsubArc_0])
  have hβ_in : ∀ t ∈ Icc (0 : ℝ) 1,
      -1 ≤ (β_full t).re ∧ (β_full t).re ≤ 1 ∧ -2 ≤ (β_full t).im ∧ (β_full t).im ≤ 2 := by
    intro t ht
    rcases pathConcat_cases (segPath (-2 * Complex.I) m) β_upper ht with ⟨r, hr, hrt⟩ | ⟨r, hr, hrt⟩
    · change β_full t = segPath (-2 * Complex.I) m r at hrt
      rw [hrt]
      have hre : (segPath (-2 * Complex.I) m r).re = 0 := by rw [segPath_re]; simp [hm_re]
      have him : (segPath (-2 * Complex.I) m r).im = (1 - r) * (-2) + r * m.im := by
        rw [segPath_im]; simp
      exact ⟨by linarith, by linarith, by nlinarith [hr.1, hr.2], by nlinarith [hr.1, hr.2]⟩
    · change β_full t = β_upper r at hrt
      rw [hrt]
      rcases pathConcat_cases subArc (segPath l (2 * Complex.I)) hr with ⟨u, hu, hut⟩ | ⟨u, hu, hut⟩
      · change β_upper r = subArc u at hut
        rw [hut]
        have hb := hJ_bounds (subArc u) (hJn_sub (hsubArc_in_Jn u hu))
        exact ⟨hb.1, hb.2.1, hb.2.2.1.le, hb.2.2.2.1.le⟩
      · change β_upper r = segPath l (2 * Complex.I) u at hut
        rw [hut]
        have hre : (segPath l (2 * Complex.I) u).re = 0 := by rw [segPath_re]; simp [hl_re]
        have him : (segPath l (2 * Complex.I) u).im = (1 - u) * l.im + u * 2 := by
          rw [segPath_im]; simp
        exact ⟨by linarith, by linarith, by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
  obtain ⟨u, hu, t, ht, heq⟩ := crossbar_complex (by norm_num : (-1 : ℝ) < 1)
    (by norm_num : (-2 : ℝ) < 2) γs β_full hγs_cont.continuousOn hβ_cont
    (fun u hu => by
      have hb := hJ_bounds (γs u) (hJs_sub (hJs_def ▸ ⟨u, hu, rfl⟩))
      exact ⟨hb.1, hb.2.1, hb.2.2.1.le, hb.2.2.2.1.le⟩)
    hβ_in
    (by simp [hγs0]) (by simp [hγs1])
    (by simp [β_full, pathConcat_zero, segPath_zero])
    (by simp [β_full, β_upper, pathConcat_one, segPath_one])
  have hmem_Js : β_full t ∈ Js := heq ▸ hJs_def ▸ ⟨u, hu, rfl⟩
  rcases pathConcat_cases (segPath (-2 * Complex.I) m) β_upper ht with ⟨r, hr, hrt⟩ | ⟨r, hr, hrt⟩
  · change β_full t = segPath (-2 * Complex.I) m r at hrt
    refine ⟨β_full t, hmem_Js, ?_⟩
    rw [hrt]
    have hre : (segPath (-2 * Complex.I) m r).re = 0 := by rw [segPath_re]; simp [hm_re]
    have him : (segPath (-2 * Complex.I) m r).im = (1 - r) * (-2) + r * m.im := by
      rw [segPath_im]; simp
    exact ⟨hre, by nlinarith [hr.1, hr.2], by nlinarith [hr.1, hr.2]⟩
  · change β_full t = β_upper r at hrt
    rw [hrt] at hmem_Js
    rcases pathConcat_cases subArc (segPath l (2 * Complex.I)) hr with ⟨v, hv, hvt⟩ | ⟨v, hv, hvt⟩
    · change β_upper r = subArc v at hvt
      exact absurd (hvt ▸ hmem_Js) (hsubArc_not_Js v hv)
    · change β_upper r = segPath l (2 * Complex.I) v at hvt
      rw [hvt] at hmem_Js
      have hre : (segPath l (2 * Complex.I) v).re = 0 := by rw [segPath_re]; simp [hl_re]
      have him : (segPath l (2 * Complex.I) v).im = (1 - v) * l.im + v * 2 := by
        rw [segPath_im]; simp
      have hle : (segPath l (2 * Complex.I) v).im ≤ l.im :=
        hl_max _ (hJs_sub hmem_Js) hre (by nlinarith [hv.1, hv.2]) (by nlinarith [hv.1, hv.2])
      have hv0 : v = 0 := by nlinarith [hv.1, hv.2]
      rw [hv0, segPath_zero] at hmem_Js
      rcases hns_disj l hl_in_Jn hmem_Js with h | h
      · exact absurd h hl_ne_pm1.1
      · exact absurd h hl_ne_pm1.2

/-- Maehara Claim B: The connected component `U` of `z0` in `Jᶜ` stays inside `E = [-1, 1] × [-2, 2]`. -/
lemma maehara_component_subset_box
    {J Jn Js : Set ℂ} {γn γs subArc : ℝ → ℂ} {l m p z0 : ℂ}
    (hJ_closed : IsClosed J)
    (hγn_cont : Continuous γn) (hγs_cont : Continuous γs)
    (hγn0 : γn 0 = -1) (hγn1 : γn 1 = 1) (hγs0 : γs 0 = -1) (hγs1 : γs 1 = 1)
    (hJn_def : Jn = γn '' Icc 0 1) (hJs_def : Js = γs '' Icc 0 1)
    (hJn_sub : Jn ⊆ J) (hJs_sub : Js ⊆ J)
    (hpm1_in_J : (-1 : ℂ) ∈ J ∧ (1 : ℂ) ∈ J)
    (hJ_bounds : ∀ z ∈ J, -1 ≤ z.re ∧ z.re ≤ 1 ∧ -2 < z.im ∧ z.im < 2 ∧
      (z.re = -1 → z = -1) ∧ (z.re = 1 → z = 1))
    (hns_disj : ∀ z ∈ Jn, z ∈ Js → z = -1 ∨ z = 1)
    (hl_in_Jn : l ∈ Jn) (hl_re : l.re = 0) (hl_im_ge : -2 ≤ l.im) (hl_im_lt : l.im < 2)
    (hl_max : ∀ z ∈ J, z.re = 0 → -2 ≤ z.im → z.im ≤ 2 → z.im ≤ l.im)
    (hl_ne_pm1 : l ≠ -1 ∧ l ≠ 1)
    (hm_re : m.re = 0) (hm_im_gt : -2 < m.im) (hm_im_le : m.im ≤ 2)
    (hm_min : ∀ z ∈ Jn, z.re = 0 → -2 ≤ z.im → z.im ≤ 2 → m.im ≤ z.im)
    (hp_im_gt : -2 < p.im) (hp_lt_m : p.im < m.im)
    (hp_max : ∀ z ∈ Js, z.re = 0 → -2 ≤ z.im → z.im ≤ m.im → z.im ≤ p.im)
    (hz0_re : z0.re = 0) (hz0_im : z0.im = (p.im + m.im) / 2) (hz0_not_J : z0 ∈ Jᶜ)
    (hsubArc_cont : ContinuousOn subArc (Icc 0 1))
    (hsubArc_0 : subArc 0 = m) (hsubArc_1 : subArc 1 = l)
    (hsubArc_in_Jn : ∀ t ∈ Icc (0 : ℝ) 1, subArc t ∈ Jn)
    (hsubArc_not_Js : ∀ t ∈ Icc (0 : ℝ) 1, subArc t ∉ Js) :
    connectedComponentIn Jᶜ z0 ⊆ {z : ℂ | -1 ≤ z.re ∧ z.re ≤ 1 ∧ -2 ≤ z.im ∧ z.im ≤ 2} := by
  let U : Set ℂ := connectedComponentIn Jᶜ z0
  let E : Set ℂ := {z : ℂ | -1 ≤ z.re ∧ z.re ≤ 1 ∧ -2 ≤ z.im ∧ z.im ≤ 2}
  let E_int : Set ℂ := {z : ℂ | -1 < z.re ∧ z.re < 1 ∧ -2 < z.im ∧ z.im < 2}
  have hU_open : IsOpen U := hJ_closed.isOpen_compl.connectedComponentIn
  have hU_conn : IsConnected U := isConnected_connectedComponentIn_iff.mpr hz0_not_J
  have hU_sub_Jc : U ⊆ Jᶜ := connectedComponentIn_subset Jᶜ z0
  have hE_int_open : IsOpen E_int := by
    have : E_int = ((fun z : ℂ => z.re) ⁻¹' Ioo (-1) 1) ∩ ((fun z : ℂ => z.im) ⁻¹' Ioo (-2) 2) := by
      ext z; simp [E_int, and_assoc]
    rw [this]
    exact (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
  have hE_closed : IsClosed E := by
    have : E = ((fun z : ℂ => z.re) ⁻¹' Icc (-1) 1) ∩ ((fun z : ℂ => z.im) ⁻¹' Icc (-2) 2) := by
      ext z; simp [E, and_assoc]
    rw [this]
    exact (isClosed_Icc.preimage Complex.continuous_re).inter (isClosed_Icc.preimage Complex.continuous_im)
  intro w hw
  by_contra hwE
  have hU_pc : IsPathConnected U := hU_open.isConnected_iff_isPathConnected.mp hU_conn
  obtain ⟨σ, hσ_mem⟩ := hU_pc.joinedIn z0 (mem_connectedComponentIn hz0_not_J) w hw
  let σ' (t : ℝ) : ℂ := σ (Set.projIcc 0 1 zero_le_one t)
  have hσ'_cont : Continuous σ' := σ.continuous.comp continuous_projIcc
  have hσ'_in_U : ∀ t : ℝ, σ' t ∈ U := fun t => hσ_mem (Set.projIcc 0 1 zero_le_one t)
  have hσ'_0 : σ' 0 = z0 := by dsimp [σ']; rw [Set.projIcc_left]; exact σ.source
  have hσ'_1 : σ' 1 = w := by dsimp [σ']; rw [Set.projIcc_right]; exact σ.target
  let S_exit : Set ℝ := Icc 0 1 ∩ σ' ⁻¹' E_intᶜ
  have hS_closed : IsClosed S_exit := isClosed_Icc.inter (hE_int_open.isClosed_compl.preimage hσ'_cont)
  have hS_comp : IsCompact S_exit := isCompact_Icc.of_isClosed_subset hS_closed Set.inter_subset_left
  have hS_ne : S_exit.Nonempty := ⟨1, right_mem_Icc.mpr zero_le_one, fun h => by
    show False; change σ' 1 ∈ E_int at h; rw [hσ'_1] at h
    exact hwE ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩⟩
  obtain ⟨tstar, htstar_mem, htstar_min⟩ := hS_comp.exists_isMinOn hS_ne continuousOn_id
  have hz0_int : z0 ∈ E_int := ⟨by rw [hz0_re]; norm_num, by rw [hz0_re]; norm_num,
    by rw [hz0_im]; linarith, by rw [hz0_im]; linarith⟩
  have htstar_pos : 0 < tstar := lt_of_le_of_ne htstar_mem.1.1 fun h0 =>
    htstar_mem.2 (by rw [← h0, hσ'_0]; exact hz0_int)
  have hσ'_in_E : ∀ t ∈ Icc (0 : ℝ) tstar, σ' t ∈ E := by
    intro t ht
    by_cases hlt : t < tstar
    · have hint : σ' t ∈ E_int := by
        by_contra hnot
        have hle : tstar ≤ t := htstar_min ⟨⟨ht.1, ht.2.trans htstar_mem.1.2⟩, hnot⟩
        linarith
      exact ⟨hint.1.le, hint.2.1.le, hint.2.2.1.le, hint.2.2.2.le⟩
    · have hteq : t = tstar := le_antisymm ht.2 (not_lt.mp hlt)
      rw [hteq]
      have hlim : Tendsto (fun n : ℕ => σ' (tstar * (1 - 1 / ((n : ℝ) + 2)))) atTop (𝓝 (σ' tstar)) := by
        refine hσ'_cont.continuousAt.tendsto.comp ?_
        have h1 : Tendsto (fun n : ℕ => 1 - (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub tendsto_one_div_add_two
        simpa using h1.const_mul tstar
      refine hE_closed.mem_of_tendsto hlim (Eventually.of_forall fun n => ?_)
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hfrac_lt : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one hpos]; linarith
      have harg_ge : 0 ≤ tstar * (1 - 1 / ((n : ℝ) + 2)) := mul_nonneg htstar_pos.le (by linarith)
      have harg_lt : tstar * (1 - 1 / ((n : ℝ) + 2)) < tstar := by
        have : 0 < tstar * (1 / ((n : ℝ) + 2)) := mul_pos htstar_pos (by positivity)
        linarith
      have hint : σ' (tstar * (1 - 1 / ((n : ℝ) + 2))) ∈ E_int := by
        by_contra hnot
        have hle : tstar ≤ tstar * (1 - 1 / ((n : ℝ) + 2)) :=
          htstar_min ⟨⟨harg_ge, harg_lt.le.trans htstar_mem.1.2⟩, hnot⟩
        linarith
      exact ⟨hint.1.le, hint.2.1.le, hint.2.2.1.le, hint.2.2.2.le⟩
  let q : ℂ := σ' tstar
  have hq_E : q ∈ E := hσ'_in_E tstar ⟨htstar_pos.le, le_refl _⟩
  have hq_not_int : q ∉ E_int := htstar_mem.2
  have hq_not_J : q ∉ J := hU_sub_Jc (hσ'_in_U tstar)
  have hq_bd : q.re = -1 ∨ q.re = 1 ∨ q.im = -2 ∨ q.im = 2 := by
    by_contra hnone; push Not at hnone
    exact hq_not_int ⟨lt_of_le_of_ne hq_E.1 (Ne.symm hnone.1),
      lt_of_le_of_ne hq_E.2.1 hnone.2.1,
      lt_of_le_of_ne hq_E.2.2.1 (Ne.symm hnone.2.2.1),
      lt_of_le_of_ne hq_E.2.2.2 hnone.2.2.2⟩
  have hq_im_ne : q.im ≠ 0 := by
    intro him0
    rcases hq_bd with h | h | h | h
    · have hqm1 : q = -1 := Complex.ext (by simp [h]) (by simp [him0])
      exact hq_not_J (hqm1 ▸ hpm1_in_J.1)
    · have hqp1 : q = 1 := Complex.ext (by simp [h]) (by simp [him0])
      exact hq_not_J (hqp1 ▸ hpm1_in_J.2)
    · linarith
    · linarith
  let σ_res (t : ℝ) : ℂ := σ' (t * tstar)
  have hσ_res_cont : ContinuousOn σ_res (Icc 0 1) :=
    (hσ'_cont.comp (continuous_id.mul continuous_const)).continuousOn
  have hσ_res_in_E : ∀ t ∈ Icc (0 : ℝ) 1, σ_res t ∈ E := fun t ht =>
    hσ'_in_E (t * tstar) ⟨mul_nonneg ht.1 htstar_pos.le, by nlinarith [ht.2]⟩
  have hσ_res_not_J : ∀ t ∈ Icc (0 : ℝ) 1, σ_res t ∉ J := fun t _ =>
    hU_sub_Jc (hσ'_in_U (t * tstar))
  rcases lt_or_gt_of_ne hq_im_ne with hq_neg | hq_pos
  · -- Case 2: q.im < 0 -> bottom-to-top path βm disjoint from Js.
    let q_bot : ℂ := (q.re : ℂ) + (-2 : ℂ) * Complex.I
    let σ_rev (t : ℝ) : ℂ := σ_res (1 - t)
    have hσ_rev_cont : ContinuousOn σ_rev (Icc 0 1) :=
      hσ_res_cont.comp (continuous_const.sub continuous_id).continuousOn
        (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    let p1 := pathConcat (segPath q_bot q) σ_rev
    let p2_tail := pathConcat subArc (segPath l (2 * Complex.I))
    let p2 := pathConcat (segPath z0 m) p2_tail
    let βm := pathConcat p1 p2
    have hp1_cont : ContinuousOn p1 (Icc 0 1) :=
      pathConcat_continuousOn (segPath_continuousOn _ _) hσ_rev_cont
        (by rw [segPath_one]; simp [σ_rev, σ_res, q])
    have hp2_cont : ContinuousOn p2 (Icc 0 1) :=
      pathConcat_continuousOn (segPath_continuousOn _ _)
        (pathConcat_continuousOn hsubArc_cont (segPath_continuousOn _ _)
          (hsubArc_1.trans (segPath_zero _ _).symm))
        (by dsimp only [p2_tail]; rw [segPath_one, pathConcat_zero, hsubArc_0])
    have hβm_cont : ContinuousOn βm (Icc 0 1) :=
      pathConcat_continuousOn hp1_cont hp2_cont
        (by dsimp only [p1, p2]; rw [pathConcat_one, pathConcat_zero, segPath_zero]; simp [σ_rev, σ_res, hσ'_0])
    have hβm_in_E : ∀ t ∈ Icc (0 : ℝ) 1,
        -1 ≤ (βm t).re ∧ (βm t).re ≤ 1 ∧ -2 ≤ (βm t).im ∧ (βm t).im ≤ 2 := by
      intro t ht
      rcases pathConcat_cases p1 p2 ht with ⟨r, hr, hrt⟩ | ⟨r, hr, hrt⟩
      · change βm t = p1 r at hrt; rw [hrt]
        rcases pathConcat_cases (segPath q_bot q) σ_rev hr with ⟨v, hv, hvt⟩ | ⟨v, hv, hvt⟩
        · change p1 r = segPath q_bot q v at hvt; rw [hvt]
          have hre : (segPath q_bot q v).re = q.re := by rw [segPath_re]; simp [q_bot]; ring
          have him : (segPath q_bot q v).im = (1 - v) * (-2) + v * q.im := by
            rw [segPath_im]; simp [q_bot]
          exact ⟨by linarith [hq_E.1], by linarith [hq_E.2.1],
            by nlinarith [hv.1, hv.2, hq_E.2.2.1], by nlinarith [hv.1, hv.2, hq_E.2.2.2]⟩
        · change p1 r = σ_rev v at hvt; rw [hvt]
          have hE := hσ_res_in_E (1 - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩
          exact ⟨hE.1, hE.2.1, hE.2.2.1, hE.2.2.2⟩
      · change βm t = p2 r at hrt; rw [hrt]
        rcases pathConcat_cases (segPath z0 m) p2_tail hr with ⟨v, hv, hvt⟩ | ⟨v, hv, hvt⟩
        · change p2 r = segPath z0 m v at hvt; rw [hvt]
          have hre : (segPath z0 m v).re = 0 := by rw [segPath_re]; simp [hz0_re, hm_re]
          have him : (segPath z0 m v).im = (1 - v) * ((p.im + m.im) / 2) + v * m.im := by
            rw [segPath_im, hz0_im]
          exact ⟨by linarith, by linarith,
            by nlinarith [hv.1, hv.2], by nlinarith [hv.1, hv.2]⟩
        · change p2 r = p2_tail v at hvt; rw [hvt]
          rcases pathConcat_cases subArc (segPath l (2 * Complex.I)) hv with ⟨u, hu, hut⟩ | ⟨u, hu, hut⟩
          · change p2_tail v = subArc u at hut; rw [hut]
            have hb := hJ_bounds (subArc u) (hJn_sub (hsubArc_in_Jn u hu))
            exact ⟨hb.1, hb.2.1, hb.2.2.1.le, hb.2.2.2.1.le⟩
          · change p2_tail v = segPath l (2 * Complex.I) u at hut; rw [hut]
            have hre : (segPath l (2 * Complex.I) u).re = 0 := by rw [segPath_re]; simp [hl_re]
            have him : (segPath l (2 * Complex.I) u).im = (1 - u) * l.im + u * 2 := by
              rw [segPath_im]; simp
            exact ⟨by linarith, by linarith, by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
    obtain ⟨u, hu, t, ht, heq⟩ := crossbar_complex (by norm_num : (-1 : ℝ) < 1)
      (by norm_num : (-2 : ℝ) < 2) γs βm hγs_cont.continuousOn hβm_cont
      (fun u hu => by
        have hb := hJ_bounds (γs u) (hJs_sub (hJs_def ▸ ⟨u, hu, rfl⟩))
        exact ⟨hb.1, hb.2.1, hb.2.2.1.le, hb.2.2.2.1.le⟩)
      hβm_in_E
      (by simp [hγs0]) (by simp [hγs1])
      (by simp [βm, p1, pathConcat_zero, segPath_zero, q_bot])
      (by simp [βm, p2, p2_tail, pathConcat_one, segPath_one])
    have hJs_hit : βm t ∈ Js := heq ▸ hJs_def ▸ ⟨u, hu, rfl⟩
    rcases pathConcat_cases p1 p2 ht with ⟨r, hr, hrt⟩ | ⟨r, hr, hrt⟩
    · change βm t = p1 r at hrt; rw [hrt] at hJs_hit
      rcases pathConcat_cases (segPath q_bot q) σ_rev hr with ⟨v, hv, hvt⟩ | ⟨v, hv, hvt⟩
      · change p1 r = segPath q_bot q v at hvt; rw [hvt] at hJs_hit
        have hJ_hit : segPath q_bot q v ∈ J := hJs_sub hJs_hit
        have hre : (segPath q_bot q v).re = q.re := by rw [segPath_re]; simp [q_bot]; ring
        have him : (segPath q_bot q v).im = (1 - v) * (-2) + v * q.im := by
          rw [segPath_im]; simp [q_bot]
        have him_neg : (segPath q_bot q v).im < 0 := by
          rw [him]
          by_cases hv0 : v = 0
          · subst hv0; norm_num
          · have hv_pos : 0 < v := lt_of_le_of_ne hv.1 (Ne.symm hv0)
            have : v * q.im < 0 := mul_neg_of_pos_of_neg hv_pos hq_neg
            have : (1 - v) * (-2) ≤ 0 := by linarith [hv.2]
            linarith
        rcases hq_bd with h | h | h | h
        · have h1 := (hJ_bounds _ hJ_hit).2.2.2.2.1 (hre.trans h)
          rw [h1] at him_neg; norm_num at him_neg
        · have h1 := (hJ_bounds _ hJ_hit).2.2.2.2.2 (hre.trans h)
          rw [h1] at him_neg; norm_num at him_neg
        · have : (segPath q_bot q v).im = -2 := by rw [him, h]; ring
          linarith [(hJ_bounds _ hJ_hit).2.2.1]
        · linarith
      · change p1 r = σ_rev v at hvt; rw [hvt] at hJs_hit
        exact hσ_res_not_J (1 - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩ (hJs_sub hJs_hit)
    · change βm t = p2 r at hrt; rw [hrt] at hJs_hit
      rcases pathConcat_cases (segPath z0 m) p2_tail hr with ⟨v, hv, hvt⟩ | ⟨v, hv, hvt⟩
      · change p2 r = segPath z0 m v at hvt; rw [hvt] at hJs_hit
        have hre : (segPath z0 m v).re = 0 := by rw [segPath_re]; simp [hz0_re, hm_re]
        have him : (segPath z0 m v).im = (1 - v) * ((p.im + m.im) / 2) + v * m.im := by
          rw [segPath_im, hz0_im]
        have hle_m : (segPath z0 m v).im ≤ m.im := by nlinarith [hv.1, hv.2]
        have hgt_p : p.im < (segPath z0 m v).im := by nlinarith [hv.1, hv.2]
        have hle_p := hp_max _ hJs_hit hre (by nlinarith [hv.1, hv.2]) hle_m
        linarith
      · change p2 r = p2_tail v at hvt; rw [hvt] at hJs_hit
        rcases pathConcat_cases subArc (segPath l (2 * Complex.I)) hv with ⟨x, hx, hxt⟩ | ⟨x, hx, hxt⟩
        · change p2_tail v = subArc x at hxt
          exact hsubArc_not_Js x hx (hxt ▸ hJs_hit)
        · change p2_tail v = segPath l (2 * Complex.I) x at hxt; rw [hxt] at hJs_hit
          have hre : (segPath l (2 * Complex.I) x).re = 0 := by rw [segPath_re]; simp [hl_re]
          have him : (segPath l (2 * Complex.I) x).im = (1 - x) * l.im + x * 2 := by
            rw [segPath_im]; simp
          have hle := hl_max _ (hJs_sub hJs_hit) hre (by nlinarith [hx.1, hx.2]) (by nlinarith [hx.1, hx.2])
          have hx0 : x = 0 := by nlinarith [hx.1, hx.2]
          rw [hx0, segPath_zero] at hJs_hit
          rcases hns_disj l hl_in_Jn hJs_hit with h | h
          · exact hl_ne_pm1.1 h
          · exact hl_ne_pm1.2 h
  · -- Case 1: q.im > 0 -> bottom-to-top path βp disjoint from Jn.
    let q_top : ℂ := (q.re : ℂ) + (2 : ℂ) * Complex.I
    let p_tail := pathConcat σ_res (segPath q q_top)
    let βp := pathConcat (segPath (-2 * Complex.I) z0) p_tail
    have hpt_cont : ContinuousOn p_tail (Icc 0 1) :=
      pathConcat_continuousOn hσ_res_cont (segPath_continuousOn _ _)
        (by rw [segPath_zero]; simp [σ_res, q])
    have hβp_cont : ContinuousOn βp (Icc 0 1) :=
      pathConcat_continuousOn (segPath_continuousOn _ _) hpt_cont
        (by dsimp only [p_tail]; rw [segPath_one, pathConcat_zero]; simp [σ_res, hσ'_0])
    have hβp_in_E : ∀ t ∈ Icc (0 : ℝ) 1,
        -1 ≤ (βp t).re ∧ (βp t).re ≤ 1 ∧ -2 ≤ (βp t).im ∧ (βp t).im ≤ 2 := by
      intro t ht
      rcases pathConcat_cases (segPath (-2 * Complex.I) z0) p_tail ht with ⟨r, hr, hrt⟩ | ⟨r, hr, hrt⟩
      · change βp t = segPath (-2 * Complex.I) z0 r at hrt; rw [hrt]
        have hre : (segPath (-2 * Complex.I) z0 r).re = 0 := by rw [segPath_re]; simp [hz0_re]
        have him : (segPath (-2 * Complex.I) z0 r).im = (1 - r) * (-2) + r * ((p.im + m.im) / 2) := by
          rw [segPath_im, hz0_im]; simp
        exact ⟨by linarith, by linarith, by nlinarith [hr.1, hr.2], by nlinarith [hr.1, hr.2]⟩
      · change βp t = p_tail r at hrt; rw [hrt]
        rcases pathConcat_cases σ_res (segPath q q_top) hr with ⟨v, hv, hvt⟩ | ⟨v, hv, hvt⟩
        · change p_tail r = σ_res v at hvt; rw [hvt]
          have hE := hσ_res_in_E v hv
          exact ⟨hE.1, hE.2.1, hE.2.2.1, hE.2.2.2⟩
        · change p_tail r = segPath q q_top v at hvt; rw [hvt]
          have hre : (segPath q q_top v).re = q.re := by rw [segPath_re]; simp [q_top]; ring
          have him : (segPath q q_top v).im = (1 - v) * q.im + v * 2 := by
            rw [segPath_im]; simp [q_top]
          exact ⟨by linarith [hq_E.1], by linarith [hq_E.2.1],
            by nlinarith [hv.1, hv.2, hq_E.2.2.1], by nlinarith [hv.1, hv.2, hq_E.2.2.2]⟩
    obtain ⟨u, hu, t, ht, heq⟩ := crossbar_complex (by norm_num : (-1 : ℝ) < 1)
      (by norm_num : (-2 : ℝ) < 2) γn βp hγn_cont.continuousOn hβp_cont
      (fun u hu => by
        have hb := hJ_bounds (γn u) (hJn_sub (hJn_def ▸ ⟨u, hu, rfl⟩))
        exact ⟨hb.1, hb.2.1, hb.2.2.1.le, hb.2.2.2.1.le⟩)
      hβp_in_E
      (by simp [hγn0]) (by simp [hγn1])
      (by simp [βp, pathConcat_zero, segPath_zero])
      (by simp [βp, p_tail, pathConcat_one, segPath_one, q_top])
    have hJn_hit : βp t ∈ Jn := heq ▸ hJn_def ▸ ⟨u, hu, rfl⟩
    rcases pathConcat_cases (segPath (-2 * Complex.I) z0) p_tail ht with ⟨r, hr, hrt⟩ | ⟨r, hr, hrt⟩
    · change βp t = segPath (-2 * Complex.I) z0 r at hrt; rw [hrt] at hJn_hit
      have hre : (segPath (-2 * Complex.I) z0 r).re = 0 := by rw [segPath_re]; simp [hz0_re]
      have him : (segPath (-2 * Complex.I) z0 r).im = (1 - r) * (-2) + r * ((p.im + m.im) / 2) := by
        rw [segPath_im, hz0_im]; simp
      have hlt_m : (segPath (-2 * Complex.I) z0 r).im < m.im := by nlinarith [hr.1, hr.2]
      have hge_m := hm_min _ hJn_hit hre (by nlinarith [hr.1, hr.2]) (by nlinarith [hr.1, hr.2])
      linarith
    · change βp t = p_tail r at hrt; rw [hrt] at hJn_hit
      rcases pathConcat_cases σ_res (segPath q q_top) hr with ⟨v, hv, hvt⟩ | ⟨v, hv, hvt⟩
      · change p_tail r = σ_res v at hvt
        exact hσ_res_not_J v hv (hJn_sub (hvt ▸ hJn_hit))
      · change p_tail r = segPath q q_top v at hvt; rw [hvt] at hJn_hit
        have hJ_hit : segPath q q_top v ∈ J := hJn_sub hJn_hit
        have hre : (segPath q q_top v).re = q.re := by rw [segPath_re]; simp [q_top]; ring
        have him : (segPath q q_top v).im = (1 - v) * q.im + v * 2 := by
          rw [segPath_im]; simp [q_top]
        have him_pos : 0 < (segPath q q_top v).im := by
          rw [him]
          by_cases hv0 : v = 0
          · subst hv0; linarith
          · have hv_pos : 0 < v := lt_of_le_of_ne hv.1 (Ne.symm hv0)
            have : 0 ≤ (1 - v) * q.im := mul_nonneg (by linarith [hv.2]) hq_pos.le
            linarith
        rcases hq_bd with h | h | h | h
        · have h1 := (hJ_bounds _ hJ_hit).2.2.2.2.1 (hre.trans h)
          rw [h1] at him_pos; norm_num at him_pos
        · have h1 := (hJ_bounds _ hJ_hit).2.2.2.2.2 (hre.trans h)
          rw [h1] at him_pos; norm_num at him_pos
        · linarith
        · have : (segPath q q_top v).im = 2 := by rw [him, h]; ring
          linarith [(hJ_bounds _ hJ_hit).2.2.2.1]

/-- Maehara Claim C: For any bounded connected component `U` of `(Set.range γ)ᶜ`,
`frontier U = Set.range γ`, via `jordan_arc_compl_connected`. -/
lemma maehara_frontier_eq_curve (γ : Circle → ℂ) (hγ : IsEmbedding γ)
    {z0 z_ext : ℂ} (hz0 : z0 ∈ (Set.range γ)ᶜ)
    (hz_ext_not_U : z_ext ∉ connectedComponentIn (Set.range γ)ᶜ z0)
    (hz_ext_not_J : z_ext ∉ Set.range γ) :
    frontier (connectedComponentIn (Set.range γ)ᶜ z0) = Set.range γ := by
  let J : Set ℂ := Set.range γ
  let U : Set ℂ := connectedComponentIn Jᶜ z0
  have hJ_closed : IsClosed J := (isCompact_range hγ.continuous).isClosed
  have hU_open : IsOpen U := hJ_closed.isOpen_compl.connectedComponentIn
  have hU_sub_Jc : U ⊆ Jᶜ := connectedComponentIn_subset Jᶜ z0
  refine Set.Subset.antisymm (frontier_connectedComponentIn_compl_subset hJ_closed z0) ?_
  rintro _ ⟨sstar, rfl⟩
  refine ⟨?_, fun hint => hU_sub_Jc (interior_subset hint) ⟨sstar, rfl⟩⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hcont_at : ContinuousAt (fun θ : ℝ => γ (sstar * Circle.exp θ)) 0 :=
    (hγ.continuous.comp (continuous_const.mul Circle.exp.continuous)).continuousAt
  obtain ⟨δ0, hδ0_pos, hδ0⟩ := Metric.continuousAt_iff.mp hcont_at ε hε
  let δ : ℝ := min (δ0 / 2) (Real.pi / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith [Real.pi_pos])
  have hδ_lt_pi : δ < Real.pi := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  have hδ_lt_δ0 : δ < δ0 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let β (u : Icc (0 : ℝ) 1) : ℂ :=
    γ (sstar * Circle.exp (δ + (u : ℝ) * (2 * Real.pi - 2 * δ)))
  have hβ_cont : Continuous β :=
    hγ.continuous.comp (continuous_const.mul
      (Circle.exp.continuous.comp
        (continuous_const.add (continuous_subtype_val.mul continuous_const))))
  have hβ_inj : Function.Injective β := by
    intro u v heq
    have hcirc := mul_left_cancel (hγ.injective heq)
    have hspan : 0 < 2 * Real.pi - 2 * δ := by linarith
    have hdiff : |(δ + (u : ℝ) * (2 * Real.pi - 2 * δ)) -
        (δ + (v : ℝ) * (2 * Real.pi - 2 * δ))| < 2 * Real.pi := by
      rw [abs_lt]; constructor <;> nlinarith [u.2.1, u.2.2, v.2.1, v.2.2, hδ_pos]
    have harg := circle_exp_inj_of_abs_sub_lt hdiff hcirc
    apply Subtype.ext
    nlinarith
  have hβ_emb : IsEmbedding β := isEmbedding_of_compact_injective hβ_cont hβ_inj
  let K1 : Set ℂ := Set.range β
  have hK1_sub : K1 ⊆ J := by rintro _ ⟨u, rfl⟩; exact ⟨_, rfl⟩
  have hK1_closed : IsClosed K1 := (isCompact_range hβ_cont).isClosed
  have hJK1_ball : J \ K1 ⊆ Metric.ball (γ sstar) ε := by
    rintro _ ⟨⟨s, rfl⟩, hnotK1⟩
    obtain ⟨ψ, hψ_mem, hψ_eq⟩ := circle_exists_angle (s * sstar⁻¹)
    have hmul : sstar * Circle.exp ψ = s := by
      rw [hψ_eq, mul_comm sstar, mul_assoc, inv_mul_cancel, mul_one]
    by_cases hsmall : |ψ| ≤ δ
    · rw [← hmul]
      have hdist : dist ψ 0 < δ0 := by
        rw [Real.dist_eq, sub_zero]; exact lt_of_le_of_lt hsmall hδ_lt_δ0
      have := hδ0 hdist
      simpa [Circle.exp_zero, dist_comm] using this
    · exfalso
      push Not at hsmall
      have hspan : 0 < 2 * Real.pi - 2 * δ := by linarith
      let α : ℝ := if 0 < ψ then ψ else ψ + 2 * Real.pi
      have hα_ge : δ ≤ α := by
        dsimp [α]; split_ifs with h
        · rw [abs_of_pos h] at hsmall; exact hsmall.le
        · linarith [hψ_mem.1, hδ_lt_pi]
      have hα_le : α ≤ 2 * Real.pi - δ := by
        dsimp [α]; split_ifs with h
        · linarith [hψ_mem.2, hδ_lt_pi]
        · have hneg : ψ ≤ 0 := not_lt.mp h
          rw [abs_of_nonpos hneg] at hsmall; linarith
      have hα_exp : sstar * Circle.exp α = s := by
        rw [← hmul]; congr 1
        dsimp [α]; split_ifs with h
        · rfl
        · rw [Circle.exp_add, circle_exp_two_pi, mul_one]
      let uval : ℝ := (α - δ) / (2 * Real.pi - 2 * δ)
      have hu_mem : uval ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) hspan.le, (div_le_one hspan).mpr (by linarith)⟩
      refine hnotK1 ⟨⟨uval, hu_mem⟩, ?_⟩
      dsimp [β, uval]
      rw [div_mul_cancel₀ _ hspan.ne']
      have : δ + (α - δ) = α := by ring
      rw [this, hα_exp]
  have hK1c_conn : IsConnected K1ᶜ := jordan_arc_compl_connected β hβ_emb
  have hK1c_pc : IsPathConnected K1ᶜ :=
    hK1_closed.isOpen_compl.isConnected_iff_isPathConnected.mp hK1c_conn
  obtain ⟨τ, hτ_mem⟩ := hK1c_pc.joinedIn z0 (fun h => hz0 (hK1_sub h))
    z_ext (fun h => hz_ext_not_J (hK1_sub h))
  let τ' (t : ℝ) : ℂ := τ (Set.projIcc 0 1 zero_le_one t)
  have hτ'_cont : Continuous τ' := τ.continuous.comp continuous_projIcc
  have hτ'_not_K1 : ∀ t, τ' t ∈ K1ᶜ := fun t => hτ_mem (Set.projIcc 0 1 zero_le_one t)
  have hτ'_0 : τ' 0 = z0 := by dsimp [τ']; rw [Set.projIcc_left]; exact τ.source
  have hτ'_1 : τ' 1 = z_ext := by dsimp [τ']; rw [Set.projIcc_right]; exact τ.target
  let S_out : Set ℝ := Icc 0 1 ∩ τ' ⁻¹' Uᶜ
  have hSout_closed : IsClosed S_out := isClosed_Icc.inter (hU_open.isClosed_compl.preimage hτ'_cont)
  have hSout_comp : IsCompact S_out := isCompact_Icc.of_isClosed_subset hSout_closed Set.inter_subset_left
  have hSout_ne : S_out.Nonempty := ⟨1, right_mem_Icc.mpr zero_le_one, by
    show τ' 1 ∈ Uᶜ; rw [hτ'_1]; exact hz_ext_not_U⟩
  obtain ⟨t0, ht0_mem, ht0_min⟩ := hSout_comp.exists_isMinOn hSout_ne continuousOn_id
  have ht0_pos : 0 < t0 := lt_of_le_of_ne ht0_mem.1.1 fun h0 =>
    ht0_mem.2 (by show τ' t0 ∈ U; rw [← h0, hτ'_0]; exact mem_connectedComponentIn hz0)
  have hτt0_cl : τ' t0 ∈ closure U := by
    have hlim : Tendsto (fun n : ℕ => τ' (t0 * (1 - 1 / ((n : ℝ) + 2)))) atTop (𝓝 (τ' t0)) := by
      refine hτ'_cont.continuousAt.tendsto.comp ?_
      have h1 : Tendsto (fun n : ℕ => 1 - (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_two
      simpa using h1.const_mul t0
    refine isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall fun n => subset_closure ?_)
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hfrac_lt : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one hpos]; linarith
    have harg_ge : 0 ≤ t0 * (1 - 1 / ((n : ℝ) + 2)) := mul_nonneg ht0_pos.le (by linarith)
    have harg_lt : t0 * (1 - 1 / ((n : ℝ) + 2)) < t0 := by
      have : 0 < t0 * (1 / ((n : ℝ) + 2)) := mul_pos ht0_pos (by positivity)
      linarith
    by_contra hnotU
    have hle : t0 ≤ t0 * (1 - 1 / ((n : ℝ) + 2)) :=
      ht0_min ⟨⟨harg_ge, harg_lt.le.trans ht0_mem.1.2⟩, hnotU⟩
    linarith
  have hτt0_front : τ' t0 ∈ frontier U :=
    ⟨hτt0_cl, fun hint => ht0_mem.2 (interior_subset hint)⟩
  have hτt0_J : τ' t0 ∈ J := frontier_connectedComponentIn_compl_subset hJ_closed z0 hτt0_front
  have hτt0_ball : τ' t0 ∈ Metric.ball (γ sstar) ε :=
    hJK1_ball ⟨hτt0_J, hτ'_not_K1 t0⟩
  obtain ⟨y, hy_ball, hy_U⟩ := mem_closure_iff_nhds.mp hτt0_cl
    (Metric.ball (γ sstar) ε) (Metric.isOpen_ball.mem_nhds hτt0_ball)
  exact ⟨y, hy_U, by simpa [dist_comm] using hy_ball⟩

/-- Maehara (1984): Normalized Jordan curve in `ℂ` with diameter 2 attained at `-1` and `+1`
bounds a nonempty, bounded, connected open set `U` whose frontier equals `Set.range γ`. -/
theorem jordan_interior_normalized (γ : Circle → ℂ) (hγ : IsEmbedding γ)
    (s₀ t₀ : Circle) (hs₀ : γ s₀ = -1) (ht₀ : γ t₀ = 1)
    (hdiam : ∀ s t : Circle, dist (γ s) (γ t) ≤ 2) :
    ∃ U : Set ℂ, IsOpen U ∧ U.Nonempty ∧ Bornology.IsBounded U ∧ IsConnected U ∧
      frontier U = Set.range γ := by
  classical
  let J : Set ℂ := Set.range γ
  have hJ_comp : IsCompact J := isCompact_range hγ.continuous
  have hJ_closed : IsClosed J := hJ_comp.isClosed
  have hJc_open : IsOpen Jᶜ := hJ_closed.isOpen_compl
  have hJ_bounds : ∀ z ∈ J,
      -1 ≤ z.re ∧ z.re ≤ 1 ∧ -2 < z.im ∧ z.im < 2 ∧
      (z.re = -1 → z = -1) ∧ (z.re = 1 → z = 1) := by
    rintro _ ⟨s, rfl⟩
    have hd1 : ‖γ s - (-1)‖ ≤ 2 := by simpa [dist_eq_norm, hs₀] using hdiam s s₀
    have hd2 : ‖γ s - 1‖ ≤ 2 := by simpa [dist_eq_norm, ht₀] using hdiam s t₀
    have hsq1 : ((γ s).re + 1) ^ 2 + (γ s).im ^ 2 ≤ 4 := by
      have hnsq := Complex.sq_norm (γ s - (-1))
      have : ‖γ s - (-1)‖ ^ 2 ≤ 2 ^ 2 := sq_le_sq' (by linarith [norm_nonneg (γ s - (-1))]) hd1
      rw [hnsq, Complex.normSq_apply] at this
      simp only [sub_neg_eq_add, Complex.add_re, Complex.one_re, Complex.add_im,
        Complex.one_im, add_zero] at this
      nlinarith
    have hsq2 : ((γ s).re - 1) ^ 2 + (γ s).im ^ 2 ≤ 4 := by
      have hnsq := Complex.sq_norm (γ s - 1)
      have : ‖γ s - 1‖ ^ 2 ≤ 2 ^ 2 := sq_le_sq' (by linarith [norm_nonneg (γ s - 1)]) hd2
      rw [hnsq, Complex.normSq_apply] at this
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at this
      nlinarith
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, fun h => ?_, fun h => ?_⟩
    · apply Complex.ext
      · simp [h]
      · simp only [Complex.neg_im, Complex.one_im, neg_zero]
        nlinarith
    · apply Complex.ext
      · simp [h]
      · simp only [Complex.one_im]
        nlinarith
  have hst_ne : s₀ ≠ t₀ := by intro h; rw [h, ht₀] at hs₀; norm_num at hs₀
  obtain ⟨φ, hφ_mem, hφ_eq⟩ := circle_exists_angle (t₀ * s₀⁻¹)
  have hφ_ne : φ ≠ 0 := by
    intro h0; rw [h0, Circle.exp_zero] at hφ_eq
    exact hst_ne ((mul_inv_eq_one.mp hφ_eq.symm).symm)
  let θstar : ℝ := if 0 < φ then φ else φ + 2 * Real.pi
  have hθstar_pos : 0 < θstar := by
    dsimp [θstar]
    split_ifs with h
    · exact h
    · linarith [hφ_mem.1]
  have hθstar_lt : θstar < 2 * Real.pi := by
    dsimp [θstar]
    split_ifs with h
    · linarith [hφ_mem.2, Real.pi_pos]
    · have hle : φ < 0 := lt_of_le_of_ne (not_lt.mp h) hφ_ne; linarith
  have hθstar_exp : s₀ * Circle.exp θstar = t₀ := by
    have hexp : Circle.exp θstar = t₀ * s₀⁻¹ := by
      dsimp [θstar]; split_ifs with h
      · exact hφ_eq
      · rw [Circle.exp_add, circle_exp_two_pi, mul_one]; exact hφ_eq
    rw [hexp, mul_comm s₀, mul_assoc, inv_mul_cancel, mul_one]
  let γ1 (u : ℝ) : ℂ := γ (s₀ * Circle.exp (u * θstar))
  let γ2 (u : ℝ) : ℂ := γ (s₀ * Circle.exp (2 * Real.pi - u * (2 * Real.pi - θstar)))
  have hγ1_cont : Continuous γ1 := hγ.continuous.comp (continuous_const.mul
    (Circle.exp.continuous.comp (continuous_id.mul continuous_const)))
  have hγ2_cont : Continuous γ2 := hγ.continuous.comp (continuous_const.mul
    (Circle.exp.continuous.comp (continuous_const.sub (continuous_id.mul continuous_const))))
  have hγ1_0 : γ1 0 = -1 := by simp [γ1, Circle.exp_zero, hs₀]
  have hγ1_1 : γ1 1 = 1 := by simp [γ1, hθstar_exp, ht₀]
  have hγ2_0 : γ2 0 = -1 := by simp [γ2, hs₀]
  have hγ2_1 : γ2 1 = 1 := by
    dsimp [γ2]
    have : 2 * Real.pi - 1 * (2 * Real.pi - θstar) = θstar := by ring
    rw [this, hθstar_exp, ht₀]
  have hJ_cover : J = γ1 '' Icc 0 1 ∪ γ2 '' Icc 0 1 := by
    ext z
    constructor
    · rintro ⟨s, rfl⟩
      obtain ⟨ψ, hψ_mem, hψ_eq⟩ := circle_exists_angle (s * s₀⁻¹)
      let α : ℝ := if 0 ≤ ψ then ψ else ψ + 2 * Real.pi
      have hα_ge : 0 ≤ α := by dsimp [α]; split_ifs with h <;> linarith [hψ_mem.1]
      have hα_lt : α < 2 * Real.pi := by dsimp [α]; split_ifs with h <;> linarith [hψ_mem.2, Real.pi_pos]
      have hα_exp : s₀ * Circle.exp α = s := by
        have : Circle.exp α = s * s₀⁻¹ := by
          dsimp [α]; split_ifs with h
          · exact hψ_eq
          · rw [Circle.exp_add, circle_exp_two_pi, mul_one]; exact hψ_eq
        rw [this, mul_comm s₀, mul_assoc, inv_mul_cancel, mul_one]
      by_cases hle : α ≤ θstar
      · refine Or.inl ⟨α / θstar, ⟨div_nonneg hα_ge hθstar_pos.le,
          (div_le_one hθstar_pos).mpr hle⟩, ?_⟩
        dsimp [γ1]; rw [div_mul_cancel₀ _ hθstar_pos.ne', hα_exp]
      · push Not at hle
        have hrem : 0 < 2 * Real.pi - θstar := by linarith
        refine Or.inr ⟨(2 * Real.pi - α) / (2 * Real.pi - θstar),
          ⟨div_nonneg (by linarith) hrem.le, (div_le_one hrem).mpr (by linarith)⟩, ?_⟩
        dsimp [γ2]; rw [div_mul_cancel₀ _ hrem.ne']
        have : 2 * Real.pi - (2 * Real.pi - α) = α := by ring
        rw [this, hα_exp]
    · rintro (⟨u, _, rfl⟩ | ⟨u, _, rfl⟩)
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  have h12_disj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      γ1 u = γ2 v → γ1 u = -1 ∨ γ1 u = 1 := by
    intro u hu v hv heq
    have hcirc := mul_left_cancel (hγ.injective heq)
    by_cases hv0 : v = 0
    · left; rw [heq, hv0, hγ2_0]
    · by_cases hu0 : u = 0
      · left; rw [hu0, hγ1_0]
      · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
        have hv_pos : 0 < v := lt_of_le_of_ne hv.1 (Ne.symm hv0)
        have hrem : 0 < 2 * Real.pi - θstar := by linarith
        have ha_pos : 0 < u * θstar := mul_pos hu_pos hθstar_pos
        have ha_le : u * θstar ≤ θstar := by nlinarith [hu.2]
        have hb_ge : θstar ≤ 2 * Real.pi - v * (2 * Real.pi - θstar) := by nlinarith [hv.2]
        have hb_lt : 2 * Real.pi - v * (2 * Real.pi - θstar) < 2 * Real.pi := by nlinarith
        have hdiff_lt : |(u * θstar) - (2 * Real.pi - v * (2 * Real.pi - θstar))| < 2 * Real.pi := by
          rw [abs_lt]; constructor <;> linarith
        have harg := circle_exp_inj_of_abs_sub_lt hdiff_lt hcirc
        have hu1 : u = 1 := by nlinarith
        right; rw [hu1, hγ1_1]
  have hγ1_inj : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, γ1 a = γ1 b → a = b := by
    intro a ha b hb heq
    have hcirc := mul_left_cancel (hγ.injective heq)
    have hdiff : |a * θstar - b * θstar| < 2 * Real.pi := by
      rw [abs_lt]; constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2, hθstar_pos, hθstar_lt]
    have harg := circle_exp_inj_of_abs_sub_lt hdiff hcirc
    nlinarith
  have hγ2_inj : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, γ2 a = γ2 b → a = b := by
    intro a ha b hb heq
    have hcirc := mul_left_cancel (hγ.injective heq)
    have hrem : 0 < 2 * Real.pi - θstar := by linarith
    have hdiff : |(2 * Real.pi - a * (2 * Real.pi - θstar)) -
        (2 * Real.pi - b * (2 * Real.pi - θstar))| < 2 * Real.pi := by
      rw [abs_lt]; constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2, hθstar_pos, hrem]
    have harg := circle_exp_inj_of_abs_sub_lt hdiff hcirc
    nlinarith
  let L : Set ℂ := {z : ℂ | z.re = 0 ∧ -2 ≤ z.im ∧ z.im ≤ 2}
  have hJL_ne : (J ∩ L).Nonempty := by
    obtain ⟨s, hs, t, ht, heq⟩ := crossbar_complex (by norm_num : (-1 : ℝ) < 1)
      (by norm_num : (-2 : ℝ) < 2) γ1 (segPath (-2 * Complex.I) (2 * Complex.I))
      hγ1_cont.continuousOn (segPath_continuousOn _ _)
      (fun u _ => by
        have hb := hJ_bounds (γ1 u) ⟨_, rfl⟩
        exact ⟨hb.1, hb.2.1, hb.2.2.1.le, hb.2.2.2.1.le⟩)
      (fun t ht => by
        have hre : (segPath (-2 * Complex.I) (2 * Complex.I) t).re = 0 := by simp [segPath]
        have him : (segPath (-2 * Complex.I) (2 * Complex.I) t).im = 4 * t - 2 := by
          simp [segPath]; ring
        exact ⟨by linarith, by linarith, by linarith [ht.1], by linarith [ht.2]⟩)
      (by simp [hγ1_0]) (by simp [hγ1_1])
      (by simp [segPath_zero]) (by simp [segPath_one])
    refine ⟨γ1 s, ⟨_, rfl⟩, ?_⟩
    rw [heq]
    have hre : (segPath (-2 * Complex.I) (2 * Complex.I) t).re = 0 := by simp [segPath]
    have him : (segPath (-2 * Complex.I) (2 * Complex.I) t).im = 4 * t - 2 := by
      simp [segPath]; ring
    exact ⟨hre, by linarith [ht.1], by linarith [ht.2]⟩
  have hL_closed : IsClosed L := by
    have : L = (fun z : ℂ => z.re) ⁻¹' {0} ∩ ((fun z : ℂ => z.im) ⁻¹' Icc (-2) 2) := by
      ext z; simp [L]
    rw [this]
    exact (isClosed_singleton.preimage Complex.continuous_re).inter
      (isClosed_Icc.preimage Complex.continuous_im)
  obtain ⟨l, hl_mem, hl_max⟩ := (hJ_comp.inter_right hL_closed).exists_isMaxOn
    hJL_ne Complex.continuous_im.continuousOn
  have hl_ne_pm1 : l ≠ -1 ∧ l ≠ 1 := by
    have hre : l.re = 0 := hl_mem.2.1
    exact ⟨fun h => by rw [h] at hre; norm_num at hre,
           fun h => by rw [h] at hre; norm_num at hre⟩
  have hchoice : ∃ γn γs : ℝ → ℂ,
      Continuous γn ∧ Continuous γs ∧
      γn 0 = -1 ∧ γn 1 = 1 ∧ γs 0 = -1 ∧ γs 1 = 1 ∧
      (∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, γn a = γn b → a = b) ∧
      J = γn '' Icc 0 1 ∪ γs '' Icc 0 1 ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, γn u = γs v → γn u = -1 ∨ γn u = 1) ∧
      l ∈ γn '' Icc 0 1 := by
    have hlJ : l ∈ γ1 '' Icc 0 1 ∪ γ2 '' Icc 0 1 := hJ_cover ▸ hl_mem.1
    rcases hlJ with hl1 | hl2
    · exact ⟨γ1, γ2, hγ1_cont, hγ2_cont, hγ1_0, hγ1_1, hγ2_0, hγ2_1, hγ1_inj, hJ_cover, h12_disj, hl1⟩
    · refine ⟨γ2, γ1, hγ2_cont, hγ1_cont, hγ2_0, hγ2_1, hγ1_0, hγ1_1, hγ2_inj, ?_, ?_, hl2⟩
      · rw [hJ_cover, Set.union_comm]
      · intro u hu v hv heq; rw [heq]; exact h12_disj v hv u hu heq.symm
  obtain ⟨γn, γs, hγn_cont, hγs_cont, hγn0, hγn1, hγs0, hγs1, hγn_inj, hJ_eq, hns_disj, hl_in_Jn⟩ := hchoice
  let Jn : Set ℂ := γn '' Icc 0 1
  let Js : Set ℂ := γs '' Icc 0 1
  have hJn_sub : Jn ⊆ J := fun _ hz => hJ_eq ▸ Or.inl hz
  have hJs_sub : Js ⊆ J := fun _ hz => hJ_eq ▸ Or.inr hz
  have hns_disj_set : ∀ z ∈ Jn, z ∈ Js → z = -1 ∨ z = 1 := by
    rintro z ⟨u, hu, rfl⟩ ⟨v, hv, heq⟩; exact hns_disj u hu v hv heq.symm
  obtain ⟨m, hm_mem, hm_min⟩ := ((isCompact_Icc.image hγn_cont).inter_right hL_closed).exists_isMinOn
    ⟨l, hl_in_Jn, hl_mem.2⟩ Complex.continuous_im.continuousOn
  have hm_ne_pm1 : m ≠ -1 ∧ m ≠ 1 := by
    have hre : m.re = 0 := hm_mem.2.1
    exact ⟨fun h => by rw [h] at hre; norm_num at hre,
           fun h => by rw [h] at hre; norm_num at hre⟩
  have ⟨ul, hul_mem, hul_eq⟩ := hl_in_Jn
  have ⟨um, hum_mem, hum_eq⟩ := hm_mem.1
  have hl_im_lt : l.im < 2 := (hJ_bounds l hl_mem.1).2.2.2.1
  have hm_im_gt : -2 < m.im := (hJ_bounds m (hJn_sub hm_mem.1)).2.2.1
  let subArc (t : ℝ) : ℂ := γn ((1 - t) * um + t * ul)
  have hsubArc_cont : ContinuousOn subArc (Icc 0 1) :=
    (hγn_cont.comp (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const))).continuousOn
  have hsubArc_0 : subArc 0 = m := by simp [subArc, hum_eq]
  have hsubArc_1 : subArc 1 = l := by simp [subArc, hul_eq]
  have hsubArc_in_Jn : ∀ t ∈ Icc (0 : ℝ) 1, subArc t ∈ Jn := fun t ht =>
    ⟨(1 - t) * um + t * ul, ⟨by nlinarith [ht.1, ht.2, hum_mem.1, hul_mem.1],
      by nlinarith [ht.1, ht.2, hum_mem.2, hul_mem.2]⟩, rfl⟩
  have hsubArc_not_Js : ∀ t ∈ Icc (0 : ℝ) 1, subArc t ∉ Js := by
    intro t ht hJs
    have hpm1 := hns_disj_set _ (hsubArc_in_Jn t ht) hJs
    have hum_pos : 0 < um := lt_of_le_of_ne hum_mem.1 fun h => hm_ne_pm1.1 (by rw [← hum_eq, ← h, hγn0])
    have hum_lt1 : um < 1 := lt_of_le_of_ne hum_mem.2 fun h => hm_ne_pm1.2 (by rw [← hum_eq, h, hγn1])
    have hul_pos : 0 < ul := lt_of_le_of_ne hul_mem.1 fun h => hl_ne_pm1.1 (by rw [← hul_eq, ← h, hγn0])
    have hul_lt1 : ul < 1 := lt_of_le_of_ne hul_mem.2 fun h => hl_ne_pm1.2 (by rw [← hul_eq, h, hγn1])
    let w := (1 - t) * um + t * ul
    have hw_pos : 0 < w := by
      by_cases ht0 : t = 0
      · subst ht0; simpa [w] using hum_pos
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have : 0 ≤ (1 - t) * um := mul_nonneg (by linarith [ht.2]) hum_pos.le
        have : 0 < t * ul := mul_pos ht_pos hul_pos
        linarith
    have hw_lt1 : w < 1 := by
      by_cases ht0 : t = 0
      · subst ht0; simpa [w] using hum_lt1
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have : (1 - t) * um ≤ 1 - t := by nlinarith [ht.2]
        have : t * ul < t := by nlinarith
        linarith
    rcases hpm1 with h1 | h2
    · exact hw_pos.ne' (hγn_inj w ⟨hw_pos.le, hw_lt1.le⟩ 0 ⟨le_refl _, zero_le_one⟩ (h1.trans hγn0.symm))
    · exact hw_lt1.ne (hγn_inj w ⟨hw_pos.le, hw_lt1.le⟩ 1 ⟨zero_le_one, le_refl _⟩ (h2.trans hγn1.symm))
  have hJsL_ne := maehara_exists_south_below_m hγs_cont hγs0 hγs1 rfl hJn_sub hJs_sub hJ_bounds
    hns_disj_set hl_in_Jn hl_mem.2.1 hl_mem.2.2.1 hl_im_lt
    (fun z hz hre h1 h2 => hl_max ⟨hz, hre, h1, h2⟩) hl_ne_pm1
    hm_mem.2.1 hm_im_gt hm_mem.2.2.2 hsubArc_cont hsubArc_0 hsubArc_1 hsubArc_in_Jn hsubArc_not_Js
  let L_below_m : Set ℂ := {z : ℂ | z.re = 0 ∧ -2 ≤ z.im ∧ z.im ≤ m.im}
  have hLb_closed : IsClosed L_below_m := by
    have : L_below_m = (fun z : ℂ => z.re) ⁻¹' {0} ∩ ((fun z : ℂ => z.im) ⁻¹' Icc (-2) m.im) := by
      ext z; simp [L_below_m]
    rw [this]
    exact (isClosed_singleton.preimage Complex.continuous_re).inter
      (isClosed_Icc.preimage Complex.continuous_im)
  obtain ⟨p, hp_mem, hp_max⟩ := ((isCompact_Icc.image hγs_cont).inter_right hLb_closed).exists_isMaxOn
    hJsL_ne Complex.continuous_im.continuousOn
  have hp_im_gt : -2 < p.im := (hJ_bounds p (hJs_sub hp_mem.1)).2.2.1
  have hp_lt_m : p.im < m.im := by
    refine lt_of_le_of_ne hp_mem.2.2.2 fun heq => ?_
    have hpm : p = m := Complex.ext (hp_mem.2.1.trans hm_mem.2.1.symm) heq
    rcases hns_disj_set m hm_mem.1 (hpm ▸ hp_mem.1) with h | h
    · exact hm_ne_pm1.1 h
    · exact hm_ne_pm1.2 h
  let z0 : ℂ := (((p.im + m.im) / 2 : ℝ) : ℂ) * Complex.I
  have hz0_re : z0.re = 0 := by simp [z0]
  have hz0_im : z0.im = (p.im + m.im) / 2 := by simp [z0]
  have hz0_not_J : z0 ∈ Jᶜ := by
    intro hzJ
    rw [hJ_eq] at hzJ
    rcases hzJ with hJn | hJs
    · have hle : m.im ≤ z0.im := hm_min ⟨hJn, hz0_re, by linarith, by linarith [hm_mem.2.2.2]⟩
      rw [hz0_im] at hle; linarith
    · have hle : z0.im ≤ p.im := hp_max ⟨hJs, hz0_re, by linarith, by linarith⟩
      rw [hz0_im] at hle; linarith
  let U : Set ℂ := connectedComponentIn Jᶜ z0
  have hU_sub_E : U ⊆ {z : ℂ | -1 ≤ z.re ∧ z.re ≤ 1 ∧ -2 ≤ z.im ∧ z.im ≤ 2} :=
    maehara_component_subset_box hJ_closed hγn_cont hγs_cont hγn0 hγn1 hγs0 hγs1 rfl rfl
      hJn_sub hJs_sub ⟨⟨s₀, hs₀⟩, ⟨t₀, ht₀⟩⟩ hJ_bounds hns_disj_set
      hl_in_Jn hl_mem.2.1 hl_mem.2.2.1 hl_im_lt
      (fun z hz hre h1 h2 => hl_max ⟨hz, hre, h1, h2⟩) hl_ne_pm1
      hm_mem.2.1 hm_im_gt hm_mem.2.2.2 (fun z hz hre h1 h2 => hm_min ⟨hz, hre, h1, h2⟩)
      hp_im_gt hp_lt_m (fun z hz hre h1 h2 => hp_max ⟨hz, hre, h1, h2⟩)
      hz0_re hz0_im hz0_not_J hsubArc_cont hsubArc_0 hsubArc_1 hsubArc_in_Jn hsubArc_not_Js
  have hU_bdd : Bornology.IsBounded U := by
    refine isBounded_iff_forall_norm_le.mpr ⟨3, fun z hz => ?_⟩
    have hE := hU_sub_E hz
    have hnsq := Complex.sq_norm z
    rw [Complex.normSq_apply] at hnsq
    have hsq : ‖z‖ ^ 2 ≤ 3 ^ 2 := by nlinarith [hE.1, hE.2.1, hE.2.2.1, hE.2.2.2]
    nlinarith [norm_nonneg z]
  have h5_not_U : (5 : ℂ) ∉ U := fun h => by have hE := hU_sub_E h; norm_num at hE
  have h5_not_J : (5 : ℂ) ∉ J := fun h => by have hb := hJ_bounds 5 h; norm_num at hb
  have hfront_eq : frontier U = J :=
    maehara_frontier_eq_curve γ hγ hz0_not_J h5_not_U h5_not_J
  exact ⟨U, hJc_open.connectedComponentIn, ⟨z0, mem_connectedComponentIn hz0_not_J⟩,
    hU_bdd, isConnected_connectedComponentIn_iff.mpr hz0_not_J, hfront_eq⟩

/-- Jordan curve interior existence in `ℂ` via diameter-maximizing conformal affine normalization. -/
theorem jordan_interior_complex (γ : Circle → ℂ) (hγ : IsEmbedding γ) :
    ∃ U : Set ℂ, IsOpen U ∧ U.Nonempty ∧ Bornology.IsBounded U ∧ IsConnected U ∧
      frontier U = Set.range γ := by
  have hne : (Set.univ : Set (Circle × Circle)).Nonempty := ⟨(1, 1), trivial⟩
  have hdist_cont : Continuous (fun p : Circle × Circle => dist (γ p.1) (γ p.2)) :=
    (hγ.continuous.comp continuous_fst).dist (hγ.continuous.comp continuous_snd)
  obtain ⟨⟨s0, t0⟩, _, hmax⟩ := isCompact_univ.exists_isMaxOn hne hdist_cont.continuousOn
  have hd_pos : 0 < dist (γ s0) (γ t0) := by
    have hne_circ : (1 : Circle) ≠ -1 := by
      intro h
      have := congrArg (fun z : Circle => (z : ℂ)) h
      norm_num at this
    have hne_img : γ 1 ≠ γ (-1) := fun h => hne_circ (hγ.injective h)
    exact lt_of_lt_of_le (dist_pos.mpr hne_img) (hmax (show ((1 : Circle), (-1 : Circle)) ∈ Set.univ by trivial))
  let a0 : ℂ := γ s0
  let b0 : ℂ := γ t0
  have hba_ne : b0 - a0 ≠ 0 := by
    intro h
    have : a0 = b0 := (sub_eq_zero.mp h).symm
    have : dist a0 b0 = 0 := by rw [this, dist_self]
    linarith
  have h2_ne : (2 : ℂ) ≠ 0 := two_ne_zero
  let T : ℂ ≃ₜ ℂ :=
    { toFun := fun z => (2 * z - (a0 + b0)) / (b0 - a0)
      invFun := fun w => ((b0 - a0) * w + (a0 + b0)) / 2
      left_inv := fun z => by field_simp [hba_ne, h2_ne]; ring
      right_inv := fun w => by field_simp [hba_ne, h2_ne]; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let γ' : Circle → ℂ := T ∘ γ
  have hγ'_emb : IsEmbedding γ' := T.isEmbedding.comp hγ
  have hγ'_s0 : γ' s0 = -1 := by
    change (2 * a0 - (a0 + b0)) / (b0 - a0) = -1
    field_simp [hba_ne]; ring
  have hγ'_t0 : γ' t0 = 1 := by
    change (2 * b0 - (a0 + b0)) / (b0 - a0) = 1
    field_simp [hba_ne]; ring
  have hγ'_diam : ∀ s t : Circle, dist (γ' s) (γ' t) ≤ 2 := by
    intro s t
    have hsub : γ' s - γ' t = 2 * (γ s - γ t) / (b0 - a0) := by
      dsimp [γ', T]; field_simp [hba_ne]; ring
    rw [dist_eq_norm, hsub, norm_div, norm_mul]
    have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    have hnorm_ba : ‖b0 - a0‖ = dist a0 b0 := by rw [dist_comm, dist_eq_norm]
    rw [hnorm2, hnorm_ba, div_le_iff₀ hd_pos]
    have hle : dist (γ s) (γ t) ≤ dist a0 b0 := hmax (show (s, t) ∈ Set.univ by trivial)
    rw [dist_eq_norm] at hle
    linarith
  obtain ⟨U', hU'_open, hU'_ne, hU'_bdd, hU'_conn, hU'_front⟩ :=
    jordan_interior_normalized γ' hγ'_emb s0 t0 hγ'_s0 hγ'_t0 hγ'_diam
  refine ⟨T ⁻¹' U', hU'_open.preimage T.continuous, ?_, ?_, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := hU'_ne
    exact ⟨T.symm w, by simpa using hw⟩
  · obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hU'_bdd
    refine isBounded_iff_forall_norm_le.mpr ⟨(‖b0 - a0‖ * C + ‖a0 + b0‖) / 2, fun z hz => ?_⟩
    have hTz : ‖T z‖ ≤ C := hC (T z) hz
    have hz_eq : z = ((b0 - a0) * T z + (a0 + b0)) / 2 := (T.left_inv z).symm
    rw [hz_eq, norm_div]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    have htri : ‖(b0 - a0) * T z + (a0 + b0)‖ ≤ ‖b0 - a0‖ * ‖T z‖ + ‖a0 + b0‖ := by
      calc ‖(b0 - a0) * T z + (a0 + b0)‖ ≤ ‖(b0 - a0) * T z‖ + ‖a0 + b0‖ := norm_add_le _ _
        _ = ‖b0 - a0‖ * ‖T z‖ + ‖a0 + b0‖ := by rw [norm_mul]
    have hmul : ‖b0 - a0‖ * ‖T z‖ ≤ ‖b0 - a0‖ * C := mul_le_mul_of_nonneg_left hTz (norm_nonneg _)
    linarith
  · have heq : T ⁻¹' U' = T.symm '' U' := by
      ext z
      exact ⟨fun h => ⟨T z, h, T.symm_apply_apply z⟩,
        fun ⟨x, hx, hxz⟩ => by rw [← hxz]; simpa using hx⟩
    rw [heq]
    exact hU'_conn.image T.symm T.symm.continuous.continuousOn
  · rw [← T.preimage_frontier, hU'_front]
    ext z
    simp [γ', Set.mem_range]

/-- Isometric homeomorphism between `ℝ²` (`EuclideanSpace ℝ (Fin 2)`) and `ℂ`. -/
def e2ToComplex : ℝ² ≃ₜ ℂ where
  toFun p := (p 0 : ℂ) + (p 1 : ℂ) * Complex.I
  invFun z := !₂[z.re, z.im]
  left_inv p := by
    ext i; fin_cases i <;> simp
  right_inv z := by
    apply Complex.ext <;> simp
  continuous_toFun :=
    (Complex.continuous_ofReal.comp ((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous)).add
      ((Complex.continuous_ofReal.comp ((continuous_apply 1).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous)).mul
        continuous_const)
  continuous_invFun := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
    rw [continuous_pi_iff]
    intro i; fin_cases i
    · simpa using Complex.continuous_re
    · simpa using Complex.continuous_im

lemma norm_e2ToComplex (p : ℝ²) : ‖e2ToComplex p‖ = ‖p‖ := by
  have hval : e2ToComplex p = (p 0 : ℂ) + (p 1 : ℂ) * Complex.I := rfl
  rw [hval, Complex.norm_def, EuclideanSpace.norm_eq]
  congr 1
  simp [Complex.normSq_apply, Fin.sum_univ_two, Real.norm_eq_abs, sq]

end R2H1

theorem OMA.solution : OMA.R_InscribedSquare_inscribed_square_problem_R2.H1 := by
  intro γ hγ
  let e := R2H1.e2ToComplex
  obtain ⟨U', hU'_open, hU'_ne, hU'_bdd, hU'_conn, hU'_front⟩ :=
    R2H1.jordan_interior_complex (e ∘ γ) (e.isEmbedding.comp hγ)
  refine ⟨e ⁻¹' U', hU'_open.preimage e.continuous, ?_, ?_, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := hU'_ne
    exact ⟨e.symm w, by simpa using hw⟩
  · obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hU'_bdd
    refine isBounded_iff_forall_norm_le.mpr ⟨C, fun p hp => ?_⟩
    rw [← R2H1.norm_e2ToComplex p]
    exact hC (e p) hp
  · have heq : e ⁻¹' U' = e.symm '' U' := by
      ext p
      exact ⟨fun h => ⟨e p, h, e.symm_apply_apply p⟩,
        fun ⟨x, hx, hxp⟩ => by rw [← hxp]; simpa using hx⟩
    rw [heq]
    exact hU'_conn.image e.symm e.symm.continuous.continuousOn
  · rw [← e.preimage_frontier, hU'_front]
    ext p
    simp [Set.mem_range]

