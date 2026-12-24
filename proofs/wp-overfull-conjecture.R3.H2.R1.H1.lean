import OMAReductions.R_wp_overfull_conjecture_R3_H2_R1
import Mathlib

/-!
Edmonds' matching polytope theorem at the point `1_E / Delta` (hole `H1` of the reduction `R3.H2.R1`).

Route (no polyhedral theory): we work over `Q` with matrices `x` on a vertex set `A` of a fixed finite type.
* `Edm.main_thm`: the perfect matching polytope theorem. If `x >= 0` is symmetric with constant row sums `t`
  on `A` and every odd `U` in `A` has cut mass `>= t`, then `x` is a nonnegative rational combination (total
  weight `t`) of perfect matchings of `A`. Strong induction on `|A|` and then on the support of `x`:
  `t = 0` is trivial; a tight odd cut `U` (`2 <= |U|`, `2 <= |A \ U|`) is contracted on both sides
  (`Edm.feas_ctr1`, `Edm.feas_ctr2`) and the two decompositions are glued by the coupling
  `w1 w2 x(a,b) / (p(b) q(a))` (`Edm.glue`); with no such cut, Tutte's theorem (Mathlib, through the
  fractional counting `Edm.frac_tutte`) gives a perfect matching `sigma` of the support, and `x - eps chi_sigma`
  with the largest `eps` that keeps all constraints has a support edge less or a new tight odd cut.
* `Edm.feas_xd`: doubling `V + V` with weight `1 - deg/Delta` on `v - v'`; odd cuts are `>= 1` by the odd-set
  inequality and posimodularity of the cut function (`Edm.posim`, `Edm.odd_ineq`).
* `Edm.edmonds_h1`: restricting the perfect matchings of the double to the first copy.
-/

open Finset

namespace Edm

variable {V : Type} [Fintype V] [DecidableEq V]

def PM (A : Finset V) (σ : V → V) : Prop := ∀ v ∈ A, σ v ∈ A ∧ σ v ≠ v ∧ σ (σ v) = v

def chi (A : Finset V) (σ : V → V) (c d : V) : ℚ := if c ∈ A ∧ σ c = d then 1 else 0

def cut (x : V → V → ℚ) (U : Finset V) : ℚ := ∑ c ∈ U, ∑ d ∈ Uᶜ, x c d

structure Feas (A : Finset V) (t : ℚ) (x : V → V → ℚ) : Prop where
  t_nonneg : 0 ≤ t
  symm : ∀ c d, x c d = x d c
  nonneg : ∀ c d, 0 ≤ x c d
  diag : ∀ c, x c c = 0
  supp : ∀ c, c ∉ A → ∀ d, x c d = 0
  deg : ∀ c ∈ A, ∑ d, x c d = t
  cut_ge : ∀ U ⊆ A, Odd U.card → t ≤ cut x U

def Conv (A : Finset V) (t : ℚ) (x : V → V → ℚ) : Prop :=
  ∃ w : (V → V) → ℚ, (∀ σ, 0 ≤ w σ) ∧ (∀ σ, w σ ≠ 0 → PM A σ) ∧ ∑ σ, w σ = t ∧
    ∀ c d, ∑ σ, w σ * chi A σ c d = x c d

/-- fibre of a map -/
def fib (φ : V → V) (c : V) : Finset V := univ.filter fun v => φ v = c

/-- contraction along `φ` -/
def ctr (φ : V → V) (x : V → V → ℚ) (c d : V) : ℚ :=
  if c = d then 0 else ∑ c' ∈ fib φ c, ∑ d' ∈ fib φ d, x c' d'

lemma ctr_symm (φ : V → V) (x : V → V → ℚ) (hs : ∀ c d, x c d = x d c) (c d : V) :
    ctr φ x c d = ctr φ x d c := by
  unfold ctr
  by_cases h : c = d
  · simp [h]
  · rw [if_neg h, if_neg (Ne.symm h), Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => hs _ _

lemma ctr_nonneg (φ : V → V) (x : V → V → ℚ) (hn : ∀ c d, 0 ≤ x c d) (c d : V) :
    0 ≤ ctr φ x c d := by
  unfold ctr
  split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hn _ _

lemma ctr_diag (φ : V → V) (x : V → V → ℚ) (c : V) : ctr φ x c c = 0 := by simp [ctr]

lemma ctr_zero (φ : V → V) (x : V → V → ℚ) (c : V)
    (h : ∀ c' ∈ fib φ c, ∀ d, x c' d = 0) (d : V) : ctr φ x c d = 0 := by
  unfold ctr
  split_ifs
  · rfl
  · exact Finset.sum_eq_zero fun c' hc' => by simp [h c' hc']

lemma ctr_deg (φ : V → V) (x : V → V → ℚ) (c : V) :
    ∑ d, ctr φ x c d = ∑ c' ∈ fib φ c, ∑ d' ∈ univ.filter (fun d' => φ d' ≠ c), x c' d' := by
  unfold ctr
  have h1 : ∑ d, (if c = d then (0:ℚ) else ∑ c' ∈ fib φ c, ∑ d' ∈ fib φ d, x c' d')
      = ∑ d ∈ univ.erase c, ∑ c' ∈ fib φ c, ∑ d' ∈ fib φ d, x c' d' := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ c)]
    simp only [if_true]
    rw [add_zero]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [if_neg (Ne.symm (Finset.ne_of_mem_erase hd))]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun d' => φ d' ≠ c))
    (t := univ.erase c) (g := φ)]
  · refine Finset.sum_congr rfl fun d hd => ?_
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext v; simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; exact ⟨by rw [h]; exact Finset.ne_of_mem_erase hd, h⟩
    · exact fun h => h.2
  · intro v hv; simp at hv ⊢; exact hv

lemma ctr_cut (φ : V → V) (x : V → V → ℚ) (U : Finset V) :
    cut (ctr φ x) U = cut x (univ.filter fun v => φ v ∈ U) := by
  unfold cut ctr
  have h1 : ∀ c ∈ U, ∑ d ∈ Uᶜ, (if c = d then (0:ℚ) else ∑ c' ∈ fib φ c, ∑ d' ∈ fib φ d, x c' d')
      = ∑ c' ∈ fib φ c, ∑ d' ∈ (univ.filter fun v => φ v ∈ U)ᶜ, x c' d' := by
    intro c hc
    have : ∀ d ∈ Uᶜ, (if c = d then (0:ℚ) else ∑ c' ∈ fib φ c, ∑ d' ∈ fib φ d, x c' d')
        = ∑ c' ∈ fib φ c, ∑ d' ∈ fib φ d, x c' d' := by
      intro d hd
      rw [if_neg]; rintro rfl; exact (Finset.mem_compl.1 hd) hc
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [← Finset.sum_fiberwise_of_maps_to (s := (univ.filter fun v => φ v ∈ U)ᶜ)
      (t := Uᶜ) (g := φ)]
    · refine Finset.sum_congr rfl fun d hd => ?_
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext v; simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
      constructor
      · intro h; exact ⟨by rw [h]; exact Finset.mem_compl.1 hd, h⟩
      · exact fun h => h.2
    · intro v hv; simpa using hv
  rw [Finset.sum_congr rfl h1]
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter fun v => φ v ∈ U) (t := U) (g := φ)]
  · refine Finset.sum_congr rfl fun c hc => ?_
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext v; simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; exact ⟨by rw [h]; exact hc, h⟩
    · exact fun h => h.2
  · intro v hv; simpa using hv


lemma cut_compl (x : V → V → ℚ) (hs : ∀ c d, x c d = x d c) (U : Finset V) :
    cut x Uᶜ = cut x U := by
  unfold cut
  rw [compl_compl, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => hs _ _

def phi1 (U : Finset V) (u : V) : V → V := fun v => if v ∈ U then u else v
def phi2 (U : Finset V) (u' : V) : V → V := fun v => if v ∈ U then v else u'

lemma mem_fib {φ : V → V} {c v : V} : v ∈ fib φ c ↔ φ v = c := by simp [fib]

lemma mem_filt {φ : V → V} {c v : V} : v ∈ univ.filter (fun d' => φ d' ≠ c) ↔ φ v ≠ c := by simp

lemma phi1_app (U : Finset V) (u v : V) : phi1 U u v = if v ∈ U then u else v := rfl
lemma phi2_app (U : Finset V) (u v : V) : phi2 U u v = if v ∈ U then v else u := rfl

lemma fib_phi1_u {U : Finset V} {u : V} (hu : u ∈ U) : fib (phi1 U u) u = U := by
  ext v; rw [mem_fib, phi1_app]; by_cases h : v ∈ U <;> simp [h]
  rintro rfl; exact h hu

lemma fib_phi1_other {U : Finset V} {u c : V} (hu : u ∈ U) (hc : c ∉ U) :
    fib (phi1 U u) c = {c} := by
  ext v; rw [mem_fib, phi1_app]; by_cases h : v ∈ U <;> simp [h]
  · constructor <;> (rintro rfl; contradiction)

lemma filter_phi1_u {U : Finset V} {u : V} (hu : u ∈ U) :
    univ.filter (fun d' => phi1 U u d' ≠ u) = Uᶜ := by
  ext v; rw [mem_filt, phi1_app]; by_cases h : v ∈ U <;> simp [h]
  rintro rfl; exact h hu

lemma filter_phi1_other {U : Finset V} {u c : V} (hu : u ∈ U) (hc : c ∉ U) :
    univ.filter (fun d' => phi1 U u d' ≠ c) = univ.erase c := by
  ext v; rw [mem_filt, phi1_app]; by_cases h : v ∈ U <;> simp [h]
  · constructor <;> intro h1 h2 <;> subst h2 <;> contradiction

lemma fib_phi2_u' {U : Finset V} {u' : V} (hu : u' ∉ U) : fib (phi2 U u') u' = Uᶜ := by
  ext v; rw [mem_fib, phi2_app]; by_cases h : v ∈ U <;> simp [h]
  rintro rfl; exact hu h

lemma fib_phi2_other {U : Finset V} {u' c : V} (hc : c ∈ U) (hu : u' ∉ U) :
    fib (phi2 U u') c = {c} := by
  ext v; rw [mem_fib, phi2_app]; by_cases h : v ∈ U <;> simp [h]
  constructor <;> (rintro rfl; contradiction)

lemma filter_phi2_u' {U : Finset V} {u' : V} (hu : u' ∉ U) :
    univ.filter (fun d' => phi2 U u' d' ≠ u') = U := by
  ext v; rw [mem_filt, phi2_app]; by_cases h : v ∈ U <;> simp [h]
  rintro rfl; exact hu h

lemma filter_phi2_other {U : Finset V} {u' c : V} (hc : c ∈ U) (hu : u' ∉ U) :
    univ.filter (fun d' => phi2 U u' d' ≠ c) = univ.erase c := by
  ext v; rw [mem_filt, phi2_app]; by_cases h : v ∈ U <;> simp [h]
  constructor <;> intro h1 h2 <;> subst h2 <;> contradiction

lemma sum_erase_diag (x : V → V → ℚ) (hd : ∀ c, x c c = 0) (c : V) :
    ∑ d' ∈ univ.erase c, x c d' = ∑ d, x c d := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ c), hd, add_zero]


lemma feas_ctr1 {A U : Finset V} {t : ℚ} {x : V → V → ℚ} {u : V}
    (hF : Feas A t x) (hU : U ⊆ A) (hodd : Odd U.card) (htight : cut x U = t) (hu : u ∈ U) :
    Feas (insert u (A \ U)) t (ctr (phi1 U u) x) := by
  refine ⟨hF.t_nonneg, ctr_symm _ _ hF.symm, ctr_nonneg _ _ hF.nonneg, ctr_diag _ _, ?_, ?_, ?_⟩
  · intro c hc d
    apply ctr_zero
    intro c' hc' d'
    rw [mem_fib, phi1_app] at hc'
    by_cases h : c' ∈ U
    · rw [if_pos h] at hc'; subst hc'; exact absurd (mem_insert_self _ _) hc
    · rw [if_neg h] at hc'; subst hc'
      apply hF.supp
      intro hA; apply hc; exact mem_insert_of_mem (mem_sdiff.2 ⟨hA, h⟩)
  · intro c hc
    rw [ctr_deg]
    rcases mem_insert.1 hc with rfl | hc
    · rw [fib_phi1_u hu, filter_phi1_u hu]; exact htight
    · have hcU : c ∉ U := (mem_sdiff.1 hc).2
      rw [fib_phi1_other hu hcU, filter_phi1_other hu hcU, sum_singleton,
        sum_erase_diag _ hF.diag]
      exact hF.deg c (mem_sdiff.1 hc).1
  · intro U' hU' hodd'
    rw [ctr_cut]
    by_cases huU : u ∈ U'
    · have hE : (univ.filter fun v => phi1 U u v ∈ U') = U'.erase u ∪ U := by
        ext v; simp only [mem_filter, mem_univ, true_and, mem_union, mem_erase]; simp only [phi1_app]
        by_cases h : v ∈ U
        · simp [h, huU]
        · have : v ≠ u := fun h' => h (h' ▸ hu)
          simp [h, this]
      have hdis : Disjoint (U'.erase u) U := by
        rw [Finset.disjoint_left]
        intro v hv hvU
        have := hU' (mem_of_mem_erase hv)
        rcases mem_insert.1 this with h | h
        · exact (ne_of_mem_erase hv) h
        · exact (mem_sdiff.1 h).2 hvU
      have hsub : (univ.filter fun v => phi1 U u v ∈ U') ⊆ A := by
        rw [hE]
        intro v hv
        rcases mem_union.1 hv with h | h
        · rcases mem_insert.1 (hU' (mem_of_mem_erase h)) with h' | h'
          · exact absurd h' (ne_of_mem_erase h)
          · exact (mem_sdiff.1 h').1
        · exact hU h
      refine hF.cut_ge _ hsub ?_
      rw [hE, card_union_of_disjoint hdis, card_erase_of_mem huU]
      obtain ⟨k, hk⟩ := hodd'
      obtain ⟨m, hm⟩ := hodd
      exact ⟨k + m, by omega⟩
    · have hE : (univ.filter fun v => phi1 U u v ∈ U') = U' := by
        ext v; simp only [mem_filter, mem_univ, true_and]; simp only [phi1_app]
        by_cases h : v ∈ U
        · simp only [h, if_true, huU, false_iff]
          intro hv
          rcases mem_insert.1 (hU' hv) with h' | h'
          · exact huU (h' ▸ hv)
          · exact (mem_sdiff.1 h').2 h
        · simp [h]
      rw [hE]
      refine hF.cut_ge _ ?_ hodd'
      intro v hv
      rcases mem_insert.1 (hU' hv) with h' | h'
      · exact absurd (h' ▸ hv) huU
      · exact (mem_sdiff.1 h').1

lemma feas_ctr2 {A U : Finset V} {t : ℚ} {x : V → V → ℚ} {u' : V}
    (hF : Feas A t x) (hU : U ⊆ A) (hodd : Odd U.card) (htight : cut x U = t)
    (hu : u' ∈ A) (hnu : u' ∉ U) :
    Feas (insert u' U) t (ctr (phi2 U u') x) := by
  refine ⟨hF.t_nonneg, ctr_symm _ _ hF.symm, ctr_nonneg _ _ hF.nonneg, ctr_diag _ _, ?_, ?_, ?_⟩
  · intro c hc d
    apply ctr_zero
    intro c' hc' d'
    rw [mem_fib, phi2_app] at hc'
    by_cases h : c' ∈ U
    · rw [if_pos h] at hc'; subst hc'; exact absurd (mem_insert_of_mem h) hc
    · rw [if_neg h] at hc'; subst hc'; exact absurd (mem_insert_self _ _) hc
  · intro c hc
    rw [ctr_deg]
    rcases mem_insert.1 hc with rfl | hc
    · rw [fib_phi2_u' hnu, filter_phi2_u' hnu]
      rw [← htight]
      unfold cut
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => hF.symm _ _
    · rw [fib_phi2_other hc hnu, filter_phi2_other hc hnu, sum_singleton,
        sum_erase_diag _ hF.diag]
      exact hF.deg c (hU hc)
  · intro U' hU' hodd'
    rw [ctr_cut]
    by_cases huU : u' ∈ U'
    · have hE : (univ.filter fun v => phi2 U u' v ∈ U')ᶜ = U \ U' := by
        ext v; simp only [mem_compl, mem_filter, mem_univ, true_and, mem_sdiff]; simp only [phi2_app]
        by_cases h : v ∈ U
        · simp [h]
        · simp [h, huU]
      have hsub : U \ U' ⊆ A := fun v hv => hU (mem_sdiff.1 hv).1
      rw [← cut_compl _ hF.symm, hE]
      refine hF.cut_ge _ hsub ?_
      have h1 : U \ U' = U \ U'.erase u' := by
        ext v; simp only [mem_sdiff, mem_erase]
        constructor
        · rintro ⟨h, h'⟩; exact ⟨h, fun h'' => h' h''.2⟩
        · rintro ⟨h, h'⟩; refine ⟨h, fun h'' => h' ⟨?_, h''⟩⟩
          rintro rfl; exact hnu h
      have h2 : U'.erase u' ⊆ U := by
        intro v hv
        rcases mem_insert.1 (hU' (mem_of_mem_erase hv)) with h | h
        · exact absurd h (ne_of_mem_erase hv)
        · exact h
      rw [h1, card_sdiff_of_subset h2, card_erase_of_mem huU]
      have h3 := card_le_card h2
      rw [card_erase_of_mem huU] at h3
      obtain ⟨k, hk⟩ := hodd'
      obtain ⟨m, hm⟩ := hodd
      exact ⟨m - k, by omega⟩
    · have hE : (univ.filter fun v => phi2 U u' v ∈ U') = U' := by
        ext v; simp only [mem_filter, mem_univ, true_and]; simp only [phi2_app]
        by_cases h : v ∈ U
        · simp [h]
        · simp only [h, if_false, huU, false_iff]
          intro hv
          rcases mem_insert.1 (hU' hv) with h' | h'
          · exact huU (h' ▸ hv)
          · exact h h'
      rw [hE]
      refine hF.cut_ge _ ?_ hodd'
      intro v hv
      rcases mem_insert.1 (hU' hv) with h' | h'
      · exact absurd (h' ▸ hv) huU
      · exact hU h'

end Edm

open Finset

namespace Edm

variable {V : Type} [Fintype V] [DecidableEq V]

lemma sum_fiber_w (w : (V → V) → ℚ) (f : (V → V) → V) (S : Finset V)
    (hS : ∀ σ, w σ ≠ 0 → f σ ∈ S) (h : V → ℚ) :
    ∑ σ, w σ * h (f σ) = ∑ a ∈ S, h a * ∑ σ, (if f σ = a then w σ else 0) := by
  have : ∀ a ∈ S, h a * ∑ σ, (if f σ = a then w σ else 0)
      = ∑ σ, (if f σ = a then w σ * h (f σ) else 0) := by
    intro a _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hh : f σ = a
    · subst hh; simp [mul_comm]
    · simp [hh]
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hw : w σ = 0
  · simp [hw]
  · rw [Finset.sum_ite_eq]
    simp [hS σ hw]

lemma sum_cond_ite {α : Type} [Fintype α] (f : α → ℚ) (P : α → Prop) [DecidablePred P] :
    ∑ a, (if P a then f a else 0) = ∑ a ∈ univ.filter P, f a := by
  rw [Finset.sum_filter]


theorem glue {A U : Finset V} {t : ℚ} {x : V → V → ℚ} {u u' : V}
    (hF : Feas A t x) (hU : U ⊆ A) (htight : cut x U = t)
    (hu : u ∈ U) (hu' : u' ∈ A) (hnu' : u' ∉ U)
    (h1 : Conv (insert u (A \ U)) t (ctr (phi1 U u) x))
    (h2 : Conv (insert u' U) t (ctr (phi2 U u') x)) : Conv A t x := by
  obtain ⟨w1, w1nn, w1pm, w1sum, w1eq⟩ := h1
  obtain ⟨w2, w2nn, w2pm, w2sum, w2eq⟩ := h2
  obtain ⟨p, hp⟩ : ∃ p : V → ℚ, ∀ b, p b = ∑ c ∈ U, x c b := ⟨_, fun _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : V → ℚ, ∀ a, q a = ∑ d ∈ Uᶜ, x a d := ⟨_, fun _ => rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : V → V → ℚ, ∀ a b, κ a b = x a b / (p b * q a) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : (V → V) → (V → V) → ℚ,
      ∀ σ1 σ2, ν σ1 σ2 = w1 σ1 * w2 σ2 * κ (σ2 u') (σ1 u) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : (V → V) → (V → V) → V → V, ∀ σ1 σ2 v,
      g σ1 σ2 v = if v = σ2 u' then σ1 u else if v = σ1 u then σ2 u'
        else if v ∈ U then σ2 v else σ1 v := ⟨_, fun _ _ _ => rfl⟩
  have xnn := hF.nonneg
  have xsymm := hF.symm
  have pnn : ∀ b, 0 ≤ p b := fun b => by
    rw [hp]; exact Finset.sum_nonneg fun _ _ => xnn _ _
  have qnn : ∀ a, 0 ≤ q a := fun a => by
    rw [hq]; exact Finset.sum_nonneg fun _ _ => xnn _ _
  have κnn : ∀ a b, 0 ≤ κ a b := fun a b => by
    rw [hκ]; exact div_nonneg (xnn _ _) (mul_nonneg (pnn _) (qnn _))
  have νnn : ∀ σ1 σ2, 0 ≤ ν σ1 σ2 := fun σ1 σ2 => by
    rw [hν]; exact mul_nonneg (mul_nonneg (w1nn _) (w2nn _)) (κnn _ _)
  -- x a b ≤ q a for b ∉ U ; x a b ≤ p b for a ∈ U
  have x_le_q : ∀ a b, b ∉ U → x a b ≤ q a := fun a b hb => by
    rw [hq]
    exact Finset.single_le_sum (f := fun d => x a d) (fun _ _ => xnn _ _) (mem_compl.2 hb)
  have x_le_p : ∀ a b, a ∈ U → x a b ≤ p b := fun a b ha => by
    rw [hp]
    exact Finset.single_le_sum (f := fun c => x c b) (fun _ _ => xnn _ _) ha
  have hA1u : u ∈ insert u (A \ U) := mem_insert_self _ _
  have hA2u : u' ∈ insert u' U := mem_insert_self _ _
  -- F1, F2
  have F1 : ∀ b, b ∉ U → ∑ σ, (if σ u = b then w1 σ else 0) = p b := by
    intro b hb
    have := w1eq u b
    have e : ctr (phi1 U u) x u b = p b := by
      unfold ctr
      rw [if_neg (by rintro rfl; exact hb hu), fib_phi1_u hu, fib_phi1_other hu hb, hp]
      simp
    rw [e] at this
    rw [← this]
    refine Finset.sum_congr rfl fun σ _ => ?_
    unfold chi
    by_cases h : σ u = b <;> simp [h, hA1u]
  have F2 : ∀ a, a ∈ U → ∑ σ, (if σ u' = a then w2 σ else 0) = q a := by
    intro a ha
    have := w2eq u' a
    have e : ctr (phi2 U u') x u' a = q a := by
      unfold ctr
      rw [if_neg (by rintro rfl; exact hnu' ha), fib_phi2_u' hnu', fib_phi2_other ha hnu', hq]
      simp only [sum_singleton]
      exact Finset.sum_congr rfl fun _ _ => xsymm _ _
    rw [e] at this
    rw [← this]
    refine Finset.sum_congr rfl fun σ _ => ?_
    unfold chi
    by_cases h : σ u' = a <;> simp [h, hA2u]
  -- PM facts
  have P1 : ∀ σ1, w1 σ1 ≠ 0 → σ1 u ∈ A ∧ σ1 u ∉ U ∧ σ1 (σ1 u) = u := by
    intro σ1 hw
    obtain ⟨h1, h2, h3⟩ := w1pm σ1 hw u hA1u
    rcases mem_insert.1 h1 with h | h
    · exact absurd h h2
    · exact ⟨(mem_sdiff.1 h).1, (mem_sdiff.1 h).2, h3⟩
  have P2 : ∀ σ2, w2 σ2 ≠ 0 → σ2 u' ∈ U ∧ σ2 (σ2 u') = u' := by
    intro σ2 hw
    obtain ⟨h1, h2, h3⟩ := w2pm σ2 hw u' hA2u
    rcases mem_insert.1 h1 with h | h
    · exact absurd h h2
    · exact ⟨h, h3⟩
  have M1 : ∀ σ1, ∑ σ2, ν σ1 σ2 = w1 σ1 := by
    intro σ1
    by_cases hw : w1 σ1 = 0
    · simp [hν, hw]
    · obtain ⟨hbA, hbU, _⟩ := P1 σ1 hw
      have hpb : 0 < p (σ1 u) := by
        have h := Finset.single_le_sum (f := fun σ => if σ u = σ1 u then w1 σ else 0)
          (fun σ _ => ite_nonneg (w1nn σ) le_rfl) (Finset.mem_univ σ1)
        simp only [if_true] at h
        rw [F1 _ hbU] at h
        exact lt_of_lt_of_le (lt_of_le_of_ne (w1nn σ1) (Ne.symm hw)) h
      have e1 : ∑ σ2, ν σ1 σ2 = w1 σ1 * ∑ σ2, w2 σ2 * κ (σ2 u') (σ1 u) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ2 _ => by rw [hν, mul_assoc]
      rw [e1, sum_fiber_w w2 (fun σ => σ u') U (fun σ hw => (P2 σ hw).1) (fun a => κ a (σ1 u))]
      have e2 : ∑ a ∈ U, κ a (σ1 u) * ∑ σ, (if σ u' = a then w2 σ else 0)
          = ∑ a ∈ U, x a (σ1 u) / p (σ1 u) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [F2 a ha, hκ]
        by_cases hqa : q a = 0
        · have := x_le_q a (σ1 u) hbU
          have h0 : x a (σ1 u) = 0 := le_antisymm (hqa ▸ this) (xnn _ _)
          simp [h0]
        · field_simp
      rw [e2, ← Finset.sum_div, ← hp, div_self hpb.ne', mul_one]
  have M2 : ∀ σ2, ∑ σ1, ν σ1 σ2 = w2 σ2 := by
    intro σ2
    by_cases hw : w2 σ2 = 0
    · simp [hν, hw]
    · obtain ⟨haU, _⟩ := P2 σ2 hw
      have hqa : 0 < q (σ2 u') := by
        have h := Finset.single_le_sum (f := fun σ => if σ u' = σ2 u' then w2 σ else 0)
          (fun σ _ => ite_nonneg (w2nn σ) le_rfl) (Finset.mem_univ σ2)
        simp only [if_true] at h
        rw [F2 _ haU] at h
        exact lt_of_lt_of_le (lt_of_le_of_ne (w2nn σ2) (Ne.symm hw)) h
      have e1 : ∑ σ1, ν σ1 σ2 = w2 σ2 * ∑ σ1, w1 σ1 * κ (σ2 u') (σ1 u) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ1 _ => by rw [hν]; ring
      rw [e1, sum_fiber_w w1 (fun σ => σ u) Uᶜ (fun σ hw => mem_compl.2 (P1 σ hw).2.1)
        (fun b => κ (σ2 u') b)]
      have e2 : ∑ b ∈ Uᶜ, κ (σ2 u') b * ∑ σ, (if σ u = b then w1 σ else 0)
          = ∑ b ∈ Uᶜ, x (σ2 u') b / q (σ2 u') := by
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [F1 b (mem_compl.1 hb), hκ]
        by_cases hpb : p b = 0
        · have := x_le_p (σ2 u') b haU
          have h0 : x (σ2 u') b = 0 := le_antisymm (hpb ▸ this) (xnn _ _)
          simp [h0]
        · field_simp
      rw [e2, ← Finset.sum_div, ← hq, div_self hqa.ne', mul_one]
  have S2 : ∀ σ2, w2 σ2 ≠ 0 → ∀ v ∈ U, v ≠ σ2 u' →
      σ2 v ∈ U ∧ σ2 (σ2 v) = v ∧ σ2 v ≠ v ∧ σ2 v ≠ σ2 u' := by
    intro σ2 hw2 v hv hva
    obtain ⟨m1, m2, m3⟩ := w2pm σ2 hw2 v (mem_insert_of_mem hv)
    have h1 : σ2 v ≠ u' := by
      intro h
      have : σ2 u' = v := by rw [← h]; exact m3
      exact hva this.symm
    have h2 : σ2 v ≠ σ2 u' := by
      intro h
      have := congrArg σ2 h
      rw [m3, (P2 σ2 hw2).2] at this
      exact hnu' (this ▸ hv)
    rcases mem_insert.1 m1 with h | h
    · exact absurd h h1
    · exact ⟨h, m3, m2, h2⟩
  have S1 : ∀ σ1, w1 σ1 ≠ 0 → ∀ v ∈ A, v ∉ U → v ≠ σ1 u →
      σ1 v ∈ A ∧ σ1 v ∉ U ∧ σ1 (σ1 v) = v ∧ σ1 v ≠ v ∧ σ1 v ≠ σ1 u := by
    intro σ1 hw1 v hv hvU hvb
    obtain ⟨n1, n2, n3⟩ := w1pm σ1 hw1 v (mem_insert_of_mem (mem_sdiff.2 ⟨hv, hvU⟩))
    have h1 : σ1 v ≠ u := by
      intro h
      have : σ1 u = v := by rw [← h]; exact n3
      exact hvb this.symm
    have h2 : σ1 v ≠ σ1 u := by
      intro h
      have := congrArg σ1 h
      rw [n3, (P1 σ1 hw1).2.2] at this
      exact hvU (this ▸ hu)
    rcases mem_insert.1 n1 with h | h
    · exact absurd h h1
    · exact ⟨(mem_sdiff.1 h).1, (mem_sdiff.1 h).2, n3, n2, h2⟩
  have gA : ∀ σ1 σ2, g σ1 σ2 (σ2 u') = σ1 u := fun σ1 σ2 => by rw [hg]; simp
  have gB : ∀ σ1 σ2, w1 σ1 ≠ 0 → w2 σ2 ≠ 0 → g σ1 σ2 (σ1 u) = σ2 u' := by
    intro σ1 σ2 hw1 hw2
    have hab : σ1 u ≠ σ2 u' := fun h => (P1 σ1 hw1).2.1 (h ▸ (P2 σ2 hw2).1)
    rw [hg, if_neg hab]; simp
  have gU : ∀ σ1 σ2, w1 σ1 ≠ 0 → ∀ v ∈ U, v ≠ σ2 u' → g σ1 σ2 v = σ2 v := by
    intro σ1 σ2 hw1 v hv hva
    rw [hg, if_neg hva, if_neg (fun h : v = σ1 u => (P1 σ1 hw1).2.1 (h ▸ hv)), if_pos hv]
  have gO : ∀ σ1 σ2, w2 σ2 ≠ 0 → ∀ v, v ∉ U → v ≠ σ1 u → g σ1 σ2 v = σ1 v := by
    intro σ1 σ2 hw2 v hv hvb
    rw [hg, if_neg (fun h : v = σ2 u' => hv (h ▸ (P2 σ2 hw2).1)), if_neg hvb, if_neg hv]
  have pm_g : ∀ σ1 σ2, w1 σ1 ≠ 0 → w2 σ2 ≠ 0 → PM A (g σ1 σ2) := by
    intro σ1 σ2 hw1 hw2
    obtain ⟨hbA, hbU, hσb⟩ := P1 σ1 hw1
    obtain ⟨haU, hσa⟩ := P2 σ2 hw2
    have hab : σ1 u ≠ σ2 u' := fun h => hbU (h ▸ haU)
    intro v hv
    by_cases hva : v = σ2 u'
    · subst hva
      exact ⟨by rw [gA]; exact hbA, by rw [gA]; exact hab, by rw [gA, gB σ1 σ2 hw1 hw2]⟩
    by_cases hvb : v = σ1 u
    · subst hvb
      exact ⟨by rw [gB σ1 σ2 hw1 hw2]; exact hU haU, by rw [gB σ1 σ2 hw1 hw2]; exact hab.symm,
        by rw [gB σ1 σ2 hw1 hw2, gA]⟩
    by_cases hvU : v ∈ U
    · obtain ⟨k1, k2, k3, k4⟩ := S2 σ2 hw2 v hvU hva
      rw [gU σ1 σ2 hw1 v hvU hva]
      exact ⟨hU k1, k3, by rw [gU σ1 σ2 hw1 _ k1 k4, k2]⟩
    · obtain ⟨k1, k2, k3, k4, k5⟩ := S1 σ1 hw1 v hv hvU hvb
      rw [gO σ1 σ2 hw2 v hvU hvb]
      exact ⟨k1, k4, by rw [gO σ1 σ2 hw2 _ k2 k5, k3]⟩
  obtain ⟨W, hW⟩ : ∃ W : (V → V) → ℚ, ∀ τ,
      W τ = ∑ σ1, ∑ σ2, if g σ1 σ2 = τ then ν σ1 σ2 else 0 := ⟨_, fun _ => rfl⟩
  have sumW : ∀ f : (V → V) → ℚ, ∑ τ, W τ * f τ = ∑ σ1, ∑ σ2, ν σ1 σ2 * f (g σ1 σ2) := by
    intro f
    simp only [hW, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ2 _ => ?_
    rw [Finset.sum_eq_single (g σ1 σ2)]
    · simp
    · intro τ _ hτ; simp [Ne.symm hτ]
    · simp
  have Wnn : ∀ τ, 0 ≤ W τ := fun τ => by
    rw [hW]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ite_nonneg (νnn _ _) le_rfl
  have hWpm : ∀ τ, W τ ≠ 0 → PM A τ := by
    intro τ hτ
    rw [hW] at hτ
    obtain ⟨σ1, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hτ
    obtain ⟨σ2, _, h'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hgt : g σ1 σ2 = τ := by by_contra hh; simp [hh] at h'
    rw [if_pos hgt] at h'
    rw [hν] at h'
    have := left_ne_zero_of_mul h'
    have h1 := left_ne_zero_of_mul this
    have h2 := right_ne_zero_of_mul this
    rw [← hgt]
    exact pm_g σ1 σ2 h1 h2
  have Wsum : ∑ τ, W τ = t := by
    have := sumW (fun _ => 1)
    simp only [mul_one] at this
    rw [this]
    simp only [M1]
    exact w1sum
  refine ⟨W, Wnn, hWpm, Wsum, ?_⟩
  -- the cross term
  have cross : ∀ c d, c ∈ U → d ∉ U →
      ∑ σ1, ∑ σ2, ν σ1 σ2 * (if σ2 u' = c ∧ σ1 u = d then (1:ℚ) else 0) = x c d := by
    intro c d hc hd
    have e1 : ∀ σ1 σ2, ν σ1 σ2 * (if σ2 u' = c ∧ σ1 u = d then (1:ℚ) else 0)
        = (if σ1 u = d then w1 σ1 else 0) * (if σ2 u' = c then w2 σ2 else 0) * κ c d := by
      intro σ1 σ2
      by_cases h1 : σ1 u = d <;> by_cases h2 : σ2 u' = c <;> simp [hν, h1, h2]
    simp only [e1]
    have e2 : ∑ σ1, ∑ σ2, (if σ1 u = d then w1 σ1 else 0) * (if σ2 u' = c then w2 σ2 else 0) * κ c d
        = (∑ σ1, if σ1 u = d then w1 σ1 else 0) * (∑ σ2, if σ2 u' = c then w2 σ2 else 0) * κ c d := by
      conv_rhs => rw [Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_mul]
    rw [e2, F1 d hd, F2 c hc, hκ]
    by_cases hpd : p d = 0
    · have h0 : x c d = 0 := le_antisymm (hpd ▸ x_le_p c d hc) (xnn _ _)
      simp [h0]
    by_cases hqc : q c = 0
    · have h0 : x c d = 0 := le_antisymm (hqc ▸ x_le_q c d hd) (xnn _ _)
      simp [h0]
    field_simp
  have nz : ∀ σ1 σ2, ν σ1 σ2 ≠ 0 → w1 σ1 ≠ 0 ∧ w2 σ2 ≠ 0 := by
    intro σ1 σ2 h0
    rw [hν] at h0
    exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h0), right_ne_zero_of_mul (left_ne_zero_of_mul h0)⟩
  intro c d
  rw [sumW (fun τ => chi A τ c d)]
  by_cases hc : c ∈ U <;> by_cases hd : d ∈ U
  · -- both in U
    have term : ∀ σ1 σ2, ν σ1 σ2 * chi A (g σ1 σ2) c d = ν σ1 σ2 * chi (insert u' U) σ2 c d := by
      intro σ1 σ2
      by_cases h0 : ν σ1 σ2 = 0
      · simp [h0]
      obtain ⟨hw1, hw2⟩ := nz σ1 σ2 h0
      congr 1
      simp only [chi]
      by_cases hca : c = σ2 u'
      · have l : ¬ g σ1 σ2 c = d := by
          rw [hca, gA]; intro h; exact (P1 σ1 hw1).2.1 (h ▸ hd)
        have r : ¬ σ2 c = d := by
          rw [hca, (P2 σ2 hw2).2]; intro h; exact hnu' (h ▸ hd)
        rw [if_neg (fun h => l h.2), if_neg (fun h => r h.2)]
      · rw [gU σ1 σ2 hw1 c hc hca]
        simp [hU hc, hc]
    simp only [term]
    rw [Finset.sum_comm]
    have : ∀ σ2, ∑ σ1, ν σ1 σ2 * chi (insert u' U) σ2 c d = w2 σ2 * chi (insert u' U) σ2 c d := by
      intro σ2; rw [← Finset.sum_mul, M2]
    simp only [this]
    rw [w2eq]
    unfold ctr
    by_cases hcd : c = d
    · subst hcd; simp [hF.diag]
    · rw [if_neg hcd, fib_phi2_other hc hnu', fib_phi2_other hd hnu']; simp
  · -- c ∈ U, d ∉ U
    have term : ∀ σ1 σ2, ν σ1 σ2 * chi A (g σ1 σ2) c d
        = ν σ1 σ2 * (if σ2 u' = c ∧ σ1 u = d then (1:ℚ) else 0) := by
      intro σ1 σ2
      by_cases h0 : ν σ1 σ2 = 0
      · simp [h0]
      obtain ⟨hw1, hw2⟩ := nz σ1 σ2 h0
      congr 1
      simp only [chi]
      by_cases hca : c = σ2 u'
      · subst hca
        rw [gA]
        simp [hU hc]
      · rw [gU σ1 σ2 hw1 c hc hca]
        have := (S2 σ2 hw2 c hc hca).1
        have h1 : ¬ σ2 c = d := fun h => hd (h ▸ this)
        rw [if_neg (fun h => h1 h.2), if_neg (fun h => hca h.1.symm)]
    simp only [term]
    exact cross c d hc hd
  · -- c ∉ U, d ∈ U
    have term : ∀ σ1 σ2, ν σ1 σ2 * chi A (g σ1 σ2) c d
        = ν σ1 σ2 * (if σ2 u' = d ∧ σ1 u = c then (1:ℚ) else 0) := by
      intro σ1 σ2
      by_cases h0 : ν σ1 σ2 = 0
      · simp [h0]
      obtain ⟨hw1, hw2⟩ := nz σ1 σ2 h0
      congr 1
      simp only [chi]
      by_cases hcb : c = σ1 u
      · subst hcb
        rw [gB σ1 σ2 hw1 hw2]
        simp [(P1 σ1 hw1).1]
      · rw [gO σ1 σ2 hw2 c hc hcb]
        have l : ¬ (c ∈ A ∧ σ1 c = d) := by
          rintro ⟨hcA, h⟩
          exact (S1 σ1 hw1 c hcA hc hcb).2.1 (h ▸ hd)
        have r : ¬ (σ2 u' = d ∧ σ1 u = c) := fun h => hcb h.2.symm
        rw [if_neg l, if_neg r]
    simp only [term]
    rw [cross d c hd hc, xsymm]
  · -- both outside U
    have term : ∀ σ1 σ2, ν σ1 σ2 * chi A (g σ1 σ2) c d
        = ν σ1 σ2 * chi (insert u (A \ U)) σ1 c d := by
      intro σ1 σ2
      by_cases h0 : ν σ1 σ2 = 0
      · simp [h0]
      obtain ⟨hw1, hw2⟩ := nz σ1 σ2 h0
      congr 1
      simp only [chi]
      by_cases hcb : c = σ1 u
      · have l : ¬ g σ1 σ2 c = d := by
          rw [hcb, gB σ1 σ2 hw1 hw2]; intro h; exact hd (h ▸ (P2 σ2 hw2).1)
        have r : ¬ σ1 c = d := by
          rw [hcb, (P1 σ1 hw1).2.2]; intro h; exact hd (h ▸ hu)
        rw [if_neg (fun h => l h.2), if_neg (fun h => r h.2)]
      · rw [gO σ1 σ2 hw2 c hc hcb]
        have : c ∈ A ↔ c ∈ insert u (A \ U) := by
          constructor
          · intro h; exact mem_insert_of_mem (mem_sdiff.2 ⟨h, hc⟩)
          · intro h
            rcases mem_insert.1 h with h | h
            · exact absurd (h ▸ hu) hc
            · exact (mem_sdiff.1 h).1
        simp only [this]
    simp only [term]
    have : ∀ σ1, ∑ σ2, ν σ1 σ2 * chi (insert u (A \ U)) σ1 c d
        = w1 σ1 * chi (insert u (A \ U)) σ1 c d := by
      intro σ1; rw [← Finset.sum_mul, M1]
    simp only [this]
    rw [w1eq]
    unfold ctr
    by_cases hcd : c = d
    · subst hcd; simp [hF.diag]
    · rw [if_neg hcd, fib_phi1_other hu hc, fib_phi1_other hu hd]; simp

end Edm

open Finset

namespace Edm

variable {V : Type} [Fintype V] [DecidableEq V]

theorem frac_tutte {T : Type} [Fintype T] [DecidableEq T] (H : SimpleGraph T) (y : T → T → ℚ) (t : ℚ)
    (ht : 0 < t) (ynn : ∀ a b, 0 ≤ y a b) (ysymm : ∀ a b, y a b = y b a)
    (hadj : ∀ a b, H.Adj a b ↔ 0 < y a b) (hdeg : ∀ a, ∑ b, y a b = t)
    (hodd : ∀ S : Finset T, Odd S.card → t ≤ ∑ a ∈ S, ∑ b ∈ Sᶜ, y a b) :
    ∃ M : H.Subgraph, M.IsPerfectMatching := by
  classical
  rw [SimpleGraph.tutte]
  intro u hviol
  unfold SimpleGraph.IsTutteViolator at hviol
  set G0 := (⊤ : H.Subgraph).deleteVerts u with hG0
  set K := G0.coe with hK
  have hmem : ∀ v, v ∈ G0.verts ↔ v ∉ u := by
    intro v; simp [hG0, SimpleGraph.Subgraph.deleteVerts_verts]
  let lab : T → Option K.ConnectedComponent := fun v =>
    if h : v ∈ G0.verts then some (K.connectedComponentMk ⟨v, h⟩) else none
  have L1 : ∀ v, v ∈ u → lab v = none := by
    intro v hv
    simp only [lab]
    rw [dif_neg (by rw [hmem]; exact not_not.2 hv)]
  have L2 : ∀ v w, H.Adj v w → v ∉ u → w ∉ u → lab v = lab w := by
    intro v w hvw hv hw
    have hv' : v ∈ G0.verts := (hmem v).2 hv
    have hw' : w ∈ G0.verts := (hmem w).2 hw
    simp only [lab, dif_pos hv', dif_pos hw']
    congr 1
    apply SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
    simp [hK, hG0, SimpleGraph.Subgraph.deleteVerts_adj, hv, hw, hvw]
  have L3 : ∀ c : K.ConnectedComponent,
      (univ.filter fun v => lab v = some c).card = c.supp.ncard := by
    intro c
    rw [← Set.ncard_coe_finset]
    have : ((univ.filter fun v => lab v = some c : Finset T) : Set T) =
        Subtype.val '' c.supp := by
      ext v
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Set.mem_image,
        SimpleGraph.ConnectedComponent.mem_supp_iff]
      constructor
      · intro h
        by_cases hv : v ∈ G0.verts
        · simp only [lab, dif_pos hv, Option.some.injEq] at h
          exact ⟨⟨v, hv⟩, h, rfl⟩
        · simp [lab, dif_neg hv] at h
      · rintro ⟨p, hp, rfl⟩
        simp only [lab, dif_pos p.2]
        rw [← hp]
    rw [this, Set.ncard_image_of_injective _ Subtype.val_injective]
  let Oc : Finset K.ConnectedComponent := (Set.toFinite K.oddComponents).toFinset
  have hOc : Oc.card = K.oddComponents.ncard := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  let uF : Finset T := univ.filter fun v => v ∈ u
  have huF : uF.card = u.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v; simp [uF]
  let S : K.ConnectedComponent → Finset T := fun c => univ.filter fun v => lab v = some c
  have key : ∀ c ∈ Oc, t ≤ ∑ a ∈ S c, ∑ b ∈ uF, y a b := by
    intro c hc
    have hodd' : Odd (S c).card := by
      simp only [S]
      rw [L3]
      simpa [Oc] using hc
    refine le_trans (hodd _ hodd') (le_of_eq ?_)
    refine Finset.sum_congr rfl fun a ha => ?_
    have haS : lab a = some c := by simpa [S] using ha
    have hau : a ∉ u := fun h => by rw [L1 a h] at haS; simp at haS
    symm
    apply Finset.sum_subset
    · intro b hb
      have hbu : b ∈ u := by simpa [uF] using hb
      simp only [mem_compl, S, mem_filter, mem_univ, true_and]
      rw [L1 b hbu]; simp
    · intro b hb hbu
      have hbu' : b ∉ u := by simpa [uF] using hbu
      by_contra hne
      have hpos : 0 < y a b := lt_of_le_of_ne (ynn a b) (Ne.symm hne)
      have := L2 a b ((hadj a b).2 hpos) hau hbu'
      apply (mem_compl.1 hb)
      simp only [S, mem_filter, mem_univ, true_and]
      rw [← this]; exact haS
  have h1 : (Oc.card : ℚ) * t ≤ ∑ c ∈ Oc, ∑ a ∈ S c, ∑ b ∈ uF, y a b := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum key
  have hdisj : (↑Oc : Set K.ConnectedComponent).PairwiseDisjoint S := by
    intro c _ c' _ hcc'
    simp only [Function.onFun, S]
    rw [Finset.disjoint_filter]
    intro v _ h1 h2
    rw [h1] at h2
    exact hcc' (Option.some.inj h2)
  have h2 : ∑ c ∈ Oc, ∑ a ∈ S c, ∑ b ∈ uF, y a b ≤ ∑ a, ∑ b ∈ uF, y a b := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => ynn _ _)
  have h3 : ∑ a, ∑ b ∈ uF, y a b = (uF.card : ℚ) * t := by
    rw [Finset.sum_comm]
    have : ∀ b ∈ uF, ∑ a, y a b = t := fun b _ => by
      rw [← hdeg b]; exact Finset.sum_congr rfl fun a _ => ysymm a b
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  have h4 : (Oc.card : ℚ) ≤ uF.card := by
    have := le_trans h1 (h3 ▸ h2)
    exact le_of_mul_le_mul_right this ht
  have h5 : Oc.card ≤ uF.card := by exact_mod_cast h4
  rw [hOc, huF] at h5
  omega


theorem exists_pm_support {A : Finset V} {t : ℚ} {x : V → V → ℚ} (hF : Feas A t x) (ht : 0 < t) :
    ∃ σ, PM A σ ∧ ∀ a ∈ A, 0 < x a (σ a) := by
  classical
  have xz : ∀ c d, d ∉ A → x c d = 0 := fun c d hd => by rw [hF.symm]; exact hF.supp d hd c
  let H : SimpleGraph A :=
    { Adj := fun a b => 0 < x a b
      symm := ⟨fun a b h => by rw [hF.symm]; exact h⟩
      loopless := ⟨fun a h => by simp [hF.diag] at h⟩ }
  have hex : ∃ M : H.Subgraph, M.IsPerfectMatching := by
    refine frac_tutte H (fun a b => x a b) t ht (fun a b => hF.nonneg _ _)
      (fun a b => hF.symm _ _) (fun a b => Iff.rfl) ?_ ?_
    · intro a
      rw [Finset.sum_coe_sort A (fun d => x a d)]
      rw [← hF.deg a a.2]
      exact Finset.sum_subset (Finset.subset_univ _) (fun d _ hd => xz _ _ hd)
    · intro S hS
      have hU : S.map (Function.Embedding.subtype _) ⊆ A := by
        intro v hv
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.1 hv
        exact a.2
      have := hF.cut_ge _ hU (by rw [Finset.card_map]; exact hS)
      refine le_trans this (le_of_eq ?_)
      unfold cut
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Function.Embedding.coe_subtype]
      have e : ∑ b ∈ Sᶜ, x (a : V) (b : V)
          = ∑ d ∈ Sᶜ.map (Function.Embedding.subtype _), x a d := by
        rw [Finset.sum_map]; rfl
      rw [e]
      symm
      apply Finset.sum_subset
      · intro d hd
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hd
        simp only [mem_compl, Finset.mem_map, Function.Embedding.coe_subtype] at hb ⊢
        rintro ⟨b', hb', hbb'⟩
        exact hb (Subtype.ext hbb' ▸ hb')
      · intro d hd hnd
        apply xz
        intro hdA
        apply hnd
        simp only [mem_compl, Finset.mem_map, Function.Embedding.coe_subtype] at hd ⊢
        exact ⟨⟨d, hdA⟩, fun h => hd ⟨_, h, rfl⟩, rfl⟩
  obtain ⟨M, hM⟩ := hex
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hM
  choose f hf using fun v => (hM v).exists
  have hff : ∀ v, f (f v) = v := by
    intro v
    exact (hM (f v)).unique (hf (f v)) (hf v).symm
  refine ⟨fun v => if hv : v ∈ A then ((f ⟨v, hv⟩ : A) : V) else v, ?_, ?_⟩
  · intro v hv
    simp only [dif_pos hv]
    refine ⟨(f ⟨v, hv⟩).2, ?_, ?_⟩
    · intro h
      exact (hf ⟨v, hv⟩).ne (Subtype.ext h.symm)
    · simp only [dif_pos (f ⟨v, hv⟩).2]
      exact congrArg Subtype.val (hff ⟨v, hv⟩)
  · intro a ha
    simp only [dif_pos ha]
    exact M.adj_sub (hf ⟨a, ha⟩)

end Edm

open Finset

namespace Edm

variable {V : Type} [Fintype V] [DecidableEq V]

lemma conv_zero {A : Finset V} {x : V → V → ℚ} (hF : Feas A 0 x) : Conv A 0 x := by
  refine ⟨fun _ => 0, fun _ => le_rfl, fun σ h => absurd rfl h, by simp, ?_⟩
  intro c d
  simp only [zero_mul, Finset.sum_const_zero]
  symm
  by_cases hc : c ∈ A
  · have h := hF.deg c hc
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun d _ => hF.nonneg c d)).1 h d (mem_univ d)
    exact this
  · exact hF.supp c hc d

lemma conv_empty {t : ℚ} {x : V → V → ℚ} (hF : Feas (∅ : Finset V) t x) : Conv ∅ t x := by
  refine ⟨fun σ => if σ = id then t else 0, fun σ => ?_, fun σ _ v hv => absurd hv (notMem_empty v),
    ?_, ?_⟩
  · show 0 ≤ (if σ = id then t else 0)
    split_ifs
    · exact hF.t_nonneg
    · exact le_rfl
  · simp
  · intro c d
    simp [chi, hF.supp c (notMem_empty c)]

lemma chi_symm {A : Finset V} {σ : V → V} (hσ : PM A σ) (c d : V) :
    chi A σ c d = chi A σ d c := by
  unfold chi
  by_cases h : c ∈ A ∧ σ c = d
  · obtain ⟨hc, rfl⟩ := h
    obtain ⟨h1, h2, h3⟩ := hσ c hc
    rw [if_pos ⟨hc, rfl⟩, if_pos ⟨h1, h3⟩]
  · rw [if_neg h]
    by_cases h' : d ∈ A ∧ σ d = c
    · obtain ⟨hd, rfl⟩ := h'
      obtain ⟨h1, h2, h3⟩ := hσ d hd
      exact absurd ⟨h1, h3⟩ h
    · rw [if_neg h']

lemma chi_row {A : Finset V} {σ : V → V} (c : V) (hc : c ∈ A) : ∑ d, chi A σ c d = 1 := by
  unfold chi
  simp [hc]

lemma chi_nonneg (A : Finset V) (σ : V → V) (c d : V) : 0 ≤ chi A σ c d := by
  unfold chi; split_ifs <;> norm_num

lemma cut_chi {A U : Finset V} {σ : V → V} (hU : U ⊆ A) :
    cut (chi A σ) U = ((U.filter fun c => σ c ∉ U).card : ℚ) := by
  unfold cut chi
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl fun c hc => ?_
  simp [hU hc]

lemma cut_sub (x y : V → V → ℚ) (ε : ℚ) (U : Finset V) :
    cut (fun c d => x c d - ε * y c d) U = cut x U - ε * cut y U := by
  unfold cut
  simp only [Finset.sum_sub_distrib, Finset.mul_sum]

lemma even_of_inv {A U : Finset V} {σ : V → V} (hσ : PM A σ) (hU : U ⊆ A)
    (hclosed : ∀ c ∈ U, σ c ∈ U) : Even U.card := by
  have : ∑ c ∈ U, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun c _ => σ c) ?_ ?_ ?_ ?_
    · intro a _; decide
    · intro a ha _
      exact (hσ a (hU ha)).2.1
    · intro a ha; exact hclosed a ha
    · intro a ha; exact (hσ a (hU ha)).2.2
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at this
  exact (ZMod.natCast_eq_zero_iff_even).1 this

lemma m_pos {A U : Finset V} {σ : V → V} (hσ : PM A σ) (hU : U ⊆ A) (hodd : Odd U.card) :
    1 ≤ (U.filter fun c => σ c ∉ U).card := by
  by_contra h
  have h0 : (U.filter fun c => σ c ∉ U).card = 0 := by omega
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  have := even_of_inv hσ hU (fun c hc => by simpa using h0 hc)
  exact (Nat.not_even_iff_odd.2 hodd) this

lemma m_two {A U : Finset V} {σ : V → V} (hσ : PM A σ) (hU : U ⊆ A)
    (h2 : 2 ≤ (U.filter fun c => σ c ∉ U).card) : 2 ≤ U.card ∧ 2 ≤ (A \ U).card := by
  refine ⟨le_trans h2 (card_le_card (filter_subset _ _)), ?_⟩
  have hinj : Set.InjOn σ ↑(U.filter fun c => σ c ∉ U) := by
    intro a ha b hb hab
    have ha' := hU (mem_filter.1 ha).1
    have hb' := hU (mem_filter.1 hb).1
    rw [← (hσ a ha').2.2, hab, (hσ b hb').2.2]
  have hsub : (U.filter fun c => σ c ∉ U).image σ ⊆ A \ U := by
    intro d hd
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hd
    obtain ⟨hcU, hcn⟩ := mem_filter.1 hc
    exact mem_sdiff.2 ⟨(hσ c (hU hcU)).1, hcn⟩
  calc 2 ≤ (U.filter fun c => σ c ∉ U).card := h2
    _ = ((U.filter fun c => σ c ∉ U).image σ).card := (card_image_of_injOn hinj).symm
    _ ≤ (A \ U).card := card_le_card hsub


lemma conv_of_tight {A U : Finset V} {t : ℚ} {x : V → V → ℚ}
    (IH : ∀ (A' : Finset V) (t' : ℚ) (x' : V → V → ℚ), A'.card < A.card →
      Feas A' t' x' → Conv A' t' x')
    (hF : Feas A t x) (hU : U ⊆ A) (hodd : Odd U.card) (h2 : 2 ≤ U.card)
    (h2' : 2 ≤ (A \ U).card) (htight : cut x U = t) : Conv A t x := by
  have hne : U.Nonempty := card_pos.1 (by omega)
  have hne' : (A \ U).Nonempty := card_pos.1 (by omega)
  obtain ⟨u, hu⟩ := hne
  obtain ⟨u', hu'⟩ := hne'
  have hcard : (A \ U).card + U.card = A.card := Finset.card_sdiff_add_card_eq_card hU
  have hu'1 := (mem_sdiff.1 hu').1
  have hu'2 := (mem_sdiff.1 hu').2
  have f1 := feas_ctr1 hF hU hodd htight hu
  have f2 := feas_ctr2 hF hU hodd htight hu'1 hu'2
  have c1 : (insert u (A \ U)).card < A.card := by
    rw [card_insert_of_notMem (fun h => (mem_sdiff.1 h).2 hu)]; omega
  have c2 : (insert u' U).card < A.card := by
    rw [card_insert_of_notMem hu'2]; omega
  exact glue hF hU htight hu hu'1 hu'2 (IH _ _ _ c1 f1) (IH _ _ _ c2 f2)


lemma feas_perturb {A : Finset V} {t ε : ℚ} {x : V → V → ℚ} {σ : V → V}
    (hF : Feas A t x) (hσ : PM A σ) (hA : A.Nonempty) (hε0 : 0 ≤ ε)
    (hεx : ∀ a ∈ A, ε ≤ x a (σ a))
    (hεU : ∀ U ⊆ A, Odd U.card → 2 ≤ (U.filter fun c => σ c ∉ U).card →
      ε * (((U.filter fun c => σ c ∉ U).card : ℚ) - 1) ≤ cut x U - t) :
    Feas A (t - ε) (fun c d => x c d - ε * chi A σ c d) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hA
    have h1 : x a (σ a) ≤ ∑ d, x a d :=
      Finset.single_le_sum (f := fun d => x a d) (fun d _ => hF.nonneg a d) (mem_univ _)
    rw [hF.deg a ha] at h1
    linarith [hεx a ha]
  · intro c d
    rw [hF.symm c d, chi_symm hσ c d]
  · intro c d
    unfold chi
    by_cases h : c ∈ A ∧ σ c = d
    · rw [if_pos h, ← h.2]
      have := hεx c h.1
      linarith
    · rw [if_neg h]
      have := hF.nonneg c d
      linarith
  · intro c
    unfold chi
    by_cases hc : c ∈ A
    · have : σ c ≠ c := (hσ c hc).2.1
      simp [hF.diag, this]
    · simp [hF.diag, hc]
  · intro c hc d
    unfold chi
    simp [hF.supp c hc d, hc]
  · intro c hc
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, chi_row c hc, hF.deg c hc, mul_one]
  · intro U hU hodd
    rw [cut_sub, cut_chi hU]
    have hm := m_pos hσ hU hodd
    by_cases h1 : (U.filter fun c => σ c ∉ U).card = 1
    · rw [h1]
      have := hF.cut_ge U hU hodd
      push_cast
      linarith
    · have h2 : 2 ≤ (U.filter fun c => σ c ∉ U).card := by omega
      have := hεU U hU hodd h2
      linarith

lemma conv_add {A : Finset V} {t ε : ℚ} {y : V → V → ℚ} {σ : V → V}
    (hσ : PM A σ) (hε : 0 ≤ ε) (hy : Conv A t y) :
    Conv A (t + ε) (fun c d => y c d + ε * chi A σ c d) := by
  obtain ⟨w, wnn, wpm, wsum, weq⟩ := hy
  refine ⟨fun τ => w τ + if τ = σ then ε else 0, ?_, ?_, ?_, ?_⟩
  · intro τ
    have := wnn τ
    show 0 ≤ w τ + if τ = σ then ε else 0
    split_ifs <;> linarith
  · intro τ hτ
    by_cases h : w τ = 0
    · have : τ = σ := by
        by_contra hne
        simp [h, hne] at hτ
      rw [this]; exact hσ
    · exact wpm τ h
  · rw [Finset.sum_add_distrib, wsum]
    simp
  · intro c d
    simp only [add_mul, Finset.sum_add_distrib, weq]
    simp [mul_comm]


theorem main_thm : ∀ (n : ℕ) (A : Finset V), A.card = n →
    ∀ (t : ℚ) (x : V → V → ℚ), Feas A t x → Conv A t x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IHn =>
  intro A hAn
  have IH : ∀ (A' : Finset V) (t' : ℚ) (x' : V → V → ℚ), A'.card < A.card →
      Feas A' t' x' → Conv A' t' x' :=
    fun A' t' x' h hf => IHn A'.card (hAn ▸ h) A' rfl t' x' hf
  suffices H : ∀ (N : ℕ) (t : ℚ) (x : V → V → ℚ),
      (univ.filter fun p : V × V => x p.1 p.2 ≠ 0).card = N → Feas A t x → Conv A t x by
    intro t x hF; exact H _ t x rfl hF
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IHN =>
  intro t x hN hF
  by_cases ht0 : t = 0
  · subst ht0; exact conv_zero hF
  have ht : 0 < t := lt_of_le_of_ne hF.t_nonneg (Ne.symm ht0)
  by_cases hA : A = ∅
  · subst hA; exact conv_empty hF
  have hAne : A.Nonempty := nonempty_iff_ne_empty.2 hA
  by_cases htight : ∃ U ⊆ A, Odd U.card ∧ 2 ≤ U.card ∧ 2 ≤ (A \ U).card ∧ cut x U = t
  · obtain ⟨U, hU, ho, h2, h2', ht'⟩ := htight
    exact conv_of_tight IH hF hU ho h2 h2' ht'
  push_neg at htight
  obtain ⟨σ, hσ, hpos⟩ := exists_pm_support hF ht
  let B : Finset (Finset V) := A.powerset.filter fun U =>
    Odd U.card ∧ 2 ≤ (U.filter fun c => σ c ∉ U).card
  let C : Finset ℚ := A.image (fun a => x a (σ a)) ∪
    B.image (fun U => (cut x U - t) / (((U.filter fun c => σ c ∉ U).card : ℚ) - 1))
  obtain ⟨a0, ha0⟩ := hAne
  have hCne : C.Nonempty := ⟨_, mem_union_left _ (mem_image_of_mem _ ha0)⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = C.min' hCne := ⟨_, rfl⟩
  have hεC : ε ∈ C := hε ▸ C.min'_mem hCne
  have hεle : ∀ r ∈ C, ε ≤ r := fun r hr => hε ▸ C.min'_le r hr
  have hεx : ∀ a ∈ A, ε ≤ x a (σ a) := fun a ha =>
    hεle _ (mem_union_left _ (mem_image_of_mem _ ha))
  have hBm : ∀ U ∈ B, U ⊆ A ∧ Odd U.card ∧ 2 ≤ (U.filter fun c => σ c ∉ U).card := by
    intro U hU
    simp only [B, mem_filter, mem_powerset] at hU
    exact ⟨hU.1, hU.2.1, hU.2.2⟩
  have hBslack : ∀ U ∈ B, t < cut x U := by
    intro U hU
    obtain ⟨h1, h2, h3⟩ := hBm U hU
    obtain ⟨h4, h5⟩ := m_two hσ h1 h3
    exact lt_of_le_of_ne (hF.cut_ge U h1 h2) (Ne.symm (htight U h1 h2 h4 h5))
  have hmge : ∀ U ∈ B, (2 : ℚ) ≤ ((U.filter fun c => σ c ∉ U).card : ℚ) := by
    intro U hU
    exact_mod_cast (hBm U hU).2.2
  have hεpos : 0 < ε := by
    rcases mem_union.1 hεC with h | h
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 h
      exact hpos a ha
    · obtain ⟨U, hU, rfl⟩ := mem_image.1 h
      have := hBslack U hU
      have := hmge U hU
      apply div_pos <;> linarith
  have hεU : ∀ U ⊆ A, Odd U.card → 2 ≤ (U.filter fun c => σ c ∉ U).card →
      ε * (((U.filter fun c => σ c ∉ U).card : ℚ) - 1) ≤ cut x U - t := by
    intro U hU ho h2
    have hUB : U ∈ B := by simp only [B, mem_filter, mem_powerset]; exact ⟨hU, ho, h2⟩
    have := hεle _ (mem_union_right _ (mem_image_of_mem _ hUB))
    have h3 := hmge U hUB
    rw [le_div_iff₀ (by linarith)] at this
    exact this
  have hFy := feas_perturb hF hσ ⟨a0, ha0⟩ hεpos.le hεx hεU
  have hconv : Conv A (t - ε) (fun c d => x c d - ε * chi A σ c d) := by
    rcases mem_union.1 hεC with h | h
    · obtain ⟨a, ha, hεa⟩ := mem_image.1 h
      have hlt : (univ.filter fun p : V × V =>
          (x p.1 p.2 - ε * chi A σ p.1 p.2) ≠ 0).card < N := by
        rw [← hN]
        apply card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨(a, σ a), ?_, ?_⟩
          · simp only [mem_filter, mem_univ, true_and]
            exact (hpos a ha).ne'
          · simp only [mem_filter, mem_univ, true_and, not_not]
            unfold chi
            rw [if_pos ⟨ha, rfl⟩]
            simp [hεa]
        · intro p hp
          simp only [mem_filter, mem_univ, true_and] at hp ⊢
          intro hx
          apply hp
          have h1 := hFy.nonneg p.1 p.2
          have h2 : 0 ≤ ε * chi A σ p.1 p.2 := mul_nonneg hεpos.le (chi_nonneg _ _ _ _)
          rw [hx] at h1 ⊢
          linarith
      exact IHN _ hlt (t - ε) _ rfl hFy
    · obtain ⟨U, hUB, hU⟩ := mem_image.1 h
      by_cases ht' : t - ε = 0
      · rw [ht']; rw [ht'] at hFy; exact conv_zero hFy
      · obtain ⟨h1, h2, h3⟩ := hBm U hUB
        obtain ⟨h4, h5⟩ := m_two hσ h1 h3
        have h6 := hmge U hUB
        refine conv_of_tight IH hFy h1 h2 h4 h5 ?_
        rw [cut_sub, cut_chi h1]
        have : ε * (((U.filter fun c => σ c ∉ U).card : ℚ) - 1) = cut x U - t := by
          rw [← hU]
          exact div_mul_cancel₀ _ (by linarith)
        linarith
  have := conv_add hσ hεpos.le hconv
  have e1 : t - ε + ε = t := by ring
  have e2 : (fun c d => (x c d - ε * chi A σ c d) + ε * chi A σ c d) = x := by
    funext c d; ring
  rw [e1, e2] at this
  exact this

end Edm

open Finset

namespace Edm

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def xg (a b : V) : ℚ := if G.Adj a b then 1 / (G.maxDegree : ℚ) else 0

def sl (a : V) : ℚ := 1 - (G.degree a : ℚ) / G.maxDegree

def xd : V ⊕ V → V ⊕ V → ℚ
  | .inl a, .inl b => xg G a b
  | .inr a, .inr b => xg G a b
  | .inl a, .inr b => if a = b then sl G a else 0
  | .inr a, .inl b => if a = b then sl G a else 0

lemma xd_ll (a b : V) : xd G (Sum.inl a) (Sum.inl b) = xg G a b := rfl
lemma xd_rr (a b : V) : xd G (Sum.inr a) (Sum.inr b) = xg G a b := rfl
lemma xd_lr (a b : V) : xd G (Sum.inl a) (Sum.inr b) = if a = b then sl G a else 0 := rfl
lemma xd_rl (a b : V) : xd G (Sum.inr a) (Sum.inl b) = if a = b then sl G a else 0 := rfl

variable {G}

lemma xg_symm (a b : V) : xg G a b = xg G b a := by
  unfold xg; simp [G.adj_comm]

lemma xg_nn (hΔ : 0 < G.maxDegree) (a b : V) : 0 ≤ xg G a b := by
  unfold xg; split_ifs
  · have : (0 : ℚ) < G.maxDegree := by exact_mod_cast hΔ
    positivity
  · exact le_rfl

lemma sl_nonneg (hΔ : 0 < G.maxDegree) (a : V) : 0 ≤ sl G a := by
  unfold sl
  have h1 : (0 : ℚ) < G.maxDegree := by exact_mod_cast hΔ
  have h2 : (G.degree a : ℚ) ≤ G.maxDegree := by exact_mod_cast G.degree_le_maxDegree a
  rw [sub_nonneg, div_le_one h1]
  exact h2

lemma xg_row (hΔ : 0 < G.maxDegree) (a : V) : ∑ b, xg G a b = (G.degree a : ℚ) / G.maxDegree := by
  unfold xg
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have : (univ.filter fun b => G.Adj a b) = G.neighborFinset a := by
    ext b; simp
  rw [this, SimpleGraph.card_neighborFinset_eq_degree]
  ring


def cutG (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℚ :=
  ∑ a ∈ S, ∑ b ∈ Sᶜ, xg G a b

lemma odd_ineq (hΔ : 0 < G.maxDegree)
    (hyp : ∀ S : Finset V, Odd S.card →
      ((S ×ˢ S).filter fun p => G.Adj p.1 p.2).card ≤ G.maxDegree * (S.card - 1))
    (P : Finset V) (hP : Odd P.card) : 1 ≤ cutG G P + ∑ a ∈ P, sl G a := by
  have hD : (0 : ℚ) < G.maxDegree := by exact_mod_cast hΔ
  have e1 : ∀ a ∈ P, ∑ b ∈ Pᶜ, xg G a b = (1 - sl G a) - ∑ b ∈ P, xg G a b := by
    intro a _
    have := Finset.sum_compl_add_sum P (fun b => xg G a b)
    rw [xg_row hΔ] at this
    have h2 : (1 - sl G a) = (G.degree a : ℚ) / G.maxDegree := by unfold sl; ring
    rw [h2]; linarith
  have e2 : ∑ a ∈ P, ∑ b ∈ P, xg G a b
      = (((P ×ˢ P).filter fun p => G.Adj p.1 p.2).card : ℚ) / G.maxDegree := by
    rw [← Finset.sum_product (f := fun p : V × V => xg G p.1 p.2) (s := P) (t := P)]
    unfold xg
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  have e3 : (((P ×ˢ P).filter fun p => G.Adj p.1 p.2).card : ℚ) / G.maxDegree
      ≤ (P.card : ℚ) - 1 := by
    rw [div_le_iff₀ hD]
    have h1 := hyp P hP
    have hp : 1 ≤ P.card := hP.pos
    have : (((P ×ˢ P).filter fun p => G.Adj p.1 p.2).card : ℚ)
        ≤ (G.maxDegree : ℚ) * ((P.card : ℚ) - 1) := by
      have := (Nat.cast_le (α := ℚ)).2 h1
      rw [Nat.cast_mul, Nat.cast_sub hp] at this
      simpa using this
    linarith
  unfold cutG
  rw [Finset.sum_congr rfl e1, Finset.sum_sub_distrib, Finset.sum_sub_distrib, e2]
  have : ∑ a ∈ P, (1 : ℚ) = P.card := by simp
  simp only [Finset.sum_sub_distrib, this]
  linarith


lemma sumU (U : Finset (V ⊕ V)) (F : V ⊕ V → ℚ) :
    ∑ w ∈ U, F w = ∑ a ∈ univ.filter (fun a => Sum.inl a ∈ U), F (Sum.inl a)
      + ∑ a ∈ univ.filter (fun a => Sum.inr a ∈ U), F (Sum.inr a) := by
  rw [Finset.sum_filter, Finset.sum_filter]
  have := Fintype.sum_sum_type (fun w : V ⊕ V => if w ∈ U then F w else 0)
  rw [← this, ← Finset.sum_filter]
  congr 1
  ext w; simp

lemma sum_sdiff_ite (A B : Finset V) (f : V → ℚ) :
    ∑ x ∈ A, (if x ∉ B then f x else 0) = ∑ x ∈ A \ B, f x := by
  rw [Finset.sdiff_eq_filter, Finset.sum_filter]

lemma cut_xd (U : Finset (V ⊕ V)) :
    cut (xd G) U = cutG G (univ.filter fun a => Sum.inl a ∈ U) + cutG G (univ.filter fun a => Sum.inr a ∈ U)
      + ∑ a ∈ (univ.filter fun a => Sum.inl a ∈ U) \ (univ.filter fun a => Sum.inr a ∈ U), sl G a
      + ∑ a ∈ (univ.filter fun a => Sum.inr a ∈ U) \ (univ.filter fun a => Sum.inl a ∈ U), sl G a := by
  unfold cut
  rw [sumU U]
  have hA : (univ.filter fun a => Sum.inl a ∈ Uᶜ) = (univ.filter fun a => Sum.inl a ∈ U)ᶜ := by
    ext a; simp
  have hB : (univ.filter fun a => Sum.inr a ∈ Uᶜ) = (univ.filter fun a => Sum.inr a ∈ U)ᶜ := by
    ext a; simp
  have e : ∀ w, ∑ z ∈ Uᶜ, xd G w z =
      ∑ b ∈ (univ.filter fun a => Sum.inl a ∈ U)ᶜ, xd G w (Sum.inl b)
      + ∑ b ∈ (univ.filter fun a => Sum.inr a ∈ U)ᶜ, xd G w (Sum.inr b) := by
    intro w
    rw [sumU Uᶜ, hA, hB]
  rw [Finset.sum_congr rfl (fun a _ => e (Sum.inl a)),
    Finset.sum_congr rfl (fun a _ => e (Sum.inr a))]
  simp only [xd_ll, xd_rr, xd_lr, xd_rl, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_compl, mem_filter, mem_univ, true_and]
  unfold cutG
  have h1 : ∑ x ∈ (univ.filter fun a => Sum.inl a ∈ U), (if Sum.inr x ∉ U then sl G x else 0)
      = ∑ a ∈ (univ.filter fun a => Sum.inl a ∈ U) \ (univ.filter fun a => Sum.inr a ∈ U),
        sl G a := by
    rw [← sum_sdiff_ite]
    exact Finset.sum_congr rfl fun x _ => by simp
  have h2 : ∑ x ∈ (univ.filter fun a => Sum.inr a ∈ U), (if Sum.inl x ∉ U then sl G x else 0)
      = ∑ a ∈ (univ.filter fun a => Sum.inr a ∈ U) \ (univ.filter fun a => Sum.inl a ∈ U),
        sl G a := by
    rw [← sum_sdiff_ite]
    exact Finset.sum_congr rfl fun x _ => by simp
  rw [h1, h2]
  ring


lemma cutG_ind (hΔ : 0 < G.maxDegree) (S : Finset V) : cutG G S =
    ∑ a, ∑ b, (if a ∈ S ∧ b ∉ S then (1 : ℚ) else 0) * xg G a b := by
  unfold cutG
  have : ∀ a, ∑ b, (if a ∈ S ∧ b ∉ S then (1 : ℚ) else 0) * xg G a b
      = if a ∈ S then ∑ b ∈ Sᶜ, xg G a b else 0 := by
    intro a
    by_cases ha : a ∈ S
    · simp only [ha, true_and, if_true]
      simp only [ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext b; simp
    · simp [ha]
  simp only [this]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

lemma posim (hΔ : 0 < G.maxDegree) (A B : Finset V) :
    cutG G (A \ B) + cutG G (B \ A) ≤ cutG G A + cutG G B := by
  rw [cutG_ind hΔ, cutG_ind hΔ, cutG_ind hΔ, cutG_ind hΔ]
  let h : V → V → ℚ := fun a b =>
    (if a ∈ A ∧ b ∉ A then 1 else 0) + (if a ∈ B ∧ b ∉ B then 1 else 0)
    - (if a ∈ A \ B ∧ b ∉ A \ B then 1 else 0) - (if a ∈ B \ A ∧ b ∉ B \ A then 1 else 0)
  have hpt : ∀ a b, 0 ≤ h a b + h b a := by
    intro a b
    simp only [h, mem_sdiff]
    by_cases h1 : a ∈ A <;> by_cases h2 : a ∈ B <;> by_cases h3 : b ∈ A <;> by_cases h4 : b ∈ B <;>
      simp [h1, h2, h3, h4]
  have hD : 0 ≤ ∑ a, ∑ b, h a b * xg G a b := by
    have e1 : ∑ a, ∑ b, h a b * xg G a b = ∑ a, ∑ b, h b a * xg G a b := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [xg_symm]
    have e2 : 2 * ∑ a, ∑ b, h a b * xg G a b = ∑ a, ∑ b, (h a b + h b a) * xg G a b := by
      rw [two_mul]
      nth_rewrite 2 [e1]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    have e3 : 0 ≤ ∑ a, ∑ b, (h a b + h b a) * xg G a b :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg (hpt a b) (xg_nn hΔ a b)
    linarith
  have e4 : ∑ a, ∑ b, h a b * xg G a b =
      (∑ a, ∑ b, (if a ∈ A ∧ b ∉ A then (1:ℚ) else 0) * xg G a b)
      + (∑ a, ∑ b, (if a ∈ B ∧ b ∉ B then (1:ℚ) else 0) * xg G a b)
      - (∑ a, ∑ b, (if a ∈ A \ B ∧ b ∉ A \ B then (1:ℚ) else 0) * xg G a b)
      - (∑ a, ∑ b, (if a ∈ B \ A ∧ b ∉ B \ A then (1:ℚ) else 0) * xg G a b) := by
    simp only [h, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith


lemma cutG_nonneg (hΔ : 0 < G.maxDegree) (S : Finset V) : 0 ≤ cutG G S :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => xg_nn hΔ _ _

theorem feas_xd (hΔ : 0 < G.maxDegree)
    (hyp : ∀ S : Finset V, Odd S.card →
      ((S ×ˢ S).filter fun p => G.Adj p.1 p.2).card ≤ G.maxDegree * (S.card - 1)) :
    Feas (univ : Finset (V ⊕ V)) 1 (xd G) := by
  refine ⟨zero_le_one, ?_, ?_, ?_, fun c hc => absurd (mem_univ c) hc, ?_, ?_⟩
  · intro c d
    rcases c with a | a <;> rcases d with b | b <;>
      simp only [xd_ll, xd_rr, xd_lr, xd_rl, xg_symm a b, eq_comm]
    · by_cases h : a = b
      · subst h; rfl
      · simp [h]
    · by_cases h : a = b
      · subst h; rfl
      · simp [h]
  · intro c d
    rcases c with a | a <;> rcases d with b | b <;>
      simp only [xd_ll, xd_rr, xd_lr, xd_rl]
    · exact xg_nn hΔ a b
    · split_ifs
      · exact sl_nonneg hΔ a
      · exact le_rfl
    · split_ifs
      · exact sl_nonneg hΔ a
      · exact le_rfl
    · exact xg_nn hΔ a b
  · intro c
    rcases c with a | a <;> simp [xd_ll, xd_rr, xg]
  · intro c _
    rcases c with a | a
    · rw [Fintype.sum_sum_type]
      simp only [xd_ll, xd_lr]
      rw [xg_row hΔ, Finset.sum_ite_eq]
      simp [sl]
    · rw [Fintype.sum_sum_type]
      simp only [xd_rl, xd_rr]
      rw [xg_row hΔ, Finset.sum_ite_eq]
      simp [sl]
  · intro U _ hU
    rw [cut_xd]
    set A := univ.filter (fun a => (Sum.inl a : V ⊕ V) ∈ U) with hA
    set B := univ.filter (fun a => (Sum.inr a : V ⊕ V) ∈ U) with hB
    have hcard : U.card = A.card + B.card := by
      have := sumU U (fun _ => (1 : ℚ))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
      exact_mod_cast this
    have h1 := Finset.card_sdiff_add_card_inter A B
    have h2 := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm B A] at h2
    have hPQ : Odd ((A \ B).card + (B \ A).card) := by
      rw [Nat.odd_iff] at hU ⊢
      omega
    have hpos := posim hΔ A B
    have hcQ := cutG_nonneg hΔ (B \ A)
    have hcP := cutG_nonneg hΔ (A \ B)
    have hsP : 0 ≤ ∑ a ∈ A \ B, sl G a := Finset.sum_nonneg fun a _ => sl_nonneg hΔ a
    have hsQ : 0 ≤ ∑ a ∈ B \ A, sl G a := Finset.sum_nonneg fun a _ => sl_nonneg hΔ a
    by_cases hP : Odd (A \ B).card
    · have := odd_ineq hΔ hyp (A \ B) hP
      linarith
    · have hQ : Odd (B \ A).card := by
        rw [Nat.odd_iff] at hPQ hP ⊢
        omega
      have := odd_ineq hΔ hyp (B \ A) hQ
      linarith

end Edm

open Finset

namespace Edm

open Classical in
theorem edmonds_h1 : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    0 < G.maxDegree →
    (∀ S : Finset V, Odd S.card →
      ((S ×ˢ S).filter fun p => G.Adj p.1 p.2).card ≤ G.maxDegree * (S.card - 1)) →
    ∃ (k : ℕ) (M : Fin k → SimpleGraph V) (w : Fin k → ℚ),
      (∀ i, M i ≤ G ∧ ∀ u v v', (M i).Adj u v → (M i).Adj u v' → v = v') ∧
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ∀ u v, G.Adj u v →
        ∑ i ∈ Finset.univ.filter (fun i => (M i).Adj u v), w i = 1 / (G.maxDegree : ℚ) := by
  intro V _ G _ hΔ hyp
  classical
  have hF := feas_xd hΔ hyp
  obtain ⟨w, wnn, wpm, wsum, weq⟩ := main_thm _ univ rfl 1 (xd G) hF
  let Mi : (V ⊕ V → V ⊕ V) → SimpleGraph V := fun σ =>
    { Adj := fun a b => G.Adj a b ∧ σ (Sum.inl a) = Sum.inl b ∧ σ (Sum.inl b) = Sum.inl a
      symm := ⟨fun a b h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩ }
  let e : Fin (Fintype.card (V ⊕ V → V ⊕ V)) ≃ (V ⊕ V → V ⊕ V) := (Fintype.equivFin _).symm
  refine ⟨Fintype.card (V ⊕ V → V ⊕ V), fun i => Mi (e i), fun i => w (e i), ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨fun a b h => h.1, ?_⟩
    intro u v v' h h'
    have := h.2.1.symm.trans h'.2.1
    exact Sum.inl_injective this
  · intro i; exact wnn _
  · rw [Equiv.sum_comp e w]; exact wsum
  · intro u v huv
    have hmain : ∑ σ, (if (Mi σ).Adj u v then w σ else 0) = 1 / (G.maxDegree : ℚ) := by
      have := weq (Sum.inl u) (Sum.inl v)
      rw [xd_ll] at this
      have hx : xg G u v = 1 / (G.maxDegree : ℚ) := by unfold xg; rw [if_pos huv]
      rw [← hx, ← this]
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases hw : w σ = 0
      · simp [hw]
      · have hpm := wpm σ hw
        unfold chi
        by_cases hσ : σ (Sum.inl u) = Sum.inl v
        · have h2 : σ (Sum.inl v) = Sum.inl u := by
            have := (hpm (Sum.inl u) (mem_univ _)).2.2
            rw [hσ] at this; exact this
          have : (Mi σ).Adj u v := ⟨huv, hσ, h2⟩
          simp [this, hσ]
        · have : ¬ (Mi σ).Adj u v := fun h => hσ h.2.1
          simp [this, hσ]
    rw [Finset.sum_filter, ← hmain,
      ← Equiv.sum_comp e (fun σ => if (Mi σ).Adj u v then w σ else 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : (Mi (e i)).Adj u v <;> simp [h]

end Edm

theorem OMA.solution : OMA.R_wp_overfull_conjecture_R3_H2_R1.H1 := Edm.edmonds_h1
