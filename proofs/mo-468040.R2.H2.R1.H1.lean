import OMAReductions.R_mo_468040_R2_H2_R1
import Mathlib

/-!
# Three integer coefficients for balanced complete tripartite graphs

The integer grid uses iterated forward differences and the total degree.
After factoring the three row sums, commuting linear operators collect equal
grid values. The last row is a power. For size six we split by the counts
of the two largest grid values in the first row to keep kernel memory bounded.
All arithmetic certificates are reduced by the Lean kernel.

Joint work by Codex and Antigravity. The multipartite support bounds are
from the team's grid transform. The interpolation and row decomposition
were developed for this calculation. Credit to vidyarthi for the question and @lightsmite for the statement
with prior calculations and interpolation by @sunidhiashtekar and @yuka30240.
-/

namespace ATGrid

open Finset MvPolynomial OMA.S_mo_468040

noncomputable section

/-! ### Part 1: General homogeneous lower bound and central coefficient criterion -/

def centralDeg (k n : ℕ) : (Fin k ×ₗ Fin n) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => (k - 1) * n / 2)

def centralCoeff (k n : ℕ) : ℤ :=
  (graphPolynomial (completeMultipartite k n)).coeff (centralDeg k n)

lemma centralDeg_apply (k n : ℕ) (v : Fin k ×ₗ Fin n) :
    centralDeg k n v = (k - 1) * n / 2 := by
  simp [centralDeg]

lemma card_lex_fin (k n : ℕ) : Fintype.card (Fin k ×ₗ Fin n) = k * n := by
  rw [Fintype.card_congr (ofLex : (Fin k ×ₗ Fin n) ≃ Fin k × Fin n),
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

lemma completeMultipartite_adj (k n : ℕ) (u v : Fin k ×ₗ Fin n) :
    (completeMultipartite k n).Adj u v ↔ (ofLex u).1 ≠ (ofLex v).1 := by
  simp only [completeMultipartite, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact h.symm
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro heq
    exact h (by rw [heq])

def crossEdges (k n : ℕ) : Finset ((Fin k ×ₗ Fin n) × (Fin k ×ₗ Fin n)) :=
  Finset.univ.filter fun p => (ofLex p.1).1 < (ofLex p.2).1

lemma graphPolynomial_completeMultipartite (k n : ℕ) :
    graphPolynomial (completeMultipartite k n) =
      ∏ p ∈ crossEdges k n, (X p.1 - X p.2 : MvPolynomial (Fin k ×ₗ Fin n) ℤ) := by
  classical
  unfold graphPolynomial crossEdges
  congr 1
  ext p
  simp only [mem_filter, mem_univ, true_and, completeMultipartite_adj]
  constructor
  · rintro ⟨hlt, hne⟩
    rcases Prod.Lex.lt_iff.mp hlt with h1 | ⟨h1, _⟩
    · exact h1
    · exact (hne h1).elim
  · intro h1
    exact ⟨Prod.Lex.lt_iff.mpr (Or.inl h1), ne_of_lt h1⟩

lemma card_crossEdges (k n : ℕ) :
    (crossEdges k n).card = k * (k - 1) / 2 * n ^ 2 := by
  classical
  let e : ((Fin k × Fin k) × (Fin n × Fin n)) ≃
      ((Fin k ×ₗ Fin n) × (Fin k ×ₗ Fin n)) :=
    { toFun := fun q => (toLex (q.1.1, q.2.1), toLex (q.1.2, q.2.2))
      invFun := fun p => (((ofLex p.1).1, (ofLex p.2).1), ((ofLex p.1).2, (ofLex p.2).2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hmap : crossEdges k n =
      ((univ.filter fun ab : Fin k × Fin k => ab.1 < ab.2) ×ˢ
        (univ : Finset (Fin n × Fin n))).map e.toEmbedding := by
    ext p
    simp only [crossEdges, mem_filter, mem_univ, true_and, mem_map, mem_product,
      Equiv.coe_toEmbedding]
    constructor
    · intro h
      refine ⟨(((ofLex p.1).1, (ofLex p.2).1), ((ofLex p.1).2, (ofLex p.2).2)), ⟨h, trivial⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact hq.1
  rw [hmap, card_map, card_product, card_univ, Fintype.card_prod, Fintype.card_fin, ← sq]
  congr 1
  have hlt : (univ.filter fun ab : Fin k × Fin k => ab.1 < ab.2).card =
      (Finset.range k).sum id := by
    have hfib : (univ.filter fun ab : Fin k × Fin k => ab.1 < ab.2).card =
        ∑ b : Fin k, ((univ.filter fun ab : Fin k × Fin k => ab.1 < ab.2).filter
          fun ab => ab.2 = b).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext ab
        simp
      · intro b1 _ b2 _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro ab hab1 hab2
        simp only [mem_filter] at hab1 hab2
        exact hne (hab1.2.symm.trans hab2.2)
    rw [hfib]
    have hcard : ∀ b : Fin k,
        ((univ.filter fun ab : Fin k × Fin k => ab.1 < ab.2).filter fun ab => ab.2 = b).card =
          b.val := by
      intro b
      have hbij : ((univ.filter fun ab : Fin k × Fin k => ab.1 < ab.2).filter fun ab => ab.2 = b).card =
          (Finset.range b.val).card := by
        refine Finset.card_bij (fun ab _ => ab.1.val) ?_ ?_ ?_
        · intro ab hab
          simp only [mem_filter, mem_univ, true_and] at hab
          rw [hab.2] at hab
          exact Finset.mem_range.mpr hab.1
        · intro ab1 hab1 ab2 hab2 heq
          simp only [mem_filter, mem_univ, true_and] at hab1 hab2
          exact Prod.ext (Fin.ext heq) (hab1.2.trans hab2.2.symm)
        · intro x hx
          rw [Finset.mem_range] at hx
          exact ⟨(⟨x, lt_trans hx b.2⟩, b), by simp only [mem_filter, mem_univ, true_and]; exact ⟨hx, trivial⟩, rfl⟩
      rw [hbij, Finset.card_range]
    simp_rw [hcard]
    rw [Fin.sum_univ_eq_sum_range (fun i => i) k]
    rfl
  rw [hlt]
  clear e hmap hlt
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, id_eq, ih]
    have hm1 : 2 * (m * (m - 1) / 2) = m * (m - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
    have hm2 : 2 * ((m + 1) * m / 2) = (m + 1) * m := by
      have hev : Even ((m + 1) * m) := by
        rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact ⟨(m + 1) * r, by rw [hr]; ring⟩
        · exact ⟨(r + 1) * m, by rw [hr]; ring⟩
      exact Nat.mul_div_cancel' hev.two_dvd
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    have hmul : 2 * (m * (m - 1) / 2 + m) = 2 * ((m + 1) * m / 2) := by
      rw [mul_add, hm1, hm2]
      cases m with
      | zero => simp
      | succ t => simp; ring
    omega

lemma card_incident_crossEdges (k n : ℕ) (v : Fin k ×ₗ Fin n) :
    ((crossEdges k n).filter fun p => p.1 = v ∨ p.2 = v).card = (k - 1) * n := by
  classical
  let s1 := (crossEdges k n).filter fun p => p.1 = v
  let s2 := (crossEdges k n).filter fun p => p.2 = v
  have hunion : ((crossEdges k n).filter fun p => p.1 = v ∨ p.2 = v) = s1 ∪ s2 := by
    ext p; simp [s1, s2, and_or_left]
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [s1, s2, crossEdges, mem_filter, mem_univ, true_and] at hp1 hp2
    rw [hp1.2, hp2.2] at hp1
    exact lt_irrefl _ hp1.1
  rw [hunion, card_union_of_disjoint hdisj]
  have hs1 : s1.card = (univ.filter fun u : Fin k ×ₗ Fin n => (ofLex v).1 < (ofLex u).1).card := by
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      simp only [s1, crossEdges, mem_filter, mem_univ, true_and] at hp ⊢
      rw [hp.2] at hp
      exact hp.1
    · intro p1 hp1 p2 hp2 heq
      simp only [s1, mem_filter] at hp1 hp2
      exact Prod.ext (hp1.2.trans hp2.2.symm) heq
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu
      exact ⟨(v, u), by simp [s1, crossEdges, hu], rfl⟩
  have hs2 : s2.card = (univ.filter fun u : Fin k ×ₗ Fin n => (ofLex u).1 < (ofLex v).1).card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [s2, crossEdges, mem_filter, mem_univ, true_and] at hp ⊢
      rw [hp.2] at hp
      exact hp.1
    · intro p1 hp1 p2 hp2 heq
      simp only [s2, mem_filter] at hp1 hp2
      exact Prod.ext heq (hp1.2.trans hp2.2.symm)
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu
      exact ⟨(u, v), by simp [s2, crossEdges, hu], rfl⟩
  rw [hs1, hs2, ← card_union_of_disjoint]
  · have hfilt : (univ.filter fun u : Fin k ×ₗ Fin n => (ofLex v).1 < (ofLex u).1) ∪
        (univ.filter fun u : Fin k ×ₗ Fin n => (ofLex u).1 < (ofLex v).1) =
        univ.filter (fun u : Fin k ×ₗ Fin n => (ofLex u).1 ≠ (ofLex v).1) := by
      ext u
      simp only [mem_union, mem_filter, mem_univ, true_and]
      exact ⟨fun h => by rcases h with h | h; exact (ne_of_lt h).symm; exact ne_of_lt h,
        fun h => (lt_or_gt_of_ne h).symm⟩
    rw [hfilt]
    have hcomp : (univ.filter fun u : Fin k ×ₗ Fin n => (ofLex u).1 ≠ (ofLex v).1).card +
        (univ.filter fun u : Fin k ×ₗ Fin n => (ofLex u).1 = (ofLex v).1).card = k * n := by
      have hdisj2 : Disjoint (univ.filter fun u : Fin k ×ₗ Fin n => (ofLex u).1 ≠ (ofLex v).1)
          (univ.filter fun u : Fin k ×ₗ Fin n => (ofLex u).1 = (ofLex v).1) := by
        rw [Finset.disjoint_left]
        intro u h1 h2
        exact (mem_filter.mp h1).2 (mem_filter.mp h2).2
      rw [← card_union_of_disjoint hdisj2]
      have hu : (univ.filter fun u : Fin k ×ₗ Fin n => (ofLex u).1 ≠ (ofLex v).1) ∪
          (univ.filter fun u : Fin k ×ₗ Fin n => (ofLex u).1 = (ofLex v).1) = univ := by
        ext u; simp [em']
      rw [hu, card_univ, card_lex_fin]
    have heq_card : (univ.filter fun u : Fin k ×ₗ Fin n => (ofLex u).1 = (ofLex v).1).card = n := by
      have hbij : (univ.filter fun u : Fin k ×ₗ Fin n => (ofLex u).1 = (ofLex v).1) =
          (univ : Finset (Fin n)).map
            ⟨fun j => toLex ((ofLex v).1, j), fun j1 j2 h => (Prod.mk.inj (congrArg ofLex h)).2⟩ := by
        ext u
        simp only [mem_filter, mem_univ, true_and, mem_map]
        constructor
        · intro h
          refine ⟨(ofLex u).2, ?_⟩
          apply Equiv.injective ofLex
          exact Prod.ext h.symm rfl
        · rintro ⟨j, rfl⟩
          rfl
      rw [hbij, card_map, card_univ, Fintype.card_fin]
    have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) (ofLex v).1.isLt)
    have hmul : (k - 1) * n + n = k * n := by
      calc (k - 1) * n + n = (k - 1 + 1) * n := by ring
      _ = k * n := by rw [Nat.sub_add_cancel hk1]
    omega
  · rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [mem_filter, mem_univ, true_and] at hu1 hu2
    exact lt_asymm hu1 hu2

lemma support_prod_sub_X {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (d : V →₀ ℕ)
    (hd : d ∈ (∏ p ∈ E, (X p.1 - X p.2 : MvPolynomial V ℤ)).support) :
    (∑ v : V, d v) = E.card ∧ ∀ v : V, d v ≤ (E.filter fun p => p.1 = v ∨ p.2 = v).card := by
  classical
  induction E using Finset.induction_on generalizing d with
  | empty =>
    simp only [prod_empty] at hd
    have h1 : (1 : MvPolynomial V ℤ) = monomial 0 1 := rfl
    rw [h1, MvPolynomial.support_monomial] at hd
    simp only [one_ne_zero, ↓reduceIte, mem_singleton] at hd
    subst hd
    simp
  | @insert e s hes ih =>
    rw [prod_insert hes, sub_mul] at hd
    have hsub : d ∈ (X e.1 * ∏ p ∈ s, (X p.1 - X p.2 : MvPolynomial V ℤ)).support ∨
        d ∈ (X e.2 * ∏ p ∈ s, (X p.1 - X p.2 : MvPolynomial V ℤ)).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub] at hd
      by_contra h
      have h1 : (X e.1 * ∏ p ∈ s, (X p.1 - X p.2 : MvPolynomial V ℤ)).coeff d = 0 := by
        by_contra hc
        exact h (Or.inl (MvPolynomial.mem_support_iff.mpr hc))
      have h2 : (X e.2 * ∏ p ∈ s, (X p.1 - X p.2 : MvPolynomial V ℤ)).coeff d = 0 := by
        by_contra hc
        exact h (Or.inr (MvPolynomial.mem_support_iff.mpr hc))
      rw [h1, h2, sub_self] at hd
      exact hd rfl
    have hstep : ∀ a : V, (a = e.1 ∨ a = e.2) →
        d ∈ (X a * ∏ p ∈ s, (X p.1 - X p.2 : MvPolynomial V ℤ)).support →
        (∑ v : V, d v) = (insert e s).card ∧
        ∀ v : V, d v ≤ ((insert e s).filter fun p => p.1 = v ∨ p.2 = v).card := by
      intro a ha hda
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hda
      obtain ⟨xy, hxy_mem, hxy_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hda
      have hx_ne : (X a : MvPolynomial V ℤ).coeff xy.1 ≠ 0 := left_ne_zero_of_mul hxy_ne
      have hq_ne : (∏ p ∈ s, (X p.1 - X p.2 : MvPolynomial V ℤ)).coeff xy.2 ≠ 0 :=
        right_ne_zero_of_mul hxy_ne
      rw [MvPolynomial.coeff_X] at hx_ne
      have hd1_eq : xy.1 = Finsupp.single a 1 := by
        by_contra hne
        rw [if_neg (Ne.symm hne)] at hx_ne
        exact hx_ne rfl
      have hd_eq : Finsupp.single a 1 + xy.2 = d := by
        rw [← hd1_eq]
        exact mem_antidiagonal.mp hxy_mem
      have hd2 : xy.2 ∈ (∏ p ∈ s, (X p.1 - X p.2 : MvPolynomial V ℤ)).support :=
        MvPolynomial.mem_support_iff.mpr hq_ne
      obtain ⟨hsum, hdeg⟩ := ih xy.2 hd2
      rw [← hd_eq]
      refine ⟨?_, ?_⟩
      · rw [card_insert_of_notMem hes]
        have h1 : ∑ v : V, ((Finsupp.single a 1 + xy.2 : V →₀ ℕ) v) =
            (∑ v : V, (Finsupp.single a 1 : V →₀ ℕ) v) + ∑ v : V, xy.2 v := by
          rw [← Finset.sum_add_distrib]
          rfl
        rw [h1, hsum]
        have hsingle : ∑ v : V, (Finsupp.single a 1 : V →₀ ℕ) v = 1 := by
          simp [Finsupp.single_apply]
        rw [hsingle]
        omega
      · intro v
        have hdv : ((Finsupp.single a 1 + xy.2 : V →₀ ℕ) v) = (if a = v then 1 else 0) + xy.2 v := by
          simp [Finsupp.single_apply]
        rw [hdv, Finset.filter_insert]
        by_cases hev : e.1 = v ∨ e.2 = v
        · rw [if_pos hev, card_insert_of_notMem (fun h => hes (Finset.mem_filter.mp h).1)]
          have hle := hdeg v
          split_ifs <;> omega
        · rw [if_neg hev]
          have hav : a ≠ v := by
            intro h
            subst h
            exact hev (ha.imp Eq.symm Eq.symm)
          rw [if_neg hav, zero_add]
          exact hdeg v
    rcases hsub with h1 | h2
    · exact hstep e.1 (Or.inl rfl) h1
    · exact hstep e.2 (Or.inr rfl) h2

lemma support_degree_and_bound {k n : ℕ} (hn : Even n) (d : (Fin k ×ₗ Fin n) →₀ ℕ)
    (hd : d ∈ (graphPolynomial (completeMultipartite k n)).support) :
    (∑ v, d v) = (k * n) * ((k - 1) * n / 2) ∧ ∀ v, d v ≤ (k - 1) * n := by
  classical
  rw [graphPolynomial_completeMultipartite] at hd
  obtain ⟨hsum, hdeg⟩ := support_prod_sub_X (crossEdges k n) d hd
  refine ⟨?_, ?_⟩
  · rw [hsum, card_crossEdges]
    obtain ⟨h, rfl⟩ := hn
    have h2 : 2 ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
    obtain ⟨q, hq⟩ := h2
    have hmul : k * (k - 1) / 2 * (h + h) ^ 2 = k * (h + h) * ((k - 1) * (h + h) / 2) := by
      have hr : (k - 1) * (h + h) / 2 = (k - 1) * h := by
        rw [show (k - 1) * (h + h) = 2 * ((k - 1) * h) by ring, Nat.mul_div_right _ (by omega)]
      rw [hr]
      have hl : k * (k - 1) / 2 = q := by rw [hq, Nat.mul_div_right _ (by omega)]
      rw [hl]
      have h2eq : 2 * (q * (h + h) ^ 2) = 2 * (k * (h + h) * ((k - 1) * h)) := by
        calc 2 * (q * (h + h) ^ 2) = (2 * q) * (h + h) ^ 2 := by ring
        _ = k * (k - 1) * (h + h) ^ 2 := by rw [hq]
        _ = 2 * (k * (h + h) * ((k - 1) * h)) := by ring
      omega
    exact hmul
  · intro v
    exact (hdeg v).trans (le_of_eq (card_incident_crossEdges k n v))

end
end ATGrid

namespace ATFinite

open Finset MvPolynomial OMA.S_mo_468040
noncomputable section

def weight (n i : ℕ) : ℤ := (-1 : ℤ)^(n-i) * (n.choose i : ℤ)

def C3 (n : ℕ) : ℤ := (graphPolynomial (completeMultipartite 3 n)).coeff
  (Finsupp.equivFunOnFinite.symm fun _ => n)

private lemma grid_difference (n j : ℕ) :
    (∑ i : Fin (n+1), weight n i.val * (i.val:ℤ)^j) =
      (fwdDiff (1:ℤ))^[n] (fun x : ℤ => x^j) 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => weight n i * (i:ℤ)^j) (n+1)]
  simp [weight, fwdDiff_iter_eq_sum_shift]

lemma weight_low {n j : ℕ} (hj : j < n) :
    (∑ i : Fin (n+1), weight n i.val * (i.val:ℤ)^j) = 0 := by
  rw [grid_difference, fwdDiff_iter_pow_eq_zero_of_lt hj]
  rfl

lemma weight_top (n : ℕ) :
    (∑ i : Fin (n+1), weight n i.val * (i.val:ℤ)^n) = (n.factorial:ℤ) := by
  rw [grid_difference, fwdDiff_iter_eq_factorial]
  simp

private lemma grid_factor {V : Type} [Fintype V] [DecidableEq V]
    (n : ℕ) (P : MvPolynomial V ℤ) :
    (∑ y : V → Fin (n+1), (∏ v, weight n (y v).val) *
      MvPolynomial.eval (fun v => ((y v).val:ℤ)) P) =
    ∑ d ∈ P.support, P.coeff d *
      ∏ v, ∑ i : Fin (n+1), weight n i.val * (i.val:ℤ)^(d v) := by
  simp_rw [MvPolynomial.eval_eq', Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Fintype.prod_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.prod_mul_distrib]
  ring

private lemma grid_vanish (n : ℕ) (hn : Even n) (d : (Fin 3 ×ₗ Fin n) →₀ ℕ)
    (hd : d ∈ (graphPolynomial (completeMultipartite 3 n)).support)
    (hne : d ≠ Finsupp.equivFunOnFinite.symm (fun _ => n)) :
    (∏ v, ∑ i : Fin (n+1), weight n i.val * (i.val:ℤ)^(d v)) = 0 := by
  obtain ⟨v, hv⟩ : ∃ v, d v < n := by
    by_contra! h
    apply hne
    have hu : (∑ _v : Fin 3 ×ₗ Fin n, n) = ∑ v, d v := by
      rw [(ATGrid.support_degree_and_bound hn d hd).1, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ, ATGrid.card_lex_fin, show (3-1)*n/2 = n by omega, Nat.cast_id]
    ext v
    exact ((Finset.sum_eq_sum_iff_of_le (fun i _ => h i)).mp hu v (mem_univ v)).symm
  exact Finset.prod_eq_zero (mem_univ v) (weight_low hv)

theorem extraction_even (n : ℕ) (hn : Even n) :
    (∑ y : (Fin 3 ×ₗ Fin n) → Fin (n+1), (∏ v, weight n (y v).val) *
      MvPolynomial.eval (fun v => ((y v).val : ℤ)) (graphPolynomial (completeMultipartite 3 n))) =
      (n.factorial : ℤ)^(3*n) * C3 n := by
  classical
  rw [grid_factor, Finset.sum_eq_single (Finsupp.equivFunOnFinite.symm (fun _ => n))]
  · have h (v : Fin 3 ×ₗ Fin n) :
        (Finsupp.equivFunOnFinite.symm (fun _ => n) : (Fin 3 ×ₗ Fin n) →₀ ℕ) v = n := by
      simp
    simp only [h, weight_top, Finset.prod_const, Finset.card_univ, ATGrid.card_lex_fin]
    exact mul_comm _ _
  · intro d hd hne
    rw [grid_vanish n hn d hd hne, mul_zero]
  · intro hd
    rw [notMem_support_iff.mp hd, zero_mul]

theorem extraction (n : ℕ) (hn : n = 2 ∨ n = 4 ∨ n = 6) :
    (∑ y : (Fin 3 ×ₗ Fin n) → Fin (n+1), (∏ v, weight n (y v).val) *
      MvPolynomial.eval (fun v => ((y v).val : ℤ)) (graphPolynomial (completeMultipartite 3 n))) =
      (n.factorial : ℤ)^(3*n) * C3 n := by
  apply extraction_even
  rcases hn with rfl | rfl | rfl <;> norm_num

end
end ATFinite


namespace ATFinite

open Finset MvPolynomial OMA.S_mo_468040

noncomputable section

def afterRow {n : ℕ} (w : ℕ → ℤ) (f : Fin n → Fin (n+1)) (j : ℕ) : ℤ :=
  w j * ∏ i, ((j:ℤ) - ((f i).val:ℤ))

def rowSum (n : ℕ) (w : ℕ → ℤ) : ℤ :=
  ∑ x : Fin n → Fin (n+1), (∏ i, w (x i).val) *
    ∑ y : Fin n → Fin (n+1), (∏ i, afterRow w x (y i).val) *
      (∑ z : Fin (n+1), afterRow (afterRow w x) y z.val)^n

private lemma prod_rows_three {n : ℕ} (f : Fin 3 ×ₗ Fin n → ℤ) :
    (∏ v, f v) = (∏ i, f (toLex (0, i))) * (∏ i, f (toLex (1, i))) *
      ∏ i, f (toLex (2, i)) := by
  rw [← Equiv.prod_comp (toLex : Fin 3 × Fin n ≃ (Fin 3 ×ₗ Fin n)) f,
    Fintype.prod_prod_type, Fin.prod_univ_three]

private lemma cross_edges_prod_three {n : ℕ}
    (f : (Fin 3 ×ₗ Fin n) → (Fin 3 ×ₗ Fin n) → ℤ) :
    (∏ e ∈ ATGrid.crossEdges 3 n, f e.1 e.2) =
      (∏ i, ∏ j, f (toLex (0, i)) (toLex (1, j))) *
      (∏ i, ∏ j, f (toLex (0, i)) (toLex (2, j))) *
      (∏ i, ∏ j, f (toLex (1, i)) (toLex (2, j))) := by
  rw [ATGrid.crossEdges, prod_filter, Fintype.prod_prod_type]
  simp only [prod_rows_three, ofLex_toLex]
  simp [prod_mul_distrib]

private lemma prod_afterRow {n : ℕ} (hn : Even n) (w : ℕ → ℤ)
    (x y : Fin n → Fin (n+1)) :
    (∏ j, afterRow w x (y j).val) =
      (∏ j, w (y j).val) * (∏ i, ∏ j, (((x i).val : ℤ) - ((y j).val : ℤ))) := by
  simp only [afterRow, prod_mul_distrib]
  congr 1
  rw [prod_comm]
  refine prod_congr rfl fun i _ => ?_
  rw [show (fun j => (((y j).val : ℤ) - ((x i).val : ℤ))) =
    fun j => (-1:ℤ) * (((x i).val : ℤ) - ((y j).val : ℤ)) by funext j; ring]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, hn.neg_one_pow, one_mul]

private lemma row_weighted {n : ℕ} (hn : Even n) (w : ℕ → ℤ)
    (y : (Fin 3 ×ₗ Fin n) → Fin (n+1)) :
    (∏ v, w (y v).val) * MvPolynomial.eval (fun v => ((y v).val : ℤ))
      (graphPolynomial (completeMultipartite 3 n)) =
      (∏ i, w (y (toLex (0, i))).val) *
      ((∏ j, afterRow w (fun i => y (toLex (0, i))) (y (toLex (1, j))).val) *
        ∏ l, afterRow (afterRow w (fun i => y (toLex (0, i))))
          (fun j => y (toLex (1, j))) (y (toLex (2, l))).val) := by
  rw [ATGrid.graphPolynomial_completeMultipartite, map_prod]
  simp only [map_sub, MvPolynomial.eval_X]
  rw [prod_rows_three, cross_edges_prod_three
    (fun p q => (((y p).val : ℤ) - ((y q).val : ℤ)))]
  rw [prod_afterRow hn w (fun i => y (toLex (0, i))) (fun j => y (toLex (1, j))),
    prod_afterRow hn _ (fun j => y (toLex (1, j))) (fun l => y (toLex (2, l))),
    prod_afterRow hn w (fun i => y (toLex (0, i))) (fun l => y (toLex (2, l)))]
  ring

private def rows_equiv (n : ℕ) :
    ((Fin n → Fin (n+1)) × (Fin n → Fin (n+1)) × (Fin n → Fin (n+1))) ≃
      ((Fin 3 ×ₗ Fin n) → Fin (n+1)) where
  toFun x v := ![x.1, x.2.1, x.2.2] (ofLex v).1 (ofLex v).2
  invFun y := (fun i => y (toLex (0, i)), fun i => y (toLex (1, i)), fun i => y (toLex (2, i)))
  left_inv _ := rfl
  right_inv y := by
    funext v
    obtain ⟨⟨a, i⟩, rfl⟩ := (toLex : Fin 3 × Fin n ≃ (Fin 3 ×ₗ Fin n)).surjective v
    fin_cases a <;> rfl

theorem evalRows (n : ℕ) (hn : Even n) (w : ℕ → ℤ) :
    (∑ y : (Fin 3 ×ₗ Fin n) → Fin (n+1), (∏ v, w (y v).val) *
      MvPolynomial.eval (fun v => ((y v).val : ℤ))
        (graphPolynomial (completeMultipartite 3 n))) = rowSum n w := by
  simp_rw [row_weighted hn]
  rw [← Equiv.sum_comp (rows_equiv n), Fintype.sum_prod_type, rowSum]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have h : (∑ z : Fin (n+1), afterRow (afterRow w x) y z.val)^n =
      ∑ z : Fin n → Fin (n+1), ∏ i, afterRow (afterRow w x) y (z i).val := by
    simpa using Fintype.prod_sum
      (fun (_ : Fin n) (j : Fin (n+1)) => afterRow (afterRow w x) y j.val)
  rw [h, mul_sum, mul_sum]
  rfl

end
end ATFinite


namespace ATFinite
open Finset

def move (w : ℕ → ℤ) (i a j : ℕ) : ℤ := w j * ((j:ℤ)-(i:ℤ))^a

noncomputable def rows (s n : ℕ) (p w : ℕ → ℤ) (F : (ℕ → ℤ) → ℤ) : ℤ :=
  ∑ x : Fin n → Fin s, (∏ i, p (x i).val) * F (fun j => w j * ∏ i, ((j:ℤ)-((x i).val:ℤ)))

private def rowOp (p : ℕ → ℤ) (i : ℕ) : Module.End ℤ ((ℕ → ℤ) → ℤ) where
  toFun F w := p i * F (move w i 1)
  map_add' F G := by
    funext w
    simp [mul_add]
  map_smul' a F := by
    funext w
    simp [mul_left_comm]

private lemma rowOp_apply (p w : ℕ → ℤ) (i : ℕ) (F : (ℕ → ℤ) → ℤ) :
    rowOp p i F w = p i * F (move w i 1) := rfl

private lemma rowOp_comm (p : ℕ → ℤ) (s : ℕ) :
    Commute (rowOp p s) (∑ i : Fin s, rowOp p i.val) := by
  show rowOp p s * (∑ i : Fin s, rowOp p i.val) =
    (∑ i : Fin s, rowOp p i.val) * rowOp p s
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  apply LinearMap.ext
  intro F
  funext w
  have he : move (move w s 1) i.val 1 = move (move w i.val 1) s 1 := by
    funext j
    simp only [move, pow_one]
    ring
  simp only [Module.End.mul_apply, rowOp_apply, he]
  ring

private lemma rowOp_pow (p w : ℕ → ℤ) (i a : ℕ) (F : (ℕ → ℤ) → ℤ) :
    (rowOp p i ^ a) F w = p i ^ a * F (move w i a) := by
  induction a generalizing w with
  | zero =>
    rw [pow_zero, Module.End.one_apply, pow_zero, one_mul]
    exact congrArg F (by funext j; simp [move])
  | succ a ih =>
    have he : move (move w i 1) i a = move w i (a+1) := by
      funext j
      simp only [move, pow_succ]
      ring
    rw [pow_succ', Module.End.mul_apply, rowOp_apply, ih, he, pow_succ]
    ring

private lemma rows_next (s n : ℕ) (p w : ℕ → ℤ) (F : (ℕ → ℤ) → ℤ) :
    rows s (n+1) p w F = ∑ i : Fin s, p i.val * rows s n p (move w i.val 1) F := by
  unfold rows
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin s)), Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    move, pow_one, mul_assoc]

private lemma rows_op (s n : ℕ) (p w : ℕ → ℤ) (F : (ℕ → ℤ) → ℤ) :
    ((∑ i : Fin s, rowOp p i.val) ^ n) F w = rows s n p w F := by
  induction n generalizing w with
  | zero => simp [rows, Module.End.one_apply]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, LinearMap.sum_apply, Finset.sum_apply, rows_next]
    exact sum_congr rfl fun i _ => by rw [rowOp_apply, ih]

theorem rows_succ (s n : ℕ) (p w : ℕ → ℤ) (F : (ℕ → ℤ) → ℤ) :
    rows (s+1) n p w F =
      ∑ a ∈ range (n+1), (n.choose a : ℤ) * p s ^ a * rows s (n-a) p (move w s a) F := by
  have he : (∑ i : Fin (s+1), rowOp p i.val) =
      rowOp p s + ∑ i : Fin s, rowOp p i.val := by
    rw [Fin.sum_univ_castSucc, add_comm]
    rfl
  rw [← rows_op, he, (rowOp_comm p s).add_pow',
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => n.choose a • (rowOp p s ^ a * (∑ i : Fin s, rowOp p i.val) ^ b)),
    LinearMap.sum_apply, Finset.sum_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [LinearMap.smul_apply, Pi.smul_apply, nsmul_eq_mul, Module.End.mul_apply,
    rowOp_pow, rows_op, mul_assoc]

end ATFinite


namespace ATFinite
open Finset
def zsum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | m+1 => zsum f m + f m

def table (p : ℕ → ℤ) (F : (ℕ → ℤ) → ℤ) :
    ℕ → ℕ → (ℕ → ℤ) → ℤ
  | 0, n, w => if n = 0 then F w else 0
  | s+1, n, w =>
    if n = 0 then F w
    else if p s = 0 then table p F s n w
    else if s = 0 then p s ^ n * F (move w s n)
    else table p F s n w + zsum (fun b =>
      (n.choose (b+1) : ℤ) * p s ^ (b+1) * table p F s (n-(b+1)) (move w s (b+1))) n

def inner (n : ℕ) (w : ℕ → ℤ) : ℤ :=
  table w (fun z => zsum z (n+1) ^ n) (n+1) n w

def total (n : ℕ) : ℤ :=
  table (weight n) (inner n) (n+1) n (weight n)


lemma zsum_eq (f : ℕ → ℤ) (m : ℕ) : zsum f m = ∑ i ∈ range m, f i := by
  induction m with
  | zero => simp [zsum]
  | succ m ih => rw [zsum, sum_range_succ, ih]

lemma rows_zero (n : ℕ) (p w : ℕ → ℤ) (F : (ℕ → ℤ) → ℤ) :
    rows 0 n p w F = if n = 0 then F w else 0 := by
  cases n with
  | zero => simp [rows]
  | succ n =>
    have : IsEmpty (Fin (n+1) → Fin 0) := ⟨fun f => Fin.elim0 (f 0)⟩
    simp [rows]

lemma table_eq (s n : ℕ) (p w : ℕ → ℤ) (F : (ℕ → ℤ) → ℤ) :
    table p F s n w = rows s n p w F := by
  induction s generalizing n w with
  | zero => rw [table,rows_zero]
  | succ s ih =>
    rw [table]
    by_cases hn : n = 0
    · subst n
      simp [rows]
    rw [if_neg hn, rows_succ]
    by_cases hp : p s = 0
    · rw [if_pos hp, ih, sum_range_succ']
      have hm : move w s 0 = w := by ext; simp [move]
      simp [hp, hm]
    rw [if_neg hp]
    by_cases hs : s = 0
    · subst s
      rw [if_pos rfl, sum_eq_single n]
      · simp [rows_zero]
      · intro a ha han
        have h : n - a ≠ 0 := by have := mem_range.mp ha; omega
        simp [rows_zero, h]
      · simp
    rw [if_neg hs, zsum_eq, sum_range_succ', add_comm]
    have hm : move w s 0 = w := by ext; simp [move]
    simp only [Nat.choose_zero_right,Nat.cast_one,pow_zero,one_mul,Nat.sub_zero,hm,ih]

lemma total_eq (n : ℕ) (hn : Even n) :
    total n = (n.factorial:ℤ)^(3*n) * C3 n := by
  rw [← extraction_even n hn, evalRows n hn]
  unfold total inner
  simp only [table_eq]
  have h : ∀ f : ℕ → ℤ, zsum f (n+1) = ∑ z : Fin (n+1), f z.val :=
    fun f => by rw [zsum_eq, Fin.sum_univ_eq_sum_range f]
  simp only [h]
  rfl

def chunk (a b : ℕ) :=
  table (weight 6) (inner 6) 5 (6-a-b) (move (move (weight 6) 6 a) 5 b)
def part (a : ℕ) :=
  table (weight 6) (inner 6) 6 (6-a) (move (weight 6) 6 a)

lemma part_eq (a : ℕ) :
    part a = ∑ b ∈ range (6-a+1), ((6-a).choose b : ℤ) * weight 6 5 ^ b * chunk a b := by
  unfold part chunk
  simp only [table_eq]
  exact rows_succ 5 (6-a) (weight 6) _ _

lemma total_six_eq : total 6 = ∑ a ∈ range 7, (Nat.choose 6 a : ℤ) * weight 6 6 ^ a * part a := by
  unfold total part
  simp only [table_eq]
  exact rows_succ 6 6 (weight 6) _ _

set_option maxHeartbeats 8000000 in
private theorem s00 : chunk 0 0 = 330963024651944176167834689431052305491182748067430400000000000000 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem s01 : chunk 0 1 = 1717474319321819011850988544430717347573820030976000000000000000 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem s02 : chunk 0 2 = -21735046519083155870162708765712589843443480526848000000000000 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem s03 : chunk 0 3 = -981505263824312426208179044752891639743782060032000000000000 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem s04 : chunk 0 4 = -95265160083494323988549375389879487759539765248000000000000 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem s05 : chunk 0 5 = 1874875104189683414118262037626718487419289600000000000000 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem s06 : chunk 0 6 = 4999839377904281545701454775117373258910924800000000000000 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem s10 : chunk 1 0 = -85335485545421711098855042006265866492930582118400000000000000 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem s11 : chunk 1 1 = 6906355781994278570367478315998234166387802112000000000000 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem s12 : chunk 1 2 = -12050186352314972239882797266916022987096326144000000000000 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem s13 : chunk 1 3 = 1440652194080942475322392802681273975522197504000000000000 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem s14 : chunk 1 4 = 30485887184719752350482572858585726213232263168000000000000 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem s15 : chunk 1 5 = 329601697370663389682232588018230831254968729600000000000000 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem s20 : chunk 2 0 = -8593191866690057541458589066288513583850798972928000000000000 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem s21 : chunk 2 1 = -299708167213018884402115767159780295675610136576000000000000 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem s22 : chunk 2 2 = 674765719642941958030567981856855900094493360128000000000000 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem s23 : chunk 2 3 = 1642339447992492238203267316670716044778735140864000000000000 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem s24 : chunk 2 4 = 5586297424874219401867349872006534940398517747712000000000000 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem s30 : chunk 3 0 = -4136418910950742671911464312722832717740169494528000000000000 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem s31 : chunk 3 1 = 31151658262582221321374794895523708875449464520704000000000000 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem s32 : chunk 3 2 = 54238244115112806728745844577099230658553767264256000000000000 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem s33 : chunk 3 3 = 7043138226102235341982690668398645995713255702528000000000000 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem s40 : chunk 4 0 = 291034536113591233455939122235976349919468230541312000000000000 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem s41 : chunk 4 1 = 953380187994517613475598738086985318838655277596672000000000000 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem s42 : chunk 4 2 = -2484643404544524074481128245433286930643100545056768000000000000 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem s50 : chunk 5 0 = -9089733775960688766849834168748608849051693298483200000000000000 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem s51 : chunk 5 1 = -70886679629475574429130603545840470849194025182822400000000000000 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem s60 : chunk 6 0 = -1009341880295886847964689763285262898613726684695756800000000000000 := by decide +kernel


private theorem total_six :
    total 6 = (720:ℤ)^18 * 143934466326000 := by
  rw [total_six_eq]
  simp only [sum_range_succ, sum_range_zero, part_eq, Nat.reduceSub,
    s00, s01, s02, s03, s04, s05, s06, s10, s11, s12, s13, s14, s15, s20, s21, s22, s23, s24, s30, s31, s32, s33, s40, s41, s42, s50, s51, s60]
  decide +kernel

theorem cert (n : ℕ) (hn : Even n) (y : ℤ)
    (hy : total n = (n.factorial:ℤ)^(3*n) * y) : C3 n = y := by
  rw [total_eq n hn] at hy
  exact mul_left_cancel₀ (by positivity) hy

theorem two : C3 2 = 6 := cert 2 (by decide) 6 (by decide +kernel)
set_option maxHeartbeats 1500000 in
theorem four : C3 4 = 99630 := cert 4 (by decide) 99630 (by decide +kernel)

theorem six : C3 6 = 143934466326000 := by
  apply cert 6 (by decide)
  have he : (Nat.factorial 6:ℤ) = 720 := by decide
  rw [he]
  exact total_six

end ATFinite

theorem OMA.solution : OMA.R_mo_468040_R2_H2_R1.H1 :=
  ⟨ATFinite.two, ATFinite.four, ATFinite.six⟩
