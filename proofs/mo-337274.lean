import OMAStatements.S_mo_337274
import Mathlib

open OMA.S_mo_337274 MvPowerSeries Filter
open scoped BigOperators

namespace OMA_Helpers

variable {k : Type} [Field k] {n r : ℕ} {a : Fin (n + 1) → Series k r}

noncomputable def idx {L : ℕ} (u : Fin r → Fin L) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (u i).val)

lemma idx_inj {L : ℕ} : Function.Injective (idx (r := r) (L := L)) := by
  intro u v h
  funext i
  exact Fin.ext (DFunLike.congr_fun h i)

lemma idx_deg {L : ℕ} (u : Fin r → Fin L) : (idx u).degree ≤ r * L := by
  rw [Finsupp.degree_eq_sum]
  calc
    _ ≤ ∑ _i : Fin r, L := Finset.sum_le_sum fun i _ => (u i).isLt.le
    _ = _ := by simp

lemma independent_blocks {L : ℕ} (g : Series k r) (hg : g ≠ 0)
    (ho : (↑(r * L) : ℕ∞) < g.order) (B : ℕ) :
    LinearIndependent k (fun p : Fin B × (Fin r → Fin L) =>
      g ^ p.1.val * monomial (idx p.2) (1 : k)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  induction B with
  | zero => intro c h p; exact Fin.elim0 p.1
  | succ B ih =>
    intro c h
    let tail := ∑ j : Fin B, ∑ u : Fin r → Fin L,
      c (j.succ, u) • (g ^ j.val * monomial (idx u) (1 : k))
    have he : (∑ u : Fin r → Fin L, c (0, u) • monomial (idx u) (1 : k)) +
        g * tail = 0 := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_succ] at h
      simpa only [tail, Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ',
        mul_assoc, Finset.mul_sum, mul_smul_comm] using h
    have hc (u : Fin r → Fin L) : c (0, u) = 0 := by
      have hh : coeff (idx u) (g * tail) = 0 := by
        apply coeff_of_lt_order
        rw [order_mul]
        exact ((show (↑(idx u).degree : ℕ∞) ≤ ↑(r * L) by
          exact_mod_cast idx_deg u).trans_lt ho).trans_le le_self_add
      have H := congrArg (coeff (idx u)) he
      rw [map_add, hh, add_zero, map_zero, map_sum,
        Finset.sum_eq_single u] at H
      · simpa using H
      · intro v _ hv
        rw [map_smul, coeff_monomial_ne (idx_inj.ne (Ne.symm hv)), smul_zero]
      · simp
    have ht : tail = 0 := by
      simp only [hc, zero_smul, Finset.sum_const_zero, zero_add] at he
      exact (mul_eq_zero.mp he).resolve_left hg
    have hi := ih (fun p => c (p.1.succ, p.2)) (by
      rw [Fintype.sum_prod_type]
      exact ht)
    rintro ⟨j, u⟩
    cases j using Fin.cases with
    | zero => exact hc u
    | succ i => exact hi (i, u)

lemma coord_mem (i : Fin (n + 1)) : a i ∈ sections a 1 := by
  intro j _
  rw [pow_one]
  exact Algebra.subset_adjoin (Set.mem_range_self i)

lemma mul_mem {d e : ℕ} {f g : Series k r}
    (hf : f ∈ sections a d) (hg : g ∈ sections a e) :
    f * g ∈ sections a (d + e) := by
  intro i hi
  rw [map_mul, pow_add, ← div_mul_div_comm]
  exact (chart a i).mul_mem (hf i hi) (hg i hi)

lemma pow_mem {d : ℕ} {f : Series k r} (hf : f ∈ sections a d) (s : ℕ) :
    f ^ s ∈ sections a (d * s) := by
  intro i hi
  rw [map_pow, pow_mul, ← div_pow]
  exact (chart a i).pow_mem (hf i hi) s

lemma raise_deg (h0 : a 0 = 1) {d e : ℕ} {f : Series k r}
    (hf : f ∈ sections a d) (h : d ≤ e) : f ∈ sections a e := by
  have H := mul_mem hf (pow_mem (coord_mem (a := a) 0) (e - d))
  simpa only [h0, one_pow, mul_one, one_mul, Nat.add_sub_of_le h] using H

lemma mono_mem (hx : ∀ j : Fin r, ∃ i, a i = X j) (u : Fin r →₀ ℕ) :
    monomial u (1 : k) ∈ sections a u.degree := by
  rw [monomial_one_eq, Finsupp.prod_fintype _ _ (by simp), Finsupp.degree_eq_sum]
  intro i hi
  rw [map_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
  apply Subalgebra.prod_mem
  intro j _
  obtain ⟨l, hl⟩ := hx j
  rw [map_pow, ← div_pow, ← hl]
  exact (chart a i).pow_mem (Algebra.subset_adjoin (Set.mem_range_self l)) _

lemma count_sections (hr : r ≤ n) (h0 : a 0 = 1)
    (hx : ∀ j : Fin r, ∃ i, a i = X j)
    (hfin : ∀ t, Module.Finite k (sections a t))
    {d m B : ℕ} (hm : n * (B * (d + 1)) < m)
    {f : Series k r} (hf : f ∈ sections a d) (hne : f ≠ 0)
    (ho : (m : ℕ∞) ≤ f.order) {s : ℕ} (hs : 0 < s) :
    let L := B * (d + 1) * s
    B * L ^ r ≤ Module.finrank k (sections a ((n + 1) * L)) := by
  intro L
  let V := sections a ((n + 1) * L)
  have : Module.Finite k V := hfin _
  have gap : (↑(r * L) : ℕ∞) < (f ^ s).order := by
    have H : r * L < s * m := by
      calc
        r * L ≤ n * L := Nat.mul_le_mul_right _ hr
        _ = s * (n * (B * (d + 1))) := by unfold L; ring
        _ < _ := Nat.mul_lt_mul_of_pos_left hm hs
    refine lt_of_lt_of_le (b := (↑(s * m) : ℕ∞)) (by exact_mod_cast H) ?_
    rw [Nat.cast_mul, ← nsmul_eq_mul]
    exact (nsmul_le_nsmul_right ho s).trans (le_order_pow s)
  let v : Fin B × (Fin r → Fin L) → V := fun p =>
    ⟨(f ^ s) ^ p.1.val * monomial (idx p.2) (1 : k), by
      apply raise_deg h0 (mul_mem (pow_mem (pow_mem hf s) p.1.val) (mono_mem hx _))
      rw [add_mul, one_mul, add_comm (n * L)]
      apply Nat.add_le_add
      · calc
          d * s * p.1.val ≤ (d + 1) * s * B := by
            gcongr
            · exact Nat.le_succ _
            · exact p.1.isLt.le
          _ = L := by unfold L; ring
      · exact (idx_deg p.2).trans (Nat.mul_le_mul_right L hr)⟩
  have hv : LinearIndependent k v :=
    LinearIndependent.of_comp V.subtype (independent_blocks _ (pow_ne_zero s hne) gap B)
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using
    hv.fintype_card_le_finrank

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_337274.main := by
  intro δ n
  let B := (δ + 1) * (n + 1) ^ n
  have hB : 0 < B := by unfold B; positivity
  refine ⟨n * B, ?_⟩
  intro k _ r hr a h0 _ hx ha d m hm f hf ho
  by_contra hne
  have hlim : (δ : ℝ) / (r.factorial : ℝ) < ↑(δ + 1 : ℕ) := by
    have hfac : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
    refine lt_of_le_of_lt (div_le_self (by positivity) hfac) ?_
    simp
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ha.2.eventually (gt_mem_nhds hlim))
  let s := N + 1
  let L := B * (d + 1) * s
  have hs : 0 < s := Nat.succ_pos _
  have hL : 0 < L := by unfold L; positivity
  have ht : N ≤ (n + 1) * L := by
    have H : s ≤ L := Nat.le_mul_of_pos_left _ (by positivity)
    exact (Nat.le_succ N).trans (H.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  have hu := hN _ ht
  change (Module.finrank k (sections a ((n + 1) * L)) : ℝ) /
    (↑((n + 1) * L) : ℝ) ^ r < ↑(δ + 1 : ℕ) at hu
  have hu' := (div_lt_iff₀ (by positivity : 0 < (↑((n + 1) * L) : ℝ) ^ r)).mp hu
  have hu'' : Module.finrank k (sections a ((n + 1) * L)) <
      (δ + 1) * ((n + 1) * L) ^ r := by exact_mod_cast hu'
  rw [mul_pow, ← mul_assoc (δ + 1) ((n + 1) ^ r) (L ^ r)] at hu''
  have hlo : B * L ^ r ≤ Module.finrank k (sections a ((n + 1) * L)) :=
    count_sections hr h0 hx ha.1 (by rwa [← mul_assoc]) hf hne ho hs
  apply (not_lt_of_ge hlo)
  apply hu''.trans_le
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (Nat.succ_pos n) hr))
