import OMAReductions.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1
import Mathlib

namespace OMA.OpGLimitingSubsequenceSumsH1

open Finset Polynomial
open scoped BigOperators

section AlternatingMoments

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] {R : Type*} [CommRing R]
    (T : Finset α) (hT : T.Nonempty) :
    ∑ S ∈ T.powerset, (-1 : R) ^ S.card = 0 := by
  obtain ⟨x, hx⟩ := hT
  have hTeq : insert x (T.erase x) = T := Finset.insert_erase hx
  have hxnot : x ∉ T.erase x := Finset.notMem_erase x T
  rw [← hTeq, Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image]
    · rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro S hS
      have hxS : x ∉ S := fun h => hxnot (Finset.mem_powerset.mp hS h)
      rw [Finset.card_insert_of_notMem hxS, pow_succ]
      ring
    · intro A hA B hB hAB
      have hxA : x ∉ A := fun h => hxnot (Finset.mem_powerset.mp hA h)
      have hxB : x ∉ B := fun h => hxnot (Finset.mem_powerset.mp hB h)
      simpa [hxA, hxB] using congrArg (fun U : Finset α => U.erase x) hAB
  · rw [Finset.disjoint_left]
    intro S hS1 hS2
    obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hS2
    exact hxnot (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self x U))

private lemma sum_powerset_filter_mem {α : Type*} [DecidableEq α] {R : Type*} [AddCommMonoid R]
    (T : Finset α) {x : α} (hx : x ∈ T) (F : Finset α → R) :
    ∑ S ∈ T.powerset.filter (fun S => x ∈ S), F S =
      ∑ S ∈ (T.erase x).powerset, F (insert x S) := by
  have hxnot : x ∉ T.erase x := Finset.notMem_erase x T
  refine Finset.sum_nbij' (fun S => S.erase x) (fun S => insert x S) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨hSp, hxS⟩ := Finset.mem_filter.mp hS
    exact Finset.mem_powerset.mpr (Finset.erase_subset_erase x (Finset.mem_powerset.mp hSp))
  · intro S hS
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.mem_insert_self x S⟩
    exact Finset.insert_subset hx ((Finset.mem_powerset.mp hS).trans (Finset.erase_subset x T))
  · intro S hS
    exact Finset.insert_erase (Finset.mem_filter.mp hS).2
  · intro S hS
    have hxS : x ∉ S := fun h => hxnot (Finset.mem_powerset.mp hS h)
    exact Finset.erase_insert hxS
  · intro S hS
    rw [Finset.insert_erase (Finset.mem_filter.mp hS).2]

private lemma sum_powerset_mul_pow_eq_zero {α : Type*} [DecidableEq α] {R : Type*} [CommRing R] :
    ∀ m : ℕ, ∀ (T : Finset α) (f g : α → R) (k l : ℕ),
      k + l = m → m < T.card →
      ∑ S ∈ T.powerset, (-1 : R) ^ S.card * (∑ i ∈ S, f i) ^ k * (∑ i ∈ S, g i) ^ l = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro T f g k l hkl hlt
    cases k with
    | zero =>
      cases l with
      | zero =>
        simp only [pow_zero, mul_one]
        exact sum_powerset_neg_one_pow T (Finset.card_pos.mp (by omega))
      | succ l' =>
        have hstep :
            ∑ S ∈ T.powerset, (-1 : R) ^ S.card * (∑ i ∈ S, f i) ^ 0 * (∑ i ∈ S, g i) ^ (l' + 1) =
              ∑ i ∈ T, g i * ∑ S ∈ T.powerset.filter (fun S => i ∈ S),
                (-1 : R) ^ S.card * (∑ j ∈ S, g j) ^ l' := by
          calc
            ∑ S ∈ T.powerset, (-1 : R) ^ S.card * (∑ i ∈ S, f i) ^ 0 * (∑ i ∈ S, g i) ^ (l' + 1)
                = ∑ S ∈ T.powerset, ∑ i ∈ T,
                    if i ∈ S then g i * ((-1 : R) ^ S.card * (∑ j ∈ S, g j) ^ l') else 0 := by
                  refine Finset.sum_congr rfl fun S hS => ?_
                  have hST : S ⊆ T := Finset.mem_powerset.mp hS
                  have hfilt : T.filter (fun i => i ∈ S) = S := by
                    ext i
                    simp only [Finset.mem_filter]
                    exact ⟨fun h => h.2, fun h => ⟨hST h, h⟩⟩
                  rw [← Finset.sum_filter, hfilt, ← Finset.sum_mul, pow_zero, mul_one, pow_succ']
                  ring
            _ = ∑ i ∈ T, ∑ S ∈ T.powerset,
                  if i ∈ S then g i * ((-1 : R) ^ S.card * (∑ j ∈ S, g j) ^ l') else 0 :=
                Finset.sum_comm
            _ = ∑ i ∈ T, g i * ∑ S ∈ T.powerset.filter (fun S => i ∈ S),
                  (-1 : R) ^ S.card * (∑ j ∈ S, g j) ^ l' := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← Finset.sum_filter, ← Finset.mul_sum]
        rw [hstep]
        apply Finset.sum_eq_zero
        intro i hi
        rw [sum_powerset_filter_mem T hi]
        have hinner :
            ∑ S ∈ (T.erase i).powerset,
              (-1 : R) ^ (insert i S).card * (∑ j ∈ insert i S, g j) ^ l' = 0 := by
          have hexp : ∀ S ∈ (T.erase i).powerset,
              (-1 : R) ^ (insert i S).card * (∑ j ∈ insert i S, g j) ^ l' =
                ∑ r ∈ Finset.range (l' + 1),
                  (-((l'.choose r : R) * (g i) ^ (l' - r))) *
                    ((-1 : R) ^ S.card * (∑ j ∈ S, f j) ^ 0 * (∑ j ∈ S, g j) ^ r) := by
            intro S hS
            have hiS : i ∉ S := fun h => Finset.notMem_erase i T (Finset.mem_powerset.mp hS h)
            rw [Finset.card_insert_of_notMem hiS, Finset.sum_insert hiS,
              add_comm (g i), add_pow, pow_succ, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [pow_zero, mul_one]
            ring
          rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
          apply Finset.sum_eq_zero
          intro r hr
          have hrl : r ≤ l' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          rw [← Finset.mul_sum]
          have hz := ih r (by omega) (T.erase i) f g 0 r (by omega)
            (by rw [Finset.card_erase_of_mem hi]; omega)
          rw [hz, mul_zero]
        rw [hinner, mul_zero]
    | succ k' =>
      have hstep :
          ∑ S ∈ T.powerset, (-1 : R) ^ S.card * (∑ i ∈ S, f i) ^ (k' + 1) * (∑ i ∈ S, g i) ^ l =
            ∑ i ∈ T, f i * ∑ S ∈ T.powerset.filter (fun S => i ∈ S),
              (-1 : R) ^ S.card * (∑ j ∈ S, f j) ^ k' * (∑ j ∈ S, g j) ^ l := by
        calc
          ∑ S ∈ T.powerset, (-1 : R) ^ S.card * (∑ i ∈ S, f i) ^ (k' + 1) * (∑ i ∈ S, g i) ^ l
              = ∑ S ∈ T.powerset, ∑ i ∈ T,
                  if i ∈ S then f i * ((-1 : R) ^ S.card * (∑ j ∈ S, f j) ^ k' * (∑ j ∈ S, g j) ^ l)
                  else 0 := by
                refine Finset.sum_congr rfl fun S hS => ?_
                have hST : S ⊆ T := Finset.mem_powerset.mp hS
                have hfilt : T.filter (fun i => i ∈ S) = S := by
                  ext i
                  simp only [Finset.mem_filter]
                  exact ⟨fun h => h.2, fun h => ⟨hST h, h⟩⟩
                rw [← Finset.sum_filter, hfilt, ← Finset.sum_mul, pow_succ']
                ring
          _ = ∑ i ∈ T, ∑ S ∈ T.powerset,
                if i ∈ S then f i * ((-1 : R) ^ S.card * (∑ j ∈ S, f j) ^ k' * (∑ j ∈ S, g j) ^ l)
                else 0 :=
              Finset.sum_comm
          _ = ∑ i ∈ T, f i * ∑ S ∈ T.powerset.filter (fun S => i ∈ S),
                (-1 : R) ^ S.card * (∑ j ∈ S, f j) ^ k' * (∑ j ∈ S, g j) ^ l := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_filter, ← Finset.mul_sum]
      rw [hstep]
      apply Finset.sum_eq_zero
      intro i hi
      rw [sum_powerset_filter_mem T hi]
      have hinner :
          ∑ S ∈ (T.erase i).powerset,
            (-1 : R) ^ (insert i S).card * (∑ j ∈ insert i S, f j) ^ k' *
              (∑ j ∈ insert i S, g j) ^ l = 0 := by
        have hexp : ∀ S ∈ (T.erase i).powerset,
            (-1 : R) ^ (insert i S).card * (∑ j ∈ insert i S, f j) ^ k' *
              (∑ j ∈ insert i S, g j) ^ l =
              ∑ r ∈ Finset.range (k' + 1), ∑ s ∈ Finset.range (l + 1),
                (-((k'.choose r : R) * (f i) ^ (k' - r) *
                  ((l.choose s : R) * (g i) ^ (l - s)))) *
                  ((-1 : R) ^ S.card * (∑ j ∈ S, f j) ^ r * (∑ j ∈ S, g j) ^ s) := by
          intro S hS
          have hiS : i ∉ S := fun h => Finset.notMem_erase i T (Finset.mem_powerset.mp hS h)
          rw [Finset.card_insert_of_notMem hiS, Finset.sum_insert hiS, Finset.sum_insert hiS,
            add_comm (f i), add_comm (g i), add_pow, add_pow, pow_succ]
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
          ring
        rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro r hr
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro s hs
        have hrk : r ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hsl : s ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        rw [← Finset.mul_sum]
        have hz := ih (r + s) (by omega) (T.erase i) f g r s rfl
          (by rw [Finset.card_erase_of_mem hi]; omega)
        rw [hz, mul_zero]
      rw [hinner, mul_zero]

end AlternatingMoments

section InterpolationAndSZ

private noncomputable def indPoly {p : ℕ} (u : ZMod p) : Polynomial (ZMod p) :=
  1 - (Polynomial.X - Polynomial.C u) ^ (p - 1)

private lemma eval_indPoly {p : ℕ} [Fact p.Prime] (u r : ZMod p) :
    (indPoly u).eval r = if r = u then 1 else 0 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  simp only [indPoly, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  by_cases h : r = u
  · subst h
    rw [if_pos rfl, sub_self, zero_pow (by omega), sub_zero]
  · rw [if_neg h, ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr h), sub_self]

private lemma indPoly_natDegree_lt {p : ℕ} [Fact p.Prime] (u : ZMod p) :
    (indPoly u).natDegree < p := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h1 : ((Polynomial.X - Polynomial.C u) ^ (p - 1)).natDegree ≤ p - 1 := by
    calc ((Polynomial.X - Polynomial.C u) ^ (p - 1)).natDegree
        ≤ (p - 1) * (Polynomial.X - Polynomial.C u).natDegree := Polynomial.natDegree_pow_le
      _ ≤ (p - 1) * 1 := Nat.mul_le_mul_left _ (by
          exact (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp)))
      _ = p - 1 := Nat.mul_one _
  have h2 : (indPoly u).natDegree ≤ p - 1 := by
    unfold indPoly
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) h1)
  omega

private lemma coeff_indPoly_of_ge {p : ℕ} [Fact p.Prime] (u : ZMod p) {i : ℕ} (hi : p ≤ i) :
    (indPoly u).coeff i = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt ((indPoly_natDegree_lt u).trans_le hi)

private lemma coeff_indPoly_formula {p : ℕ} [Fact p.Prime] (u : ZMod p) {i : ℕ} (hi : i < p) :
    (indPoly u).coeff i =
      (if i = 0 then (1 : ZMod p) else 0) -
        ((p - 1).choose i : ZMod p) * (-1 : ZMod p) ^ (p - 1 - i) * u ^ (p - 1 - i) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpow :
      (Polynomial.X - Polynomial.C u) ^ (p - 1) =
        ∑ m ∈ Finset.range p,
          Polynomial.C (((p - 1).choose m : ZMod p) * (-1 : ZMod p) ^ (p - 1 - m) *
            u ^ (p - 1 - m)) * Polynomial.X ^ m := by
    rw [sub_eq_add_neg, ← map_neg, add_pow, show p - 1 + 1 = p by omega]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← map_pow, ← map_natCast Polynomial.C, show (-u) ^ (p - 1 - m) =
      (-1 : ZMod p) ^ (p - 1 - m) * u ^ (p - 1 - m) by rw [neg_eq_neg_one_mul, mul_pow]]
    simp only [map_mul]
    ring
  unfold indPoly
  rw [Polynomial.coeff_sub, Polynomial.coeff_one, hpow, Polynomial.finsetSum_coeff]
  congr 1
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range p) i]
  simp [hi]

private lemma card_filter_eval_eq_zero_le {p : ℕ} [Fact p.Prime]
    (P : Polynomial (ZMod p)) (hP : P ≠ 0) :
    (Finset.univ.filter (fun x : ZMod p => P.eval x = 0)).card ≤ P.natDegree := by
  classical
  have hsub : Finset.univ.filter (fun x : ZMod p => P.eval x = 0) ⊆ P.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
    exact (Finset.mem_filter.mp hx).2
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P))

private theorem prime_bollobas_leader (p t : ℕ) (hp : p.Prime) (ht : t ≤ p - 1)
    (a : Fin (p - 1 + t) → ZMod p × ZMod p)
    (h0 : 0 ∉ OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n.subseqSums a) :
    p * (t + 1) - 1 ≤
      (OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n.subseqSums a).card := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  let ℓ := p - 1 + t
  let c : ZMod p × ZMod p → ZMod p := fun g =>
    ∑ S ∈ (Finset.univ : Finset (Fin ℓ)).powerset.filter (fun S => ∑ i ∈ S, a i = g),
      (-1 : ZMod p) ^ S.card
  have hc0 : c 0 = 1 := by
    have hfilt :
        (Finset.univ : Finset (Fin ℓ)).powerset.filter (fun S => ∑ i ∈ S, a i = 0) = {∅} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.mem_singleton]
      constructor
      · intro hsum
        by_contra hne
        apply h0
        rw [OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1.mem_subseqSums]
        exact ⟨S, Finset.nonempty_iff_ne_empty.mpr hne, hsum⟩
      · rintro rfl
        simp
    dsimp only [c]
    rw [hfilt, Finset.sum_singleton, Finset.card_empty, pow_zero]
  have hcsupp : ∀ g : ZMod p × ZMod p, c g ≠ 0 →
      g ∈ insert 0 (OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n.subseqSums a) := by
    intro g hcg
    by_cases hg0 : g = 0
    · subst hg0
      exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      have hne :
          ((Finset.univ : Finset (Fin ℓ)).powerset.filter (fun S => ∑ i ∈ S, a i = g)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        exact hcg (by dsimp only [c]; rw [hempty, Finset.sum_empty])
      obtain ⟨S, hS⟩ := hne
      have hsum : ∑ i ∈ S, a i = g := (Finset.mem_filter.mp hS).2
      have hSne : S.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        rintro rfl
        simp at hsum
        exact hg0 hsum.symm
      rw [OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1.mem_subseqSums]
      exact ⟨S, hSne, hsum⟩
  have hmom : ∀ k l : ℕ, k + l < ℓ →
      ∑ u : ZMod p, ∑ v : ZMod p, c (u, v) * u ^ k * v ^ l = 0 := by
    intro k l hkl
    have hpair :
        ∑ u : ZMod p, ∑ v : ZMod p, c (u, v) * u ^ k * v ^ l =
          ∑ g : ZMod p × ZMod p, c g * g.1 ^ k * g.2 ^ l := by
      rw [Fintype.sum_prod_type]
    rw [hpair]
    have hfib :
        ∑ g : ZMod p × ZMod p, c g * g.1 ^ k * g.2 ^ l =
          ∑ S ∈ (Finset.univ : Finset (Fin ℓ)).powerset,
            (-1 : ZMod p) ^ S.card * (∑ i ∈ S, (a i).1) ^ k * (∑ i ∈ S, (a i).2) ^ l := by
      have hrewrite : ∀ g : ZMod p × ZMod p,
          c g * g.1 ^ k * g.2 ^ l =
            ∑ S ∈ (Finset.univ : Finset (Fin ℓ)).powerset.filter (fun S => ∑ i ∈ S, a i = g),
              (-1 : ZMod p) ^ S.card * (∑ i ∈ S, (a i).1) ^ k * (∑ i ∈ S, (a i).2) ^ l := by
        intro g
        dsimp only [c]
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hsum : ∑ i ∈ S, a i = g := (Finset.mem_filter.mp hS).2
        have h1 : ∑ i ∈ S, (a i).1 = g.1 := by
          rw [← Prod.fst_sum, hsum]
        have h2 : ∑ i ∈ S, (a i).2 = g.2 := by
          rw [← Prod.snd_sum, hsum]
        rw [h1, h2]
      simp_rw [hrewrite]
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    rw [hfib]
    exact sum_powerset_mul_pow_eq_zero (k + l) Finset.univ (fun i => (a i).1) (fun i => (a i).2)
      k l rfl (by simp only [Finset.card_univ, Fintype.card_fin]; exact hkl)
  let Q : ℕ → Polynomial (ZMod p) := fun j =>
    ∑ u : ZMod p, ∑ v : ZMod p, (c (u, v) * (indPoly v).coeff j) • indPoly u
  have hevalQ : ∀ r s : ZMod p, ∑ j ∈ Finset.range p, (Q j).eval r * s ^ j = c (r, s) := by
    intro r s
    have hstep1 : ∀ j ∈ Finset.range p,
        (Q j).eval r * s ^ j =
          ∑ u : ZMod p, ∑ v : ZMod p,
            c (u, v) * (indPoly u).eval r * ((indPoly v).coeff j * s ^ j) := by
      intro j _
      dsimp only [Q]
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      ring
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.range p)]
    have hinner : ∀ u v : ZMod p,
        ∑ j ∈ Finset.range p, c (u, v) * (indPoly u).eval r * ((indPoly v).coeff j * s ^ j) =
          c (u, v) * (if r = u then 1 else 0) * (if s = v then 1 else 0) := by
      intro u v
      rw [← Finset.mul_sum, eval_indPoly u r]
      have hev : ∑ j ∈ Finset.range p, (indPoly v).coeff j * s ^ j = (indPoly v).eval s := by
        rw [Polynomial.eval_eq_sum_range' (indPoly_natDegree_lt v)]
      rw [hev, eval_indPoly v s]
    simp_rw [hinner]
    trans ∑ u : ZMod p, if r = u then c (u, s) else 0
    · refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hru : r = u
      · subst hru
        simp only [if_true, mul_one, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq Finset.univ s]
        simp
      · simp [hru]
    · rw [Finset.sum_ite_eq Finset.univ r]
      simp
  let d := p - 1 - t
  have hcoeffQ : ∀ i j : ℕ, d < i + j → (Q j).coeff i = 0 := by
    intro i j hij
    dsimp only [Q]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul]
    by_cases hi : i < p
    · by_cases hj : j < p
      · have hterm : ∀ u v : ZMod p,
            c (u, v) * (indPoly v).coeff j * (indPoly u).coeff i =
              ((if i = 0 then (1 : ZMod p) else 0) * (if j = 0 then (1 : ZMod p) else 0)) *
                (c (u, v) * u ^ 0 * v ^ 0) -
              ((if i = 0 then (1 : ZMod p) else 0) *
                ((p - 1).choose j : ZMod p) * (-1 : ZMod p) ^ (p - 1 - j)) *
                (c (u, v) * u ^ 0 * v ^ (p - 1 - j)) -
              (((p - 1).choose i : ZMod p) * (-1 : ZMod p) ^ (p - 1 - i) *
                (if j = 0 then (1 : ZMod p) else 0)) *
                (c (u, v) * u ^ (p - 1 - i) * v ^ 0) +
              (((p - 1).choose i : ZMod p) * (-1 : ZMod p) ^ (p - 1 - i) *
                ((p - 1).choose j : ZMod p) * (-1 : ZMod p) ^ (p - 1 - j)) *
                (c (u, v) * u ^ (p - 1 - i) * v ^ (p - 1 - j)) := by
          intro u v
          rw [coeff_indPoly_formula u hi, coeff_indPoly_formula v hj, pow_zero]
          ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hm00 : ∑ u : ZMod p, ∑ v : ZMod p, c (u, v) * u ^ 0 * v ^ 0 = 0 :=
          hmom 0 0 (by omega)
        have hm0j : ∑ u : ZMod p, ∑ v : ZMod p, c (u, v) * u ^ 0 * v ^ (p - 1 - j) = 0 :=
          hmom 0 (p - 1 - j) (by omega)
        have hmi0 : ∑ u : ZMod p, ∑ v : ZMod p, c (u, v) * u ^ (p - 1 - i) * v ^ 0 = 0 :=
          hmom (p - 1 - i) 0 (by omega)
        have hmij : ∑ u : ZMod p, ∑ v : ZMod p,
            c (u, v) * u ^ (p - 1 - i) * v ^ (p - 1 - j) = 0 :=
          hmom (p - 1 - i) (p - 1 - j) (by omega)
        rw [hm00, hm0j, hmi0, hmij]
        ring
      · have hjge : p ≤ j := Nat.le_of_not_lt hj
        refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
        rw [coeff_indPoly_of_ge v hjge, mul_zero, zero_mul]
    · have hige : p ≤ i := Nat.le_of_not_lt hi
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
      rw [coeff_indPoly_of_ge u hige, mul_zero]
  have hQzero : ∀ j : ℕ, d < j → Q j = 0 := by
    intro j hj
    ext i
    rw [Polynomial.coeff_zero]
    exact hcoeffQ i j (by omega)
  have hQdeg : ∀ j : ℕ, j ≤ d → (Q j).natDegree ≤ d - j := by
    intro j hj
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    exact hcoeffQ i j (by omega)
  let J := (Finset.range (d + 1)).filter (fun j => Q j ≠ 0)
  have hJne : J.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hall : ∀ j < p, Q j = 0 := by
      intro j hjp
      by_cases hjd : j ≤ d
      · by_contra hne
        have hmem : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty j hmem
      · exact hQzero j (by omega)
    have h0eval := hevalQ 0 0
    have hsum0 : ∑ j ∈ Finset.range p, (Q j).eval 0 * (0 : ZMod p) ^ j = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [hall j (Finset.mem_range.mp hj), Polynomial.eval_zero, zero_mul]
    rw [hsum0] at h0eval
    have h10 : (1 : ZMod p) = 0 := hc0.symm.trans h0eval.symm
    exact one_ne_zero h10
  let j₀ := J.max' hJne
  have hj₀_mem : j₀ ∈ J := Finset.max'_mem J hJne
  have hj₀_le_d : j₀ ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj₀_mem).1)
  have hj₀_ne : Q j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
  have hj₀_above : ∀ j : ℕ, j₀ < j → Q j = 0 := by
    intro j hj
    by_cases hjd : j ≤ d
    · by_contra hne
      have hmem : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
      have hle := Finset.le_max' J j hmem
      omega
    · exact hQzero j (by omega)
  let Rgood := (Finset.univ : Finset (ZMod p)).filter (fun r => (Q j₀).eval r ≠ 0)
  have hRgood_card : p - (d - j₀) ≤ Rgood.card := by
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p)))
      (fun r => (Q j₀).eval r = 0)
    simp only [Finset.card_univ, ZMod.card] at hpart
    have hzeros := (card_filter_eval_eq_zero_le (Q j₀) hj₀_ne).trans (hQdeg j₀ hj₀_le_d)
    change (Finset.univ.filter (fun r : ZMod p => (Q j₀).eval r = 0)).card + Rgood.card = p at hpart
    omega
  have hSgood_card : ∀ r ∈ Rgood,
      p - j₀ ≤ ((Finset.univ : Finset (ZMod p)).filter (fun s => c (r, s) ≠ 0)).card := by
    intro r hr
    have hQr : (Q j₀).eval r ≠ 0 := (Finset.mem_filter.mp hr).2
    let Py : Polynomial (ZMod p) :=
      ∑ j ∈ Finset.range (j₀ + 1), Polynomial.C ((Q j).eval r) * Polynomial.X ^ j
    have hPy_eval : ∀ s : ZMod p, Py.eval s = c (r, s) := by
      intro s
      rw [← hevalQ r s]
      dsimp only [Py]
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      have hsub : Finset.range (j₀ + 1) ⊆ Finset.range p := Finset.range_mono (by omega)
      refine Finset.sum_subset hsub ?_
      intro j _ hjnot
      have hjgt : j₀ < j := by
        simp only [Finset.mem_range] at hjnot
        omega
      rw [hj₀_above j hjgt, Polynomial.eval_zero, zero_mul]
    have hPy_coeff : Py.coeff j₀ = (Q j₀).eval r := by
      dsimp only [Py]
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq (Finset.range (j₀ + 1)) j₀]
      simp
    have hPy_ne : Py ≠ 0 := by
      intro hzero
      rw [hzero, Polynomial.coeff_zero] at hPy_coeff
      exact hQr hPy_coeff.symm
    have hPy_deg : Py.natDegree ≤ j₀ := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      dsimp only [Py]
      rw [Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro m hm
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (by have := Finset.mem_range.mp hm; omega)]
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p)))
      (fun s => c (r, s) = 0)
    simp only [Finset.card_univ, ZMod.card] at hpart
    change (Finset.univ.filter (fun s : ZMod p => c (r, s) = 0)).card +
      (Finset.univ.filter (fun s : ZMod p => c (r, s) ≠ 0)).card = p at hpart
    have hzeros : (Finset.univ.filter (fun s : ZMod p => c (r, s) = 0)).card ≤ j₀ := by
      have heq : Finset.univ.filter (fun s : ZMod p => c (r, s) = 0) =
          Finset.univ.filter (fun s : ZMod p => Py.eval s = 0) := by
        ext s
        simp [hPy_eval s]
      rw [heq]
      exact (card_filter_eval_eq_zero_le Py hPy_ne).trans hPy_deg
    omega
  let supp := (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun g => c g ≠ 0)
  have hsupp_card : p * (t + 1) ≤ supp.card := by
    let pairs := Rgood.sigma fun r =>
      (Finset.univ : Finset (ZMod p)).filter (fun s => c (r, s) ≠ 0)
    have hcard_pairs : pairs.card ≤ supp.card := by
      apply Finset.card_le_card_of_injOn (fun x => (x.1, x.2))
      · intro x hx
        have hx' := Finset.mem_sigma.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx'.2).2⟩
      · intro x _ y _ hxy
        cases x
        cases y
        simp only [Prod.mk.injEq] at hxy
        rcases hxy with ⟨rfl, rfl⟩
        rfl
    have hsum_le : Rgood.card * (p - j₀) ≤ pairs.card := by
      dsimp only [pairs]
      rw [Finset.card_sigma]
      calc Rgood.card * (p - j₀)
          = ∑ _r ∈ Rgood, (p - j₀) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ r ∈ Rgood, ((Finset.univ : Finset (ZMod p)).filter (fun s => c (r, s) ≠ 0)).card :=
            Finset.sum_le_sum hSgood_card
    have hprod_le : (p - (d - j₀)) * (p - j₀) ≤ Rgood.card * (p - j₀) :=
      Nat.mul_le_mul_right _ hRgood_card
    have halg : p * (t + 1) ≤ (p - (d - j₀)) * (p - j₀) := by
      have h3 : (p : ℤ) * ((t : ℤ) + 1) ≤ ((p : ℤ) - ((d : ℤ) - j₀)) * ((p : ℤ) - j₀) := by
        have hd_eq : (d : ℤ) = (p : ℤ) - 1 - t := by omega
        have hj0_nonneg : (0 : ℤ) ≤ j₀ := Nat.cast_nonneg _
        have hdj_nonneg : (0 : ℤ) ≤ (d : ℤ) - j₀ := by omega
        nlinarith [mul_nonneg hj0_nonneg hdj_nonneg]
      zify [show j₀ ≤ d by omega, show d - j₀ ≤ p by omega, show j₀ ≤ p by omega]
      exact h3
    exact halg.trans (hprod_le.trans (hsum_le.trans hcard_pairs))
  have hsub : supp ⊆ insert 0 (OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n.subseqSums a) := by
    intro g hg
    exact hcsupp g (Finset.mem_filter.mp hg).2
  have hle := Finset.card_le_card hsub
  have hins := Finset.card_insert_le (0 : ZMod p × ZMod p)
    (OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n.subseqSums a)
  omega

end InterpolationAndSZ

end OMA.OpGLimitingSubsequenceSumsH1

theorem OMA.solution : OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1.H1 :=
  OMA.OpGLimitingSubsequenceSumsH1.prime_bollobas_leader
