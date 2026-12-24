import OMAReductions.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2
import Mathlib

/-!
# Proof of `opg-what-is-the-largest-graph-of-positive-curvature.R2.H3.R2.H2`

We prove Ghidelli's Theorem 13.1: in any finite positively curved spherical map `(G, r)`
satisfying `IsPCC G`, every face has size at most `41` (`∀ d : G.Dart, faceSize r d ≤ 41`).

The argument is purely combinatorial on the dart permutation `r` and face successor
`p = faceSuccessor r`:
1. Any face `F₀` of size `k ≥ 42` has pairwise distinct boundary vertices `v_i`, and every
   `v_i` has degree `3` with adjacent face sizes in `{(3,3),(3,4),(3,5),(3,6),(4,4)}` or
   degree `4` with face type `(3,3,3,k)`.
2. Every outer dart `e_i = r d_i` leaving `v_i` lands outside `V₀ = range v`, proved directly
   by dart-cycle induction with no topological input.
3. If every `v_i` has type `(4,4,k)` (resp. `(3,3,3,k)`), then either the outer ring has
   uniform degree `3` (resp. `4`), yielding an explicit graph isomorphism to the `k`-prism
   (resp. `k`-antiprism) contradicting `IsPCC G`, or some outer vertex has a different degree,
   forcing curvature `≥ 1/30` at every outer vertex and hence `k ≤ 30` by Gauss-Bonnet.
4. Otherwise, every `i : ZMod k` charges `1/41` to a target vertex `tgt i`, refined by a
   local three-rule surplus transfer resolving the only two configurations whose base supply
   falls below `2/41`: (A) a `(3,5,k)` boundary vertex preceded by a `(3,3,3,k)` vertex, which
   draws `11/1230` from its paired `(3,5,k)` boundary neighbor and `8/1230` from its shared
   triangle apex; and (B) a degree-`4` outer vertex of type `(3,3,5,6)` hit by a `(3,3,3,k)`
   and `(3,6,k)` pair (the only possible `2`-hit case, as the two-`(3,6,k)` configuration is
   ruled out by a `5`-gon chord), which draws `10/1230` each from its two adjacent `5`-gon
   neighbors. Summing over all vertices gives `k / 41 ≤ 1`, contradicting `k ≥ 42`.
-/

namespace OMA.P_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2_H2

open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open scoped BigOperators

section BasicPerm

private lemma perm_iterate_period {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (x : α) :
    let m := (Finset.univ.filter (fun y => π.SameCycle x y)).card
    0 < m ∧
    π^[m] x = x ∧
    (∀ i j : ℕ, i < m → j < m → π^[i] x = π^[j] x → i = j) ∧
    (∀ y, π.SameCycle x y ↔ ∃ i < m, π^[i] x = y) := by
  intro m
  have hmem0 : x ∈ Finset.univ.filter (fun y => π.SameCycle x y) := by
    simp [Equiv.Perm.SameCycle.refl]
  have hm_pos : 0 < m := Finset.card_pos.mpr ⟨x, hmem0⟩
  have h_exists_pos : ∃ k : ℕ, 0 < k ∧ π^[k] x = x := by
    have hcard : Fintype.card α < Fintype.card (Fin (Fintype.card α + 1)) := by simp
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (Fintype.card α + 1) => π^[t.val] x) hcard
    wlog hlt : i.val < j.val generalizing i j
    · exact this j i hij.symm heq.symm (by omega)
    refine ⟨j.val - i.val, by omega, ?_⟩
    have h1 : π^[i.val] (π^[j.val - i.val] x) = π^[i.val] x := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le, heq]
    exact (π.iterate_eq_pow i.val ▸ (π ^ i.val).injective) h1
  let d := Nat.find h_exists_pos
  have hd_pos : 0 < d := (Nat.find_spec h_exists_pos).1
  have hd_eq : π^[d] x = x := (Nat.find_spec h_exists_pos).2
  have hd_min : ∀ k, 0 < k → k < d → π^[k] x ≠ x := fun k hk hlt => by
    intro heq; exact Nat.find_min h_exists_pos hlt ⟨hk, heq⟩
  have hinj : ∀ i j : ℕ, i < d → j < d → π^[i] x = π^[j] x → i = j := by
    intro i j hi hj heq
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j i hj hi heq.symm (Ne.symm hne) (by omega)
    have h1 : π^[i] (π^[j - i] x) = π^[i] x := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le, heq]
    have h2 : π^[j - i] x = x := (π.iterate_eq_pow i ▸ (π ^ i).injective) h1
    exact hd_min (j - i) (by omega) (by omega) h2
  have hmod : ∀ t : ℕ, π^[t] x = π^[t % d] x := by
    intro t
    have hq : ∀ q : ℕ, π^[d * q] x = x := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hd_eq]
    conv_lhs => rw [← Nat.div_add_mod t d, add_comm, Function.iterate_add_apply, hq]
  have hzpow : ∀ z : ℤ, ∃ i < d, (π ^ z) x = π^[i] x := by
    intro z
    refine ⟨(z % (d : ℤ)).toNat, ?_, ?_⟩
    · have h0 : 0 ≤ z % (d : ℤ) := Int.emod_nonneg z (by omega)
      have h1 : z % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos z (by omega)
      omega
    · have hd_zpow : (π ^ (d : ℤ)) x = x := by
        rw [zpow_natCast, Equiv.Perm.coe_pow]; exact hd_eq
      have hq : ∀ q : ℤ, (π ^ ((d : ℤ) * q)) x = x := by
        intro q
        induction q using Int.induction_on with
        | zero => simp
        | succ n ih =>
          have : (d : ℤ) * ((n : ℤ) + 1) = (d : ℤ) * n + d := by ring
          rw [this, zpow_add, Equiv.Perm.mul_apply, hd_zpow, ih]
        | pred n ih =>
          have : (d : ℤ) * (-(n : ℤ) - 1) + d = (d : ℤ) * (-(n : ℤ)) := by ring
          have hstep : (π ^ (d : ℤ)) ((π ^ ((d : ℤ) * (-(n : ℤ) - 1))) x) = x := by
            rw [← Equiv.Perm.mul_apply, ← zpow_add, add_comm, this, ih]
          exact (π ^ (d : ℤ)).injective (hstep.trans hd_zpow.symm)
      have h0 : 0 ≤ z % (d : ℤ) := Int.emod_nonneg z (by omega)
      have hdiv : z = (d : ℤ) * (z / d) + (z % d) := by rw [Int.emod_def]; ring
      have hcast : ((z % (d : ℤ)).toNat : ℤ) = z % (d : ℤ) := Int.toNat_of_nonneg h0
      have hcomm : (π ^ ((d : ℤ) * (z / d))) (π^[(z % (d : ℤ)).toNat] x) =
          π^[(z % (d : ℤ)).toNat] ((π ^ ((d : ℤ) * (z / d))) x) := by
        rw [← Equiv.Perm.coe_pow, ← zpow_natCast]
        rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add, add_comm]
      calc (π ^ z) x = (π ^ ((d : ℤ) * (z / d) + ((z % (d : ℤ)).toNat : ℤ))) x := by rw [hcast, ← hdiv]
        _ = (π ^ ((d : ℤ) * (z / d))) (π^[(z % (d : ℤ)).toNat] x) := by
            rw [zpow_add, Equiv.Perm.mul_apply, zpow_natCast, Equiv.Perm.coe_pow]
        _ = π^[(z % (d : ℤ)).toNat] ((π ^ ((d : ℤ) * (z / d))) x) := hcomm
        _ = π^[(z % (d : ℤ)).toNat] x := by rw [hq]
  have hiff : ∀ y, π.SameCycle x y ↔ ∃ i < d, π^[i] x = y := by
    intro y
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨i, hi, hzi⟩ := hzpow z
      exact ⟨i, hi, hzi.symm⟩
    · rintro ⟨i, _, rfl⟩
      exact ⟨(i : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩
  have hfilt : Finset.univ.filter (fun y => π.SameCycle x y) =
      (Finset.range d).image (fun i => π^[i] x) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    exact hiff y
  have hmd : m = d := by
    change (Finset.univ.filter (fun y => π.SameCycle x y)).card = d
    rw [hfilt, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj heq
    exact hinj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) heq
  rw [hmd]
  exact ⟨hd_pos, hd_eq, hinj, hiff⟩

private lemma perm_iterate_mod {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (x : α) (t : ℕ) :
    let m := (Finset.univ.filter (fun y => π.SameCycle x y)).card
    π^[t] x = π^[t % m] x := by
  intro m
  have ⟨hm_pos, hm_eq, _, _⟩ := perm_iterate_period π x
  have hq : ∀ q : ℕ, π^[m * q] x = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hm_eq]
  conv_lhs => rw [← Nat.div_add_mod t m, add_comm, Function.iterate_add_apply, hq]

private lemma perm_symm_eq_iterate {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (x : α) :
    let m := (Finset.univ.filter (fun y => π.SameCycle x y)).card
    π.symm x = π^[m - 1] x := by
  intro m
  have ⟨hm_pos, hm_eq, _, _⟩ := perm_iterate_period π x
  apply π.injective
  rw [Equiv.apply_symm_apply, ← Function.iterate_succ_apply' π (m - 1) x,
    show (m - 1).succ = m by omega, hm_eq]

end BasicPerm

section BasicMap

variable {n : ℕ} {G : SimpleGraph (Fin n)}

private lemma faceSuccessor_apply (r : Equiv.Perm G.Dart) (d : G.Dart) :
    faceSuccessor r d = r d.symm := rfl

private lemma r_fst (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
    (r d).fst = d.fst :=
  ((hr d (r d)).mp ⟨1, by simp⟩).symm

private lemma r_symm_fst (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
    (r.symm d).fst = d.fst :=
  ((hr d (r.symm d)).mp ⟨-1, by simp⟩).symm

private lemma faceSuccessor_fst (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
    (faceSuccessor r d).fst = d.snd := by
  rw [faceSuccessor_apply, r_fst r hr]
  rfl

private lemma faceSuccessor_symm_apply (r : Equiv.Perm G.Dart) (d : G.Dart) :
    (faceSuccessor r).symm d = (r.symm d).symm := rfl

private lemma faceSize_eq_card [Fintype G.Dart] (r : Equiv.Perm G.Dart) (d : G.Dart)
    [DecidablePred ((faceSuccessor r).SameCycle d)] :
    faceSize r d = (Finset.univ.filter (fun e => (faceSuccessor r).SameCycle d e)).card := by
  unfold faceSize
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma faceSize_of_sameCycle (r : Equiv.Perm G.Dart) {d e : G.Dart}
    (h : (faceSuccessor r).SameCycle d e) : faceSize r d = faceSize r e := by
  unfold faceSize
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun x =>
    ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩))

private lemma faceSize_faceSuccessor (r : Equiv.Perm G.Dart) (d : G.Dart) :
    faceSize r (faceSuccessor r d) = faceSize r d :=
  faceSize_of_sameCycle r (Equiv.Perm.SameCycle.symm ⟨1, by simp⟩)

private lemma faceSize_r_of_symm (r : Equiv.Perm G.Dart) (d : G.Dart) :
    faceSize r (r d) = faceSize r d.symm := by
  have h : faceSuccessor r d.symm = r d := by simp [faceSuccessor_apply]
  rw [← h, faceSize_faceSuccessor]

private lemma card_darts_fst [DecidableRel G.Adj] (v : Fin n) :
    (Finset.univ.filter (fun d : G.Dart => d.fst = v)).card = Nat.card (G.neighborSet v) := by
  classical
  rw [Nat.card_eq_fintype_card]
  have e : {d : G.Dart // d.fst = v} ≃ G.neighborSet v :=
    { toFun := fun d => ⟨d.1.snd, by rcases d with ⟨d, rfl⟩; exact d.adj⟩
      invFun := fun w => ⟨⟨(v, w.1), w.2⟩, rfl⟩
      left_inv := fun ⟨⟨⟨u, w⟩, h⟩, hu⟩ => by
        subst hu; rfl
      right_inv := fun ⟨w, hw⟩ => rfl }
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr e

private lemma r_cycle_card [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart)
    [DecidablePred (r.SameCycle d)] :
    (Finset.univ.filter (fun e => r.SameCycle d e)).card = Nat.card (G.neighborSet d.fst) := by
  rw [← card_darts_fst]
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hr, eq_comm]

private lemma sum_face_contributions [DecidableRel G.Adj] (r : Equiv.Perm G.Dart) :
    ∑ d, (faceSize r d : ℚ)⁻¹ = Nat.card (Quot (faceSuccessor r).SameCycle) := by
  classical
  let p := faceSuccessor r
  let Q := Quotient (Equiv.Perm.SameCycle.setoid p)
  let q : G.Dart → Q := Quotient.mk _
  let : Finite Q := Finite.of_surjective q Quotient.mk_surjective
  let : Fintype Q := Fintype.ofFinite _
  let fiber (a : Q) := Finset.univ.filter fun d => q d = a
  have size (d : G.Dart) : faceSize r d = (fiber (q d)).card := by
    unfold faceSize
    have eqv := Equiv.subtypeEquivRight (fun e : G.Dart =>
      show p.SameCycle d e ↔ q e = q d from
        ⟨fun h => (Quotient.sound h).symm, fun h => Quotient.exact h.symm⟩)
    rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [size]
  rw [← Finset.sum_fiberwise Finset.univ q]
  have one (a : Q) : ∑ d ∈ fiber a, ((fiber (q d)).card : ℚ)⁻¹ = 1 := by
    have hn : (fiber a).Nonempty := by
      obtain ⟨d, rfl⟩ := Quotient.mk_surjective a
      exact ⟨d, by simp [fiber, q]⟩
    calc
      _ = ∑ _d ∈ fiber a, ((fiber a).card : ℚ)⁻¹ := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [(Finset.mem_filter.mp hd).2]
      _ = 1 := by
        have hpos : (0 : ℚ) < (fiber a).card := by exact_mod_cast hn.card_pos
        simp [nsmul_eq_mul, ne_of_gt hpos]
  change ∑ a, (∑ d ∈ fiber a, ((fiber (q d)).card : ℚ)⁻¹) = (Nat.card Q : ℚ)
  simp [one, Nat.card_eq_fintype_card]

private lemma gaussBonnet (G : SimpleGraph (Fin n)) (r : Equiv.Perm G.Dart)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2) :
    ∑ v, curvature r v = 2 := by
  classical
  have hand : ∑ v, (Nat.card (G.neighborSet v) : ℚ) = 2 * (Nat.card G.edgeSet : ℚ) := by
    exact_mod_cast (by simpa only [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree,
      G.edgeFinset_card] using G.sum_degrees_eq_twice_card_edges :
      ∑ v, Nat.card (G.neighborSet v) = 2 * Nat.card G.edgeSet)
  have euler : (n : ℚ) + Nat.card (Quot (faceSuccessor r).SameCycle) =
      Nat.card G.edgeSet + (2 : ℚ) := by exact_mod_cast he
  simp only [curvature, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Finset.sum_fiberwise, sum_face_contributions, hand]
  linarith

private lemma inv_faceSize_le_third (r : Equiv.Perm G.Dart)
    (hf : ∀ d, 3 ≤ faceSize r d) (d : G.Dart) :
    (faceSize r d : ℚ)⁻¹ ≤ 1 / 3 := by
  have h3 : (3 : ℚ) ≤ faceSize r d := by exact_mod_cast hf d
  rw [one_div]
  exact inv_anti₀ (by norm_num) h3

private lemma curvature_le_of_subset [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hf : ∀ d, 3 ≤ faceSize r d) (v : Fin n) (S : Finset G.Dart)
    (hS : ∀ d ∈ S, d.fst = v) :
    curvature r v ≤
      1 - (Nat.card (G.neighborSet v) : ℚ) / 6 - (S.card : ℚ) / 3 +
      ∑ d ∈ S, (faceSize r d : ℚ)⁻¹ := by
  classical
  let D := Finset.univ.filter (fun d : G.Dart => d.fst = v)
  have hSD : S ⊆ D := fun d hd => Finset.mem_filter.mpr ⟨Finset.mem_univ d, hS d hd⟩
  have hDcard : D.card = Nat.card (G.neighborSet v) := card_darts_fst v
  have hsplit : ∑ d ∈ D, (faceSize r d : ℚ)⁻¹ =
      (∑ d ∈ S, (faceSize r d : ℚ)⁻¹) + ∑ d ∈ D \ S, (faceSize r d : ℚ)⁻¹ := by
    rw [add_comm, Finset.sum_sdiff hSD]
  have hrest : ∑ d ∈ D \ S, (faceSize r d : ℚ)⁻¹ ≤ ((D \ S).card : ℚ) / 3 := by
    calc ∑ d ∈ D \ S, (faceSize r d : ℚ)⁻¹
        ≤ ∑ _d ∈ D \ S, (1 / 3 : ℚ) := Finset.sum_le_sum (fun d _ => inv_faceSize_le_third r hf d)
      _ = ((D \ S).card : ℚ) / 3 := by simp [nsmul_eq_mul, div_eq_mul_inv]
  have hsdiff : ((D \ S).card : ℚ) = (Nat.card (G.neighborSet v) : ℚ) - (S.card : ℚ) := by
    have hc : (D \ S).card + S.card = D.card := Finset.card_sdiff_add_card_eq_card hSD
    have hq : ((D \ S).card : ℚ) + (S.card : ℚ) = (Nat.card (G.neighborSet v) : ℚ) := by
      exact_mod_cast (hc.trans hDcard)
    linarith
  have hcurv : curvature r v = 1 - (Nat.card (G.neighborSet v) : ℚ) / 2 +
      ∑ d ∈ D, (faceSize r d : ℚ)⁻¹ := by
    unfold curvature
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext x; simp [D]
  linarith

private lemma deg_le_five (r : Equiv.Perm G.Dart)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v) (v : Fin n) :
    Nat.card (G.neighborSet v) ≤ 5 := by
  classical
  have hle := curvature_le_of_subset r hf v ∅ (by simp)
  simp only [Finset.card_empty, Nat.cast_zero, zero_div, sub_zero, Finset.sum_empty, add_zero] at hle
  have hpos := hk v
  have hlt : (Nat.card (G.neighborSet v) : ℚ) < 6 := by linarith
  have : Nat.card (G.neighborSet v) < 6 := by exact_mod_cast hlt
  omega

private lemma darts_fst_eq_cycle_image [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
    let m := Nat.card (G.neighborSet d.fst)
    r^[m] d = d ∧
    (∀ i j : ℕ, i < m → j < m → r^[i] d = r^[j] d → i = j) ∧
    Finset.univ.filter (fun e : G.Dart => e.fst = d.fst) =
      (Finset.range m).image (fun i => r^[i] d) := by
  classical
  intro m
  have hm : (Finset.univ.filter (fun e => r.SameCycle d e)).card = m := r_cycle_card r hr d
  have ⟨_, hper, hinj, hiff⟩ := perm_iterate_period r d
  rw [hm] at hper hinj hiff
  refine ⟨hper, hinj, ?_⟩
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
  rw [← hiff e, hr d e, eq_comm]

private lemma curvature_eq_deg3 (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart)
    (hdeg : Nat.card (G.neighborSet d.fst) = 3) :
    r (r (r d)) = d ∧
    d ≠ r d ∧ d ≠ r (r d) ∧ r d ≠ r (r d) ∧
    curvature r d.fst = -1 / 2 + (faceSize r d : ℚ)⁻¹ +
      (faceSize r (r d) : ℚ)⁻¹ + (faceSize r (r (r d)) : ℚ)⁻¹ := by
  classical
  have ⟨hper, hinj, hfilt⟩ := darts_fst_eq_cycle_image r hr d
  rw [hdeg] at hper hinj hfilt
  have h01 : d ≠ r d := fun h => by have := hinj 0 1 (by omega) (by omega) h; omega
  have h02 : d ≠ r (r d) := fun h => by have := hinj 0 2 (by omega) (by omega) h; omega
  have h12 : r d ≠ r (r d) := fun h => by have := hinj 1 2 (by omega) (by omega) h; omega
  have hper' : r (r (r d)) = d := by simpa [Function.iterate_succ_apply'] using hper
  refine ⟨hper', h01, h02, h12, ?_⟩
  have hcurv : curvature r d.fst = 1 - (Nat.card (G.neighborSet d.fst) : ℚ) / 2 +
      ∑ e ∈ Finset.univ.filter (fun e : G.Dart => e.fst = d.fst), (faceSize r e : ℚ)⁻¹ := by
    unfold curvature; convert rfl using 2
  rw [hcurv, hfilt, hdeg]
  have hrange : (Finset.range 3).image (fun i => r^[i] d) = {d, r d, r (r d)} := by
    ext x; simp [Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      interval_cases i <;> simp [Function.iterate_succ_apply']
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
  rw [hrange, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · norm_num; ring
  · simp [h12]
  · simp [h01, h02]

private lemma curvature_eq_deg4 (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart)
    (hdeg : Nat.card (G.neighborSet d.fst) = 4) :
    r (r (r (r d))) = d ∧
    ([d, r d, r (r d), r (r (r d))]).Nodup ∧
    curvature r d.fst = -1 + (faceSize r d : ℚ)⁻¹ + (faceSize r (r d) : ℚ)⁻¹ +
      (faceSize r (r (r d)) : ℚ)⁻¹ + (faceSize r (r (r (r d))) : ℚ)⁻¹ := by
  classical
  have ⟨hper, hinj, hfilt⟩ := darts_fst_eq_cycle_image r hr d
  rw [hdeg] at hper hinj hfilt
  have hne : ∀ i j : ℕ, i < 4 → j < 4 → i ≠ j → r^[i] d ≠ r^[j] d :=
    fun i j hi hj hne heq => hne (hinj i j hi hj heq)
  have h01 : d ≠ r d := hne 0 1 (by omega) (by omega) (by omega)
  have h02 : d ≠ r (r d) := hne 0 2 (by omega) (by omega) (by omega)
  have h03 : d ≠ r (r (r d)) := hne 0 3 (by omega) (by omega) (by omega)
  have h12 : r d ≠ r (r d) := hne 1 2 (by omega) (by omega) (by omega)
  have h13 : r d ≠ r (r (r d)) := hne 1 3 (by omega) (by omega) (by omega)
  have h23 : r (r d) ≠ r (r (r d)) := hne 2 3 (by omega) (by omega) (by omega)
  have hper' : r (r (r (r d))) = d := by simpa [Function.iterate_succ_apply'] using hper
  refine ⟨hper', by simp [h01, h02, h03, h12, h13, h23], ?_⟩
  have hcurv : curvature r d.fst = 1 - (Nat.card (G.neighborSet d.fst) : ℚ) / 2 +
      ∑ e ∈ Finset.univ.filter (fun e : G.Dart => e.fst = d.fst), (faceSize r e : ℚ)⁻¹ := by
    unfold curvature; convert rfl using 2
  rw [hcurv, hfilt, hdeg]
  have hrange : (Finset.range 4).image (fun i => r^[i] d) = {d, r d, r (r d), r (r (r d))} := by
    ext x; simp [Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      interval_cases i <;> simp [Function.iterate_succ_apply']
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
      · exact ⟨3, by omega, rfl⟩
  rw [hrange, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · norm_num; ring
  · simp [h23]
  · simp [h12, h13]
  · simp [h01, h02, h03]

private lemma curvature_eq_deg5 (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart)
    (hdeg : Nat.card (G.neighborSet d.fst) = 5) :
    r (r (r (r (r d)))) = d ∧
    ([d, r d, r (r d), r (r (r d)), r (r (r (r d)))]).Nodup ∧
    curvature r d.fst = -3 / 2 + (faceSize r d : ℚ)⁻¹ + (faceSize r (r d) : ℚ)⁻¹ +
      (faceSize r (r (r d)) : ℚ)⁻¹ + (faceSize r (r (r (r d))) : ℚ)⁻¹ +
      (faceSize r (r (r (r (r d)))) : ℚ)⁻¹ := by
  classical
  have ⟨hper, hinj, hfilt⟩ := darts_fst_eq_cycle_image r hr d
  rw [hdeg] at hper hinj hfilt
  have hne : ∀ i j : ℕ, i < 5 → j < 5 → i ≠ j → r^[i] d ≠ r^[j] d :=
    fun i j hi hj hne heq => hne (hinj i j hi hj heq)
  have h01 : d ≠ r d := hne 0 1 (by omega) (by omega) (by omega)
  have h02 : d ≠ r (r d) := hne 0 2 (by omega) (by omega) (by omega)
  have h03 : d ≠ r (r (r d)) := hne 0 3 (by omega) (by omega) (by omega)
  have h04 : d ≠ r (r (r (r d))) := hne 0 4 (by omega) (by omega) (by omega)
  have h12 : r d ≠ r (r d) := hne 1 2 (by omega) (by omega) (by omega)
  have h13 : r d ≠ r (r (r d)) := hne 1 3 (by omega) (by omega) (by omega)
  have h14 : r d ≠ r (r (r (r d))) := hne 1 4 (by omega) (by omega) (by omega)
  have h23 : r (r d) ≠ r (r (r d)) := hne 2 3 (by omega) (by omega) (by omega)
  have h24 : r (r d) ≠ r (r (r (r d))) := hne 2 4 (by omega) (by omega) (by omega)
  have h34 : r (r (r d)) ≠ r (r (r (r d))) := hne 3 4 (by omega) (by omega) (by omega)
  have hper' : r (r (r (r (r d)))) = d := by simpa [Function.iterate_succ_apply'] using hper
  refine ⟨hper', by simp [h01, h02, h03, h04, h12, h13, h14, h23, h24, h34], ?_⟩
  have hcurv : curvature r d.fst = 1 - (Nat.card (G.neighborSet d.fst) : ℚ) / 2 +
      ∑ e ∈ Finset.univ.filter (fun e : G.Dart => e.fst = d.fst), (faceSize r e : ℚ)⁻¹ := by
    unfold curvature; convert rfl using 2
  rw [hcurv, hfilt, hdeg]
  have hrange : (Finset.range 5).image (fun i => r^[i] d) =
      {d, r d, r (r d), r (r (r d)), r (r (r (r d)))} := by
    ext x; simp [Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      interval_cases i <;> simp [Function.iterate_succ_apply']
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
      · exact ⟨3, by omega, rfl⟩
      · exact ⟨4, by omega, rfl⟩
  rw [hrange, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_singleton]
  · norm_num; ring
  · simp [h34]
  · simp [h23, h24]
  · simp [h12, h13, h14]
  · simp [h01, h02, h03, h04]

private lemma no_deg5_with_two_fours (r : Equiv.Perm G.Dart)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v) (v : Fin n)
    (d1 d2 : G.Dart) (h1 : d1.fst = v) (h2 : d2.fst = v) (hne : d1 ≠ d2)
    (hs1 : faceSize r d1 = 4) (hs2 : faceSize r d2 = 4) :
    Nat.card (G.neighborSet v) ≤ 4 := by
  classical
  have hle := curvature_le_of_subset r hf v {d1, d2} (by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption)
  rw [Finset.card_pair hne, Finset.sum_pair hne, hs1, hs2] at hle
  have hpos := hk v
  have hlt : (Nat.card (G.neighborSet v) : ℚ) < 5 := by linarith
  have : Nat.card (G.neighborSet v) < 5 := by exact_mod_cast hlt
  omega

private lemma no_four_fours (r : Equiv.Perm G.Dart)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v) (v : Fin n)
    (S : Finset G.Dart) (hcard : S.card = 4) (hfst : ∀ d ∈ S, d.fst = v)
    (hsize : ∀ d ∈ S, faceSize r d = 4) : False := by
  classical
  have hle := curvature_le_of_subset r hf v S hfst
  have hsum : ∑ d ∈ S, (faceSize r d : ℚ)⁻¹ = 1 := by
    calc ∑ d ∈ S, (faceSize r d : ℚ)⁻¹
        = ∑ _d ∈ S, (4 : ℚ)⁻¹ := Finset.sum_congr rfl (fun d hd => by rw [hsize d hd]; norm_num)
      _ = 1 := by rw [Finset.sum_const, hcard]; norm_num
  have hdeg : 4 ≤ Nat.card (G.neighborSet v) := by
    rw [← card_darts_fst, ← hcard]
    exact Finset.card_le_card (fun d hd => Finset.mem_filter.mpr ⟨Finset.mem_univ d, hfst d hd⟩)
  have hdegq : (4 : ℚ) ≤ Nat.card (G.neighborSet v) := by exact_mod_cast hdeg
  rw [hcard, hsum] at hle
  have hpos := hk v
  linarith

private lemma no_deg5_with_six (r : Equiv.Perm G.Dart)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v) (v : Fin n)
    (d : G.Dart) (h1 : d.fst = v) (hs : faceSize r d = 6) :
    Nat.card (G.neighborSet v) ≤ 4 := by
  classical
  have hle := curvature_le_of_subset r hf v {d} (by simp [h1])
  rw [Finset.card_singleton, Finset.sum_singleton, hs] at hle
  have hpos := hk v
  have hlt : (Nat.card (G.neighborSet v) : ℚ) < 5 := by linarith
  have : Nat.card (G.neighborSet v) < 5 := by exact_mod_cast hlt
  omega

private lemma no_two_fours_and_six (r : Equiv.Perm G.Dart)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v) (v : Fin n)
    (d1 d2 d3 : G.Dart) (h1 : d1.fst = v) (h2 : d2.fst = v) (h3 : d3.fst = v)
    (h12 : d1 ≠ d2) (h13 : d1 ≠ d3) (h23 : d2 ≠ d3)
    (hs1 : faceSize r d1 = 4) (hs2 : faceSize r d2 = 4) (hs3 : faceSize r d3 = 6) :
    Nat.card (G.neighborSet v) ≤ 3 := by
  classical
  let S : Finset G.Dart := {d1, d2, d3}
  have hcard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
    simp [h12, h13]
  have hle := curvature_le_of_subset r hf v S (by
    intro x hx; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption)
  have hsum : ∑ d ∈ S, (faceSize r d : ℚ)⁻¹ = 2 / 3 := by
    simp only [S]
    rw [Finset.sum_insert, Finset.sum_pair h23, hs1, hs2, hs3]
    · norm_num
    · simp [h12, h13]
  rw [hcard, hsum] at hle
  have hpos := hk v
  have hlt : (Nat.card (G.neighborSet v) : ℚ) < 4 := by linarith
  have : Nat.card (G.neighborSet v) < 4 := by exact_mod_cast hlt
  omega

private lemma face_eq_of_unique_large {r : Equiv.Perm G.Dart} {k : ℕ} {d1 d2 : G.Dart}
    (hcyc : (faceSuccessor r).SameCycle d1 d2)
    (hsz1 : faceSize r d1 = 3)
    (hl2 : k ≤ faceSize r d2.symm)
    (hsmall1 : faceSize r (faceSuccessor r d1).symm < k)
    (hsmall2 : faceSize r (faceSuccessor r (faceSuccessor r d1)).symm < k) :
    d1 = d2 := by
  classical
  have hcard : (Finset.univ.filter (fun e => (faceSuccessor r).SameCycle d1 e)).card = 3 := by
    rw [← faceSize_eq_card]; exact hsz1
  have ⟨_, _, _, hiff⟩ := perm_iterate_period (faceSuccessor r) d1
  rw [hcard] at hiff
  obtain ⟨i, hi, rfl⟩ := (hiff d2).mp hcyc
  interval_cases i
  · rfl
  · exfalso; simp only [Function.iterate_one] at hl2; omega
  · exfalso; simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at hl2; omega

private lemma dart_ext {x y : G.Dart} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  rcases x with ⟨⟨x1, x2⟩, hx⟩
  rcases y with ⟨⟨y1, y2⟩, hy⟩
  dsimp at h1 h2
  subst h1; subst h2; rfl

private lemma face_iter_eq_self (r : Equiv.Perm G.Dart) (x : G.Dart) :
    (faceSuccessor r)^[faceSize r x] x = x := by
  classical
  have ⟨_, hper, _, _⟩ := perm_iterate_period (faceSuccessor r) x
  rw [← faceSize_eq_card] at hper
  exact hper

private lemma face_period_three (r : Equiv.Perm G.Dart) {x : G.Dart} (h : faceSize r x = 3) :
    faceSuccessor r (faceSuccessor r (faceSuccessor r x)) = x ∧
    faceSuccessor r (faceSuccessor r x) = (r.symm x).symm := by
  have hper := face_iter_eq_self r x
  rw [h] at hper
  have h3 : faceSuccessor r (faceSuccessor r (faceSuccessor r x)) = x := by
    simpa [Function.iterate_succ_apply'] using hper
  refine ⟨h3, ?_⟩
  apply (faceSuccessor r).injective
  rw [h3, faceSuccessor_apply, SimpleGraph.Dart.symm_symm, Equiv.apply_symm_apply]

private lemma face_period_four (r : Equiv.Perm G.Dart) {x : G.Dart} (h : faceSize r x = 4) :
    faceSuccessor r (faceSuccessor r (faceSuccessor r (faceSuccessor r x))) = x ∧
    faceSuccessor r (faceSuccessor r (faceSuccessor r x)) = (r.symm x).symm := by
  have hper := face_iter_eq_self r x
  rw [h] at hper
  have h4 : faceSuccessor r (faceSuccessor r (faceSuccessor r (faceSuccessor r x))) = x := by
    simpa [Function.iterate_succ_apply'] using hper
  refine ⟨h4, ?_⟩
  apply (faceSuccessor r).injective
  rw [h4, faceSuccessor_apply, SimpleGraph.Dart.symm_symm, Equiv.apply_symm_apply]

private lemma face_period_five (r : Equiv.Perm G.Dart) {x : G.Dart} (h : faceSize r x = 5) :
    faceSuccessor r (faceSuccessor r (faceSuccessor r (faceSuccessor r (faceSuccessor r x)))) = x := by
  have hper := face_iter_eq_self r x
  rw [h] at hper
  simpa [Function.iterate_succ_apply'] using hper

private lemma face_period_six (r : Equiv.Perm G.Dart) {x : G.Dart} (h : faceSize r x = 6) :
    faceSuccessor r (faceSuccessor r (faceSuccessor r (faceSuccessor r (faceSuccessor r (faceSuccessor r x))))) = x := by
  have hper := face_iter_eq_self r x
  rw [h] at hper
  simpa [Function.iterate_succ_apply'] using hper

end BasicMap

section GiantFace

variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Equiv.Perm G.Dart} {a : G.Dart} {k : ℕ}

private def dartF (r : Equiv.Perm G.Dart) (a : G.Dart) (k : ℕ) (i : ZMod k) : G.Dart :=
  (faceSuccessor r)^[i.val] a

private def vertF (r : Equiv.Perm G.Dart) (a : G.Dart) (k : ℕ) (i : ZMod k) : Fin n :=
  (dartF r a k i).fst

private noncomputable def sideSize (r : Equiv.Perm G.Dart) (a : G.Dart) (k : ℕ) (i : ZMod k) : ℕ :=
  faceSize r (dartF r a k i).symm

private def outDart (r : Equiv.Perm G.Dart) (a : G.Dart) (k : ℕ) (i : ZMod k) : G.Dart :=
  r (dartF r a k i)

private def midDart (r : Equiv.Perm G.Dart) (a : G.Dart) (k : ℕ) (i : ZMod k) : G.Dart :=
  r (r (dartF r a k i))

private lemma dartF_succ (hka : faceSize r a = k) (hk0 : 0 < k) (i : ZMod k) :
    faceSuccessor r (dartF r a k i) = dartF r a k (i + 1) := by
  classical
  have : NeZero k := ⟨by omega⟩
  have hcard : (Finset.univ.filter (fun e => (faceSuccessor r).SameCycle a e)).card = k := by
    rw [← faceSize_eq_card]; exact hka
  unfold dartF
  rw [← Function.iterate_succ_apply' (faceSuccessor r) i.val a]
  have hmod := perm_iterate_mod (faceSuccessor r) a (i.val + 1)
  rw [hcard] at hmod
  rw [hmod]
  congr 1
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]

private lemma dartF_pred (hka : faceSize r a = k) (hk0 : 0 < k) (i : ZMod k) :
    (faceSuccessor r).symm (dartF r a k i) = dartF r a k (i - 1) := by
  apply (faceSuccessor r).injective
  rw [Equiv.apply_symm_apply, dartF_succ hka hk0 (i - 1), sub_add_cancel]

private lemma dartF_inj (hka : faceSize r a = k) (hk0 : 0 < k) :
    Function.Injective (dartF r a k) := by
  classical
  have : NeZero k := ⟨by omega⟩
  have hcard : (Finset.univ.filter (fun e => (faceSuccessor r).SameCycle a e)).card = k := by
    rw [← faceSize_eq_card]; exact hka
  have ⟨_, _, hinj, _⟩ := perm_iterate_period (faceSuccessor r) a
  rw [hcard] at hinj
  intro i j hij
  have hv : i.val = j.val := hinj i.val j.val i.val_lt j.val_lt hij
  exact ZMod.val_injective k hv

private lemma dartF_sameCycle (i : ZMod k) :
    (faceSuccessor r).SameCycle a (dartF r a k i) := by
  refine ⟨(i.val : ℤ), ?_⟩
  rw [zpow_natCast, Equiv.Perm.coe_pow]
  rfl

private lemma faceSize_dartF (hka : faceSize r a = k) (i : ZMod k) :
    faceSize r (dartF r a k i) = k := by
  rw [← faceSize_of_sameCycle r (dartF_sameCycle i), hka]

private lemma dartF_snd (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hka : faceSize r a = k) (hk0 : 0 < k) (i : ZMod k) :
    (dartF r a k i).snd = vertF r a k (i + 1) := by
  rw [vertF, ← dartF_succ hka hk0 i, faceSuccessor_fst r hr]

private lemma r_dartF_pred_symm (hka : faceSize r a = k) (hk0 : 0 < k) (i : ZMod k) :
    r (dartF r a k (i - 1)).symm = dartF r a k i := by
  have h := dartF_succ hka hk0 (i - 1)
  rw [sub_add_cancel, faceSuccessor_apply] at h
  exact h

private lemma vertF_inj (_hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) :
    Function.Injective (vertF r a k) := by
  classical
  intro i j hij
  by_contra hne
  have hdne : dartF r a k i ≠ dartF r a k j := fun h => hne (dartF_inj hka (by omega) h)
  have hle := curvature_le_of_subset r hf (vertF r a k i) {dartF r a k i, dartF r a k j} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rfl
    · exact hij.symm)
  rw [Finset.card_pair hdne, Finset.sum_pair hdne, faceSize_dartF hka i, faceSize_dartF hka j] at hle
  have hdeg : (3 : ℚ) ≤ Nat.card (G.neighborSet (vertF r a k i)) := by
    exact_mod_cast hmin (vertF r a k i)
  have hkq : (42 : ℚ) ≤ k := by exact_mod_cast hk42
  have hinv : (k : ℚ)⁻¹ ≤ 1 / 42 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hkq
  have hpos := hk (vertF r a k i)
  linarith

private lemma faceSize_outDart (_hka : faceSize r a = k) (i : ZMod k) :
    faceSize r (outDart r a k i) = sideSize r a k i := by
  exact faceSize_r_of_symm r (dartF r a k i)

private lemma outDart_fst (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (i : ZMod k) :
    (outDart r a k i).fst = vertF r a k i :=
  r_fst r hr (dartF r a k i)

private lemma midDart_fst (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (i : ZMod k) :
    (midDart r a k i).fst = vertF r a k i := by
  rw [midDart, r_fst r hr, r_fst r hr]; rfl

private lemma deg_vertF_le_four (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) (i : ZMod k) :
    Nat.card (G.neighborSet (vertF r a k i)) ≤ 4 := by
  classical
  have hle := curvature_le_of_subset r hf (vertF r a k i) {dartF r a k i} (by simp [vertF])
  rw [Finset.card_singleton, Finset.sum_singleton, faceSize_dartF hka i] at hle
  have hkq : (42 : ℚ) ≤ k := by exact_mod_cast hk42
  have hinv : (k : ℚ)⁻¹ ≤ 1 / 42 := by rw [one_div]; exact inv_anti₀ (by norm_num) hkq
  have hpos := hk (vertF r a k i)
  have hlt : (Nat.card (G.neighborSet (vertF r a k i)) : ℚ) < 5 := by linarith
  have : Nat.card (G.neighborSet (vertF r a k i)) < 5 := by exact_mod_cast hlt
  omega

private lemma deg_vertF_three_or_four (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) (i : ZMod k) :
    Nat.card (G.neighborSet (vertF r a k i)) = 3 ∨
    Nat.card (G.neighborSet (vertF r a k i)) = 4 := by
  have h1 := hmin (vertF r a k i)
  have h2 := deg_vertF_le_four hf hk hka hk42 i
  omega

private lemma vertF_deg4_spec (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) (i : ZMod k)
    (hdeg : Nat.card (G.neighborSet (vertF r a k i)) = 4) :
    r (midDart r a k i) = (dartF r a k (i - 1)).symm ∧
    sideSize r a k (i - 1) = 3 ∧
    sideSize r a k i = 3 ∧
    faceSize r (midDart r a k i) = 3 ∧
    curvature r (vertF r a k i) = (k : ℚ)⁻¹ := by
  have h1 : (dartF r a k (i - 1)).symm.fst = vertF r a k i := by
    rw [← r_fst r hr, r_dartF_pred_symm hka (by omega) i]; rfl
  have hdeg' : Nat.card (G.neighborSet (dartF r a k (i - 1)).symm.fst) = 4 := by
    rw [h1]; exact hdeg
  obtain ⟨hper, _, hcurv⟩ := curvature_eq_deg4 r hr (dartF r a k (i - 1)).symm hdeg'
  rw [r_dartF_pred_symm hka (by omega) i] at hper hcurv
  rw [h1, faceSize_dartF hka i] at hcurv
  have hrmid : r (midDart r a k i) = (dartF r a k (i - 1)).symm := hper
  have hf1 : 3 ≤ sideSize r a k (i - 1) := hf _
  have hf2 : 3 ≤ sideSize r a k i := hf _
  have hf3 : 3 ≤ faceSize r (midDart r a k i) := hf _
  have hkq : (42 : ℚ) ≤ k := by exact_mod_cast hk42
  have hinvk : (k : ℚ)⁻¹ ≤ 1 / 42 := by rw [one_div]; exact inv_anti₀ (by norm_num) hkq
  have hpos := hk (vertF r a k i)
  change curvature r (vertF r a k i) = -1 + (sideSize r a k (i - 1) : ℚ)⁻¹ + (k : ℚ)⁻¹ +
    (faceSize r (outDart r a k i) : ℚ)⁻¹ + (faceSize r (midDart r a k i) : ℚ)⁻¹ at hcurv
  rw [faceSize_outDart hka i] at hcurv
  have hinv1 : (sideSize r a k (i - 1) : ℚ)⁻¹ ≤ 1 / 3 := inv_faceSize_le_third r hf _
  have hinv2 : (sideSize r a k i : ℚ)⁻¹ ≤ 1 / 3 := inv_faceSize_le_third r hf _
  have hinv3 : (faceSize r (midDart r a k i) : ℚ)⁻¹ ≤ 1 / 3 := inv_faceSize_le_third r hf _
  have hs1 : sideSize r a k (i - 1) = 3 := by
    by_contra hne
    have h4 : (4 : ℚ) ≤ sideSize r a k (i - 1) := by exact_mod_cast (show 4 ≤ sideSize r a k (i - 1) by omega)
    have : (sideSize r a k (i - 1) : ℚ)⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) h4
    linarith
  have hs2 : sideSize r a k i = 3 := by
    by_contra hne
    have h4 : (4 : ℚ) ≤ sideSize r a k i := by exact_mod_cast (show 4 ≤ sideSize r a k i by omega)
    have : (sideSize r a k i : ℚ)⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) h4
    linarith
  have hs3 : faceSize r (midDart r a k i) = 3 := by
    by_contra hne
    have h4 : (4 : ℚ) ≤ faceSize r (midDart r a k i) := by exact_mod_cast (show 4 ≤ faceSize r (midDart r a k i) by omega)
    have : (faceSize r (midDart r a k i) : ℚ)⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) h4
    linarith
  refine ⟨hrmid, hs1, hs2, hs3, ?_⟩
  rw [hcurv, hs1, hs2, hs3]
  ring

private lemma vertF_deg3_spec (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) (i : ZMod k)
    (hdeg : Nat.card (G.neighborSet (vertF r a k i)) = 3) :
    r (outDart r a k i) = (dartF r a k (i - 1)).symm ∧
    curvature r (vertF r a k i) = -1 / 2 + (k : ℚ)⁻¹ +
      (sideSize r a k (i - 1) : ℚ)⁻¹ + (sideSize r a k i : ℚ)⁻¹ ∧
    ((sideSize r a k (i - 1) = 3 ∧ sideSize r a k i ≤ 6) ∨
     (sideSize r a k i = 3 ∧ sideSize r a k (i - 1) ≤ 6) ∨
     (sideSize r a k (i - 1) = 4 ∧ sideSize r a k i = 4)) := by
  have h1 : (dartF r a k (i - 1)).symm.fst = vertF r a k i := by
    rw [← r_fst r hr, r_dartF_pred_symm hka (by omega) i]; rfl
  have hdeg' : Nat.card (G.neighborSet (dartF r a k (i - 1)).symm.fst) = 3 := by
    rw [h1]; exact hdeg
  obtain ⟨hper, _, _, _, hcurv⟩ := curvature_eq_deg3 r hr (dartF r a k (i - 1)).symm hdeg'
  rw [r_dartF_pred_symm hka (by omega) i] at hper hcurv
  rw [h1, faceSize_dartF hka i] at hcurv
  have hrout : r (outDart r a k i) = (dartF r a k (i - 1)).symm := hper
  change curvature r (vertF r a k i) = -1 / 2 + (sideSize r a k (i - 1) : ℚ)⁻¹ + (k : ℚ)⁻¹ +
    (faceSize r (outDart r a k i) : ℚ)⁻¹ at hcurv
  rw [faceSize_outDart hka i] at hcurv
  have hcurv' : curvature r (vertF r a k i) = -1 / 2 + (k : ℚ)⁻¹ +
      (sideSize r a k (i - 1) : ℚ)⁻¹ + (sideSize r a k i : ℚ)⁻¹ := by linarith
  refine ⟨hrout, hcurv', ?_⟩
  set s1 := sideSize r a k (i - 1)
  set s2 := sideSize r a k i
  have hs1 : 3 ≤ s1 := hf _
  have hs2 : 3 ≤ s2 := hf _
  have hkq : (42 : ℚ) ≤ k := by exact_mod_cast hk42
  have hinvk : (k : ℚ)⁻¹ ≤ 1 / 42 := by rw [one_div]; exact inv_anti₀ (by norm_num) hkq
  have hpos := hk (vertF r a k i)
  by_cases h13 : s1 = 3
  · left
    refine ⟨h13, ?_⟩
    by_contra hgt
    have h7 : (7 : ℚ) ≤ s2 := by exact_mod_cast (show 7 ≤ s2 by omega)
    have hinv2 : (s2 : ℚ)⁻¹ ≤ 1 / 7 := by rw [one_div]; exact inv_anti₀ (by norm_num) h7
    rw [h13] at hcurv'
    norm_num at hcurv'
    linarith
  · by_cases h23 : s2 = 3
    · right; left
      refine ⟨h23, ?_⟩
      by_contra hgt
      have h7 : (7 : ℚ) ≤ s1 := by exact_mod_cast (show 7 ≤ s1 by omega)
      have hinv1 : (s1 : ℚ)⁻¹ ≤ 1 / 7 := by rw [one_div]; exact inv_anti₀ (by norm_num) h7
      rw [h23] at hcurv'
      norm_num at hcurv'
      linarith
    · right; right
      have hs1_4 : 4 ≤ s1 := by omega
      have hs2_4 : 4 ≤ s2 := by omega
      have h14 : s1 = 4 := by
        by_contra hne
        have h5 : (5 : ℚ) ≤ s1 := by exact_mod_cast (show 5 ≤ s1 by omega)
        have h4 : (4 : ℚ) ≤ s2 := by exact_mod_cast hs2_4
        have hi1 : (s1 : ℚ)⁻¹ ≤ 1 / 5 := by rw [one_div]; exact inv_anti₀ (by norm_num) h5
        have hi2 : (s2 : ℚ)⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) h4
        linarith
      have h24 : s2 = 4 := by
        by_contra hne
        have h5 : (5 : ℚ) ≤ s2 := by exact_mod_cast (show 5 ≤ s2 by omega)
        have h4 : (4 : ℚ) ≤ s1 := by exact_mod_cast hs1_4
        have hi1 : (s1 : ℚ)⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) h4
        have hi2 : (s2 : ℚ)⁻¹ ≤ 1 / 5 := by rw [one_div]; exact inv_anti₀ (by norm_num) h5
        linarith
      exact ⟨h14, h24⟩

private lemma sideSize_le_six (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) (i : ZMod k) :
    sideSize r a k i ≤ 6 := by
  rcases deg_vertF_three_or_four hmin hf hk hka hk42 i with h3 | h4
  · obtain ⟨_, _, hcases⟩ := vertF_deg3_spec hr hf hk hka hk42 i h3
    rcases hcases with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> omega
  · obtain ⟨_, _, h, _, _⟩ := vertF_deg4_spec hr hf hk hka hk42 i h4
    omega

private lemma outer_dart_size_le_six (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) (i : ZMod k)
    (x : G.Dart) (hx : x.fst = vertF r a k i) (hne : x ≠ dartF r a k i) :
    faceSize r x ≤ 6 := by
  classical
  have h1 : (dartF r a k (i - 1)).symm.fst = vertF r a k i := by
    rw [← r_fst r hr, r_dartF_pred_symm hka (by omega) i]; rfl
  have ⟨_, _, hfilt⟩ := darts_fst_eq_cycle_image r hr (dartF r a k (i - 1)).symm
  have hxmem : x ∈ Finset.univ.filter (fun e : G.Dart => e.fst = (dartF r a k (i - 1)).symm.fst) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx.trans h1.symm⟩
  rw [hfilt] at hxmem
  simp only [Finset.mem_image, Finset.mem_range] at hxmem
  obtain ⟨t, ht, rfl⟩ := hxmem
  rw [h1] at ht
  rcases deg_vertF_three_or_four hmin hf hk hka hk42 i with h3 | h4
  · rw [h3] at ht
    interval_cases t
    · exact sideSize_le_six hr hmin hf hk hka hk42 (i - 1)
    · exfalso
      simp only [Function.iterate_one, r_dartF_pred_symm hka (by omega) i] at hne
      exact hne rfl
    · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
        r_dartF_pred_symm hka (by omega) i]
      rw [← outDart, faceSize_outDart hka i]
      exact sideSize_le_six hr hmin hf hk hka hk42 i
  · rw [h4] at ht
    obtain ⟨_, hs1, hs2, hsm, _⟩ := vertF_deg4_spec hr hf hk hka hk42 i h4
    interval_cases t
    · change sideSize r a k (i - 1) ≤ 6; omega
    · exfalso
      simp only [Function.iterate_one, r_dartF_pred_symm hka (by omega) i] at hne
      exact hne rfl
    · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
        r_dartF_pred_symm hka (by omega) i]
      rw [← outDart, faceSize_outDart hka i]; omega
    · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
        r_dartF_pred_symm hka (by omega) i]
      change faceSize r (midDart r a k i) ≤ 6; omega

private lemma faceSize_outDart_symm (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) (i : ZMod k) :
    faceSize r (outDart r a k i).symm = sideSize r a k (i - 1) := by
  rcases deg_vertF_three_or_four hmin hf hk hka hk42 i with h3 | h4
  · obtain ⟨hrout, _, _⟩ := vertF_deg3_spec hr hf hk hka hk42 i h3
    rw [← faceSize_r_of_symm, hrout]; rfl
  · obtain ⟨_, hs1, _, hsm, _⟩ := vertF_deg4_spec hr hf hk hka hk42 i h4
    rw [← faceSize_r_of_symm]
    change faceSize r (midDart r a k i) = sideSize r a k (i - 1)
    rw [hsm, hs1]

private lemma r_inv_dartF_pred_symm (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (_hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) (i : ZMod k) :
    (Nat.card (G.neighborSet (vertF r a k i)) = 3 →
      r.symm (dartF r a k (i - 1)).symm = outDart r a k i) ∧
    (Nat.card (G.neighborSet (vertF r a k i)) = 4 →
      r.symm (dartF r a k (i - 1)).symm = midDart r a k i) := by
  constructor
  · intro h3
    obtain ⟨hrout, _, _⟩ := vertF_deg3_spec hr hf hk hka hk42 i h3
    exact (Equiv.symm_apply_eq r).mpr hrout.symm
  · intro h4
    obtain ⟨hrmid, _, _, _, _⟩ := vertF_deg4_spec hr hf hk hka hk42 i h4
    exact (Equiv.symm_apply_eq r).mpr hrmid.symm

private lemma deg_eq_three_of_side_ge_four (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) (i : ZMod k)
    (h : 4 ≤ sideSize r a k i ∨ 4 ≤ sideSize r a k (i - 1)) :
    Nat.card (G.neighborSet (vertF r a k i)) = 3 := by
  rcases deg_vertF_three_or_four hmin hf hk hka hk42 i with h3 | h4
  · exact h3
  · exfalso
    obtain ⟨_, hs1, hs2, _, _⟩ := vertF_deg4_spec hr hf hk hka hk42 i h4
    omega

private lemma side_face_unique_dart (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) (i j : ZMod k)
    (hsi : sideSize r a k i = 3)
    (hcyc : (faceSuccessor r).SameCycle (dartF r a k i).symm (dartF r a k j).symm) :
    i = j := by
  have hk0 : 0 < k := by omega
  have hp1 : faceSuccessor r (dartF r a k i).symm = outDart r a k i := by
    simp [faceSuccessor_apply, outDart]
  have hp2 : faceSuccessor r (faceSuccessor r (dartF r a k i).symm) =
      (r.symm (dartF r a k i).symm).symm := (face_period_three r hsi).2
  have hsm1 : faceSize r (faceSuccessor r (dartF r a k i).symm).symm < k := by
    rw [hp1, faceSize_outDart_symm hr hmin hf hk hka hk42 i]
    have := sideSize_le_six hr hmin hf hk hka hk42 (i - 1)
    omega
  have hsm2 : faceSize r (faceSuccessor r (faceSuccessor r (dartF r a k i).symm)).symm < k := by
    rw [hp2, SimpleGraph.Dart.symm_symm]
    have h1 : (dartF r a k i).symm = (dartF r a k ((i + 1) - 1)).symm := by rw [add_sub_cancel_right]
    rw [h1]
    rcases deg_vertF_three_or_four hmin hf hk hka hk42 (i + 1) with h3 | h4
    · rw [(r_inv_dartF_pred_symm hr hmin hf hk hka hk42 (i + 1)).1 h3, faceSize_outDart hka (i + 1)]
      have := sideSize_le_six hr hmin hf hk hka hk42 (i + 1)
      omega
    · rw [(r_inv_dartF_pred_symm hr hmin hf hk hka hk42 (i + 1)).2 h4]
      obtain ⟨_, _, _, hsm, _⟩ := vertF_deg4_spec hr hf hk hka hk42 (i + 1) h4
      omega
  have hl2 : k ≤ faceSize r (dartF r a k j).symm.symm := by
    rw [SimpleGraph.Dart.symm_symm, faceSize_dartF hka j]
  have heq := face_eq_of_unique_large hcyc hsi hl2 hsm1 hsm2
  have heq' : dartF r a k i = dartF r a k j := by
    have := congrArg SimpleGraph.Dart.symm heq
    simpa using this
  exact dartF_inj hka hk0 heq'

private lemma r_out_ne_dartF (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hka : faceSize r a = k) (hk0 : 0 < k) (i : ZMod k) :
    outDart r a k i ≠ dartF r a k i ∧
    outDart r a k i ≠ (dartF r a k (i - 1)).symm := by
  classical
  have h1 : (dartF r a k (i - 1)).symm.fst = vertF r a k i := by
    rw [← r_fst r hr, r_dartF_pred_symm hka hk0 i]; rfl
  have ⟨_, hinj, _⟩ := darts_fst_eq_cycle_image r hr (dartF r a k (i - 1)).symm
  rw [h1] at hinj
  have hm : 3 ≤ Nat.card (G.neighborSet (vertF r a k i)) := hmin _
  constructor
  · intro heq
    have h2 : r^[2] (dartF r a k (i - 1)).symm = r^[1] (dartF r a k (i - 1)).symm := by
      simp only [Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq, r_dartF_pred_symm hka hk0 i]
      exact heq
    have := hinj 2 1 (by omega) (by omega) h2
    omega
  · intro heq
    have h2 : r^[2] (dartF r a k (i - 1)).symm = r^[0] (dartF r a k (i - 1)).symm := by
      simp only [Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq, r_dartF_pred_symm hka hk0 i]
      exact heq
    have := hinj 2 0 (by omega) (by omega) h2
    omega

private lemma dart_at_vertF_cases (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) (j : ZMod k)
    (x : G.Dart) (hx : x.fst = vertF r a k j)
    (hx_sz : faceSize r x < k) (hxs_sz : faceSize r x.symm < k) :
    (Nat.card (G.neighborSet (vertF r a k j)) = 3 ∧ x = outDart r a k j) ∨
    (Nat.card (G.neighborSet (vertF r a k j)) = 4 ∧ (x = outDart r a k j ∨ x = midDart r a k j)) := by
  classical
  have h1 : (dartF r a k (j - 1)).symm.fst = vertF r a k j := by
    rw [← r_fst r hr, r_dartF_pred_symm hka (by omega) j]; rfl
  have ⟨_, _, hfilt⟩ := darts_fst_eq_cycle_image r hr (dartF r a k (j - 1)).symm
  have hxmem : x ∈ Finset.univ.filter (fun e : G.Dart => e.fst = (dartF r a k (j - 1)).symm.fst) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx.trans h1.symm⟩
  rw [hfilt] at hxmem
  simp only [Finset.mem_image, Finset.mem_range] at hxmem
  obtain ⟨t, ht, rfl⟩ := hxmem
  rw [h1] at ht
  rcases deg_vertF_three_or_four hmin hf hk hka hk42 j with h3 | h4
  · rw [h3] at ht
    interval_cases t
    · exfalso
      simp only [Function.iterate_zero, id_eq, SimpleGraph.Dart.symm_symm, faceSize_dartF hka] at hxs_sz
      omega
    · exfalso
      simp only [Function.iterate_one, r_dartF_pred_symm hka (by omega) j, faceSize_dartF hka] at hx_sz
      omega
    · left
      refine ⟨h3, ?_⟩
      simp [Function.iterate_succ, r_dartF_pred_symm hka (by omega) j, outDart]
  · rw [h4] at ht
    interval_cases t
    · exfalso
      simp only [Function.iterate_zero, id_eq, SimpleGraph.Dart.symm_symm, faceSize_dartF hka] at hxs_sz
      omega
    · exfalso
      simp only [Function.iterate_one, r_dartF_pred_symm hka (by omega) j, faceSize_dartF hka] at hx_sz
      omega
    · right
      refine ⟨h4, Or.inl ?_⟩
      simp [Function.iterate_succ, r_dartF_pred_symm hka (by omega) j, outDart]
    · right
      refine ⟨h4, Or.inr ?_⟩
      simp [Function.iterate_succ, r_dartF_pred_symm hka (by omega) j, midDart]

private lemma no_chord_side3_deg3_target (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) (i j : ZMod k)
    (hsi : sideSize r a k i = 3)
    (hdegj : Nat.card (G.neighborSet (vertF r a k j)) = 3)
    (heq : (outDart r a k i).symm = outDart r a k j) : False := by
  have hk0 : 0 < k := by omega
  have h3 := (face_period_three r hsi).1
  have hp1 : faceSuccessor r (dartF r a k i).symm = outDart r a k i := by
    simp [faceSuccessor_apply, outDart]
  have hp2 : faceSuccessor r (outDart r a k i) = (dartF r a k (j - 1)).symm := by
    rw [faceSuccessor_apply, heq]
    exact (vertF_deg3_spec hr hf hk hka hk42 j hdegj).1
  rw [hp1, hp2, faceSuccessor_apply, SimpleGraph.Dart.symm_symm] at h3
  have hfst : vertF r a k (j - 1) = vertF r a k (i + 1) := by
    have hf1 := congrArg (fun d : G.Dart => d.fst) h3
    rw [r_fst r hr] at hf1
    have hf2 : (dartF r a k i).symm.fst = vertF r a k (i + 1) := dartF_snd hr hka hk0 i
    exact hf1.trans hf2
  have hij : j - 1 = i + 1 := vertF_inj hr hmin hf hk hka hk42 hfst
  rw [hij] at h3
  have hne := (r_out_ne_dartF hr hmin hka hk0 (i + 1)).2
  rw [add_sub_cancel_right] at hne
  exact hne h3

private lemma no_chord_prev3_deg3_target (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) (i j : ZMod k)
    (hsi : sideSize r a k (i - 1) = 3)
    (hdegi : Nat.card (G.neighborSet (vertF r a k i)) = 3)
    (heq : (outDart r a k i).symm = outDart r a k j) : False := by
  have hk0 : 0 < k := by omega
  have h3 := (face_period_three r hsi).1
  have hp1 : faceSuccessor r (dartF r a k (i - 1)).symm = outDart r a k (i - 1) := by
    simp [faceSuccessor_apply, outDart]
  have hp3 : (faceSuccessor r).symm (dartF r a k (i - 1)).symm = (outDart r a k i).symm := by
    rw [faceSuccessor_symm_apply, (r_inv_dartF_pred_symm hr hmin hf hk hka hk42 i).1 hdegi]
  have hp2 : faceSuccessor r (outDart r a k (i - 1)) = (outDart r a k i).symm := by
    apply (faceSuccessor r).injective
    rw [← hp1, h3, ← hp3, Equiv.apply_symm_apply]
  rw [heq, faceSuccessor_apply, outDart] at hp2
  have hsym : (outDart r a k (i - 1)).symm = dartF r a k j := r.injective hp2
  have hfst : vertF r a k (i - 1) = vertF r a k (j + 1) := by
    have := congrArg (fun d : G.Dart => d.snd) hsym
    change (outDart r a k (i - 1)).fst = (dartF r a k j).snd at this
    rw [outDart_fst hr, dartF_snd hr hka hk0] at this
    exact this
  have hij : i - 1 = j + 1 := vertF_inj hr hmin hf hk hka hk42 hfst
  have hbad : outDart r a k (j + 1) = (dartF r a k j).symm := by
    rw [← hij]
    have := congrArg SimpleGraph.Dart.symm hsym
    simpa using this
  have hne := (r_out_ne_dartF hr hmin hka hk0 (j + 1)).2
  rw [add_sub_cancel_right] at hne
  exact hne hbad

private lemma no_chord_zmod_hit (k : ℕ) (hk0 : 0 < k) (i j : ZMod k) :
    ∃ t : ℕ, i + (t : ZMod k) = j - (t : ZMod k) ∨
      i + (t : ZMod k) + 1 = j - (t : ZMod k) := by
  have : NeZero k := ⟨by omega⟩
  let m := (j - i).val
  refine ⟨m / 2, ?_⟩
  have hm : ((m : ℕ) : ZMod k) = j - i := ZMod.natCast_zmod_val (j - i)
  by_cases hev : m % 2 = 0
  · left
    have h2 : 2 * (m / 2) = m := by omega
    have h2z : ((m / 2 : ℕ) : ZMod k) + ((m / 2 : ℕ) : ZMod k) = j - i := by
      rw [← two_mul, ← Nat.cast_ofNat, ← Nat.cast_mul, h2, hm]
    linear_combination h2z
  · right
    have h2 : 2 * (m / 2) + 1 = m := by omega
    have h2z : ((m / 2 : ℕ) : ZMod k) + ((m / 2 : ℕ) : ZMod k) + 1 = j - i := by
      rw [← two_mul, ← Nat.cast_ofNat, ← Nat.cast_mul, ← Nat.cast_one, ← Nat.cast_add, h2, hm]
    linear_combination h2z

private lemma no_chord_four_step (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) (i j : ZMod k)
    (hsi : sideSize r a k i = 4)
    (hdegj : Nat.card (G.neighborSet (vertF r a k j)) = 3)
    (heq : (outDart r a k i).symm = outDart r a k j) :
    sideSize r a k (i + 1) = 4 ∧
    Nat.card (G.neighborSet (vertF r a k (j - 1))) = 3 ∧
    (outDart r a k (i + 1)).symm = outDart r a k (j - 1) := by
  have hk0 : 0 < k := by omega
  have h4 := face_period_four r hsi
  have hp1 : faceSuccessor r (dartF r a k i).symm = outDart r a k i := by
    simp [faceSuccessor_apply, outDart]
  have hp2 : faceSuccessor r (outDart r a k i) = (dartF r a k (j - 1)).symm := by
    rw [faceSuccessor_apply, heq]
    exact (vertF_deg3_spec hr hf hk hka hk42 j hdegj).1
  have hp3 : faceSuccessor r (dartF r a k (j - 1)).symm = outDart r a k (j - 1) := by
    simp [faceSuccessor_apply, outDart]
  have hdegi1 : Nat.card (G.neighborSet (vertF r a k (i + 1))) = 3 := by
    apply deg_eq_three_of_side_ge_four hr hmin hf hk hka hk42 (i + 1)
    right; rw [add_sub_cancel_right]; omega
  have hrinv : r.symm (dartF r a k i).symm = outDart r a k (i + 1) := by
    have h1 : (dartF r a k i).symm = (dartF r a k ((i + 1) - 1)).symm := by rw [add_sub_cancel_right]
    rw [h1]
    exact (r_inv_dartF_pred_symm hr hmin hf hk hka hk42 (i + 1)).1 hdegi1
  have hnext : (outDart r a k (i + 1)).symm = outDart r a k (j - 1) := by
    have := h4.2
    rw [hp1, hp2, hp3, hrinv] at this
    exact this.symm
  have hsj1 : sideSize r a k (j - 1) = 4 := by
    have hcyc : (faceSuccessor r).SameCycle (dartF r a k i).symm (dartF r a k (j - 1)).symm := by
      refine ⟨2, ?_⟩
      change faceSuccessor r (faceSuccessor r (dartF r a k i).symm) = (dartF r a k (j - 1)).symm
      rw [hp1, hp2]
    rw [sideSize, ← faceSize_of_sameCycle r hcyc]; exact hsi
  have hdegj1 : Nat.card (G.neighborSet (vertF r a k (j - 1))) = 3 := by
    apply deg_eq_three_of_side_ge_four hr hmin hf hk hka hk42 (j - 1)
    left; omega
  have hsi1 : sideSize r a k (i + 1) = 4 := by
    obtain ⟨_, _, hcases⟩ := vertF_deg3_spec hr hf hk hka hk42 (i + 1) hdegi1
    rw [add_sub_cancel_right] at hcases
    rcases hcases with ⟨h, _⟩ | ⟨h3, _⟩ | ⟨_, h4'⟩
    · omega
    · exfalso
      exact no_chord_side3_deg3_target hr hmin hf hk hka hk42 (i + 1) (j - 1) h3 hdegj1 hnext
    · exact h4'
  exact ⟨hsi1, hdegj1, hnext⟩

private lemma no_chord_deg4_step (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) (i j : ZMod k)
    (hdegi : Nat.card (G.neighborSet (vertF r a k i)) = 4)
    (hdegj : Nat.card (G.neighborSet (vertF r a k j)) = 4)
    (heq : (outDart r a k i).symm = outDart r a k j) :
    Nat.card (G.neighborSet (vertF r a k (i + 1))) = 4 ∧
    Nat.card (G.neighborSet (vertF r a k (j - 1))) = 4 ∧
    (outDart r a k (i + 1)).symm = outDart r a k (j - 1) := by
  have hk0 : 0 < k := by omega
  have hsi : sideSize r a k i = 3 := (vertF_deg4_spec hr hf hk hka hk42 i hdegi).2.2.1
  have h3i := (face_period_three r hsi).2
  have hp1 : faceSuccessor r (dartF r a k i).symm = outDart r a k i := by
    simp [faceSuccessor_apply, outDart]
  have hp2 : faceSuccessor r (outDart r a k i) = midDart r a k j := by
    rw [faceSuccessor_apply, heq]; rfl
  rw [hp1, hp2] at h3i
  have hsj1 : sideSize r a k (j - 1) = 3 := (vertF_deg4_spec hr hf hk hka hk42 j hdegj).2.1
  have hdegi1 : Nat.card (G.neighborSet (vertF r a k (i + 1))) = 4 := by
    rcases deg_vertF_three_or_four hmin hf hk hka hk42 (i + 1) with h3 | h4
    · exfalso
      have hrinv : r.symm (dartF r a k i).symm = outDart r a k (i + 1) := by
        have h1 : (dartF r a k i).symm = (dartF r a k ((i + 1) - 1)).symm := by rw [add_sub_cancel_right]
        rw [h1]; exact (r_inv_dartF_pred_symm hr hmin hf hk hka hk42 (i + 1)).1 h3
      rw [hrinv] at h3i
      have hsym : (midDart r a k j).symm = outDart r a k (i + 1) := by
        have := congrArg SimpleGraph.Dart.symm h3i; simpa using this
      have hmid_cyc : (faceSuccessor r).SameCycle (dartF r a k (j - 1)).symm (midDart r a k j).symm := by
        refine ⟨2, ?_⟩
        change faceSuccessor r (faceSuccessor r (dartF r a k (j - 1)).symm) = (midDart r a k j).symm
        rw [(face_period_three r hsj1).2,
          (r_inv_dartF_pred_symm hr hmin hf hk hka hk42 j).2 hdegj]
      have hout_cyc : (faceSuccessor r).SameCycle (dartF r a k (i + 1)).symm (outDart r a k (i + 1)) := by
        refine ⟨1, ?_⟩; simp [faceSuccessor_apply, outDart]
      rw [← hsym] at hout_cyc
      have hsame : (faceSuccessor r).SameCycle (dartF r a k (j - 1)).symm (dartF r a k (i + 1)).symm :=
        hmid_cyc.trans hout_cyc.symm
      have heq_idx : j - 1 = i + 1 := side_face_unique_dart hr hmin hf hk hka hk42 (j - 1) (i + 1) hsj1 hsame
      have hmid_eq : midDart r a k j = (dartF r a k (j - 1)).symm := by
        apply dart_ext
        · rw [midDart_fst hr]
          have : (dartF r a k (j - 1)).symm.fst = vertF r a k j := by
            rw [← r_fst r hr, r_dartF_pred_symm hka hk0 j]; rfl
          exact this.symm
        · have hsnd : (midDart r a k j).snd = vertF r a k (i + 1) := by
            have := congrArg (fun d : G.Dart => d.fst) hsym
            simpa [outDart_fst hr] using this
          rw [hsnd, ← heq_idx]; rfl
      have hrm := (vertF_deg4_spec hr hf hk hka hk42 j hdegj).1
      rw [hmid_eq, r_dartF_pred_symm hka hk0 j] at hrm
      have h1' : (dartF r a k (j - 1)).symm = dartF r a k j := hrm.symm
      have hfst' := congrArg (fun d : G.Dart => d.snd) h1'
      have hsnd1 : (dartF r a k (j - 1)).symm.snd = vertF r a k (j - 1) := rfl
      rw [hsnd1, dartF_snd hr hka hk0 j] at hfst'
      have hji := vertF_inj hr hmin hf hk hka hk42 hfst'
      have h2 : (2 : ZMod k) = 0 := by linear_combination -hji
      have : NeZero k := ⟨by omega⟩
      have hv : ((2 : ℕ) : ZMod k).val = (0 : ZMod k).val := congrArg ZMod.val (by simpa using h2)
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
    · exact h4
  have hrinv : r.symm (dartF r a k i).symm = midDart r a k (i + 1) := by
    have h1 : (dartF r a k i).symm = (dartF r a k ((i + 1) - 1)).symm := by rw [add_sub_cancel_right]
    rw [h1]; exact (r_inv_dartF_pred_symm hr hmin hf hk hka hk42 (i + 1)).2 hdegi1
  rw [hrinv] at h3i
  have h3j := (face_period_three r hsj1).2
  have hpj1 : faceSuccessor r (dartF r a k (j - 1)).symm = outDart r a k (j - 1) := by
    simp [faceSuccessor_apply, outDart]
  rw [hpj1, (r_inv_dartF_pred_symm hr hmin hf hk hka hk42 j).2 hdegj] at h3j
  have hnext : (outDart r a k (i + 1)).symm = outDart r a k (j - 1) := by
    have h1 : faceSuccessor r (outDart r a k (j - 1)) = (midDart r a k j).symm := h3j
    rw [h3i, SimpleGraph.Dart.symm_symm, faceSuccessor_apply, midDart] at h1
    have h2 : (outDart r a k (j - 1)).symm = outDart r a k (i + 1) := r.injective h1
    have := congrArg SimpleGraph.Dart.symm h2
    simpa using this.symm
  have hdegj1 : Nat.card (G.neighborSet (vertF r a k (j - 1))) = 4 := by
    rcases deg_vertF_three_or_four hmin hf hk hka hk42 (j - 1) with h3 | h4
    · exfalso
      have hsi1 : sideSize r a k (i + 1) = 3 := (vertF_deg4_spec hr hf hk hka hk42 (i + 1) hdegi1).2.2.1
      exact no_chord_side3_deg3_target hr hmin hf hk hka hk42 (i + 1) (j - 1) hsi1 h3 hnext
    · exact h4
  exact ⟨hdegi1, hdegj1, hnext⟩

private lemma outDart_snd_not_mem_range_vertF (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) (i : ZMod k) :
    (outDart r a k i).snd ∉ Set.range (vertF r a k) := by
  have hk0 : 0 < k := by omega
  rintro ⟨j, hj⟩
  have hfst : (outDart r a k i).symm.fst = vertF r a k j := hj.symm
  have hsz1 : faceSize r (outDart r a k i).symm < k := by
    rw [faceSize_outDart_symm hr hmin hf hk hka hk42 i]
    have := sideSize_le_six hr hmin hf hk hka hk42 (i - 1); omega
  have hsz2 : faceSize r (outDart r a k i).symm.symm < k := by
    rw [SimpleGraph.Dart.symm_symm, faceSize_outDart hka i]
    have := sideSize_le_six hr hmin hf hk hka hk42 i; omega
  rcases dart_at_vertF_cases hr hmin hf hk hka hk42 j (outDart r a k i).symm hfst hsz1 hsz2 with
    ⟨hdegj, heq⟩ | ⟨hdegj, heq | heq⟩
  · -- Target `j` has degree 3 and `(outDart i).symm = outDart j`
    rcases deg_vertF_three_or_four hmin hf hk hka hk42 i with hdegi | hdegi
    · obtain ⟨_, _, hcases⟩ := vertF_deg3_spec hr hf hk hka hk42 i hdegi
      rcases hcases with ⟨hprev3, _⟩ | ⟨hcurr3, _⟩ | ⟨_, hcurr4⟩
      · exact no_chord_prev3_deg3_target hr hmin hf hk hka hk42 i j hprev3 hdegi heq
      · exact no_chord_side3_deg3_target hr hmin hf hk hka hk42 i j hcurr3 hdegj heq
      · -- `sideSize i = 4`, propagate forward by induction!
        have hind : ∀ t : ℕ, sideSize r a k (i + t) = 4 ∧
            Nat.card (G.neighborSet (vertF r a k (j - t))) = 3 ∧
            (outDart r a k (i + t)).symm = outDart r a k (j - t) := by
          intro t
          induction t with
          | zero => simpa using ⟨hcurr4, hdegj, heq⟩
          | succ t ih =>
            have hstep := no_chord_four_step hr hmin hf hk hka hk42 (i + t) (j - t) ih.1 ih.2.1 ih.2.2
            simpa [Nat.cast_add, add_assoc, sub_sub] using hstep
        obtain ⟨t, ht | ht⟩ := no_chord_zmod_hit k hk0 i j
        · have h1 := (hind t).2.2
          rw [← ht] at h1
          have hloop : (outDart r a k (i + (t : ZMod k))).fst = (outDart r a k (i + (t : ZMod k))).snd := by
            have := congrArg (fun d : G.Dart => d.fst) h1
            exact this.symm
          exact G.loopless.irrefl _ (hloop ▸ (outDart r a k (i + (t : ZMod k))).adj)
        · have h1 := (hind t).2.2
          rw [← ht] at h1
          have hpar : outDart r a k (i + (t : ZMod k)) = dartF r a k (i + (t : ZMod k)) := by
            apply dart_ext
            · exact outDart_fst hr (i + (t : ZMod k))
            · have := congrArg (fun d : G.Dart => d.fst) h1
              change (outDart r a k (i + (t : ZMod k))).snd = (outDart r a k (i + (t : ZMod k) + 1)).fst at this
              rw [outDart_fst hr] at this
              rw [this, dartF_snd hr hka hk0 (i + (t : ZMod k))]
          exact (r_out_ne_dartF hr hmin hka hk0 (i + (t : ZMod k))).1 hpar
    · have hsi : sideSize r a k i = 3 := (vertF_deg4_spec hr hf hk hka hk42 i hdegi).2.2.1
      exact no_chord_side3_deg3_target hr hmin hf hk hka hk42 i j hsi hdegj heq
  · -- Target `j` has degree 4 and `(outDart i).symm = outDart j`
    rcases deg_vertF_three_or_four hmin hf hk hka hk42 i with hdegi | hdegi
    · have hsj : sideSize r a k j = 3 := (vertF_deg4_spec hr hf hk hka hk42 j hdegj).2.2.1
      have heq' : (outDart r a k j).symm = outDart r a k i := by
        have := congrArg SimpleGraph.Dart.symm heq; simpa using this.symm
      exact no_chord_side3_deg3_target hr hmin hf hk hka hk42 j i hsj hdegi heq'
    · -- Both `i` and `j` have degree 4, propagate by induction!
      have hind : ∀ t : ℕ, Nat.card (G.neighborSet (vertF r a k (i + t))) = 4 ∧
          Nat.card (G.neighborSet (vertF r a k (j - t))) = 4 ∧
          (outDart r a k (i + t)).symm = outDart r a k (j - t) := by
        intro t
        induction t with
        | zero => simpa using ⟨hdegi, hdegj, heq⟩
        | succ t ih =>
          have hstep := no_chord_deg4_step hr hmin hf hk hka hk42 (i + t) (j - t) ih.1 ih.2.1 ih.2.2
          simpa [Nat.cast_add, add_assoc, sub_sub] using hstep
      obtain ⟨t, ht | ht⟩ := no_chord_zmod_hit k hk0 i j
      · have h1 := (hind t).2.2
        rw [← ht] at h1
        have hloop : (outDart r a k (i + (t : ZMod k))).fst = (outDart r a k (i + (t : ZMod k))).snd := by
          have := congrArg (fun d : G.Dart => d.fst) h1
          exact this.symm
        exact G.loopless.irrefl _ (hloop ▸ (outDart r a k (i + (t : ZMod k))).adj)
      · have h1 := (hind t).2.2
        rw [← ht] at h1
        have hpar : outDart r a k (i + (t : ZMod k)) = dartF r a k (i + (t : ZMod k)) := by
          apply dart_ext
          · exact outDart_fst hr (i + (t : ZMod k))
          · have := congrArg (fun d : G.Dart => d.fst) h1
            change (outDart r a k (i + (t : ZMod k))).snd = (outDart r a k (i + (t : ZMod k) + 1)).fst at this
            rw [outDart_fst hr] at this
            rw [this, dartF_snd hr hka hk0 (i + (t : ZMod k))]
        exact (r_out_ne_dartF hr hmin hka hk0 (i + (t : ZMod k))).1 hpar
  · -- Target `j` has degree 4 and `(outDart i).symm = midDart j`
    have hsj1 : sideSize r a k (j - 1) = 3 := (vertF_deg4_spec hr hf hk hka hk42 j hdegj).2.1
    have hmid_cyc : (faceSuccessor r).SameCycle (dartF r a k (j - 1)).symm (midDart r a k j).symm := by
      refine ⟨2, ?_⟩
      change faceSuccessor r (faceSuccessor r (dartF r a k (j - 1)).symm) = (midDart r a k j).symm
      rw [(face_period_three r hsj1).2,
        (r_inv_dartF_pred_symm hr hmin hf hk hka hk42 j).2 hdegj]
    have hsym : (midDart r a k j).symm = outDart r a k i := by
      have := congrArg SimpleGraph.Dart.symm heq; simpa using this.symm
    have hout_cyc : (faceSuccessor r).SameCycle (dartF r a k i).symm (outDart r a k i) := by
      refine ⟨1, ?_⟩; simp [faceSuccessor_apply, outDart]
    rw [← hsym] at hout_cyc
    have hsame : (faceSuccessor r).SameCycle (dartF r a k (j - 1)).symm (dartF r a k i).symm :=
      hmid_cyc.trans hout_cyc.symm
    have heq_idx : j - 1 = i := side_face_unique_dart hr hmin hf hk hka hk42 (j - 1) i hsj1 hsame
    have hpar : outDart r a k i = dartF r a k i := by
      apply dart_ext
      · exact outDart_fst hr i
      · have hf1 := congrArg (fun d : G.Dart => d.fst) heq
        change (outDart r a k i).snd = (midDart r a k j).fst at hf1
        rw [midDart_fst hr] at hf1
        rw [hf1, ← heq_idx, dartF_snd hr hka hk0 (j - 1), sub_add_cancel]
    exact (r_out_ne_dartF hr hmin hka hk0 i).1 hpar

private lemma midDart_snd_eq_outDart_pred_snd (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) (i : ZMod k)
    (hdegi : Nat.card (G.neighborSet (vertF r a k i)) = 4) :
    faceSuccessor r (outDart r a k (i - 1)) = (midDart r a k i).symm ∧
    (midDart r a k i).snd = (outDart r a k (i - 1)).snd := by
  have hs1 : sideSize r a k (i - 1) = 3 := (vertF_deg4_spec hr hf hk hka hk42 i hdegi).2.1
  have h3 := (face_period_three r hs1).2
  have hp1 : faceSuccessor r (dartF r a k (i - 1)).symm = outDart r a k (i - 1) := by
    simp [faceSuccessor_apply, outDart]
  rw [hp1, (r_inv_dartF_pred_symm hr hmin hf hk hka hk42 i).2 hdegi] at h3
  refine ⟨h3, ?_⟩
  have hfst := congrArg (fun d : G.Dart => d.fst) h3
  rw [faceSuccessor_fst r hr] at hfst
  exact hfst.symm

end GiantFace

section UniformAndRuns

variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Equiv.Perm G.Dart} {a : G.Dart} {k : ℕ}

private def quadTop (r : Equiv.Perm G.Dart) (a : G.Dart) (k : ℕ) (i : ZMod k) : G.Dart :=
  faceSuccessor r (outDart r a k i)

private def triTop (r : Equiv.Perm G.Dart) (a : G.Dart) (k : ℕ) (i : ZMod k) : G.Dart :=
  faceSuccessor r (midDart r a k i)

private lemma quadTop_spec (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) (i : ZMod k)
    (hsi : sideSize r a k i = 4) :
    faceSize r (quadTop r a k i) = 4 ∧
    (quadTop r a k i).fst = (outDart r a k i).snd ∧
    (quadTop r a k i).snd = (outDart r a k (i + 1)).snd ∧
    r (outDart r a k i).symm = quadTop r a k i ∧
    r (quadTop r a k i).symm = (outDart r a k (i + 1)).symm ∧
    faceSize r (outDart r a k (i + 1)).symm = 4 := by
  have h4 := (face_period_four r hsi).2
  have hp1 : faceSuccessor r (dartF r a k i).symm = outDart r a k i := by
    simp [faceSuccessor_apply, outDart]
  have hdegi1 : Nat.card (G.neighborSet (vertF r a k (i + 1))) = 3 := by
    apply deg_eq_three_of_side_ge_four hr hmin hf hk hka hk42 (i + 1)
    right; rw [add_sub_cancel_right]; omega
  have hrinv : r.symm (dartF r a k i).symm = outDart r a k (i + 1) := by
    have h1 : (dartF r a k i).symm = (dartF r a k ((i + 1) - 1)).symm := by rw [add_sub_cancel_right]
    rw [h1]; exact (r_inv_dartF_pred_symm hr hmin hf hk hka hk42 (i + 1)).1 hdegi1
  rw [hp1, hrinv] at h4
  have hnext : faceSuccessor r (quadTop r a k i) = (outDart r a k (i + 1)).symm := h4
  have hsz_q : faceSize r (quadTop r a k i) = 4 := by
    rw [quadTop, faceSize_faceSuccessor, faceSize_outDart hka i, hsi]
  have hsz_o1 : faceSize r (outDart r a k (i + 1)).symm = 4 := by
    rw [← hnext, faceSize_faceSuccessor, hsz_q]
  have hfst : (quadTop r a k i).fst = (outDart r a k i).snd := by
    rw [quadTop, faceSuccessor_fst r hr]
  have hsnd : (quadTop r a k i).snd = (outDart r a k (i + 1)).snd := by
    have := congrArg (fun d : G.Dart => d.fst) hnext
    rw [faceSuccessor_fst r hr] at this
    exact this
  exact ⟨hsz_q, hfst, hsnd, rfl, hnext, hsz_o1⟩

private lemma quad_internal_step (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) (i : ZMod k)
    (hs1 : sideSize r a k (i - 1) = 4) (hs2 : sideSize r a k i = 4) :
    let u := (outDart r a k i).snd
    (Nat.card (G.neighborSet u) = 3 ∨ Nat.card (G.neighborSet u) = 4) ∧
    (Nat.card (G.neighborSet u) = 3 →
      r (quadTop r a k i) = (quadTop r a k (i - 1)).symm ∧
      faceSize r (quadTop r a k i).symm = faceSize r (quadTop r a k (i - 1)).symm ∧
      curvature r u = (faceSize r (quadTop r a k (i - 1)).symm : ℚ)⁻¹) ∧
    (Nat.card (G.neighborSet u) = 4 →
      faceSize r (quadTop r a k i).symm ≤ 5 ∧
      (1 / 30 : ℚ) ≤ curvature r u) := by
  intro u
  have hq1 := quadTop_spec hr hmin hf hk hka hk42 (i - 1) hs1
  have hq2 := quadTop_spec hr hmin hf hk hka hk42 i hs2
  rw [sub_add_cancel] at hq1
  have hfst_o : (outDart r a k i).symm.fst = u := rfl
  have hfst_q : (quadTop r a k i).fst = u := hq2.2.1
  have hne_oq : (outDart r a k i).symm ≠ quadTop r a k i := by
    intro heq
    have := congrArg (fun d : G.Dart => d.snd) heq
    change (outDart r a k i).fst = (quadTop r a k i).snd at this
    rw [outDart_fst hr, hq2.2.2.1] at this
    exact outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 (i + 1) ⟨i, this⟩
  have hdeg_le4 : Nat.card (G.neighborSet u) ≤ 4 :=
    no_deg5_with_two_fours r hf hk u (outDart r a k i).symm (quadTop r a k i)
      hfst_o hfst_q hne_oq hq1.2.2.2.2.2 hq2.1
  have hdeg_ge3 : 3 ≤ Nat.card (G.neighborSet u) := hmin u
  have hdeg34 : Nat.card (G.neighborSet u) = 3 ∨ Nat.card (G.neighborSet u) = 4 := by omega
  have hfst_p : (quadTop r a k (i - 1)).symm.fst = u := by
    change (quadTop r a k (i - 1)).snd = u; exact hq1.2.2.1
  have hr1 : r (quadTop r a k (i - 1)).symm = (outDart r a k i).symm := hq1.2.2.2.2.1
  have hr2 : r (outDart r a k i).symm = quadTop r a k i := hq2.2.2.2.1
  refine ⟨hdeg34, ?_, ?_⟩
  · intro hdeg3
    have hdeg3' : Nat.card (G.neighborSet (quadTop r a k (i - 1)).symm.fst) = 3 := by
      rw [hfst_p]; exact hdeg3
    obtain ⟨hper, _, _, _, hcurv⟩ := curvature_eq_deg3 r hr (quadTop r a k (i - 1)).symm hdeg3'
    rw [hr1, hr2] at hper hcurv
    rw [hfst_p, hq1.2.2.2.2.2, hq2.1] at hcurv
    have hfs : faceSize r (quadTop r a k i).symm = faceSize r (quadTop r a k (i - 1)).symm := by
      rw [← faceSize_r_of_symm, hper]
    refine ⟨hper, hfs, ?_⟩
    rw [hcurv]; norm_num; ring
  · intro hdeg4
    have hdeg4' : Nat.card (G.neighborSet (quadTop r a k (i - 1)).symm.fst) = 4 := by
      rw [hfst_p]; exact hdeg4
    obtain ⟨_, _, hcurv⟩ := curvature_eq_deg4 r hr (quadTop r a k (i - 1)).symm hdeg4'
    rw [hr1, hr2, hfst_p, hq1.2.2.2.2.2, hq2.1] at hcurv
    have hcurv' : curvature r u = -1 / 2 + (faceSize r (quadTop r a k (i - 1)).symm : ℚ)⁻¹ +
        (faceSize r (quadTop r a k i).symm : ℚ)⁻¹ := by
      rw [hcurv, faceSize_r_of_symm]; ring
    set f1 := faceSize r (quadTop r a k (i - 1)).symm
    set f2 := faceSize r (quadTop r a k i).symm
    have hf1 : 3 ≤ f1 := hf _
    have hf2 : 3 ≤ f2 := hf _
    have hi1 : (f1 : ℚ)⁻¹ ≤ 1 / 3 := inv_faceSize_le_third r hf _
    have hi2 : (f2 : ℚ)⁻¹ ≤ 1 / 3 := inv_faceSize_le_third r hf _
    have hpos := hk u
    have hf2_le5 : f2 ≤ 5 := by
      by_contra hgt
      have h6 : (6 : ℚ) ≤ f2 := by exact_mod_cast (show 6 ≤ f2 by omega)
      have : (f2 : ℚ)⁻¹ ≤ 1 / 6 := by rw [one_div]; exact inv_anti₀ (by norm_num) h6
      linarith
    have hf1_le5 : f1 ≤ 5 := by
      by_contra hgt
      have h6 : (6 : ℚ) ≤ f1 := by exact_mod_cast (show 6 ≤ f1 by omega)
      have : (f1 : ℚ)⁻¹ ≤ 1 / 6 := by rw [one_div]; exact inv_anti₀ (by norm_num) h6
      linarith
    refine ⟨hf2_le5, ?_⟩
    interval_cases f1 <;> interval_cases f2 <;> norm_num at hcurv' hpos ⊢ <;> linarith

private lemma quad_propagate (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) (i : ZMod k)
    (hs1 : sideSize r a k (i - 1) = 4) (hs2 : sideSize r a k i = 4)
    (hb : faceSize r (quadTop r a k (i - 1)).symm ≤ 11) :
    faceSize r (quadTop r a k i).symm ≤ 11 ∧
    (1 / 30 : ℚ) ≤ curvature r (outDart r a k i).snd := by
  obtain ⟨h34, h3, h4⟩ := quad_internal_step hr hmin hf hk hka hk42 i hs1 hs2
  rcases h34 with hd3 | hd4
  · obtain ⟨_, hfs, hcurv⟩ := h3 hd3
    refine ⟨by omega, ?_⟩
    rw [hcurv]
    have hpos : (0 : ℚ) < faceSize r (quadTop r a k (i - 1)).symm := by
      exact_mod_cast (show 0 < faceSize r (quadTop r a k (i - 1)).symm by have := hf (quadTop r a k (i - 1)).symm; omega)
    have hle11 : (faceSize r (quadTop r a k (i - 1)).symm : ℚ) ≤ 11 := by exact_mod_cast hb
    have h1 : (1 / 11 : ℚ) ≤ (faceSize r (quadTop r a k (i - 1)).symm : ℚ)⁻¹ := by
      rw [one_div]; exact inv_anti₀ hpos hle11
    linarith
  · obtain ⟨hle5, hcurv⟩ := h4 hd4
    exact ⟨by omega, hcurv⟩

private lemma quad_start_bound (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) (i : ZMod k)
    (hs1 : sideSize r a k (i - 1) = 3) (hs2 : sideSize r a k i = 4) :
    faceSize r (quadTop r a k i).symm ≤ 11 := by
  have hk0 : 0 < k := by omega
  have hdegi : Nat.card (G.neighborSet (vertF r a k i)) = 3 :=
    deg_eq_three_of_side_ge_four hr hmin hf hk hka hk42 i (Or.inl (by omega))
  have hq := quadTop_spec hr hmin hf hk hka hk42 i hs2
  let g := outDart r a k (i - 1)
  have h3 := (face_period_three r hs1).2
  have hp1 : faceSuccessor r (dartF r a k (i - 1)).symm = g := by
    simp [faceSuccessor_apply, g, outDart]
  rw [hp1, (r_inv_dartF_pred_symm hr hmin hf hk hka hk42 i).1 hdegi] at h3
  -- `h3 : faceSuccessor r g = (outDart i).symm`, i.e., `r g.symm = (outDart i).symm`
  have hr1 : r g.symm = (outDart r a k i).symm := h3
  have hr2 : r (outDart r a k i).symm = quadTop r a k i := hq.2.2.2.1
  let u := (outDart r a k i).snd
  have hfst_g : g.symm.fst = u := by
    rw [← r_fst r hr, hr1]; rfl
  have hsz_o : faceSize r (outDart r a k i).symm = 3 := by
    rw [faceSize_outDart_symm hr hmin hf hk hka hk42 i, hs1]
  have hsz_g : faceSize r g.symm ≤ 6 := by
    rw [← faceSize_r_of_symm]
    apply outer_dart_size_le_six hr hmin hf hk hka hk42 (i - 1) (r g)
    · rw [r_fst r hr, outDart_fst hr]
    · intro heq
      have h1 : g = (dartF r a k (i - 1 - 1)).symm := by
        apply r.injective
        rw [heq, r_dartF_pred_symm hka hk0 (i - 1)]
      exact (r_out_ne_dartF hr hmin hka hk0 (i - 1)).2 h1
  have hdeg_le5 : Nat.card (G.neighborSet u) ≤ 5 := deg_le_five r hf hk u
  have hdeg_ge3 : 3 ≤ Nat.card (G.neighborSet u) := hmin u
  have hdeg_cases : Nat.card (G.neighborSet u) = 3 ∨
      Nat.card (G.neighborSet u) = 4 ∨ Nat.card (G.neighborSet u) = 5 := by omega
  rcases hdeg_cases with hd3 | hd4 | hd5
  · have hd3' : Nat.card (G.neighborSet g.symm.fst) = 3 := by rw [hfst_g]; exact hd3
    obtain ⟨hper, _, _, _, _⟩ := curvature_eq_deg3 r hr g.symm hd3'
    rw [hr1, hr2] at hper
    rw [← faceSize_r_of_symm, hper]; omega
  · have hd4' : Nat.card (G.neighborSet g.symm.fst) = 4 := by rw [hfst_g]; exact hd4
    obtain ⟨_, _, hcurv⟩ := curvature_eq_deg4 r hr g.symm hd4'
    rw [hr1, hr2, hfst_g, hsz_o, hq.1, faceSize_r_of_symm] at hcurv
    have hi_g : (faceSize r g.symm : ℚ)⁻¹ ≤ 1 / 3 := inv_faceSize_le_third r hf _
    have hpos := hk u
    by_contra hgt
    have h12 : (12 : ℚ) ≤ faceSize r (quadTop r a k i).symm := by
      exact_mod_cast (show 12 ≤ faceSize r (quadTop r a k i).symm by omega)
    have hi_b : (faceSize r (quadTop r a k i).symm : ℚ)⁻¹ ≤ 1 / 12 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) h12
    linarith
  · have hd5' : Nat.card (G.neighborSet g.symm.fst) = 5 := by rw [hfst_g]; exact hd5
    obtain ⟨_, _, hcurv⟩ := curvature_eq_deg5 r hr g.symm hd5'
    rw [hr1, hr2, hfst_g, hsz_o, hq.1, faceSize_r_of_symm] at hcurv
    have hi_g : (faceSize r g.symm : ℚ)⁻¹ ≤ 1 / 3 := inv_faceSize_le_third r hf _
    have hi_x : (faceSize r (r (r (quadTop r a k i))) : ℚ)⁻¹ ≤ 1 / 3 := inv_faceSize_le_third r hf _
    have hpos := hk u
    by_contra hgt
    have h12 : (12 : ℚ) ≤ faceSize r (quadTop r a k i).symm := by
      exact_mod_cast (show 12 ≤ faceSize r (quadTop r a k i).symm by omega)
    have hi_b : (faceSize r (quadTop r a k i).symm : ℚ)⁻¹ ≤ 1 / 12 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) h12
    linarith

private lemma quad_u_ne (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) {i j : ZMod k} (hne : i ≠ j)
    (hi1 : sideSize r a k (i - 1) = 4) (hi2 : sideSize r a k i = 4)
    (hj1 : sideSize r a k (j - 1) = 4) (hj2 : sideSize r a k j = 4) :
    (outDart r a k i).snd ≠ (outDart r a k j).snd := by
  classical
  intro heq
  have hqi1 := quadTop_spec hr hmin hf hk hka hk42 (i - 1) hi1
  have hqi2 := quadTop_spec hr hmin hf hk hka hk42 i hi2
  have hqj1 := quadTop_spec hr hmin hf hk hka hk42 (j - 1) hj1
  have hqj2 := quadTop_spec hr hmin hf hk hka hk42 j hj2
  rw [sub_add_cancel] at hqi1 hqj1
  let d1 := (outDart r a k i).symm
  let d2 := quadTop r a k i
  let d3 := (outDart r a k j).symm
  let d4 := quadTop r a k j
  have h13 : d1 ≠ d3 := by
    intro h
    have := congrArg (fun d : G.Dart => d.snd) h
    change (outDart r a k i).fst = (outDart r a k j).fst at this
    rw [outDart_fst hr, outDart_fst hr] at this
    exact hne (vertF_inj hr hmin hf hk hka hk42 this)
  have h24 : d2 ≠ d4 := fun h => h13 (r.injective (hqi2.2.2.2.1.trans (h.trans hqj2.2.2.2.1.symm)))
  have h12 : d1 ≠ d2 := by
    intro h
    have := congrArg (fun d : G.Dart => d.snd) h
    change (outDart r a k i).fst = (quadTop r a k i).snd at this
    rw [outDart_fst hr, hqi2.2.2.1] at this
    exact outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 (i + 1) ⟨i, this⟩
  have h14 : d1 ≠ d4 := by
    intro h
    have := congrArg (fun d : G.Dart => d.snd) h
    change (outDart r a k i).fst = (quadTop r a k j).snd at this
    rw [outDart_fst hr, hqj2.2.2.1] at this
    exact outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 (j + 1) ⟨i, this⟩
  have h32 : d3 ≠ d2 := by
    intro h
    have := congrArg (fun d : G.Dart => d.snd) h
    change (outDart r a k j).fst = (quadTop r a k i).snd at this
    rw [outDart_fst hr, hqi2.2.2.1] at this
    exact outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 (i + 1) ⟨j, this⟩
  have h34 : d3 ≠ d4 := by
    intro h
    have := congrArg (fun d : G.Dart => d.snd) h
    change (outDart r a k j).fst = (quadTop r a k j).snd at this
    rw [outDart_fst hr, hqj2.2.2.1] at this
    exact outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 (j + 1) ⟨j, this⟩
  let S : Finset G.Dart := {d1, d2, d3, d4}
  have hcard : S.card = 4 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h34]
    · simp [h32.symm, h24]
    · simp [h12, h13, h14]
  apply no_four_fours r hf hk (outDart r a k i).snd S hcard
  · intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rfl
    · exact hqi2.2.1
    · exact heq.symm
    · exact hqj2.2.1.trans heq.symm
  · intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hqi1.2.2.2.2.2
    · exact hqi2.1
    · exact hqj1.2.2.2.2.2
    · exact hqj2.1

private lemma triTop_spec (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) (i : ZMod k)
    (hdegi : Nat.card (G.neighborSet (vertF r a k i)) = 4) :
    faceSize r (triTop r a k i) = 3 ∧
    (triTop r a k i).fst = (outDart r a k (i - 1)).snd ∧
    (triTop r a k i).snd = (outDart r a k i).snd ∧
    r (midDart r a k i).symm = triTop r a k i ∧
    r (triTop r a k i).symm = (outDart r a k i).symm ∧
    faceSize r (outDart r a k i).symm = 3 := by
  have hsm : faceSize r (midDart r a k i) = 3 :=
    (vertF_deg4_spec hr hf hk hka hk42 i hdegi).2.2.2.1
  have h3 := (face_period_three r hsm).2
  have hrinv : r.symm (midDart r a k i) = outDart r a k i := by
    exact Equiv.symm_apply_apply r (outDart r a k i)
  rw [hrinv] at h3
  have hnext : faceSuccessor r (triTop r a k i) = (outDart r a k i).symm := h3
  have hsz_t : faceSize r (triTop r a k i) = 3 := by
    rw [triTop, faceSize_faceSuccessor, hsm]
  have hsz_o : faceSize r (outDart r a k i).symm = 3 := by
    rw [← hnext, faceSize_faceSuccessor, hsz_t]
  have hfst : (triTop r a k i).fst = (outDart r a k (i - 1)).snd := by
    rw [triTop, faceSuccessor_fst r hr]
    exact (midDart_snd_eq_outDart_pred_snd hr hmin hf hk hka hk42 i hdegi).2
  have hsnd : (triTop r a k i).snd = (outDart r a k i).snd := by
    have := congrArg (fun d : G.Dart => d.fst) hnext
    rw [faceSuccessor_fst r hr] at this
    exact this
  exact ⟨hsz_t, hfst, hsnd, rfl, hnext, hsz_o⟩

private lemma tri_internal_step (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) (i : ZMod k)
    (hdi : Nat.card (G.neighborSet (vertF r a k i)) = 4)
    (hdi1 : Nat.card (G.neighborSet (vertF r a k (i + 1))) = 4) :
    let w := (outDart r a k i).snd
    (Nat.card (G.neighborSet w) = 3 →
      faceSize r (triTop r a k (i + 1)).symm = 3 ∧
      (1 / 30 : ℚ) ≤ curvature r w) ∧
    (Nat.card (G.neighborSet w) = 4 →
      r (triTop r a k (i + 1)) = (triTop r a k i).symm ∧
      faceSize r (triTop r a k (i + 1)).symm = faceSize r (triTop r a k i).symm ∧
      curvature r w = (faceSize r (triTop r a k i).symm : ℚ)⁻¹) ∧
    (Nat.card (G.neighborSet w) = 5 →
      faceSize r (triTop r a k (i + 1)).symm ≤ 5 ∧
      (1 / 30 : ℚ) ≤ curvature r w) := by
  intro w
  have ht1 := triTop_spec hr hmin hf hk hka hk42 i hdi
  have ht2 := triTop_spec hr hmin hf hk hka hk42 (i + 1) hdi1
  rw [add_sub_cancel_right] at ht2
  have hmid := midDart_snd_eq_outDart_pred_snd hr hmin hf hk hka hk42 (i + 1) hdi1
  rw [add_sub_cancel_right] at hmid
  have hr1 : r (triTop r a k i).symm = (outDart r a k i).symm := ht1.2.2.2.2.1
  have hr2 : r (outDart r a k i).symm = (midDart r a k (i + 1)).symm := hmid.1
  have hr3 : r (midDart r a k (i + 1)).symm = triTop r a k (i + 1) := ht2.2.2.2.1
  have hfst_o : (outDart r a k i).symm.fst = w := rfl
  have hfst_t : (triTop r a k i).symm.fst = w := ht1.2.2.1
  have hsz_o : faceSize r (outDart r a k i).symm = 3 := ht1.2.2.2.2.2
  have hsz_m : faceSize r (midDart r a k (i + 1)).symm = 3 := by
    rw [← hr2, faceSize_r_of_symm, SimpleGraph.Dart.symm_symm, faceSize_outDart hka i]
    exact (vertF_deg4_spec hr hf hk hka hk42 i hdi).2.2.1
  have hsz_t2 : faceSize r (triTop r a k (i + 1)) = 3 := ht2.1
  refine ⟨?_, ?_, ?_⟩
  · intro hd3
    have hd3' : Nat.card (G.neighborSet (outDart r a k i).symm.fst) = 3 := hd3
    obtain ⟨hper, _, _, _, hcurv⟩ := curvature_eq_deg3 r hr (outDart r a k i).symm hd3'
    rw [hr2, hr3] at hper hcurv
    rw [hfst_o, hsz_o, hsz_m, hsz_t2] at hcurv
    have hsym_eq : (triTop r a k (i + 1)).symm = triTop r a k i := by
      have : (triTop r a k (i + 1)) = (triTop r a k i).symm := r.injective (hper.trans hr1.symm)
      have := congrArg SimpleGraph.Dart.symm this
      simpa using this
    refine ⟨by rw [hsym_eq, ht1.1], ?_⟩
    rw [hcurv]; norm_num
  · intro hd4
    have hd4' : Nat.card (G.neighborSet (triTop r a k i).symm.fst) = 4 := by rw [hfst_t]; exact hd4
    obtain ⟨hper, _, hcurv⟩ := curvature_eq_deg4 r hr (triTop r a k i).symm hd4'
    rw [hr1, hr2, hr3] at hper hcurv
    rw [hfst_t, hsz_o, hsz_m, hsz_t2] at hcurv
    have hfs : faceSize r (triTop r a k (i + 1)).symm = faceSize r (triTop r a k i).symm := by
      rw [← faceSize_r_of_symm, hper]
    refine ⟨hper, hfs, ?_⟩
    rw [hcurv]; norm_num; ring
  · intro hd5
    have hd5' : Nat.card (G.neighborSet (triTop r a k i).symm.fst) = 5 := by rw [hfst_t]; exact hd5
    obtain ⟨_, _, hcurv⟩ := curvature_eq_deg5 r hr (triTop r a k i).symm hd5'
    rw [hr1, hr2, hr3, hfst_t, hsz_o, hsz_m, hsz_t2, faceSize_r_of_symm] at hcurv
    have hcurv' : curvature r w = -1 / 2 + (faceSize r (triTop r a k i).symm : ℚ)⁻¹ +
        (faceSize r (triTop r a k (i + 1)).symm : ℚ)⁻¹ := by
      rw [hcurv]; ring
    set f1 := faceSize r (triTop r a k i).symm
    set f2 := faceSize r (triTop r a k (i + 1)).symm
    have hf1 : 3 ≤ f1 := hf _
    have hf2 : 3 ≤ f2 := hf _
    have hi1 : (f1 : ℚ)⁻¹ ≤ 1 / 3 := inv_faceSize_le_third r hf _
    have hi2 : (f2 : ℚ)⁻¹ ≤ 1 / 3 := inv_faceSize_le_third r hf _
    have hpos := hk w
    have hf2_le5 : f2 ≤ 5 := by
      by_contra hgt
      have h6 : (6 : ℚ) ≤ f2 := by exact_mod_cast (show 6 ≤ f2 by omega)
      have : (f2 : ℚ)⁻¹ ≤ 1 / 6 := by rw [one_div]; exact inv_anti₀ (by norm_num) h6
      linarith
    have hf1_le5 : f1 ≤ 5 := by
      by_contra hgt
      have h6 : (6 : ℚ) ≤ f1 := by exact_mod_cast (show 6 ≤ f1 by omega)
      have : (f1 : ℚ)⁻¹ ≤ 1 / 6 := by rw [one_div]; exact inv_anti₀ (by norm_num) h6
      linarith
    refine ⟨hf2_le5, ?_⟩
    interval_cases f1 <;> interval_cases f2 <;> norm_num at hcurv' hpos ⊢ <;> linarith

private lemma tri_propagate (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) (i : ZMod k)
    (hdi : Nat.card (G.neighborSet (vertF r a k i)) = 4)
    (hdi1 : Nat.card (G.neighborSet (vertF r a k (i + 1))) = 4)
    (hb : faceSize r (triTop r a k i).symm ≤ 11) :
    faceSize r (triTop r a k (i + 1)).symm ≤ 11 ∧
    (1 / 30 : ℚ) ≤ curvature r (outDart r a k i).snd := by
  obtain ⟨h3, h4, h5⟩ := tri_internal_step hr hmin hf hk hka hk42 i hdi hdi1
  have hge3 : 3 ≤ Nat.card (G.neighborSet (outDart r a k i).snd) := hmin _
  have hle5 : Nat.card (G.neighborSet (outDart r a k i).snd) ≤ 5 := deg_le_five r hf hk _
  have hcases : Nat.card (G.neighborSet (outDart r a k i).snd) = 3 ∨
      Nat.card (G.neighborSet (outDart r a k i).snd) = 4 ∨
      Nat.card (G.neighborSet (outDart r a k i).snd) = 5 := by omega
  rcases hcases with hd3 | hd4 | hd5
  · obtain ⟨hfs, hc⟩ := h3 hd3; exact ⟨by omega, hc⟩
  · obtain ⟨_, hfs, hcurv⟩ := h4 hd4
    refine ⟨by omega, ?_⟩
    rw [hcurv]
    have hpos : (0 : ℚ) < faceSize r (triTop r a k i).symm := by
      exact_mod_cast (show 0 < faceSize r (triTop r a k i).symm by have := hf (triTop r a k i).symm; omega)
    have hle11 : (faceSize r (triTop r a k i).symm : ℚ) ≤ 11 := by exact_mod_cast hb
    have h1 : (1 / 11 : ℚ) ≤ (faceSize r (triTop r a k i).symm : ℚ)⁻¹ := by
      rw [one_div]; exact inv_anti₀ hpos hle11
    linarith
  · obtain ⟨hle5', hc⟩ := h5 hd5; exact ⟨by omega, hc⟩

private lemma tri_start_bound (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) (i : ZMod k)
    (hdprev : Nat.card (G.neighborSet (vertF r a k (i - 1))) = 3)
    (hdi : Nat.card (G.neighborSet (vertF r a k i)) = 4) :
    faceSize r (triTop r a k i).symm ≤ 11 := by
  have hk0 : 0 < k := by omega
  have ht := triTop_spec hr hmin hf hk hka hk42 i hdi
  have hmid := midDart_snd_eq_outDart_pred_snd hr hmin hf hk hka hk42 i hdi
  let w := (outDart r a k (i - 1)).snd
  have hr1 : r (outDart r a k (i - 1)).symm = (midDart r a k i).symm := hmid.1
  have hr2 : r (midDart r a k i).symm = triTop r a k i := ht.2.2.2.1
  have hsz_m : faceSize r (midDart r a k i).symm = 3 := by
    rw [← hr1, faceSize_r_of_symm, SimpleGraph.Dart.symm_symm, faceSize_outDart hka (i - 1)]
    exact (vertF_deg4_spec hr hf hk hka hk42 i hdi).2.1
  have hsz_t : faceSize r (triTop r a k i) = 3 := ht.1
  have hsz_o : faceSize r (outDart r a k (i - 1)).symm = sideSize r a k (i - 2) := by
    have := faceSize_outDart_symm hr hmin hf hk hka hk42 (i - 1)
    rwa [sub_sub, show (1 : ZMod k) + 1 = 2 by ring] at this
  have hs_le6 : sideSize r a k (i - 2) ≤ 6 := sideSize_le_six hr hmin hf hk hka hk42 (i - 2)
  have hs_ge3 : 3 ≤ sideSize r a k (i - 2) := hf _
  have hge3 : 3 ≤ Nat.card (G.neighborSet w) := hmin w
  have hle5 : Nat.card (G.neighborSet w) ≤ 5 := deg_le_five r hf hk w
  by_cases hs3 : sideSize r a k (i - 2) = 3
  · -- `A_{i-2}` is a triangle, so `g := outDart (i - 2)` gives a 4th dart `g.symm` at `w`!
    let g := outDart r a k (i - 2)
    have hs3' : sideSize r a k ((i - 1) - 1) = 3 := by
      rwa [sub_sub, show (1 : ZMod k) + 1 = 2 by ring]
    have h3 := (face_period_three r hs3').2
    have hp1 : faceSuccessor r (dartF r a k ((i - 1) - 1)).symm = g := by
      simp only [faceSuccessor_apply, SimpleGraph.Dart.symm_symm, g, outDart]
      rw [sub_sub, show (1 : ZMod k) + 1 = 2 by ring]
    rw [hp1, (r_inv_dartF_pred_symm hr hmin hf hk hka hk42 (i - 1)).1 hdprev] at h3
    have hrg : r g.symm = (outDart r a k (i - 1)).symm := h3
    have hfst_g : g.symm.fst = w := by rw [← r_fst r hr, hrg]; rfl
    have hsz_g : faceSize r g.symm ≤ 6 := by
      rw [← faceSize_r_of_symm]
      apply outer_dart_size_le_six hr hmin hf hk hka hk42 (i - 2) (r g)
      · rw [r_fst r hr, outDart_fst hr]
      · intro heq
        have h1 : g = (dartF r a k (i - 2 - 1)).symm := by
          apply r.injective
          rw [heq, r_dartF_pred_symm hka hk0 (i - 2)]
        exact (r_out_ne_dartF hr hmin hka hk0 (i - 2)).2 h1
    have hdeg_ge4 : 4 ≤ Nat.card (G.neighborSet w) := by
      by_contra hlt
      have hd3 : Nat.card (G.neighborSet g.symm.fst) = 3 := by rw [hfst_g]; omega
      obtain ⟨hper, _, _, _, _⟩ := curvature_eq_deg3 r hr g.symm hd3
      rw [hrg, hr1] at hper
      have heq : triTop r a k i = g.symm := hr2.symm.trans hper
      have hsnd := congrArg (fun d : G.Dart => d.snd) heq
      rw [ht.2.2.1] at hsnd
      change (outDart r a k i).snd = g.fst at hsnd
      rw [outDart_fst hr] at hsnd
      exact outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 i ⟨i - 2, hsnd.symm⟩
    have h45 : Nat.card (G.neighborSet w) = 4 ∨ Nat.card (G.neighborSet w) = 5 := by omega
    rcases h45 with hd4 | hd5
    · have hd4' : Nat.card (G.neighborSet g.symm.fst) = 4 := by rw [hfst_g]; exact hd4
      obtain ⟨hper, _, _⟩ := curvature_eq_deg4 r hr g.symm hd4'
      rw [hrg, hr1, hr2] at hper
      rw [← faceSize_r_of_symm, hper]; omega
    · have hd5' : Nat.card (G.neighborSet g.symm.fst) = 5 := by rw [hfst_g]; exact hd5
      obtain ⟨_, _, hcurv⟩ := curvature_eq_deg5 r hr g.symm hd5'
      rw [hrg, hr1, hr2, hfst_g, hsz_o, hs3, hsz_m, hsz_t, faceSize_r_of_symm] at hcurv
      have hi_g : (faceSize r g.symm : ℚ)⁻¹ ≤ 1 / 3 := inv_faceSize_le_third r hf _
      have hpos := hk w
      by_contra hgt
      have h12 : (12 : ℚ) ≤ faceSize r (triTop r a k i).symm := by
        exact_mod_cast (show 12 ≤ faceSize r (triTop r a k i).symm by omega)
      have hi_b : (faceSize r (triTop r a k i).symm : ℚ)⁻¹ ≤ 1 / 12 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) h12
      linarith
  · -- `sideSize (i - 2) ∈ {4, 5, 6}`
    have hs4 : 4 ≤ sideSize r a k (i - 2) := by omega
    have hi_o : (faceSize r (outDart r a k (i - 1)).symm : ℚ)⁻¹ ≤ 1 / 4 := by
      rw [hsz_o, one_div]
      exact inv_anti₀ (by norm_num) (by exact_mod_cast hs4)
    have h345 : Nat.card (G.neighborSet w) = 3 ∨
        Nat.card (G.neighborSet w) = 4 ∨ Nat.card (G.neighborSet w) = 5 := by omega
    rcases h345 with hd3 | hd4 | hd5
    · have hd3' : Nat.card (G.neighborSet (outDart r a k (i - 1)).symm.fst) = 3 := hd3
      obtain ⟨hper, _, _, _, _⟩ := curvature_eq_deg3 r hr (outDart r a k (i - 1)).symm hd3'
      rw [hr1, hr2] at hper
      rw [← faceSize_r_of_symm, hper, hsz_o]; omega
    · have hd4' : Nat.card (G.neighborSet (outDart r a k (i - 1)).symm.fst) = 4 := hd4
      obtain ⟨_, _, hcurv⟩ := curvature_eq_deg4 r hr (outDart r a k (i - 1)).symm hd4'
      rw [hr1, hr2, hsz_m, hsz_t, faceSize_r_of_symm] at hcurv
      change curvature r w = _ at hcurv
      have hpos := hk w
      by_contra hgt
      have h12 : (12 : ℚ) ≤ faceSize r (triTop r a k i).symm := by
        exact_mod_cast (show 12 ≤ faceSize r (triTop r a k i).symm by omega)
      have hi_b : (faceSize r (triTop r a k i).symm : ℚ)⁻¹ ≤ 1 / 12 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) h12
      norm_num at hcurv; linarith
    · have hd5' : Nat.card (G.neighborSet (outDart r a k (i - 1)).symm.fst) = 5 := hd5
      obtain ⟨_, _, hcurv⟩ := curvature_eq_deg5 r hr (outDart r a k (i - 1)).symm hd5'
      rw [hr1, hr2, hsz_m, hsz_t, faceSize_r_of_symm] at hcurv
      change curvature r w = _ at hcurv
      have hi_x : (faceSize r (r (r (triTop r a k i))) : ℚ)⁻¹ ≤ 1 / 3 := inv_faceSize_le_third r hf _
      have hpos := hk w
      by_contra hgt
      have h12 : (12 : ℚ) ≤ faceSize r (triTop r a k i).symm := by
        exact_mod_cast (show 12 ≤ faceSize r (triTop r a k i).symm by omega)
      have hi_b : (faceSize r (triTop r a k i).symm : ℚ)⁻¹ ≤ 1 / 12 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) h12
      norm_num at hcurv; linarith

private lemma tri_w_ne (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) {i j : ZMod k} (hne : i ≠ j)
    (hdi : Nat.card (G.neighborSet (vertF r a k i)) = 4)
    (hdi1 : Nat.card (G.neighborSet (vertF r a k (i + 1))) = 4)
    (hdj : Nat.card (G.neighborSet (vertF r a k j)) = 4)
    (hdj1 : Nat.card (G.neighborSet (vertF r a k (j + 1))) = 4) :
    (outDart r a k i).snd ≠ (outDart r a k j).snd := by
  classical
  intro heq
  have hti2 := triTop_spec hr hmin hf hk hka hk42 (i + 1) hdi1
  have htj2 := triTop_spec hr hmin hf hk hka hk42 (j + 1) hdj1
  rw [add_sub_cancel_right] at hti2 htj2
  have hmidi := midDart_snd_eq_outDart_pred_snd hr hmin hf hk hka hk42 (i + 1) hdi1
  have hmidj := midDart_snd_eq_outDart_pred_snd hr hmin hf hk hka hk42 (j + 1) hdj1
  rw [add_sub_cancel_right] at hmidi hmidj
  let A : Finset G.Dart := {(outDart r a k i).symm, (midDart r a k (i + 1)).symm, triTop r a k (i + 1)}
  let B : Finset G.Dart := {(outDart r a k j).symm, (midDart r a k (j + 1)).symm, triTop r a k (j + 1)}
  have hA3 : A.card = 3 := by
    have h12 : (outDart r a k i).symm ≠ (midDart r a k (i + 1)).symm := by
      intro h
      have := congrArg (fun d : G.Dart => d.snd) h
      change (outDart r a k i).fst = (midDart r a k (i + 1)).fst at this
      rw [outDart_fst hr, midDart_fst hr] at this
      have := vertF_inj hr hmin hf hk hka hk42 this
      have h10 : (1 : ZMod k) = 0 := by linear_combination -this
      have : NeZero k := ⟨by omega⟩
      have hv := congrArg ZMod.val h10
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv; omega
    have h13 : (outDart r a k i).symm ≠ triTop r a k (i + 1) := by
      intro h
      have := congrArg (fun d : G.Dart => d.snd) h
      change (outDart r a k i).fst = (triTop r a k (i + 1)).snd at this
      rw [outDart_fst hr, hti2.2.2.1] at this
      exact outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 (i + 1) ⟨i, this⟩
    have h23 : (midDart r a k (i + 1)).symm ≠ triTop r a k (i + 1) := by
      intro h
      have := congrArg (fun d : G.Dart => d.snd) h
      change (midDart r a k (i + 1)).fst = (triTop r a k (i + 1)).snd at this
      rw [midDart_fst hr, hti2.2.2.1] at this
      exact outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 (i + 1) ⟨i + 1, this⟩
    simp only [A]
    rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
    simp [h12, h13]
  have hB3 : B.card = 3 := by
    have h12 : (outDart r a k j).symm ≠ (midDart r a k (j + 1)).symm := by
      intro h
      have := congrArg (fun d : G.Dart => d.snd) h
      change (outDart r a k j).fst = (midDart r a k (j + 1)).fst at this
      rw [outDart_fst hr, midDart_fst hr] at this
      have := vertF_inj hr hmin hf hk hka hk42 this
      have h10 : (1 : ZMod k) = 0 := by linear_combination -this
      have : NeZero k := ⟨by omega⟩
      have hv := congrArg ZMod.val h10
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv; omega
    have h13 : (outDart r a k j).symm ≠ triTop r a k (j + 1) := by
      intro h
      have := congrArg (fun d : G.Dart => d.snd) h
      change (outDart r a k j).fst = (triTop r a k (j + 1)).snd at this
      rw [outDart_fst hr, htj2.2.2.1] at this
      exact outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 (j + 1) ⟨j, this⟩
    have h23 : (midDart r a k (j + 1)).symm ≠ triTop r a k (j + 1) := by
      intro h
      have := congrArg (fun d : G.Dart => d.snd) h
      change (midDart r a k (j + 1)).fst = (triTop r a k (j + 1)).snd at this
      rw [midDart_fst hr, htj2.2.2.1] at this
      exact outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 (j + 1) ⟨j + 1, this⟩
    simp only [B]
    rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
    simp [h12, h13]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, B, Finset.mem_insert, Finset.mem_singleton] at hxA hxB
    rcases hxA with rfl | rfl | rfl <;> rcases hxB with h | h | h
    · have := congrArg (fun d : G.Dart => d.snd) h
      change (outDart r a k i).fst = (outDart r a k j).fst at this
      rw [outDart_fst hr, outDart_fst hr] at this
      exact hne (vertF_inj hr hmin hf hk hka hk42 this)
    · have h1 := congrArg (fun d : G.Dart => d.snd) h
      change (outDart r a k i).fst = (midDart r a k (j + 1)).fst at h1
      rw [outDart_fst hr, midDart_fst hr] at h1
      have hij : i = j + 1 := vertF_inj hr hmin hf hk hka hk42 h1
      rw [← hij] at h
      have hsym : outDart r a k i = midDart r a k i := by
        have := congrArg SimpleGraph.Dart.symm h; simpa using this
      have hd4' : Nat.card (G.neighborSet (outDart r a k i).fst) = 4 := by
        rw [outDart_fst hr]; exact hdi
      obtain ⟨_, hnodup, _⟩ := curvature_eq_deg4 r hr (outDart r a k i) hd4'
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnodup
      exact hnodup.1.1 hsym
    · have := congrArg (fun d : G.Dart => d.snd) h
      change (outDart r a k i).fst = (triTop r a k (j + 1)).snd at this
      rw [outDart_fst hr, htj2.2.2.1] at this
      exact outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 (j + 1) ⟨i, this⟩
    · have h1 := congrArg (fun d : G.Dart => d.snd) h
      change (midDart r a k (i + 1)).fst = (outDart r a k j).fst at h1
      rw [midDart_fst hr, outDart_fst hr] at h1
      have hij : i + 1 = j := vertF_inj hr hmin hf hk hka hk42 h1
      rw [hij] at h
      have hsym : midDart r a k j = outDart r a k j := by
        have := congrArg SimpleGraph.Dart.symm h; simpa using this
      have hd4' : Nat.card (G.neighborSet (outDart r a k j).fst) = 4 := by
        rw [outDart_fst hr]; exact hdj
      obtain ⟨_, hnodup, _⟩ := curvature_eq_deg4 r hr (outDart r a k j) hd4'
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnodup
      exact hnodup.1.1 hsym.symm
    · have := congrArg (fun d : G.Dart => d.snd) h
      change (midDart r a k (i + 1)).fst = (midDart r a k (j + 1)).fst at this
      rw [midDart_fst hr, midDart_fst hr] at this
      have := vertF_inj hr hmin hf hk hka hk42 this
      exact hne (by linear_combination this)
    · have := congrArg (fun d : G.Dart => d.snd) h
      change (midDart r a k (i + 1)).fst = (triTop r a k (j + 1)).snd at this
      rw [midDart_fst hr, htj2.2.2.1] at this
      exact outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 (j + 1) ⟨i + 1, this⟩
    · have := congrArg (fun d : G.Dart => d.snd) h
      change (triTop r a k (i + 1)).snd = (outDart r a k j).fst at this
      rw [hti2.2.2.1, outDart_fst hr] at this
      exact outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 (i + 1) ⟨j, this.symm⟩
    · have := congrArg (fun d : G.Dart => d.snd) h
      change (triTop r a k (i + 1)).snd = (midDart r a k (j + 1)).fst at this
      rw [hti2.2.2.1, midDart_fst hr] at this
      exact outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 (i + 1) ⟨j + 1, this.symm⟩
    · have h2 : (midDart r a k (i + 1)).symm = (midDart r a k (j + 1)).symm :=
        r.injective (hti2.2.2.2.1.trans (h.trans htj2.2.2.2.1.symm))
      have := congrArg (fun d : G.Dart => d.snd) h2
      change (midDart r a k (i + 1)).fst = (midDart r a k (j + 1)).fst at this
      rw [midDart_fst hr, midDart_fst hr] at this
      have := vertF_inj hr hmin hf hk hka hk42 this
      exact hne (by linear_combination this)
  have hsub : A ∪ B ⊆ Finset.univ.filter (fun d : G.Dart => d.fst = (outDart r a k i).snd) := by
    intro x hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ x, ?_⟩
    simp only [Finset.mem_union, A, B, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (rfl | rfl | rfl) | (rfl | rfl | rfl)
    · rfl
    · exact hmidi.2
    · exact hti2.2.1
    · exact heq.symm
    · exact hmidj.2.trans heq.symm
    · exact htj2.2.1.trans heq.symm
  have hcard6 : 6 ≤ Nat.card (G.neighborSet (outDart r a k i).snd) := by
    rw [← card_darts_fst]
    calc 6 = A.card + B.card := by omega
      _ = (A ∪ B).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hle5 := deg_le_five r hf hk (outDart r a k i).snd
  omega

private lemma closed_subset_eq_univ (hconn : G.Connected) {S : Set (Fin n)}
    (hne : S.Nonempty) (hclosed : ∀ v ∈ S, ∀ w, G.Adj v w → w ∈ S) :
    ∀ x : Fin n, x ∈ S := by
  obtain ⟨v0, hv0⟩ := hne
  intro x
  have hreach := hconn v0 x
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => exact hv0
  | cons hadj _ ih =>
    exact ih (hclosed _ hv0 _ hadj)

private lemma neighbors_eq_of_card {v : Fin n} (S : Finset (Fin n))
    (hcard : Nat.card (G.neighborSet v) = S.card)
    (hsub : ∀ w ∈ S, G.Adj v w) :
    ∀ w, G.Adj v w ↔ w ∈ S := by
  classical
  let N := Finset.univ.filter (fun w => G.Adj v w)
  have hSN : S ⊆ N := fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ w, hsub w hw⟩
  have hNcard : N.card = Nat.card (G.neighborSet v) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  have hEq : S = N := Finset.eq_of_subset_of_card_le hSN (by omega)
  intro w
  rw [hEq]
  simp [N]

private lemma fin_sub_val_ite {M : ℕ} (a b : Fin M) :
    (b - a).val = if a.val ≤ b.val then b.val - a.val else b.val + M - a.val := by
  rw [Fin.val_sub]
  have ha := a.isLt; have hb := b.isLt
  split_ifs with h
  · have h1 : M - a.val + b.val = (b.val - a.val) + M := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have h1 : M - a.val + b.val = b.val + M - a.val := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega)]

private lemma no_all_quads (hp : IsPCC G) (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k)
    (hall : ∀ i : ZMod k, sideSize r a k i = 4) : False := by
  classical
  have hk0 : 0 < k := by omega
  have : NeZero k := ⟨by omega⟩
  have hmin := hp.2.1
  let v := vertF r a k
  let u : ZMod k → Fin n := fun i => (outDart r a k i).snd
  have hv_inj : Function.Injective v := vertF_inj hr hmin hf hk hka hk42
  have hu_inj : Function.Injective u := by
    intro i j hij
    by_contra hne
    exact quad_u_ne hr hmin hf hk hka hk42 hne (hall (i - 1)) (hall i) (hall (j - 1)) (hall j) hij
  have hu_not_v : ∀ i j : ZMod k, u i ≠ v j := fun i j h =>
    outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 i ⟨j, h.symm⟩
  have hdeg_v : ∀ i : ZMod k, Nat.card (G.neighborSet (v i)) = 3 := fun i =>
    deg_eq_three_of_side_ge_four hr hmin hf hk hka hk42 i (Or.inl (by rw [hall i]))
  have hcurv_v : ∀ i : ZMod k, curvature r (v i) = (k : ℚ)⁻¹ := by
    intro i
    obtain ⟨_, hcurv, _⟩ := vertF_deg3_spec hr hf hk hka hk42 i (hdeg_v i)
    rw [hall (i - 1), hall i] at hcurv
    linarith
  by_cases hall_u3 : ∀ i : ZMod k, Nat.card (G.neighborSet (u i)) = 3
  · -- Construct graph isomorphism `G ≃g (SimpleGraph.cycleGraph k).boxProd ⊤`
    have hkv : ∀ i : ZMod k, ∀ w, G.Adj (v i) w ↔ w = v (i - 1) ∨ w = v (i + 1) ∨ w = u i := by
      intro i
      have h12 : v (i - 1) ≠ v (i + 1) := by
        intro h
        have hij := hv_inj h
        have h2 : ((2 : ℕ) : ZMod k) = 0 := by
          have : (2 : ZMod k) = 0 := by linear_combination -hij
          simpa using this
        have hv := congrArg ZMod.val h2
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
      have h13 : v (i - 1) ≠ u i := (hu_not_v i (i - 1)).symm
      have h23 : v (i + 1) ≠ u i := (hu_not_v i (i + 1)).symm
      let S : Finset (Fin n) := {v (i - 1), v (i + 1), u i}
      have hScard : S.card = 3 := by
        simp only [S]
        rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
        simp [h12, h13]
      have hsub : ∀ w ∈ S, G.Adj (v i) w := by
        intro w hw
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · have hadj := (dartF r a k (i - 1)).adj
          rw [dartF_snd hr hka hk0 (i - 1), sub_add_cancel] at hadj
          exact hadj.symm
        · have hadj := (dartF r a k i).adj
          rw [dartF_snd hr hka hk0 i] at hadj
          exact hadj
        · have hadj := (outDart r a k i).adj
          rw [outDart_fst hr] at hadj
          exact hadj
      intro w
      rw [neighbors_eq_of_card S (by rw [hdeg_v i, hScard]) hsub]
      simp [S]
    have hku : ∀ i : ZMod k, ∀ w, G.Adj (u i) w ↔ w = u (i - 1) ∨ w = u (i + 1) ∨ w = v i := by
      intro i
      have h12 : u (i - 1) ≠ u (i + 1) := by
        intro h
        have hij := hu_inj h
        have h2 : ((2 : ℕ) : ZMod k) = 0 := by
          have : (2 : ZMod k) = 0 := by linear_combination -hij
          simpa using this
        have hv := congrArg ZMod.val h2
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
      have h13 : u (i - 1) ≠ v i := hu_not_v (i - 1) i
      have h23 : u (i + 1) ≠ v i := hu_not_v (i + 1) i
      let S : Finset (Fin n) := {u (i - 1), u (i + 1), v i}
      have hScard : S.card = 3 := by
        simp only [S]
        rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
        simp [h12, h13]
      have hsub : ∀ w ∈ S, G.Adj (u i) w := by
        intro w hw
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · have hq := quadTop_spec hr hmin hf hk hka hk42 (i - 1) (hall (i - 1))
          rw [sub_add_cancel] at hq
          have hadj := (quadTop r a k (i - 1)).adj
          rw [hq.2.1, hq.2.2.1] at hadj
          exact hadj.symm
        · have hq := quadTop_spec hr hmin hf hk hka hk42 i (hall i)
          have hadj := (quadTop r a k i).adj
          rw [hq.2.1, hq.2.2.1] at hadj
          exact hadj
        · have hadj := (outDart r a k i).adj
          rw [outDart_fst hr] at hadj
          exact hadj.symm
      intro w
      rw [neighbors_eq_of_card S (by rw [hall_u3 i, hScard]) hsub]
      simp [S]
    let f : Fin k × Fin 2 → Fin n := fun p =>
      if p.2 = 0 then v (p.1.val : ZMod k) else u (p.1.val : ZMod k)
    have hf0 : ∀ i : Fin k, f (i, 0) = v (i.val : ZMod k) := fun i => by simp [f]
    have hf1 : ∀ i : Fin k, f (i, 1) = u (i.val : ZMod k) := fun i => by simp [f]
    have hfin2 : ∀ b : Fin 2, b = 0 ∨ b = 1 := fun b => by
      fin_cases b
      · left; rfl
      · right; rfl
    have hf_inj : Function.Injective f := by
      rintro ⟨i1, b1⟩ ⟨i2, b2⟩ heq
      rcases hfin2 b1 with rfl | rfl <;> rcases hfin2 b2 with rfl | rfl
      · rw [hf0, hf0] at heq
        have h1 := hv_inj heq
        have hv1 := congrArg ZMod.val h1
        rw [ZMod.val_natCast_of_lt i1.isLt, ZMod.val_natCast_of_lt i2.isLt] at hv1
        exact Prod.ext (Fin.ext hv1) rfl
      · rw [hf0, hf1] at heq
        exact False.elim ((hu_not_v _ _).symm heq)
      · rw [hf1, hf0] at heq
        exact False.elim (hu_not_v _ _ heq)
      · rw [hf1, hf1] at heq
        have h1 := hu_inj heq
        have hv1 := congrArg ZMod.val h1
        rw [ZMod.val_natCast_of_lt i1.isLt, ZMod.val_natCast_of_lt i2.isLt] at hv1
        exact Prod.ext (Fin.ext hv1) rfl
    have hf_surj : Function.Surjective f := by
      have hv_mem : ∀ i : ZMod k, v i ∈ Set.range f := fun i =>
        ⟨(⟨i.val, i.val_lt⟩, 0), by rw [hf0, ZMod.natCast_zmod_val]⟩
      have hu_mem : ∀ i : ZMod k, u i ∈ Set.range f := fun i =>
        ⟨(⟨i.val, i.val_lt⟩, 1), by rw [hf1, ZMod.natCast_zmod_val]⟩
      intro x
      apply closed_subset_eq_univ hp.1 ⟨v 0, hv_mem 0⟩
      rintro _ ⟨⟨i, b⟩, rfl⟩ w hadj
      rcases hfin2 b with rfl | rfl
      · rw [hf0, hkv] at hadj
        rcases hadj with rfl | rfl | rfl
        · exact hv_mem _
        · exact hv_mem _
        · exact hu_mem _
      · rw [hf1, hku] at hadj
        rcases hadj with rfl | rfl | rfl
        · exact hu_mem _
        · exact hu_mem _
        · exact hv_mem _
    have hcycle : ∀ i j : Fin k,
        (SimpleGraph.cycleGraph k).Adj i j ↔
        (j.val : ZMod k) = (i.val : ZMod k) - 1 ∨ (j.val : ZMod k) = (i.val : ZMod k) + 1 := by
      have hcast : ∀ (m : ℕ) (a b : Fin (m + 2)),
          (a - b = (1 : Fin (m + 2)) ↔ (a.val : ZMod (m + 2)) - (b.val : ZMod (m + 2)) = 1) := by
        intro m a b
        have : NeZero (m + 2) := ⟨by omega⟩
        constructor
        · intro h
          have hv : (a - b).val = (1 : Fin (m + 2)).val := congrArg Fin.val h
          rw [fin_sub_val_ite b a] at hv
          have h1 : (1 : Fin (m + 2)).val = 1 := by
            change 1 % (m + 2) = 1
            exact Nat.mod_eq_of_lt (by omega)
          rw [h1] at hv
          split_ifs at hv with hle
          · have ha : a.val = b.val + 1 := by omega
            rw [ha]; push_cast; ring
          · have ha : a.val + (m + 2) = b.val + 1 := by omega
            have hq : ((a.val + (m + 2) : ℕ) : ZMod (m + 2)) = ((b.val + 1 : ℕ) : ZMod (m + 2)) :=
              congrArg Nat.cast ha
            push_cast at hq
            have h0 : ((m + 2 : ℕ) : ZMod (m + 2)) = 0 := ZMod.natCast_self (m + 2)
            push_cast at h0
            linear_combination hq - h0
        · intro h
          have heq : (a.val : ZMod (m + 2)) = (b.val : ZMod (m + 2)) + 1 := by linear_combination h
          have hval := congrArg ZMod.val heq
          have hone : (1 : ZMod (m + 2)).val = 1 := by
            rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
          rw [ZMod.val_natCast_of_lt a.isLt, ZMod.val_add, ZMod.val_natCast_of_lt b.isLt, hone] at hval
          ext
          rw [fin_sub_val_ite b a]
          have h1 : (1 : Fin (m + 2)).val = 1 := by
            change 1 % (m + 2) = 1
            exact Nat.mod_eq_of_lt (by omega)
          rw [h1]
          by_cases hlt : b.val + 1 < m + 2
          · rw [Nat.mod_eq_of_lt hlt] at hval
            have : b.val ≤ a.val := by omega
            rw [if_pos this]; omega
          · have hb : b.val = m + 1 := by have := b.isLt; omega
            have hbm : b.val + 1 = m + 2 := by omega
            rw [hbm, Nat.mod_self] at hval
            have : ¬ b.val ≤ a.val := by omega
            rw [if_neg this]; omega
      have hgen : ∀ (m : ℕ) (i j : Fin (m + 2)),
          (SimpleGraph.cycleGraph (m + 2)).Adj i j ↔
          (j.val : ZMod (m + 2)) = (i.val : ZMod (m + 2)) - 1 ∨
          (j.val : ZMod (m + 2)) = (i.val : ZMod (m + 2)) + 1 := by
        intro m i j
        rw [SimpleGraph.cycleGraph_adj, hcast m i j, hcast m j i]
        constructor
        · rintro (h | h)
          · left; linear_combination -h
          · right; linear_combination h
        · rintro (h | h)
          · left; linear_combination -h
          · right; linear_combination h
      intro i j
      have hkm' : k = (k - 2) + 2 := by omega
      revert i j
      rw [hkm']
      exact hgen (k - 2)
    have hprism_adj : ∀ p q : Fin k × Fin 2,
        ((SimpleGraph.cycleGraph k).boxProd (⊤ : SimpleGraph (Fin 2))).Adj p q ↔
        G.Adj (f p) (f q) := by
      rintro ⟨i1, b1⟩ ⟨i2, b2⟩
      simp only [SimpleGraph.boxProd_adj, SimpleGraph.top_adj]
      rcases hfin2 b1 with rfl | rfl <;> rcases hfin2 b2 with rfl | rfl
      · rw [hf0, hf0, hkv, hcycle]
        have hne : v (i2.val : ZMod k) ≠ u (i1.val : ZMod k) := (hu_not_v _ _).symm
        simp [hne, hv_inj.eq_iff]
      · rw [hf0, hf1, hkv]
        have h1 : u (i2.val : ZMod k) ≠ v ((i1.val : ZMod k) - 1) := hu_not_v _ _
        have h2 : u (i2.val : ZMod k) ≠ v ((i1.val : ZMod k) + 1) := hu_not_v _ _
        simp only [h1, h2, false_or, hu_inj.eq_iff, ne_eq, zero_ne_one, and_false, false_or,
          not_false_eq_true, true_and]
        constructor
        · rintro rfl; rfl
        · intro h
          have hv := congrArg ZMod.val h
          rw [ZMod.val_natCast_of_lt i2.isLt, ZMod.val_natCast_of_lt i1.isLt] at hv
          exact Fin.ext hv.symm
      · rw [hf1, hf0, hku]
        have h1 : v (i2.val : ZMod k) ≠ u ((i1.val : ZMod k) - 1) := (hu_not_v _ _).symm
        have h2 : v (i2.val : ZMod k) ≠ u ((i1.val : ZMod k) + 1) := (hu_not_v _ _).symm
        simp only [h1, h2, false_or, hv_inj.eq_iff, ne_eq, one_ne_zero, and_false, false_or,
          not_false_eq_true, true_and]
        constructor
        · rintro rfl; rfl
        · intro h
          have hv := congrArg ZMod.val h
          rw [ZMod.val_natCast_of_lt i2.isLt, ZMod.val_natCast_of_lt i1.isLt] at hv
          exact Fin.ext hv.symm
      · rw [hf1, hf1, hku, hcycle]
        have hne : u (i2.val : ZMod k) ≠ v (i1.val : ZMod k) := hu_not_v _ _
        simp [hne, hu_inj.eq_iff]
    let eIso : ((SimpleGraph.cycleGraph k).boxProd (⊤ : SimpleGraph (Fin 2))) ≃g G :=
      { toEquiv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
        map_rel_iff' := fun {p q} => (hprism_adj p q).symm }
    exact (hp.2.2.1 k (by omega)).1 ⟨eIso.symm⟩
  · -- Some `u i0` has degree 4; propagate around the entire `k`-cycle!
    push Not at hall_u3
    obtain ⟨i0, hi0_ne3⟩ := hall_u3
    obtain ⟨h34, _, h4⟩ := quad_internal_step hr hmin hf hk hka hk42 i0 (hall (i0 - 1)) (hall i0)
    have hi0_4 : Nat.card (G.neighborSet (u i0)) = 4 := h34.resolve_left hi0_ne3
    obtain ⟨hb0, hc0⟩ := h4 hi0_4
    have hprop : ∀ t : ℕ, faceSize r (quadTop r a k (i0 + (t : ZMod k))).symm ≤ 11 ∧
        (1 / 30 : ℚ) ≤ curvature r (u (i0 + (t : ZMod k))) := by
      intro t
      induction t with
      | zero => exact ⟨by simpa using (show faceSize r (quadTop r a k i0).symm ≤ 11 by omega), by simpa using hc0⟩
      | succ t ih =>
        have hstep := quad_propagate hr hmin hf hk hka hk42 (i0 + (t : ZMod k) + 1)
          (hall _) (hall _) (by simpa [add_sub_cancel_right] using ih.1)
        simpa [Nat.cast_add, add_assoc] using hstep
    have hu_curv : ∀ j : ZMod k, (1 / 30 : ℚ) ≤ curvature r (u j) := by
      intro j
      have h := (hprop (j - i0).val).2
      rw [ZMod.natCast_zmod_val, add_sub_cancel] at h
      exact h
    let V0 : Finset (Fin n) := Finset.univ.image v
    let U0 : Finset (Fin n) := Finset.univ.image u
    have hdisj : Disjoint V0 U0 := by
      rw [Finset.disjoint_left]
      intro x hxV hxU
      simp only [V0, U0, Finset.mem_image, Finset.mem_univ, true_and] at hxV hxU
      obtain ⟨i, rfl⟩ := hxV
      obtain ⟨j, hj⟩ := hxU
      exact hu_not_v j i hj
    have hsum_V0 : ∑ x ∈ V0, curvature r x = 1 := by
      rw [Finset.sum_image (fun i _ j _ h => hv_inj h)]
      simp_rw [hcurv_v]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      have hkpos : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      field_simp [hkpos]
    have hsum_U0 : (k : ℚ) / 30 ≤ ∑ x ∈ U0, curvature r x := by
      rw [Finset.sum_image (fun i _ j _ h => hu_inj h)]
      calc (k : ℚ) / 30 = ∑ _j : ZMod k, (1 / 30 : ℚ) := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring
        _ ≤ ∑ j : ZMod k, curvature r (u j) := Finset.sum_le_sum (fun j _ => hu_curv j)
    have hgb := gaussBonnet G r he
    have hsub : ∑ x ∈ V0 ∪ U0, curvature r x ≤ ∑ x : Fin n, curvature r x :=
      Finset.sum_le_univ_sum_of_nonneg (fun x => le_of_lt (hk x))
    rw [Finset.sum_union hdisj, hsum_V0, hgb] at hsub
    have hkq : (42 : ℚ) ≤ k := by exact_mod_cast hk42
    linarith

private lemma no_all_deg4 (hp : IsPCC G) (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k)
    (hall : ∀ i : ZMod k, Nat.card (G.neighborSet (vertF r a k i)) = 4) : False := by
  classical
  have hk0 : 0 < k := by omega
  have : NeZero k := ⟨by omega⟩
  have hmin := hp.2.1
  let v := vertF r a k
  let w : ZMod k → Fin n := fun i => (outDart r a k i).snd
  have hv_inj : Function.Injective v := vertF_inj hr hmin hf hk hka hk42
  have hw_inj : Function.Injective w := by
    intro i j hij
    by_contra hne
    exact tri_w_ne hr hmin hf hk hka hk42 hne (hall i) (hall (i + 1)) (hall j) (hall (j + 1)) hij
  have hw_not_v : ∀ i j : ZMod k, w i ≠ v j := fun i j h =>
    outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 i ⟨j, h.symm⟩
  have hcurv_v : ∀ i : ZMod k, curvature r (v i) = (k : ℚ)⁻¹ := fun i =>
    (vertF_deg4_spec hr hf hk hka hk42 i (hall i)).2.2.2.2
  by_cases hall_w4 : ∀ i : ZMod k, Nat.card (G.neighborSet (w i)) = 4
  · -- Construct graph isomorphism `G ≃g antiprismGraph k`
    have hkv : ∀ i : ZMod k, ∀ x, G.Adj (v i) x ↔
        x = v (i - 1) ∨ x = v (i + 1) ∨ x = w (i - 1) ∨ x = w i := by
      intro i
      have h12 : v (i - 1) ≠ v (i + 1) := by
        intro h
        have hij := hv_inj h
        have h2 : ((2 : ℕ) : ZMod k) = 0 := by
          have : (2 : ZMod k) = 0 := by linear_combination -hij
          simpa using this
        have hv := congrArg ZMod.val h2
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
      have h34 : w (i - 1) ≠ w i := by
        intro h
        have hij := hw_inj h
        have h1 : ((1 : ℕ) : ZMod k) = 0 := by
          have : (1 : ZMod k) = 0 := by linear_combination -hij
          simpa using this
        have hv := congrArg ZMod.val h1
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
      let S : Finset (Fin n) := {v (i - 1), v (i + 1), w (i - 1), w i}
      have hScard : S.card = 4 := by
        simp only [S]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h34]
        · simp [(hw_not_v _ _).symm]
        · simp [h12, (hw_not_v _ _).symm]
      have hsub : ∀ x ∈ S, G.Adj (v i) x := by
        intro x hx
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · have hadj := (dartF r a k (i - 1)).adj
          rw [dartF_snd hr hka hk0 (i - 1), sub_add_cancel] at hadj
          exact hadj.symm
        · have hadj := (dartF r a k i).adj
          rw [dartF_snd hr hka hk0 i] at hadj
          exact hadj
        · have hadj := (midDart r a k i).adj
          rw [midDart_fst hr, (midDart_snd_eq_outDart_pred_snd hr hmin hf hk hka hk42 i (hall i)).2] at hadj
          exact hadj
        · have hadj := (outDart r a k i).adj
          rw [outDart_fst hr] at hadj
          exact hadj
      intro x
      rw [neighbors_eq_of_card S (by rw [hall i, hScard]) hsub]
      simp [S]
    have hkw : ∀ i : ZMod k, ∀ x, G.Adj (w i) x ↔
        x = w (i - 1) ∨ x = w (i + 1) ∨ x = v i ∨ x = v (i + 1) := by
      intro i
      have h12 : w (i - 1) ≠ w (i + 1) := by
        intro h
        have hij := hw_inj h
        have h2 : ((2 : ℕ) : ZMod k) = 0 := by
          have : (2 : ZMod k) = 0 := by linear_combination -hij
          simpa using this
        have hv := congrArg ZMod.val h2
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
      have h34 : v i ≠ v (i + 1) := by
        intro h
        have hij := hv_inj h
        have h1 : ((1 : ℕ) : ZMod k) = 0 := by
          have : (1 : ZMod k) = 0 := by linear_combination -hij
          simpa using this
        have hv := congrArg ZMod.val h1
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
      let S : Finset (Fin n) := {w (i - 1), w (i + 1), v i, v (i + 1)}
      have hScard : S.card = 4 := by
        simp only [S]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h34]
        · simp [hw_not_v]
        · simp [h12, hw_not_v]
      have hsub : ∀ x ∈ S, G.Adj (w i) x := by
        intro x hx
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · have ht := triTop_spec hr hmin hf hk hka hk42 i (hall i)
          have hadj := (triTop r a k i).adj
          rw [ht.2.1, ht.2.2.1] at hadj
          exact hadj.symm
        · have ht := triTop_spec hr hmin hf hk hka hk42 (i + 1) (hall (i + 1))
          rw [add_sub_cancel_right] at ht
          have hadj := (triTop r a k (i + 1)).adj
          rw [ht.2.1, ht.2.2.1] at hadj
          exact hadj
        · have hadj := (outDart r a k i).adj
          rw [outDart_fst hr] at hadj
          exact hadj.symm
        · have hadj := (midDart r a k (i + 1)).adj
          rw [midDart_fst hr,
            (midDart_snd_eq_outDart_pred_snd hr hmin hf hk hka hk42 (i + 1) (hall (i + 1))).2,
            add_sub_cancel_right] at hadj
          exact hadj.symm
      intro x
      rw [neighbors_eq_of_card S (by rw [hall_w4 i, hScard]) hsub]
      simp [S]
    let f : Fin (2 * k) → Fin n := fun x =>
      if x.val % 2 = 0 then v ((x.val / 2 : ℕ) : ZMod k) else w ((x.val / 2 : ℕ) : ZMod k)
    have hf_inj : Function.Injective f := by
      intro x y heq
      by_cases hx : x.val % 2 = 0 <;> by_cases hy : y.val % 2 = 0
      · simp only [f, if_pos hx, if_pos hy] at heq
        have h1 := hv_inj heq
        have hv1 := congrArg ZMod.val h1
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv1
        exact Fin.ext (by omega)
      · simp only [f, if_pos hx, if_neg hy] at heq
        exact False.elim ((hw_not_v _ _).symm heq)
      · simp only [f, if_neg hx, if_pos hy] at heq
        exact False.elim (hw_not_v _ _ heq)
      · simp only [f, if_neg hx, if_neg hy] at heq
        have h1 := hw_inj heq
        have hv1 := congrArg ZMod.val h1
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv1
        exact Fin.ext (by omega)
    have hf_surj : Function.Surjective f := by
      have hv_mem : ∀ i : ZMod k, v i ∈ Set.range f := fun i =>
        ⟨⟨2 * i.val, by have := i.val_lt; omega⟩, by
          simp only [f]
          rw [if_pos (by omega), Nat.mul_div_right _ (by omega), ZMod.natCast_zmod_val]⟩
      have hw_mem : ∀ i : ZMod k, w i ∈ Set.range f := fun i =>
        ⟨⟨2 * i.val + 1, by have := i.val_lt; omega⟩, by
          simp only [f]
          rw [if_neg (by omega), show (2 * i.val + 1) / 2 = i.val by omega, ZMod.natCast_zmod_val]⟩
      intro x
      apply closed_subset_eq_univ hp.1 ⟨v 0, hv_mem 0⟩
      rintro _ ⟨y, rfl⟩ z hadj
      by_cases hy : y.val % 2 = 0
      · simp only [f, if_pos hy] at hadj
        rw [hkv] at hadj
        rcases hadj with rfl | rfl | rfl | rfl
        · exact hv_mem _
        · exact hv_mem _
        · exact hw_mem _
        · exact hw_mem _
      · simp only [f, if_neg hy] at hadj
        rw [hkw] at hadj
        rcases hadj with rfl | rfl | rfl | rfl
        · exact hw_mem _
        · exact hw_mem _
        · exact hv_mem _
        · exact hv_mem _
    have hanti : ∀ x y : Fin (2 * k),
        (antiprismGraph k).Adj x y ↔ G.Adj (f x) (f y) := by
      intro x y
      have hadj_iff : (antiprismGraph k).Adj x y ↔
          x ≠ y ∧ ((y - x).val ≤ 2 ∨ (x - y).val ≤ 2) := by
        simp [antiprismGraph, SimpleGraph.fromRel_adj]
      rw [hadj_iff]
      have hsub_le2 : ∀ a b : Fin (2 * k),
          (a ≠ b ∧ ((b - a).val ≤ 2 ∨ (a - b).val ≤ 2)) ↔
          (b.val = a.val + 1 ∨ b.val + 2 * k = a.val + 1 ∨
           b.val = a.val + 2 ∨ b.val + 2 * k = a.val + 2 ∨
           a.val = b.val + 1 ∨ a.val + 2 * k = b.val + 1 ∨
           a.val = b.val + 2 ∨ a.val + 2 * k = b.val + 2) := by
        intro a b
        rw [fin_sub_val_ite a b, fin_sub_val_ite b a]
        have ha := a.isLt; have hb := b.isLt
        have hne_iff : a ≠ b ↔ a.val ≠ b.val := ⟨fun h h' => h (Fin.ext h'), fun h h' => h (congrArg Fin.val h')⟩
        rw [hne_iff]
        split_ifs <;> omega
      rw [hsub_le2 x y]
      have hq_eq : ∀ p q : ℕ, p < k → q < k →
          ((p : ZMod k) = (q : ZMod k) ↔ p = q) := fun p q hp hq => by
        constructor
        · intro h; have := congrArg ZMod.val h
          rwa [ZMod.val_natCast_of_lt hp, ZMod.val_natCast_of_lt hq] at this
        · rintro rfl; rfl
      have hq_pred : ∀ p q : ℕ, p < k → q < k →
          ((q : ZMod k) = (p : ZMod k) - 1 ↔ q + 1 = p ∨ q + 1 = p + k) := fun p q hp hq => by
        constructor
        · intro h
          have h1 : ((q + 1 : ℕ) : ZMod k) = (p : ZMod k) := by
            push_cast; linear_combination h
          have hv := congrArg ZMod.val h1
          rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hp] at hv
          by_cases hlt : q + 1 < k
          · left; rwa [Nat.mod_eq_of_lt hlt] at hv
          · right
            have hq1 : q + 1 = k := by omega
            rw [hq1, Nat.mod_self] at hv; omega
        · rintro (h | h)
          · have h1 : ((q + 1 : ℕ) : ZMod k) = (p : ZMod k) := by rw [h]
            push_cast at h1; linear_combination h1
          · have h1 : ((q + 1 : ℕ) : ZMod k) = ((p + k : ℕ) : ZMod k) := by rw [h]
            push_cast at h1
            rw [ZMod.natCast_self, add_zero] at h1
            linear_combination h1
      have hq_succ : ∀ p q : ℕ, p < k → q < k →
          ((q : ZMod k) = (p : ZMod k) + 1 ↔ p + 1 = q ∨ p + 1 = q + k) := fun p q hp hq => by
        constructor
        · intro h
          have h1 : ((p + 1 : ℕ) : ZMod k) = (q : ZMod k) := by
            push_cast; linear_combination -h
          have hv := congrArg ZMod.val h1
          rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hq] at hv
          by_cases hlt : p + 1 < k
          · left; rwa [Nat.mod_eq_of_lt hlt] at hv
          · right
            have hp1 : p + 1 = k := by omega
            rw [hp1, Nat.mod_self] at hv; omega
        · rintro (h | h)
          · have h1 : ((p + 1 : ℕ) : ZMod k) = (q : ZMod k) := by rw [h]
            push_cast at h1; linear_combination -h1
          · have h1 : ((p + 1 : ℕ) : ZMod k) = ((q + k : ℕ) : ZMod k) := by rw [h]
            push_cast at h1
            rw [ZMod.natCast_self, add_zero] at h1
            linear_combination -h1
      have hxlt := x.isLt; have hylt := y.isLt
      by_cases hx : x.val % 2 = 0 <;> by_cases hy : y.val % 2 = 0
      · simp only [f, if_pos hx, if_pos hy]
        rw [hkv]
        have h3 : v (y.val / 2 : ℕ) ≠ w ((x.val / 2 : ℕ) - 1) := (hw_not_v _ _).symm
        have h4 : v (y.val / 2 : ℕ) ≠ w (x.val / 2 : ℕ) := (hw_not_v _ _).symm
        simp only [h3, h4, or_false, hv_inj.eq_iff]
        rw [hq_pred _ _ (by omega) (by omega), hq_succ _ _ (by omega) (by omega)]
        omega
      · simp only [f, if_pos hx, if_neg hy]
        rw [hkv]
        have h1 : w (y.val / 2 : ℕ) ≠ v ((x.val / 2 : ℕ) - 1) := hw_not_v _ _
        have h2 : w (y.val / 2 : ℕ) ≠ v ((x.val / 2 : ℕ) + 1) := hw_not_v _ _
        simp only [h1, h2, false_or, hw_inj.eq_iff]
        rw [hq_pred _ _ (by omega) (by omega), hq_eq _ _ (by omega) (by omega)]
        omega
      · simp only [f, if_neg hx, if_pos hy]
        rw [hkw]
        have h1 : v (y.val / 2 : ℕ) ≠ w ((x.val / 2 : ℕ) - 1) := (hw_not_v _ _).symm
        have h2 : v (y.val / 2 : ℕ) ≠ w ((x.val / 2 : ℕ) + 1) := (hw_not_v _ _).symm
        simp only [h1, h2, false_or, hv_inj.eq_iff]
        rw [hq_eq _ _ (by omega) (by omega), hq_succ _ _ (by omega) (by omega)]
        omega
      · simp only [f, if_neg hx, if_neg hy]
        rw [hkw]
        have h3 : w (y.val / 2 : ℕ) ≠ v (x.val / 2 : ℕ) := hw_not_v _ _
        have h4 : w (y.val / 2 : ℕ) ≠ v ((x.val / 2 : ℕ) + 1) := hw_not_v _ _
        simp only [h3, h4, or_false, hw_inj.eq_iff]
        rw [hq_pred _ _ (by omega) (by omega), hq_succ _ _ (by omega) (by omega)]
        omega
    let eIso : antiprismGraph k ≃g G :=
      { toEquiv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
        map_rel_iff' := fun {x y} => (hanti x y).symm }
    exact (hp.2.2.1 k (by omega)).2 ⟨eIso.symm⟩
  · -- Some `w i0` has degree 3 or 5; propagate around the entire `k`-cycle!
    push Not at hall_w4
    obtain ⟨i0, hi0_ne4⟩ := hall_w4
    obtain ⟨h3, _, h5⟩ := tri_internal_step hr hmin hf hk hka hk42 i0 (hall i0) (hall (i0 + 1))
    have hge3 : 3 ≤ Nat.card (G.neighborSet (w i0)) := hmin _
    have hle5 : Nat.card (G.neighborSet (w i0)) ≤ 5 := deg_le_five r hf hk _
    have hinit : faceSize r (triTop r a k (i0 + 1)).symm ≤ 11 ∧ (1 / 30 : ℚ) ≤ curvature r (w i0) := by
      have h35 : Nat.card (G.neighborSet (w i0)) = 3 ∨ Nat.card (G.neighborSet (w i0)) = 5 := by omega
      rcases h35 with hd3 | hd5
      · obtain ⟨hfs, hc⟩ := h3 hd3; exact ⟨by omega, hc⟩
      · obtain ⟨hle, hc⟩ := h5 hd5; exact ⟨by omega, hc⟩
    have hprop : ∀ t : ℕ, faceSize r (triTop r a k (i0 + 1 + (t : ZMod k))).symm ≤ 11 ∧
        (1 / 30 : ℚ) ≤ curvature r (w (i0 + (t : ZMod k))) := by
      intro t
      induction t with
      | zero => simpa using hinit
      | succ t ih =>
        have hstep := tri_propagate hr hmin hf hk hka hk42 (i0 + (t : ZMod k) + 1)
          (hall _) (hall _) (by simpa [add_assoc, add_comm (1 : ZMod k)] using ih.1)
        refine ⟨?_, ?_⟩
        · simpa [Nat.cast_add, add_assoc, add_comm (1 : ZMod k)] using hstep.1
        · simpa [Nat.cast_add, add_assoc] using hstep.2
    have hw_curv : ∀ j : ZMod k, (1 / 30 : ℚ) ≤ curvature r (w j) := by
      intro j
      have h := (hprop (j - i0).val).2
      rw [ZMod.natCast_zmod_val, add_sub_cancel] at h
      exact h
    let V0 : Finset (Fin n) := Finset.univ.image v
    let W0 : Finset (Fin n) := Finset.univ.image w
    have hdisj : Disjoint V0 W0 := by
      rw [Finset.disjoint_left]
      intro x hxV hxW
      simp only [V0, W0, Finset.mem_image, Finset.mem_univ, true_and] at hxV hxW
      obtain ⟨i, rfl⟩ := hxV
      obtain ⟨j, hj⟩ := hxW
      exact hw_not_v j i hj
    have hsum_V0 : ∑ x ∈ V0, curvature r x = 1 := by
      rw [Finset.sum_image (fun i _ j _ h => hv_inj h)]
      simp_rw [hcurv_v]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      have hkpos : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      field_simp [hkpos]
    have hsum_W0 : (k : ℚ) / 30 ≤ ∑ x ∈ W0, curvature r x := by
      rw [Finset.sum_image (fun i _ j _ h => hw_inj h)]
      calc (k : ℚ) / 30 = ∑ _j : ZMod k, (1 / 30 : ℚ) := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring
        _ ≤ ∑ j : ZMod k, curvature r (w j) := Finset.sum_le_sum (fun j _ => hw_curv j)
    have hgb := gaussBonnet G r he
    have hsub : ∑ x ∈ V0 ∪ W0, curvature r x ≤ ∑ x : Fin n, curvature r x :=
      Finset.sum_le_univ_sum_of_nonneg (fun x => le_of_lt (hk x))
    rw [Finset.sum_union hdisj, hsum_V0, hgb] at hsub
    have hkq : (42 : ℚ) ≤ k := by exact_mod_cast hk42
    linarith

end UniformAndRuns

section MixedBelt

variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Equiv.Perm G.Dart} {a : G.Dart} {k : ℕ}

private lemma quad_run_curv (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k)
    (hnot_quad : ¬ ∀ j : ZMod k, sideSize r a k j = 4) (i : ZMod k)
    (hs1 : sideSize r a k (i - 1) = 4) (hs2 : sideSize r a k i = 4) :
    (1 / 30 : ℚ) ≤ curvature r (outDart r a k i).snd := by
  classical
  have : NeZero k := ⟨by omega⟩
  have hex : ∃ t : ℕ, sideSize r a k (i - (t : ZMod k) - 1) ≠ 4 := by
    push Not at hnot_quad
    obtain ⟨j, hj⟩ := hnot_quad
    refine ⟨(i - 1 - j).val, ?_⟩
    rw [ZMod.natCast_zmod_val]
    have h1 : i - (i - 1 - j) - 1 = j := by ring
    rwa [h1]
  let t0 := Nat.find hex
  have ht0_ne : sideSize r a k (i - (t0 : ZMod k) - 1) ≠ 4 := Nat.find_spec hex
  have ht0_pos : 0 < t0 := by
    by_contra h0
    have htz : t0 = 0 := by omega
    rw [htz, Nat.cast_zero, sub_zero] at ht0_ne
    exact ht0_ne hs1
  have ht0_min : ∀ s < t0, sideSize r a k (i - (s : ZMod k) - 1) = 4 := by
    intro s hs
    by_contra hne
    exact Nat.find_min hex hs hne
  let a0 : ZMod k := i - (t0 : ZMod k)
  have ha0_s : sideSize r a k a0 = 4 := by
    have h1 := ht0_min (t0 - 1) (by omega)
    have h2 : i - ((t0 - 1 : ℕ) : ZMod k) - 1 = a0 := by
      have hnat : ((t0 - 1 + 1 : ℕ) : ZMod k) = (t0 : ZMod k) := by
        rw [Nat.sub_add_cancel ht0_pos]
      push_cast at hnat
      dsimp only [a0]; linear_combination -hnat
    rwa [h2] at h1
  have ha0_prev3 : sideSize r a k (a0 - 1) = 3 := by
    have hd3 : Nat.card (G.neighborSet (vertF r a k a0)) = 3 :=
      deg_eq_three_of_side_ge_four hr hmin hf hk hka hk42 a0 (Or.inl (by omega))
    obtain ⟨_, _, hcases⟩ := vertF_deg3_spec hr hf hk hka hk42 a0 hd3
    rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · omega
    · exact False.elim (ht0_ne h)
  have hb0 : faceSize r (quadTop r a k a0).symm ≤ 11 :=
    quad_start_bound hr hmin hf hk hka hk42 a0 ha0_prev3 ha0_s
  have hwalk : ∀ s : ℕ, s ≤ t0 →
      faceSize r (quadTop r a k (a0 + (s : ZMod k))).symm ≤ 11 ∧
      (1 ≤ s → (1 / 30 : ℚ) ≤ curvature r (outDart r a k (a0 + (s : ZMod k))).snd) := by
    intro s hs
    induction s with
    | zero =>
      refine ⟨by simpa using hb0, by intro h; omega⟩
    | succ s ih =>
      have ih' := ih (by omega)
      have hs_prev : sideSize r a k (a0 + ((s + 1 : ℕ) : ZMod k) - 1) = 4 := by
        have h1 : a0 + ((s + 1 : ℕ) : ZMod k) - 1 = i - ((t0 - (s + 1) : ℕ) : ZMod k) - 1 := by
          have : ((t0 - (s + 1) : ℕ) : ZMod k) + ((s + 1 : ℕ) : ZMod k) = (t0 : ZMod k) := by
            rw [← Nat.cast_add, Nat.sub_add_cancel hs]
          dsimp only [a0]; linear_combination this
        rw [h1]
        exact ht0_min (t0 - (s + 1)) (by omega)
      have hs_curr : sideSize r a k (a0 + ((s + 1 : ℕ) : ZMod k)) = 4 := by
        by_cases hlast : s + 1 = t0
        · have h1 : a0 + ((s + 1 : ℕ) : ZMod k) = i := by
            rw [hlast]; dsimp only [a0]; ring
          rwa [h1]
        · have h1 : a0 + ((s + 1 : ℕ) : ZMod k) = i - ((t0 - (s + 2) : ℕ) : ZMod k) - 1 := by
            have hnat : ((t0 - (s + 2) + (s + 1) + 1 : ℕ) : ZMod k) = (t0 : ZMod k) := by
              rw [show t0 - (s + 2) + (s + 1) + 1 = t0 by omega]
            push_cast at hnat ⊢
            dsimp only [a0]; linear_combination hnat
          rw [h1]
          exact ht0_min (t0 - (s + 2)) (by omega)
      have hstep := quad_propagate hr hmin hf hk hka hk42 (a0 + ((s + 1 : ℕ) : ZMod k)) hs_prev hs_curr (by
        have h1 : a0 + ((s + 1 : ℕ) : ZMod k) - 1 = a0 + (s : ZMod k) := by push_cast; ring
        rw [h1]; exact ih'.1)
      exact ⟨hstep.1, fun _ => hstep.2⟩
  have hfin := (hwalk t0 le_rfl).2 (by omega)
  have h1 : a0 + (t0 : ZMod k) = i := by dsimp only [a0]; ring
  rwa [h1] at hfin

private lemma tri_run_curv (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k)
    (hnot_deg4 : ¬ ∀ j : ZMod k, Nat.card (G.neighborSet (vertF r a k j)) = 4) (i : ZMod k)
    (hdi : Nat.card (G.neighborSet (vertF r a k i)) = 4)
    (hdi1 : Nat.card (G.neighborSet (vertF r a k (i + 1))) = 4) :
    (1 / 30 : ℚ) ≤ curvature r (outDart r a k i).snd := by
  classical
  have : NeZero k := ⟨by omega⟩
  have hex : ∃ t : ℕ, Nat.card (G.neighborSet (vertF r a k (i - (t : ZMod k) - 1))) ≠ 4 := by
    push Not at hnot_deg4
    obtain ⟨j, hj⟩ := hnot_deg4
    refine ⟨(i - 1 - j).val, ?_⟩
    rw [ZMod.natCast_zmod_val]
    have h1 : i - (i - 1 - j) - 1 = j := by ring
    rwa [h1]
  let t0 := Nat.find hex
  have ht0_ne : Nat.card (G.neighborSet (vertF r a k (i - (t0 : ZMod k) - 1))) ≠ 4 := Nat.find_spec hex
  have ht0_min : ∀ s < t0, Nat.card (G.neighborSet (vertF r a k (i - (s : ZMod k) - 1))) = 4 := by
    intro s hs
    by_contra hne
    exact Nat.find_min hex hs hne
  let a0 : ZMod k := i - (t0 : ZMod k)
  have ha0_4 : Nat.card (G.neighborSet (vertF r a k a0)) = 4 := by
    by_cases h0 : t0 = 0
    · have : a0 = i := by dsimp only [a0]; rw [h0, Nat.cast_zero, sub_zero]
      rwa [this]
    · have h1 := ht0_min (t0 - 1) (by omega)
      have h2 : i - ((t0 - 1 : ℕ) : ZMod k) - 1 = a0 := by
        have hnat : ((t0 - 1 + 1 : ℕ) : ZMod k) = (t0 : ZMod k) := by
          rw [Nat.sub_add_cancel (by omega)]
        push_cast at hnat
        dsimp only [a0]; linear_combination -hnat
      rwa [h2] at h1
  have ha0_prev3 : Nat.card (G.neighborSet (vertF r a k (a0 - 1))) = 3 := by
    rcases deg_vertF_three_or_four hmin hf hk hka hk42 (a0 - 1) with h3 | h4
    · exact h3
    · exact False.elim (ht0_ne h4)
  have hb0 : faceSize r (triTop r a k a0).symm ≤ 11 :=
    tri_start_bound hr hmin hf hk hka hk42 a0 ha0_prev3 ha0_4
  have hdeg_s : ∀ s : ℕ, s ≤ t0 + 1 →
      Nat.card (G.neighborSet (vertF r a k (a0 + (s : ZMod k)))) = 4 := by
    intro s hs
    by_cases hlast : s = t0 + 1
    · have h1 : a0 + (s : ZMod k) = i + 1 := by rw [hlast]; dsimp only [a0]; push_cast; ring
      rwa [h1]
    · by_cases hmid : s = t0
      · have h1 : a0 + (s : ZMod k) = i := by rw [hmid]; dsimp only [a0]; ring
        rwa [h1]
      · have h1 : a0 + (s : ZMod k) = i - ((t0 - s - 1 : ℕ) : ZMod k) - 1 := by
          have hnat : ((t0 - s - 1 + s + 1 : ℕ) : ZMod k) = (t0 : ZMod k) := by
            rw [show t0 - s - 1 + s + 1 = t0 by omega]
          push_cast at hnat
          dsimp only [a0]; linear_combination hnat
        rw [h1]
        exact ht0_min (t0 - s - 1) (by omega)
  have hwalk : ∀ s : ℕ, s ≤ t0 →
      faceSize r (triTop r a k (a0 + (s : ZMod k) + 1)).symm ≤ 11 ∧
      (1 / 30 : ℚ) ≤ curvature r (outDart r a k (a0 + (s : ZMod k))).snd := by
    intro s hs
    induction s with
    | zero =>
      have hstep := tri_propagate hr hmin hf hk hka hk42 a0 ha0_4 (by simpa using hdeg_s 1 (by omega)) hb0
      simpa using hstep
    | succ s ih =>
      have ih' := ih (by omega)
      have hstep := tri_propagate hr hmin hf hk hka hk42 (a0 + ((s + 1 : ℕ) : ZMod k))
        (hdeg_s (s + 1) (by omega))
        (by
          have h1 : a0 + ((s + 1 : ℕ) : ZMod k) + 1 = a0 + ((s + 2 : ℕ) : ZMod k) := by push_cast; ring
          rw [h1]; exact hdeg_s (s + 2) (by omega))
        (by
          have h1 : a0 + ((s + 1 : ℕ) : ZMod k) = a0 + (s : ZMod k) + 1 := by push_cast; ring
          rw [h1]; exact ih'.1)
      exact hstep
  have hfin := (hwalk t0 le_rfl).2
  have h1 : a0 + (t0 : ZMod k) = i := by dsimp only [a0]; ring
  rwa [h1] at hfin

private lemma deg4_six_arith {f1 f2 f3 : ℕ}
    (h1 : 3 ≤ f1) (h2 : 3 ≤ f2) (h3 : 3 ≤ f3)
    (hhas3 : f1 = 3 ∨ f2 = 3 ∨ f3 = 3)
    (hpos : (0 : ℚ) < -1 + 1 / 6 + (f1 : ℚ)⁻¹ + (f2 : ℚ)⁻¹ + (f3 : ℚ)⁻¹) :
    f1 ≤ 5 ∧ f2 ≤ 5 ∧ f3 ≤ 5 ∧
    (1 / 30 : ℚ) ≤ -1 + 1 / 6 + (f1 : ℚ)⁻¹ + (f2 : ℚ)⁻¹ + (f3 : ℚ)⁻¹ := by
  have hpair : ∀ a b : ℕ, 3 ≤ a → 3 ≤ b → (0 : ℚ) < -1 / 2 + (a : ℚ)⁻¹ + (b : ℚ)⁻¹ →
      a ≤ 5 ∧ b ≤ 5 ∧ (1 / 30 : ℚ) ≤ -1 / 2 + (a : ℚ)⁻¹ + (b : ℚ)⁻¹ := by
    intro a b ha hb hp
    have hia : (a : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast ha)
    have hib : (b : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hb)
    have ha5 : a ≤ 5 := by
      by_contra hgt
      have : (a : ℚ)⁻¹ ≤ 1 / 6 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 6 ≤ a by omega))
      linarith
    have hb5 : b ≤ 5 := by
      by_contra hgt
      have : (b : ℚ)⁻¹ ≤ 1 / 6 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 6 ≤ b by omega))
      linarith
    refine ⟨ha5, hb5, ?_⟩
    interval_cases a <;> interval_cases b <;> norm_num at hp <;> norm_num
  rcases hhas3 with rfl | rfl | rfl
  · have hp : (0 : ℚ) < -1 / 2 + (f2 : ℚ)⁻¹ + (f3 : ℚ)⁻¹ := by norm_num at hpos; linarith
    obtain ⟨hb, hc, hle⟩ := hpair f2 f3 h2 h3 hp
    exact ⟨by omega, hb, hc, by norm_num; linarith⟩
  · have hp : (0 : ℚ) < -1 / 2 + (f1 : ℚ)⁻¹ + (f3 : ℚ)⁻¹ := by norm_num at hpos; linarith
    obtain ⟨ha, hc, hle⟩ := hpair f1 f3 h1 h3 hp
    exact ⟨ha, by omega, hc, by norm_num; linarith⟩
  · have hp : (0 : ℚ) < -1 / 2 + (f1 : ℚ)⁻¹ + (f2 : ℚ)⁻¹ := by norm_num at hpos; linarith
    obtain ⟨ha, hb, hle⟩ := hpair f1 f2 h1 h2 hp
    exact ⟨ha, hb, by omega, by norm_num; linarith⟩

private lemma six_apex_deg3_curv (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) (j : ZMod k)
    (hdj : Nat.card (G.neighborSet (vertF r a k j)) = 3)
    (hsix : sideSize r a k (j - 1) = 6 ∨ sideSize r a k j = 6)
    (hdegx : Nat.card (G.neighborSet (outDart r a k j).snd) = 3) :
    (1 / 6 : ℚ) ≤ curvature r (outDart r a k j).snd := by
  have hk0 : 0 < k := by omega
  let x := (outDart r a k j).snd
  obtain ⟨_, _, hcases⟩ := vertF_deg3_spec hr hf hk hka hk42 j hdj
  rcases hsix with hs_prev | hs_curr
  · have hs_j : sideSize r a k j = 3 := by
      rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hfst_o : (outDart r a k j).symm.fst = x := rfl
    have hdeg' : Nat.card (G.neighborSet (outDart r a k j).symm.fst) = 3 := hdegx
    obtain ⟨_, _, _, _, hcurv⟩ := curvature_eq_deg3 r hr (outDart r a k j).symm hdeg'
    have hsz1 : faceSize r (outDart r a k j).symm = 6 := by
      rw [faceSize_outDart_symm hr hmin hf hk hka hk42 j, hs_prev]
    have hsz2 : faceSize r (r (outDart r a k j).symm) = 3 := by
      rw [faceSize_r_of_symm, SimpleGraph.Dart.symm_symm, faceSize_outDart hka j, hs_j]
    have hsz3 : faceSize r (r (r (outDart r a k j).symm)) ≤ 6 := by
      let u := r (outDart r a k j).symm
      rw [faceSize_r_of_symm]
      have h3 := (face_period_three r hs_j).2
      have hp1 : faceSuccessor r (dartF r a k j).symm = outDart r a k j := by
        simp [faceSuccessor_apply, outDart]
      rw [hp1] at h3
      have hu_eq : u = (r.symm (dartF r a k j).symm).symm := h3
      have husym_fst : u.symm.fst = vertF r a k (j + 1) := by
        rw [hu_eq, SimpleGraph.Dart.symm_symm, r_symm_fst r hr]
        exact dartF_snd hr hka hk0 j
      apply outer_dart_size_le_six hr hmin hf hk hka hk42 (j + 1) u.symm husym_fst
      intro heq
      have hsnd := congrArg (fun d : G.Dart => d.snd) heq
      rw [dartF_snd hr hka hk0 (j + 1)] at hsnd
      change u.fst = vertF r a k (j + 1 + 1) at hsnd
      have hufst : u.fst = x := r_fst r hr (outDart r a k j).symm
      rw [hufst] at hsnd
      exact outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 j ⟨j + 1 + 1, hsnd.symm⟩
    rw [hfst_o, hsz1, hsz2] at hcurv
    have hpos3 : (0 : ℚ) < faceSize r (r (r (outDart r a k j).symm)) := by
      exact_mod_cast (show 0 < faceSize r (r (r (outDart r a k j).symm)) by
        have := hf (r (r (outDart r a k j).symm)); omega)
    have hinv : (1 / 6 : ℚ) ≤ (faceSize r (r (r (outDart r a k j).symm)) : ℚ)⁻¹ := by
      rw [one_div]; exact inv_anti₀ hpos3 (by exact_mod_cast hsz3)
    norm_num at hcurv; linarith
  · have hs_prev : sideSize r a k (j - 1) = 3 := by
      rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    let g := outDart r a k (j - 1)
    have h3 := (face_period_three r hs_prev).2
    have hp1 : faceSuccessor r (dartF r a k (j - 1)).symm = g := by
      simp [faceSuccessor_apply, g, outDart]
    rw [hp1, (r_inv_dartF_pred_symm hr hmin hf hk hka hk42 j).1 hdj] at h3
    have hrg : r g.symm = (outDart r a k j).symm := h3
    have hfst_g : g.symm.fst = x := by rw [← r_fst r hr, hrg]; rfl
    have hdeg' : Nat.card (G.neighborSet g.symm.fst) = 3 := by rw [hfst_g]; exact hdegx
    obtain ⟨_, _, _, _, hcurv⟩ := curvature_eq_deg3 r hr g.symm hdeg'
    rw [hrg, hfst_g] at hcurv
    have hsz1 : faceSize r (outDart r a k j).symm = 3 := by
      rw [faceSize_outDart_symm hr hmin hf hk hka hk42 j, hs_prev]
    have hsz2 : faceSize r (r (outDart r a k j).symm) = 6 := by
      rw [faceSize_r_of_symm, SimpleGraph.Dart.symm_symm, faceSize_outDart hka j, hs_curr]
    have hszg : faceSize r g.symm ≤ 6 := by
      rw [← faceSize_r_of_symm]
      apply outer_dart_size_le_six hr hmin hf hk hka hk42 (j - 1) (r g)
      · rw [r_fst r hr, outDart_fst hr]
      · intro heq
        have h1 : g = (dartF r a k (j - 1 - 1)).symm := by
          apply r.injective
          rw [heq, r_dartF_pred_symm hka hk0 (j - 1)]
        exact (r_out_ne_dartF hr hmin hka hk0 (j - 1)).2 h1
    rw [hsz1, hsz2] at hcurv
    have hposg : (0 : ℚ) < faceSize r g.symm := by
      exact_mod_cast (show 0 < faceSize r g.symm by have := hf g.symm; omega)
    have hinv : (1 / 6 : ℚ) ≤ (faceSize r g.symm : ℚ)⁻¹ := by
      rw [one_div]; exact inv_anti₀ hposg (by exact_mod_cast hszg)
    norm_num at hcurv; linarith


private lemma no_subcase2b (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k)
    (d6 : G.Dart) (_h6 : faceSize r d6 = 6)
    (h5 : faceSize r (r (r d6)) = 5)
    (j1 j2 : ZMod k)
    (hdj1 : Nat.card (G.neighborSet (vertF r a k j1)) = 3)
    (hsj1 : sideSize r a k (j1 - 1) = 6)
    (h1d : (outDart r a k j1).symm = d6)
    (hdj2 : Nat.card (G.neighborSet (vertF r a k j2)) = 3)
    (hsj2 : sideSize r a k j2 = 6)
    (h2d : (outDart r a k j2).symm = r (r (r d6))) : False := by
  have hk0 : 0 < k := by omega
  have hs1_3 : sideSize r a k j1 = 3 := by
    obtain ⟨_, _, hc⟩ := vertF_deg3_spec hr hf hk hka hk42 j1 hdj1
    rcases hc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hs2_3 : sideSize r a k (j2 - 1) = 3 := by
    obtain ⟨_, _, hc⟩ := vertF_deg3_spec hr hf hk hka hk42 j2 hdj2
    rcases hc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  -- From triangle `A_{j1}`: `(r d6).symm = outDart (j1 + 1)` and `sideSize (j1 + 1) = 5`
  have h3_1 := (face_period_three r hs1_3).2
  have hp1_1 : faceSuccessor r (dartF r a k j1).symm = outDart r a k j1 := by
    simp [faceSuccessor_apply, outDart]
  rw [hp1_1, faceSuccessor_apply, h1d] at h3_1
  have hrd6_symm : (r d6).symm = r.symm (dartF r a k j1).symm := by
    have := congrArg SimpleGraph.Dart.symm h3_1; simpa using this
  have hfs_rd6s : faceSize r (r d6).symm = 5 := by
    rw [← faceSize_r_of_symm, h5]
  have hfst_rd6s : (r d6).symm.fst = vertF r a k (j1 + 1) := by
    rw [hrd6_symm, r_symm_fst r hr]
    exact dartF_snd hr hka hk0 j1
  have hdj1p : Nat.card (G.neighborSet (vertF r a k (j1 + 1))) = 3 := by
    rcases deg_vertF_three_or_four hmin hf hk hka hk42 (j1 + 1) with h3 | h4
    · exact h3
    · exfalso
      have hrinv : r.symm (dartF r a k j1).symm = midDart r a k (j1 + 1) := by
        have h1 : (dartF r a k j1).symm = (dartF r a k ((j1 + 1) - 1)).symm := by rw [add_sub_cancel_right]
        rw [h1]; exact (r_inv_dartF_pred_symm hr hmin hf hk hka hk42 (j1 + 1)).2 h4
      rw [hrinv] at hrd6_symm
      rw [hrd6_symm] at hfs_rd6s
      have := (vertF_deg4_spec hr hf hk hka hk42 (j1 + 1) h4).2.2.2.1
      omega
  have hout_j1p : outDart r a k (j1 + 1) = (r d6).symm := by
    rw [hrd6_symm]
    have h1 : (dartF r a k j1).symm = (dartF r a k ((j1 + 1) - 1)).symm := by rw [add_sub_cancel_right]
    rw [h1]
    exact ((r_inv_dartF_pred_symm hr hmin hf hk hka hk42 (j1 + 1)).1 hdj1p).symm
  have hs_j1p : sideSize r a k (j1 + 1) = 5 := by
    rw [← faceSize_outDart hka (j1 + 1), hout_j1p, hfs_rd6s]
  -- From triangle `A_{j2 - 1}`: `(outDart (j2 - 1)).symm = r (r d6)` and `deg (vertF (j2 - 1)) = 3`
  have h3_2 := (face_period_three r hs2_3).2
  have hp1_2 : faceSuccessor r (dartF r a k (j2 - 1)).symm = outDart r a k (j2 - 1) := by
    simp [faceSuccessor_apply, outDart]
  rw [hp1_2, (r_inv_dartF_pred_symm hr hmin hf hk hka hk42 j2).1 hdj2, h2d] at h3_2
  have hout_j2m : (outDart r a k (j2 - 1)).symm = r (r d6) := r.injective h3_2
  have hs_j2m2 : sideSize r a k (j2 - 2) = 5 := by
    have h1 := faceSize_outDart_symm hr hmin hf hk hka hk42 (j2 - 1)
    rw [sub_sub, show (1 : ZMod k) + 1 = 2 by ring] at h1
    rw [← h1, hout_j2m, h5]
  have hdj2m : Nat.card (G.neighborSet (vertF r a k (j2 - 1))) = 3 := by
    apply deg_eq_three_of_side_ge_four hr hmin hf hk hka hk42 (j2 - 1)
    right
    rw [sub_sub, show (1 : ZMod k) + 1 = 2 by ring]
    omega
  have hr_j2m : r (outDart r a k (j2 - 1)) = (dartF r a k (j2 - 2)).symm := by
    have h1 := (vertF_deg3_spec hr hf hk hka hk42 (j2 - 1) hdj2m).1
    rwa [sub_sub, show (1 : ZMod k) + 1 = 2 by ring] at h1
  -- Trace the 5-cycle starting at `(dartF (j1 + 1)).symm`
  have h5cyc := face_period_five r hs_j1p
  have step1 : faceSuccessor r (dartF r a k (j1 + 1)).symm = (r d6).symm := by
    rw [faceSuccessor_apply, SimpleGraph.Dart.symm_symm, ← outDart, hout_j1p]
  have step2 : faceSuccessor r (r d6).symm = (outDart r a k (j2 - 1)).symm := by
    rw [faceSuccessor_apply, SimpleGraph.Dart.symm_symm, hout_j2m]
  have step3 : faceSuccessor r (outDart r a k (j2 - 1)).symm = (dartF r a k (j2 - 2)).symm := by
    rw [faceSuccessor_apply, SimpleGraph.Dart.symm_symm, hr_j2m]
  have step4 : faceSuccessor r (dartF r a k (j2 - 2)).symm = outDart r a k (j2 - 2) := by
    simp [faceSuccessor_apply, outDart]
  rw [step1, step2, step3, step4] at h5cyc
  have hfst := congrArg (fun d : G.Dart => d.fst) h5cyc
  rw [faceSuccessor_fst r hr] at hfst
  have hsnd : (dartF r a k (j1 + 1)).symm.fst = vertF r a k (j1 + 1 + 1) :=
    dartF_snd hr hka hk0 (j1 + 1)
  exact outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 (j2 - 2) ⟨j1 + 1 + 1, (hfst.trans hsnd).symm⟩

private lemma no_F1_at_y (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) (j j' : ZMod k)
    (hsj : sideSize r a k j = 6)
    (hdj' : Nat.card (G.neighborSet (vertF r a k j')) = 3)
    (heq : faceSuccessor r (r (outDart r a k j).symm) = (outDart r a k j').symm) : False := by
  have hk0 : 0 < k := by omega
  have h6cyc := face_period_six r hsj
  have step1 : faceSuccessor r (dartF r a k j).symm = outDart r a k j := by
    simp [faceSuccessor_apply, outDart]
  have step2 : faceSuccessor r (outDart r a k j) = r (outDart r a k j).symm := rfl
  have step4 : faceSuccessor r (outDart r a k j').symm = (dartF r a k (j' - 1)).symm := by
    rw [faceSuccessor_apply, SimpleGraph.Dart.symm_symm]
    exact (vertF_deg3_spec hr hf hk hka hk42 j' hdj').1
  have step5 : faceSuccessor r (dartF r a k (j' - 1)).symm = outDart r a k (j' - 1) := by
    simp [faceSuccessor_apply, outDart]
  rw [step1, step2, heq, step4, step5] at h6cyc
  have hfst := congrArg (fun d : G.Dart => d.fst) h6cyc
  rw [faceSuccessor_fst r hr] at hfst
  have hsnd : (dartF r a k j).symm.fst = vertF r a k (j + 1) := dartF_snd hr hka hk0 j
  exact outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 (j' - 1) ⟨j + 1, (hfst.trans hsnd).symm⟩

private lemma y_not_mem_range_vertF (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) (j : ZMod k)
    (hsj : sideSize r a k j = 6)
    (h5 : faceSize r (r (r (outDart r a k j).symm)) = 5) :
    (r (outDart r a k j).symm).snd ∉ Set.range (vertF r a k) := by
  rintro ⟨m, hm⟩
  let d6 := r (outDart r a k j).symm
  have hd6_5 : faceSize r d6.symm = 5 := by
    rw [← faceSize_r_of_symm]; exact h5
  have hd6_6 : faceSize r (r d6.symm) = 6 := by
    rw [faceSize_r_of_symm, SimpleGraph.Dart.symm_symm]
    dsimp only [d6]
    rw [faceSize_r_of_symm, SimpleGraph.Dart.symm_symm, faceSize_outDart hka j, hsj]
  have hfst5 : d6.symm.fst = vertF r a k m := hm.symm
  have hfst6 : (r d6.symm).fst = vertF r a k m := (r_fst r hr d6.symm).trans hfst5
  have hne56 : d6.symm ≠ r d6.symm := fun h => by rw [h, hd6_6] at hd6_5; omega
  have hne5d : d6.symm ≠ dartF r a k m := fun h => by
    rw [h, faceSize_dartF hka m] at hd6_5; omega
  have hne6d : r d6.symm ≠ dartF r a k m := fun h => by
    rw [h, faceSize_dartF hka m] at hd6_6; omega
  classical
  let S : Finset G.Dart := {d6.symm, r d6.symm, dartF r a k m}
  have hcard : S.card = 3 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem, Finset.card_pair hne6d]
    simp [hne56, hne5d]
  have hle := curvature_le_of_subset r hf (vertF r a k m) S (by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hfst5
    · exact hfst6
    · rfl)
  have hsum : ∑ x ∈ S, (faceSize r x : ℚ)⁻¹ = 1 / 5 + 1 / 6 + (k : ℚ)⁻¹ := by
    simp only [S]
    rw [Finset.sum_insert, Finset.sum_pair hne6d, hd6_5, hd6_6, faceSize_dartF hka m]
    · norm_num; ring
    · simp [hne56, hne5d]
  rw [hcard, hsum] at hle
  have hdeg : (3 : ℚ) ≤ Nat.card (G.neighborSet (vertF r a k m)) := by exact_mod_cast hmin _
  have hkq : (42 : ℚ) ≤ k := by exact_mod_cast hk42
  have hinvk : (k : ℚ)⁻¹ ≤ 1 / 42 := by rw [one_div]; exact inv_anti₀ (by norm_num) hkq
  have hpos := hk (vertF r a k m)
  linarith

private lemma deg4_five_six_arith {f1 f2 : ℕ} (h1 : 3 ≤ f1) (h2 : 3 ≤ f2)
    (hp : (0 : ℚ) < -1 + 1 / 6 + 1 / 5 + (f1 : ℚ)⁻¹ + (f2 : ℚ)⁻¹) :
    f1 = 3 ∧ f2 = 3 := by
  have hi1 : (f1 : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast h1)
  have hi2 : (f2 : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast h2)
  constructor
  · by_contra hne
    have : (f1 : ℚ)⁻¹ ≤ 1 / 4 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ f1 by omega))
    linarith
  · by_contra hne
    have : (f2 : ℚ)⁻¹ ≤ 1 / 4 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ f2 by omega))
    linarith

private lemma deg3_five_six_arith {f : ℕ} (hf : 3 ≤ f)
    (hp : (0 : ℚ) < -1 / 2 + 1 / 6 + 1 / 5 + (f : ℚ)⁻¹) :
    f ≤ 7 ∧
    (f = 7 → (1 / 105 : ℚ) ≤ -1 / 2 + 1 / 6 + 1 / 5 + (f : ℚ)⁻¹) ∧
    (f = 6 → (1 / 30 : ℚ) ≤ -1 / 2 + 1 / 6 + 1 / 5 + (f : ℚ)⁻¹) ∧
    (f ≤ 5 → (1 / 15 : ℚ) ≤ -1 / 2 + 1 / 6 + 1 / 5 + (f : ℚ)⁻¹) := by
  have hf7 : f ≤ 7 := by
    by_contra hgt
    have : (f : ℚ)⁻¹ ≤ 1 / 8 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 8 ≤ f by omega))
    linarith
  refine ⟨hf7, ?_, ?_, ?_⟩
  · rintro rfl; norm_num
  · rintro rfl; norm_num
  · intro h5; interval_cases f <;> norm_num

private lemma deg4_two_threes_five_arith {f : ℕ} (hf : 3 ≤ f)
    (hp : (0 : ℚ) < -1 + 1 / 3 + 1 / 3 + 1 / 5 + (f : ℚ)⁻¹) :
    f ≤ 7 ∧
    (f = 7 → (1 / 105 : ℚ) ≤ -1 + 1 / 3 + 1 / 3 + 1 / 5 + (f : ℚ)⁻¹) ∧
    (f = 5 → (1 / 15 : ℚ) ≤ -1 + 1 / 3 + 1 / 3 + 1 / 5 + (f : ℚ)⁻¹) ∧
    (f ≤ 4 → (7 / 60 : ℚ) ≤ -1 + 1 / 3 + 1 / 3 + 1 / 5 + (f : ℚ)⁻¹) := by
  have hf7 : f ≤ 7 := by
    by_contra hgt
    have : (f : ℚ)⁻¹ ≤ 1 / 8 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 8 ≤ f by omega))
    linarith
  refine ⟨hf7, ?_, ?_, ?_⟩
  · rintro rfl; norm_num
  · rintro rfl; norm_num
  · intro h4; interval_cases f <;> norm_num

private lemma deg5_five_arith {f1 f2 f3 f4 : ℕ}
    (h1 : 3 ≤ f1) (h2 : 3 ≤ f2) (h3 : 3 ≤ f3) (h4 : 3 ≤ f4)
    (hp : (0 : ℚ) < -3 / 2 + 1 / 5 + (f1 : ℚ)⁻¹ + (f2 : ℚ)⁻¹ + (f3 : ℚ)⁻¹ + (f4 : ℚ)⁻¹) :
    f1 = 3 ∧ f2 = 3 ∧ f3 = 3 ∧ f4 = 3 := by
  have hi1 : (f1 : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast h1)
  have hi2 : (f2 : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast h2)
  have hi3 : (f3 : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast h3)
  have hi4 : (f4 : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast h4)
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hne
    have : (f1 : ℚ)⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ f1 by omega))
    linarith
  · by_contra hne
    have : (f2 : ℚ)⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ f2 by omega))
    linarith
  · by_contra hne
    have : (f3 : ℚ)⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ f3 by omega))
    linarith
  · by_contra hne
    have : (f4 : ℚ)⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ f4 by omega))
    linarith

private lemma fiber_card_sum_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (P : α → Prop) [DecidablePred P] (f : α → β) :
    ∑ x : β, (Finset.univ.filter (fun i : α => P i ∧ f i = x)).card =
      (Finset.univ.filter P).card := by
  have h1 := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ.filter P)
    (t := (Finset.univ : Finset β)) (fun _ _ => Finset.mem_univ _)
  rw [h1]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  ext i
  simp


private def isQ (r : Equiv.Perm G.Dart) (a : G.Dart) (k : ℕ) (i : ZMod k) : Prop :=
  Nat.card (G.neighborSet (vertF r a k i)) = 3 ∧
  sideSize r a k (i - 1) = 4 ∧ sideSize r a k i = 4

private def isW (r : Equiv.Perm G.Dart) (a : G.Dart) (k : ℕ) (i : ZMod k) : Prop :=
  Nat.card (G.neighborSet (vertF r a k i)) = 4 ∧
  Nat.card (G.neighborSet (vertF r a k (i + 1))) = 4

private def isS (r : Equiv.Perm G.Dart) (a : G.Dart) (k : ℕ) (i : ZMod k) : Prop :=
  Nat.card (G.neighborSet (vertF r a k i)) = 3 ∧
  (sideSize r a k (i - 1) = 6 ∨ sideSize r a k i = 6)

private def isT (r : Equiv.Perm G.Dart) (a : G.Dart) (k : ℕ) (i : ZMod k) : Prop :=
  Nat.card (G.neighborSet (vertF r a k i)) = 4 ∧
  Nat.card (G.neighborSet (vertF r a k (i + 1))) = 3 ∧
  sideSize r a k (i + 1) = 6

private def isE (r : Equiv.Perm G.Dart) (a : G.Dart) (k : ℕ) (i : ZMod k) : Prop :=
  Nat.card (G.neighborSet (vertF r a k i)) = 3 ∧
  ¬ (sideSize r a k (i - 1) = 4 ∧ sideSize r a k i = 4) ∧
  ¬ (sideSize r a k (i - 1) = 6 ∨ sideSize r a k i = 6)

private def defA (r : Equiv.Perm G.Dart) (a : G.Dart) (k : ℕ) (m : ZMod k) : Prop :=
  Nat.card (G.neighborSet (vertF r a k (m - 1))) = 4 ∧
  Nat.card (G.neighborSet (vertF r a k m)) = 3 ∧
  sideSize r a k (m - 1) = 3 ∧ sideSize r a k m = 5

private def defB (r : Equiv.Perm G.Dart) (a : G.Dart) (k : ℕ) (j : ZMod k) : Prop :=
  Nat.card (G.neighborSet (vertF r a k (j - 1))) = 4 ∧
  Nat.card (G.neighborSet (vertF r a k j)) = 3 ∧
  sideSize r a k j = 6 ∧
  Nat.card (G.neighborSet (outDart r a k j).snd) = 4 ∧
  faceSize r (r (r (outDart r a k j).symm)) = 5

private noncomputable def tgt (r : Equiv.Perm G.Dart) (a : G.Dart) (k : ℕ) (i : ZMod k) : Fin n := by
  classical
  exact if Nat.card (G.neighborSet (vertF r a k i)) = 4 then
    if Nat.card (G.neighborSet (vertF r a k (i + 1))) = 4 then
      (outDart r a k i).snd
    else if sideSize r a k (i + 1) = 6 then
      (outDart r a k (i + 1)).snd
    else
      vertF r a k (i + 1)
  else if sideSize r a k (i - 1) = 4 ∧ sideSize r a k i = 4 then
    (outDart r a k i).snd
  else if sideSize r a k (i - 1) = 6 ∨ sideSize r a k i = 6 then
    (outDart r a k i).snd
  else
    vertF r a k i

private noncomputable def adjCharge (r : Equiv.Perm G.Dart) (a : G.Dart) (k : ℕ) [NeZero k] (x : Fin n) : ℚ := by
  classical
  exact
    ((Finset.univ.filter (fun i : ZMod k => tgt r a k i = x)).card : ℚ) * (1 / 41)
    - ((Finset.univ.filter (fun m : ZMod k => defA r a k m ∧ vertF r a k m = x)).card : ℚ) * (19 / 1230)
    + ((Finset.univ.filter (fun m : ZMod k => defA r a k m ∧ vertF r a k (m + 1) = x)).card : ℚ) * (11 / 1230)
    + ((Finset.univ.filter (fun m : ZMod k => defA r a k m ∧ (outDart r a k m).snd = x)).card : ℚ) * (8 / 1230)
    - ((Finset.univ.filter (fun j : ZMod k => defB r a k j ∧ (outDart r a k j).snd = x)).card : ℚ) * (20 / 1230)
    + ((Finset.univ.filter (fun j : ZMod k => defB r a k j ∧ (r (outDart r a k j).symm).snd = x)).card : ℚ) * (10 / 1230)
    + ((Finset.univ.filter (fun j : ZMod k => defB r a k j ∧ (outDart r a k (j - 2)).snd = x)).card : ℚ) * (10 / 1230)

private lemma tgt_in_V0 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) (i m : ZMod k)
    (htm : tgt r a k i = vertF r a k m) :
    (i = m ∧ isE r a k m) ∨
    (i + 1 = m ∧ isE r a k m ∧ Nat.card (G.neighborSet (vertF r a k i)) = 4) := by
  classical
  have hv_inj : Function.Injective (vertF r a k) := vertF_inj hr hmin hf hk hka hk42
  unfold tgt at htm
  split_ifs at htm with h4 h4' h6 hq hs
  · exact False.elim (outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 i ⟨m, htm.symm⟩)
  · exact False.elim (outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 (i + 1) ⟨m, htm.symm⟩)
  · right
    have him : i + 1 = m := hv_inj htm
    have hsi : sideSize r a k i = 3 := (vertF_deg4_spec hr hf hk hka hk42 i h4).2.2.1
    have hdm : Nat.card (G.neighborSet (vertF r a k m)) = 3 := by
      rw [← him]
      rcases deg_vertF_three_or_four hmin hf hk hka hk42 (i + 1) with h3 | h4''
      · exact h3
      · exact False.elim (h4' h4'')
    have hsm1 : sideSize r a k (m - 1) = 3 := by rw [← him, add_sub_cancel_right]; exact hsi
    have hsm2 : sideSize r a k m ≠ 6 := by rw [← him]; exact h6
    refine ⟨him, ⟨hdm, by omega, by omega⟩, h4⟩
  · exact False.elim (outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 i ⟨m, htm.symm⟩)
  · exact False.elim (outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 i ⟨m, htm.symm⟩)
  · left
    have him : i = m := hv_inj htm
    subst him
    have hdi : Nat.card (G.neighborSet (vertF r a k i)) = 3 := by
      rcases deg_vertF_three_or_four hmin hf hk hka hk42 i with h3 | h4''
      · exact h3
      · exact False.elim (h4 h4'')
    exact ⟨rfl, ⟨hdi, hq, hs⟩⟩

private lemma tgt_out_V0
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) (i : ZMod k)
    (hout : tgt r a k i ∉ Set.range (vertF r a k)) :
    (isQ r a k i ∧ tgt r a k i = (outDart r a k i).snd) ∨
    (isW r a k i ∧ tgt r a k i = (outDart r a k i).snd) ∨
    (isS r a k i ∧ tgt r a k i = (outDart r a k i).snd) ∨
    (isT r a k i ∧ tgt r a k i = (outDart r a k (i + 1)).snd) := by
  classical
  by_cases h4 : Nat.card (G.neighborSet (vertF r a k i)) = 4
  · by_cases h4' : Nat.card (G.neighborSet (vertF r a k (i + 1))) = 4
    · right; left
      exact ⟨⟨h4, h4'⟩, by unfold tgt; rw [if_pos h4, if_pos h4']⟩
    · by_cases h6 : sideSize r a k (i + 1) = 6
      · right; right; right
        have hd3 : Nat.card (G.neighborSet (vertF r a k (i + 1))) = 3 := by
          rcases deg_vertF_three_or_four hmin hf hk hka hk42 (i + 1) with h3 | h4''
          · exact h3
          · exact False.elim (h4' h4'')
        exact ⟨⟨h4, hd3, h6⟩, by unfold tgt; rw [if_pos h4, if_neg h4', if_pos h6]⟩
      · exfalso; apply hout; refine ⟨i + 1, ?_⟩
        unfold tgt; rw [if_pos h4, if_neg h4', if_neg h6]
  · have hd3 : Nat.card (G.neighborSet (vertF r a k i)) = 3 := by
      rcases deg_vertF_three_or_four hmin hf hk hka hk42 i with h3 | h4''
      · exact h3
      · exact False.elim (h4 h4'')
    by_cases hq : sideSize r a k (i - 1) = 4 ∧ sideSize r a k i = 4
    · left
      exact ⟨⟨hd3, hq.1, hq.2⟩, by unfold tgt; rw [if_neg h4, if_pos hq]⟩
    · by_cases hs : sideSize r a k (i - 1) = 6 ∨ sideSize r a k i = 6
      · right; right; left
        exact ⟨⟨hd3, hs⟩, by unfold tgt; rw [if_neg h4, if_neg hq, if_pos hs]⟩
      · exfalso; apply hout; refine ⟨i, ?_⟩
        unfold tgt; rw [if_neg h4, if_neg hq, if_neg hs]

private lemma isT_to_isS (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) (i : ZMod k)
    (hT : isT r a k i) :
    isS r a k (i + 1) ∧
    (outDart r a k (i + 1)).snd = (outDart r a k i).snd ∧
    r (outDart r a k i).symm = (outDart r a k (i + 1)).symm ∧
    faceSize r (outDart r a k i).symm = 3 ∧
    faceSize r (outDart r a k (i + 1)).symm = 3 ∧
    faceSize r (r (outDart r a k (i + 1)).symm) = 6 := by
  obtain ⟨h4, hd3, h6⟩ := hT
  have hsi : sideSize r a k i = 3 := (vertF_deg4_spec hr hf hk hka hk42 i h4).2.2.1
  have h3 := (face_period_three r hsi).2
  have hp1 : faceSuccessor r (dartF r a k i).symm = outDart r a k i := by
    simp [faceSuccessor_apply, outDart]
  have hrinv : r.symm (dartF r a k i).symm = outDart r a k (i + 1) := by
    have h1 : (dartF r a k i).symm = (dartF r a k ((i + 1) - 1)).symm := by rw [add_sub_cancel_right]
    rw [h1]; exact (r_inv_dartF_pred_symm hr hmin hf hk hka hk42 (i + 1)).1 hd3
  rw [hp1, hrinv] at h3
  have hr_eq : r (outDart r a k i).symm = (outDart r a k (i + 1)).symm := h3
  have hsnd : (outDart r a k (i + 1)).snd = (outDart r a k i).snd := by
    have := congrArg (fun d : G.Dart => d.fst) hr_eq
    rw [r_fst r hr] at this; exact this.symm
  have hsz1 : faceSize r (outDart r a k i).symm = 3 := by
    rw [faceSize_outDart_symm hr hmin hf hk hka hk42 i]
    exact (vertF_deg4_spec hr hf hk hka hk42 i h4).2.1
  have hsz2 : faceSize r (outDart r a k (i + 1)).symm = 3 := by
    rw [faceSize_outDart_symm hr hmin hf hk hka hk42 (i + 1), add_sub_cancel_right]
    exact hsi
  have hsz3 : faceSize r (r (outDart r a k (i + 1)).symm) = 6 := by
    rw [faceSize_r_of_symm, SimpleGraph.Dart.symm_symm, faceSize_outDart hka (i + 1), h6]
  exact ⟨⟨hd3, Or.inr h6⟩, hsnd, hr_eq, hsz1, hsz2, hsz3⟩

private lemma isS_dart6 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) (j : ZMod k)
    (hS : isS r a k j) :
    ∃ d6 d3 : G.Dart, d6.fst = (outDart r a k j).snd ∧ d3.fst = (outDart r a k j).snd ∧
      faceSize r d6 = 6 ∧ faceSize r d3 = 3 ∧
      ((sideSize r a k (j - 1) = 6 ∧ d6 = (outDart r a k j).symm ∧ d3 = r d6) ∨
       (sideSize r a k j = 6 ∧ d6 = r (outDart r a k j).symm ∧ d3 = (outDart r a k j).symm)) := by
  obtain ⟨hd3, hs6⟩ := hS
  obtain ⟨_, _, hcases⟩ := vertF_deg3_spec hr hf hk hka hk42 j hd3
  rcases hs6 with hprev | hcurr
  · have hj3 : sideSize r a k j = 3 := by rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    refine ⟨(outDart r a k j).symm, r (outDart r a k j).symm, rfl, r_fst r hr _, ?_, ?_,
      Or.inl ⟨hprev, rfl, rfl⟩⟩
    · rw [faceSize_outDart_symm hr hmin hf hk hka hk42 j, hprev]
    · rw [faceSize_r_of_symm, SimpleGraph.Dart.symm_symm, faceSize_outDart hka j, hj3]
  · have hprev3 : sideSize r a k (j - 1) = 3 := by rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    refine ⟨r (outDart r a k j).symm, (outDart r a k j).symm, r_fst r hr _, rfl, ?_, ?_,
      Or.inr ⟨hcurr, rfl, rfl⟩⟩
    · rw [faceSize_r_of_symm, SimpleGraph.Dart.symm_symm, faceSize_outDart hka j, hcurr]
    · rw [faceSize_outDart_symm hr hmin hf hk hka hk42 j, hprev3]

private lemma defA_darts (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) (m : ZMod k)
    (hA : defA r a k m) :
    (outDart r a k (m - 1)).snd = (outDart r a k m).snd ∧
    r (outDart r a k (m - 1)).symm = (outDart r a k m).symm ∧
    faceSize r (outDart r a k (m - 1)).symm = 3 ∧
    faceSize r (outDart r a k m).symm = 3 ∧
    faceSize r (r (outDart r a k m).symm) = 5 := by
  obtain ⟨h4, h3, hs3, hs5⟩ := hA
  have htri := (face_period_three r hs3).2
  have hp1 : faceSuccessor r (dartF r a k (m - 1)).symm = outDart r a k (m - 1) := by
    simp [faceSuccessor_apply, outDart]
  rw [hp1, (r_inv_dartF_pred_symm hr hmin hf hk hka hk42 m).1 h3] at htri
  have hr_eq : r (outDart r a k (m - 1)).symm = (outDart r a k m).symm := htri
  have hsnd : (outDart r a k (m - 1)).snd = (outDart r a k m).snd := by
    have := congrArg (fun d : G.Dart => d.fst) hr_eq
    rw [r_fst r hr] at this; exact this
  have hsz1 : faceSize r (outDart r a k (m - 1)).symm = 3 := by
    rw [faceSize_outDart_symm hr hmin hf hk hka hk42 (m - 1)]
    exact (vertF_deg4_spec hr hf hk hka hk42 (m - 1) h4).2.1
  have hsz2 : faceSize r (outDart r a k m).symm = 3 := by
    rw [faceSize_outDart_symm hr hmin hf hk hka hk42 m, hs3]
  have hsz3 : faceSize r (r (outDart r a k m).symm) = 5 := by
    rw [faceSize_r_of_symm, SimpleGraph.Dart.symm_symm, faceSize_outDart hka m, hs5]
  exact ⟨hsnd, hr_eq, hsz1, hsz2, hsz3⟩

private lemma defB_darts (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) (j : ZMod k)
    (hB : defB r a k j) :
    faceSize r (r (outDart r a k j).symm).symm = 5 ∧
    faceSize r (faceSuccessor r (r (outDart r a k j).symm)) = 6 ∧
    (triTop r a k (j - 1)).fst = (outDart r a k (j - 2)).snd ∧
    (midDart r a k (j - 1)).symm.fst = (outDart r a k (j - 2)).snd ∧
    r (outDart r a k (j - 2)).symm = (midDart r a k (j - 1)).symm ∧
    r (midDart r a k (j - 1)).symm = triTop r a k (j - 1) ∧
    faceSize r (midDart r a k (j - 1)).symm = 3 ∧
    faceSize r (triTop r a k (j - 1)) = 3 ∧
    faceSize r (r (triTop r a k (j - 1))) = 5 := by
  obtain ⟨h4, h3, hs6, hdx4, h5⟩ := hB
  have hT : isT r a k (j - 1) := ⟨h4, by rwa [sub_add_cancel], by rwa [sub_add_cancel]⟩
  obtain ⟨_, hsnd_eq, hr_eq, _, _, hsz3⟩ := isT_to_isS hr hmin hf hk hka hk42 (j - 1) hT
  rw [sub_add_cancel] at hsnd_eq hr_eq hsz3
  have hd6_5 : faceSize r (r (outDart r a k j).symm).symm = 5 := by
    rw [← faceSize_r_of_symm]; exact h5
  have hd6_6 : faceSize r (faceSuccessor r (r (outDart r a k j).symm)) = 6 := by
    rw [faceSize_faceSuccessor]; exact hsz3
  have hper : r (r (r (r (outDart r a k (j - 1)).symm))) = (outDart r a k (j - 1)).symm := by
    have hfst : (outDart r a k (j - 1)).symm.fst = (outDart r a k j).snd := hsnd_eq.symm
    have hd4' : Nat.card (G.neighborSet (outDart r a k (j - 1)).symm.fst) = 4 := by
      rw [hfst]; exact hdx4
    exact (curvature_eq_deg4 r hr (outDart r a k (j - 1)).symm hd4').1
  rw [hr_eq] at hper
  have hts := triTop_spec hr hmin hf hk hka hk42 (j - 1) h4
  have htsym_eq : (triTop r a k (j - 1)).symm = r (r (outDart r a k j).symm) :=
    r.injective (hts.2.2.2.2.1.trans hper.symm)
  have hsz_rt : faceSize r (r (triTop r a k (j - 1))) = 5 := by
    rw [faceSize_r_of_symm, htsym_eq, h5]
  have hmid := midDart_snd_eq_outDart_pred_snd hr hmin hf hk hka hk42 (j - 1) h4
  have hsub2 : j - 1 - 1 = j - 2 := by ring
  rw [hsub2] at hts hmid
  have hsz_m : faceSize r (midDart r a k (j - 1)).symm = 3 := by
    rw [← hmid.1, faceSize_faceSuccessor, faceSize_outDart hka (j - 2)]
    have h1 := (vertF_deg4_spec hr hf hk hka hk42 (j - 1) h4).2.1
    rwa [hsub2] at h1
  exact ⟨hd6_5, hd6_6, hts.2.1, hmid.2, hmid.1, hts.2.2.2.1, hsz_m, hts.1, hsz_rt⟩

private lemma no_QW_hit (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) (i j : ZMod k)
    (hQi : isQ r a k i) (hWj : isW r a k j) :
    (outDart r a k i).snd ≠ (outDart r a k j).snd := by
  classical
  have : NeZero k := ⟨by omega⟩
  have hv_inj : Function.Injective (vertF r a k) := vertF_inj hr hmin hf hk hka hk42
  obtain ⟨_, hi1, hi2⟩ := hQi
  obtain ⟨hj1, hj2⟩ := hWj
  intro heq
  have hqi1 := quadTop_spec hr hmin hf hk hka hk42 (i - 1) hi1
  have hqi2 := quadTop_spec hr hmin hf hk hka hk42 i hi2
  rw [sub_add_cancel] at hqi1
  have htj2 := triTop_spec hr hmin hf hk hka hk42 (j + 1) hj2
  rw [add_sub_cancel_right] at htj2
  have hmidj := midDart_snd_eq_outDart_pred_snd hr hmin hf hk hka hk42 (j + 1) hj2
  rw [add_sub_cancel_right] at hmidj
  have hne_q : (outDart r a k i).symm ≠ quadTop r a k i := by
    intro h; have := congrArg (fun d : G.Dart => d.snd) h
    change (outDart r a k i).fst = (quadTop r a k i).snd at this
    rw [outDart_fst hr, hqi2.2.2.1] at this
    exact outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 (i + 1) ⟨i, this⟩
  have hle4 := no_deg5_with_two_fours r hf hk (outDart r a k i).snd
    (outDart r a k i).symm (quadTop r a k i) rfl hqi2.2.1 hne_q hqi1.2.2.2.2.2 hqi2.1
  let DQ : Finset G.Dart := {(outDart r a k i).symm, quadTop r a k i}
  let DW : Finset G.Dart := {(outDart r a k j).symm, (midDart r a k (j + 1)).symm, triTop r a k (j + 1)}
  have hDQ2 : DQ.card = 2 := Finset.card_pair hne_q
  have hDW3 : DW.card = 3 := by
    have h12 : (outDart r a k j).symm ≠ (midDart r a k (j + 1)).symm := by
      intro h; have := congrArg (fun d : G.Dart => d.snd) h
      change (outDart r a k j).fst = (midDart r a k (j + 1)).fst at this
      rw [outDart_fst hr, midDart_fst hr] at this
      have := hv_inj this
      have h10 : (1 : ZMod k) = 0 := by linear_combination -this
      have hv := congrArg ZMod.val h10
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv; omega
    have h13 : (outDart r a k j).symm ≠ triTop r a k (j + 1) := by
      intro h; have := congrArg (fun d : G.Dart => d.snd) h
      change (outDart r a k j).fst = (triTop r a k (j + 1)).snd at this
      rw [outDart_fst hr, htj2.2.2.1] at this
      exact outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 (j + 1) ⟨j, this⟩
    have h23 : (midDart r a k (j + 1)).symm ≠ triTop r a k (j + 1) := by
      intro h; have := congrArg (fun d : G.Dart => d.snd) h
      change (midDart r a k (j + 1)).fst = (triTop r a k (j + 1)).snd at this
      rw [midDart_fst hr, htj2.2.2.1] at this
      exact outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 (j + 1) ⟨j + 1, this⟩
    simp only [DW]; rw [Finset.card_insert_of_notMem, Finset.card_pair h23]; simp [h12, h13]
  have hszW : ∀ d ∈ DW, faceSize r d = 3 := by
    intro d hd; simp only [DW, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · rw [faceSize_outDart_symm hr hmin hf hk hka hk42 j]
      exact (vertF_deg4_spec hr hf hk hka hk42 j hj1).2.1
    · rw [← hmidj.1, faceSize_faceSuccessor, faceSize_outDart hka j]
      exact (vertF_deg4_spec hr hf hk hka hk42 j hj1).2.2.1
    · exact htj2.1
  have hdisj : Disjoint DQ DW := by
    rw [Finset.disjoint_left]; intro d hdQ hdW
    have h3 := hszW d hdW
    simp only [DQ, Finset.mem_insert, Finset.mem_singleton] at hdQ
    rcases hdQ with rfl | rfl
    · rw [hqi1.2.2.2.2.2] at h3; omega
    · rw [hqi2.1] at h3; omega
  have hsub : DQ ∪ DW ⊆ Finset.univ.filter (fun d : G.Dart => d.fst = (outDart r a k i).snd) := by
    intro d hd; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ d, ?_⟩
    simp only [Finset.mem_union, DQ, DW, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with (rfl | rfl) | (rfl | rfl | rfl)
    · rfl
    · exact hqi2.2.1
    · exact heq.symm
    · exact hmidj.2.trans heq.symm
    · exact htj2.2.1.trans heq.symm
  have hcard5 : 5 ≤ Nat.card (G.neighborSet (outDart r a k i).snd) := by
    rw [← card_darts_fst]
    calc 5 = DQ.card + DW.card := by omega
      _ = (DQ ∪ DW).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ _ := Finset.card_le_card hsub
  omega

private lemma no_QS_hit (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) (i j : ZMod k)
    (hQi : isQ r a k i) (hSj : isS r a k j) :
    (outDart r a k i).snd ≠ (outDart r a k j).snd := by
  classical
  obtain ⟨_, hi1, hi2⟩ := hQi
  intro heq
  have hqi1 := quadTop_spec hr hmin hf hk hka hk42 (i - 1) hi1
  have hqi2 := quadTop_spec hr hmin hf hk hka hk42 i hi2
  rw [sub_add_cancel] at hqi1
  obtain ⟨d6, d3, h6fst, h3fst, h6sz, h3sz, _⟩ := isS_dart6 hr hmin hf hk hka hk42 j hSj
  have hne_q : (outDart r a k i).symm ≠ quadTop r a k i := by
    intro h; have := congrArg (fun d : G.Dart => d.snd) h
    change (outDart r a k i).fst = (quadTop r a k i).snd at this
    rw [outDart_fst hr, hqi2.2.2.1] at this
    exact outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 (i + 1) ⟨i, this⟩
  have hle3 := no_two_fours_and_six r hf hk (outDart r a k i).snd
    (outDart r a k i).symm (quadTop r a k i) d6
    rfl hqi2.2.1 (h6fst.trans heq.symm)
    hne_q (fun h => by rw [h, h6sz] at hqi1; omega) (fun h => by rw [h, h6sz] at hqi2; omega)
    hqi1.2.2.2.2.2 hqi2.1 h6sz
  let S4 : Finset G.Dart := {(outDart r a k i).symm, quadTop r a k i, d6, d3}
  have hcard4 : S4.card = 4 := by
    have h13 : (outDart r a k i).symm ≠ d6 := fun h => by rw [h, h6sz] at hqi1; omega
    have h14 : (outDart r a k i).symm ≠ d3 := fun h => by rw [h, h3sz] at hqi1; omega
    have h23 : quadTop r a k i ≠ d6 := fun h => by rw [h, h6sz] at hqi2; omega
    have h24 : quadTop r a k i ≠ d3 := fun h => by rw [h, h3sz] at hqi2; omega
    have h34 : d6 ≠ d3 := fun h => by rw [h, h3sz] at h6sz; omega
    simp only [S4]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h34]
    · simp [h23, h24]
    · simp [hne_q, h13, h14]
  have hge4 : 4 ≤ Nat.card (G.neighborSet (outDart r a k i).snd) := by
    rw [← card_darts_fst, ← hcard4]; apply Finset.card_le_card
    intro d hd; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ d, ?_⟩
    simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · rfl
    · exact hqi2.2.1
    · exact h6fst.trans heq.symm
    · exact h3fst.trans heq.symm
  omega

private lemma no_WS_hit (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) (i j : ZMod k)
    (hWi : isW r a k i) (hSj : isS r a k j) :
    (outDart r a k i).snd ≠ (outDart r a k j).snd := by
  classical
  have : NeZero k := ⟨by omega⟩
  have hv_inj : Function.Injective (vertF r a k) := vertF_inj hr hmin hf hk hka hk42
  obtain ⟨hi1, hi2⟩ := hWi
  intro heq
  obtain ⟨d6, _, h6fst, _, h6sz, _, h6cases⟩ := isS_dart6 hr hmin hf hk hka hk42 j hSj
  have hle4 := no_deg5_with_six r hf hk (outDart r a k i).snd d6 (h6fst.trans heq.symm) h6sz
  have hti1 := triTop_spec hr hmin hf hk hka hk42 i hi1
  have hti2 := triTop_spec hr hmin hf hk hka hk42 (i + 1) hi2
  rw [add_sub_cancel_right] at hti2
  have hmidi := midDart_snd_eq_outDart_pred_snd hr hmin hf hk hka hk42 (i + 1) hi2
  rw [add_sub_cancel_right] at hmidi
  have hsz_o : faceSize r (outDart r a k i).symm = 3 := hti1.2.2.2.2.2
  have hsz_m : faceSize r (midDart r a k (i + 1)).symm = 3 := by
    rw [← hmidi.1, faceSize_faceSuccessor, faceSize_outDart hka i]
    exact (vertF_deg4_spec hr hf hk hka hk42 i hi1).2.2.1
  have hsz_t : faceSize r (triTop r a k (i + 1)) = 3 := hti2.1
  have hge4 : 4 ≤ Nat.card (G.neighborSet (outDart r a k i).snd) := by
    let S4 : Finset G.Dart := {(outDart r a k i).symm, (midDart r a k (i + 1)).symm, triTop r a k (i + 1), d6}
    have h12 : (outDart r a k i).symm ≠ (midDart r a k (i + 1)).symm := by
      intro h; have := congrArg (fun d : G.Dart => d.snd) h
      change (outDart r a k i).fst = (midDart r a k (i + 1)).fst at this
      rw [outDart_fst hr, midDart_fst hr] at this
      have := hv_inj this
      have h10 : (1 : ZMod k) = 0 := by linear_combination -this
      have hv := congrArg ZMod.val h10
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv; omega
    have h13 : (outDart r a k i).symm ≠ triTop r a k (i + 1) := by
      intro h; have := congrArg (fun d : G.Dart => d.snd) h
      change (outDart r a k i).fst = (triTop r a k (i + 1)).snd at this
      rw [outDart_fst hr, hti2.2.2.1] at this
      exact outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 (i + 1) ⟨i, this⟩
    have h23 : (midDart r a k (i + 1)).symm ≠ triTop r a k (i + 1) := by
      intro h; have := congrArg (fun d : G.Dart => d.snd) h
      change (midDart r a k (i + 1)).fst = (triTop r a k (i + 1)).snd at this
      rw [midDart_fst hr, hti2.2.2.1] at this
      exact outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 (i + 1) ⟨i + 1, this⟩
    have h14 : (outDart r a k i).symm ≠ d6 := fun h => by rw [h, h6sz] at hsz_o; omega
    have h24 : (midDart r a k (i + 1)).symm ≠ d6 := fun h => by rw [h, h6sz] at hsz_m; omega
    have h34 : triTop r a k (i + 1) ≠ d6 := fun h => by rw [h, h6sz] at hsz_t; omega
    have hcard4 : S4.card = 4 := by
      simp only [S4]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h34]
      · simp [h23, h24]
      · simp [h12, h13, h14]
    rw [← card_darts_fst, ← hcard4]; apply Finset.card_le_card
    intro d hd; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ d, ?_⟩
    simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · rfl
    · exact hmidi.2
    · exact hti2.2.1
    · exact h6fst.trans heq.symm
  have hd4 : Nat.card (G.neighborSet (outDart r a k i).snd) = 4 := by omega
  have hfst_t : (triTop r a k i).symm.fst = (outDart r a k i).snd := hti1.2.2.1
  have hd4' : Nat.card (G.neighborSet (triTop r a k i).symm.fst) = 4 := by rw [hfst_t]; exact hd4
  have ⟨_, _, hfilt⟩ := darts_fst_eq_cycle_image r hr (triTop r a k i).symm
  rw [hd4'] at hfilt
  have hmem : d6 ∈ Finset.univ.filter (fun e : G.Dart => e.fst = (triTop r a k i).symm.fst) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ d6, (h6fst.trans heq.symm).trans hfst_t.symm⟩
  rw [hfilt] at hmem; simp only [Finset.mem_image, Finset.mem_range] at hmem
  obtain ⟨t, ht, hdt⟩ := hmem
  have hr1 : r (triTop r a k i).symm = (outDart r a k i).symm := hti1.2.2.2.2.1
  have hr2 : r (outDart r a k i).symm = (midDart r a k (i + 1)).symm := hmidi.1
  have hr3 : r (midDart r a k (i + 1)).symm = triTop r a k (i + 1) := hti2.2.2.2.1
  have hd6_eq : d6 = (triTop r a k i).symm := by
    interval_cases t
    · exact hdt.symm
    · exfalso; simp only [Function.iterate_one, hr1] at hdt; rw [← hdt, hsz_o] at h6sz; omega
    · exfalso; simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hr1, hr2] at hdt
      rw [← hdt, hsz_m] at h6sz; omega
    · exfalso; simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hr1, hr2, hr3] at hdt
      rw [← hdt, hsz_t] at h6sz; omega
  obtain ⟨hper, _, _⟩ := curvature_eq_deg4 r hr (triTop r a k i).symm hd4'
  rw [hr1, hr2, hr3] at hper
  rcases h6cases with ⟨_, h6o, _⟩ | ⟨_, h6ro, _⟩
  · have h1 : (outDart r a k j).symm = (triTop r a k i).symm := h6o.symm.trans hd6_eq
    have hsnd := congrArg (fun d : G.Dart => d.snd) h1
    change (outDart r a k j).fst = (triTop r a k i).fst at hsnd
    rw [outDart_fst hr, hti1.2.1] at hsnd
    exact outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 (i - 1) ⟨j, hsnd⟩
  · have h1 : (outDart r a k j).symm = triTop r a k (i + 1) :=
      r.injective (h6ro.symm.trans (hd6_eq.trans hper.symm))
    have hsnd := congrArg (fun d : G.Dart => d.snd) h1
    change (outDart r a k j).fst = (triTop r a k (i + 1)).snd at hsnd
    rw [outDart_fst hr, hti2.2.2.1] at hsnd
    exact outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 (i + 1) ⟨j, hsnd⟩

private lemma count_5_le (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) [NeZero k] (x : Fin n) :
    open Classical in
    (Finset.univ.filter (fun m : ZMod k => defA r a k m ∧ (outDart r a k m).snd = x)).card +
    (Finset.univ.filter (fun j : ZMod k => defB r a k j ∧ (outDart r a k (j - 2)).snd = x)).card ≤
    (Finset.univ.filter (fun d : G.Dart => d.fst = x ∧ faceSize r d = 5)).card := by
  classical
  have hv_inj : Function.Injective (vertF r a k) := vertF_inj hr hmin hf hk hka hk42
  let SA := Finset.univ.filter (fun m : ZMod k => defA r a k m ∧ (outDart r a k m).snd = x)
  let SB := Finset.univ.filter (fun j : ZMod k => defB r a k j ∧ (outDart r a k (j - 2)).snd = x)
  let D5 := Finset.univ.filter (fun d : G.Dart => d.fst = x ∧ faceSize r d = 5)
  let fA : ZMod k → G.Dart := fun m => r (outDart r a k m).symm
  let fB : ZMod k → G.Dart := fun j => r (triTop r a k (j - 1))
  have hinjA : Set.InjOn fA (SA : Set (ZMod k)) := by
    intro m1 _ m2 _ h
    have h1 : (outDart r a k m1).symm = (outDart r a k m2).symm := r.injective h
    have := congrArg (fun d : G.Dart => d.snd) h1
    change (outDart r a k m1).fst = (outDart r a k m2).fst at this
    rw [outDart_fst hr, outDart_fst hr] at this; exact hv_inj this
  have hinjB : Set.InjOn fB (SB : Set (ZMod k)) := by
    intro j1 _ j2 _ h
    have h1 : triTop r a k (j1 - 1) = triTop r a k (j2 - 1) := r.injective h
    have h2 : midDart r a k (j1 - 1) = midDart r a k (j2 - 1) := (faceSuccessor r).injective h1
    have := congrArg (fun d : G.Dart => d.fst) h2
    rw [midDart_fst hr, midDart_fst hr] at this
    have := hv_inj this; linear_combination this
  have hdisj : Disjoint (SA.image fA) (SB.image fB) := by
    rw [Finset.disjoint_left]; intro d hdA hdB
    simp only [Finset.mem_image] at hdA hdB
    obtain ⟨m, _, rfl⟩ := hdA; obtain ⟨j, hj, hfeq⟩ := hdB
    have hdj : defB r a k j := (Finset.mem_filter.mp hj).2.1
    have h1 : triTop r a k (j - 1) = (outDart r a k m).symm := r.injective hfeq
    have hts := triTop_spec hr hmin hf hk hka hk42 (j - 1) hdj.1
    have hsnd := congrArg (fun d : G.Dart => d.snd) h1
    rw [hts.2.2.1] at hsnd
    change (outDart r a k (j - 1)).snd = (outDart r a k m).fst at hsnd
    rw [outDart_fst hr] at hsnd
    exact outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 (j - 1) ⟨m, hsnd.symm⟩
  have hsub : SA.image fA ∪ SB.image fB ⊆ D5 := by
    intro d hd; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ d, ?_⟩
    simp only [Finset.mem_union, Finset.mem_image] at hd
    rcases hd with ⟨m, hm, rfl⟩ | ⟨j, hj, rfl⟩
    · have ⟨hmA, hmx⟩ := (Finset.mem_filter.mp hm).2
      have hda := defA_darts hr hmin hf hk hka hk42 m hmA
      exact ⟨(r_fst r hr _).trans hmx, hda.2.2.2.2⟩
    · have ⟨hjB, hjx⟩ := (Finset.mem_filter.mp hj).2
      have hdb := defB_darts hr hmin hf hk hka hk42 j hjB
      exact ⟨(r_fst r hr _).trans (hdb.2.2.1.trans hjx), hdb.2.2.2.2.2.2.2.2⟩
  calc SA.card + SB.card
      = (SA.image fA).card + (SB.image fB).card := by
          rw [Finset.card_image_of_injOn hinjA, Finset.card_image_of_injOn hinjB]
    _ = (SA.image fA ∪ SB.image fB).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ D5.card := Finset.card_le_card hsub

private lemma count_6_le (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) [NeZero k] (x : Fin n) :
    open Classical in
    (Finset.univ.filter (fun j : ZMod k => defB r a k j ∧ (r (outDart r a k j).symm).snd = x)).card ≤
    (Finset.univ.filter (fun d : G.Dart => d.fst = x ∧ faceSize r d = 6)).card := by
  classical
  have hv_inj : Function.Injective (vertF r a k) := vertF_inj hr hmin hf hk hka hk42
  let SB1 := Finset.univ.filter (fun j : ZMod k => defB r a k j ∧ (r (outDart r a k j).symm).snd = x)
  let D6 := Finset.univ.filter (fun d : G.Dart => d.fst = x ∧ faceSize r d = 6)
  let f6 : ZMod k → G.Dart := fun j => faceSuccessor r (r (outDart r a k j).symm)
  have hinj : Set.InjOn f6 (SB1 : Set (ZMod k)) := by
    intro j1 _ j2 _ h
    have h1 : faceSuccessor r (outDart r a k j1) = faceSuccessor r (outDart r a k j2) :=
      (faceSuccessor r).injective h
    have h2 : outDart r a k j1 = outDart r a k j2 := (faceSuccessor r).injective h1
    have := congrArg (fun d : G.Dart => d.fst) h2
    rw [outDart_fst hr, outDart_fst hr] at this; exact hv_inj this
  rw [← Finset.card_image_of_injOn hinj]
  apply Finset.card_le_card
  intro d hd; simp only [Finset.mem_image] at hd
  obtain ⟨j, hj, rfl⟩ := hd
  have ⟨hjB, hjx⟩ := (Finset.mem_filter.mp hj).2
  have hdb := defB_darts hr hmin hf hk hka hk42 j hjB
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, (faceSuccessor_fst r hr _).trans hjx, hdb.2.1⟩

private lemma charge_in_V0 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) [NeZero k] (m : ZMod k) :
    adjCharge r a k (vertF r a k m) ≤ curvature r (vertF r a k m) - (k : ℚ)⁻¹ := by
  classical
  have hv_inj : Function.Injective (vertF r a k) := vertF_inj hr hmin hf hk hka hk42
  let x := vertF r a k m
  let F := Finset.univ.filter (fun i : ZMod k => tgt r a k i = x)
  let FA0 := Finset.univ.filter (fun j : ZMod k => defA r a k j ∧ vertF r a k j = x)
  let FA1 := Finset.univ.filter (fun j : ZMod k => defA r a k j ∧ vertF r a k (j + 1) = x)
  let FA2 := Finset.univ.filter (fun j : ZMod k => defA r a k j ∧ (outDart r a k j).snd = x)
  let FB0 := Finset.univ.filter (fun j : ZMod k => defB r a k j ∧ (outDart r a k j).snd = x)
  let FB1 := Finset.univ.filter (fun j : ZMod k => defB r a k j ∧ (r (outDart r a k j).symm).snd = x)
  let FB2 := Finset.univ.filter (fun j : ZMod k => defB r a k j ∧ (outDart r a k (j - 2)).snd = x)
  change (F.card : ℚ) * (1 / 41) - (FA0.card : ℚ) * (19 / 1230) +
    (FA1.card : ℚ) * (11 / 1230) + (FA2.card : ℚ) * (8 / 1230) -
    (FB0.card : ℚ) * (20 / 1230) + (FB1.card : ℚ) * (10 / 1230) +
    (FB2.card : ℚ) * (10 / 1230) ≤ curvature r (vertF r a k m) - (k : ℚ)⁻¹
  have hFA2_0 : FA2 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
    exact outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 i ⟨m, (Finset.mem_filter.mp hi).2.2.symm⟩
  have hFB0_0 : FB0 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
    exact outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 i ⟨m, (Finset.mem_filter.mp hi).2.2.symm⟩
  have hFB1_0 : FB1 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
    have ⟨hjB, hjm⟩ := (Finset.mem_filter.mp hj).2
    exact y_not_mem_range_vertF hr hmin hf hk hka hk42 j hjB.2.2.1 hjB.2.2.2.2 ⟨m, hjm.symm⟩
  have hFB2_0 : FB2 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
    exact outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 (j - 2) ⟨m, (Finset.mem_filter.mp hj).2.2.symm⟩
  rw [hFA2_0, hFB0_0, hFB1_0, hFB2_0]
  simp only [Finset.card_empty, Nat.cast_zero, zero_mul, add_zero, sub_zero]
  have hFsub2 : F ⊆ {m, m - 1} := by
    intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases tgt_in_V0 hr hmin hf hk hka hk42 i m (Finset.mem_filter.mp hi).2 with ⟨rfl, _⟩ | ⟨h1, _, _⟩
    · left; rfl
    · right; linear_combination h1
  have hF_le2 : F.card ≤ 2 := (Finset.card_le_card hFsub2).trans Finset.card_le_two
  by_cases hAm : defA r a k m
  · have hFA0_eq : FA0 = {m} := by
      ext i; simp only [FA0, x, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => hv_inj h.2, by rintro rfl; exact ⟨hAm, rfl⟩⟩
    have hFA1_0 : FA1 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
      have ⟨hAi, him⟩ := (Finset.mem_filter.mp hi).2
      have hi_eq : i = m - 1 := by have := hv_inj him; linear_combination this
      rw [hi_eq] at hAi; have := hAm.1; have := hAi.2.1; omega
    rw [hFA0_eq, hFA1_0, Finset.card_singleton, Finset.card_empty]
    obtain ⟨_, hcurv, _⟩ := vertF_deg3_spec hr hf hk hka hk42 m hAm.2.1
    rw [hcurv, hAm.2.2.1, hAm.2.2.2]
    have hF2q : (F.card : ℚ) ≤ 2 := by exact_mod_cast hF_le2
    norm_num; linarith
  · have hFA0_0 : FA0 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
      have ⟨hAi, him⟩ := (Finset.mem_filter.mp hi).2
      rw [hv_inj him] at hAi; exact hAm hAi
    rw [hFA0_0, Finset.card_empty]
    by_cases hAm1 : defA r a k (m - 1)
    · have hFA1_eq : FA1 = {m - 1} := by
        ext i; simp only [FA1, x, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; have := hv_inj h.2; linear_combination this
        · rintro rfl; exact ⟨hAm1, by ring⟩
      have hF_le1 : F.card ≤ 1 := by
        have hsub : F ⊆ {m} := by
          intro i hi; rw [Finset.mem_singleton]
          rcases tgt_in_V0 hr hmin hf hk hka hk42 i m (Finset.mem_filter.mp hi).2 with ⟨rfl, _⟩ | ⟨h1, _, hdeg4⟩
          · rfl
          · exfalso; have hi_eq : i = m - 1 := by linear_combination h1
            rw [hi_eq] at hdeg4; have := hAm1.2.1; omega
        exact (Finset.card_le_card hsub).trans (by simp)
      rw [hFA1_eq, Finset.card_singleton]
      have hs_prev : sideSize r a k (m - 1) = 5 := hAm1.2.2.2
      have hdm : Nat.card (G.neighborSet (vertF r a k m)) = 3 :=
        deg_eq_three_of_side_ge_four hr hmin hf hk hka hk42 m (Or.inr (by omega))
      obtain ⟨_, hcurv, hcases⟩ := vertF_deg3_spec hr hf hk hka hk42 m hdm
      have hs_curr : sideSize r a k m = 3 := by
        rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      rw [hcurv, hs_prev, hs_curr]
      have hF1q : (F.card : ℚ) ≤ 1 := by exact_mod_cast hF_le1
      norm_num; linarith
    · have hFA1_0 : FA1 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
        have ⟨hAi, him⟩ := (Finset.mem_filter.mp hi).2
        have hi_eq : i = m - 1 := by have := hv_inj him; linear_combination this
        rw [hi_eq] at hAi; exact hAm1 hAi
      rw [hFA1_0, Finset.card_empty]
      simp only [Nat.cast_zero, zero_mul, sub_zero, add_zero]
      by_cases hFempty : F = ∅
      · rw [hFempty, Finset.card_empty, Nat.cast_zero, zero_mul]
        rcases deg_vertF_three_or_four hmin hf hk hka hk42 m with hd3 | hd4
        · obtain ⟨_, hcurv, hcases⟩ := vertF_deg3_spec hr hf hk hka hk42 m hd3
          set s1 := sideSize r a k (m - 1); set s2 := sideSize r a k m
          have hs1 : 3 ≤ s1 := hf _; have hs2 : 3 ≤ s2 := hf _
          rcases hcases with ⟨h13, h26⟩ | ⟨h23, h16⟩ | ⟨h14, h24⟩
          · rw [hcurv, h13]; interval_cases s2 <;> norm_num <;> linarith
          · rw [hcurv, h23]; interval_cases s1 <;> norm_num <;> linarith
          · rw [hcurv, h14, h24]; norm_num; linarith
        · rw [(vertF_deg4_spec hr hf hk hka hk42 m hd4).2.2.2.2]; ring_nf; rfl
      · obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr hFempty
        have hmE : isE r a k m := by
          rcases tgt_in_V0 hr hmin hf hk hka hk42 i0 m (Finset.mem_filter.mp hi0).2 with ⟨_, h⟩ | ⟨_, h, _⟩ <;> exact h
        obtain ⟨_, hcurv, hcases⟩ := vertF_deg3_spec hr hf hk hka hk42 m hmE.1
        set s1 := sideSize r a k (m - 1); set s2 := sideSize r a k m
        have hs1 : 3 ≤ s1 := hf _; have hs2 : 3 ≤ s2 := hf _
        have hF2q : (F.card : ℚ) ≤ 2 := by exact_mod_cast hF_le2
        rcases hcases with ⟨h13, h26⟩ | ⟨h23, h16⟩ | ⟨h14, h24⟩
        · have h25 : s2 ≤ 5 := by have := hmE.2.2; omega
          by_cases hs2_5 : s2 = 5
          · have hF_le1 : F.card ≤ 1 := by
              have hsub : F ⊆ {m} := by
                intro i hi; rw [Finset.mem_singleton]
                rcases tgt_in_V0 hr hmin hf hk hka hk42 i m (Finset.mem_filter.mp hi).2 with ⟨rfl, _⟩ | ⟨h1, _, hdeg4⟩
                · rfl
                · exfalso; have hi_eq : i = m - 1 := by linear_combination h1
                  rw [hi_eq] at hdeg4; exact hAm ⟨hdeg4, hmE.1, h13, hs2_5⟩
              exact (Finset.card_le_card hsub).trans (by simp)
            have hF1q : (F.card : ℚ) ≤ 1 := by exact_mod_cast hF_le1
            rw [hcurv, h13, hs2_5]; norm_num; linarith
          · have h24' : s2 ≤ 4 := by omega
            rw [hcurv, h13]; interval_cases s2 <;> norm_num <;> linarith
        · have h15 : s1 ≤ 5 := by have := hmE.2.2; omega
          by_cases hs1_5 : s1 = 5
          · have hd3_m1 : Nat.card (G.neighborSet (vertF r a k (m - 1))) = 3 :=
              deg_eq_three_of_side_ge_four hr hmin hf hk hka hk42 (m - 1) (Or.inl (by omega))
            have hF_le1 : F.card ≤ 1 := by
              have hsub : F ⊆ {m} := by
                intro i hi; rw [Finset.mem_singleton]
                rcases tgt_in_V0 hr hmin hf hk hka hk42 i m (Finset.mem_filter.mp hi).2 with ⟨rfl, _⟩ | ⟨h1, _, hdeg4⟩
                · rfl
                · exfalso; have hi_eq : i = m - 1 := by linear_combination h1
                  rw [hi_eq] at hdeg4; omega
              exact (Finset.card_le_card hsub).trans (by simp)
            have hF1q : (F.card : ℚ) ≤ 1 := by exact_mod_cast hF_le1
            rw [hcurv, h23, hs1_5]; norm_num; linarith
          · have h14' : s1 ≤ 4 := by omega
            rw [hcurv, h23]; interval_cases s1 <;> norm_num <;> linarith
        · exact False.elim (hmE.2.1 ⟨h14, h24⟩)

private lemma charge_out_Q (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) [NeZero k]
    (hnot_quad : ¬ ∀ j : ZMod k, sideSize r a k j = 4)
    (x : Fin n) (hxV : x ∉ Set.range (vertF r a k))
    (i0 : ZMod k) (ht0 : tgt r a k i0 = x) (hQ0 : isQ r a k i0) :
    adjCharge r a k x ≤ curvature r x := by
  classical
  have hv_inj : Function.Injective (vertF r a k) := vertF_inj hr hmin hf hk hka hk42
  let F := Finset.univ.filter (fun i : ZMod k => tgt r a k i = x)
  let FA0 := Finset.univ.filter (fun j : ZMod k => defA r a k j ∧ vertF r a k j = x)
  let FA1 := Finset.univ.filter (fun j : ZMod k => defA r a k j ∧ vertF r a k (j + 1) = x)
  let FA2 := Finset.univ.filter (fun j : ZMod k => defA r a k j ∧ (outDart r a k j).snd = x)
  let FB0 := Finset.univ.filter (fun j : ZMod k => defB r a k j ∧ (outDart r a k j).snd = x)
  let FB1 := Finset.univ.filter (fun j : ZMod k => defB r a k j ∧ (r (outDart r a k j).symm).snd = x)
  let FB2 := Finset.univ.filter (fun j : ZMod k => defB r a k j ∧ (outDart r a k (j - 2)).snd = x)
  change (F.card : ℚ) * (1 / 41) - (FA0.card : ℚ) * (19 / 1230) +
    (FA1.card : ℚ) * (11 / 1230) + (FA2.card : ℚ) * (8 / 1230) -
    (FB0.card : ℚ) * (20 / 1230) + (FB1.card : ℚ) * (10 / 1230) +
    (FB2.card : ℚ) * (10 / 1230) ≤ curvature r x
  have hFA0_0 : FA0 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro m hm; exact hxV ⟨m, (Finset.mem_filter.mp hm).2.2⟩
  have hFA1_0 : FA1 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro m hm; exact hxV ⟨m + 1, (Finset.mem_filter.mp hm).2.2⟩
  have hx0 : (outDart r a k i0).snd = x := by
    rcases tgt_out_V0 hmin hf hk hka hk42 i0 (ht0 ▸ hxV) with ⟨_, h⟩ | ⟨hW, _⟩ | ⟨hS, _⟩ | ⟨hT, _⟩
    · exact h.symm.trans ht0
    · exact False.elim (by have := hQ0.1; have := hW.1; omega)
    · exact False.elim (by have := hQ0.2.1; have := hQ0.2.2; rcases hS.2 with h | h <;> omega)
    · exact False.elim (by have := hQ0.1; have := hT.1; omega)
  have hqi1 := quadTop_spec hr hmin hf hk hka hk42 (i0 - 1) hQ0.2.1
  have hqi2 := quadTop_spec hr hmin hf hk hka hk42 i0 hQ0.2.2
  rw [sub_add_cancel] at hqi1
  have hne_q : (outDart r a k i0).symm ≠ quadTop r a k i0 := by
    intro h; have := congrArg (fun d : G.Dart => d.snd) h
    change (outDart r a k i0).fst = (quadTop r a k i0).snd at this
    rw [outDart_fst hr, hqi2.2.2.1] at this
    exact outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 (i0 + 1) ⟨i0, this⟩
  have hle4 := no_deg5_with_two_fours r hf hk x (outDart r a k i0).symm (quadTop r a k i0)
    hx0 (hqi2.2.1.trans hx0) hne_q hqi1.2.2.2.2.2 hqi2.1
  have hF_le1 : F.card ≤ 1 := by
    have hsub : F ⊆ {i0} := by
      intro i hi; rw [Finset.mem_singleton]
      have hti : tgt r a k i = x := (Finset.mem_filter.mp hi).2
      rcases tgt_out_V0 hmin hf hk hka hk42 i (hti ▸ hxV) with ⟨hQi, hxi⟩ | ⟨hWi, hxi⟩ | ⟨hSi, hxi⟩ | ⟨hTi, hxi⟩
      · by_contra hne
        exact quad_u_ne hr hmin hf hk hka hk42 hne hQi.2.1 hQi.2.2 hQ0.2.1 hQ0.2.2 ((hxi.symm.trans hti).trans hx0.symm)
      · exact False.elim (no_QW_hit hr hmin hf hk hka hk42 i0 i hQ0 hWi (hx0.trans (hxi.symm.trans hti).symm))
      · exact False.elim (no_QS_hit hr hmin hf hk hka hk42 i0 i hQ0 hSi (hx0.trans (hxi.symm.trans hti).symm))
      · exact False.elim (no_QS_hit hr hmin hf hk hka hk42 i0 (i + 1) hQ0
          (isT_to_isS hr hmin hf hk hka hk42 i hTi).1 (hx0.trans (hxi.symm.trans hti).symm))
    exact (Finset.card_le_card hsub).trans (by simp)
  have hFA2_0 : FA2 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro m hm
    have ⟨hmA, hmx⟩ := (Finset.mem_filter.mp hm).2
    have hda := defA_darts hr hmin hf hk hka hk42 m hmA
    have hne_o : (outDart r a k (m - 1)).symm ≠ (outDart r a k m).symm := by
      intro h; have := congrArg (fun d : G.Dart => d.snd) h
      change (outDart r a k (m - 1)).fst = (outDart r a k m).fst at this
      rw [outDart_fst hr, outDart_fst hr] at this
      have := hv_inj this
      have h10 : (1 : ZMod k) = 0 := by linear_combination -this
      have hv := congrArg ZMod.val h10
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv; omega
    let D5 : Finset G.Dart := {(outDart r a k i0).symm, quadTop r a k i0,
      (outDart r a k (m - 1)).symm, (outDart r a k m).symm, r (outDart r a k m).symm}
    have hcard5 : D5.card = 5 := by
      have h13 : (outDart r a k i0).symm ≠ (outDart r a k (m - 1)).symm := fun h => by
        have := hqi1.2.2.2.2.2; rw [h, hda.2.2.1] at this; omega
      have h14 : (outDart r a k i0).symm ≠ (outDart r a k m).symm := fun h => by
        have := hqi1.2.2.2.2.2; rw [h, hda.2.2.2.1] at this; omega
      have h15 : (outDart r a k i0).symm ≠ r (outDart r a k m).symm := fun h => by
        have := hqi1.2.2.2.2.2; rw [h, hda.2.2.2.2] at this; omega
      have h23 : quadTop r a k i0 ≠ (outDart r a k (m - 1)).symm := fun h => by
        have := hqi2.1; rw [h, hda.2.2.1] at this; omega
      have h24 : quadTop r a k i0 ≠ (outDart r a k m).symm := fun h => by
        have := hqi2.1; rw [h, hda.2.2.2.1] at this; omega
      have h25 : quadTop r a k i0 ≠ r (outDart r a k m).symm := fun h => by
        have := hqi2.1; rw [h, hda.2.2.2.2] at this; omega
      have h35 : (outDart r a k (m - 1)).symm ≠ r (outDart r a k m).symm := fun h => by
        have := hda.2.2.1; rw [h, hda.2.2.2.2] at this; omega
      have h45 : (outDart r a k m).symm ≠ r (outDart r a k m).symm := fun h => by
        have := hda.2.2.2.1; rw [h, hda.2.2.2.2] at this; omega
      simp only [D5]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_pair h45]
      · simp [hne_o, h35]
      · simp [h23, h24, h25]
      · simp [hne_q, h13, h14, h15]
    have hge5 : 5 ≤ Nat.card (G.neighborSet x) := by
      rw [← card_darts_fst, ← hcard5]; apply Finset.card_le_card
      intro d hd; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ d, ?_⟩
      simp only [D5, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · exact hx0
      · exact hqi2.2.1.trans hx0
      · exact hda.1.trans hmx
      · exact hmx
      · exact (r_fst r hr _).trans hmx
    omega
  have hFB1_0 : FB1 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
    have ⟨hjB, hjx⟩ := (Finset.mem_filter.mp hj).2
    have hdb := defB_darts hr hmin hf hk hka hk42 j hjB
    let d6 := faceSuccessor r (r (outDart r a k j).symm)
    let d5 := (r (outDart r a k j).symm).symm
    have hd6_sz : faceSize r d6 = 6 := hdb.2.1
    have hd5_sz : faceSize r d5 = 5 := hdb.1
    have hle3 := no_two_fours_and_six r hf hk x (outDart r a k i0).symm (quadTop r a k i0) d6
      hx0 (hqi2.2.1.trans hx0) ((faceSuccessor_fst r hr _).trans hjx)
      hne_q (fun h => by have := hqi1.2.2.2.2.2; rw [h, hd6_sz] at this; omega)
      (fun h => by have := hqi2.1; rw [h, hd6_sz] at this; omega)
      hqi1.2.2.2.2.2 hqi2.1 hd6_sz
    let D4 : Finset G.Dart := {(outDart r a k i0).symm, quadTop r a k i0, d6, d5}
    have hcard4 : D4.card = 4 := by
      have h13 : (outDart r a k i0).symm ≠ d6 := fun h => by have := hqi1.2.2.2.2.2; rw [h, hd6_sz] at this; omega
      have h14 : (outDart r a k i0).symm ≠ d5 := fun h => by have := hqi1.2.2.2.2.2; rw [h, hd5_sz] at this; omega
      have h23 : quadTop r a k i0 ≠ d6 := fun h => by have := hqi2.1; rw [h, hd6_sz] at this; omega
      have h24 : quadTop r a k i0 ≠ d5 := fun h => by have := hqi2.1; rw [h, hd5_sz] at this; omega
      have h34 : d6 ≠ d5 := fun h => by rw [h, hd5_sz] at hd6_sz; omega
      simp only [D4]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h34]
      · simp [h23, h24]
      · simp [hne_q, h13, h14]
    have hge4 : 4 ≤ Nat.card (G.neighborSet x) := by
      rw [← card_darts_fst, ← hcard4]; apply Finset.card_le_card
      intro d hd; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ d, ?_⟩
      simp only [D4, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact hx0
      · exact hqi2.2.1.trans hx0
      · exact (faceSuccessor_fst r hr _).trans hjx
      · exact hjx
    omega
  have hFB2_0 : FB2 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
    have ⟨hjB, hjx⟩ := (Finset.mem_filter.mp hj).2
    have hdb := defB_darts hr hmin hf hk hka hk42 j hjB
    have hts := triTop_spec hr hmin hf hk hka hk42 (j - 1) hjB.1
    have hne_mt : (midDart r a k (j - 1)).symm ≠ triTop r a k (j - 1) := by
      intro h; have := congrArg (fun d : G.Dart => d.snd) h
      change (midDart r a k (j - 1)).fst = (triTop r a k (j - 1)).snd at this
      rw [midDart_fst hr, hts.2.2.1] at this
      exact outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 (j - 1) ⟨j - 1, this⟩
    let D5 : Finset G.Dart := {(outDart r a k i0).symm, quadTop r a k i0,
      (midDart r a k (j - 1)).symm, triTop r a k (j - 1), r (triTop r a k (j - 1))}
    have hcard5 : D5.card = 5 := by
      have h13 : (outDart r a k i0).symm ≠ (midDart r a k (j - 1)).symm := fun h => by
        have := hqi1.2.2.2.2.2; rw [h, hdb.2.2.2.2.2.2.1] at this; omega
      have h14 : (outDart r a k i0).symm ≠ triTop r a k (j - 1) := fun h => by
        have := hqi1.2.2.2.2.2; rw [h, hdb.2.2.2.2.2.2.2.1] at this; omega
      have h15 : (outDart r a k i0).symm ≠ r (triTop r a k (j - 1)) := fun h => by
        have := hqi1.2.2.2.2.2; rw [h, hdb.2.2.2.2.2.2.2.2] at this; omega
      have h23 : quadTop r a k i0 ≠ (midDart r a k (j - 1)).symm := fun h => by
        have := hqi2.1; rw [h, hdb.2.2.2.2.2.2.1] at this; omega
      have h24 : quadTop r a k i0 ≠ triTop r a k (j - 1) := fun h => by
        have := hqi2.1; rw [h, hdb.2.2.2.2.2.2.2.1] at this; omega
      have h25 : quadTop r a k i0 ≠ r (triTop r a k (j - 1)) := fun h => by
        have := hqi2.1; rw [h, hdb.2.2.2.2.2.2.2.2] at this; omega
      have h35 : (midDart r a k (j - 1)).symm ≠ r (triTop r a k (j - 1)) := fun h => by
        have := hdb.2.2.2.2.2.2.1; rw [h, hdb.2.2.2.2.2.2.2.2] at this; omega
      have h45 : triTop r a k (j - 1) ≠ r (triTop r a k (j - 1)) := fun h => by
        have := hdb.2.2.2.2.2.2.2.1; rw [h, hdb.2.2.2.2.2.2.2.2] at this; omega
      simp only [D5]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_pair h45]
      · simp [hne_mt, h35]
      · simp [h23, h24, h25]
      · simp [hne_q, h13, h14, h15]
    have hge5 : 5 ≤ Nat.card (G.neighborSet x) := by
      rw [← card_darts_fst, ← hcard5]; apply Finset.card_le_card
      intro d hd; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ d, ?_⟩
      simp only [D5, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · exact hx0
      · exact hqi2.2.1.trans hx0
      · exact hdb.2.2.2.1.trans hjx
      · exact hdb.2.2.1.trans hjx
      · exact (r_fst r hr _).trans (hdb.2.2.1.trans hjx)
    omega
  rw [hFA0_0, hFA1_0, hFA2_0, hFB1_0, hFB2_0]
  simp only [Finset.card_empty, Nat.cast_zero, zero_mul, sub_zero, add_zero]
  have hc : (1 / 30 : ℚ) ≤ curvature r x := by
    rw [← hx0]; exact quad_run_curv hr hmin hf hk hka hk42 hnot_quad i0 hQ0.2.1 hQ0.2.2
  have hF1q : (F.card : ℚ) ≤ 1 := by exact_mod_cast hF_le1
  have hB0_nn : (0 : ℚ) ≤ (FB0.card : ℚ) * (20 / 1230) := by positivity
  linarith

private lemma charge_out_W (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) [NeZero k]
    (hnot_deg4 : ¬ ∀ j : ZMod k, Nat.card (G.neighborSet (vertF r a k j)) = 4)
    (x : Fin n) (hxV : x ∉ Set.range (vertF r a k))
    (i0 : ZMod k) (ht0 : tgt r a k i0 = x) (hW0 : isW r a k i0) :
    adjCharge r a k x ≤ curvature r x := by
  classical
  have hv_inj : Function.Injective (vertF r a k) := vertF_inj hr hmin hf hk hka hk42
  let F := Finset.univ.filter (fun i : ZMod k => tgt r a k i = x)
  let FA0 := Finset.univ.filter (fun j : ZMod k => defA r a k j ∧ vertF r a k j = x)
  let FA1 := Finset.univ.filter (fun j : ZMod k => defA r a k j ∧ vertF r a k (j + 1) = x)
  let FA2 := Finset.univ.filter (fun j : ZMod k => defA r a k j ∧ (outDart r a k j).snd = x)
  let FB0 := Finset.univ.filter (fun j : ZMod k => defB r a k j ∧ (outDart r a k j).snd = x)
  let FB1 := Finset.univ.filter (fun j : ZMod k => defB r a k j ∧ (r (outDart r a k j).symm).snd = x)
  let FB2 := Finset.univ.filter (fun j : ZMod k => defB r a k j ∧ (outDart r a k (j - 2)).snd = x)
  change (F.card : ℚ) * (1 / 41) - (FA0.card : ℚ) * (19 / 1230) +
    (FA1.card : ℚ) * (11 / 1230) + (FA2.card : ℚ) * (8 / 1230) -
    (FB0.card : ℚ) * (20 / 1230) + (FB1.card : ℚ) * (10 / 1230) +
    (FB2.card : ℚ) * (10 / 1230) ≤ curvature r x
  have hFA0_0 : FA0 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro m hm; exact hxV ⟨m, (Finset.mem_filter.mp hm).2.2⟩
  have hFA1_0 : FA1 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro m hm; exact hxV ⟨m + 1, (Finset.mem_filter.mp hm).2.2⟩
  have hx0 : (outDart r a k i0).snd = x := by
    rcases tgt_out_V0 hmin hf hk hka hk42 i0 (ht0 ▸ hxV) with ⟨hQ0, _⟩ | ⟨_, h⟩ | ⟨hS0, _⟩ | ⟨hT0, _⟩
    · exact False.elim (by have := hW0.1; have := hQ0.1; omega)
    · exact h.symm.trans ht0
    · exact False.elim (by have := hW0.1; have := hS0.1; omega)
    · exact False.elim (by have := hW0.2; have := hT0.2.1; omega)
  have hF_le1 : F.card ≤ 1 := by
    have hsub : F ⊆ {i0} := by
      intro i hi; rw [Finset.mem_singleton]
      have hti : tgt r a k i = x := (Finset.mem_filter.mp hi).2
      rcases tgt_out_V0 hmin hf hk hka hk42 i (hti ▸ hxV) with ⟨hQi, hxi⟩ | ⟨hWi, hxi⟩ | ⟨hSi, hxi⟩ | ⟨hTi, hxi⟩
      · exact False.elim (no_QW_hit hr hmin hf hk hka hk42 i i0 hQi hW0 ((hxi.symm.trans hti).trans hx0.symm))
      · by_contra hne
        exact tri_w_ne hr hmin hf hk hka hk42 hne hWi.1 hWi.2 hW0.1 hW0.2 ((hxi.symm.trans hti).trans hx0.symm)
      · exact False.elim (no_WS_hit hr hmin hf hk hka hk42 i0 i hW0 hSi (hx0.trans (hxi.symm.trans hti).symm))
      · exact False.elim (no_WS_hit hr hmin hf hk hka hk42 i0 (i + 1) hW0
          (isT_to_isS hr hmin hf hk hka hk42 i hTi).1 (hx0.trans (hxi.symm.trans hti).symm))
    exact (Finset.card_le_card hsub).trans (by simp)
  have hti2 := triTop_spec hr hmin hf hk hka hk42 (i0 + 1) hW0.2
  rw [add_sub_cancel_right] at hti2
  have hmidi := midDart_snd_eq_outDart_pred_snd hr hmin hf hk hka hk42 (i0 + 1) hW0.2
  rw [add_sub_cancel_right] at hmidi
  let DW : Finset G.Dart := {(outDart r a k i0).symm, (midDart r a k (i0 + 1)).symm, triTop r a k (i0 + 1)}
  have hDW3 : DW.card = 3 := by
    have h12 : (outDart r a k i0).symm ≠ (midDart r a k (i0 + 1)).symm := by
      intro h; have := congrArg (fun d : G.Dart => d.snd) h
      change (outDart r a k i0).fst = (midDart r a k (i0 + 1)).fst at this
      rw [outDart_fst hr, midDart_fst hr] at this
      have := hv_inj this
      have h10 : (1 : ZMod k) = 0 := by linear_combination -this
      have hv := congrArg ZMod.val h10
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv; omega
    have h13 : (outDart r a k i0).symm ≠ triTop r a k (i0 + 1) := by
      intro h; have := congrArg (fun d : G.Dart => d.snd) h
      change (outDart r a k i0).fst = (triTop r a k (i0 + 1)).snd at this
      rw [outDart_fst hr, hti2.2.2.1] at this
      exact outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 (i0 + 1) ⟨i0, this⟩
    have h23 : (midDart r a k (i0 + 1)).symm ≠ triTop r a k (i0 + 1) := by
      intro h; have := congrArg (fun d : G.Dart => d.snd) h
      change (midDart r a k (i0 + 1)).fst = (triTop r a k (i0 + 1)).snd at this
      rw [midDart_fst hr, hti2.2.2.1] at this
      exact outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 (i0 + 1) ⟨i0 + 1, this⟩
    simp only [DW]; rw [Finset.card_insert_of_notMem, Finset.card_pair h23]; simp [h12, h13]
  have hDW_fst : ∀ d ∈ DW, d.fst = x := by
    intro d hd; simp only [DW, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact hx0
    · exact hmidi.2.trans hx0
    · exact hti2.2.1.trans hx0
  have hDW_sz : ∀ d ∈ DW, faceSize r d = 3 := by
    intro d hd; simp only [DW, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · rw [faceSize_outDart_symm hr hmin hf hk hka hk42 i0]
      exact (vertF_deg4_spec hr hf hk hka hk42 i0 hW0.1).2.1
    · rw [← hmidi.1, faceSize_faceSuccessor, faceSize_outDart hka i0]
      exact (vertF_deg4_spec hr hf hk hka hk42 i0 hW0.1).2.2.1
    · exact hti2.1
  have hFB1_0 : FB1 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
    have ⟨hjB, hjx⟩ := (Finset.mem_filter.mp hj).2
    have hdb := defB_darts hr hmin hf hk hka hk42 j hjB
    let d6 := faceSuccessor r (r (outDart r a k j).symm)
    let d5 := (r (outDart r a k j).symm).symm
    have hd6_sz : faceSize r d6 = 6 := hdb.2.1
    have hd5_sz : faceSize r d5 = 5 := hdb.1
    have hle4 := no_deg5_with_six r hf hk x d6 ((faceSuccessor_fst r hr _).trans hjx) hd6_sz
    have hdisj : Disjoint DW {d6, d5} := by
      rw [Finset.disjoint_left]; intro d hdW hd56
      have h3 := hDW_sz d hdW
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd56
      rcases hd56 with rfl | rfl
      · rw [hd6_sz] at h3; omega
      · rw [hd5_sz] at h3; omega
    have hne56 : d6 ≠ d5 := fun h => by rw [h, hd5_sz] at hd6_sz; omega
    have hge5 : 5 ≤ Nat.card (G.neighborSet x) := by
      rw [← card_darts_fst]
      calc 5 = DW.card + ({d6, d5} : Finset G.Dart).card := by rw [hDW3, Finset.card_pair hne56]
        _ = (DW ∪ {d6, d5}).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ _ := by
          apply Finset.card_le_card; intro d hd; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ d, ?_⟩
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with h | rfl | rfl
          · exact hDW_fst d h
          · exact (faceSuccessor_fst r hr _).trans hjx
          · exact hjx
    omega
  let D5 := Finset.univ.filter (fun d : G.Dart => d.fst = x ∧ faceSize r d = 5)
  have hD5_le1 : D5.card ≤ 1 := by
    by_contra hgt
    have h1lt : 1 < D5.card := by omega
    obtain ⟨d1, hd1, d2, hd2, h12⟩ := Finset.one_lt_card.mp h1lt
    have ⟨hf1, hs1⟩ := (Finset.mem_filter.mp hd1).2
    have ⟨hf2, hs2⟩ := (Finset.mem_filter.mp hd2).2
    have hle := curvature_le_of_subset r hf x {d1, d2} (by
      intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl <;> assumption)
    rw [Finset.card_pair h12, Finset.sum_pair h12, hs1, hs2] at hle
    have hdisj : Disjoint DW {d1, d2} := by
      rw [Finset.disjoint_left]; intro d hdW hd5
      have h3 := hDW_sz d hdW
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd5
      rcases hd5 with rfl | rfl <;> omega
    have hge5 : 5 ≤ Nat.card (G.neighborSet x) := by
      rw [← card_darts_fst]
      calc 5 = DW.card + ({d1, d2} : Finset G.Dart).card := by rw [hDW3, Finset.card_pair h12]
        _ = (DW ∪ {d1, d2}).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ _ := by
          apply Finset.card_le_card; intro d hd; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ d, ?_⟩
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with h | rfl | rfl
          · exact hDW_fst d h
          · exact hf1
          · exact hf2
    have hdegq : (5 : ℚ) ≤ Nat.card (G.neighborSet x) := by exact_mod_cast hge5
    have hpos := hk x
    linarith
  have hAB_le1 : FA2.card + FB2.card ≤ 1 := (count_5_le hr hmin hf hk hka hk42 x).trans hD5_le1
  rw [hFA0_0, hFA1_0, hFB1_0]
  simp only [Finset.card_empty, Nat.cast_zero, zero_mul, sub_zero, add_zero]
  have hc : (1 / 30 : ℚ) ≤ curvature r x := by
    rw [← hx0]; exact tri_run_curv hr hmin hf hk hka hk42 hnot_deg4 i0 hW0.1 hW0.2
  have hF1q : (F.card : ℚ) ≤ 1 := by exact_mod_cast hF_le1
  have hABq : (FA2.card : ℚ) + (FB2.card : ℚ) ≤ 1 := by exact_mod_cast hAB_le1
  have hFA2_nn : (0 : ℚ) ≤ FA2.card := Nat.cast_nonneg _
  have hB0_nn : (0 : ℚ) ≤ (FB0.card : ℚ) * (20 / 1230) := by positivity
  linarith

private lemma charge_out_D6_deg3 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) [NeZero k]
    (x : Fin n) (hxV : x ∉ Set.range (vertF r a k))
    (hnoQ : ∀ i : ZMod k, tgt r a k i = x → ¬ isQ r a k i)
    (hnoW : ∀ i : ZMod k, tgt r a k i = x → ¬ isW r a k i)
    (d6 : G.Dart) (h6fst : d6.fst = x) (h6sz : faceSize r d6 = 6)
    (hdx3 : Nat.card (G.neighborSet x) = 3) :
    adjCharge r a k x ≤ curvature r x := by
  classical
  have hv_inj : Function.Injective (vertF r a k) := vertF_inj hr hmin hf hk hka hk42
  let F := Finset.univ.filter (fun i : ZMod k => tgt r a k i = x)
  let FA0 := Finset.univ.filter (fun j : ZMod k => defA r a k j ∧ vertF r a k j = x)
  let FA1 := Finset.univ.filter (fun j : ZMod k => defA r a k j ∧ vertF r a k (j + 1) = x)
  let FA2 := Finset.univ.filter (fun j : ZMod k => defA r a k j ∧ (outDart r a k j).snd = x)
  let FB0 := Finset.univ.filter (fun j : ZMod k => defB r a k j ∧ (outDart r a k j).snd = x)
  let FB1 := Finset.univ.filter (fun j : ZMod k => defB r a k j ∧ (r (outDart r a k j).symm).snd = x)
  let FB2 := Finset.univ.filter (fun j : ZMod k => defB r a k j ∧ (outDart r a k (j - 2)).snd = x)
  let D6 := Finset.univ.filter (fun d : G.Dart => d.fst = x ∧ faceSize r d = 6)
  change (F.card : ℚ) * (1 / 41) - (FA0.card : ℚ) * (19 / 1230) +
    (FA1.card : ℚ) * (11 / 1230) + (FA2.card : ℚ) * (8 / 1230) -
    (FB0.card : ℚ) * (20 / 1230) + (FB1.card : ℚ) * (10 / 1230) +
    (FB2.card : ℚ) * (10 / 1230) ≤ curvature r x
  have hF_ST : ∀ i ∈ F, (isS r a k i ∧ (outDart r a k i).snd = x) ∨
      (isT r a k i ∧ (outDart r a k (i + 1)).snd = x) := by
    intro i hi
    have hti : tgt r a k i = x := (Finset.mem_filter.mp hi).2
    rcases tgt_out_V0 hmin hf hk hka hk42 i (hti ▸ hxV) with ⟨hQ, _⟩ | ⟨hW, _⟩ | ⟨hS, hx⟩ | ⟨hT, hx⟩
    · exact False.elim (hnoQ i hti hQ)
    · exact False.elim (hnoW i hti hW)
    · exact Or.inl ⟨hS, hx.symm.trans hti⟩
    · exact Or.inr ⟨hT, hx.symm.trans hti⟩
  have hFA0_0 : FA0 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro m hm; exact hxV ⟨m, (Finset.mem_filter.mp hm).2.2⟩
  have hFA1_0 : FA1 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro m hm; exact hxV ⟨m + 1, (Finset.mem_filter.mp hm).2.2⟩
  have hFB0_0 : FB0 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
    have ⟨hjB, hjx⟩ := (Finset.mem_filter.mp hj).2
    have := hjB.2.2.2.1; rw [hjx] at this; omega
  have hFA2_0 : FA2 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro m hm
    have ⟨hmA, hmx⟩ := (Finset.mem_filter.mp hm).2
    have hda := defA_darts hr hmin hf hk hka hk42 m hmA
    have hne_o : (outDart r a k (m - 1)).symm ≠ (outDart r a k m).symm := by
      intro h; have := congrArg (fun d : G.Dart => d.snd) h
      change (outDart r a k (m - 1)).fst = (outDart r a k m).fst at this
      rw [outDart_fst hr, outDart_fst hr] at this
      have := hv_inj this
      have h10 : (1 : ZMod k) = 0 := by linear_combination -this
      have hv := congrArg ZMod.val h10
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv; omega
    let S4 : Finset G.Dart := {d6, (outDart r a k (m - 1)).symm, (outDart r a k m).symm, r (outDart r a k m).symm}
    have hcard4 : S4.card = 4 := by
      have h12' : d6 ≠ (outDart r a k (m - 1)).symm := fun h => by rw [h, hda.2.2.1] at h6sz; omega
      have h13' : d6 ≠ (outDart r a k m).symm := fun h => by rw [h, hda.2.2.2.1] at h6sz; omega
      have h14' : d6 ≠ r (outDart r a k m).symm := fun h => by rw [h, hda.2.2.2.2] at h6sz; omega
      have h24' : (outDart r a k (m - 1)).symm ≠ r (outDart r a k m).symm := fun h => by
        have := hda.2.2.1; rw [h, hda.2.2.2.2] at this; omega
      have h34' : (outDart r a k m).symm ≠ r (outDart r a k m).symm := fun h => by
        have := hda.2.2.2.1; rw [h, hda.2.2.2.2] at this; omega
      simp only [S4]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h34']
      · simp [hne_o, h24']
      · simp [h12', h13', h14']
    have hge4 : 4 ≤ Nat.card (G.neighborSet x) := by
      rw [← card_darts_fst, ← hcard4]; apply Finset.card_le_card
      intro d hd; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ d, ?_⟩
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact h6fst
      · exact hda.1.trans hmx
      · exact hmx
      · exact (r_fst r hr _).trans hmx
    omega
  have hFB2_0 : FB2 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
    have ⟨hjB, hjx⟩ := (Finset.mem_filter.mp hj).2
    have hdb := defB_darts hr hmin hf hk hka hk42 j hjB
    have hts := triTop_spec hr hmin hf hk hka hk42 (j - 1) hjB.1
    have hne_mt : (midDart r a k (j - 1)).symm ≠ triTop r a k (j - 1) := by
      intro h; have := congrArg (fun d : G.Dart => d.snd) h
      change (midDart r a k (j - 1)).fst = (triTop r a k (j - 1)).snd at this
      rw [midDart_fst hr, hts.2.2.1] at this
      exact outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 (j - 1) ⟨j - 1, this⟩
    let S4 : Finset G.Dart := {d6, (midDart r a k (j - 1)).symm, triTop r a k (j - 1), r (triTop r a k (j - 1))}
    have hcard4 : S4.card = 4 := by
      have h12' : d6 ≠ (midDart r a k (j - 1)).symm := fun h => by rw [h, hdb.2.2.2.2.2.2.1] at h6sz; omega
      have h13' : d6 ≠ triTop r a k (j - 1) := fun h => by rw [h, hdb.2.2.2.2.2.2.2.1] at h6sz; omega
      have h14' : d6 ≠ r (triTop r a k (j - 1)) := fun h => by rw [h, hdb.2.2.2.2.2.2.2.2] at h6sz; omega
      have h24' : (midDart r a k (j - 1)).symm ≠ r (triTop r a k (j - 1)) := fun h => by
        have := hdb.2.2.2.2.2.2.1; rw [h, hdb.2.2.2.2.2.2.2.2] at this; omega
      have h34' : triTop r a k (j - 1) ≠ r (triTop r a k (j - 1)) := fun h => by
        have := hdb.2.2.2.2.2.2.2.1; rw [h, hdb.2.2.2.2.2.2.2.2] at this; omega
      simp only [S4]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h34']
      · simp [hne_mt, h24']
      · simp [h12', h13', h14']
    have hge4 : 4 ≤ Nat.card (G.neighborSet x) := by
      rw [← card_darts_fst, ← hcard4]; apply Finset.card_le_card
      intro d hd; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ d, ?_⟩
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact h6fst
      · exact hdb.2.2.2.1.trans hjx
      · exact hdb.2.2.1.trans hjx
      · exact (r_fst r hr _).trans (hdb.2.2.1.trans hjx)
    omega
  rw [hFA0_0, hFA1_0, hFA2_0, hFB0_0, hFB2_0]
  simp only [Finset.card_empty, Nat.cast_zero, zero_mul, sub_zero, add_zero]
  by_cases hFB1_empty : FB1 = ∅
  · rw [hFB1_empty, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]
    by_cases hFempty : F = ∅
    · rw [hFempty, Finset.card_empty, Nat.cast_zero, zero_mul]; exact le_of_lt (hk x)
    · obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr hFempty
      obtain ⟨j0, hj0S, hj0x⟩ : ∃ j0 : ZMod k, isS r a k j0 ∧ (outDart r a k j0).snd = x := by
        rcases hF_ST i0 hi0 with ⟨hS, hx⟩ | ⟨hT, hx⟩
        · exact ⟨i0, hS, hx⟩
        · exact ⟨i0 + 1, (isT_to_isS hr hmin hf hk hka hk42 i0 hT).1, hx⟩
      have hc : (1 / 6 : ℚ) ≤ curvature r x := by
        rw [← hj0x]
        exact six_apex_deg3_curv hr hmin hf hk hka hk42 j0 hj0S.1 hj0S.2 (by rw [hj0x]; exact hdx3)
      let FS := F.filter (fun i => isS r a k i)
      let FT := F.filter (fun i => isT r a k i)
      have hFS_le : FS.card ≤ 3 := by
        have hcard_x : (Finset.univ.filter (fun d : G.Dart => d.fst = x)).card = 3 := by
          rw [card_darts_fst, hdx3]
        rw [← hcard_x]
        have hinj : Set.InjOn (fun i : ZMod k => (outDart r a k i).symm) (FS : Set (ZMod k)) := by
          intro i1 _ i2 _ heq
          have := congrArg (fun d : G.Dart => d.snd) heq
          change (outDart r a k i1).fst = (outDart r a k i2).fst at this
          rw [outDart_fst hr, outDart_fst hr] at this; exact hv_inj this
        rw [← Finset.card_image_of_injOn hinj]
        apply Finset.card_le_card; intro d hd; simp only [Finset.mem_image] at hd
        obtain ⟨i, hi, rfl⟩ := hd
        rcases hF_ST i (Finset.mem_filter.mp hi).1 with ⟨_, hix⟩ | ⟨hTi, _⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hix⟩
        · exact False.elim (by have := (Finset.mem_filter.mp hi).2.1; have := hTi.1; omega)
      have hFT_le : FT.card ≤ 3 := by
        have hcard_x : (Finset.univ.filter (fun d : G.Dart => d.fst = x)).card = 3 := by
          rw [card_darts_fst, hdx3]
        rw [← hcard_x]
        have hinj : Set.InjOn (fun i : ZMod k => (outDart r a k (i + 1)).symm) (FT : Set (ZMod k)) := by
          intro i1 _ i2 _ heq
          have := congrArg (fun d : G.Dart => d.snd) heq
          change (outDart r a k (i1 + 1)).fst = (outDart r a k (i2 + 1)).fst at this
          rw [outDart_fst hr, outDart_fst hr] at this
          have := hv_inj this; linear_combination this
        rw [← Finset.card_image_of_injOn hinj]
        apply Finset.card_le_card; intro d hd; simp only [Finset.mem_image] at hd
        obtain ⟨i, hi, rfl⟩ := hd
        rcases hF_ST i (Finset.mem_filter.mp hi).1 with ⟨hSi, _⟩ | ⟨_, hix⟩
        · exact False.elim (by have := hSi.1; have := (Finset.mem_filter.mp hi).2.1; omega)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hix⟩
      have hFsub : F ⊆ FS ∪ FT := by
        intro i hi; rw [Finset.mem_union]
        rcases hF_ST i hi with ⟨hSi, _⟩ | ⟨hTi, _⟩
        · left; exact Finset.mem_filter.mpr ⟨hi, hSi⟩
        · right; exact Finset.mem_filter.mpr ⟨hi, hTi⟩
      have hcard6 : F.card ≤ 6 := by
        calc F.card ≤ (FS ∪ FT).card := Finset.card_le_card hFsub
          _ ≤ FS.card + FT.card := Finset.card_union_le FS FT
          _ ≤ 6 := by omega
      have hcardq : (F.card : ℚ) ≤ 6 := by exact_mod_cast hcard6
      linarith
  · obtain ⟨j0, hj0⟩ := Finset.nonempty_iff_ne_empty.mpr hFB1_empty
    have ⟨hj0B, hj0x⟩ := (Finset.mem_filter.mp hj0).2
    have hdb0 := defB_darts hr hmin hf hk hka hk42 j0 hj0B
    let e6 := faceSuccessor r (r (outDart r a k j0).symm)
    let e5 := (r (outDart r a k j0).symm).symm
    have he5_fst : e5.fst = x := hj0x
    have hre5 : r e5 = e6 := rfl
    have hdx3'' : Nat.card (G.neighborSet e5.fst) = 3 := by rw [he5_fst]; exact hdx3
    obtain ⟨_, _, _, _, hcurv_e⟩ := curvature_eq_deg3 r hr e5 hdx3''
    rw [hre5, he5_fst, hdb0.1, hdb0.2.1] at hcurv_e
    have hpos_e : (0 : ℚ) < -1 / 2 + 1 / 6 + 1 / 5 + (faceSize r (r e6) : ℚ)⁻¹ := by
      have := hk x; norm_num at hcurv_e; linarith
    obtain ⟨hf7, hf_eq7, hf_eq6, hf_le5⟩ := deg3_five_six_arith (hf (r e6)) hpos_e
    have ⟨_, _, hfilt_e⟩ := darts_fst_eq_cycle_image r hr e5
    rw [hdx3''] at hfilt_e
    have hF_0 : F = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
      obtain ⟨j', hj'S, hj'x⟩ : ∃ j' : ZMod k, isS r a k j' ∧ (outDart r a k j').snd = x := by
        rcases hF_ST i hi with ⟨hS, hx⟩ | ⟨hT, hx⟩
        · exact ⟨i, hS, hx⟩
        · exact ⟨i + 1, (isT_to_isS hr hmin hf hk hka hk42 i hT).1, hx⟩
      obtain ⟨d6', d3', h6f', h3f', h6s', h3s', h6c'⟩ := isS_dart6 hr hmin hf hk hka hk42 j' hj'S
      have hd3_in : d3' ∈ Finset.univ.filter (fun e : G.Dart => e.fst = e5.fst) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ d3', (h3f'.trans hj'x).trans he5_fst.symm⟩
      rw [hfilt_e] at hd3_in; simp only [Finset.mem_image, Finset.mem_range] at hd3_in
      obtain ⟨t3, ht3, ht3eq⟩ := hd3_in
      have hre6_3 : faceSize r (r e6) = 3 := by
        interval_cases t3
        · exfalso; simp only [Function.iterate_zero, id_eq] at ht3eq; rw [← ht3eq, hdb0.1] at h3s'; omega
        · exfalso; simp only [Function.iterate_one, hre5] at ht3eq; rw [← ht3eq, hdb0.2.1] at h3s'; omega
        · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hre5] at ht3eq
          rwa [ht3eq]
      have hd6_in : d6' ∈ Finset.univ.filter (fun e : G.Dart => e.fst = e5.fst) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ d6', (h6f'.trans hj'x).trans he5_fst.symm⟩
      rw [hfilt_e] at hd6_in; simp only [Finset.mem_image, Finset.mem_range] at hd6_in
      obtain ⟨t6, ht6, ht6eq⟩ := hd6_in
      have hd6'_eq : d6' = e6 := by
        interval_cases t6
        · exfalso; simp only [Function.iterate_zero, id_eq] at ht6eq; rw [← ht6eq, hdb0.1] at h6s'; omega
        · simp only [Function.iterate_one, hre5] at ht6eq; exact ht6eq.symm
        · exfalso; simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hre5] at ht6eq
          rw [← ht6eq, hre6_3] at h6s'; omega
      rcases h6c' with ⟨_, h6o, _⟩ | ⟨_, h6ro, h3o⟩
      · exact no_F1_at_y hr hmin hf hk hka hk42 j0 j' hj0B.2.2.1 hj'S.1 (hd6'_eq.symm.trans h6o)
      · have h1 : (outDart r a k j').symm = e5 := r.injective (h6ro.symm.trans (hd6'_eq.trans hre5.symm))
        rw [h1] at h3o; rw [h3o, hdb0.1] at h3s'; omega
    rw [hF_0, Finset.card_empty, Nat.cast_zero, zero_mul, zero_add]
    have h6c : FB1.card ≤ D6.card := count_6_le hr hmin hf hk hka hk42 x
    have hD6_sub : D6 ⊆ {e5, e6, r e6} := by
      intro d hd
      have hd_in : d ∈ Finset.univ.filter (fun e : G.Dart => e.fst = e5.fst) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ d, (Finset.mem_filter.mp hd).2.1.trans he5_fst.symm⟩
      rw [hfilt_e] at hd_in; simp only [Finset.mem_image, Finset.mem_range] at hd_in
      obtain ⟨t, ht, rfl⟩ := hd_in
      simp only [Finset.mem_insert, Finset.mem_singleton]
      interval_cases t
      · left; rfl
      · right; left; exact hre5
      · right; right; simp [Function.iterate_succ, hre5]
    by_cases hre6_6 : faceSize r (r e6) = 6
    · have hD6_le2 : D6.card ≤ 2 := by
        have hsub2 : D6 ⊆ {e6, r e6} := by
          intro d hd
          have hmem := hD6_sub hd
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
          rcases hmem with rfl | rfl | rfl
          · exfalso; have := (Finset.mem_filter.mp hd).2.2; rw [hdb0.1] at this; omega
          · left; rfl
          · right; rfl
        exact (Finset.card_le_card hsub2).trans Finset.card_le_two
      have h1q : (FB1.card : ℚ) ≤ 2 := by exact_mod_cast (h6c.trans hD6_le2)
      have hc := hf_eq6 hre6_6; norm_num at hcurv_e; linarith
    · have hD6_le1 : D6.card ≤ 1 := by
        have hsub1 : D6 ⊆ {e6} := by
          intro d hd
          have hmem := hD6_sub hd
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
          rcases hmem with rfl | rfl | rfl
          · exfalso; have := (Finset.mem_filter.mp hd).2.2; rw [hdb0.1] at this; omega
          · rfl
          · exfalso; exact hre6_6 (Finset.mem_filter.mp hd).2.2
        exact (Finset.card_le_card hsub1).trans (by simp)
      have h1q : (FB1.card : ℚ) ≤ 1 := by exact_mod_cast (h6c.trans hD6_le1)
      by_cases hre6_7 : faceSize r (r e6) = 7
      · have hc := hf_eq7 hre6_7; norm_num at hcurv_e; linarith
      · have hc := hf_le5 (by omega); norm_num at hcurv_e; linarith

private lemma charge_out_D6_deg4_D5 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) [NeZero k]
    (x : Fin n) (hxV : x ∉ Set.range (vertF r a k))
    (hnoQ : ∀ i : ZMod k, tgt r a k i = x → ¬ isQ r a k i)
    (hnoW : ∀ i : ZMod k, tgt r a k i = x → ¬ isW r a k i)
    (d6 d5 : G.Dart) (h6fst : d6.fst = x) (h6sz : faceSize r d6 = 6)
    (h5fst : d5.fst = x) (h5sz : faceSize r d5 = 5)
    (hdx4 : Nat.card (G.neighborSet x) = 4) :
    adjCharge r a k x ≤ curvature r x := by
  classical
  have hv_inj : Function.Injective (vertF r a k) := vertF_inj hr hmin hf hk hka hk42
  let F := Finset.univ.filter (fun i : ZMod k => tgt r a k i = x)
  let FA0 := Finset.univ.filter (fun j : ZMod k => defA r a k j ∧ vertF r a k j = x)
  let FA1 := Finset.univ.filter (fun j : ZMod k => defA r a k j ∧ vertF r a k (j + 1) = x)
  let FA2 := Finset.univ.filter (fun j : ZMod k => defA r a k j ∧ (outDart r a k j).snd = x)
  let FB0 := Finset.univ.filter (fun j : ZMod k => defB r a k j ∧ (outDart r a k j).snd = x)
  let FB1 := Finset.univ.filter (fun j : ZMod k => defB r a k j ∧ (r (outDart r a k j).symm).snd = x)
  let FB2 := Finset.univ.filter (fun j : ZMod k => defB r a k j ∧ (outDart r a k (j - 2)).snd = x)
  let D5 := Finset.univ.filter (fun d : G.Dart => d.fst = x ∧ faceSize r d = 5)
  let D6 := Finset.univ.filter (fun d : G.Dart => d.fst = x ∧ faceSize r d = 6)
  change (F.card : ℚ) * (1 / 41) - (FA0.card : ℚ) * (19 / 1230) +
    (FA1.card : ℚ) * (11 / 1230) + (FA2.card : ℚ) * (8 / 1230) -
    (FB0.card : ℚ) * (20 / 1230) + (FB1.card : ℚ) * (10 / 1230) +
    (FB2.card : ℚ) * (10 / 1230) ≤ curvature r x
  have hFA0_0 : FA0 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro m hm; exact hxV ⟨m, (Finset.mem_filter.mp hm).2.2⟩
  have hFA1_0 : FA1 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro m hm; exact hxV ⟨m + 1, (Finset.mem_filter.mp hm).2.2⟩
  rw [hFA0_0, hFA1_0]; simp only [Finset.card_empty, Nat.cast_zero, zero_mul, sub_zero, add_zero]
  have hF_ST : ∀ i ∈ F, (isS r a k i ∧ (outDart r a k i).snd = x) ∨
      (isT r a k i ∧ (outDart r a k (i + 1)).snd = x) := by
    intro i hi
    have hti : tgt r a k i = x := (Finset.mem_filter.mp hi).2
    rcases tgt_out_V0 hmin hf hk hka hk42 i (hti ▸ hxV) with ⟨hQ, _⟩ | ⟨hW, _⟩ | ⟨hS, hx⟩ | ⟨hT, hx⟩
    · exact False.elim (hnoQ i hti hQ)
    · exact False.elim (hnoW i hti hW)
    · exact Or.inl ⟨hS, hx.symm.trans hti⟩
    · exact Or.inr ⟨hT, hx.symm.trans hti⟩
  have hdx4' : Nat.card (G.neighborSet d6.fst) = 4 := by rw [h6fst]; exact hdx4
  obtain ⟨hper, _, hcurv⟩ := curvature_eq_deg4 r hr d6 hdx4'
  rw [h6fst, h6sz] at hcurv
  have ⟨_, _, hfilt⟩ := darts_fst_eq_cycle_image r hr d6
  rw [hdx4'] at hfilt
  have hd5_in : d5 ∈ Finset.univ.filter (fun e : G.Dart => e.fst = d6.fst) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ d5, h5fst.trans h6fst.symm⟩
  rw [hfilt] at hd5_in; simp only [Finset.mem_image, Finset.mem_range] at hd5_in
  obtain ⟨t5, ht5, hd5eq⟩ := hd5_in
  have h3356 :
      (faceSize r (r d6) = 5 ∧ faceSize r (r (r d6)) = 3 ∧ faceSize r (r (r (r d6))) = 3) ∨
      (faceSize r (r d6) = 3 ∧ faceSize r (r (r d6)) = 5 ∧ faceSize r (r (r (r d6))) = 3) ∨
      (faceSize r (r d6) = 3 ∧ faceSize r (r (r d6)) = 3 ∧ faceSize r (r (r (r d6))) = 5) := by
    have hpos := hk x
    interval_cases t5
    · exfalso; simp only [Function.iterate_zero, id_eq] at hd5eq; rw [← hd5eq, h6sz] at h5sz; omega
    · left
      have hs1 : faceSize r (r d6) = 5 := by simp only [Function.iterate_one] at hd5eq; rwa [hd5eq]
      rw [hs1] at hcurv
      have hp' : (0 : ℚ) < -1 + 1 / 6 + 1 / 5 + (faceSize r (r (r d6)) : ℚ)⁻¹ +
          (faceSize r (r (r (r d6))) : ℚ)⁻¹ := by norm_num at hcurv; linarith
      obtain ⟨h2, h3⟩ := deg4_five_six_arith (hf _) (hf _) hp'
      exact ⟨hs1, h2, h3⟩
    · right; left
      have hs2 : faceSize r (r (r d6)) = 5 := by
        simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at hd5eq; rwa [hd5eq]
      rw [hs2] at hcurv
      have hp' : (0 : ℚ) < -1 + 1 / 6 + 1 / 5 + (faceSize r (r d6) : ℚ)⁻¹ +
          (faceSize r (r (r (r d6))) : ℚ)⁻¹ := by norm_num at hcurv; linarith
      obtain ⟨h1, h3⟩ := deg4_five_six_arith (hf _) (hf _) hp'
      exact ⟨h1, hs2, h3⟩
    · right; right
      have hs3 : faceSize r (r (r (r d6))) = 5 := by
        simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at hd5eq; rwa [hd5eq]
      rw [hs3] at hcurv
      have hp' : (0 : ℚ) < -1 + 1 / 6 + 1 / 5 + (faceSize r (r d6) : ℚ)⁻¹ +
          (faceSize r (r (r d6)) : ℚ)⁻¹ := by norm_num at hcurv; linarith
      obtain ⟨h1, h2⟩ := deg4_five_six_arith (hf _) (hf _) hp'
      exact ⟨h1, h2, hs3⟩
  have hkx30 : curvature r x = 1 / 30 := by
    rcases h3356 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> (rw [hcurv, h1, h2, h3]; norm_num)
  have hd6_uniq : ∀ e : G.Dart, e.fst = x → faceSize r e = 6 → e = d6 := by
    intro e hef hes
    have hmem : e ∈ Finset.univ.filter (fun y : G.Dart => y.fst = d6.fst) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ e, hef.trans h6fst.symm⟩
    rw [hfilt] at hmem; simp only [Finset.mem_image, Finset.mem_range] at hmem
    obtain ⟨t, ht, rfl⟩ := hmem
    interval_cases t
    · rfl
    · exfalso; simp only [Function.iterate_one] at hes
      rcases h3356 with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> omega
    · exfalso; simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at hes
      rcases h3356 with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega
    · exfalso; simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at hes
      rcases h3356 with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩ <;> omega
  have hD6_le1 : D6.card ≤ 1 := by
    have hsub : D6 ⊆ {d6} := fun e he => Finset.mem_singleton.mpr
      (hd6_uniq e (Finset.mem_filter.mp he).2.1 (Finset.mem_filter.mp he).2.2)
    exact (Finset.card_le_card hsub).trans (by simp)
  have hD5_le1 : D5.card ≤ 1 := by
    have hcard_le : ∀ d0 : G.Dart, (∀ e ∈ D5, e = d0) → D5.card ≤ 1 := fun d0 hu =>
      (Finset.card_le_card (fun e he => Finset.mem_singleton.mpr (hu e he))).trans (by simp)
    have hmem_t : ∀ e ∈ D5, ∃ t < 4, r^[t] d6 = e := by
      intro e he
      have hmem : e ∈ Finset.univ.filter (fun y : G.Dart => y.fst = d6.fst) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, (Finset.mem_filter.mp he).2.1.trans h6fst.symm⟩
      rw [hfilt] at hmem; simpa only [Finset.mem_image, Finset.mem_range] using hmem
    rcases h3356 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · refine hcard_le (r d6) (fun e he => ?_)
      obtain ⟨t, ht, rfl⟩ := hmem_t e he; have hes := (Finset.mem_filter.mp he).2.2
      interval_cases t <;> simp only [Function.iterate_zero, Function.iterate_succ, Function.comp_apply, id_eq] at hes ⊢ <;> omega
    · refine hcard_le (r (r d6)) (fun e he => ?_)
      obtain ⟨t, ht, rfl⟩ := hmem_t e he; have hes := (Finset.mem_filter.mp he).2.2
      interval_cases t <;> simp only [Function.iterate_zero, Function.iterate_succ, Function.comp_apply, id_eq] at hes ⊢ <;> omega
    · refine hcard_le (r (r (r d6))) (fun e he => ?_)
      obtain ⟨t, ht, rfl⟩ := hmem_t e he; have hes := (Finset.mem_filter.mp he).2.2
      interval_cases t <;> simp only [Function.iterate_zero, Function.iterate_succ, Function.comp_apply, id_eq] at hes ⊢ <;> omega
  have hFB1_le1 : FB1.card ≤ 1 := (count_6_le hr hmin hf hk hka hk42 x).trans hD6_le1
  have hAB_le1 : FA2.card + FB2.card ≤ 1 := (count_5_le hr hmin hf hk hka hk42 x).trans hD5_le1
  let F1 := F.filter (fun i => isS r a k i ∧ sideSize r a k (i - 1) = 6)
  let F2 := F.filter (fun i => isS r a k i ∧ sideSize r a k i = 6)
  let F3 := F.filter (fun i => isT r a k i)
  have hF1_eq : ∀ i ∈ F1, (outDart r a k i).symm = d6 ∧ faceSize r (r d6) = 3 := by
    intro i hi
    have hiF := (Finset.mem_filter.mp hi).1; have ⟨hiS, hprev6⟩ := (Finset.mem_filter.mp hi).2
    have hix : (outDart r a k i).snd = x := by
      rcases hF_ST i hiF with ⟨_, h⟩ | ⟨hT, _⟩
      · exact h
      · exact False.elim (by have := hiS.1; have := hT.1; omega)
    have hs_o6 : faceSize r (outDart r a k i).symm = 6 := by
      rw [faceSize_outDart_symm hr hmin hf hk hka hk42 i, hprev6]
    have hd6_i : (outDart r a k i).symm = d6 := hd6_uniq _ hix hs_o6
    have hi3 : sideSize r a k i = 3 := by
      obtain ⟨_, _, hcases⟩ := vertF_deg3_spec hr hf hk hka hk42 i hiS.1
      rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    refine ⟨hd6_i, ?_⟩
    rw [← hd6_i, faceSize_r_of_symm, SimpleGraph.Dart.symm_symm, faceSize_outDart hka i, hi3]
  have hF2_eq : ∀ i ∈ F2, (outDart r a k i).symm = r (r (r d6)) ∧ faceSize r (r (r (r d6))) = 3 := by
    intro i hi
    have hiF := (Finset.mem_filter.mp hi).1; have ⟨hiS, hcurr6⟩ := (Finset.mem_filter.mp hi).2
    have hix : (outDart r a k i).snd = x := by
      rcases hF_ST i hiF with ⟨_, h⟩ | ⟨hT, _⟩
      · exact h
      · exact False.elim (by have := hiS.1; have := hT.1; omega)
    have hs_r6 : faceSize r (r (outDart r a k i).symm) = 6 := by
      rw [faceSize_r_of_symm, SimpleGraph.Dart.symm_symm, faceSize_outDart hka i, hcurr6]
    have hr_d6 : r (outDart r a k i).symm = d6 := hd6_uniq _ ((r_fst r hr _).trans hix) hs_r6
    have hd_eq : (outDart r a k i).symm = r (r (r d6)) := r.injective (hr_d6.trans hper.symm)
    have hprev3 : sideSize r a k (i - 1) = 3 := by
      obtain ⟨_, _, hcases⟩ := vertF_deg3_spec hr hf hk hka hk42 i hiS.1
      rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    refine ⟨hd_eq, ?_⟩
    rw [← hd_eq, faceSize_outDart_symm hr hmin hf hk hka hk42 i, hprev3]
  have hF3_eq : ∀ i ∈ F3, (outDart r a k i).symm = r (r d6) ∧ faceSize r (r (r d6)) = 3 := by
    intro i hi
    have hiF := (Finset.mem_filter.mp hi).1; have hiT := (Finset.mem_filter.mp hi).2
    have hix1 : (outDart r a k (i + 1)).snd = x := by
      rcases hF_ST i hiF with ⟨hS, _⟩ | ⟨_, h⟩
      · exact False.elim (by have := hS.1; have := hiT.1; omega)
      · exact h
    obtain ⟨_, _, hr_eq, hsz1, _, hsz3⟩ := isT_to_isS hr hmin hf hk hka hk42 i hiT
    have hr_d6 : r (outDart r a k (i + 1)).symm = d6 := hd6_uniq _ ((r_fst r hr _).trans hix1) hsz3
    have hd1 : (outDart r a k (i + 1)).symm = r (r (r d6)) := r.injective (hr_d6.trans hper.symm)
    have hd0 : (outDart r a k i).symm = r (r d6) := r.injective (hr_eq.trans hd1)
    exact ⟨hd0, by rw [← hd0, hsz1]⟩
  have hF1_le1 : F1.card ≤ 1 := by
    rw [Finset.card_le_one]; intro i1 hi1 i2 hi2
    have := congrArg (fun d : G.Dart => d.snd) ((hF1_eq i1 hi1).1.trans (hF1_eq i2 hi2).1.symm)
    change (outDart r a k i1).fst = (outDart r a k i2).fst at this
    rw [outDart_fst hr, outDart_fst hr] at this; exact hv_inj this
  have hF2_le1 : F2.card ≤ 1 := by
    rw [Finset.card_le_one]; intro i1 hi1 i2 hi2
    have := congrArg (fun d : G.Dart => d.snd) ((hF2_eq i1 hi1).1.trans (hF2_eq i2 hi2).1.symm)
    change (outDart r a k i1).fst = (outDart r a k i2).fst at this
    rw [outDart_fst hr, outDart_fst hr] at this; exact hv_inj this
  have hF3_le1 : F3.card ≤ 1 := by
    rw [Finset.card_le_one]; intro i1 hi1 i2 hi2
    have := congrArg (fun d : G.Dart => d.snd) ((hF3_eq i1 hi1).1.trans (hF3_eq i2 hi2).1.symm)
    change (outDart r a k i1).fst = (outDart r a k i2).fst at this
    rw [outDart_fst hr, outDart_fst hr] at this; exact hv_inj this
  have hFsub : F ⊆ F1 ∪ F2 ∪ F3 := by
    intro i hi; simp only [Finset.mem_union]
    rcases hF_ST i hi with ⟨hSi, _⟩ | ⟨hTi, _⟩
    · rcases hSi.2 with hprev | hcurr
      · left; left; exact Finset.mem_filter.mpr ⟨hi, hSi, hprev⟩
      · left; right; exact Finset.mem_filter.mpr ⟨hi, hSi, hcurr⟩
    · right; exact Finset.mem_filter.mpr ⟨hi, hTi⟩
  rcases h3356 with ⟨h5_1, h3_2, h3_3⟩ | ⟨h3_1, h5_2, h3_3⟩ | ⟨h3_1, h3_2, h5_3⟩
  · -- `(6, 5, 3, 3)`
    have hF1_0 : F1 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro i hi; have := (hF1_eq i hi).2; omega
    have hF_le2 : F.card ≤ 2 := by
      calc F.card ≤ (F1 ∪ F2 ∪ F3).card := Finset.card_le_card hFsub
        _ ≤ F1.card + F2.card + F3.card := by
            have := Finset.card_union_le (F1 ∪ F2) F3; have := Finset.card_union_le F1 F2; omega
        _ ≤ 2 := by rw [hF1_0, Finset.card_empty]; omega
    have hd5_mem : d5 ∈ D5 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h5fst, h5sz⟩
    have hrd6_mem : r d6 ∈ D5 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (r_fst r hr _).trans h6fst, h5_1⟩
    have hd5_eq : d5 = r d6 := Finset.card_le_one.mp hD5_le1 _ hd5_mem _ hrd6_mem
    have hFA2_0 : FA2 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro m hm
      have ⟨hmA, hmx⟩ := (Finset.mem_filter.mp hm).2
      have hda := defA_darts hr hmin hf hk hka hk42 m hmA
      have hm5 : r (outDart r a k m).symm ∈ D5 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (r_fst r hr _).trans hmx, hda.2.2.2.2⟩
      have ho_d6 : (outDart r a k m).symm = d6 :=
        r.injective ((Finset.card_le_one.mp hD5_le1 _ hm5 _ hd5_mem).trans hd5_eq)
      have := hda.2.2.2.1; rw [ho_d6, h6sz] at this; omega
    have hFB2_0 : FB2 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
      have ⟨hjB, hjx⟩ := (Finset.mem_filter.mp hj).2
      have hdb := defB_darts hr hmin hf hk hka hk42 j hjB
      have hj5 : r (triTop r a k (j - 1)) ∈ D5 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (r_fst r hr _).trans (hdb.2.2.1.trans hjx), hdb.2.2.2.2.2.2.2.2⟩
      have ht_d6 : triTop r a k (j - 1) = d6 :=
        r.injective ((Finset.card_le_one.mp hD5_le1 _ hj5 _ hd5_mem).trans hd5_eq)
      have := hdb.2.2.2.2.2.2.2.1; rw [ht_d6, h6sz] at this; omega
    have hFB1_0 : FB1 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
      have ⟨hjB, hjx⟩ := (Finset.mem_filter.mp hj).2
      have hdb := defB_darts hr hmin hf hk hka hk42 j hjB
      have heq6 : faceSuccessor r (r (outDart r a k j).symm) = d6 :=
        hd6_uniq _ ((faceSuccessor_fst r hr _).trans hjx) hdb.2.1
      have heq_prev : (r (outDart r a k j).symm).symm = r (r (r d6)) := r.injective (heq6.trans hper.symm)
      have := hdb.1; rw [heq_prev, h3_3] at this; omega
    rw [hFA2_0, hFB1_0, hFB2_0]; simp only [Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]
    by_cases hF_le1 : F.card ≤ 1
    · have hF1q : (F.card : ℚ) ≤ 1 := by exact_mod_cast hF_le1
      have hB0_nn : (0 : ℚ) ≤ (FB0.card : ℚ) * (20 / 1230) := mul_nonneg (Nat.cast_nonneg _) (by norm_num)
      rw [hkx30]; linarith
    · have hF3_pos : 0 < F3.card := by
        have := Finset.card_le_card hFsub; have := Finset.card_union_le (F1 ∪ F2) F3
        have := Finset.card_union_le F1 F2; rw [hF1_0, Finset.card_empty] at *; omega
      obtain ⟨i3, hi3⟩ := Finset.card_pos.mp hF3_pos
      have hi3F := (Finset.mem_filter.mp hi3).1; have hi3T := (Finset.mem_filter.mp hi3).2
      have hix1 : (outDart r a k (i3 + 1)).snd = x := by
        rcases hF_ST i3 hi3F with ⟨hS, _⟩ | ⟨_, h⟩
        · exact False.elim (by have := hS.1; have := hi3T.1; omega)
        · exact h
      have hd1_eq : r (outDart r a k (i3 + 1)).symm = d6 := by
        obtain ⟨_, _, _, _, _, hsz3⟩ := isT_to_isS hr hmin hf hk hka hk42 i3 hi3T
        exact hd6_uniq _ ((r_fst r hr _).trans hix1) hsz3
      have hdefB_j : defB r a k (i3 + 1) :=
        ⟨by rw [add_sub_cancel_right]; exact hi3T.1, hi3T.2.1, hi3T.2.2,
          by rw [hix1]; exact hdx4, by rw [hd1_eq]; exact h5_1⟩
      have hFB0_ge1 : 1 ≤ FB0.card :=
        Finset.card_pos.mpr ⟨i3 + 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdefB_j, hix1⟩⟩
      have hF2q : (F.card : ℚ) ≤ 2 := by exact_mod_cast hF_le2
      have hB0q : (1 : ℚ) ≤ FB0.card := by exact_mod_cast hFB0_ge1
      rw [hkx30]; linarith
  · -- `(6, 3, 5, 3)`
    have hF3_0 : F3 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro i hi; have := (hF3_eq i hi).2; omega
    have hF_le1 : F.card ≤ 1 := by
      by_contra hgt
      have h1pos : 0 < F1.card := by
        have := Finset.card_le_card hFsub; have := Finset.card_union_le (F1 ∪ F2) F3
        have := Finset.card_union_le F1 F2; rw [hF3_0, Finset.card_empty] at *; omega
      have h2pos : 0 < F2.card := by
        have := Finset.card_le_card hFsub; have := Finset.card_union_le (F1 ∪ F2) F3
        have := Finset.card_union_le F1 F2; rw [hF3_0, Finset.card_empty] at *; omega
      obtain ⟨j1, hj1⟩ := Finset.card_pos.mp h1pos; obtain ⟨j2, hj2⟩ := Finset.card_pos.mp h2pos
      exact no_subcase2b hr hmin hf hk hka hk42 d6 h6sz h5_2 j1 j2
        (Finset.mem_filter.mp hj1).2.1.1 (Finset.mem_filter.mp hj1).2.2 (hF1_eq j1 hj1).1
        (Finset.mem_filter.mp hj2).2.1.1 (Finset.mem_filter.mp hj2).2.2 (hF2_eq j2 hj2).1
    have hFB1_0 : FB1 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
      have ⟨hjB, hjx⟩ := (Finset.mem_filter.mp hj).2
      have hdb := defB_darts hr hmin hf hk hka hk42 j hjB
      have heq6 : faceSuccessor r (r (outDart r a k j).symm) = d6 :=
        hd6_uniq _ ((faceSuccessor_fst r hr _).trans hjx) hdb.2.1
      have heq_prev : (r (outDart r a k j).symm).symm = r (r (r d6)) := r.injective (heq6.trans hper.symm)
      have := hdb.1; rw [heq_prev, h3_3] at this; omega
    rw [hFB1_0, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]
    have hF1q : (F.card : ℚ) ≤ 1 := by exact_mod_cast hF_le1
    have hABq : (FA2.card : ℚ) + (FB2.card : ℚ) ≤ 1 := by exact_mod_cast hAB_le1
    have hFA2_nn : (0 : ℚ) ≤ FA2.card := Nat.cast_nonneg _
    have hB0_nn : (0 : ℚ) ≤ (FB0.card : ℚ) * (20 / 1230) := mul_nonneg (Nat.cast_nonneg _) (by norm_num)
    rw [hkx30]; linarith
  · -- `(6, 3, 3, 5)`
    have hF2_0 : F2 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro i hi; have := (hF2_eq i hi).2; omega
    have hF3_0 : F3 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
      have hiF := (Finset.mem_filter.mp hi).1; have hiT := (Finset.mem_filter.mp hi).2
      have hix1 : (outDart r a k (i + 1)).snd = x := by
        rcases hF_ST i hiF with ⟨hS, _⟩ | ⟨_, h⟩
        · exact False.elim (by have := hS.1; have := hiT.1; omega)
        · exact h
      obtain ⟨_, _, _, _, hsz2, hsz3⟩ := isT_to_isS hr hmin hf hk hka hk42 i hiT
      have hr_d6 : r (outDart r a k (i + 1)).symm = d6 := hd6_uniq _ ((r_fst r hr _).trans hix1) hsz3
      have hd1 : (outDart r a k (i + 1)).symm = r (r (r d6)) := r.injective (hr_d6.trans hper.symm)
      rw [hd1, h5_3] at hsz2; omega
    have hF_le1 : F.card ≤ 1 := by
      calc F.card ≤ (F1 ∪ F2 ∪ F3).card := Finset.card_le_card hFsub
        _ ≤ F1.card + F2.card + F3.card := by
            have := Finset.card_union_le (F1 ∪ F2) F3; have := Finset.card_union_le F1 F2; omega
        _ ≤ 1 := by rw [hF2_0, hF3_0, Finset.card_empty]; omega
    by_cases hFB1_empty : FB1 = ∅
    · rw [hFB1_empty, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]
      have hF1q : (F.card : ℚ) ≤ 1 := by exact_mod_cast hF_le1
      have hABq : (FA2.card : ℚ) + (FB2.card : ℚ) ≤ 1 := by exact_mod_cast hAB_le1
      have hFA2_nn : (0 : ℚ) ≤ FA2.card := Nat.cast_nonneg _
      have hB0_nn : (0 : ℚ) ≤ (FB0.card : ℚ) * (20 / 1230) := mul_nonneg (Nat.cast_nonneg _) (by norm_num)
      rw [hkx30]; linarith
    · obtain ⟨j0, hj0⟩ := Finset.nonempty_iff_ne_empty.mpr hFB1_empty
      have ⟨hj0B, hj0x⟩ := (Finset.mem_filter.mp hj0).2
      have hdb0 := defB_darts hr hmin hf hk hka hk42 j0 hj0B
      have heq6 : faceSuccessor r (r (outDart r a k j0).symm) = d6 :=
        hd6_uniq _ ((faceSuccessor_fst r hr _).trans hj0x) hdb0.2.1
      have hF1_0 : F1 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
        exact no_F1_at_y hr hmin hf hk hka hk42 j0 i hj0B.2.2.1
          (Finset.mem_filter.mp hi).2.1.1 (heq6.trans (hF1_eq i hi).1.symm)
      have hF_0 : F = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
        have hmem := hFsub hi
        simp only [hF1_0, hF2_0, hF3_0, Finset.empty_union, Finset.notMem_empty] at hmem
      rw [hF_0, Finset.card_empty, Nat.cast_zero, zero_mul]
      have h1q : (FB1.card : ℚ) ≤ 1 := by exact_mod_cast hFB1_le1
      have hABq : (FA2.card : ℚ) + (FB2.card : ℚ) ≤ 1 := by exact_mod_cast hAB_le1
      have hFA2_nn : (0 : ℚ) ≤ FA2.card := Nat.cast_nonneg _
      have hB0_nn : (0 : ℚ) ≤ (FB0.card : ℚ) * (20 / 1230) := mul_nonneg (Nat.cast_nonneg _) (by norm_num)
      rw [hkx30]; linarith

private lemma charge_out_D6_deg4_noD5 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) [NeZero k]
    (x : Fin n) (hxV : x ∉ Set.range (vertF r a k))
    (hnoQ : ∀ i : ZMod k, tgt r a k i = x → ¬ isQ r a k i)
    (hnoW : ∀ i : ZMod k, tgt r a k i = x → ¬ isW r a k i)
    (d6 : G.Dart) (h6fst : d6.fst = x) (h6sz : faceSize r d6 = 6)
    (hno5 : ∀ d : G.Dart, d.fst = x → faceSize r d ≠ 5)
    (hdx4 : Nat.card (G.neighborSet x) = 4) :
    adjCharge r a k x ≤ curvature r x := by
  classical
  have hv_inj : Function.Injective (vertF r a k) := vertF_inj hr hmin hf hk hka hk42
  let F := Finset.univ.filter (fun i : ZMod k => tgt r a k i = x)
  let FA0 := Finset.univ.filter (fun j : ZMod k => defA r a k j ∧ vertF r a k j = x)
  let FA1 := Finset.univ.filter (fun j : ZMod k => defA r a k j ∧ vertF r a k (j + 1) = x)
  let FA2 := Finset.univ.filter (fun j : ZMod k => defA r a k j ∧ (outDart r a k j).snd = x)
  let FB0 := Finset.univ.filter (fun j : ZMod k => defB r a k j ∧ (outDart r a k j).snd = x)
  let FB1 := Finset.univ.filter (fun j : ZMod k => defB r a k j ∧ (r (outDart r a k j).symm).snd = x)
  let FB2 := Finset.univ.filter (fun j : ZMod k => defB r a k j ∧ (outDart r a k (j - 2)).snd = x)
  change (F.card : ℚ) * (1 / 41) - (FA0.card : ℚ) * (19 / 1230) +
    (FA1.card : ℚ) * (11 / 1230) + (FA2.card : ℚ) * (8 / 1230) -
    (FB0.card : ℚ) * (20 / 1230) + (FB1.card : ℚ) * (10 / 1230) +
    (FB2.card : ℚ) * (10 / 1230) ≤ curvature r x
  have hFA0_0 : FA0 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro m hm; exact hxV ⟨m, (Finset.mem_filter.mp hm).2.2⟩
  have hFA1_0 : FA1 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro m hm; exact hxV ⟨m + 1, (Finset.mem_filter.mp hm).2.2⟩
  have hD5_0 : (Finset.univ.filter (fun d : G.Dart => d.fst = x ∧ faceSize r d = 5)) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro d hd
    exact hno5 d (Finset.mem_filter.mp hd).2.1 (Finset.mem_filter.mp hd).2.2
  have h5c : FA2.card + FB2.card ≤
      (Finset.univ.filter (fun d : G.Dart => d.fst = x ∧ faceSize r d = 5)).card :=
    count_5_le hr hmin hf hk hka hk42 x
  rw [hD5_0, Finset.card_empty] at h5c
  have hFA2_0 : FA2.card = 0 := by omega
  have hFB2_0 : FB2.card = 0 := by omega
  have hFB1_0 : FB1 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
    have ⟨hjB, hjx⟩ := (Finset.mem_filter.mp hj).2
    have hdb := defB_darts hr hmin hf hk hka hk42 j hjB
    exact hno5 (r (outDart r a k j).symm).symm hjx hdb.1
  rw [hFA0_0, hFA1_0, hFA2_0, hFB2_0, hFB1_0, Finset.card_empty]
  simp only [Nat.cast_zero, zero_mul, sub_zero, add_zero]
  have hB0_nn : (0 : ℚ) ≤ (FB0.card : ℚ) * (20 / 1230) := by positivity
  by_cases hFempty : F = ∅
  · rw [hFempty, Finset.card_empty, Nat.cast_zero, zero_mul]; linarith [hk x]
  · have hF_ST : ∀ i ∈ F, (isS r a k i ∧ (outDart r a k i).snd = x) ∨
        (isT r a k i ∧ (outDart r a k (i + 1)).snd = x) := by
      intro i hi
      have hti : tgt r a k i = x := (Finset.mem_filter.mp hi).2
      rcases tgt_out_V0 hmin hf hk hka hk42 i (hti ▸ hxV) with ⟨hQ, _⟩ | ⟨hW, _⟩ | ⟨hS, hx⟩ | ⟨hT, hx⟩
      · exact False.elim (hnoQ i hti hQ)
      · exact False.elim (hnoW i hti hW)
      · exact Or.inl ⟨hS, hx.symm.trans hti⟩
      · exact Or.inr ⟨hT, hx.symm.trans hti⟩
    obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr hFempty
    obtain ⟨j0, hj0S, hj0x⟩ : ∃ j0 : ZMod k, isS r a k j0 ∧ (outDart r a k j0).snd = x := by
      rcases hF_ST i0 hi0 with ⟨hS, hx⟩ | ⟨hT, hx⟩
      · exact ⟨i0, hS, hx⟩
      · exact ⟨i0 + 1, (isT_to_isS hr hmin hf hk hka hk42 i0 hT).1, hx⟩
    obtain ⟨_, d3, _, h3fst, _, h3sz, _⟩ := isS_dart6 hr hmin hf hk hka hk42 j0 hj0S
    have hdx4' : Nat.card (G.neighborSet d6.fst) = 4 := by rw [h6fst]; exact hdx4
    obtain ⟨hper, _, hcurv⟩ := curvature_eq_deg4 r hr d6 hdx4'
    rw [h6fst, h6sz] at hcurv
    have ⟨_, _, hfilt⟩ := darts_fst_eq_cycle_image r hr d6
    rw [hdx4'] at hfilt
    have hd3_in : d3 ∈ Finset.univ.filter (fun e : G.Dart => e.fst = d6.fst) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ d3, (h3fst.trans hj0x).trans h6fst.symm⟩
    rw [hfilt] at hd3_in; simp only [Finset.mem_image, Finset.mem_range] at hd3_in
    obtain ⟨td3, htd3, hd3eq⟩ := hd3_in
    have hhas3 : faceSize r (r d6) = 3 ∨ faceSize r (r (r d6)) = 3 ∨
        faceSize r (r (r (r d6))) = 3 := by
      interval_cases td3
      · exfalso; simp only [Function.iterate_zero, id_eq] at hd3eq; rw [← hd3eq, h6sz] at h3sz; omega
      · left; simp only [Function.iterate_one] at hd3eq; rwa [hd3eq]
      · right; left; simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at hd3eq; rwa [hd3eq]
      · right; right; simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at hd3eq; rwa [hd3eq]
    have hpos4 : (0 : ℚ) < -1 + 1 / 6 + (faceSize r (r d6) : ℚ)⁻¹ +
        (faceSize r (r (r d6)) : ℚ)⁻¹ + (faceSize r (r (r (r d6))) : ℚ)⁻¹ := by
      have := hk x; norm_num at hcurv; linarith
    obtain ⟨hf1_5, hf2_5, hf3_5, _⟩ := deg4_six_arith (hf _) (hf _) (hf _) hhas3 hpos4
    have hf1_ne5 : faceSize r (r d6) ≠ 5 := hno5 _ ((r_fst r hr _).trans h6fst)
    have hf2_ne5 : faceSize r (r (r d6)) ≠ 5 := hno5 _ ((r_fst r hr _).trans ((r_fst r hr _).trans h6fst))
    have hf3_ne5 : faceSize r (r (r (r d6))) ≠ 5 :=
      hno5 _ ((r_fst r hr _).trans ((r_fst r hr _).trans ((r_fst r hr _).trans h6fst)))
    have hf1_4 : faceSize r (r d6) ≤ 4 := by omega
    have hf2_4 : faceSize r (r (r d6)) ≤ 4 := by omega
    have hf3_4 : faceSize r (r (r (r d6))) ≤ 4 := by omega
    have hd6_uniq : ∀ e : G.Dart, e.fst = x → faceSize r e = 6 → e = d6 := by
      intro e hef hes
      have hmem : e ∈ Finset.univ.filter (fun y : G.Dart => y.fst = d6.fst) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, hef.trans h6fst.symm⟩
      rw [hfilt] at hmem; simp only [Finset.mem_image, Finset.mem_range] at hmem
      obtain ⟨t, ht, rfl⟩ := hmem
      interval_cases t
      · rfl
      · exfalso; simp only [Function.iterate_one] at hes; omega
      · exfalso; simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at hes; omega
      · exfalso; simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at hes; omega
    let F1 := F.filter (fun i => isS r a k i ∧ sideSize r a k (i - 1) = 6)
    let F2 := F.filter (fun i => isS r a k i ∧ sideSize r a k i = 6)
    let F3 := F.filter (fun i => isT r a k i)
    have hF1_eq : ∀ i ∈ F1, (outDart r a k i).symm = d6 ∧ faceSize r (r d6) = 3 := by
      intro i hi
      have hiF := (Finset.mem_filter.mp hi).1; have ⟨hiS, hprev6⟩ := (Finset.mem_filter.mp hi).2
      have hix : (outDart r a k i).snd = x := by
        rcases hF_ST i hiF with ⟨_, h⟩ | ⟨hT, _⟩
        · exact h
        · exact False.elim (by have := hiS.1; have := hT.1; omega)
      have hs_o6 : faceSize r (outDart r a k i).symm = 6 := by
        rw [faceSize_outDart_symm hr hmin hf hk hka hk42 i, hprev6]
      have hd6_i : (outDart r a k i).symm = d6 := hd6_uniq _ hix hs_o6
      have hi3 : sideSize r a k i = 3 := by
        obtain ⟨_, _, hcases⟩ := vertF_deg3_spec hr hf hk hka hk42 i hiS.1
        rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      refine ⟨hd6_i, ?_⟩
      rw [← hd6_i, faceSize_r_of_symm, SimpleGraph.Dart.symm_symm, faceSize_outDart hka i, hi3]
    have hF2_eq : ∀ i ∈ F2, (outDart r a k i).symm = r (r (r d6)) ∧ faceSize r (r (r (r d6))) = 3 := by
      intro i hi
      have hiF := (Finset.mem_filter.mp hi).1; have ⟨hiS, hcurr6⟩ := (Finset.mem_filter.mp hi).2
      have hix : (outDart r a k i).snd = x := by
        rcases hF_ST i hiF with ⟨_, h⟩ | ⟨hT, _⟩
        · exact h
        · exact False.elim (by have := hiS.1; have := hT.1; omega)
      have hs_r6 : faceSize r (r (outDart r a k i).symm) = 6 := by
        rw [faceSize_r_of_symm, SimpleGraph.Dart.symm_symm, faceSize_outDart hka i, hcurr6]
      have hr_d6 : r (outDart r a k i).symm = d6 := hd6_uniq _ ((r_fst r hr _).trans hix) hs_r6
      have hd_eq : (outDart r a k i).symm = r (r (r d6)) := r.injective (hr_d6.trans hper.symm)
      have hprev3 : sideSize r a k (i - 1) = 3 := by
        obtain ⟨_, _, hcases⟩ := vertF_deg3_spec hr hf hk hka hk42 i hiS.1
        rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      refine ⟨hd_eq, ?_⟩
      rw [← hd_eq, faceSize_outDart_symm hr hmin hf hk hka hk42 i, hprev3]
    have hF3_eq : ∀ i ∈ F3, (outDart r a k i).symm = r (r d6) ∧ faceSize r (r (r d6)) = 3 := by
      intro i hi
      have hiF := (Finset.mem_filter.mp hi).1; have hiT := (Finset.mem_filter.mp hi).2
      have hix1 : (outDart r a k (i + 1)).snd = x := by
        rcases hF_ST i hiF with ⟨hS, _⟩ | ⟨_, h⟩
        · exact False.elim (by have := hS.1; have := hiT.1; omega)
        · exact h
      obtain ⟨_, _, hr_eq, hsz1, _, hsz3⟩ := isT_to_isS hr hmin hf hk hka hk42 i hiT
      have hr_d6 : r (outDart r a k (i + 1)).symm = d6 := hd6_uniq _ ((r_fst r hr _).trans hix1) hsz3
      have hd1 : (outDart r a k (i + 1)).symm = r (r (r d6)) := r.injective (hr_d6.trans hper.symm)
      have hd0 : (outDart r a k i).symm = r (r d6) := r.injective (hr_eq.trans hd1)
      exact ⟨hd0, by rw [← hd0, hsz1]⟩
    have hF1_le1 : F1.card ≤ 1 := by
      rw [Finset.card_le_one]; intro i1 hi1 i2 hi2
      have := congrArg (fun d : G.Dart => d.snd) ((hF1_eq i1 hi1).1.trans (hF1_eq i2 hi2).1.symm)
      change (outDart r a k i1).fst = (outDart r a k i2).fst at this
      rw [outDart_fst hr, outDart_fst hr] at this; exact hv_inj this
    have hF2_le1 : F2.card ≤ 1 := by
      rw [Finset.card_le_one]; intro i1 hi1 i2 hi2
      have := congrArg (fun d : G.Dart => d.snd) ((hF2_eq i1 hi1).1.trans (hF2_eq i2 hi2).1.symm)
      change (outDart r a k i1).fst = (outDart r a k i2).fst at this
      rw [outDart_fst hr, outDart_fst hr] at this; exact hv_inj this
    have hF3_le1 : F3.card ≤ 1 := by
      rw [Finset.card_le_one]; intro i1 hi1 i2 hi2
      have := congrArg (fun d : G.Dart => d.snd) ((hF3_eq i1 hi1).1.trans (hF3_eq i2 hi2).1.symm)
      change (outDart r a k i1).fst = (outDart r a k i2).fst at this
      rw [outDart_fst hr, outDart_fst hr] at this; exact hv_inj this
    have hFsub : F ⊆ F1 ∪ F2 ∪ F3 := by
      intro i hi; simp only [Finset.mem_union]
      rcases hF_ST i hi with ⟨hSi, _⟩ | ⟨hTi, _⟩
      · rcases hSi.2 with hprev | hcurr
        · left; left; exact Finset.mem_filter.mpr ⟨hi, hSi, hprev⟩
        · left; right; exact Finset.mem_filter.mpr ⟨hi, hSi, hcurr⟩
      · right; exact Finset.mem_filter.mpr ⟨hi, hTi⟩
    have hcard3 : F.card ≤ 3 := by
      calc F.card ≤ (F1 ∪ F2 ∪ F3).card := Finset.card_le_card hFsub
        _ ≤ F1.card + F2.card + F3.card := by
            have := Finset.card_union_le (F1 ∪ F2) F3; have := Finset.card_union_le F1 F2; omega
        _ ≤ 3 := by omega
    by_cases hle2 : F.card ≤ 2
    · have hF2q : (F.card : ℚ) ≤ 2 := by exact_mod_cast hle2
      have h1_ge : 3 ≤ faceSize r (r d6) := hf _
      have h2_ge : 3 ≤ faceSize r (r (r d6)) := hf _
      have h3_ge : 3 ≤ faceSize r (r (r (r d6))) := hf _
      set a1 := faceSize r (r d6); set a2 := faceSize r (r (r d6)); set a3 := faceSize r (r (r (r d6)))
      have hkx12 : (1 / 12 : ℚ) ≤ curvature r x := by
        rw [hcurv]
        interval_cases a1 <;> interval_cases a2 <;> interval_cases a3 <;>
          (norm_num at hpos4 <;> norm_num)
      linarith
    · have heq3 : F.card = 3 := by omega
      have h1pos : 0 < F1.card := by
        have := Finset.card_le_card hFsub; have := Finset.card_union_le (F1 ∪ F2) F3
        have := Finset.card_union_le F1 F2; omega
      have h2pos : 0 < F2.card := by
        have := Finset.card_le_card hFsub; have := Finset.card_union_le (F1 ∪ F2) F3
        have := Finset.card_union_le F1 F2; omega
      have h3pos : 0 < F3.card := by
        have := Finset.card_le_card hFsub; have := Finset.card_union_le (F1 ∪ F2) F3
        have := Finset.card_union_le F1 F2; omega
      obtain ⟨i1, hi1⟩ := Finset.card_pos.mp h1pos
      obtain ⟨i2, hi2⟩ := Finset.card_pos.mp h2pos
      obtain ⟨i3, hi3⟩ := Finset.card_pos.mp h3pos
      rw [(hF1_eq i1 hi1).2, (hF3_eq i3 hi3).2, (hF2_eq i2 hi2).2] at hcurv
      rw [heq3, hcurv]; norm_num; linarith

private lemma charge_out_noD6 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k) [NeZero k]
    (x : Fin n) (hxV : x ∉ Set.range (vertF r a k))
    (hnoQ : ∀ i : ZMod k, tgt r a k i = x → ¬ isQ r a k i)
    (hnoW : ∀ i : ZMod k, tgt r a k i = x → ¬ isW r a k i)
    (hno6 : ∀ d : G.Dart, d.fst = x → faceSize r d ≠ 6) :
    adjCharge r a k x ≤ curvature r x := by
  classical
  let F := Finset.univ.filter (fun i : ZMod k => tgt r a k i = x)
  let FA0 := Finset.univ.filter (fun j : ZMod k => defA r a k j ∧ vertF r a k j = x)
  let FA1 := Finset.univ.filter (fun j : ZMod k => defA r a k j ∧ vertF r a k (j + 1) = x)
  let FA2 := Finset.univ.filter (fun j : ZMod k => defA r a k j ∧ (outDart r a k j).snd = x)
  let FB0 := Finset.univ.filter (fun j : ZMod k => defB r a k j ∧ (outDart r a k j).snd = x)
  let FB1 := Finset.univ.filter (fun j : ZMod k => defB r a k j ∧ (r (outDart r a k j).symm).snd = x)
  let FB2 := Finset.univ.filter (fun j : ZMod k => defB r a k j ∧ (outDart r a k (j - 2)).snd = x)
  let D5 := Finset.univ.filter (fun d : G.Dart => d.fst = x ∧ faceSize r d = 5)
  change (F.card : ℚ) * (1 / 41) - (FA0.card : ℚ) * (19 / 1230) +
    (FA1.card : ℚ) * (11 / 1230) + (FA2.card : ℚ) * (8 / 1230) -
    (FB0.card : ℚ) * (20 / 1230) + (FB1.card : ℚ) * (10 / 1230) +
    (FB2.card : ℚ) * (10 / 1230) ≤ curvature r x
  have hFA0_0 : FA0 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro m hm; exact hxV ⟨m, (Finset.mem_filter.mp hm).2.2⟩
  have hFA1_0 : FA1 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro m hm; exact hxV ⟨m + 1, (Finset.mem_filter.mp hm).2.2⟩
  have hF_0 : F = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
    have hti : tgt r a k i = x := (Finset.mem_filter.mp hi).2
    obtain ⟨j0, hj0S, hj0x⟩ : ∃ j0 : ZMod k, isS r a k j0 ∧ (outDart r a k j0).snd = x := by
      rcases tgt_out_V0 hmin hf hk hka hk42 i (hti ▸ hxV) with ⟨hQ, _⟩ | ⟨hW, _⟩ | ⟨hS, hx⟩ | ⟨hT, hx⟩
      · exact False.elim (hnoQ i hti hQ)
      · exact False.elim (hnoW i hti hW)
      · exact ⟨i, hS, hx.symm.trans hti⟩
      · exact ⟨i + 1, (isT_to_isS hr hmin hf hk hka hk42 i hT).1, hx.symm.trans hti⟩
    obtain ⟨d6, _, h6f, _, h6s, _, _⟩ := isS_dart6 hr hmin hf hk hka hk42 j0 hj0S
    exact hno6 d6 (h6f.trans hj0x) h6s
  have hD6_0 : (Finset.univ.filter (fun d : G.Dart => d.fst = x ∧ faceSize r d = 6)) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro d hd
    exact hno6 d (Finset.mem_filter.mp hd).2.1 (Finset.mem_filter.mp hd).2.2
  have h6c : FB1.card ≤
      (Finset.univ.filter (fun d : G.Dart => d.fst = x ∧ faceSize r d = 6)).card :=
    count_6_le hr hmin hf hk hka hk42 x
  rw [hD6_0, Finset.card_empty] at h6c
  have hFB1_0 : FB1.card = 0 := by omega
  rw [hFA0_0, hFA1_0, hF_0, Finset.card_empty, hFB1_0]
  simp only [Nat.cast_zero, zero_mul, sub_zero, zero_add, add_zero]
  have hB0_nn : (0 : ℚ) ≤ (FB0.card : ℚ) * (20 / 1230) := by positivity
  have h5c : FA2.card + FB2.card ≤ D5.card := count_5_le hr hmin hf hk hka hk42 x
  by_cases hAB0 : FA2.card + FB2.card = 0
  · have hA0 : FA2.card = 0 := by omega
    have hB20 : FB2.card = 0 := by omega
    rw [hA0, hB20]; simp only [Nat.cast_zero, zero_mul, add_zero]; linarith [hk x]
  · have hex_335 : ∃ d5 : G.Dart, d5.fst = x ∧ faceSize r d5 = 5 ∧
        faceSize r (r.symm d5) = 3 ∧ faceSize r (r.symm (r.symm d5)) = 3 := by
      by_cases hApos : 0 < FA2.card
      · obtain ⟨m, hm⟩ := Finset.card_pos.mp hApos
        have ⟨hmA, hmx⟩ := (Finset.mem_filter.mp hm).2
        have hda := defA_darts hr hmin hf hk hka hk42 m hmA
        refine ⟨r (outDart r a k m).symm, (r_fst r hr _).trans hmx, hda.2.2.2.2, ?_, ?_⟩
        · rw [Equiv.symm_apply_apply]; exact hda.2.2.2.1
        · rw [Equiv.symm_apply_apply]
          have h1 : r.symm (outDart r a k m).symm = (outDart r a k (m - 1)).symm :=
            (Equiv.symm_apply_eq r).mpr hda.2.1.symm
          rw [h1]; exact hda.2.2.1
      · have hBpos : 0 < FB2.card := by omega
        obtain ⟨j, hj⟩ := Finset.card_pos.mp hBpos
        have ⟨hjB, hjx⟩ := (Finset.mem_filter.mp hj).2
        have hdb := defB_darts hr hmin hf hk hka hk42 j hjB
        refine ⟨r (triTop r a k (j - 1)), (r_fst r hr _).trans (hdb.2.2.1.trans hjx),
          hdb.2.2.2.2.2.2.2.2, ?_, ?_⟩
        · rw [Equiv.symm_apply_apply]; exact hdb.2.2.2.2.2.2.2.1
        · rw [Equiv.symm_apply_apply]
          have h1 : r.symm (triTop r a k (j - 1)) = (midDart r a k (j - 1)).symm :=
            (Equiv.symm_apply_eq r).mpr hdb.2.2.2.2.2.1.symm
          rw [h1]; exact hdb.2.2.2.2.2.2.1
    obtain ⟨d5, h5fst, h5sz, h3_p1, h3_p2⟩ := hex_335
    have hge3 : 3 ≤ Nat.card (G.neighborSet x) := hmin x
    have hle5 : Nat.card (G.neighborSet x) ≤ 5 := deg_le_five r hf hk x
    have h345 : Nat.card (G.neighborSet x) = 3 ∨
        Nat.card (G.neighborSet x) = 4 ∨ Nat.card (G.neighborSet x) = 5 := by omega
    rcases h345 with hdx3 | hdx4 | hdx5
    · have hdx3' : Nat.card (G.neighborSet d5.fst) = 3 := by rw [h5fst]; exact hdx3
      obtain ⟨hper, _, _, _, hcurv⟩ := curvature_eq_deg3 r hr d5 hdx3'
      have hr1 : r d5 = r.symm (r.symm d5) := by
        apply r.injective; apply r.injective
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hper
      have hr2 : r (r d5) = r.symm d5 := by
        apply r.injective; rw [Equiv.apply_symm_apply]; exact hper
      rw [h5fst, h5sz, hr2, hr1, h3_p1, h3_p2] at hcurv
      have ⟨_, _, hfilt⟩ := darts_fst_eq_cycle_image r hr d5
      rw [hdx3'] at hfilt
      have hD5_le1 : D5.card ≤ 1 := by
        have hsub : D5 ⊆ {d5} := by
          intro e he; rw [Finset.mem_singleton]
          have ⟨hef, hes⟩ := (Finset.mem_filter.mp he).2
          have hmem : e ∈ Finset.univ.filter (fun y : G.Dart => y.fst = d5.fst) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ e, hef.trans h5fst.symm⟩
          rw [hfilt] at hmem; simp only [Finset.mem_image, Finset.mem_range] at hmem
          obtain ⟨t, ht, rfl⟩ := hmem
          interval_cases t
          · rfl
          · exfalso; simp only [Function.iterate_one, hr1, h3_p2] at hes; omega
          · exfalso; simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hr2, h3_p1] at hes; omega
        exact (Finset.card_le_card hsub).trans (by simp)
      have hABq : (FA2.card : ℚ) + (FB2.card : ℚ) ≤ 1 := by exact_mod_cast (h5c.trans hD5_le1)
      have hFA2_nn : (0 : ℚ) ≤ FA2.card := Nat.cast_nonneg _
      rw [hcurv]; norm_num; linarith
    · have hdx4' : Nat.card (G.neighborSet d5.fst) = 4 := by rw [h5fst]; exact hdx4
      obtain ⟨hper, _, hcurv⟩ := curvature_eq_deg4 r hr d5 hdx4'
      have hr2 : r (r d5) = r.symm (r.symm d5) := by
        apply r.injective; apply r.injective
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hper
      have hr3 : r (r (r d5)) = r.symm d5 := by
        apply r.injective; rw [Equiv.apply_symm_apply]; exact hper
      rw [h5fst, h5sz, hr3, hr2, h3_p1, h3_p2] at hcurv
      have hpos4 : (0 : ℚ) < -1 + 1 / 3 + 1 / 3 + 1 / 5 + (faceSize r (r d5) : ℚ)⁻¹ := by
        have := hk x; norm_num at hcurv; linarith
      obtain ⟨hf7, hf_eq7, hf_eq5, hf_le4⟩ := deg4_two_threes_five_arith (hf (r d5)) hpos4
      have ⟨_, _, hfilt⟩ := darts_fst_eq_cycle_image r hr d5
      rw [hdx4'] at hfilt
      have hD5_sub : D5 ⊆ {d5, r d5} := by
        intro e he
        have ⟨hef, hes⟩ := (Finset.mem_filter.mp he).2
        have hmem : e ∈ Finset.univ.filter (fun y : G.Dart => y.fst = d5.fst) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ e, hef.trans h5fst.symm⟩
        rw [hfilt] at hmem; simp only [Finset.mem_image, Finset.mem_range] at hmem
        obtain ⟨t, ht, rfl⟩ := hmem
        simp only [Finset.mem_insert, Finset.mem_singleton]
        interval_cases t
        · left; rfl
        · right; rfl
        · exfalso; simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hr2, h3_p2] at hes; omega
        · exfalso; simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hr3, h3_p1] at hes; omega
      by_cases hf5 : faceSize r (r d5) = 5
      · have hD5_le2 : D5.card ≤ 2 := (Finset.card_le_card hD5_sub).trans Finset.card_le_two
        have hABq : (FA2.card : ℚ) + (FB2.card : ℚ) ≤ 2 := by exact_mod_cast (h5c.trans hD5_le2)
        have hFA2_nn : (0 : ℚ) ≤ FA2.card := Nat.cast_nonneg _
        have hc := hf_eq5 hf5; norm_num at hcurv; linarith
      · have hD5_le1 : D5.card ≤ 1 := by
          have hsub1 : D5 ⊆ {d5} := by
            intro e he
            have hmem := hD5_sub he
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
            rcases hmem with rfl | rfl
            · rfl
            · exfalso; exact hf5 (Finset.mem_filter.mp he).2.2
          exact (Finset.card_le_card hsub1).trans (by simp)
        have hAB_le1 : FA2.card + FB2.card ≤ 1 := h5c.trans hD5_le1
        by_cases hf7' : faceSize r (r d5) = 7
        · have hFB2_0 : FB2 = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
            have ⟨hjB, hjx⟩ := (Finset.mem_filter.mp hj).2
            have hdb := defB_darts hr hmin hf hk hka hk42 j hjB
            have hj5 : r (triTop r a k (j - 1)) ∈ D5 :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (r_fst r hr _).trans (hdb.2.2.1.trans hjx), hdb.2.2.2.2.2.2.2.2⟩
            have heq5 : r (triTop r a k (j - 1)) = d5 :=
              Finset.card_le_one.mp hD5_le1 _ hj5 _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h5fst, h5sz⟩)
            have ht_eq : triTop r a k (j - 1) = r.symm d5 := (Equiv.eq_symm_apply r).mpr heq5
            have hm_eq : (midDart r a k (j - 1)).symm = r.symm (r.symm d5) :=
              r.injective (hdb.2.2.2.2.2.1.trans (ht_eq.trans (Equiv.apply_symm_apply r _).symm))
            have ho_eq : (outDart r a k (j - 2)).symm = r d5 := by
              apply r.injective; rw [hdb.2.2.2.2.1, hm_eq, ← hr2]
            have hsz_o : faceSize r (outDart r a k (j - 2)).symm ≤ 6 := by
              rw [faceSize_outDart_symm hr hmin hf hk hka hk42 (j - 2)]
              exact sideSize_le_six hr hmin hf hk hka hk42 _
            rw [ho_eq, hf7'] at hsz_o; omega
          rw [hFB2_0, Finset.card_empty] at hAB_le1 ⊢
          simp only [Nat.cast_zero, zero_mul, add_zero]
          have hAq : (FA2.card : ℚ) ≤ 1 := by exact_mod_cast hAB_le1
          have hc := hf_eq7 hf7'; norm_num at hcurv; linarith
        · have hne6 : faceSize r (r d5) ≠ 6 := hno6 _ ((r_fst r hr _).trans h5fst)
          have hle4 : faceSize r (r d5) ≤ 4 := by omega
          have hABq : (FA2.card : ℚ) + (FB2.card : ℚ) ≤ 1 := by exact_mod_cast hAB_le1
          have hFA2_nn : (0 : ℚ) ≤ FA2.card := Nat.cast_nonneg _
          have hc := hf_le4 hle4; norm_num at hcurv; linarith
    · have hdx5' : Nat.card (G.neighborSet d5.fst) = 5 := by rw [h5fst]; exact hdx5
      obtain ⟨_, _, hcurv⟩ := curvature_eq_deg5 r hr d5 hdx5'
      rw [h5fst, h5sz] at hcurv
      have hpos5 : (0 : ℚ) < -3 / 2 + 1 / 5 + (faceSize r (r d5) : ℚ)⁻¹ +
          (faceSize r (r (r d5)) : ℚ)⁻¹ + (faceSize r (r (r (r d5))) : ℚ)⁻¹ +
          (faceSize r (r (r (r (r d5)))) : ℚ)⁻¹ := by
        have := hk x; norm_num at hcurv; linarith
      obtain ⟨hs1, hs2, hs3, hs4⟩ := deg5_five_arith (hf _) (hf _) (hf _) (hf _) hpos5
      have ⟨_, _, hfilt⟩ := darts_fst_eq_cycle_image r hr d5
      rw [hdx5'] at hfilt
      have hD5_le1 : D5.card ≤ 1 := by
        have hsub : D5 ⊆ {d5} := by
          intro e he; rw [Finset.mem_singleton]
          have ⟨hef, hes⟩ := (Finset.mem_filter.mp he).2
          have hmem : e ∈ Finset.univ.filter (fun y : G.Dart => y.fst = d5.fst) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ e, hef.trans h5fst.symm⟩
          rw [hfilt] at hmem; simp only [Finset.mem_image, Finset.mem_range] at hmem
          obtain ⟨t, ht, rfl⟩ := hmem
          interval_cases t
          · rfl
          · exfalso; simp only [Function.iterate_one] at hes; omega
          · exfalso; simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at hes; omega
          · exfalso; simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at hes; omega
          · exfalso; simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at hes; omega
        exact (Finset.card_le_card hsub).trans (by simp)
      have hABq : (FA2.card : ℚ) + (FB2.card : ℚ) ≤ 1 := by exact_mod_cast (h5c.trans hD5_le1)
      have hFA2_nn : (0 : ℚ) ≤ FA2.card := Nat.cast_nonneg _
      rw [hcurv, hs1, hs2, hs3, hs4]; norm_num; linarith

private lemma mixed_belt_contradiction (hp : IsPCC G)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk42 : 42 ≤ k)
    (hnot_quad : ¬ ∀ j : ZMod k, sideSize r a k j = 4)
    (hnot_deg4 : ¬ ∀ j : ZMod k, Nat.card (G.neighborSet (vertF r a k j)) = 4) : False := by
  classical
  have : NeZero k := ⟨by omega⟩
  have hmin := hp.2.1
  have hv_inj : Function.Injective (vertF r a k) := vertF_inj hr hmin hf hk hka hk42
  have hcharge : ∀ x : Fin n,
      adjCharge r a k x ≤
        if x ∈ Set.range (vertF r a k) then curvature r x - (k : ℚ)⁻¹ else curvature r x := by
    intro x
    by_cases hxV : x ∈ Set.range (vertF r a k)
    · rw [if_pos hxV]
      obtain ⟨m, rfl⟩ := hxV
      exact charge_in_V0 hr hmin hf hk hka hk42 m
    · rw [if_neg hxV]
      by_cases hQ : ∃ i0 : ZMod k, tgt r a k i0 = x ∧ isQ r a k i0
      · obtain ⟨i0, ht0, hQ0⟩ := hQ
        exact charge_out_Q hr hmin hf hk hka hk42 hnot_quad x hxV i0 ht0 hQ0
      · by_cases hW : ∃ i0 : ZMod k, tgt r a k i0 = x ∧ isW r a k i0
        · obtain ⟨i0, ht0, hW0⟩ := hW
          exact charge_out_W hr hmin hf hk hka hk42 hnot_deg4 x hxV i0 ht0 hW0
        · have hnoQ : ∀ i : ZMod k, tgt r a k i = x → ¬ isQ r a k i := fun i h1 h2 => hQ ⟨i, h1, h2⟩
          have hnoW : ∀ i : ZMod k, tgt r a k i = x → ¬ isW r a k i := fun i h1 h2 => hW ⟨i, h1, h2⟩
          by_cases hD6 : ∃ d6 : G.Dart, d6.fst = x ∧ faceSize r d6 = 6
          · obtain ⟨d6, h6fst, h6sz⟩ := hD6
            have hle4 := no_deg5_with_six r hf hk x d6 h6fst h6sz
            have hge3 := hmin x
            have h34 : Nat.card (G.neighborSet x) = 3 ∨ Nat.card (G.neighborSet x) = 4 := by omega
            rcases h34 with hdx3 | hdx4
            · exact charge_out_D6_deg3 hr hmin hf hk hka hk42 x hxV hnoQ hnoW d6 h6fst h6sz hdx3
            · by_cases hD5 : ∃ d5 : G.Dart, d5.fst = x ∧ faceSize r d5 = 5
              · obtain ⟨d5, h5fst, h5sz⟩ := hD5
                exact charge_out_D6_deg4_D5 hr hmin hf hk hka hk42 x hxV hnoQ hnoW d6 d5 h6fst h6sz h5fst h5sz hdx4
              · exact charge_out_D6_deg4_noD5 hr hmin hf hk hka hk42 x hxV hnoQ hnoW d6 h6fst h6sz
                  (fun d h1 h2 => hD5 ⟨d, h1, h2⟩) hdx4
          · exact charge_out_noD6 hr hmin hf hk hka hk42 x hxV hnoQ hnoW (fun d h1 h2 => hD6 ⟨d, h1, h2⟩)
  have hsum_lhs : ∑ x : Fin n, adjCharge r a k x = (k : ℚ) / 41 := by
    simp only [adjCharge, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hcard_tgt : ∑ x : Fin n, (Finset.univ.filter (fun i : ZMod k => tgt r a k i = x)).card = k := by
      have h1 := Finset.card_eq_sum_card_fiberwise (f := tgt r a k) (s := (Finset.univ : Finset (ZMod k)))
        (t := (Finset.univ : Finset (Fin n))) (fun _ _ => Finset.mem_univ _)
      rw [Finset.card_univ, ZMod.card] at h1; exact h1.symm
    have hq_tgt : (∑ x : Fin n, ((Finset.univ.filter (fun i : ZMod k => tgt r a k i = x)).card : ℚ)) = (k : ℚ) := by
      exact_mod_cast hcard_tgt
    have hq_A0 : (∑ x : Fin n, ((Finset.univ.filter (fun m : ZMod k => defA r a k m ∧ vertF r a k m = x)).card : ℚ)) =
        ((Finset.univ.filter (defA r a k)).card : ℚ) := by exact_mod_cast fiber_card_sum_eq (defA r a k) (vertF r a k)
    have hq_A1 : (∑ x : Fin n, ((Finset.univ.filter (fun m : ZMod k => defA r a k m ∧ vertF r a k (m + 1) = x)).card : ℚ)) =
        ((Finset.univ.filter (defA r a k)).card : ℚ) := by exact_mod_cast fiber_card_sum_eq (defA r a k) (fun m => vertF r a k (m + 1))
    have hq_A2 : (∑ x : Fin n, ((Finset.univ.filter (fun m : ZMod k => defA r a k m ∧ (outDart r a k m).snd = x)).card : ℚ)) =
        ((Finset.univ.filter (defA r a k)).card : ℚ) := by exact_mod_cast fiber_card_sum_eq (defA r a k) (fun m => (outDart r a k m).snd)
    have hq_B0 : (∑ x : Fin n, ((Finset.univ.filter (fun j : ZMod k => defB r a k j ∧ (outDart r a k j).snd = x)).card : ℚ)) =
        ((Finset.univ.filter (defB r a k)).card : ℚ) := by exact_mod_cast fiber_card_sum_eq (defB r a k) (fun j => (outDart r a k j).snd)
    have hq_B1 : (∑ x : Fin n, ((Finset.univ.filter (fun j : ZMod k => defB r a k j ∧ (r (outDart r a k j).symm).snd = x)).card : ℚ)) =
        ((Finset.univ.filter (defB r a k)).card : ℚ) := by exact_mod_cast fiber_card_sum_eq (defB r a k) (fun j => (r (outDart r a k j).symm).snd)
    have hq_B2 : (∑ x : Fin n, ((Finset.univ.filter (fun j : ZMod k => defB r a k j ∧ (outDart r a k (j - 2)).snd = x)).card : ℚ)) =
        ((Finset.univ.filter (defB r a k)).card : ℚ) := by exact_mod_cast fiber_card_sum_eq (defB r a k) (fun j => (outDart r a k (j - 2)).snd)
    rw [hq_tgt, hq_A0, hq_A1, hq_A2, hq_B0, hq_B1, hq_B2]
    ring
  have hsum_rhs : ∑ x : Fin n,
      (if x ∈ Set.range (vertF r a k) then curvature r x - (k : ℚ)⁻¹ else curvature r x) = 1 := by
    have hsplit : ∀ x : Fin n,
        (if x ∈ Set.range (vertF r a k) then curvature r x - (k : ℚ)⁻¹ else curvature r x) =
        curvature r x - (if x ∈ Set.range (vertF r a k) then (k : ℚ)⁻¹ else 0) := by
      intro x; split_ifs <;> ring
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, gaussBonnet G r he]
    have hV0_eq : Finset.univ.filter (fun x : Fin n => x ∈ Set.range (vertF r a k)) = Finset.univ.image (vertF r a k) := by
      ext x; simp
    have hind_sum : ∑ x : Fin n, (if x ∈ Set.range (vertF r a k) then (k : ℚ)⁻¹ else 0) = 1 := by
      rw [← Finset.sum_filter, hV0_eq, Finset.sum_const,
        Finset.card_image_of_injective _ hv_inj, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      have hkpos : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      field_simp [hkpos]
    rw [hind_sum]; norm_num
  have hle := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset (Fin n))) => hcharge x)
  rw [hsum_lhs, hsum_rhs] at hle
  have hkq : (42 : ℚ) ≤ k := by exact_mod_cast hk42
  linarith

private lemma faceSize_le_41 {n : ℕ} (G : SimpleGraph (Fin n)) (hp : IsPCC G)
    (r : Equiv.Perm G.Dart) (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (a : G.Dart) : faceSize r a ≤ 41 := by
  by_contra hgt
  set k := faceSize r a with hka
  have hk42 : 42 ≤ k := by omega
  by_cases hq : ∀ i : ZMod k, sideSize r a k i = 4
  · exact no_all_quads hp hr he hf hk hka.symm hk42 hq
  · by_cases hd4 : ∀ i : ZMod k, Nat.card (G.neighborSet (vertF r a k i)) = 4
    · exact no_all_deg4 hp hr he hf hk hka.symm hk42 hd4
    · exact mixed_belt_contradiction hp hr he hf hk hka.symm hk42 hq hd4

end MixedBelt

end OMA.P_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2_H2

theorem OMA.solution :
    OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2.H2 := by
  intro n G hp r hr he hf hk d
  exact OMA.P_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2_H2.faceSize_le_41
    G hp r hr he hf hk d
