import OMAReductions.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R1
import Mathlib

/-!
# Proof of `opg-what-is-the-largest-graph-of-positive-curvature.R2.H3.R1.H2`

We prove that in any finite positively curved spherical map `(G, r)` satisfying `IsPCC G`,
every face has size at most `60` (and in particular no face has size `≥ 106`).

The argument is purely combinatorial on the dart permutation `r` and face successor
`p = faceSuccessor r`:
1. Any face `F₀` of size `k ≥ 61` has pairwise distinct boundary vertices `v_i` (otherwise a
   repeated vertex has two darts of size `k` and nonpositive curvature), and every `v_i` has
   degree `3` with adjacent face sizes in `{(3,3),(3,4),(3,5),(3,6),(4,4)}` or degree `4`
   with face type `(3,3,3,k)`.
2. Every outer dart `e_i = r d_i` leaving `v_i` lands outside `V₀ = range v`, proved directly
   by dart-cycle induction with no topological input.
3. If every `v_i` has type `(4,4,k)` (resp. `(3,3,3,k)`), then either the outer ring has
   uniform degree `3` (resp. `4`), yielding an explicit graph isomorphism to the `k`-prism
   (resp. `k`-antiprism) contradicting `IsPCC G`, or some outer vertex has a different degree,
   forcing curvature `≥ 1/30` at every outer vertex and hence `k ≤ 30` by Gauss-Bonnet.
4. Otherwise, every `i : ZMod k` charges `1/60` to a single target vertex `tgt i` (either
   `v_i`, `v_{i+1}`, or an adjacent vertex outside `V₀`). Local curvature bounds at each
   target vertex show the total charge is at most `∑_{v ∈ V₀} (κ v - 1/k) + ∑_{w ∉ V₀} κ w = 1`,
   forcing `k ≤ 60`.
-/

namespace OMA.P_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R1_H2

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
    (hka : faceSize r a = k) (hk61 : 61 ≤ k)
    (hall : ∀ i : ZMod k, sideSize r a k i = 4) : False := by
  classical
  have hk42 : 42 ≤ k := by omega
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
    have hkq : (61 : ℚ) ≤ k := by exact_mod_cast hk61
    linarith

private lemma no_all_deg4 (hp : IsPCC G) (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk61 : 61 ≤ k)
    (hall : ∀ i : ZMod k, Nat.card (G.neighborSet (vertF r a k i)) = 4) : False := by
  classical
  have hk42 : 42 ≤ k := by omega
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
    have hkq : (61 : ℚ) ≤ k := by exact_mod_cast hk61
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

private lemma mixed_belt_contradiction (hp : IsPCC G)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hka : faceSize r a = k) (hk61 : 61 ≤ k)
    (hnot_quad : ¬ ∀ j : ZMod k, sideSize r a k j = 4)
    (hnot_deg4 : ¬ ∀ j : ZMod k, Nat.card (G.neighborSet (vertF r a k j)) = 4) : False := by
  classical
  have hk42 : 42 ≤ k := by omega
  have hk0 : 0 < k := by omega
  have : NeZero k := ⟨by omega⟩
  have hmin := hp.2.1
  let v := vertF r a k
  have hv_inj : Function.Injective v := vertF_inj hr hmin hf hk hka hk42
  let isQ (i : ZMod k) : Prop :=
    Nat.card (G.neighborSet (v i)) = 3 ∧ sideSize r a k (i - 1) = 4 ∧ sideSize r a k i = 4
  let isW (i : ZMod k) : Prop :=
    Nat.card (G.neighborSet (v i)) = 4 ∧ Nat.card (G.neighborSet (v (i + 1))) = 4
  let isS (i : ZMod k) : Prop :=
    Nat.card (G.neighborSet (v i)) = 3 ∧ (sideSize r a k (i - 1) = 6 ∨ sideSize r a k i = 6)
  let isT (i : ZMod k) : Prop :=
    Nat.card (G.neighborSet (v i)) = 4 ∧ Nat.card (G.neighborSet (v (i + 1))) = 3 ∧
      sideSize r a k (i + 1) = 6
  let isE (i : ZMod k) : Prop :=
    Nat.card (G.neighborSet (v i)) = 3 ∧ ¬ (sideSize r a k (i - 1) = 4 ∧ sideSize r a k i = 4) ∧
      ¬ (sideSize r a k (i - 1) = 6 ∨ sideSize r a k i = 6)
  let tgt : ZMod k → Fin n := fun i =>
    if Nat.card (G.neighborSet (v i)) = 4 then
      if Nat.card (G.neighborSet (v (i + 1))) = 4 then
        (outDart r a k i).snd
      else if sideSize r a k (i + 1) = 6 then
        (outDart r a k (i + 1)).snd
      else
        v (i + 1)
    else if sideSize r a k (i - 1) = 4 ∧ sideSize r a k i = 4 then
      (outDart r a k i).snd
    else if sideSize r a k (i - 1) = 6 ∨ sideSize r a k i = 6 then
      (outDart r a k i).snd
    else
      v i
  have hE_curv : ∀ i : ZMod k, isE i → (1 / 30 : ℚ) ≤ curvature r (v i) - (k : ℚ)⁻¹ := by
    intro i ⟨hd3, hnq, hns⟩
    obtain ⟨_, hcurv, hcases⟩ := vertF_deg3_spec hr hf hk hka hk42 i hd3
    set s1 := sideSize r a k (i - 1)
    set s2 := sideSize r a k i
    have hs1 : 3 ≤ s1 := hf _
    have hs2 : 3 ≤ s2 := hf _
    rcases hcases with ⟨h13, h26⟩ | ⟨h23, h16⟩ | ⟨h14, h24⟩
    · have h25 : s2 ≤ 5 := by omega
      rw [hcurv, h13]
      interval_cases s2 <;> norm_num <;> linarith
    · have h15 : s1 ≤ 5 := by omega
      rw [hcurv, h23]
      interval_cases s1 <;> norm_num <;> linarith
    · exact False.elim (hnq ⟨h14, h24⟩)
  have htgt_in_V0 : ∀ i m : ZMod k, tgt i = v m →
      (i = m ∧ isE m) ∨ (i + 1 = m ∧ isE m ∧ Nat.card (G.neighborSet (v i)) = 4) := by
    intro i m htm
    dsimp only [tgt] at htm
    split_ifs at htm with h4 h4' h6 hq hs
    · exact False.elim (outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 i ⟨m, htm.symm⟩)
    · exact False.elim (outDart_snd_not_mem_range_vertF hr hmin hf hk hka hk42 (i + 1) ⟨m, htm.symm⟩)
    · right
      have him : i + 1 = m := hv_inj htm
      have hsi : sideSize r a k i = 3 := (vertF_deg4_spec hr hf hk hka hk42 i h4).2.2.1
      have hdm : Nat.card (G.neighborSet (v m)) = 3 := by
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
      have hdi : Nat.card (G.neighborSet (v i)) = 3 := by
        rcases deg_vertF_three_or_four hmin hf hk hka hk42 i with h3 | h4''
        · exact h3
        · exact False.elim (h4 h4'')
      exact ⟨rfl, ⟨hdi, hq, hs⟩⟩
  have htgt_out_V0 : ∀ i : ZMod k, tgt i ∉ Set.range v →
      (isQ i ∧ tgt i = (outDart r a k i).snd) ∨
      (isW i ∧ tgt i = (outDart r a k i).snd) ∨
      (isS i ∧ tgt i = (outDart r a k i).snd) ∨
      (isT i ∧ tgt i = (outDart r a k (i + 1)).snd) := by
    intro i hout
    by_cases h4 : Nat.card (G.neighborSet (v i)) = 4
    · by_cases h4' : Nat.card (G.neighborSet (v (i + 1))) = 4
      · right; left
        exact ⟨⟨h4, h4'⟩, by dsimp only [tgt]; rw [if_pos h4, if_pos h4']⟩
      · by_cases h6 : sideSize r a k (i + 1) = 6
        · right; right; right
          have hd3 : Nat.card (G.neighborSet (v (i + 1))) = 3 := by
            rcases deg_vertF_three_or_four hmin hf hk hka hk42 (i + 1) with h3 | h4''
            · exact h3
            · exact False.elim (h4' h4'')
          exact ⟨⟨h4, hd3, h6⟩, by dsimp only [tgt]; rw [if_pos h4, if_neg h4', if_pos h6]⟩
        · exfalso
          apply hout
          refine ⟨i + 1, ?_⟩
          dsimp only [tgt]; rw [if_pos h4, if_neg h4', if_neg h6]
    · have hd3 : Nat.card (G.neighborSet (v i)) = 3 := by
        rcases deg_vertF_three_or_four hmin hf hk hka hk42 i with h3 | h4''
        · exact h3
        · exact False.elim (h4 h4'')
      by_cases hq : sideSize r a k (i - 1) = 4 ∧ sideSize r a k i = 4
      · left
        exact ⟨⟨hd3, hq.1, hq.2⟩, by dsimp only [tgt]; rw [if_neg h4, if_pos hq]⟩
      · by_cases hs : sideSize r a k (i - 1) = 6 ∨ sideSize r a k i = 6
        · right; right; left
          exact ⟨⟨hd3, hs⟩, by dsimp only [tgt]; rw [if_neg h4, if_neg hq, if_pos hs]⟩
        · exfalso
          apply hout
          refine ⟨i, ?_⟩
          dsimp only [tgt]; rw [if_neg h4, if_neg hq, if_neg hs]
  have hT_to_S : ∀ i : ZMod k, isT i → isS (i + 1) ∧
      (outDart r a k (i + 1)).snd = (outDart r a k i).snd ∧
      r (outDart r a k i).symm = (outDart r a k (i + 1)).symm ∧
      faceSize r (outDart r a k i).symm = 3 ∧
      faceSize r (outDart r a k (i + 1)).symm = 3 ∧
      faceSize r (r (outDart r a k (i + 1)).symm) = 6 := by
    intro i ⟨h4, hd3, h6⟩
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
  have hS_dart6 : ∀ j : ZMod k, isS j →
      ∃ d6 d3 : G.Dart, d6.fst = (outDart r a k j).snd ∧ d3.fst = (outDart r a k j).snd ∧
        faceSize r d6 = 6 ∧ faceSize r d3 = 3 ∧
        ((sideSize r a k (j - 1) = 6 ∧ d6 = (outDart r a k j).symm ∧ d3 = r d6) ∨
         (sideSize r a k j = 6 ∧ d6 = r (outDart r a k j).symm ∧ d3 = (outDart r a k j).symm)) := by
    intro j ⟨hd3, hs6⟩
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
  -- Pairwise disjointness at any `x ∉ Set.range v`
  have hno_QW : ∀ i j : ZMod k, isQ i → isW j → (outDart r a k i).snd ≠ (outDart r a k j).snd := by
    intro i j ⟨_, hi1, hi2⟩ ⟨hj1, hj2⟩ heq
    have hqi1 := quadTop_spec hr hmin hf hk hka hk42 (i - 1) hi1
    have hqi2 := quadTop_spec hr hmin hf hk hka hk42 i hi2
    rw [sub_add_cancel] at hqi1
    have htj2 := triTop_spec hr hmin hf hk hka hk42 (j + 1) hj2
    rw [add_sub_cancel_right] at htj2
    have hmidj := midDart_snd_eq_outDart_pred_snd hr hmin hf hk hka hk42 (j + 1) hj2
    rw [add_sub_cancel_right] at hmidj
    have hne_q : (outDart r a k i).symm ≠ quadTop r a k i := by
      intro h
      have := congrArg (fun d : G.Dart => d.snd) h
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
        intro h
        have := congrArg (fun d : G.Dart => d.snd) h
        change (outDart r a k j).fst = (midDart r a k (j + 1)).fst at this
        rw [outDart_fst hr, midDart_fst hr] at this
        have := hv_inj this
        have h10 : (1 : ZMod k) = 0 := by linear_combination -this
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
      simp only [DW]
      rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
      simp [h12, h13]
    have hszW : ∀ d ∈ DW, faceSize r d = 3 := by
      intro d hd
      simp only [DW, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · rw [faceSize_outDart_symm hr hmin hf hk hka hk42 j]
        exact (vertF_deg4_spec hr hf hk hka hk42 j hj1).2.1
      · rw [← hmidj.1, faceSize_faceSuccessor, faceSize_outDart hka j]
        exact (vertF_deg4_spec hr hf hk hka hk42 j hj1).2.2.1
      · exact htj2.1
    have hdisj : Disjoint DQ DW := by
      rw [Finset.disjoint_left]
      intro d hdQ hdW
      have h3 := hszW d hdW
      simp only [DQ, Finset.mem_insert, Finset.mem_singleton] at hdQ
      rcases hdQ with rfl | rfl
      · rw [hqi1.2.2.2.2.2] at h3; omega
      · rw [hqi2.1] at h3; omega
    have hsub : DQ ∪ DW ⊆ Finset.univ.filter (fun d : G.Dart => d.fst = (outDart r a k i).snd) := by
      intro d hd
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ d, ?_⟩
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
  have hno_QS : ∀ i j : ZMod k, isQ i → isS j → (outDart r a k i).snd ≠ (outDart r a k j).snd := by
    intro i j ⟨_, hi1, hi2⟩ hSj heq
    have hqi1 := quadTop_spec hr hmin hf hk hka hk42 (i - 1) hi1
    have hqi2 := quadTop_spec hr hmin hf hk hka hk42 i hi2
    rw [sub_add_cancel] at hqi1
    obtain ⟨d6, d3, h6fst, h3fst, h6sz, h3sz, _⟩ := hS_dart6 j hSj
    have hne_q : (outDart r a k i).symm ≠ quadTop r a k i := by
      intro h
      have := congrArg (fun d : G.Dart => d.snd) h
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
      rw [← card_darts_fst, ← hcard4]
      apply Finset.card_le_card
      intro d hd
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ d, ?_⟩
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · rfl
      · exact hqi2.2.1
      · exact h6fst.trans heq.symm
      · exact h3fst.trans heq.symm
    omega
  have hno_WS : ∀ i j : ZMod k, isW i → isS j → (outDart r a k i).snd ≠ (outDart r a k j).snd := by
    intro i j ⟨hi1, hi2⟩ hSj heq
    obtain ⟨d6, _, h6fst, _, h6sz, _, h6cases⟩ := hS_dart6 j hSj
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
        intro h
        have := congrArg (fun d : G.Dart => d.snd) h
        change (outDart r a k i).fst = (midDart r a k (i + 1)).fst at this
        rw [outDart_fst hr, midDart_fst hr] at this
        have := hv_inj this
        have h10 : (1 : ZMod k) = 0 := by linear_combination -this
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
      have h14 : (outDart r a k i).symm ≠ d6 := fun h => by rw [h, h6sz] at hsz_o; omega
      have h24 : (midDart r a k (i + 1)).symm ≠ d6 := fun h => by rw [h, h6sz] at hsz_m; omega
      have h34 : triTop r a k (i + 1) ≠ d6 := fun h => by rw [h, h6sz] at hsz_t; omega
      have hcard4 : S4.card = 4 := by
        simp only [S4]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h34]
        · simp [h23, h24]
        · simp [h12, h13, h14]
      rw [← card_darts_fst, ← hcard4]
      apply Finset.card_le_card
      intro d hd
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ d, ?_⟩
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
    rw [hfilt] at hmem
    simp only [Finset.mem_image, Finset.mem_range] at hmem
    obtain ⟨t, ht, hdt⟩ := hmem
    have hr1 : r (triTop r a k i).symm = (outDart r a k i).symm := hti1.2.2.2.2.1
    have hr2 : r (outDart r a k i).symm = (midDart r a k (i + 1)).symm := hmidi.1
    have hr3 : r (midDart r a k (i + 1)).symm = triTop r a k (i + 1) := hti2.2.2.2.1
    have hd6_eq : d6 = (triTop r a k i).symm := by
      interval_cases t
      · exact hdt.symm
      · exfalso
        simp only [Function.iterate_one, hr1] at hdt
        rw [← hdt, hsz_o] at h6sz; omega
      · exfalso
        simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hr1, hr2] at hdt
        rw [← hdt, hsz_m] at h6sz; omega
      · exfalso
        simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hr1, hr2, hr3] at hdt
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
  -- Main per-vertex charge bound
  have hcharge : ∀ x : Fin n,
      ((Finset.univ.filter (fun i : ZMod k => tgt i = x)).card : ℚ) * (1 / 60) ≤
        if x ∈ Set.range v then curvature r x - (k : ℚ)⁻¹ else curvature r x := by
    intro x
    let F := Finset.univ.filter (fun i : ZMod k => tgt i = x)
    change (F.card : ℚ) * (1 / 60) ≤ _
    by_cases hxV : x ∈ Set.range v
    · rw [if_pos hxV]
      obtain ⟨m, rfl⟩ := hxV
      by_cases hFempty : F = ∅
      · rw [hFempty, Finset.card_empty, Nat.cast_zero, zero_mul]
        rcases deg_vertF_three_or_four hmin hf hk hka hk42 m with hd3 | hd4
        · obtain ⟨_, hcurv, hcases⟩ := vertF_deg3_spec hr hf hk hka hk42 m hd3
          set s1 := sideSize r a k (m - 1)
          set s2 := sideSize r a k m
          have hs1 : 3 ≤ s1 := hf _; have hs2 : 3 ≤ s2 := hf _
          rcases hcases with ⟨h13, h26⟩ | ⟨h23, h16⟩ | ⟨h14, h24⟩
          · rw [hcurv, h13]; interval_cases s2 <;> norm_num <;> linarith
          · rw [hcurv, h23]; interval_cases s1 <;> norm_num <;> linarith
          · rw [hcurv, h14, h24]; norm_num; linarith
        · rw [(vertF_deg4_spec hr hf hk hka hk42 m hd4).2.2.2.2]; ring_nf; rfl
      · obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr hFempty
        have hi0_eq : tgt i0 = v m := (Finset.mem_filter.mp hi0).2
        have hmE : isE m := by
          rcases htgt_in_V0 i0 m hi0_eq with ⟨_, h⟩ | ⟨_, h, _⟩ <;> exact h
        have hsub : F ⊆ {m, m - 1} := by
          intro i hi
          have heq : tgt i = v m := (Finset.mem_filter.mp hi).2
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases htgt_in_V0 i m heq with ⟨rfl, _⟩ | ⟨h1, _, _⟩
          · left; rfl
          · right; linear_combination h1
        have hcard : F.card ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
        have hcardq : (F.card : ℚ) ≤ 2 := by exact_mod_cast hcard
        have hc := hE_curv m hmE
        linarith
    · rw [if_neg hxV]
      by_cases hFempty : F = ∅
      · rw [hFempty, Finset.card_empty, Nat.cast_zero, zero_mul]
        exact le_of_lt (hk x)
      · obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr hFempty
        have hi0_eq : tgt i0 = x := (Finset.mem_filter.mp hi0).2
        have hmem_cls : ∀ i ∈ F,
            (isQ i ∧ (outDart r a k i).snd = x) ∨
            (isW i ∧ (outDart r a k i).snd = x) ∨
            (isS i ∧ (outDart r a k i).snd = x) ∨
            (isT i ∧ (outDart r a k (i + 1)).snd = x) := by
          intro i hi
          have heq : tgt i = x := (Finset.mem_filter.mp hi).2
          rcases htgt_out_V0 i (heq ▸ hxV) with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
          · left; exact ⟨h, h'.symm.trans heq⟩
          · right; left; exact ⟨h, h'.symm.trans heq⟩
          · right; right; left; exact ⟨h, h'.symm.trans heq⟩
          · right; right; right; exact ⟨h, h'.symm.trans heq⟩
        rcases hmem_cls i0 hi0 with ⟨hQ0, hx0⟩ | ⟨hW0, hx0⟩ | hST0 | hST0
        · -- `i0` is Class Q: it must be the UNIQUE element of `F`!
          have hsub : F ⊆ {i0} := by
            intro i hi
            rw [Finset.mem_singleton]
            rcases hmem_cls i hi with ⟨hQi, hxi⟩ | ⟨hWi, hxi⟩ | ⟨hSi, hxi⟩ | ⟨hTi, hxi⟩
            · by_contra hne
              exact quad_u_ne hr hmin hf hk hka hk42 hne hQi.2.1 hQi.2.2 hQ0.2.1 hQ0.2.2 (hxi.trans hx0.symm)
            · exact False.elim (hno_QW i0 i hQ0 hWi (hx0.trans hxi.symm))
            · exact False.elim (hno_QS i0 i hQ0 hSi (hx0.trans hxi.symm))
            · exact False.elim (hno_QS i0 (i + 1) hQ0 (hT_to_S i hTi).1 (hx0.trans hxi.symm))
          have hcard : F.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
          have hcardq : (F.card : ℚ) ≤ 1 := by exact_mod_cast hcard
          have hc : (1 / 30 : ℚ) ≤ curvature r x := by
            rw [← hx0]; exact quad_run_curv hr hmin hf hk hka hk42 hnot_quad i0 hQ0.2.1 hQ0.2.2
          linarith
        · -- `i0` is Class W: it must be the UNIQUE element of `F`!
          have hsub : F ⊆ {i0} := by
            intro i hi
            rw [Finset.mem_singleton]
            rcases hmem_cls i hi with ⟨hQi, hxi⟩ | ⟨hWi, hxi⟩ | ⟨hSi, hxi⟩ | ⟨hTi, hxi⟩
            · exact False.elim (hno_QW i i0 hQi hW0 (hxi.trans hx0.symm))
            · by_contra hne
              exact tri_w_ne hr hmin hf hk hka hk42 hne hWi.1 hWi.2 hW0.1 hW0.2 (hxi.trans hx0.symm)
            · exact False.elim (hno_WS i0 i hW0 hSi (hx0.trans hxi.symm))
            · exact False.elim (hno_WS i0 (i + 1) hW0 (hT_to_S i hTi).1 (hx0.trans hxi.symm))
          have hcard : F.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
          have hcardq : (F.card : ℚ) ≤ 1 := by exact_mod_cast hcard
          have hc : (1 / 30 : ℚ) ≤ curvature r x := by
            rw [← hx0]; exact tri_run_curv hr hmin hf hk hka hk42 hnot_deg4 i0 hW0.1 hW0.2
          linarith
        · -- `i0` is Class S or Class T: extract a witness `j0` in Class S with `(outDart j0).snd = x`!
          have hS0 : ∃ j0 : ZMod k, isS j0 ∧ (outDart r a k j0).snd = x := ⟨i0, hST0⟩
          obtain ⟨j0, hj0S, hj0x⟩ := hS0
          have hF_ST : ∀ i ∈ F, (isS i ∧ (outDart r a k i).snd = x) ∨
              (isT i ∧ (outDart r a k (i + 1)).snd = x) := by
            intro i hi
            rcases hmem_cls i hi with ⟨hQi, hxi⟩ | ⟨hWi, hxi⟩ | hS | hT
            · exact False.elim (hno_QS i j0 hQi hj0S (hxi.trans hj0x.symm))
            · exact False.elim (hno_WS i j0 hWi hj0S (hxi.trans hj0x.symm))
            · exact Or.inl hS
            · exact Or.inr hT
          obtain ⟨d6, d3, h6fst, h3fst, h6sz, h3sz, _⟩ := hS_dart6 j0 hj0S
          have hdeg_le4 : Nat.card (G.neighborSet x) ≤ 4 :=
            no_deg5_with_six r hf hk x d6 (h6fst.trans hj0x) h6sz
          have hdeg_ge3 : 3 ≤ Nat.card (G.neighborSet x) := hmin x
          have hdeg34 : Nat.card (G.neighborSet x) = 3 ∨ Nat.card (G.neighborSet x) = 4 := by omega
          rcases hdeg34 with hdx3 | hdx4
          · -- `deg x = 3`: `curvature r x ≥ 1/6` and `|F| ≤ 6`!
            have hc : (1 / 6 : ℚ) ≤ curvature r x := by
              rw [← hj0x]
              exact six_apex_deg3_curv hr hmin hf hk hka hk42 j0 hj0S.1 hj0S.2 (by rw [hj0x]; exact hdx3)
            let FS := F.filter (fun i => isS i)
            let FT := F.filter (fun i => isT i)
            have hFS_le : FS.card ≤ 3 := by
              have hcard_x : (Finset.univ.filter (fun d : G.Dart => d.fst = x)).card = 3 := by
                rw [card_darts_fst, hdx3]
              rw [← hcard_x]
              have hinj : Set.InjOn (fun i : ZMod k => (outDart r a k i).symm) (FS : Set (ZMod k)) := by
                intro i1 _ i2 _ heq
                have := congrArg (fun d : G.Dart => d.snd) heq
                change (outDart r a k i1).fst = (outDart r a k i2).fst at this
                rw [outDart_fst hr, outDart_fst hr] at this
                exact hv_inj this
              rw [← Finset.card_image_of_injOn hinj]
              apply Finset.card_le_card
              intro d hd
              simp only [Finset.mem_image] at hd
              obtain ⟨i, hi, rfl⟩ := hd
              have hiF := (Finset.mem_filter.mp hi).1
              have hiS := (Finset.mem_filter.mp hi).2
              rcases hF_ST i hiF with ⟨_, hix⟩ | ⟨hTi, _⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hix⟩
              · exact False.elim (by have := hiS.1; have := hTi.1; omega)
            have hFT_le : FT.card ≤ 3 := by
              have hcard_x : (Finset.univ.filter (fun d : G.Dart => d.fst = x)).card = 3 := by
                rw [card_darts_fst, hdx3]
              rw [← hcard_x]
              have hinj : Set.InjOn (fun i : ZMod k => (outDart r a k (i + 1)).symm) (FT : Set (ZMod k)) := by
                intro i1 _ i2 _ heq
                have := congrArg (fun d : G.Dart => d.snd) heq
                change (outDart r a k (i1 + 1)).fst = (outDart r a k (i2 + 1)).fst at this
                rw [outDart_fst hr, outDart_fst hr] at this
                have := hv_inj this
                linear_combination this
              rw [← Finset.card_image_of_injOn hinj]
              apply Finset.card_le_card
              intro d hd
              simp only [Finset.mem_image] at hd
              obtain ⟨i, hi, rfl⟩ := hd
              have hiF := (Finset.mem_filter.mp hi).1
              have hiT := (Finset.mem_filter.mp hi).2
              rcases hF_ST i hiF with ⟨hSi, _⟩ | ⟨_, hix⟩
              · exact False.elim (by have := hSi.1; have := hiT.1; omega)
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hix⟩
            have hFsub : F ⊆ FS ∪ FT := by
              intro i hi
              rw [Finset.mem_union]
              rcases hF_ST i hi with ⟨hSi, _⟩ | ⟨hTi, _⟩
              · left; exact Finset.mem_filter.mpr ⟨hi, hSi⟩
              · right; exact Finset.mem_filter.mpr ⟨hi, hTi⟩
            have hcard6 : F.card ≤ 6 := by
              calc F.card ≤ (FS ∪ FT).card := Finset.card_le_card hFsub
                _ ≤ FS.card + FT.card := Finset.card_union_le FS FT
                _ ≤ 6 := by omega
            have hcardq : (F.card : ℚ) ≤ 6 := by exact_mod_cast hcard6
            linarith
          · -- `deg x = 4`: unique 6-gon dart `d6`, at most 3 elements (`S_+`, `T`, `S_-`), and if all 3 present then `(3,3,3,6)`!
            have hdx4' : Nat.card (G.neighborSet d6.fst) = 4 := by rw [h6fst, hj0x]; exact hdx4
            obtain ⟨hper, _, hcurv⟩ := curvature_eq_deg4 r hr d6 hdx4'
            rw [h6fst, hj0x, h6sz] at hcurv
            have ⟨_, _, hfilt⟩ := darts_fst_eq_cycle_image r hr d6
            rw [hdx4'] at hfilt
            have hd3_in : d3 ∈ Finset.univ.filter (fun e : G.Dart => e.fst = d6.fst) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ d3, h3fst.trans h6fst.symm⟩
            rw [hfilt] at hd3_in
            simp only [Finset.mem_image, Finset.mem_range] at hd3_in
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
            obtain ⟨hf1_5, hf2_5, hf3_5, hc30⟩ := deg4_six_arith (hf _) (hf _) (hf _) hhas3 hpos4
            have hc30' : (1 / 30 : ℚ) ≤ curvature r x := by norm_num at hcurv; linarith
            have hd6_uniq : ∀ e : G.Dart, e.fst = x → faceSize r e = 6 → e = d6 := by
              intro e hef hes
              have hmem : e ∈ Finset.univ.filter (fun y : G.Dart => y.fst = d6.fst) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ e, hef.trans (h6fst.trans hj0x).symm⟩
              rw [hfilt] at hmem
              simp only [Finset.mem_image, Finset.mem_range] at hmem
              obtain ⟨t, ht, rfl⟩ := hmem
              interval_cases t
              · rfl
              · exfalso; simp only [Function.iterate_one] at hes; omega
              · exfalso; simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at hes; omega
              · exfalso; simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at hes; omega
            let F1 := F.filter (fun i => isS i ∧ sideSize r a k (i - 1) = 6)
            let F2 := F.filter (fun i => isS i ∧ sideSize r a k i = 6)
            let F3 := F.filter (fun i => isT i)
            have hF1_eq : ∀ i ∈ F1, (outDart r a k i).symm = d6 ∧ faceSize r (r d6) = 3 := by
              intro i hi
              have hiF := (Finset.mem_filter.mp hi).1
              have ⟨hiS, hprev6⟩ := (Finset.mem_filter.mp hi).2
              have hix : (outDart r a k i).snd = x := by
                rcases hF_ST i hiF with ⟨_, h⟩ | ⟨hT, _⟩
                · exact h
                · exact False.elim (by have := hiS.1; have := hT.1; omega)
              obtain ⟨_, _, _, _, _, _, h6c⟩ := hS_dart6 i hiS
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
              have hiF := (Finset.mem_filter.mp hi).1
              have ⟨hiS, hcurr6⟩ := (Finset.mem_filter.mp hi).2
              have hix : (outDart r a k i).snd = x := by
                rcases hF_ST i hiF with ⟨_, h⟩ | ⟨hT, _⟩
                · exact h
                · exact False.elim (by have := hiS.1; have := hT.1; omega)
              have hs_r6 : faceSize r (r (outDart r a k i).symm) = 6 := by
                rw [faceSize_r_of_symm, SimpleGraph.Dart.symm_symm, faceSize_outDart hka i, hcurr6]
              have hr_d6 : r (outDart r a k i).symm = d6 :=
                hd6_uniq _ ((r_fst r hr _).trans hix) hs_r6
              have hd_eq : (outDart r a k i).symm = r (r (r d6)) :=
                r.injective (hr_d6.trans hper.symm)
              have hprev3 : sideSize r a k (i - 1) = 3 := by
                obtain ⟨_, _, hcases⟩ := vertF_deg3_spec hr hf hk hka hk42 i hiS.1
                rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
              refine ⟨hd_eq, ?_⟩
              rw [← hd_eq, faceSize_outDart_symm hr hmin hf hk hka hk42 i, hprev3]
            have hF3_eq : ∀ i ∈ F3, (outDart r a k i).symm = r (r d6) ∧ faceSize r (r (r d6)) = 3 := by
              intro i hi
              have hiF := (Finset.mem_filter.mp hi).1
              have hiT := (Finset.mem_filter.mp hi).2
              have hix1 : (outDart r a k (i + 1)).snd = x := by
                rcases hF_ST i hiF with ⟨hS, _⟩ | ⟨_, h⟩
                · exact False.elim (by have := hS.1; have := hiT.1; omega)
                · exact h
              obtain ⟨_, hsnd_eq, hr_eq, hsz1, _, hsz3⟩ := hT_to_S i hiT
              have hr_d6 : r (outDart r a k (i + 1)).symm = d6 :=
                hd6_uniq _ ((r_fst r hr _).trans hix1) hsz3
              have hd1 : (outDart r a k (i + 1)).symm = r (r (r d6)) :=
                r.injective (hr_d6.trans hper.symm)
              have hd0 : (outDart r a k i).symm = r (r d6) :=
                r.injective (hr_eq.trans hd1)
              exact ⟨hd0, by rw [← hd0, hsz1]⟩
            have hF1_le1 : F1.card ≤ 1 := by
              rw [Finset.card_le_one]
              intro i1 hi1 i2 hi2
              have h1 := (hF1_eq i1 hi1).1.trans (hF1_eq i2 hi2).1.symm
              have := congrArg (fun d : G.Dart => d.snd) h1
              change (outDart r a k i1).fst = (outDart r a k i2).fst at this
              rw [outDart_fst hr, outDart_fst hr] at this
              exact hv_inj this
            have hF2_le1 : F2.card ≤ 1 := by
              rw [Finset.card_le_one]
              intro i1 hi1 i2 hi2
              have h1 := (hF2_eq i1 hi1).1.trans (hF2_eq i2 hi2).1.symm
              have := congrArg (fun d : G.Dart => d.snd) h1
              change (outDart r a k i1).fst = (outDart r a k i2).fst at this
              rw [outDart_fst hr, outDart_fst hr] at this
              exact hv_inj this
            have hF3_le1 : F3.card ≤ 1 := by
              rw [Finset.card_le_one]
              intro i1 hi1 i2 hi2
              have h1 := (hF3_eq i1 hi1).1.trans (hF3_eq i2 hi2).1.symm
              have := congrArg (fun d : G.Dart => d.snd) h1
              change (outDart r a k i1).fst = (outDart r a k i2).fst at this
              rw [outDart_fst hr, outDart_fst hr] at this
              exact hv_inj this
            have hFsub : F ⊆ F1 ∪ F2 ∪ F3 := by
              intro i hi
              simp only [Finset.mem_union]
              rcases hF_ST i hi with ⟨hSi, _⟩ | ⟨hTi, _⟩
              · rcases hSi.2 with hprev | hcurr
                · left; left; exact Finset.mem_filter.mpr ⟨hi, hSi, hprev⟩
                · left; right; exact Finset.mem_filter.mpr ⟨hi, hSi, hcurr⟩
              · right; exact Finset.mem_filter.mpr ⟨hi, hTi⟩
            have hcard3 : F.card ≤ 3 := by
              calc F.card ≤ (F1 ∪ F2 ∪ F3).card := Finset.card_le_card hFsub
                _ ≤ (F1 ∪ F2).card + F3.card := Finset.card_union_le _ _
                _ ≤ F1.card + F2.card + F3.card := by have := Finset.card_union_le F1 F2; omega
                _ ≤ 3 := by omega
            by_cases hle2 : F.card ≤ 2
            · have hcardq : (F.card : ℚ) ≤ 2 := by exact_mod_cast hle2
              linarith
            · have heq3 : F.card = 3 := by omega
              have h1pos : 0 < F1.card := by
                have h1 := Finset.card_le_card hFsub
                have h2 := Finset.card_union_le (F1 ∪ F2) F3
                have h3 := Finset.card_union_le F1 F2
                omega
              have h2pos : 0 < F2.card := by
                have h1 := Finset.card_le_card hFsub
                have h2 := Finset.card_union_le (F1 ∪ F2) F3
                have h3 := Finset.card_union_le F1 F2
                omega
              have h3pos : 0 < F3.card := by
                have h1 := Finset.card_le_card hFsub
                have h2 := Finset.card_union_le (F1 ∪ F2) F3
                have h3 := Finset.card_union_le F1 F2
                omega
              obtain ⟨i1, hi1⟩ := Finset.card_pos.mp h1pos
              obtain ⟨i2, hi2⟩ := Finset.card_pos.mp h2pos
              obtain ⟨i3, hi3⟩ := Finset.card_pos.mp h3pos
              rw [(hF1_eq i1 hi1).2, (hF3_eq i3 hi3).2, (hF2_eq i2 hi2).2] at hcurv
              rw [heq3, hcurv]
              norm_num
        · -- `i0` is Class T: reduce to Class S via `j0 = i0 + 1`!
          obtain ⟨j0, hj0S, hj0x⟩ : ∃ j0 : ZMod k, isS j0 ∧ (outDart r a k j0).snd = x :=
            ⟨i0 + 1, (hT_to_S i0 hST0.1).1, hST0.2⟩
          have hF_ST : ∀ i ∈ F, (isS i ∧ (outDart r a k i).snd = x) ∨
              (isT i ∧ (outDart r a k (i + 1)).snd = x) := by
            intro i hi
            rcases hmem_cls i hi with ⟨hQi, hxi⟩ | ⟨hWi, hxi⟩ | hS | hT
            · exact False.elim (hno_QS i j0 hQi hj0S (hxi.trans hj0x.symm))
            · exact False.elim (hno_WS i j0 hWi hj0S (hxi.trans hj0x.symm))
            · exact Or.inl hS
            · exact Or.inr hT
          obtain ⟨d6, d3, h6fst, h3fst, h6sz, h3sz, _⟩ := hS_dart6 j0 hj0S
          have hdeg_le4 : Nat.card (G.neighborSet x) ≤ 4 :=
            no_deg5_with_six r hf hk x d6 (h6fst.trans hj0x) h6sz
          have hdeg_ge3 : 3 ≤ Nat.card (G.neighborSet x) := hmin x
          have hdeg34 : Nat.card (G.neighborSet x) = 3 ∨ Nat.card (G.neighborSet x) = 4 := by omega
          rcases hdeg34 with hdx3 | hdx4
          · have hc : (1 / 6 : ℚ) ≤ curvature r x := by
              rw [← hj0x]
              exact six_apex_deg3_curv hr hmin hf hk hka hk42 j0 hj0S.1 hj0S.2 (by rw [hj0x]; exact hdx3)
            let FS := F.filter (fun i => isS i)
            let FT := F.filter (fun i => isT i)
            have hFS_le : FS.card ≤ 3 := by
              have hcard_x : (Finset.univ.filter (fun d : G.Dart => d.fst = x)).card = 3 := by
                rw [card_darts_fst, hdx3]
              rw [← hcard_x]
              have hinj : Set.InjOn (fun i : ZMod k => (outDart r a k i).symm) (FS : Set (ZMod k)) := by
                intro i1 _ i2 _ heq
                have := congrArg (fun d : G.Dart => d.snd) heq
                change (outDart r a k i1).fst = (outDart r a k i2).fst at this
                rw [outDart_fst hr, outDart_fst hr] at this
                exact hv_inj this
              rw [← Finset.card_image_of_injOn hinj]
              apply Finset.card_le_card
              intro d hd
              simp only [Finset.mem_image] at hd
              obtain ⟨i, hi, rfl⟩ := hd
              have hiF := (Finset.mem_filter.mp hi).1
              have hiS := (Finset.mem_filter.mp hi).2
              rcases hF_ST i hiF with ⟨_, hix⟩ | ⟨hTi, _⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hix⟩
              · exact False.elim (by have := hiS.1; have := hTi.1; omega)
            have hFT_le : FT.card ≤ 3 := by
              have hcard_x : (Finset.univ.filter (fun d : G.Dart => d.fst = x)).card = 3 := by
                rw [card_darts_fst, hdx3]
              rw [← hcard_x]
              have hinj : Set.InjOn (fun i : ZMod k => (outDart r a k (i + 1)).symm) (FT : Set (ZMod k)) := by
                intro i1 _ i2 _ heq
                have := congrArg (fun d : G.Dart => d.snd) heq
                change (outDart r a k (i1 + 1)).fst = (outDart r a k (i2 + 1)).fst at this
                rw [outDart_fst hr, outDart_fst hr] at this
                have := hv_inj this
                linear_combination this
              rw [← Finset.card_image_of_injOn hinj]
              apply Finset.card_le_card
              intro d hd
              simp only [Finset.mem_image] at hd
              obtain ⟨i, hi, rfl⟩ := hd
              have hiF := (Finset.mem_filter.mp hi).1
              have hiT := (Finset.mem_filter.mp hi).2
              rcases hF_ST i hiF with ⟨hSi, _⟩ | ⟨_, hix⟩
              · exact False.elim (by have := hSi.1; have := hiT.1; omega)
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hix⟩
            have hFsub : F ⊆ FS ∪ FT := by
              intro i hi
              rw [Finset.mem_union]
              rcases hF_ST i hi with ⟨hSi, _⟩ | ⟨hTi, _⟩
              · left; exact Finset.mem_filter.mpr ⟨hi, hSi⟩
              · right; exact Finset.mem_filter.mpr ⟨hi, hTi⟩
            have hcard6 : F.card ≤ 6 := by
              calc F.card ≤ (FS ∪ FT).card := Finset.card_le_card hFsub
                _ ≤ FS.card + FT.card := Finset.card_union_le FS FT
                _ ≤ 6 := by omega
            have hcardq : (F.card : ℚ) ≤ 6 := by exact_mod_cast hcard6
            linarith
          · have hdx4' : Nat.card (G.neighborSet d6.fst) = 4 := by rw [h6fst, hj0x]; exact hdx4
            obtain ⟨hper, _, hcurv⟩ := curvature_eq_deg4 r hr d6 hdx4'
            rw [h6fst, hj0x, h6sz] at hcurv
            have ⟨_, _, hfilt⟩ := darts_fst_eq_cycle_image r hr d6
            rw [hdx4'] at hfilt
            have hd3_in : d3 ∈ Finset.univ.filter (fun e : G.Dart => e.fst = d6.fst) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ d3, h3fst.trans h6fst.symm⟩
            rw [hfilt] at hd3_in
            simp only [Finset.mem_image, Finset.mem_range] at hd3_in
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
            obtain ⟨hf1_5, hf2_5, hf3_5, hc30⟩ := deg4_six_arith (hf _) (hf _) (hf _) hhas3 hpos4
            have hc30' : (1 / 30 : ℚ) ≤ curvature r x := by norm_num at hcurv; linarith
            have hd6_uniq : ∀ e : G.Dart, e.fst = x → faceSize r e = 6 → e = d6 := by
              intro e hef hes
              have hmem : e ∈ Finset.univ.filter (fun y : G.Dart => y.fst = d6.fst) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ e, hef.trans (h6fst.trans hj0x).symm⟩
              rw [hfilt] at hmem
              simp only [Finset.mem_image, Finset.mem_range] at hmem
              obtain ⟨t, ht, rfl⟩ := hmem
              interval_cases t
              · rfl
              · exfalso; simp only [Function.iterate_one] at hes; omega
              · exfalso; simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at hes; omega
              · exfalso; simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at hes; omega
            let F1 := F.filter (fun i => isS i ∧ sideSize r a k (i - 1) = 6)
            let F2 := F.filter (fun i => isS i ∧ sideSize r a k i = 6)
            let F3 := F.filter (fun i => isT i)
            have hF1_eq : ∀ i ∈ F1, (outDart r a k i).symm = d6 ∧ faceSize r (r d6) = 3 := by
              intro i hi
              have hiF := (Finset.mem_filter.mp hi).1
              have ⟨hiS, hprev6⟩ := (Finset.mem_filter.mp hi).2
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
              have hiF := (Finset.mem_filter.mp hi).1
              have ⟨hiS, hcurr6⟩ := (Finset.mem_filter.mp hi).2
              have hix : (outDart r a k i).snd = x := by
                rcases hF_ST i hiF with ⟨_, h⟩ | ⟨hT, _⟩
                · exact h
                · exact False.elim (by have := hiS.1; have := hT.1; omega)
              have hs_r6 : faceSize r (r (outDart r a k i).symm) = 6 := by
                rw [faceSize_r_of_symm, SimpleGraph.Dart.symm_symm, faceSize_outDart hka i, hcurr6]
              have hr_d6 : r (outDart r a k i).symm = d6 :=
                hd6_uniq _ ((r_fst r hr _).trans hix) hs_r6
              have hd_eq : (outDart r a k i).symm = r (r (r d6)) :=
                r.injective (hr_d6.trans hper.symm)
              have hprev3 : sideSize r a k (i - 1) = 3 := by
                obtain ⟨_, _, hcases⟩ := vertF_deg3_spec hr hf hk hka hk42 i hiS.1
                rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
              refine ⟨hd_eq, ?_⟩
              rw [← hd_eq, faceSize_outDart_symm hr hmin hf hk hka hk42 i, hprev3]
            have hF3_eq : ∀ i ∈ F3, (outDart r a k i).symm = r (r d6) ∧ faceSize r (r (r d6)) = 3 := by
              intro i hi
              have hiF := (Finset.mem_filter.mp hi).1
              have hiT := (Finset.mem_filter.mp hi).2
              have hix1 : (outDart r a k (i + 1)).snd = x := by
                rcases hF_ST i hiF with ⟨hS, _⟩ | ⟨_, h⟩
                · exact False.elim (by have := hS.1; have := hiT.1; omega)
                · exact h
              obtain ⟨_, hsnd_eq, hr_eq, hsz1, _, hsz3⟩ := hT_to_S i hiT
              have hr_d6 : r (outDart r a k (i + 1)).symm = d6 :=
                hd6_uniq _ ((r_fst r hr _).trans hix1) hsz3
              have hd1 : (outDart r a k (i + 1)).symm = r (r (r d6)) :=
                r.injective (hr_d6.trans hper.symm)
              have hd0 : (outDart r a k i).symm = r (r d6) :=
                r.injective (hr_eq.trans hd1)
              exact ⟨hd0, by rw [← hd0, hsz1]⟩
            have hF1_le1 : F1.card ≤ 1 := by
              rw [Finset.card_le_one]
              intro i1 hi1 i2 hi2
              have h1 := (hF1_eq i1 hi1).1.trans (hF1_eq i2 hi2).1.symm
              have := congrArg (fun d : G.Dart => d.snd) h1
              change (outDart r a k i1).fst = (outDart r a k i2).fst at this
              rw [outDart_fst hr, outDart_fst hr] at this
              exact hv_inj this
            have hF2_le1 : F2.card ≤ 1 := by
              rw [Finset.card_le_one]
              intro i1 hi1 i2 hi2
              have h1 := (hF2_eq i1 hi1).1.trans (hF2_eq i2 hi2).1.symm
              have := congrArg (fun d : G.Dart => d.snd) h1
              change (outDart r a k i1).fst = (outDart r a k i2).fst at this
              rw [outDart_fst hr, outDart_fst hr] at this
              exact hv_inj this
            have hF3_le1 : F3.card ≤ 1 := by
              rw [Finset.card_le_one]
              intro i1 hi1 i2 hi2
              have h1 := (hF3_eq i1 hi1).1.trans (hF3_eq i2 hi2).1.symm
              have := congrArg (fun d : G.Dart => d.snd) h1
              change (outDart r a k i1).fst = (outDart r a k i2).fst at this
              rw [outDart_fst hr, outDart_fst hr] at this
              exact hv_inj this
            have hFsub : F ⊆ F1 ∪ F2 ∪ F3 := by
              intro i hi
              simp only [Finset.mem_union]
              rcases hF_ST i hi with ⟨hSi, _⟩ | ⟨hTi, _⟩
              · rcases hSi.2 with hprev | hcurr
                · left; left; exact Finset.mem_filter.mpr ⟨hi, hSi, hprev⟩
                · left; right; exact Finset.mem_filter.mpr ⟨hi, hSi, hcurr⟩
              · right; exact Finset.mem_filter.mpr ⟨hi, hTi⟩
            have hcard3 : F.card ≤ 3 := by
              calc F.card ≤ (F1 ∪ F2 ∪ F3).card := Finset.card_le_card hFsub
                _ ≤ (F1 ∪ F2).card + F3.card := Finset.card_union_le _ _
                _ ≤ F1.card + F2.card + F3.card := by have := Finset.card_union_le F1 F2; omega
                _ ≤ 3 := by omega
            by_cases hle2 : F.card ≤ 2
            · have hcardq : (F.card : ℚ) ≤ 2 := by exact_mod_cast hle2
              linarith
            · have heq3 : F.card = 3 := by omega
              have h1pos : 0 < F1.card := by
                have h1 := Finset.card_le_card hFsub
                have h2 := Finset.card_union_le (F1 ∪ F2) F3
                have h3 := Finset.card_union_le F1 F2
                omega
              have h2pos : 0 < F2.card := by
                have h1 := Finset.card_le_card hFsub
                have h2 := Finset.card_union_le (F1 ∪ F2) F3
                have h3 := Finset.card_union_le F1 F2
                omega
              have h3pos : 0 < F3.card := by
                have h1 := Finset.card_le_card hFsub
                have h2 := Finset.card_union_le (F1 ∪ F2) F3
                have h3 := Finset.card_union_le F1 F2
                omega
              obtain ⟨i1, hi1⟩ := Finset.card_pos.mp h1pos
              obtain ⟨i2, hi2⟩ := Finset.card_pos.mp h2pos
              obtain ⟨i3, hi3⟩ := Finset.card_pos.mp h3pos
              rw [(hF1_eq i1 hi1).2, (hF3_eq i3 hi3).2, (hF2_eq i2 hi2).2] at hcurv
              rw [heq3, hcurv]
              norm_num
  -- Sum `hcharge` over all `x : Fin n`
  have hsum_lhs : ∑ x : Fin n,
      ((Finset.univ.filter (fun i : ZMod k => tgt i = x)).card : ℚ) * (1 / 60) = (k : ℚ) / 60 := by
    rw [← Finset.sum_mul]
    have hcard_sum : ∑ x : Fin n, (Finset.univ.filter (fun i : ZMod k => tgt i = x)).card = k := by
      have h1 := Finset.card_eq_sum_card_fiberwise (f := tgt) (s := (Finset.univ : Finset (ZMod k)))
        (t := (Finset.univ : Finset (Fin n))) (fun i _ => Finset.mem_univ _)
      rw [Finset.card_univ, ZMod.card] at h1
      exact h1.symm
    have hq : (∑ x : Fin n, ((Finset.univ.filter (fun i : ZMod k => tgt i = x)).card : ℚ)) = (k : ℚ) := by
      exact_mod_cast hcard_sum
    rw [hq]; ring
  have hsum_rhs : ∑ x : Fin n,
      (if x ∈ Set.range v then curvature r x - (k : ℚ)⁻¹ else curvature r x) = 1 := by
    have hsplit : ∀ x : Fin n,
        (if x ∈ Set.range v then curvature r x - (k : ℚ)⁻¹ else curvature r x) =
        curvature r x - (if x ∈ Set.range v then (k : ℚ)⁻¹ else 0) := by
      intro x; split_ifs <;> ring
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, gaussBonnet G r he]
    have hV0_eq : Finset.univ.filter (fun x : Fin n => x ∈ Set.range v) = Finset.univ.image v := by
      ext x; simp
    have hind_sum : ∑ x : Fin n, (if x ∈ Set.range v then (k : ℚ)⁻¹ else 0) = 1 := by
      rw [← Finset.sum_filter, hV0_eq, Finset.sum_const,
        Finset.card_image_of_injective _ hv_inj, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      have hkpos : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      field_simp [hkpos]
    rw [hind_sum]; norm_num
  have hle := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset (Fin n))) => hcharge x)
  rw [hsum_lhs, hsum_rhs] at hle
  have hkq : (61 : ℚ) ≤ k := by exact_mod_cast hk61
  linarith

private lemma faceSize_le_sixty {n : ℕ} (G : SimpleGraph (Fin n)) (hp : IsPCC G)
    (r : Equiv.Perm G.Dart) (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (a : G.Dart) : faceSize r a ≤ 60 := by
  by_contra hgt
  set k := faceSize r a with hka
  have hk61 : 61 ≤ k := by omega
  by_cases hq : ∀ i : ZMod k, sideSize r a k i = 4
  · exact no_all_quads hp hr he hf hk hka.symm hk61 hq
  · by_cases hd4 : ∀ i : ZMod k, Nat.card (G.neighborSet (vertF r a k i)) = 4
    · exact no_all_deg4 hp hr he hf hk hka.symm hk61 hd4
    · exact mixed_belt_contradiction hp hr he hf hk hka.symm hk61 hq hd4

end MixedBelt

end OMA.P_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R1_H2

theorem OMA.solution :
    OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R1.H2 := by
  intro n G hp _ r hr he hf hk ⟨a, ha⟩
  have hle := OMA.P_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R1_H2.faceSize_le_sixty
    G hp r hr he hf hk a
  omega
