import OMAReductions.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R1
import Mathlib

/-!
# Proof of `opg-what-is-the-largest-graph-of-positive-curvature.R2.H3.R1.H1`

We prove that any finite positively curved spherical map `(G, r)` with `IsPCC G` and `210 ≤ n`
must contain either a `[3, 3, 4, 11]` vertex, a face of size at least `106`, or a `40`-gon /
`41`-gon with at least `26` vertices of type `[3, 7, k]`.

Assuming none of these three structures exists:
1. Every vertex has sorted face-size vector `L` of length `3`, `4`, or `5` with entries in
   `[3, 105]` and `L ≠ [3, 3, 4, 11]`. The only vertex types with curvature strictly below
   `1 / 105` are `25` degree-`3` types whose largest face lies in
   `{9, 11, 12, 13, 14, 16, 17, 18, 19, 20..23, 31..41}`.
2. We define an explicit non-negative dart-weighted discharging scheme `(dartW, triW)` sending
   surplus/deficit `κ(v) - 1 / 105` from each vertex to incident faces and (across incident
   triangles) to opposite faces, with total weight `≤ 1` at every vertex and `= 1` at every
   deficit vertex.
3. Every face of size `m ∈ {5, 9, 11, 12, 13, 14, 16, 17, 19, 20..23, 31..41}` carrying at
   least one deficit vertex has strictly positive total charge: proved via 3-class telescoping
   potentials for `m ∈ {12, 14, 16..17, 20..23, 31..39}`, odd-cycle parity breaks for
   `m ∈ {5, 9, 11, 13, 19}`, and direct counting (`≤ 25` deficit vertices) for `m ∈ {40, 41}`.
4. By Gauss-Bonnet (`∑ (κ(v) - 1 / 105) = 2 - n / 105 ≤ 0`), no deficit vertex can exist,
   so every vertex has `κ(v) = 1 / 105`, forcing every face vector into
   `{[3, 6, 105], [3, 7, 30], [4, 4, 105], [5, 6, 7], [3, 3, 3, 105], [3, 3, 5, 7]}`.
5. Local triangle analysis rules out `[3, 7, 30]` and `[3, 6, 105]`, prism/antiprism exclusion
   (`no_all_quads`, `no_all_deg4`) rules out `[4, 4, 105]` and `[3, 3, 3, 105]`, and in the
   remaining `{[5, 6, 7], [3, 3, 5, 7]}` case every `5`-gon has `1` `(5, 6)`-edge, every
   `7`-gon has `2` `(7, 6)`-edges, and every `6`-gon alternates `5, 7`, giving
   `5 * E56 = n`, `7 * E76 = 2 * n`, and `E56 = E76`, hence `7 * n = 10 * n`, contradiction.
-/

namespace OMA.P_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R1_H1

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

section FaceVector

variable {n : ℕ} {G : SimpleGraph (Fin n)}

private noncomputable def fvec [DecidableRel G.Adj] (r : Equiv.Perm G.Dart) (v : Fin n) : List ℕ :=
  ((Finset.univ.filter fun e : G.Dart => e.fst = v).val.map (faceSize r)).sort (· ≤ ·)

private def listCurv (L : List ℕ) : ℚ :=
  1 - (L.length : ℚ) / 2 + (L.map (fun x : ℕ => (x : ℚ)⁻¹)).sum

private lemma fvec_coe [DecidableRel G.Adj] (r : Equiv.Perm G.Dart) (v : Fin n) :
    (fvec r v : Multiset ℕ) = (Finset.univ.filter fun e : G.Dart => e.fst = v).val.map (faceSize r) :=
  Multiset.sort_eq _ (· ≤ ·)

private lemma fvec_sorted [DecidableRel G.Adj] (r : Equiv.Perm G.Dart) (v : Fin n) :
    (fvec r v).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort _ (· ≤ ·)

private lemma fvec_length [DecidableRel G.Adj] (r : Equiv.Perm G.Dart) (v : Fin n) :
    (fvec r v).length = Nat.card (G.neighborSet v) := by
  have h1 : (fvec r v).length = ((fvec r v : Multiset ℕ)).card := (Multiset.coe_card _).symm
  rw [h1, fvec_coe, Multiset.card_map]
  exact card_darts_fst v

private lemma fvec_mem_iff [DecidableRel G.Adj] (r : Equiv.Perm G.Dart) (v : Fin n) (m : ℕ) :
    m ∈ fvec r v ↔ ∃ d : G.Dart, d.fst = v ∧ faceSize r d = m := by
  rw [← Multiset.mem_coe, fvec_coe, Multiset.mem_map]
  constructor
  · rintro ⟨d, hd, hdm⟩
    exact ⟨d, (Finset.mem_filter.mp hd).2, hdm⟩
  · rintro ⟨d, hdv, hdm⟩
    exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hdv⟩, hdm⟩

private lemma fvec_count_eq [DecidableRel G.Adj] (r : Equiv.Perm G.Dart) (v : Fin n) (m : ℕ) :
    (fvec r v).count m = (Finset.univ.filter fun d : G.Dart => d.fst = v ∧ faceSize r d = m).card := by
  rw [← Multiset.coe_count, fvec_coe, Multiset.count_map]
  have h : (Finset.univ.filter fun d : G.Dart => d.fst = v ∧ faceSize r d = m) =
      (Finset.univ.filter fun e : G.Dart => e.fst = v).filter (fun a => m = faceSize r a) := by
    ext d; simp [eq_comm]
  rw [h]; rfl

private lemma fvec_sum_map [DecidableRel G.Adj] {α : Type*} [AddCommMonoid α]
    (r : Equiv.Perm G.Dart) (v : Fin n) (g : ℕ → α) :
    ((fvec r v).map g).sum = ∑ d ∈ Finset.univ.filter (fun e : G.Dart => e.fst = v), g (faceSize r d) := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, fvec_coe, Multiset.map_map]
  rfl

private lemma curvature_eq_listCurv [DecidableRel G.Adj] (r : Equiv.Perm G.Dart) (v : Fin n) :
    curvature r v = listCurv (fvec r v) := by
  unfold curvature listCurv
  rw [fvec_length, fvec_sum_map]
  congr 1; apply Finset.sum_congr; · ext d; simp
  · intro _ _; rfl

private lemma fvec_perm_of_cycle [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
    (fvec r d.fst).Perm ((List.range (Nat.card (G.neighborSet d.fst))).map (fun i => faceSize r (r^[i] d))) := by
  rw [← Multiset.coe_eq_coe, fvec_coe]
  obtain ⟨_, hinj, hfilt⟩ := darts_fst_eq_cycle_image r hr d
  have hnd : ((List.range (Nat.card (G.neighborSet d.fst))).map (fun i => r^[i] d)).Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj heq
    exact hinj i j (List.mem_range.mp hi) (List.mem_range.mp hj) heq
  have hval : (Finset.univ.filter fun e : G.Dart => e.fst = d.fst).val =
      ↑((List.range (Nat.card (G.neighborSet d.fst))).map (fun i => r^[i] d)) := by
    rw [hfilt]
    have hnd_s : (Finset.image (fun i => r^[i] d) (Finset.range (Nat.card (G.neighborSet d.fst)))).val.Nodup :=
      Finset.nodup _
    rw [Multiset.ext]
    intro x
    have hiff : x ∈ (Finset.image (fun i => r^[i] d) (Finset.range (Nat.card (G.neighborSet d.fst)))).val ↔
        x ∈ (↑((List.range (Nat.card (G.neighborSet d.fst))).map (fun i => r^[i] d)) : Multiset G.Dart) := by
      simp [eq_comm]
    by_cases hx : x ∈ (Finset.image (fun i => r^[i] d) (Finset.range (Nat.card (G.neighborSet d.fst)))).val
    · rw [Multiset.count_eq_one_of_mem hnd_s hx,
          Multiset.count_eq_one_of_mem (Multiset.coe_nodup.mpr hnd) (hiff.mp hx)]
    · rw [Multiset.count_eq_zero_of_notMem hx,
          Multiset.count_eq_zero_of_notMem (fun h => hx (hiff.mpr h))]
  rw [hval, Multiset.map_coe, List.map_map]
  rfl

private lemma fvec_perm_deg3 [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart)
    (hd : Nat.card (G.neighborSet d.fst) = 3) :
    (fvec r d.fst).Perm [faceSize r d, faceSize r (r d), faceSize r (r.symm d)] := by
  have hp := fvec_perm_of_cycle r hr d
  rw [hd] at hp
  have hper : r (r (r d)) = d := (curvature_eq_deg3 r hr d hd).1
  have hr2 : r (r d) = r.symm d := (Equiv.eq_symm_apply r).mpr hper
  simpa [List.range_succ, Function.iterate_succ, Function.iterate_zero, hr2] using hp

private lemma fvec_perm_deg4 [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart)
    (hd : Nat.card (G.neighborSet d.fst) = 4) :
    (fvec r d.fst).Perm [faceSize r d, faceSize r (r d), faceSize r (r (r d)), faceSize r (r.symm d)] := by
  have hp := fvec_perm_of_cycle r hr d
  rw [hd] at hp
  have hper : r (r (r (r d))) = d := (curvature_eq_deg4 r hr d hd).1
  have hr3 : r (r (r d)) = r.symm d := (Equiv.eq_symm_apply r).mpr hper
  simpa [List.range_succ, Function.iterate_succ, Function.iterate_zero, hr3] using hp

private lemma fvec_perm_deg5 [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart)
    (hd : Nat.card (G.neighborSet d.fst) = 5) :
    (fvec r d.fst).Perm
      [faceSize r d, faceSize r (r d), faceSize r (r (r d)), faceSize r (r (r (r d))), faceSize r (r.symm d)] := by
  have hp := fvec_perm_of_cycle r hr d
  rw [hd] at hp
  have hper : r (r (r (r (r d)))) = d := (curvature_eq_deg5 r hr d hd).1
  have hr4 : r (r (r (r d))) = r.symm d := (Equiv.eq_symm_apply r).mpr hper
  simpa [List.range_succ, Function.iterate_succ, Function.iterate_zero, hr4] using hp

private lemma list_eq_of_sorted_perm {L1 L2 : List ℕ}
    (h1 : L1.Pairwise (· ≤ ·)) (h2 : L2.Pairwise (· ≤ ·)) (hp : L1.Perm L2) : L1 = L2 :=
  hp.eq_of_pairwise (fun _ _ _ _ hle hge => le_antisymm hle hge) h1 h2

private lemma listCurv_perm {L1 L2 : List ℕ} (hp : L1.Perm L2) : listCurv L1 = listCurv L2 := by
  unfold listCurv
  rw [hp.length_eq, (hp.map _).sum_eq]

private lemma faceSize_r_symm_eq_prev_symm (r : Equiv.Perm G.Dart) (d : G.Dart) :
    r.symm d = ((faceSuccessor r).symm d).symm := by
  rw [faceSuccessor_symm_apply, SimpleGraph.Dart.symm_symm]

private lemma apex_dart_spec (r : Equiv.Perm G.Dart) (e : G.Dart) (h3 : faceSize r e.symm = 3) :
    let p := faceSuccessor r
    let d := p (p e.symm)
    faceSize r d = 3 ∧
    (p d).symm = e ∧
    r.symm d = (r e).symm ∧
    faceSize r (r.symm d) = faceSize r (r (r e)) ∧
    faceSize r (r d) = faceSize r (r.symm (r.symm (p e))) := by
  intro p d
  have hfd : faceSize r d = 3 := by
    rw [faceSize_faceSuccessor, faceSize_faceSuccessor, h3]
  have hpd : p d = e.symm := by
    have hper := (face_period_three r h3).1
    simpa [p, d, Function.iterate_succ, Function.iterate_zero] using hper
  have hpds : (p d).symm = e := by rw [hpd, SimpleGraph.Dart.symm_symm]
  have hpe_symm : p e.symm = r e := by rw [faceSuccessor_apply, SimpleGraph.Dart.symm_symm]
  have hrd : d = r (r e).symm := by
    change p (p e.symm) = r (r e).symm
    rw [hpe_symm, faceSuccessor_apply]
  have hrsd : r.symm d = (r e).symm := by rw [hrd, Equiv.symm_apply_apply]
  have hfs1 : faceSize r (r.symm d) = faceSize r (r (r e)) := by
    rw [hrsd, ← faceSize_faceSuccessor, faceSuccessor_apply, SimpleGraph.Dart.symm_symm]
  have hpe_eq : p e = r (r d.symm) := by
    rw [faceSuccessor_apply, ← hpd, faceSuccessor_apply]
  have hds : d.symm = r.symm (r.symm (p e)) := by
    rw [hpe_eq, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hfs2 : faceSize r (r d) = faceSize r (r.symm (r.symm (p e))) := by
    rw [← hds]
    have h1 := faceSize_faceSuccessor r d.symm
    rw [faceSuccessor_apply, SimpleGraph.Dart.symm_symm] at h1
    exact h1
  exact ⟨hfd, hpds, hrsd, hfs1, hfs2⟩

end FaceVector

section WeightTheory

private def inL (x : ℕ) : Bool :=
  x == 9 || x == 11 || x == 12 || x == 13 || x == 14 || x == 16 || x == 17 ||
  x == 19 || (20 ≤ x && x ≤ 23) || (31 ≤ x && x ≤ 41)

private def maxInL (L : List ℕ) : ℕ :=
  (L.filter inL).foldr max 0

private lemma mem_maxInL_of_nonempty {L : List ℕ} (h : ∃ x ∈ L, inL x = true) :
    maxInL L ∈ L ∧ inL (maxInL L) = true ∧ ∀ x ∈ L, inL x = true → x ≤ maxInL L := by
  have haux : ∀ (M : List ℕ), M ≠ [] →
      M.foldr max 0 ∈ M ∧ ∀ y ∈ M, y ≤ M.foldr max 0 := by
    intro M
    induction M with
    | nil => intro h; exact False.elim (h rfl)
    | cons a t ih =>
      intro _
      cases t with
      | nil => simp
      | cons b t' =>
        obtain ⟨hm, hle⟩ := ih (List.cons_ne_nil b t')
        rw [List.foldr_cons]
        constructor
        · rcases max_choice a ((b :: t').foldr max 0) with hmax | hmax
          · rw [hmax]; exact List.mem_cons_self
          · rw [hmax]; exact List.mem_cons_of_mem a hm
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact le_max_left _ _
          · exact (hle y hy').trans (le_max_right _ _)
  obtain ⟨x, hxL, hxin⟩ := h
  have hne : L.filter inL ≠ [] := by
    intro he
    have : x ∈ L.filter inL := List.mem_filter.mpr ⟨hxL, hxin⟩
    rw [he] at this; exact List.not_mem_nil this
  obtain ⟨hm, hle⟩ := haux (L.filter inL) hne
  have hm' := List.mem_filter.mp hm
  exact ⟨hm'.1, hm'.2, fun y hyL hyin => hle y (List.mem_filter.mpr ⟨hyL, hyin⟩)⟩

private def is35L (L : List ℕ) : Bool :=
  match L with
  | [3, 5, m] => inL m
  | _ => false

private def dartW (L : List ℕ) (f : ℕ) : ℚ :=
  if L = [4, 5, 17] ∨ L = [4, 5, 18] then if f = 5 then 1 else 0
  else if L = [4, 5, 19] then if f = 5 then 3 / 4 else if f = 19 then 1 / 4 else 0
  else if is35L L = true then
    if f = 5 ∨ (inL f = true ∧ f ∈ L) then 1 / 2 else 0
  else if L = [3, 7, 7] ∨ L = [3, 8, 8] ∨ L = [3, 9, 9] ∨ L = [3, 10, 10] ∨
          L = [3, 11, 11] ∨ L = [3, 10, 11] then 0
  else if L = [3, 3, 11] ∨ L = [3, 3, 3, 11] then if f = 11 then 1 / 2 else 0
  else if L.any inL = true then
    let mx := maxInL L
    if f = mx then 1 / (L.count mx : ℚ) else 0
  else if 5 ∈ L then
    if f = 5 then 1 / (L.count 5 : ℚ) else 0
  else 0

private def triW (L : List ℕ) (f : ℕ) : ℚ :=
  if L = [3, 7, 7] ∨ L = [3, 8, 8] ∨ L = [3, 9, 9] ∨ L = [3, 10, 10] ∨
     L = [3, 11, 11] ∨ L = [3, 10, 11] then if f = 3 then 1 else 0
  else if L = [3, 3, 11] ∨ L = [3, 3, 3, 11] then if f = 3 then 1 / 6 else 0
  else 0

private lemma dartW_nonneg (L : List ℕ) (f : ℕ) : 0 ≤ dartW L f := by
  unfold dartW
  split_ifs <;> positivity

private lemma triW_nonneg (L : List ℕ) (f : ℕ) : 0 ≤ triW L f := by
  unfold triW
  split_ifs <;> positivity

private lemma list_sum_ite_eq (L : List ℕ) (a : ℕ) (c : ℚ) :
    (L.map (fun x => if x = a then c else (0 : ℚ))).sum = (L.count a : ℚ) * c := by
  induction L with
  | nil => simp
  | cons b t ih =>
    simp only [List.map_cons, List.sum_cons, List.count_cons, ih]
    by_cases h : b = a
    · subst h; simp only [↓reduceIte, beq_self_eq_true, Nat.cast_add, Nat.cast_one]; ring
    · have h' : (b == a) = false := beq_false_of_ne h
      simp only [h, ↓reduceIte, h', Bool.false_eq_true, Nat.add_zero, zero_add]

private lemma sum_weights_le_one (L : List ℕ) :
    (L.map (fun f => dartW L f + triW L f)).sum ≤ 1 := by
  have hsplit_aux : ∀ (g1 g2 : ℕ → ℚ) (M : List ℕ),
      (M.map (fun f => g1 f + g2 f)).sum = (M.map g1).sum + (M.map g2).sum := by
    intro g1 g2 M
    induction M with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [hsplit_aux]
  by_cases h1 : L = [4, 5, 17] ∨ L = [4, 5, 18]
  · rcases h1 with rfl | rfl <;> norm_num [dartW, triW]
  · by_cases h2 : L = [4, 5, 19]
    · subst h2; norm_num [dartW, triW]
    · by_cases h3 : is35L L = true
      · have hex35 : ∃ m, inL m = true ∧ L = [3, 5, m] := by
          cases L with
          | nil => simp [is35L] at h3
          | cons a t1 =>
            cases t1 with
            | nil => simp [is35L] at h3
            | cons b t2 =>
              cases t2 with
              | nil => simp [is35L] at h3
              | cons c t3 =>
                cases t3 with
                | cons _ _ => simp [is35L] at h3
                | nil =>
                  by_cases ha : a = 3
                  · subst ha
                    by_cases hb : b = 5
                    · subst hb; exact ⟨c, h3, rfl⟩
                    · exfalso; simp [is35L, hb] at h3
                  · exfalso; simp [is35L, ha] at h3
        obtain ⟨m, hm, rfl⟩ := hex35
        have hm3 : m ≠ 3 := by intro he; subst he; simp [inL] at hm
        have hm5 : m ≠ 5 := by intro he; subst he; simp [inL] at hm
        have htri0 : ∀ x, triW [3, 5, m] x = 0 := by
          intro x; unfold triW
          have hn1 : ¬ ([3, 5, m] = [3, 7, 7] ∨ [3, 5, m] = [3, 8, 8] ∨ [3, 5, m] = [3, 9, 9] ∨
              [3, 5, m] = [3, 10, 10] ∨ [3, 5, m] = [3, 11, 11] ∨ [3, 5, m] = [3, 10, 11]) := by
            rintro (h | h | h | h | h | h) <;> simp at h
          have hn2 : ¬ ([3, 5, m] = [3, 3, 11] ∨ [3, 5, m] = [3, 3, 3, 11]) := by
            rintro (h | h) <;> simp at h
          rw [if_neg hn1, if_neg hn2]
        have hdw : ∀ x, dartW [3, 5, m] x = if x = 5 ∨ (inL x = true ∧ x ∈ [3, 5, m]) then 1 / 2 else 0 := by
          intro x; unfold dartW
          rw [if_neg h1, if_neg h2, if_pos h3]
        simp only [hdw, htri0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have h3in : inL 3 = false := by decide
        have h5in : inL 5 = false := by decide
        simp [h3in, hm, hm5]; norm_num
      · by_cases h4 : L = [3, 7, 7] ∨ L = [3, 8, 8] ∨ L = [3, 9, 9] ∨ L = [3, 10, 10] ∨
            L = [3, 11, 11] ∨ L = [3, 10, 11]
        · rcases h4 with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [dartW, triW, is35L]
        · by_cases h5 : L = [3, 3, 11] ∨ L = [3, 3, 3, 11]
          · rcases h5 with rfl | rfl <;> norm_num [dartW, triW, is35L]
          · have htri0 : ∀ x, triW L x = 0 := by
              intro x; unfold triW; rw [if_neg h4, if_neg h5]
            have hst0 : (L.map (triW L)).sum = 0 := by
              rw [show triW L = fun _ => 0 from funext htri0]; simp
            rw [hst0, add_zero]
            by_cases h6 : L.any inL = true
            · have hdw : dartW L = fun x => if x = maxInL L then 1 / (L.count (maxInL L) : ℚ) else 0 := by
                funext x; unfold dartW
                rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6]
              rw [hdw, list_sum_ite_eq]
              have h6' : ∃ x ∈ L, inL x = true := List.any_eq_true.mp h6
              have hmem := (mem_maxInL_of_nonempty h6').1
              have hpos : (L.count (maxInL L) : ℚ) ≠ 0 := by
                exact_mod_cast (List.count_pos_iff.mpr hmem).ne'
              field_simp [hpos]; norm_num
            · by_cases h7 : 5 ∈ L
              · have hdw : dartW L = fun x => if x = 5 then 1 / (L.count 5 : ℚ) else 0 := by
                  funext x; unfold dartW
                  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_pos h7]
                rw [hdw, list_sum_ite_eq]
                have hpos : (L.count 5 : ℚ) ≠ 0 := by
                  exact_mod_cast (List.count_pos_iff.mpr h7).ne'
                field_simp [hpos]; norm_num
              · have hdw : dartW L = fun _ => 0 := by
                  funext x; unfold dartW
                  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7]
                rw [hdw]; simp

private lemma list_len5 {α : Type*} {L : List α} (h : L.length = 5) :
    ∃ a b c d e, L = [a, b, c, d, e] := by
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | _⟩⟩⟩⟩⟩ <;> simp_all

private lemma inv_le_inv_of_le {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    (b : ℚ)⁻¹ ≤ (a : ℚ)⁻¹ := by
  have haq : (0 : ℚ) < a := by exact_mod_cast ha
  have habq : (a : ℚ) ≤ b := by exact_mod_cast hab
  exact inv_anti₀ haq habq

private lemma inv_lt_inv_of_lt {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    (b : ℚ)⁻¹ < (a : ℚ)⁻¹ := by
  have haq : (0 : ℚ) < a := by exact_mod_cast ha
  have habq : (a : ℚ) < b := by exact_mod_cast hab
  exact inv_strictAnti₀ haq habq

private lemma deficit_classification {L : List ℕ}
    (hs : L.Pairwise (· ≤ ·))
    (hlen : L.length = 3 ∨ L.length = 4 ∨ L.length = 5)
    (hge : ∀ x ∈ L, 3 ≤ x) (hle : ∀ x ∈ L, x ≤ 105)
    (hno11 : L ≠ [3, 3, 4, 11])
    (hpos : 0 < listCurv L) (hdef : listCurv L < 1 / 105) :
    ∃ a b c, L = [a, b, c] ∧
      ((a = 3 ∧ b = 7 ∧ 31 ≤ c ∧ c ≤ 41) ∨
       (a = 3 ∧ b = 8 ∧ 20 ≤ c ∧ c ≤ 23) ∨
       (a = 3 ∧ b = 9 ∧ (c = 16 ∨ c = 17)) ∨
       (a = 3 ∧ b = 10 ∧ c = 14) ∨
       (a = 3 ∧ b = 11 ∧ (c = 12 ∨ c = 13)) ∨
       (a = 4 ∧ b = 5 ∧ (c = 17 ∨ c = 18 ∨ c = 19)) ∨
       (a = 4 ∧ b = 6 ∧ c = 11) ∨
       (a = 4 ∧ b = 7 ∧ c = 9)) := by
  rcases hlen with h3 | h4 | h5
  · rcases List.length_eq_three.mp h3 with ⟨a, b, c, rfl⟩
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, false_implies, forall_const, List.Pairwise.nil, and_true] at hs
    obtain ⟨⟨hab, hac⟩, hbc⟩ := hs
    have ha3 : 3 ≤ a := hge a (by simp)
    have hc105 : c ≤ 105 := hle c (by simp)
    have hcv : listCurv [a, b, c] = -1 / 2 + (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ := by
      unfold listCurv; simp; ring
    rw [hcv] at hpos hdef
    have ha_le5 : a ≤ 5 := by
      by_contra h
      have h6 : 6 ≤ a := by omega
      have h1 : (a : ℚ)⁻¹ ≤ 1 / 6 := by simpa using inv_le_inv_of_le (by omega : 0 < 6) h6
      have h2 : (b : ℚ)⁻¹ ≤ 1 / 6 := by simpa using inv_le_inv_of_le (by omega : 0 < 6) (h6.trans hab)
      have h3' : (c : ℚ)⁻¹ ≤ 1 / 6 := by simpa using inv_le_inv_of_le (by omega : 0 < 6) (h6.trans hac)
      linarith
    have hc_inv : (1 / 105 : ℚ) ≤ (c : ℚ)⁻¹ := by
      simpa using inv_le_inv_of_le (by omega : 0 < c) hc105
    refine ⟨a, b, c, rfl, ?_⟩
    interval_cases a
    · -- a = 3
      have hb_ge7 : 7 ≤ b := by
        by_contra h
        have h6 : b ≤ 6 := by omega
        have hb1 : (1 / 6 : ℚ) ≤ (b : ℚ)⁻¹ := by simpa using inv_le_inv_of_le (by omega : 0 < b) h6
        norm_num at hdef; linarith
      have hb_le11 : b ≤ 11 := by
        by_contra h
        have h12 : 12 ≤ b := by omega
        have hb1 : (b : ℚ)⁻¹ ≤ 1 / 12 := by simpa using inv_le_inv_of_le (by omega : 0 < 12) h12
        have hc1 : (c : ℚ)⁻¹ ≤ 1 / 12 := by simpa using inv_le_inv_of_le (by omega : 0 < 12) (h12.trans hbc)
        norm_num at hpos; linarith
      interval_cases b
      · -- (3, 7, c)
        have hc_ge31 : 31 ≤ c := by
          by_contra h; have h30 : c ≤ 30 := by omega
          have := inv_le_inv_of_le (by omega : 0 < c) h30
          norm_num at hdef this; linarith
        have hc_le41 : c ≤ 41 := by
          by_contra h; have h42 : 42 ≤ c := by omega
          have := inv_le_inv_of_le (by omega : 0 < 42) h42
          norm_num at hpos this; linarith
        left; exact ⟨rfl, rfl, hc_ge31, hc_le41⟩
      · -- (3, 8, c)
        have hc_ge20 : 20 ≤ c := by
          by_contra h; have h19 : c ≤ 19 := by omega
          have := inv_le_inv_of_le (by omega : 0 < c) h19
          norm_num at hdef this; linarith
        have hc_le23 : c ≤ 23 := by
          by_contra h; have h24 : 24 ≤ c := by omega
          have := inv_le_inv_of_le (by omega : 0 < 24) h24
          norm_num at hpos this; linarith
        right; left; exact ⟨rfl, rfl, hc_ge20, hc_le23⟩
      · -- (3, 9, c)
        have hc_ge16 : 16 ≤ c := by
          by_contra h; have h15 : c ≤ 15 := by omega
          have := inv_le_inv_of_le (by omega : 0 < c) h15
          norm_num at hdef this; linarith
        have hc_le17 : c ≤ 17 := by
          by_contra h; have h18 : 18 ≤ c := by omega
          have := inv_le_inv_of_le (by omega : 0 < 18) h18
          norm_num at hpos this; linarith
        right; right; left; exact ⟨rfl, rfl, by omega⟩
      · -- (3, 10, c)
        have hc_ge14 : 14 ≤ c := by
          by_contra h; have h13 : c ≤ 13 := by omega
          have := inv_le_inv_of_le (by omega : 0 < c) h13
          norm_num at hdef this; linarith
        have hc_le14 : c ≤ 14 := by
          by_contra h; have h15 : 15 ≤ c := by omega
          have := inv_le_inv_of_le (by omega : 0 < 15) h15
          norm_num at hpos this; linarith
        right; right; right; left; exact ⟨rfl, rfl, by omega⟩
      · -- (3, 11, c)
        have hc_ge12 : 12 ≤ c := by
          by_contra h; have h11 : c ≤ 11 := by omega
          have := inv_le_inv_of_le (by omega : 0 < c) h11
          norm_num at hdef this; linarith
        have hc_le13 : c ≤ 13 := by
          by_contra h; have h14 : 14 ≤ c := by omega
          have := inv_le_inv_of_le (by omega : 0 < 14) h14
          norm_num at hpos this; linarith
        right; right; right; right; left; exact ⟨rfl, rfl, by omega⟩
    · -- a = 4
      have hb_ge5 : 5 ≤ b := by
        by_contra h; have h4 : b = 4 := by omega
        subst h4; norm_num at hdef; linarith
      have hb_le7 : b ≤ 7 := by
        by_contra h; have h8 : 8 ≤ b := by omega
        have hb1 : (b : ℚ)⁻¹ ≤ 1 / 8 := by simpa using inv_le_inv_of_le (by omega : 0 < 8) h8
        have hc1 : (c : ℚ)⁻¹ ≤ 1 / 8 := by simpa using inv_le_inv_of_le (by omega : 0 < 8) (h8.trans hbc)
        norm_num at hpos; linarith
      interval_cases b
      · -- (4, 5, c)
        have hc_ge17 : 17 ≤ c := by
          by_contra h; have h16 : c ≤ 16 := by omega
          have := inv_le_inv_of_le (by omega : 0 < c) h16
          norm_num at hdef this; linarith
        have hc_le19 : c ≤ 19 := by
          by_contra h; have h20 : 20 ≤ c := by omega
          have := inv_le_inv_of_le (by omega : 0 < 20) h20
          norm_num at hpos this; linarith
        right; right; right; right; right; left; exact ⟨rfl, rfl, by omega⟩
      · -- (4, 6, c)
        have hc_ge11 : 11 ≤ c := by
          by_contra h; have h10 : c ≤ 10 := by omega
          have := inv_le_inv_of_le (by omega : 0 < c) h10
          norm_num at hdef this; linarith
        have hc_le11 : c ≤ 11 := by
          by_contra h; have h12 : 12 ≤ c := by omega
          have := inv_le_inv_of_le (by omega : 0 < 12) h12
          norm_num at hpos this; linarith
        right; right; right; right; right; right; left; exact ⟨rfl, rfl, by omega⟩
      · -- (4, 7, c)
        have hc_ge9 : 9 ≤ c := by
          by_contra h; have h8 : c ≤ 8 := by omega
          have := inv_le_inv_of_le (by omega : 0 < c) h8
          norm_num at hdef this; linarith
        have hc_le9 : c ≤ 9 := by
          by_contra h; have h10 : 10 ≤ c := by omega
          have := inv_le_inv_of_le (by omega : 0 < 10) h10
          norm_num at hpos this; linarith
        right; right; right; right; right; right; right; exact ⟨rfl, rfl, by omega⟩
    · -- a = 5
      exfalso
      have hb_le6 : b ≤ 6 := by
        by_contra h; have h7 : 7 ≤ b := by omega
        have hb1 : (b : ℚ)⁻¹ ≤ 1 / 7 := by simpa using inv_le_inv_of_le (by omega : 0 < 7) h7
        have hc1 : (c : ℚ)⁻¹ ≤ 1 / 7 := by simpa using inv_le_inv_of_le (by omega : 0 < 7) (h7.trans hbc)
        norm_num at hpos; linarith
      interval_cases b
      · have hc_le9 : c ≤ 9 := by
          by_contra h; have h10 : 10 ≤ c := by omega
          have := inv_le_inv_of_le (by omega : 0 < 10) h10
          norm_num at hpos this; linarith
        have := inv_le_inv_of_le (by omega : 0 < c) hc_le9
        norm_num at hdef this; linarith
      · have hc_le7 : c ≤ 7 := by
          by_contra h; have h8 : 8 ≤ c := by omega
          have := inv_le_inv_of_le (by omega : 0 < 8) h8
          norm_num at hpos this; linarith
        have := inv_le_inv_of_le (by omega : 0 < c) hc_le7
        norm_num at hdef this; linarith
  · -- len = 4
    exfalso
    rcases List.length_eq_four.mp h4 with ⟨a, b, c, d, rfl⟩
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, false_implies, forall_const, List.Pairwise.nil, and_true] at hs
    obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := hs
    have ha3 : 3 ≤ a := hge a (by simp)
    have hd105 : d ≤ 105 := hle d (by simp)
    have hcv : listCurv [a, b, c, d] = -1 + (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ + (d : ℚ)⁻¹ := by
      unfold listCurv; simp; ring
    rw [hcv] at hpos hdef
    have ha_eq3 : a = 3 := by
      by_contra h; have h4 : 4 ≤ a := by omega
      have h1 := inv_le_inv_of_le (by omega : 0 < 4) h4
      have h2 := inv_le_inv_of_le (by omega : 0 < 4) (h4.trans hab)
      have h3 := inv_le_inv_of_le (by omega : 0 < 4) (h4.trans hac)
      have h4' := inv_le_inv_of_le (by omega : 0 < 4) (h4.trans had)
      norm_num at h1 h2 h3 h4'; linarith
    subst ha_eq3
    have hb_le4 : b ≤ 4 := by
      by_contra h; have h5 : 5 ≤ b := by omega
      have h1 := inv_le_inv_of_le (by omega : 0 < 5) h5
      have h2 := inv_le_inv_of_le (by omega : 0 < 5) (h5.trans hbc)
      have h3 := inv_le_inv_of_le (by omega : 0 < 5) (h5.trans hbd)
      norm_num at hpos h1 h2 h3; linarith
    interval_cases b
    · -- b = 3
      have hc_le5 : c ≤ 5 := by
        by_contra h; have h6 : 6 ≤ c := by omega
        have h1 := inv_le_inv_of_le (by omega : 0 < 6) h6
        have h2 := inv_le_inv_of_le (by omega : 0 < 6) (h6.trans hcd)
        norm_num at hpos h1 h2; linarith
      interval_cases c
      · have := inv_le_inv_of_le (by omega : 0 < d) hd105
        norm_num at hdef this; linarith
      · have hd_le11 : d ≤ 11 := by
          by_contra h; have h12 : 12 ≤ d := by omega
          have := inv_le_inv_of_le (by omega : 0 < 12) h12
          norm_num at hpos this; linarith
        have hd_ne11 : d ≠ 11 := fun he => hno11 (by rw [he])
        have hd_le10 : d ≤ 10 := by omega
        have := inv_le_inv_of_le (by omega : 0 < d) hd_le10
        norm_num at hdef this; linarith
      · have hd_le7 : d ≤ 7 := by
          by_contra h; have h8 : 8 ≤ d := by omega
          have := inv_le_inv_of_le (by omega : 0 < 8) h8
          norm_num at hpos this; linarith
        have := inv_le_inv_of_le (by omega : 0 < d) hd_le7
        norm_num at hdef this; linarith
    · -- b = 4
      have hc_eq4 : c = 4 := by
        by_contra h; have h5 : 5 ≤ c := by omega
        have h1 := inv_le_inv_of_le (by omega : 0 < 5) h5
        have h2 := inv_le_inv_of_le (by omega : 0 < 5) (h5.trans hcd)
        norm_num at hpos h1 h2; linarith
      subst hc_eq4
      have hd_le5 : d ≤ 5 := by
        by_contra h; have h6 : 6 ≤ d := by omega
        have := inv_le_inv_of_le (by omega : 0 < 6) h6
        norm_num at hpos this; linarith
      have := inv_le_inv_of_le (by omega : 0 < d) hd_le5
      norm_num at hdef this; linarith
  · -- len = 5
    exfalso
    rcases list_len5 h5 with ⟨a, b, c, d, e, rfl⟩
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, false_implies, forall_const, List.Pairwise.nil, and_true] at hs
    obtain ⟨⟨hab, hac, had, hae⟩, ⟨hbc, hbd, hbe⟩, ⟨hcd, hce⟩, hde⟩ := hs
    have ha3 : 3 ≤ a := hge a (by simp)
    have hcv : listCurv [a, b, c, d, e] =
        -3 / 2 + (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ + (d : ℚ)⁻¹ + (e : ℚ)⁻¹ := by
      unfold listCurv; simp; ring
    rw [hcv] at hpos hdef
    have hd_eq3 : d = 3 := by
      by_contra h; have h4 : 4 ≤ d := by omega
      have h1 := inv_le_inv_of_le (by omega : 0 < 3) ha3
      have h2 := inv_le_inv_of_le (by omega : 0 < 3) (ha3.trans hab)
      have h3 := inv_le_inv_of_le (by omega : 0 < 3) (ha3.trans hac)
      have h4' := inv_le_inv_of_le (by omega : 0 < 4) h4
      have h5' := inv_le_inv_of_le (by omega : 0 < 4) (h4.trans hde)
      norm_num at hpos h1 h2 h3 h4' h5'; linarith
    have ha_eq3 : a = 3 := by omega
    have hb_eq3 : b = 3 := by omega
    have hc_eq3 : c = 3 := by omega
    subst ha_eq3; subst hb_eq3; subst hc_eq3; subst hd_eq3
    have he_le5 : e ≤ 5 := by
      by_contra h; have h6 : 6 ≤ e := by omega
      have := inv_le_inv_of_le (by omega : 0 < 6) h6
      norm_num at hpos this; linarith
    have := inv_le_inv_of_le (by omega : 0 < e) he_le5
    norm_num at hdef this; linarith

private lemma sum_weights_eq_one_of_deficit {L : List ℕ}
    (hs : L.Pairwise (· ≤ ·))
    (hlen : L.length = 3 ∨ L.length = 4 ∨ L.length = 5)
    (hge : ∀ x ∈ L, 3 ≤ x) (hle : ∀ x ∈ L, x ≤ 105)
    (hno11 : L ≠ [3, 3, 4, 11])
    (hpos : 0 < listCurv L) (hdef : listCurv L < 1 / 105) :
    (L.map (fun f => dartW L f + triW L f)).sum = 1 := by
  obtain ⟨a, b, c, rfl, hcases⟩ := deficit_classification hs hlen hge hle hno11 hpos hdef
  rcases hcases with ⟨rfl, rfl, hc1, hc2⟩ | ⟨rfl, rfl, hc1, hc2⟩ | ⟨rfl, rfl, hc | hc⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hc | hc⟩ | ⟨rfl, rfl, hc | hc | hc⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · interval_cases c <;> norm_num [dartW, triW, is35L, inL, maxInL]
  · interval_cases c <;> norm_num [dartW, triW, is35L, inL, maxInL]
  · subst hc; norm_num [dartW, triW, is35L, inL, maxInL]
  · subst hc; norm_num [dartW, triW, is35L, inL, maxInL]
  · norm_num [dartW, triW, is35L, inL, maxInL]
  · subst hc; norm_num [dartW, triW, is35L, inL, maxInL]
  · subst hc; norm_num [dartW, triW, is35L, inL, maxInL]
  · subst hc; norm_num [dartW, triW, is35L, inL, maxInL]
  · subst hc; norm_num [dartW, triW, is35L, inL, maxInL]
  · subst hc; norm_num [dartW, triW, is35L, inL, maxInL]
  · norm_num [dartW, triW, is35L, inL, maxInL]
  · norm_num [dartW, triW, is35L, inL, maxInL]

private lemma zero_excess_classification {L : List ℕ}
    (hs : L.Pairwise (· ≤ ·))
    (hlen : L.length = 3 ∨ L.length = 4 ∨ L.length = 5)
    (hge : ∀ x ∈ L, 3 ≤ x) (hle : ∀ x ∈ L, x ≤ 105)
    (heq : listCurv L = 1 / 105) :
    L = [3, 6, 105] ∨ L = [3, 7, 30] ∨ L = [4, 4, 105] ∨
    L = [5, 6, 7] ∨ L = [3, 3, 3, 105] ∨ L = [3, 3, 5, 7] := by
  rcases hlen with h3 | h4 | h5
  · rcases List.length_eq_three.mp h3 with ⟨a, b, c, rfl⟩
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, false_implies, forall_const, List.Pairwise.nil, and_true] at hs
    obtain ⟨⟨hab, hac⟩, hbc⟩ := hs
    have ha3 : 3 ≤ a := hge a (by simp)
    have hc105 : c ≤ 105 := hle c (by simp)
    have hcv : listCurv [a, b, c] = -1 / 2 + (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ := by
      unfold listCurv; simp; ring
    rw [hcv] at heq
    have ha_le5 : a ≤ 5 := by
      by_contra h; have h6 : 6 ≤ a := by omega
      have h1 := inv_le_inv_of_le (by omega : 0 < 6) h6
      have h2 := inv_le_inv_of_le (by omega : 0 < 6) (h6.trans hab)
      have h3' := inv_le_inv_of_le (by omega : 0 < 6) (h6.trans hac)
      norm_num at h1 h2 h3'; linarith
    have hc_inv : (1 / 105 : ℚ) ≤ (c : ℚ)⁻¹ := by
      simpa using inv_le_inv_of_le (by omega : 0 < c) hc105
    interval_cases a
    · -- a = 3
      have hb_ge6 : 6 ≤ b := by
        by_contra h; have h5 : b ≤ 5 := by omega
        have := inv_le_inv_of_le (by omega : 0 < b) h5
        norm_num at this; linarith
      have hb_le11 : b ≤ 11 := by
        by_contra h; have h12 : 12 ≤ b := by omega
        have h1 := inv_le_inv_of_le (by omega : 0 < 12) h12
        have h2 := inv_le_inv_of_le (by omega : 0 < 12) (h12.trans hbc)
        norm_num at h1 h2; linarith
      interval_cases b
      · -- (3, 6, c)
        have hc_eq : c = 105 := by
          have : (c : ℚ)⁻¹ = 1 / 105 := by linarith
          have hq : (c : ℚ) = 105 := by
            have := congrArg Inv.inv this; simpa using this
          exact_mod_cast hq
        left; rw [hc_eq]
      · -- (3, 7, c)
        have hc_eq : c = 30 := by
          have : (c : ℚ)⁻¹ = 1 / 30 := by norm_num at heq; linarith
          have hq : (c : ℚ) = 30 := by
            have := congrArg Inv.inv this; simpa using this
          exact_mod_cast hq
        right; left; rw [hc_eq]
      · -- (3, 8, c)
        exfalso
        have h19 : c ≤ 19 ∨ 20 ≤ c := by omega
        rcases h19 with h | h
        · have := inv_le_inv_of_le (by omega : 0 < c) h; norm_num at this; linarith
        · have := inv_le_inv_of_le (by omega : 0 < 20) h; norm_num at this; linarith
      · -- (3, 9, c)
        exfalso
        have h15 : c ≤ 15 ∨ 16 ≤ c := by omega
        rcases h15 with h | h
        · have := inv_le_inv_of_le (by omega : 0 < c) h; norm_num at this; linarith
        · have := inv_le_inv_of_le (by omega : 0 < 16) h; norm_num at this; linarith
      · -- (3, 10, c)
        exfalso
        have h13 : c ≤ 13 ∨ 14 ≤ c := by omega
        rcases h13 with h | h
        · have := inv_le_inv_of_le (by omega : 0 < c) h; norm_num at this; linarith
        · have := inv_le_inv_of_le (by omega : 0 < 14) h; norm_num at this; linarith
      · -- (3, 11, c)
        exfalso
        have h11 : c ≤ 11 ∨ 12 ≤ c := by omega
        rcases h11 with h | h
        · have := inv_le_inv_of_le (by omega : 0 < c) h; norm_num at this; linarith
        · have := inv_le_inv_of_le (by omega : 0 < 12) h; norm_num at this; linarith
    · -- a = 4
      have hb_le7 : b ≤ 7 := by
        by_contra h; have h8 : 8 ≤ b := by omega
        have h1 := inv_le_inv_of_le (by omega : 0 < 8) h8
        have h2 := inv_le_inv_of_le (by omega : 0 < 8) (h8.trans hbc)
        norm_num at h1 h2; linarith
      interval_cases b
      · -- (4, 4, c)
        have hc_eq : c = 105 := by
          have : (c : ℚ)⁻¹ = 1 / 105 := by norm_num at heq; linarith
          have hq : (c : ℚ) = 105 := by
            have := congrArg Inv.inv this; simpa using this
          exact_mod_cast hq
        right; right; left; rw [hc_eq]
      · -- (4, 5, c)
        exfalso
        have h16 : c ≤ 16 ∨ 17 ≤ c := by omega
        rcases h16 with h | h
        · have := inv_le_inv_of_le (by omega : 0 < c) h; norm_num at this; linarith
        · have := inv_le_inv_of_le (by omega : 0 < 17) h; norm_num at this; linarith
      · -- (4, 6, c)
        exfalso
        have h10 : c ≤ 10 ∨ 11 ≤ c := by omega
        rcases h10 with h | h
        · have := inv_le_inv_of_le (by omega : 0 < c) h; norm_num at this; linarith
        · have := inv_le_inv_of_le (by omega : 0 < 11) h; norm_num at this; linarith
      · -- (4, 7, c)
        exfalso
        have h8 : c ≤ 8 ∨ 9 ≤ c := by omega
        rcases h8 with h | h
        · have := inv_le_inv_of_le (by omega : 0 < c) h; norm_num at this; linarith
        · have := inv_le_inv_of_le (by omega : 0 < 9) h; norm_num at this; linarith
    · -- a = 5
      have hb_le6 : b ≤ 6 := by
        by_contra h; have h7 : 7 ≤ b := by omega
        have h1 := inv_le_inv_of_le (by omega : 0 < 7) h7
        have h2 := inv_le_inv_of_le (by omega : 0 < 7) (h7.trans hbc)
        norm_num at h1 h2; linarith
      interval_cases b
      · exfalso
        have h9 : c ≤ 9 ∨ 10 ≤ c := by omega
        rcases h9 with h | h
        · have := inv_le_inv_of_le (by omega : 0 < c) h; norm_num at this; linarith
        · have := inv_le_inv_of_le (by omega : 0 < 10) h; norm_num at this; linarith
      · have hc_eq : c = 7 := by
          have : (c : ℚ)⁻¹ = 1 / 7 := by norm_num at heq; linarith
          have hq : (c : ℚ) = 7 := by
            have := congrArg Inv.inv this; simpa using this
          exact_mod_cast hq
        right; right; right; left; rw [hc_eq]
  · -- len = 4
    rcases List.length_eq_four.mp h4 with ⟨a, b, c, d, rfl⟩
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, false_implies, forall_const, List.Pairwise.nil, and_true] at hs
    obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := hs
    have ha3 : 3 ≤ a := hge a (by simp)
    have hcv : listCurv [a, b, c, d] = -1 + (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ + (d : ℚ)⁻¹ := by
      unfold listCurv; simp; ring
    rw [hcv] at heq
    have ha_eq3 : a = 3 := by
      by_contra h; have h4 : 4 ≤ a := by omega
      have h1 := inv_le_inv_of_le (by omega : 0 < 4) h4
      have h2 := inv_le_inv_of_le (by omega : 0 < 4) (h4.trans hab)
      have h3 := inv_le_inv_of_le (by omega : 0 < 4) (h4.trans hac)
      have h4' := inv_le_inv_of_le (by omega : 0 < 4) (h4.trans had)
      norm_num at h1 h2 h3 h4'; linarith
    subst ha_eq3
    have hb_le4 : b ≤ 4 := by
      by_contra h; have h5 : 5 ≤ b := by omega
      have h1 := inv_le_inv_of_le (by omega : 0 < 5) h5
      have h2 := inv_le_inv_of_le (by omega : 0 < 5) (h5.trans hbc)
      have h3 := inv_le_inv_of_le (by omega : 0 < 5) (h5.trans hbd)
      norm_num at h1 h2 h3; linarith
    interval_cases b
    · -- b = 3
      have hc_le5 : c ≤ 5 := by
        by_contra h; have h6 : 6 ≤ c := by omega
        have h1 := inv_le_inv_of_le (by omega : 0 < 6) h6
        have h2 := inv_le_inv_of_le (by omega : 0 < 6) (h6.trans hcd)
        norm_num at h1 h2; linarith
      interval_cases c
      · have hd_eq : d = 105 := by
          have : (d : ℚ)⁻¹ = 1 / 105 := by norm_num at heq; linarith
          have hq : (d : ℚ) = 105 := by
            have := congrArg Inv.inv this; simpa using this
          exact_mod_cast hq
        right; right; right; right; left; rw [hd_eq]
      · exfalso
        have h10 : d ≤ 10 ∨ 11 ≤ d := by omega
        rcases h10 with h | h
        · have := inv_le_inv_of_le (by omega : 0 < d) h; norm_num at this; linarith
        · have := inv_le_inv_of_le (by omega : 0 < 11) h; norm_num at this; linarith
      · have hd_eq : d = 7 := by
          have : (d : ℚ)⁻¹ = 1 / 7 := by norm_num at heq; linarith
          have hq : (d : ℚ) = 7 := by
            have := congrArg Inv.inv this; simpa using this
          exact_mod_cast hq
        right; right; right; right; right; rw [hd_eq]
    · -- b = 4
      exfalso
      have hc_eq4 : c = 4 := by
        by_contra h; have h5 : 5 ≤ c := by omega
        have h1 := inv_le_inv_of_le (by omega : 0 < 5) h5
        have h2 := inv_le_inv_of_le (by omega : 0 < 5) (h5.trans hcd)
        norm_num at h1 h2; linarith
      subst hc_eq4
      have h5' : d ≤ 5 ∨ 6 ≤ d := by omega
      rcases h5' with h | h
      · have := inv_le_inv_of_le (by omega : 0 < d) h; norm_num at this; linarith
      · have := inv_le_inv_of_le (by omega : 0 < 6) h; norm_num at this; linarith
  · -- len = 5
    exfalso
    rcases list_len5 h5 with ⟨a, b, c, d, e, rfl⟩
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, false_implies, forall_const, List.Pairwise.nil, and_true] at hs
    obtain ⟨⟨hab, hac, had, hae⟩, ⟨hbc, hbd, hbe⟩, ⟨hcd, hce⟩, hde⟩ := hs
    have ha3 : 3 ≤ a := hge a (by simp)
    have hcv : listCurv [a, b, c, d, e] =
        -3 / 2 + (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ + (d : ℚ)⁻¹ + (e : ℚ)⁻¹ := by
      unfold listCurv; simp; ring
    rw [hcv] at heq
    have hd_eq3 : d = 3 := by
      by_contra h; have h4 : 4 ≤ d := by omega
      have h1 := inv_le_inv_of_le (by omega : 0 < 3) ha3
      have h2 := inv_le_inv_of_le (by omega : 0 < 3) (ha3.trans hab)
      have h3 := inv_le_inv_of_le (by omega : 0 < 3) (ha3.trans hac)
      have h4' := inv_le_inv_of_le (by omega : 0 < 4) h4
      have h5' := inv_le_inv_of_le (by omega : 0 < 4) (h4.trans hde)
      norm_num at h1 h2 h3 h4' h5'; linarith
    have ha_eq3 : a = 3 := by omega
    have hb_eq3 : b = 3 := by omega
    have hc_eq3 : c = 3 := by omega
    subst ha_eq3; subst hb_eq3; subst hc_eq3; subst hd_eq3
    have h5' : e ≤ 5 ∨ 6 ≤ e := by omega
    rcases h5' with h | h
    · have := inv_le_inv_of_le (by omega : 0 < e) h; norm_num at this; linarith
    · have := inv_le_inv_of_le (by omega : 0 < 6) h; norm_num at this; linarith

end WeightTheory

section FaceCharges

variable {n : ℕ} {G : SimpleGraph (Fin n)}

private noncomputable def directVal (L : List ℕ) (m : ℕ) : ℚ :=
  dartW L m * (listCurv L - 1 / 105)

private noncomputable def triVal (L : List ℕ) : ℚ :=
  triW L 3 * (listCurv L - 1 / 105)

private noncomputable def directCharge [DecidableRel G.Adj] (r : Equiv.Perm G.Dart) (d : G.Dart) : ℚ :=
  directVal (fvec r d.fst) (faceSize r d)

private noncomputable def triCharge [DecidableRel G.Adj] (r : Equiv.Perm G.Dart) (d : G.Dart) : ℚ :=
  triW (fvec r d.fst) (faceSize r d) * (listCurv (fvec r d.fst) - 1 / 105)

private noncomputable def inTriCharge [DecidableRel G.Adj] (r : Equiv.Perm G.Dart) (e : G.Dart) : ℚ :=
  if faceSize r e.symm = 3 then triCharge r ((faceSuccessor r) ((faceSuccessor r) e.symm)) else 0

private noncomputable def dartContrib [DecidableRel G.Adj] (r : Equiv.Perm G.Dart) (e : G.Dart) : ℚ :=
  directCharge r e + inTriCharge r e

private noncomputable def faceCharge [DecidableRel G.Adj] (r : Equiv.Perm G.Dart) (a : G.Dart) : ℚ :=
  ∑ d ∈ Finset.univ.filter (fun e : G.Dart => (faceSuccessor r).SameCycle a e), dartContrib r d

private lemma triW_eq_zero_of_ne_three (L : List ℕ) {f : ℕ} (hf : f ≠ 3) : triW L f = 0 := by
  unfold triW
  split_ifs <;> simp_all

private lemma triCharge_nonneg [DecidableRel G.Adj] (r : Equiv.Perm G.Dart) (d : G.Dart) :
    0 ≤ triCharge r d := by
  unfold triCharge triW
  split_ifs with h1 h2 h3 h4
  · rcases h1 with h | h | h | h | h | h <;> (rw [h]; unfold listCurv; norm_num)
  · simp
  · rcases h3 with h | h <;> (rw [h]; unfold listCurv; norm_num)
  · simp
  · simp

private lemma inTriCharge_nonneg [DecidableRel G.Adj] (r : Equiv.Perm G.Dart) (e : G.Dart) :
    0 ≤ inTriCharge r e := by
  unfold inTriCharge
  split_ifs
  · exact triCharge_nonneg r _
  · exact le_rfl

private lemma sum_inTriCharge_eq_sum_triCharge [DecidableRel G.Adj] (r : Equiv.Perm G.Dart) :
    ∑ e : G.Dart, inTriCharge r e = ∑ d : G.Dart, triCharge r d := by
  classical
  have hlhs : ∑ e : G.Dart, inTriCharge r e =
      ∑ e ∈ Finset.univ.filter (fun e : G.Dart => faceSize r e.symm = 3),
        triCharge r ((faceSuccessor r) ((faceSuccessor r) e.symm)) := by
    unfold inTriCharge
    rw [← Finset.sum_filter]
  have hrhs : ∑ d : G.Dart, triCharge r d =
      ∑ d ∈ Finset.univ.filter (fun d : G.Dart => faceSize r d = 3), triCharge r d := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    by_cases h3 : faceSize r d = 3
    · rw [if_pos h3]
    · rw [if_neg h3]; unfold triCharge; rw [triW_eq_zero_of_ne_three _ h3, zero_mul]
  rw [hlhs, hrhs]
  apply Finset.sum_bij (fun e _ => (faceSuccessor r) ((faceSuccessor r) e.symm))
  · intro e he
    have h3 : faceSize r e.symm = 3 := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (apex_dart_spec r e h3).1⟩
  · intro e1 he1 e2 he2 heq
    have h31 := (Finset.mem_filter.mp he1).2
    have h32 := (Finset.mem_filter.mp he2).2
    have h1 := (apex_dart_spec r e1 h31).2.1
    have h2 := (apex_dart_spec r e2 h32).2.1
    rw [← h1, ← h2, heq]
  · intro d hd
    have h3 : faceSize r d = 3 := (Finset.mem_filter.mp hd).2
    refine ⟨((faceSuccessor r) d).symm, ?_, ?_⟩
    · apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _, ?_⟩
      rw [SimpleGraph.Dart.symm_symm, faceSize_faceSuccessor, h3]
    · rw [SimpleGraph.Dart.symm_symm]
      have hper := (face_period_three r h3).1
      simpa [Function.iterate_succ, Function.iterate_zero] using hper
  · intro _ _; rfl

private lemma sum_dartContrib_le [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hmax : ∀ d, faceSize r d ≤ 105)
    (hk : ∀ v, 0 < curvature r v)
    (hno11 : ∀ v, fvec r v ≠ [3, 3, 4, 11]) :
    ∑ e : G.Dart, dartContrib r e ≤ 2 - (n : ℚ) / 105 := by
  classical
  have h1 : ∑ e : G.Dart, dartContrib r e =
      ∑ d : G.Dart, (dartW (fvec r d.fst) (faceSize r d) + triW (fvec r d.fst) (faceSize r d)) *
        (listCurv (fvec r d.fst) - 1 / 105) := by
    simp only [dartContrib, Finset.sum_add_distrib, sum_inTriCharge_eq_sum_triCharge]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    unfold directCharge directVal triCharge
    ring
  rw [h1, ← Finset.sum_fiberwise Finset.univ (fun d : G.Dart => d.fst)]
  have hv_le : ∀ v : Fin n,
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (dartW (fvec r d.fst) (faceSize r d) + triW (fvec r d.fst) (faceSize r d)) *
          (listCurv (fvec r d.fst) - 1 / 105)) ≤ curvature r v - 1 / 105 := by
    intro v
    have hpull : (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (dartW (fvec r d.fst) (faceSize r d) + triW (fvec r d.fst) (faceSize r d)) *
          (listCurv (fvec r d.fst) - 1 / 105)) =
        ((fvec r v).map (fun f => dartW (fvec r v) f + triW (fvec r v) f)).sum *
          (curvature r v - 1 / 105) := by
      rw [curvature_eq_listCurv, fvec_sum_map, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d hd
      rw [(Finset.mem_filter.mp hd).2]
    rw [hpull]
    by_cases hdef : curvature r v < 1 / 105
    · have hlen : (fvec r v).length = 3 ∨ (fvec r v).length = 4 ∨ (fvec r v).length = 5 := by
        rw [fvec_length]
        have := hmin v; have := deg_le_five r hf hk v; omega
      have hge : ∀ x ∈ fvec r v, 3 ≤ x := fun x hx => by
        obtain ⟨d, _, rfl⟩ := (fvec_mem_iff r v x).mp hx; exact hf d
      have hle : ∀ x ∈ fvec r v, x ≤ 105 := fun x hx => by
        obtain ⟨d, _, rfl⟩ := (fvec_mem_iff r v x).mp hx; exact hmax d
      have hpos : 0 < listCurv (fvec r v) := by rw [← curvature_eq_listCurv]; exact hk v
      have hdef' : listCurv (fvec r v) < 1 / 105 := by rw [← curvature_eq_listCurv]; exact hdef
      rw [sum_weights_eq_one_of_deficit (fvec_sorted r v) hlen hge hle (hno11 v) hpos hdef', one_mul]
    · have hnn : 0 ≤ curvature r v - 1 / 105 := by linarith
      have hle1 := sum_weights_le_one (fvec r v)
      nlinarith
  have hsum_le := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset (Fin n))) => hv_le v)
  have hrhs : ∑ v : Fin n, (curvature r v - 1 / 105) = 2 - (n : ℚ) / 105 := by
    rw [Finset.sum_sub_distrib, gaussBonnet G r he, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  linarith

private lemma faceCharge_eq_zmod_sum [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (a : G.Dart) (k : ℕ) (hka : faceSize r a = k) (hk0 : 0 < k) [NeZero k] :
    faceCharge r a = ∑ i : ZMod k, dartContrib r (dartF r a k i) := by
  classical
  unfold faceCharge
  symm
  apply Finset.sum_bij (fun i _ => dartF r a k i)
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, dartF_sameCycle i⟩
  · intro i _ j _ heq
    exact dartF_inj hka hk0 heq
  · intro d hd
    have hsc : (faceSuccessor r).SameCycle a d := (Finset.mem_filter.mp hd).2
    have hcard : (Finset.univ.filter (fun y => (faceSuccessor r).SameCycle a y)).card = k := by
      rw [← faceSize_eq_card]; exact hka
    obtain ⟨_, _, _, hiff⟩ := perm_iterate_period (faceSuccessor r) a
    rw [hcard] at hiff
    obtain ⟨t, ht, rfl⟩ := (hiff d).mp hsc
    refine ⟨(t : ZMod k), Finset.mem_univ _, ?_⟩
    unfold dartF
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt ht]
  · intro _ _; rfl

private lemma zmod_sum_potential {k : ℕ} [NeZero k] (f : ZMod k → ℚ) (P : ZMod k → ℚ) :
    ∑ i : ZMod k, f i = ∑ i : ZMod k, (f i + P i - P (i + 1)) := by
  have h : ∑ i : ZMod k, P (i + 1) = ∑ i : ZMod k, P i :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod k)) P
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, h, add_sub_cancel_right]

private lemma zmod_odd_exists_same_bool {k : ℕ} [NeZero k] (hodd : k % 2 = 1) (f : ZMod k → Bool) :
    ∃ i : ZMod k, f i = f (i + 1) := by
  by_contra h
  push Not at h
  have hstep : ∀ t : ℕ, f (t : ZMod k) = (if t % 2 = 0 then f 0 else !f 0) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hne := h (t : ZMod k)
      push_cast
      rw [ih] at hne
      have ht : t % 2 = 0 ∨ t % 2 = 1 := by omega
      rcases ht with h0 | h1
      · rw [if_pos h0] at hne
        rw [if_neg (by omega : (t + 1) % 2 ≠ 0)]
        cases hf0 : f 0 <;> cases hf1 : f ((t : ZMod k) + 1) <;> simp_all
      · rw [if_neg (by omega : t % 2 ≠ 0)] at hne
        rw [if_pos (by omega : (t + 1) % 2 = 0)]
        cases hf0 : f 0 <;> cases hf1 : f ((t : ZMod k) + 1) <;> simp_all
  have hk := hstep k
  rw [ZMod.natCast_self, if_neg (by omega : k % 2 ≠ 0)] at hk
  cases hf0 : f 0 <;> simp [hf0] at hk

private lemma zmod_exists_transition {k : ℕ} [NeZero k] (P : ZMod k → Bool)
    (ht : ∃ i, P i = true) (hf : ∃ j, P j = false) :
    (∃ i, P i = true ∧ P (i + 1) = false) ∧ (∃ j, P j = false ∧ P (j + 1) = true) := by
  constructor
  · by_contra hall
    push Not at hall
    obtain ⟨i0, hi0⟩ := ht
    have hind : ∀ t : ℕ, P (i0 + (t : ZMod k)) = true := by
      intro t; induction t with
      | zero => simpa using hi0
      | succ t ih =>
        have h1 := hall (i0 + (t : ZMod k)) ih
        have h2 : i0 + ((t + 1 : ℕ) : ZMod k) = i0 + (t : ZMod k) + 1 := by push_cast; ring
        rw [h2]; cases hp : P (i0 + (t : ZMod k) + 1) <;> simp_all
    obtain ⟨j0, hj0⟩ := hf
    have h3 := hind (j0 - i0).val
    rw [ZMod.natCast_zmod_val, add_sub_cancel] at h3
    rw [h3] at hj0; exact Bool.noConfusion hj0
  · by_contra hall
    push Not at hall
    obtain ⟨j0, hj0⟩ := hf
    have hind : ∀ t : ℕ, P (j0 + (t : ZMod k)) = false := by
      intro t; induction t with
      | zero => simpa using hj0
      | succ t ih =>
        have h1 := hall (j0 + (t : ZMod k)) ih
        have h2 : j0 + ((t + 1 : ℕ) : ZMod k) = j0 + (t : ZMod k) + 1 := by push_cast; ring
        rw [h2]; cases hp : P (j0 + (t : ZMod k) + 1) <;> simp_all
    obtain ⟨i0, hi0⟩ := ht
    have h3 := hind (i0 - j0).val
    rw [ZMod.natCast_zmod_val, add_sub_cancel] at h3
    rw [h3] at hi0; exact Bool.noConfusion hi0

private lemma dartF_side_sizes [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (a : G.Dart) (k : ℕ) (hka : faceSize r a = k) (hk0 : 0 < k) [NeZero k] (i : ZMod k) :
    faceSize r (dartF r a k i) = k ∧
    faceSize r (r (dartF r a k i)) = sideSize r a k i ∧
    faceSize r (r.symm (dartF r a k i)) = sideSize r a k (i - 1) := by
  refine ⟨faceSize_dartF hka i, ?_, ?_⟩
  · unfold sideSize
    have h1 := faceSize_faceSuccessor r (dartF r a k i).symm
    rw [faceSuccessor_apply, SimpleGraph.Dart.symm_symm] at h1
    exact h1
  · unfold sideSize
    rw [faceSize_r_symm_eq_prev_symm]
    have hp : (faceSuccessor r).symm (dartF r a k i) = dartF r a k (i - 1) := by
      have h1 := dartF_succ hka hk0 (i - 1)
      rw [sub_add_cancel] at h1
      rw [← h1, Equiv.symm_apply_apply]
    rw [hp]

private lemma sideSize_pos [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hf : ∀ d, 3 ≤ faceSize r d) (a : G.Dart) (k : ℕ) [NeZero k] (i : ZMod k) :
    0 < sideSize r a k i := by
  have := hf (dartF r a k i).symm; unfold sideSize; omega

private lemma sideSize_ge3 [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hf : ∀ d, 3 ≤ faceSize r d) (a : G.Dart) (k : ℕ) [NeZero k] (i : ZMod k) :
    3 ≤ sideSize r a k i := hf (dartF r a k i).symm

private lemma fvec_of_dart_sides [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hmax : ∀ d, faceSize r d ≤ 105)
    (hk : ∀ v, 0 < curvature r v)
    (d : G.Dart) :
    let m := faceSize r d
    let s1 := faceSize r (r.symm d)
    let s2 := faceSize r (r d)
    (Nat.card (G.neighborSet d.fst) = 3 ∧ (fvec r d.fst).Perm [m, s2, s1]) ∨
    (Nat.card (G.neighborSet d.fst) = 4 ∧
      (fvec r d.fst).Perm [m, s2, faceSize r (r (r d)), s1]) ∨
    (Nat.card (G.neighborSet d.fst) = 5 ∧
      (fvec r d.fst).Perm [m, s2, faceSize r (r (r d)), faceSize r (r (r (r d))), s1]) := by
  have hge := hmin d.fst
  have hle := deg_le_five r hf hk d.fst
  have h345 : Nat.card (G.neighborSet d.fst) = 3 ∨ Nat.card (G.neighborSet d.fst) = 4 ∨
      Nat.card (G.neighborSet d.fst) = 5 := by omega
  rcases h345 with h3 | h4 | h5
  · left; exact ⟨h3, fvec_perm_deg3 r hr d h3⟩
  · right; left; exact ⟨h4, fvec_perm_deg4 r hr d h4⟩
  · right; right; exact ⟨h5, fvec_perm_deg5 r hr d h5⟩

private lemma fvec_eq_3bm_of_ge7_ge12 {L : List ℕ}
    (hs : L.Pairwise (· ≤ ·)) (hlen : L.length = 3 ∨ L.length = 4 ∨ L.length = 5)
    (hge : ∀ x ∈ L, 3 ≤ x) (hpos : 0 < listCurv L)
    {b m : ℕ} (hb : 7 ≤ b) (hm : 12 ≤ m)
    {s : ℕ} (hperm : L.Perm [m, b, s] ∨ (∃ x, L.Perm [m, b, x, s]) ∨ (∃ x y, L.Perm [m, b, x, y, s])) :
    s = 3 ∧ L = [3, b, m] := by
  have hbm : b ≤ m := by
    by_contra h; have h13 : 13 ≤ b := by omega
    have hcurv : listCurv L ≤ -1 / 2 + (3 : ℚ)⁻¹ + (13 : ℚ)⁻¹ + (12 : ℚ)⁻¹ := by
      rcases hperm with hp | ⟨x, hp⟩ | ⟨x, y, hp⟩
      · rw [listCurv_perm hp]; unfold listCurv; simp
        have hs3 : 3 ≤ s := hge s (hp.mem_iff.mpr (by simp))
        have h1 := inv_le_inv_of_le (by omega : 0 < 12) hm
        have h2 := inv_le_inv_of_le (by omega : 0 < 13) h13
        have h3 := inv_le_inv_of_le (by omega : 0 < 3) hs3
        linarith
      · rw [listCurv_perm hp]; unfold listCurv; simp
        have hs3 : 3 ≤ s := hge s (hp.mem_iff.mpr (by simp))
        have hx3 : 3 ≤ x := hge x (hp.mem_iff.mpr (by simp))
        have h1 := inv_le_inv_of_le (by omega : 0 < 12) hm
        have h2 := inv_le_inv_of_le (by omega : 0 < 13) h13
        have h3 := inv_le_inv_of_le (by omega : 0 < 3) hs3
        have h4 := inv_le_inv_of_le (by omega : 0 < 3) hx3
        linarith
      · rw [listCurv_perm hp]; unfold listCurv; simp
        have hs3 : 3 ≤ s := hge s (hp.mem_iff.mpr (by simp))
        have hx3 : 3 ≤ x := hge x (hp.mem_iff.mpr (by simp))
        have hy3 : 3 ≤ y := hge y (hp.mem_iff.mpr (by simp))
        have h1 := inv_le_inv_of_le (by omega : 0 < 12) hm
        have h2 := inv_le_inv_of_le (by omega : 0 < 13) h13
        have h3 := inv_le_inv_of_le (by omega : 0 < 3) hs3
        have h4 := inv_le_inv_of_le (by omega : 0 < 3) hx3
        have h5 := inv_le_inv_of_le (by omega : 0 < 3) hy3
        linarith
    norm_num at hcurv; linarith
  rcases hperm with hp | ⟨x, hp⟩ | ⟨x, y, hp⟩
  · have hs3 : 3 ≤ s := hge s (hp.mem_iff.mpr (by simp))
    have hs_eq3 : s = 3 := by
      by_contra h; have h4 : 4 ≤ s := by omega
      rw [listCurv_perm hp] at hpos; unfold listCurv at hpos; simp at hpos
      have h1 := inv_le_inv_of_le (by omega : 0 < 12) hm
      have h2 := inv_le_inv_of_le (by omega : 0 < 7) hb
      have h3 := inv_le_inv_of_le (by omega : 0 < 4) h4
      norm_num at h1 h2 h3; linarith
    subst hs_eq3
    refine ⟨rfl, list_eq_of_sorted_perm hs ?_ ?_⟩
    · simp [show (3 : ℕ) ≤ b by omega, show (3 : ℕ) ≤ m by omega, hbm]
    · exact hp.trans ((List.Perm.cons m (List.Perm.swap 3 b [])).trans
        ((List.Perm.swap 3 m [b]).trans (List.Perm.cons 3 (List.Perm.swap b m []))))
  · exfalso
    rw [listCurv_perm hp] at hpos; unfold listCurv at hpos; simp at hpos
    have hs3 : 3 ≤ s := hge s (hp.mem_iff.mpr (by simp))
    have hx3 : 3 ≤ x := hge x (hp.mem_iff.mpr (by simp))
    have h1 := inv_le_inv_of_le (by omega : 0 < 12) hm
    have h2 := inv_le_inv_of_le (by omega : 0 < 7) hb
    have h3 := inv_le_inv_of_le (by omega : 0 < 3) hs3
    have h4 := inv_le_inv_of_le (by omega : 0 < 3) hx3
    norm_num at h1 h2 h3 h4; linarith
  · exfalso
    rw [listCurv_perm hp] at hpos; unfold listCurv at hpos; simp at hpos
    have hs3 : 3 ≤ s := hge s (hp.mem_iff.mpr (by simp))
    have hx3 : 3 ≤ x := hge x (hp.mem_iff.mpr (by simp))
    have hy3 : 3 ≤ y := hge y (hp.mem_iff.mpr (by simp))
    have h1 := inv_le_inv_of_le (by omega : 0 < 12) hm
    have h2 := inv_le_inv_of_le (by omega : 0 < 7) hb
    have h3 := inv_le_inv_of_le (by omega : 0 < 3) hs3
    have h4 := inv_le_inv_of_le (by omega : 0 < 3) hx3
    have h5 := inv_le_inv_of_le (by omega : 0 < 3) hy3
    norm_num at h1 h2 h3 h4 h5; linarith

private lemma perm3_sort {a b c : ℕ} :
    ([a, b, c] : List ℕ).Perm [c, b, a] ∧ ([a, b, c] : List ℕ).Perm [b, c, a] ∧
    ([a, b, c] : List ℕ).Perm [c, a, b] ∧ ([a, b, c] : List ℕ).Perm [a, c, b] ∧
    ([a, b, c] : List ℕ).Perm [b, a, c] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (List.Perm.swap b a [c]).trans ((List.Perm.cons b (List.Perm.swap c a [])).trans (List.Perm.swap c b [a]))
  · exact (List.Perm.swap b a [c]).trans (List.Perm.cons b (List.Perm.swap c a []))
  · exact (List.Perm.cons a (List.Perm.swap c b [])).trans (List.Perm.swap c a [b])
  · exact List.Perm.cons a (List.Perm.swap c b [])
  · exact List.Perm.swap b a [c]

private lemma fvec_eq_3bb_of_ge7 {L : List ℕ}
    (hs : L.Pairwise (· ≤ ·))
    (hge : ∀ x ∈ L, 3 ≤ x) (hpos : 0 < listCurv L)
    {b : ℕ} (hb : 7 ≤ b)
    (hperm : L.Perm [3, b, b] ∨ (∃ x, L.Perm [3, b, x, b]) ∨ (∃ x y, L.Perm [3, b, x, y, b])) :
    L = [3, b, b] := by
  rcases hperm with hp | ⟨x, hp⟩ | ⟨x, y, hp⟩
  · exact list_eq_of_sorted_perm hs (by simp [show (3 : ℕ) ≤ b by omega]) hp
  · exfalso
    rw [listCurv_perm hp] at hpos; unfold listCurv at hpos; simp at hpos
    have hx3 : 3 ≤ x := hge x (hp.mem_iff.mpr (by simp))
    have h1 := inv_le_inv_of_le (by omega : 0 < 7) hb
    have h2 := inv_le_inv_of_le (by omega : 0 < 3) hx3
    norm_num at h1 h2; linarith
  · exfalso
    rw [listCurv_perm hp] at hpos; unfold listCurv at hpos; simp at hpos
    have hx3 : 3 ≤ x := hge x (hp.mem_iff.mpr (by simp))
    have hy3 : 3 ≤ y := hge y (hp.mem_iff.mpr (by simp))
    have h1 := inv_le_inv_of_le (by omega : 0 < 7) hb
    have h2 := inv_le_inv_of_le (by omega : 0 < 3) hx3
    have h3 := inv_le_inv_of_le (by omega : 0 < 3) hy3
    norm_num at h1 h2 h3; linarith

private lemma apex_3bb_bonus [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hmax : ∀ d, faceSize r d ≤ 105)
    (hk : ∀ v, 0 < curvature r v)
    (a : G.Dart) (k : ℕ) (hka : faceSize r a = k) (hk12 : 12 ≤ k) [NeZero k]
    (i : ZMod k) (b : ℕ) (hb : b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11)
    (hprev : sideSize r a k (i - 1) = b) (hcurr : sideSize r a k i = 3)
    (hnext : sideSize r a k (i + 1) = b) :
    inTriCharge r (dartF r a k i) = listCurv [3, b, b] - 1 / 105 := by
  have hk0 : 0 < k := by omega
  have hb7 : 7 ≤ b := by omega
  have hge_v : ∀ v, ∀ x ∈ fvec r v, 3 ≤ x := fun v x hx => by
    obtain ⟨d, _, rfl⟩ := (fvec_mem_iff r v x).mp hx; exact hf d
  have hpos_v : ∀ v, 0 < listCurv (fvec r v) := fun v => by
    rw [← curvature_eq_listCurv]; exact hk v
  -- Show deg(v_i) = 3 and deg(v_{i+1}) = 3
  have hi_sides := dartF_side_sizes r a k hka hk0 i
  have hi1_sides := dartF_side_sizes r a k hka hk0 (i + 1)
  have hdeg_i : Nat.card (G.neighborSet (dartF r a k i).fst) = 3 := by
    rcases fvec_of_dart_sides r hr hmin hf hmax hk (dartF r a k i) with ⟨h3, _⟩ | ⟨h4, hp⟩ | ⟨h5, hp⟩
    · exact h3
    · exfalso
      rw [hi_sides.1, hi_sides.2.1, hi_sides.2.2, hprev, hcurr] at hp
      have hv := hpos_v (dartF r a k i).fst
      rw [listCurv_perm hp] at hv; unfold listCurv at hv; simp at hv
      have h1 := inv_le_inv_of_le (by omega : 0 < 12) hk12
      have h2 := inv_le_inv_of_le (by omega : 0 < 7) hb7
      have h3 := inv_le_inv_of_le (by omega : 0 < 3) (hf (r (r (dartF r a k i))))
      norm_num at h1 h2 h3; linarith
    · exfalso
      rw [hi_sides.1, hi_sides.2.1, hi_sides.2.2, hprev, hcurr] at hp
      have hv := hpos_v (dartF r a k i).fst
      rw [listCurv_perm hp] at hv; unfold listCurv at hv; simp at hv
      have h1 := inv_le_inv_of_le (by omega : 0 < 12) hk12
      have h2 := inv_le_inv_of_le (by omega : 0 < 7) hb7
      have h3 := inv_le_inv_of_le (by omega : 0 < 3) (hf (r (r (dartF r a k i))))
      have h4 := inv_le_inv_of_le (by omega : 0 < 3) (hf (r (r (r (dartF r a k i)))))
      norm_num at h1 h2 h3 h4; linarith
  have hdeg_i1 : Nat.card (G.neighborSet (dartF r a k (i + 1)).fst) = 3 := by
    rcases fvec_of_dart_sides r hr hmin hf hmax hk (dartF r a k (i + 1)) with ⟨h3, _⟩ | ⟨h4, hp⟩ | ⟨h5, hp⟩
    · exact h3
    · exfalso
      rw [hi1_sides.1, hi1_sides.2.1, hi1_sides.2.2, add_sub_cancel_right, hcurr, hnext] at hp
      have hv := hpos_v (dartF r a k (i + 1)).fst
      rw [listCurv_perm hp] at hv; unfold listCurv at hv; simp at hv
      have h1 := inv_le_inv_of_le (by omega : 0 < 12) hk12
      have h2 := inv_le_inv_of_le (by omega : 0 < 7) hb7
      have h3 := inv_le_inv_of_le (by omega : 0 < 3) (hf (r (r (dartF r a k (i + 1)))))
      norm_num at h1 h2 h3; linarith
    · exfalso
      rw [hi1_sides.1, hi1_sides.2.1, hi1_sides.2.2, add_sub_cancel_right, hcurr, hnext] at hp
      have hv := hpos_v (dartF r a k (i + 1)).fst
      rw [listCurv_perm hp] at hv; unfold listCurv at hv; simp at hv
      have h1 := inv_le_inv_of_le (by omega : 0 < 12) hk12
      have h2 := inv_le_inv_of_le (by omega : 0 < 7) hb7
      have h3 := inv_le_inv_of_le (by omega : 0 < 3) (hf (r (r (dartF r a k (i + 1)))))
      have h4 := inv_le_inv_of_le (by omega : 0 < 3) (hf (r (r (r (dartF r a k (i + 1))))))
      norm_num at h1 h2 h3 h4; linarith
  -- Compute apex dart d
  have h3e : faceSize r (dartF r a k i).symm = 3 := hcurr
  have hap := apex_dart_spec r (dartF r a k i) h3e
  set d := (faceSuccessor r) ((faceSuccessor r) (dartF r a k i).symm)
  have hper_i : r (r (r (dartF r a k i))) = dartF r a k i := (curvature_eq_deg3 r hr _ hdeg_i).1
  have hr2_i : r (r (dartF r a k i)) = r.symm (dartF r a k i) := (Equiv.eq_symm_apply r).mpr hper_i
  have hper_i1 : r (r (r (dartF r a k (i + 1)))) = dartF r a k (i + 1) := (curvature_eq_deg3 r hr _ hdeg_i1).1
  have hrs2_i1 : r.symm (r.symm (dartF r a k (i + 1))) = r (dartF r a k (i + 1)) := by
    apply r.injective; apply r.injective
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hper_i1.symm
  have hfs_l : faceSize r (r.symm d) = b := by
    rw [hap.2.2.2.1, hr2_i, hi_sides.2.2, hprev]
  have hfs_r : faceSize r (r d) = b := by
    rw [hap.2.2.2.2, dartF_succ hka hk0 i, hrs2_i1, hi1_sides.2.1, hnext]
  have hfvec_d : fvec r d.fst = [3, b, b] := by
    apply fvec_eq_3bb_of_ge7 (fvec_sorted r d.fst) (hge_v d.fst) (hpos_v d.fst) hb7
    rcases fvec_of_dart_sides r hr hmin hf hmax hk d with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
    · left; rw [hap.1, hfs_r, hfs_l] at hp; exact hp
    · right; left; rw [hap.1, hfs_r, hfs_l] at hp; exact ⟨_, hp⟩
    · right; right; rw [hap.1, hfs_r, hfs_l] at hp; exact ⟨_, _, hp⟩
  unfold inTriCharge triCharge
  rw [if_pos h3e]
  change triW (fvec r d.fst) (faceSize r d) * (listCurv (fvec r d.fst) - 1 / 105) = _
  rw [hfvec_d, hap.1]
  rcases hb with rfl | rfl | rfl | rfl | rfl <;> norm_num [triW]

private lemma directVal_nonneg_of_not_deficit {L : List ℕ}
    (hge : 1 / 105 ≤ listCurv L) (m : ℕ) : 0 ≤ directVal L m :=
  mul_nonneg (dartW_nonneg L m) (by linarith)

private lemma directVal_eq_of_unique_maxInL {L : List ℕ} {m : ℕ}
    (hs : L.Pairwise (· ≤ ·))
    (hm_in : inL m = true) (hm_mem : m ∈ L)
    (hm_max : ∀ x ∈ L, inL x = true → x ≤ m)
    (hm_uniq : L.count m = 1)
    (hne1 : L ≠ [4, 5, 17] ∧ L ≠ [4, 5, 18] ∧ L ≠ [4, 5, 19])
    (hne35 : is35L L = false)
    (hne4 : L ≠ [3, 7, 7] ∧ L ≠ [3, 8, 8] ∧ L ≠ [3, 9, 9] ∧ L ≠ [3, 10, 10] ∧
            L ≠ [3, 11, 11] ∧ L ≠ [3, 10, 11])
    (hne5 : L ≠ [3, 3, 11] ∧ L ≠ [3, 3, 3, 11]) :
    dartW L m = 1 := by
  have h1 : ¬ (L = [4, 5, 17] ∨ L = [4, 5, 18]) := by rintro (h | h); exact hne1.1 h; exact hne1.2.1 h
  have h2 : L ≠ [4, 5, 19] := hne1.2.2
  have h3 : is35L L ≠ true := by simp [hne35]
  have h4 : ¬ (L = [3, 7, 7] ∨ L = [3, 8, 8] ∨ L = [3, 9, 9] ∨ L = [3, 10, 10] ∨
      L = [3, 11, 11] ∨ L = [3, 10, 11]) := by
    rintro (h | h | h | h | h | h)
    · exact hne4.1 h
    · exact hne4.2.1 h
    · exact hne4.2.2.1 h
    · exact hne4.2.2.2.1 h
    · exact hne4.2.2.2.2.1 h
    · exact hne4.2.2.2.2.2 h
  have h5 : ¬ (L = [3, 3, 11] ∨ L = [3, 3, 3, 11]) := by rintro (h | h); exact hne5.1 h; exact hne5.2 h
  have h6 : L.any inL = true := List.any_eq_true.mpr ⟨m, hm_mem, hm_in⟩
  have hmx : maxInL L = m := by
    obtain ⟨hmem, hin, hle⟩ := mem_maxInL_of_nonempty ⟨m, hm_mem, hm_in⟩
    exact le_antisymm (hm_max _ hmem hin) (hle m hm_mem hm_in)
  unfold dartW
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6, hmx, if_pos rfl, hm_uniq]
  norm_num

private lemma deg_ge12_cases {L : List ℕ}
    (hs : L.Pairwise (· ≤ ·))
    (hlen : L.length = 3 ∨ L.length = 4 ∨ L.length = 5)
    (hge : ∀ x ∈ L, 3 ≤ x) (hpos : 0 < listCurv L)
    {m : ℕ} (hm : 12 ≤ m) (hmem : m ∈ L) :
    (L = [3, 3, 3, m]) ∨
    (∃ a b, 3 ≤ a ∧ a ≤ b ∧ b < m ∧ L = [a, b, m]) := by
  rcases hlen with h3 | h4 | h5
  · rcases List.length_eq_three.mp h3 with ⟨a, b, c, rfl⟩
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, false_implies, forall_const, List.Pairwise.nil, and_true] at hs
    obtain ⟨⟨hab, hac⟩, hbc⟩ := hs
    have ha3 : 3 ≤ a := hge a (by simp)
    have hcv : listCurv [a, b, c] = -1 / 2 + (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ := by
      unfold listCurv; simp; ring
    rw [hcv] at hpos
    have hb_lt12 : b < 12 := by
      by_contra h; have h12 : 12 ≤ b := by omega
      have h1 := inv_le_inv_of_le (by omega : 0 < 3) ha3
      have h2 := inv_le_inv_of_le (by omega : 0 < 12) h12
      have h3' := inv_le_inv_of_le (by omega : 0 < 12) (h12.trans hbc)
      norm_num at h1 h2 h3'; linarith
    have hm_c : m = c := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl <;> omega
    subst hm_c
    right; exact ⟨a, b, ha3, hab, by omega, rfl⟩
  · rcases List.length_eq_four.mp h4 with ⟨a, b, c, d, rfl⟩
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, false_implies, forall_const, List.Pairwise.nil, and_true] at hs
    obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := hs
    have ha3 : 3 ≤ a := hge a (by simp)
    have hcv : listCurv [a, b, c, d] = -1 + (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ + (d : ℚ)⁻¹ := by
      unfold listCurv; simp; ring
    rw [hcv] at hpos
    have hd_ge12 : 12 ≤ d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;> omega
    have hc_eq3 : c = 3 := by
      by_contra h; have h4' : 4 ≤ c := by omega
      have h1 := inv_le_inv_of_le (by omega : 0 < 3) ha3
      have h2 := inv_le_inv_of_le (by omega : 0 < 3) (ha3.trans hab)
      have h3' := inv_le_inv_of_le (by omega : 0 < 4) h4'
      have h4'' := inv_le_inv_of_le (by omega : 0 < 12) hd_ge12
      norm_num at h1 h2 h3' h4''; linarith
    have ha_eq3 : a = 3 := by omega
    have hb_eq3 : b = 3 := by omega
    subst ha_eq3; subst hb_eq3; subst hc_eq3
    have hm_d : m = d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;> omega
    subst hm_d; left; rfl
  · exfalso
    rcases list_len5 h5 with ⟨a, b, c, d, e, rfl⟩
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, false_implies, forall_const, List.Pairwise.nil, and_true] at hs
    obtain ⟨⟨hab, hac, had, hae⟩, ⟨hbc, hbd, hbe⟩, ⟨hcd, hce⟩, hde⟩ := hs
    have ha3 : 3 ≤ a := hge a (by simp)
    have he12 : 12 ≤ e := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl <;> omega
    have hcv : listCurv [a, b, c, d, e] =
        -3 / 2 + (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ + (d : ℚ)⁻¹ + (e : ℚ)⁻¹ := by
      unfold listCurv; simp; ring
    rw [hcv] at hpos
    have h1 := inv_le_inv_of_le (by omega : 0 < 3) ha3
    have h2 := inv_le_inv_of_le (by omega : 0 < 3) (ha3.trans hab)
    have h3' := inv_le_inv_of_le (by omega : 0 < 3) (ha3.trans hac)
    have h4' := inv_le_inv_of_le (by omega : 0 < 3) (ha3.trans had)
    have h5' := inv_le_inv_of_le (by omega : 0 < 12) he12
    norm_num at h1 h2 h3' h4' h5'; linarith

private lemma directVal_ge12_formula {L : List ℕ}
    (hs : L.Pairwise (· ≤ ·))
    (hlen : L.length = 3 ∨ L.length = 4 ∨ L.length = 5)
    (hge : ∀ x ∈ L, 3 ≤ x) (hpos : 0 < listCurv L)
    {m : ℕ} (hm : 12 ≤ m) (hminL : inL m = true) (hmem : m ∈ L) :
    (L = [4, 5, 17] ∧ m = 17 ∧ directVal L m = 0) ∨
    (L = [4, 5, 19] ∧ m = 19 ∧ directVal L m = -11 / 6384) ∨
    (L = [3, 5, m] ∧ directVal L m = 1 / 2 * (1 / 30 + (m : ℚ)⁻¹ - 1 / 105)) ∨
    (directVal L m = listCurv L - 1 / 105) := by
  have hcas := deg_ge12_cases hs hlen hge hpos hm hmem
  by_cases h4517 : L = [4, 5, 17]
  · subst h4517
    have hm17 : m = 17 := by simp at hmem; omega
    subst hm17; left; refine ⟨rfl, rfl, ?_⟩; unfold directVal dartW; norm_num
  · by_cases h4518 : L = [4, 5, 18]
    · exfalso; subst h4518; simp at hmem
      have hm18 : m = 18 := by omega
      subst hm18; simp [inL] at hminL
    · by_cases h4519 : L = [4, 5, 19]
      · subst h4519
        have hm19 : m = 19 := by simp at hmem; omega
        subst hm19; right; left; refine ⟨rfl, rfl, ?_⟩
        unfold directVal dartW listCurv; norm_num
      · by_cases h35m : L = [3, 5, m]
        · subst h35m; right; right; left; refine ⟨rfl, ?_⟩
          unfold directVal dartW listCurv
          have hn1 : ¬ ([3, 5, m] = [4, 5, 17] ∨ [3, 5, m] = [4, 5, 18]) := by
            rintro (h | h) <;> simp at h
          have hn2 : [3, 5, m] ≠ [4, 5, 19] := by intro h; simp at h
          have h3 : is35L [3, 5, m] = true := by simp [is35L, hminL]
          rw [if_neg hn1, if_neg hn2, if_pos h3, if_pos (Or.inr ⟨hminL, by simp⟩)]
          simp; ring
        · right; right; right
          have hmax : ∀ x ∈ L, inL x = true → x ≤ m := by
            rcases hcas with rfl | ⟨a, b, _, _, hbm, rfl⟩
            · intro x hx _; simp at hx; rcases hx with rfl | rfl <;> omega
            · intro x hx _; simp at hx; rcases hx with rfl | rfl | rfl <;> omega
          have huniq : L.count m = 1 := by
            rcases hcas with rfl | ⟨a, b, _, hab, hbm, rfl⟩
            · simp [List.count_cons, show (3 : ℕ) ≠ m by omega]
            · simp [List.count_cons, show a ≠ m by omega, show b ≠ m by omega]
          have hne35 : is35L L = false := by
            rcases hcas with rfl | ⟨a, b, _, _, _, rfl⟩
            · rfl
            · by_cases ha3 : a = 3
              · subst ha3
                by_cases hb5 : b = 5
                · subst hb5; exact False.elim (h35m rfl)
                · unfold is35L; simp [hb5]
              · unfold is35L; simp [ha3]
          have hne4 : L ≠ [3, 7, 7] ∧ L ≠ [3, 8, 8] ∧ L ≠ [3, 9, 9] ∧ L ≠ [3, 10, 10] ∧
              L ≠ [3, 11, 11] ∧ L ≠ [3, 10, 11] := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro he; rw [he] at hmem; simp at hmem; omega)
          have hne5 : L ≠ [3, 3, 11] ∧ L ≠ [3, 3, 3, 11] := by
            refine ⟨?_, ?_⟩ <;> (intro he; rw [he] at hmem; simp at hmem; omega)
          have hdw := directVal_eq_of_unique_maxInL hs hminL hmem hmax huniq
            ⟨h4517, h4518, h4519⟩ hne35 hne4 hne5
          unfold directVal; rw [hdw, one_mul]

private lemma dart_ge12_sides_spec [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hmax : ∀ d, faceSize r d ≤ 105)
    (hk : ∀ v, 0 < curvature r v)
    (a : G.Dart) (k : ℕ) (hka : faceSize r a = k) (hk12 : 12 ≤ k) [NeZero k] (i : ZMod k) :
    let v := (dartF r a k i).fst
    let s1 := sideSize r a k (i - 1)
    let s2 := sideSize r a k i
    (Nat.card (G.neighborSet v) = 4 ∧ s1 = 3 ∧ s2 = 3 ∧ fvec r v = [3, 3, 3, k]) ∨
    (Nat.card (G.neighborSet v) = 3 ∧ (fvec r v).Perm [s1, s2, k] ∧
      listCurv (fvec r v) = -1 / 2 + (s1 : ℚ)⁻¹ + (s2 : ℚ)⁻¹ + (k : ℚ)⁻¹) := by
  have hk0 : 0 < k := by omega
  have hs := dartF_side_sizes r a k hka hk0 i
  set v := (dartF r a k i).fst
  have hlen : (fvec r v).length = 3 ∨ (fvec r v).length = 4 ∨ (fvec r v).length = 5 := by
    rw [fvec_length]; have := hmin v; have := deg_le_five r hf hk v; omega
  have hge : ∀ x ∈ fvec r v, 3 ≤ x := fun x hx => by
    obtain ⟨d, _, rfl⟩ := (fvec_mem_iff r v x).mp hx; exact hf d
  have hpos : 0 < listCurv (fvec r v) := by rw [← curvature_eq_listCurv]; exact hk v
  have hmem : k ∈ fvec r v := (fvec_mem_iff r v k).mpr ⟨dartF r a k i, rfl, hs.1⟩
  have hcas := deg_ge12_cases (fvec_sorted r v) hlen hge hpos hk12 hmem
  rcases fvec_of_dart_sides r hr hmin hf hmax hk (dartF r a k i) with ⟨h3, hp⟩ | ⟨h4, hp⟩ | ⟨h5, hp⟩
  · right
    rw [hs.1, hs.2.1, hs.2.2] at hp
    have hp' : (fvec r v).Perm [sideSize r a k (i - 1), sideSize r a k i, k] :=
      hp.trans perm3_sort.1
    refine ⟨h3, hp', ?_⟩
    rw [listCurv_perm hp']; unfold listCurv; simp; ring
  · left
    have hfv : fvec r v = [3, 3, 3, k] := by
      rcases hcas with h | ⟨a1, b1, _, _, _, h⟩
      · exact h
      · exfalso; have hlen4 : (fvec r v).length = 4 := by rw [fvec_length]; exact h4
        rw [h] at hlen4; simp at hlen4
    rw [hs.1, hs.2.1, hs.2.2, hfv] at hp
    have hs1_in : sideSize r a k (i - 1) ∈ ([3, 3, 3, k] : List ℕ) := hp.mem_iff.mpr (by simp)
    have hs2_in : sideSize r a k i ∈ ([3, 3, 3, k] : List ℕ) := hp.mem_iff.mpr (by simp)
    have hs1_ne : sideSize r a k (i - 1) ≠ k := by
      intro he
      have hc2 : 2 ≤ ([k, sideSize r a k i, faceSize r (r (r (dartF r a k i))),
          sideSize r a k (i - 1)] : List ℕ).count k := by
        rw [he]; simp
      rw [← hp.count_eq] at hc2
      simp [show (3 : ℕ) ≠ k by omega] at hc2
    have hs2_ne : sideSize r a k i ≠ k := by
      intro he
      have hc2 : 2 ≤ ([k, sideSize r a k i, faceSize r (r (r (dartF r a k i))),
          sideSize r a k (i - 1)] : List ℕ).count k := by
        rw [he]; simp
      rw [← hp.count_eq] at hc2
      simp [show (3 : ℕ) ≠ k by omega] at hc2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs1_in hs2_in
    have hs1_3 : sideSize r a k (i - 1) = 3 := by rcases hs1_in with h | h | h | h <;> omega
    have hs2_3 : sideSize r a k i = 3 := by rcases hs2_in with h | h | h | h <;> omega
    exact ⟨h4, hs1_3, hs2_3, hfv⟩
  · exfalso
    have hlen5 : (fvec r v).length = 5 := by rw [fvec_length]; exact h5
    rcases hcas with h | ⟨_, _, _, _, _, h⟩ <;> (rw [h] at hlen5; simp at hlen5)

private lemma faceCharge_pos_40_41 [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hmax : ∀ d, faceSize r d ≤ 105)
    (hk : ∀ v, 0 < curvature r v)
    (a : G.Dart) (k : ℕ) (hka : faceSize r a = k) (hk40 : k = 40 ∨ k = 41)
    (hcrowd : (Finset.univ.filter (fun e : G.Dart =>
      (faceSuccessor r).SameCycle a e ∧ fvec r e.fst = [3, 7, k])).card ≤ 25) :
    0 < faceCharge r a := by
  classical
  have hk0 : 0 < k := by omega
  have : NeZero k := ⟨by omega⟩
  have hk12 : 12 ≤ k := by omega
  have hkinL : inL k = true := by rcases hk40 with rfl | rfl <;> decide
  rw [faceCharge_eq_zmod_sum r a k hka hk0]
  let S := Finset.univ.filter (fun i : ZMod k => fvec r (dartF r a k i).fst = [3, 7, k])
  have hScard : S.card ≤ 25 := by
    have heq : S.card = (Finset.univ.filter (fun e : G.Dart =>
        (faceSuccessor r).SameCycle a e ∧ fvec r e.fst = [3, 7, k])).card := by
      apply Finset.card_bij (fun i _ => dartF r a k i)
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, dartF_sameCycle i, (Finset.mem_filter.mp hi).2⟩
      · intro i _ j _ h; exact dartF_inj hka hk0 h
      · intro e he
        obtain ⟨hsc, hfv⟩ := (Finset.mem_filter.mp he).2
        have hcard : (Finset.univ.filter (fun y => (faceSuccessor r).SameCycle a y)).card = k := by
          rw [← faceSize_eq_card]; exact hka
        obtain ⟨_, _, _, hiff⟩ := perm_iterate_period (faceSuccessor r) a
        rw [hcard] at hiff
        obtain ⟨t, ht, rfl⟩ := (hiff e).mp hsc
        refine ⟨(t : ZMod k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · unfold dartF; rw [ZMod.val_natCast, Nat.mod_eq_of_lt ht]; exact hfv
        · unfold dartF; rw [ZMod.val_natCast, Nat.mod_eq_of_lt ht]
    omega
  have hterm : ∀ i : ZMod k,
      (if i ∈ S then (k : ℚ)⁻¹ - 1 / 42 - 1 / 105 else (k : ℚ)⁻¹ - 1 / 105) ≤
        dartContrib r (dartF r a k i) := by
    intro i
    have hin : 0 ≤ inTriCharge r (dartF r a k i) := inTriCharge_nonneg r _
    unfold dartContrib
    have hdir : (if i ∈ S then (k : ℚ)⁻¹ - 1 / 42 - 1 / 105 else (k : ℚ)⁻¹ - 1 / 105) ≤
        directCharge r (dartF r a k i) := by
      unfold directCharge
      rw [faceSize_dartF hka i]
      set L := fvec r (dartF r a k i).fst
      have hLs : L.Pairwise (· ≤ ·) := fvec_sorted r (dartF r a k i).fst
      have hlen : L.length = 3 ∨ L.length = 4 ∨ L.length = 5 := by
        rw [fvec_length]; have := hmin (dartF r a k i).fst; have := deg_le_five r hf hk (dartF r a k i).fst; omega
      have hge : ∀ x ∈ L, 3 ≤ x := fun x hx => by
        obtain ⟨d, _, rfl⟩ := (fvec_mem_iff r _ x).mp hx; exact hf d
      have hpos : 0 < listCurv L := by rw [← curvature_eq_listCurv]; exact hk _
      have hmem : k ∈ L := (fvec_mem_iff r _ k).mpr ⟨dartF r a k i, rfl, faceSize_dartF hka i⟩
      by_cases hiS : i ∈ S
      · rw [if_pos hiS]
        have hL : L = [3, 7, k] := (Finset.mem_filter.mp hiS).2
        rcases directVal_ge12_formula hLs hlen hge hpos hk12 hkinL hmem with
          ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _⟩ | hdv
        · rw [hL] at h; simp at h
        · rw [hL] at h; simp at h
        · rw [hL] at h; simp at h
        · rw [hdv, hL]; unfold listCurv; simp; ring_nf; linarith
      · rw [if_neg hiS]
        have hLne : L ≠ [3, 7, k] := fun h => hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        rcases directVal_ge12_formula hLs hlen hge hpos hk12 hkinL hmem with
          ⟨_, h17, _⟩ | ⟨_, h19, _⟩ | ⟨_, hdv⟩ | hdv
        · omega
        · omega
        · rw [hdv]; rcases hk40 with rfl | rfl <;> norm_num
        · rw [hdv]
          rcases deg_ge12_cases hLs hlen hge hpos hk12 hmem with h4 | ⟨a1, b1, ha1, hab1, hb1m, h3⟩
          · rw [h4]; unfold listCurv; simp; ring_nf; linarith
          · rw [h3]; unfold listCurv; simp
            have hinv : (0 : ℚ) ≤ -1 / 2 + (a1 : ℚ)⁻¹ + (b1 : ℚ)⁻¹ := by
              have ha_le4 : a1 ≤ 4 := by
                by_contra h; have h5 : 5 ≤ a1 := by omega
                rw [h3] at hpos; unfold listCurv at hpos; simp at hpos
                have h1 := inv_le_inv_of_le (by omega : 0 < 5) h5
                have h2 := inv_le_inv_of_le (by omega : 0 < 5) (h5.trans hab1)
                have h3' := inv_le_inv_of_le (by omega : 0 < 40) (by omega : 40 ≤ k)
                norm_num at h1 h2 h3'; linarith
              interval_cases a1
              · have hb_le6 : b1 ≤ 6 := by
                  by_contra h; have h7 : 7 ≤ b1 := by omega
                  by_cases hb7 : b1 = 7
                  · subst hb7; exact hLne h3
                  · have h8 : 8 ≤ b1 := by omega
                    rw [h3] at hpos; unfold listCurv at hpos; simp at hpos
                    have h1 := inv_le_inv_of_le (by omega : 0 < 8) h8
                    have h2 := inv_le_inv_of_le (by omega : 0 < 40) (by omega : 40 ≤ k)
                    norm_num at h1 h2; linarith
                have := inv_le_inv_of_le (by omega : 0 < b1) hb_le6
                norm_num at this; linarith
              · have hb_eq4 : b1 = 4 := by
                  by_contra h; have h5 : 5 ≤ b1 := by omega
                  rw [h3] at hpos; unfold listCurv at hpos; simp at hpos
                  have h1 := inv_le_inv_of_le (by omega : 0 < 5) h5
                  have h2 := inv_le_inv_of_le (by omega : 0 < 40) (by omega : 40 ≤ k)
                  norm_num at h1 h2; linarith
                subst hb_eq4; norm_num
            linarith
    linarith
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (ZMod k))) => hterm i)
  have heval : (∑ i : ZMod k, if i ∈ S then (k : ℚ)⁻¹ - 1 / 42 - 1 / 105 else (k : ℚ)⁻¹ - 1 / 105) =
      (S.card : ℚ) * ((k : ℚ)⁻¹ - 1 / 42 - 1 / 105) +
      ((k - S.card : ℕ) : ℚ) * ((k : ℚ)⁻¹ - 1 / 105) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have h1 : (Finset.univ.filter (fun i : ZMod k => i ∈ S)).card = S.card := by
      congr 1; ext i; simp
    have h2 : (Finset.univ.filter (fun i : ZMod k => i ∉ S)).card = k - S.card := by
      have hdisj : Disjoint (Finset.univ.filter (fun i : ZMod k => i ∈ S)) (Finset.univ.filter (fun i : ZMod k => i ∉ S)) := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        exact (Finset.mem_filter.mp hi2).2 (Finset.mem_filter.mp hi1).2
      have hunion : Finset.univ.filter (fun i : ZMod k => i ∈ S) ∪ Finset.univ.filter (fun i : ZMod k => i ∉ S) = Finset.univ := by
        ext i; simp [em]
      have hadd := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, ZMod.card, h1] at hadd; omega
    rw [h1, h2]
  rw [heval] at hsum
  have hS_le_k : S.card ≤ k := by omega
  have hSq : (S.card : ℚ) ≤ 25 := by exact_mod_cast hScard
  have hsubq : ((k - S.card : ℕ) : ℚ) = (k : ℚ) - (S.card : ℚ) := Nat.cast_sub hS_le_k
  rw [hsubq] at hsum
  rcases hk40 with rfl | rfl <;> norm_num at hsum <;> linarith

private lemma faceCharge_pos_31_39 [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hmax : ∀ d, faceSize r d ≤ 105)
    (hk : ∀ v, 0 < curvature r v)
    (a : G.Dart) (k : ℕ) (hka : faceSize r a = k) (hk1 : 31 ≤ k) (hk2 : k ≤ 39)
    (hex : ∃ i0 : ZMod k, directCharge r (dartF r a k i0) < 0) :
    0 < faceCharge r a := by
  have hk0 : 0 < k := by omega
  have : NeZero k := ⟨by omega⟩
  have hk12 : 12 ≤ k := by omega
  have hkinL : inL k = true := by unfold inL; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; first | (right; exact ⟨hk1, by omega⟩) | (left; right; exact ⟨hk1, hk2⟩)
  rw [faceCharge_eq_zmod_sum r a k hka hk0]
  let P : ZMod k → ℚ := fun i =>
    if sideSize r a k (i - 1) = 3 ∧ sideSize r a k i = 7 then 1 / 125
    else if sideSize r a k (i - 1) = 3 ∧ sideSize r a k i ≠ 7 then -1 / 125
    else 0
  rw [zmod_sum_potential _ P]
  have hside_le7 : ∀ i : ZMod k, sideSize r a k (i - 1) = 7 → sideSize r a k i = 3 := by
    intro i h7
    rcases dart_ge12_sides_spec r hr hmin hf hmax hk a k hka hk12 i with ⟨_, h3, _, _⟩ | ⟨_, hp, hcv⟩
    · omega
    · by_contra hne3
      have hge4 : 4 ≤ sideSize r a k i := by have := hf (dartF r a k i).symm; change 3 ≤ sideSize r a k i at this; omega
      have hpos : 0 < listCurv (fvec r (dartF r a k i).fst) := by rw [← curvature_eq_listCurv]; exact hk _
      rw [hcv, h7] at hpos
      have h1 := inv_le_inv_of_le (by omega : 0 < 4) hge4
      have h2 := inv_le_inv_of_le (by omega : 0 < 31) hk1
      norm_num at h1 h2; linarith
  have hside_le7' : ∀ i : ZMod k, sideSize r a k i = 7 → sideSize r a k (i - 1) = 3 := by
    intro i h7
    rcases dart_ge12_sides_spec r hr hmin hf hmax hk a k hka hk12 i with ⟨_, _, h3, _⟩ | ⟨_, hp, hcv⟩
    · omega
    · by_contra hne3
      have hge4 : 4 ≤ sideSize r a k (i - 1) := by have := hf (dartF r a k (i - 1)).symm; change 3 ≤ sideSize r a k (i - 1) at this; omega
      have hpos : 0 < listCurv (fvec r (dartF r a k i).fst) := by rw [← curvature_eq_listCurv]; exact hk _
      rw [hcv, h7] at hpos
      have h1 := inv_le_inv_of_le (by omega : 0 < 4) hge4
      have h2 := inv_le_inv_of_le (by omega : 0 < 31) hk1
      norm_num at h1 h2; linarith
  have hdir_bound : ∀ i : ZMod k,
      (if sideSize r a k (i - 1) = 7 ∨ sideSize r a k i = 7 then -1 / 130 else 22 / 1365) ≤ directCharge r (dartF r a k i) := by
    intro i
    unfold directCharge; rw [faceSize_dartF hka i]
    set L := fvec r (dartF r a k i).fst
    have hLs : L.Pairwise (· ≤ ·) := fvec_sorted r (dartF r a k i).fst
    have hlen : L.length = 3 ∨ L.length = 4 ∨ L.length = 5 := by
      rw [fvec_length]; have := hmin (dartF r a k i).fst; have := deg_le_five r hf hk (dartF r a k i).fst; omega
    have hge : ∀ x ∈ L, 3 ≤ x := fun x hx => by
      obtain ⟨d, _, rfl⟩ := (fvec_mem_iff r _ x).mp hx; exact hf d
    have hpos : 0 < listCurv L := by rw [← curvature_eq_listCurv]; exact hk _
    have hmem : k ∈ L := (fvec_mem_iff r _ k).mpr ⟨dartF r a k i, rfl, faceSize_dartF hka i⟩
    have hkinv : (1 / 39 : ℚ) ≤ (k : ℚ)⁻¹ := by simpa using inv_le_inv_of_le (by omega : 0 < k) hk2
    rcases directVal_ge12_formula hLs hlen hge hpos hk12 hkinL hmem with
      ⟨_, h17, _⟩ | ⟨_, h19, _⟩ | ⟨h35, hdv⟩ | hdv
    · omega
    · omega
    · split_ifs
      · rw [hdv]; norm_num; linarith
      · rw [hdv]; norm_num; linarith
    · rw [hdv]
      rcases dart_ge12_sides_spec r hr hmin hf hmax hk a k hka hk12 i with ⟨_, hs1, hs2, hfv⟩ | ⟨_, _, hcv⟩
      · change L = _ at hfv; rw [hfv]; unfold listCurv; simp; split_ifs <;> linarith
      · change listCurv L = _ at hcv; rw [hcv]
        by_cases h7 : sideSize r a k (i - 1) = 7 ∨ sideSize r a k i = 7
        · rw [if_pos h7]
          rcases h7 with h7l | h7r
          · rw [h7l, hside_le7 i h7l]; norm_num; linarith
          · rw [h7r, hside_le7' i h7r]; norm_num; linarith
        · rw [if_neg h7]
          have h1ne : sideSize r a k (i - 1) ≠ 7 := fun h => h7 (Or.inl h)
          have h2ne : sideSize r a k i ≠ 7 := fun h => h7 (Or.inr h)
          have hs1_3 : 3 ≤ sideSize r a k (i - 1) := hf _
          have hs2_3 : 3 ≤ sideSize r a k i := hf _
          have hinv0 : (0 : ℚ) ≤ -1 / 2 + (sideSize r a k (i - 1) : ℚ)⁻¹ + (sideSize r a k i : ℚ)⁻¹ := by
            by_cases h1 : sideSize r a k (i - 1) = 3
            · rw [h1]
              have h2_le6 : sideSize r a k i ≤ 6 := by
                by_contra h; have h8 : 8 ≤ sideSize r a k i := by omega
                rw [hcv, h1] at hpos
                have ha1 := inv_le_inv_of_le (by omega : 0 < 8) h8
                have ha2 := inv_le_inv_of_le (by omega : 0 < 31) hk1
                norm_num at ha1 ha2; linarith
              have := inv_le_inv_of_le (sideSize_pos r hf a k i) h2_le6
              norm_num at this; linarith
            · by_cases h2 : sideSize r a k i = 3
              · rw [h2]
                have h1_le6 : sideSize r a k (i - 1) ≤ 6 := by
                  by_contra h; have h8 : 8 ≤ sideSize r a k (i - 1) := by omega
                  rw [hcv, h2] at hpos
                  have ha1 := inv_le_inv_of_le (by omega : 0 < 8) h8
                  have ha2 := inv_le_inv_of_le (by omega : 0 < 31) hk1
                  norm_num at ha1 ha2; linarith
                have := inv_le_inv_of_le (sideSize_pos r hf a k (i - 1)) h1_le6
                norm_num at this; linarith
              · have h1_eq4 : sideSize r a k (i - 1) = 4 := by
                  by_contra h; have h5 : 5 ≤ sideSize r a k (i - 1) := by omega
                  have h4 : 4 ≤ sideSize r a k i := by omega
                  rw [hcv] at hpos
                  have ha1 := inv_le_inv_of_le (by omega : 0 < 5) h5
                  have ha2 := inv_le_inv_of_le (by omega : 0 < 4) h4
                  have ha3 := inv_le_inv_of_le (by omega : 0 < 31) hk1
                  norm_num at ha1 ha2 ha3; linarith
                have h2_eq4 : sideSize r a k i = 4 := by
                  by_contra h; have h5 : 5 ≤ sideSize r a k i := by omega
                  rw [hcv, h1_eq4] at hpos
                  have ha2 := inv_le_inv_of_le (by omega : 0 < 5) h5
                  have ha3 := inv_le_inv_of_le (by omega : 0 < 31) hk1
                  norm_num at ha2 ha3; linarith
                rw [h1_eq4, h2_eq4]; norm_num
          linarith
  have hstep : ∀ i : ZMod k,
      0 < dartContrib r (dartF r a k i) + P i - P (i + 1) := by
    intro i
    have hd := hdir_bound i
    have hin : 0 ≤ inTriCharge r (dartF r a k i) := inTriCharge_nonneg r _
    unfold dartContrib
    by_cases h1 : sideSize r a k (i - 1) = 7
    · have h2 : sideSize r a k i = 3 := hside_le7 i h1
      rw [if_pos (Or.inl h1)] at hd
      have hPi : P i = 0 := by simp [P, h1]
      by_cases h3 : sideSize r a k (i + 1) = 7
      · have hPi1 : P (i + 1) = 1 / 125 := by simp [P, h2, h3]
        have hab := apex_3bb_bonus r hr hmin hf hmax hk a k hka hk12 i 7 (Or.inl rfl) h1 h2 h3
        unfold listCurv at hab; simp at hab
        rw [hPi, hPi1, hab]; norm_num; linarith
      · have hPi1 : P (i + 1) = -1 / 125 := by simp [P, h2, h3]
        rw [hPi, hPi1]; linarith
    · by_cases h2 : sideSize r a k i = 7
      · have h1' : sideSize r a k (i - 1) = 3 := hside_le7' i h2
        rw [if_pos (Or.inr h2)] at hd
        have hPi : P i = 1 / 125 := by simp [P, h1', h2]
        have hPi1 : P (i + 1) = 0 := by simp [P, h2]
        rw [hPi, hPi1]; linarith
      · rw [if_neg (by tauto)] at hd
        have hPi : -1 / 125 ≤ P i := by simp only [P]; split_ifs <;> norm_num
        have hPi1 : P (i + 1) ≤ 1 / 125 := by simp only [P]; split_ifs <;> norm_num
        linarith
  exact Finset.sum_pos (fun i _ => hstep i) Finset.univ_nonempty

private lemma faceCharge_pos_20_23 [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hmax : ∀ d, faceSize r d ≤ 105)
    (hk : ∀ v, 0 < curvature r v)
    (a : G.Dart) (k : ℕ) (hka : faceSize r a = k) (hk1 : 20 ≤ k) (hk2 : k ≤ 23) :
    0 < faceCharge r a := by
  have hk0 : 0 < k := by omega
  have : NeZero k := ⟨by omega⟩
  have hk12 : 12 ≤ k := by omega
  have hkinL : inL k = true := by unfold inL; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; first | (right; exact ⟨hk1, by omega⟩) | (left; right; exact ⟨hk1, hk2⟩)
  rw [faceCharge_eq_zmod_sum r a k hka hk0]
  let P : ZMod k → ℚ := fun i =>
    if sideSize r a k (i - 1) = 3 ∧ sideSize r a k i = 8 then 1 / 110
    else if sideSize r a k (i - 1) = 3 ∧ sideSize r a k i ≠ 8 then -1 / 120
    else 0
  rw [zmod_sum_potential _ P]
  have hside_8 : ∀ i : ZMod k, sideSize r a k (i - 1) = 8 → sideSize r a k i = 3 := by
    intro i h8
    rcases dart_ge12_sides_spec r hr hmin hf hmax hk a k hka hk12 i with ⟨_, h3, _, _⟩ | ⟨_, _, hcv⟩
    · omega
    · by_contra hne3
      have hge4 : 4 ≤ sideSize r a k i := by have := hf (dartF r a k i).symm; change 3 ≤ sideSize r a k i at this; omega
      have hpos : 0 < listCurv (fvec r (dartF r a k i).fst) := by rw [← curvature_eq_listCurv]; exact hk _
      rw [hcv, h8] at hpos
      have h1 := inv_le_inv_of_le (by omega : 0 < 4) hge4
      have h2 := inv_le_inv_of_le (by omega : 0 < 20) hk1
      norm_num at h1 h2; linarith
  have hside_8' : ∀ i : ZMod k, sideSize r a k i = 8 → sideSize r a k (i - 1) = 3 := by
    intro i h8
    rcases dart_ge12_sides_spec r hr hmin hf hmax hk a k hka hk12 i with ⟨_, _, h3, _⟩ | ⟨_, _, hcv⟩
    · omega
    · by_contra hne3
      have hge4 : 4 ≤ sideSize r a k (i - 1) := by have := hf (dartF r a k (i - 1)).symm; change 3 ≤ sideSize r a k (i - 1) at this; omega
      have hpos : 0 < listCurv (fvec r (dartF r a k i).fst) := by rw [← curvature_eq_listCurv]; exact hk _
      rw [hcv, h8] at hpos
      have h1 := inv_le_inv_of_le (by omega : 0 < 4) hge4
      have h2 := inv_le_inv_of_le (by omega : 0 < 20) hk1
      norm_num at h1 h2; linarith
  have hdir_bound : ∀ i : ZMod k,
      (if sideSize r a k (i - 1) = 8 ∨ sideSize r a k i = 8 then -149 / 19320
       else if sideSize r a k (i - 1) = 3 ∧ sideSize r a k i = 3 then 82 / 2415
       else if sideSize r a k (i - 1) ≠ 3 ∧ sideSize r a k i ≠ 3 then 82 / 2415
       else 7 / 690) ≤ directCharge r (dartF r a k i) := by
    intro i
    unfold directCharge; rw [faceSize_dartF hka i]
    set L := fvec r (dartF r a k i).fst
    have hLs : L.Pairwise (· ≤ ·) := fvec_sorted r (dartF r a k i).fst
    have hlen : L.length = 3 ∨ L.length = 4 ∨ L.length = 5 := by
      rw [fvec_length]; have := hmin (dartF r a k i).fst; have := deg_le_five r hf hk (dartF r a k i).fst; omega
    have hge : ∀ x ∈ L, 3 ≤ x := fun x hx => by
      obtain ⟨d, _, rfl⟩ := (fvec_mem_iff r _ x).mp hx; exact hf d
    have hpos : 0 < listCurv L := by rw [← curvature_eq_listCurv]; exact hk _
    have hmem : k ∈ L := (fvec_mem_iff r _ k).mpr ⟨dartF r a k i, rfl, faceSize_dartF hka i⟩
    have hkinv : (1 / 23 : ℚ) ≤ (k : ℚ)⁻¹ := by simpa using inv_le_inv_of_le (by omega : 0 < k) hk2
    rcases directVal_ge12_formula hLs hlen hge hpos hk12 hkinL hmem with
      ⟨_, h17, _⟩ | ⟨_, h19, _⟩ | ⟨h35, hdv⟩ | hdv
    · omega
    · omega
    · rw [hdv]
      have hne33 : ¬ (sideSize r a k (i - 1) = 3 ∧ sideSize r a k i = 3) := by
        rintro ⟨h1, h2⟩
        rcases dart_ge12_sides_spec r hr hmin hf hmax hk a k hka hk12 i with ⟨_, _, _, hfv⟩ | ⟨_, hp, _⟩
        · change L = _ at hfv; rw [h35] at hfv; simp at hfv
        · change L.Perm _ at hp; rw [h1, h2, h35] at hp
          have hc := hp.count_eq (a := 5); simp [show k ≠ 5 by omega] at hc
      have hne_both : ¬ (sideSize r a k (i - 1) ≠ 3 ∧ sideSize r a k i ≠ 3) := by
        rintro ⟨h1, h2⟩
        rcases dart_ge12_sides_spec r hr hmin hf hmax hk a k hka hk12 i with ⟨_, h3, _, _⟩ | ⟨_, hp, _⟩
        · exact h1 h3
        · change L.Perm _ at hp; rw [h35] at hp
          have h3m : 3 ∈ [sideSize r a k (i - 1), sideSize r a k i, k] := hp.mem_iff.mp (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h3m
          rcases h3m with h | h | h <;> omega
      by_cases h_a : sideSize r a k (i - 1) = 8 ∨ sideSize r a k i = 8
      · rw [if_pos h_a]; norm_num; linarith
      · rw [if_neg h_a, if_neg hne33, if_neg hne_both]; norm_num; linarith
    · rw [hdv]
      rcases dart_ge12_sides_spec r hr hmin hf hmax hk a k hka hk12 i with ⟨_, hs1, hs2, hfv⟩ | ⟨_, _, hcv⟩
      · change L = _ at hfv; rw [hfv]; unfold listCurv; simp; rw [if_neg (by omega), if_pos ⟨hs1, hs2⟩]; linarith
      · change listCurv L = _ at hcv; rw [hcv]
        by_cases h8 : sideSize r a k (i - 1) = 8 ∨ sideSize r a k i = 8
        · rw [if_pos h8]
          rcases h8 with h8l | h8r
          · rw [h8l, hside_8 i h8l]; norm_num; linarith
          · rw [h8r, hside_8' i h8r]; norm_num; linarith
        · rw [if_neg h8]
          have h1ne : sideSize r a k (i - 1) ≠ 8 := fun h => h8 (Or.inl h)
          have h2ne : sideSize r a k i ≠ 8 := fun h => h8 (Or.inr h)
          by_cases h33 : sideSize r a k (i - 1) = 3 ∧ sideSize r a k i = 3
          · rw [if_pos h33, h33.1, h33.2]; norm_num; linarith
          · rw [if_neg h33]
            by_cases hnn : sideSize r a k (i - 1) ≠ 3 ∧ sideSize r a k i ≠ 3
            · rw [if_pos hnn]
              have hs1_3 : 3 ≤ sideSize r a k (i - 1) := hf _; have hs2_3 : 3 ≤ sideSize r a k i := hf _
              have h1_4 : sideSize r a k (i - 1) = 4 := by
                by_contra h; have h5 : 5 ≤ sideSize r a k (i - 1) := by omega
                have h4 : 4 ≤ sideSize r a k i := by omega
                rw [hcv] at hpos
                have ha1 := inv_le_inv_of_le (by omega : 0 < 5) h5
                have ha2 := inv_le_inv_of_le (by omega : 0 < 4) h4
                have ha3 := inv_le_inv_of_le (by omega : 0 < 20) hk1
                norm_num at ha1 ha2 ha3; linarith
              have h2_4 : sideSize r a k i = 4 := by
                by_contra h; have h5 : 5 ≤ sideSize r a k i := by omega
                rw [hcv, h1_4] at hpos
                have ha2 := inv_le_inv_of_le (by omega : 0 < 5) h5
                have ha3 := inv_le_inv_of_le (by omega : 0 < 20) hk1
                norm_num at ha2 ha3; linarith
              rw [h1_4, h2_4]; norm_num; linarith
            · rw [if_neg hnn]
              have h3_or : sideSize r a k (i - 1) = 3 ∨ sideSize r a k i = 3 := by tauto
              rcases h3_or with h1 | h2
              · have h2_le7 : sideSize r a k i ≤ 7 := by
                  by_contra h; have h9 : 9 ≤ sideSize r a k i := by omega
                  rw [hcv, h1] at hpos
                  have ha1 := inv_le_inv_of_le (by omega : 0 < 9) h9
                  have ha2 := inv_le_inv_of_le (by omega : 0 < 20) hk1
                  norm_num at ha1 ha2; linarith
                have := inv_le_inv_of_le (sideSize_pos r hf a k i) h2_le7
                rw [h1]; norm_num at this; linarith
              · have h1_le7 : sideSize r a k (i - 1) ≤ 7 := by
                  by_contra h; have h9 : 9 ≤ sideSize r a k (i - 1) := by omega
                  rw [hcv, h2] at hpos
                  have ha1 := inv_le_inv_of_le (by omega : 0 < 9) h9
                  have ha2 := inv_le_inv_of_le (by omega : 0 < 20) hk1
                  norm_num at ha1 ha2; linarith
                have := inv_le_inv_of_le (sideSize_pos r hf a k (i - 1)) h1_le7
                rw [h2]; norm_num at this; linarith
  have hstep : ∀ i : ZMod k, 0 < dartContrib r (dartF r a k i) + P i - P (i + 1) := by
    intro i
    have hd := hdir_bound i
    have hin : 0 ≤ inTriCharge r (dartF r a k i) := inTriCharge_nonneg r _
    unfold dartContrib
    by_cases h1 : sideSize r a k (i - 1) = 8
    · have h2 : sideSize r a k i = 3 := hside_8 i h1
      rw [if_pos (Or.inl h1)] at hd
      have hPi : P i = 0 := by simp [P, h1]
      by_cases h3 : sideSize r a k (i + 1) = 8
      · have hPi1 : P (i + 1) = 1 / 110 := by simp [P, h2, h3]
        have hab := apex_3bb_bonus r hr hmin hf hmax hk a k hka hk12 i 8 (Or.inr (Or.inl rfl)) h1 h2 h3
        unfold listCurv at hab; simp at hab
        rw [hPi, hPi1, hab]; norm_num; linarith
      · have hPi1 : P (i + 1) = -1 / 120 := by simp [P, h2, h3]
        rw [hPi, hPi1]; linarith
    · by_cases h2 : sideSize r a k i = 8
      · have h1' : sideSize r a k (i - 1) = 3 := hside_8' i h2
        rw [if_pos (Or.inr h2)] at hd
        have hPi : P i = 1 / 110 := by simp [P, h1', h2]
        have hPi1 : P (i + 1) = 0 := by simp [P, h2]
        rw [hPi, hPi1]; linarith
      · rw [if_neg (by tauto)] at hd
        by_cases h33 : sideSize r a k (i - 1) = 3 ∧ sideSize r a k i = 3
        · rw [if_pos h33] at hd
          have hPi : P i = -1 / 120 := by simp [P, h33.1, h33.2]
          have hPi1 : P (i + 1) ≤ 1 / 110 := by simp only [P]; split_ifs <;> norm_num
          rw [hPi]; linarith
        · rw [if_neg h33] at hd
          by_cases hnn : sideSize r a k (i - 1) ≠ 3 ∧ sideSize r a k i ≠ 3
          · rw [if_pos hnn] at hd
            have hPi : P i = 0 := by simp [P, hnn.1]
            have hPi1 : P (i + 1) = 0 := by simp [P, hnn.2]
            rw [hPi, hPi1]; linarith
          · rw [if_neg hnn] at hd
            by_cases h1_3 : sideSize r a k (i - 1) = 3
            · have h2_ne3 : sideSize r a k i ≠ 3 := fun h => h33 ⟨h1_3, h⟩
              have hPi : P i = -1 / 120 := by simp [P, h1_3, h2]
              have hPi1 : P (i + 1) = 0 := by simp [P, h2_ne3]
              rw [hPi, hPi1]; linarith
            · have h2_3 : sideSize r a k i = 3 := by tauto
              have hPi : P i = 0 := by simp [P, h1_3]
              have hPi1 : P (i + 1) ≤ 1 / 110 := by simp only [P]; split_ifs <;> norm_num
              rw [hPi]; linarith
  exact Finset.sum_pos (fun i _ => hstep i) Finset.univ_nonempty

private lemma dir_bound_16_17 [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hmax : ∀ d, faceSize r d ≤ 105)
    (hk : ∀ v, 0 < curvature r v)
    (a : G.Dart) (k : ℕ) (hka : faceSize r a = k) (hk16 : k = 16 ∨ k = 17) [NeZero k]
    (hside_9 : ∀ i : ZMod k, sideSize r a k (i - 1) = 9 → sideSize r a k i = 3)
    (hside_9' : ∀ i : ZMod k, sideSize r a k i = 9 → sideSize r a k (i - 1) = 3)
    (i : ZMod k) :
    (if sideSize r a k (i - 1) = 9 ∨ sideSize r a k i = 9 then -67 / 10710
     else if sideSize r a k (i - 1) = 3 ∧ sideSize r a k i = 3 then 88 / 1785
     else if sideSize r a k (i - 1) ≠ 3 ∧ sideSize r a k i ≠ 3 then 0
     else 109 / 14280) ≤ directCharge r (dartF r a k i) := by
  have hk12 : 12 ≤ k := by omega
  have hkinL : inL k = true := by rcases hk16 with rfl | rfl <;> decide
  unfold directCharge; rw [faceSize_dartF hka i]
  set L := fvec r (dartF r a k i).fst
  have hLs : L.Pairwise (· ≤ ·) := fvec_sorted r (dartF r a k i).fst
  have hlen : L.length = 3 ∨ L.length = 4 ∨ L.length = 5 := by
    rw [fvec_length]; have := hmin (dartF r a k i).fst; have := deg_le_five r hf hk (dartF r a k i).fst; omega
  have hge : ∀ x ∈ L, 3 ≤ x := fun x hx => by
    obtain ⟨d, _, rfl⟩ := (fvec_mem_iff r _ x).mp hx; exact hf d
  have hpos : 0 < listCurv L := by rw [← curvature_eq_listCurv]; exact hk _
  have hmem : k ∈ L := (fvec_mem_iff r _ k).mpr ⟨dartF r a k i, rfl, faceSize_dartF hka i⟩
  have hkinv : (1 / 17 : ℚ) ≤ (k : ℚ)⁻¹ := by simpa using inv_le_inv_of_le (by omega : 0 < k) (by omega : k ≤ 17)
  rcases directVal_ge12_formula hLs hlen hge hpos hk12 hkinL hmem with
    ⟨h45, _, hdv⟩ | ⟨_, h19, _⟩ | ⟨h35, hdv⟩ | hdv
  · rw [hdv]
    have hnn : sideSize r a k (i - 1) ≠ 3 ∧ sideSize r a k i ≠ 3 ∧ sideSize r a k (i - 1) ≠ 9 ∧ sideSize r a k i ≠ 9 := by
      rcases dart_ge12_sides_spec r hr hmin hf hmax hk a k hka hk12 i with ⟨_, _, _, hfv⟩ | ⟨_, hp, _⟩
      · change L = _ at hfv; rw [h45] at hfv; simp at hfv
      · change L.Perm _ at hp; rw [h45] at hp
        have h1m : sideSize r a k (i - 1) ∈ ([4, 5, 17] : List ℕ) := hp.mem_iff.mpr (by simp)
        have h2m : sideSize r a k i ∈ ([4, 5, 17] : List ℕ) := hp.mem_iff.mpr (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1m h2m
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (rcases h1m with h | h | h <;> rcases h2m with h' | h' | h' <;> omega)
    rw [if_neg (by omega), if_neg (by omega), if_pos ⟨hnn.1, hnn.2.1⟩]
  · omega
  · rw [hdv]
    have hne33 : ¬ (sideSize r a k (i - 1) = 3 ∧ sideSize r a k i = 3) := by
      rintro ⟨h1, h2⟩
      rcases dart_ge12_sides_spec r hr hmin hf hmax hk a k hka hk12 i with ⟨_, _, _, hfv⟩ | ⟨_, hp, _⟩
      · change L = _ at hfv; rw [h35] at hfv; simp at hfv
      · change L.Perm _ at hp; rw [h1, h2, h35] at hp; have hc := hp.count_eq (a := 5); simp [show k ≠ 5 by omega] at hc
    by_cases h_a : sideSize r a k (i - 1) = 9 ∨ sideSize r a k i = 9
    · rw [if_pos h_a]; norm_num; linarith
    · rw [if_neg h_a, if_neg hne33]
      by_cases h_c : sideSize r a k (i - 1) ≠ 3 ∧ sideSize r a k i ≠ 3
      · rw [if_pos h_c]; norm_num; linarith
      · rw [if_neg h_c]; norm_num; linarith
  · rw [hdv]
    rcases dart_ge12_sides_spec r hr hmin hf hmax hk a k hka hk12 i with ⟨_, hs1, hs2, hfv⟩ | ⟨_, _, hcv⟩
    · change L = _ at hfv; rw [hfv]; unfold listCurv; simp; rw [if_neg (by omega), if_pos ⟨hs1, hs2⟩]; linarith
    · change listCurv L = _ at hcv; rw [hcv]
      by_cases h9 : sideSize r a k (i - 1) = 9 ∨ sideSize r a k i = 9
      · rw [if_pos h9]
        rcases h9 with h9l | h9r
        · rw [h9l, hside_9 i h9l]; norm_num; linarith
        · rw [h9r, hside_9' i h9r]; norm_num; linarith
      · rw [if_neg h9]
        have h1ne : sideSize r a k (i - 1) ≠ 9 := fun h => h9 (Or.inl h)
        have h2ne : sideSize r a k i ≠ 9 := fun h => h9 (Or.inr h)
        by_cases h33 : sideSize r a k (i - 1) = 3 ∧ sideSize r a k i = 3
        · rw [if_pos h33, h33.1, h33.2]; norm_num; linarith
        · rw [if_neg h33]
          by_cases hnn : sideSize r a k (i - 1) ≠ 3 ∧ sideSize r a k i ≠ 3
          · rw [if_pos hnn]
            have hs1_3 : 3 ≤ sideSize r a k (i - 1) := hf _; have hs2_3 : 3 ≤ sideSize r a k i := hf _
            have hinv45 : (1 / 4 : ℚ) + 1 / 5 ≤ (sideSize r a k (i - 1) : ℚ)⁻¹ + (sideSize r a k i : ℚ)⁻¹ := by
              have ha_le4 : sideSize r a k (i - 1) ≤ 4 ∨ sideSize r a k i ≤ 4 := by
                by_contra h; push Not at h
                rw [hcv] at hpos
                have ha1 := inv_le_inv_of_le (by omega : 0 < 5) (by omega : 5 ≤ sideSize r a k (i - 1))
                have ha2 := inv_le_inv_of_le (by omega : 0 < 5) (by omega : 5 ≤ sideSize r a k i)
                have ha3 := inv_le_inv_of_le (by omega : 0 < 16) (by omega : 16 ≤ k)
                norm_num at ha1 ha2 ha3; linarith
              rcases ha_le4 with h1 | h2
              · have h1_4 : sideSize r a k (i - 1) = 4 := by omega
                have h2_le5 : sideSize r a k i ≤ 5 := by
                  by_contra h; have h6 : 6 ≤ sideSize r a k i := by omega
                  rw [hcv, h1_4] at hpos
                  have ha2 := inv_le_inv_of_le (by omega : 0 < 6) h6
                  have ha3 := inv_le_inv_of_le (by omega : 0 < 16) (by omega : 16 ≤ k)
                  norm_num at ha2 ha3; linarith
                have := inv_le_inv_of_le (sideSize_pos r hf a k i) h2_le5
                rw [h1_4]; norm_num at this; linarith
              · have h2_4 : sideSize r a k i = 4 := by omega
                have h1_le5 : sideSize r a k (i - 1) ≤ 5 := by
                  by_contra h; have h6 : 6 ≤ sideSize r a k (i - 1) := by omega
                  rw [hcv, h2_4] at hpos
                  have ha1 := inv_le_inv_of_le (by omega : 0 < 6) h6
                  have ha3 := inv_le_inv_of_le (by omega : 0 < 16) (by omega : 16 ≤ k)
                  norm_num at ha1 ha3; linarith
                have := inv_le_inv_of_le (sideSize_pos r hf a k (i - 1)) h1_le5
                rw [h2_4]; norm_num at this; linarith
            -- Note: [4,5,17] was already handled above, so if (4,5) then k = 16!
            rcases hk16 with rfl | rfl
            · norm_num; linarith
            · have hne45 : ¬ ((sideSize r a 17 (i - 1) = 4 ∧ sideSize r a 17 i = 5) ∨ (sideSize r a 17 (i - 1) = 5 ∧ sideSize r a 17 i = 4)) := by
                rintro (⟨ha4, hb5⟩ | ⟨ha5, hb4⟩)
                · rcases dart_ge12_sides_spec r hr hmin hf hmax hk a 17 hka hk12 i with ⟨_, h3, _, _⟩ | ⟨_, hp, _⟩
                  · omega
                  · change L.Perm _ at hp; rw [ha4, hb5] at hp
                    have heq : L = [4, 5, 17] := list_eq_of_sorted_perm hLs (by decide) hp
                    rw [heq] at hdv; unfold directVal dartW listCurv at hdv; norm_num at hdv
                · rcases dart_ge12_sides_spec r hr hmin hf hmax hk a 17 hka hk12 i with ⟨_, h3, _, _⟩ | ⟨_, hp, _⟩
                  · omega
                  · change L.Perm _ at hp; rw [ha5, hb4] at hp
                    have heq : L = [4, 5, 17] := list_eq_of_sorted_perm hLs (by decide) (hp.trans perm3_sort.2.2.2.2)
                    rw [heq] at hdv; unfold directVal dartW listCurv at hdv; norm_num at hdv
              have h44 : sideSize r a 17 (i - 1) = 4 ∧ sideSize r a 17 i = 4 := by
                have hle4 : sideSize r a 17 (i - 1) ≤ 4 ∨ sideSize r a 17 i ≤ 4 := by
                  by_contra h; push Not at h
                  rw [hcv] at hpos
                  have ha1 := inv_le_inv_of_le (by omega : 0 < 5) (by omega : 5 ≤ sideSize r a 17 (i - 1))
                  have ha2 := inv_le_inv_of_le (by omega : 0 < 5) (by omega : 5 ≤ sideSize r a 17 i)
                  norm_num at ha1 ha2; linarith
                rcases hle4 with h1 | h2
                · have h1_4 : sideSize r a 17 (i - 1) = 4 := by omega
                  have h2_le5 : sideSize r a 17 i ≤ 5 := by
                    by_contra h; have h6 : 6 ≤ sideSize r a 17 i := by omega
                    rw [hcv, h1_4] at hpos
                    have ha2 := inv_le_inv_of_le (by omega : 0 < 6) h6; norm_num at ha2; linarith
                  omega
                · have h2_4 : sideSize r a 17 i = 4 := by omega
                  have h1_le5 : sideSize r a 17 (i - 1) ≤ 5 := by
                    by_contra h; have h6 : 6 ≤ sideSize r a 17 (i - 1) := by omega
                    rw [hcv, h2_4] at hpos
                    have ha1 := inv_le_inv_of_le (by omega : 0 < 6) h6; norm_num at ha1; linarith
                  omega
              rw [h44.1, h44.2]; norm_num
          · rw [if_neg hnn]
            have h3_or : sideSize r a k (i - 1) = 3 ∨ sideSize r a k i = 3 := by tauto
            rcases h3_or with h1 | h2
            · have h2_le8 : sideSize r a k i ≤ 8 := by
                by_contra h; have h10 : 10 ≤ sideSize r a k i := by omega
                rw [hcv, h1] at hpos
                have ha1 := inv_le_inv_of_le (by omega : 0 < 10) h10
                have ha2 := inv_le_inv_of_le (by omega : 0 < 16) (by omega : 16 ≤ k)
                norm_num at ha1 ha2; linarith
              have := inv_le_inv_of_le (sideSize_pos r hf a k i) h2_le8
              rw [h1]; norm_num at this; linarith
            · have h1_le8 : sideSize r a k (i - 1) ≤ 8 := by
                by_contra h; have h10 : 10 ≤ sideSize r a k (i - 1) := by omega
                rw [hcv, h2] at hpos
                have ha1 := inv_le_inv_of_le (by omega : 0 < 10) h10
                have ha2 := inv_le_inv_of_le (by omega : 0 < 16) (by omega : 16 ≤ k)
                norm_num at ha1 ha2; linarith
              have := inv_le_inv_of_le (sideSize_pos r hf a k (i - 1)) h1_le8
              rw [h2]; norm_num at this; linarith

private lemma faceCharge_pos_16_17 [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hmax : ∀ d, faceSize r d ≤ 105)
    (hk : ∀ v, 0 < curvature r v)
    (a : G.Dart) (k : ℕ) (hka : faceSize r a = k) (hk16 : k = 16 ∨ k = 17)
    (hex : ∃ i0 : ZMod k, directCharge r (dartF r a k i0) < 0) :
    0 < faceCharge r a := by
  have hk0 : 0 < k := by omega
  have : NeZero k := ⟨by omega⟩
  have hk12 : 12 ≤ k := by omega
  have hkinL : inL k = true := by rcases hk16 with rfl | rfl <;> decide
  rw [faceCharge_eq_zmod_sum r a k hka hk0]
  let P : ZMod k → ℚ := fun i =>
    if sideSize r a k (i - 1) = 3 ∧ sideSize r a k i = 9 then 1 / 140
    else if sideSize r a k (i - 1) = 3 ∧ sideSize r a k i ≠ 9 then -1 / 150
    else 0
  rw [zmod_sum_potential _ P]
  have hside_9 : ∀ i : ZMod k, sideSize r a k (i - 1) = 9 → sideSize r a k i = 3 := by
    intro i h9
    rcases dart_ge12_sides_spec r hr hmin hf hmax hk a k hka hk12 i with ⟨_, h3, _, _⟩ | ⟨_, _, hcv⟩
    · omega
    · by_contra hne3
      have hge4 : 4 ≤ sideSize r a k i := by have := hf (dartF r a k i).symm; change 3 ≤ sideSize r a k i at this; omega
      have hpos : 0 < listCurv (fvec r (dartF r a k i).fst) := by rw [← curvature_eq_listCurv]; exact hk _
      rw [hcv, h9] at hpos
      have h1 := inv_le_inv_of_le (by omega : 0 < 4) hge4
      have h2 := inv_le_inv_of_le (by omega : 0 < 16) (by omega : 16 ≤ k)
      norm_num at h1 h2; linarith
  have hside_9' : ∀ i : ZMod k, sideSize r a k i = 9 → sideSize r a k (i - 1) = 3 := by
    intro i h9
    rcases dart_ge12_sides_spec r hr hmin hf hmax hk a k hka hk12 i with ⟨_, _, h3, _⟩ | ⟨_, _, hcv⟩
    · omega
    · by_contra hne3
      have hge4 : 4 ≤ sideSize r a k (i - 1) := by have := hf (dartF r a k (i - 1)).symm; change 3 ≤ sideSize r a k (i - 1) at this; omega
      have hpos : 0 < listCurv (fvec r (dartF r a k i).fst) := by rw [← curvature_eq_listCurv]; exact hk _
      rw [hcv, h9] at hpos
      have h1 := inv_le_inv_of_le (by omega : 0 < 4) hge4
      have h2 := inv_le_inv_of_le (by omega : 0 < 16) (by omega : 16 ≤ k)
      norm_num at h1 h2; linarith
  have hdir_bound := dir_bound_16_17 r hr hmin hf hmax hk a k hka hk16 hside_9 hside_9'
  have hstep : ∀ i : ZMod k, 0 ≤ dartContrib r (dartF r a k i) + P i - P (i + 1) := by
    intro i
    have hd := hdir_bound i
    have hin : 0 ≤ inTriCharge r (dartF r a k i) := inTriCharge_nonneg r _
    unfold dartContrib
    by_cases h1 : sideSize r a k (i - 1) = 9
    · have h2 : sideSize r a k i = 3 := hside_9 i h1
      rw [if_pos (Or.inl h1)] at hd
      have hPi : P i = 0 := by simp [P, h1]
      by_cases h3 : sideSize r a k (i + 1) = 9
      · have hPi1 : P (i + 1) = 1 / 140 := by simp [P, h2, h3]
        have hab := apex_3bb_bonus r hr hmin hf hmax hk a k hka hk12 i 9 (Or.inr (Or.inr (Or.inl rfl))) h1 h2 h3
        unfold listCurv at hab; simp at hab
        rw [hPi, hPi1, hab]; norm_num; linarith
      · have hPi1 : P (i + 1) = -1 / 150 := by simp [P, h2, h3]
        rw [hPi, hPi1]; linarith
    · by_cases h2 : sideSize r a k i = 9
      · have h1' : sideSize r a k (i - 1) = 3 := hside_9' i h2
        rw [if_pos (Or.inr h2)] at hd
        have hPi : P i = 1 / 140 := by simp [P, h1', h2]
        have hPi1 : P (i + 1) = 0 := by simp [P, h2]
        rw [hPi, hPi1]; linarith
      · rw [if_neg (by tauto)] at hd
        by_cases h33 : sideSize r a k (i - 1) = 3 ∧ sideSize r a k i = 3
        · rw [if_pos h33] at hd
          have hPi : P i = -1 / 150 := by simp [P, h33.1, h33.2]
          have hPi1 : P (i + 1) ≤ 1 / 140 := by simp only [P]; split_ifs <;> norm_num
          rw [hPi]; linarith
        · rw [if_neg h33] at hd
          by_cases hnn : sideSize r a k (i - 1) ≠ 3 ∧ sideSize r a k i ≠ 3
          · rw [if_pos hnn] at hd
            have hPi : P i = 0 := by simp [P, hnn.1]
            have hPi1 : P (i + 1) = 0 := by simp [P, hnn.2]
            rw [hPi, hPi1]; linarith
          · rw [if_neg hnn] at hd
            by_cases h1_3 : sideSize r a k (i - 1) = 3
            · have h2_ne3 : sideSize r a k i ≠ 3 := fun h => h33 ⟨h1_3, h⟩
              have hPi : P i = -1 / 150 := by simp [P, h1_3, h2]
              have hPi1 : P (i + 1) = 0 := by simp [P, h2_ne3]
              rw [hPi, hPi1]; linarith
            · have h2_3 : sideSize r a k i = 3 := by tauto
              have hPi : P i = 0 := by simp [P, h1_3]
              have hPi1 : P (i + 1) ≤ 1 / 140 := by simp only [P]; split_ifs <;> norm_num
              rw [hPi]; linarith
  obtain ⟨i0, hi0⟩ := hex
  have hi0_pos : 0 < dartContrib r (dartF r a k i0) + P i0 - P (i0 + 1) := by
    have hd := hdir_bound i0
    have h9 : sideSize r a k (i0 - 1) = 9 ∨ sideSize r a k i0 = 9 := by
      by_contra hno9
      rw [if_neg hno9] at hd
      split_ifs at hd <;> linarith
    have hin : 0 ≤ inTriCharge r (dartF r a k i0) := inTriCharge_nonneg r _
    unfold dartContrib
    rw [if_pos h9] at hd
    rcases h9 with h1 | h2
    · have h2 : sideSize r a k i0 = 3 := hside_9 i0 h1
      have hPi : P i0 = 0 := by simp [P, h1]
      by_cases h3 : sideSize r a k (i0 + 1) = 9
      · have hPi1 : P (i0 + 1) = 1 / 140 := by simp [P, h2, h3]
        have hab := apex_3bb_bonus r hr hmin hf hmax hk a k hka hk12 i0 9 (Or.inr (Or.inr (Or.inl rfl))) h1 h2 h3
        unfold listCurv at hab; simp at hab
        rw [hPi, hPi1, hab]; norm_num; linarith
      · have hPi1 : P (i0 + 1) = -1 / 150 := by simp [P, h2, h3]
        rw [hPi, hPi1]; linarith
    · have h1' : sideSize r a k (i0 - 1) = 3 := hside_9' i0 h2
      have hPi : P i0 = 1 / 140 := by simp [P, h1', h2]
      have hPi1 : P (i0 + 1) = 0 := by simp [P, h2]
      rw [hPi, hPi1]; linarith
  exact Finset.sum_pos' (fun i _ => hstep i) ⟨i0, Finset.mem_univ _, hi0_pos⟩

private lemma faceCharge_pos_14 [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hmax : ∀ d, faceSize r d ≤ 105)
    (hk : ∀ v, 0 < curvature r v)
    (a : G.Dart) (hka : faceSize r a = 14) :
    0 < faceCharge r a := by
  have hk12 : 12 ≤ 14 := by omega
  have hkinL : inL 14 = true := by decide
  rw [faceCharge_eq_zmod_sum r a 14 hka (by omega)]
  let P : ZMod 14 → ℚ := fun i =>
    if sideSize r a 14 (i - 1) = 3 ∧ sideSize r a 14 i = 10 then 1 / 180
    else if sideSize r a 14 (i - 1) = 3 ∧ sideSize r a 14 i ≠ 10 then -1 / 180
    else 0
  rw [zmod_sum_potential _ P]
  have hside_10 : ∀ i : ZMod 14, sideSize r a 14 (i - 1) = 10 → sideSize r a 14 i = 3 := by
    intro i h10
    rcases dart_ge12_sides_spec r hr hmin hf hmax hk a 14 hka hk12 i with ⟨_, h3, _, _⟩ | ⟨_, _, hcv⟩
    · omega
    · by_contra hne3
      have hge4 : 4 ≤ sideSize r a 14 i := by have := hf (dartF r a 14 i).symm; change 3 ≤ sideSize r a 14 i at this; omega
      have hpos : 0 < listCurv (fvec r (dartF r a 14 i).fst) := by rw [← curvature_eq_listCurv]; exact hk _
      rw [hcv, h10] at hpos
      have h1 := inv_le_inv_of_le (by omega : 0 < 4) hge4
      norm_num at h1; linarith
  have hside_10' : ∀ i : ZMod 14, sideSize r a 14 i = 10 → sideSize r a 14 (i - 1) = 3 := by
    intro i h10
    rcases dart_ge12_sides_spec r hr hmin hf hmax hk a 14 hka hk12 i with ⟨_, _, h3, _⟩ | ⟨_, _, hcv⟩
    · omega
    · by_contra hne3
      have hge4 : 4 ≤ sideSize r a 14 (i - 1) := by have := hf (dartF r a 14 (i - 1)).symm; change 3 ≤ sideSize r a 14 (i - 1) at this; omega
      have hpos : 0 < listCurv (fvec r (dartF r a 14 i).fst) := by rw [← curvature_eq_listCurv]; exact hk _
      rw [hcv, h10] at hpos
      have h1 := inv_le_inv_of_le (by omega : 0 < 4) hge4
      norm_num at h1; linarith
  have hdir_bound : ∀ i : ZMod 14,
      (if sideSize r a 14 (i - 1) = 10 ∨ sideSize r a 14 i = 10 then -1 / 210
       else if sideSize r a 14 (i - 1) = 3 ∧ sideSize r a 14 i = 3 then 13 / 210
       else if sideSize r a 14 (i - 1) ≠ 3 ∧ sideSize r a 14 i ≠ 3 then 1 / 84
       else 2 / 315) ≤ directCharge r (dartF r a 14 i) := by
    intro i
    unfold directCharge; rw [faceSize_dartF hka i]
    set L := fvec r (dartF r a 14 i).fst
    have hLs : L.Pairwise (· ≤ ·) := fvec_sorted r (dartF r a 14 i).fst
    have hlen : L.length = 3 ∨ L.length = 4 ∨ L.length = 5 := by
      rw [fvec_length]; have := hmin (dartF r a 14 i).fst; have := deg_le_five r hf hk (dartF r a 14 i).fst; omega
    have hge : ∀ x ∈ L, 3 ≤ x := fun x hx => by
      obtain ⟨d, _, rfl⟩ := (fvec_mem_iff r _ x).mp hx; exact hf d
    have hpos : 0 < listCurv L := by rw [← curvature_eq_listCurv]; exact hk _
    have hmem : 14 ∈ L := (fvec_mem_iff r _ 14).mpr ⟨dartF r a 14 i, rfl, faceSize_dartF hka i⟩
    rcases directVal_ge12_formula hLs hlen hge hpos hk12 hkinL hmem with
      ⟨_, h17, _⟩ | ⟨_, h19, _⟩ | ⟨h35, hdv⟩ | hdv
    · omega
    · omega
    · rw [hdv]
      have hne33 : ¬ (sideSize r a 14 (i - 1) = 3 ∧ sideSize r a 14 i = 3) := by
        rintro ⟨h1, h2⟩
        rcases dart_ge12_sides_spec r hr hmin hf hmax hk a 14 hka hk12 i with ⟨_, _, _, hfv⟩ | ⟨_, hp, _⟩
        · change L = _ at hfv; rw [h35] at hfv; simp at hfv
        · change L.Perm _ at hp; rw [h1, h2, h35] at hp; have hc := hp.count_eq (a := 5); simp at hc
      split_ifs <;> norm_num
    · rw [hdv]
      rcases dart_ge12_sides_spec r hr hmin hf hmax hk a 14 hka hk12 i with ⟨_, hs1, hs2, hfv⟩ | ⟨_, _, hcv⟩
      · change L = _ at hfv; rw [hfv]; unfold listCurv; simp; rw [if_neg (by omega), if_pos ⟨hs1, hs2⟩]; norm_num
      · change listCurv L = _ at hcv; rw [hcv]
        by_cases h10 : sideSize r a 14 (i - 1) = 10 ∨ sideSize r a 14 i = 10
        · rw [if_pos h10]
          rcases h10 with h10l | h10r
          · rw [h10l, hside_10 i h10l]; norm_num
          · rw [h10r, hside_10' i h10r]; norm_num
        · rw [if_neg h10]
          have h1ne : sideSize r a 14 (i - 1) ≠ 10 := fun h => h10 (Or.inl h)
          have h2ne : sideSize r a 14 i ≠ 10 := fun h => h10 (Or.inr h)
          by_cases h33 : sideSize r a 14 (i - 1) = 3 ∧ sideSize r a 14 i = 3
          · rw [if_pos h33, h33.1, h33.2]; norm_num
          · rw [if_neg h33]
            by_cases hnn : sideSize r a 14 (i - 1) ≠ 3 ∧ sideSize r a 14 i ≠ 3
            · rw [if_pos hnn]
              have hs1_3 : 3 ≤ sideSize r a 14 (i - 1) := hf _; have hs2_3 : 3 ≤ sideSize r a 14 i := hf _
              have hle4 : sideSize r a 14 (i - 1) ≤ 4 ∨ sideSize r a 14 i ≤ 4 := by
                by_contra h; push Not at h
                rw [hcv] at hpos
                have ha1 := inv_le_inv_of_le (by omega : 0 < 5) (by omega : 5 ≤ sideSize r a 14 (i - 1))
                have ha2 := inv_le_inv_of_le (by omega : 0 < 5) (by omega : 5 ≤ sideSize r a 14 i)
                norm_num at ha1 ha2; linarith
              rcases hle4 with h1 | h2
              · have h1_4 : sideSize r a 14 (i - 1) = 4 := by omega
                have h2_le5 : sideSize r a 14 i ≤ 5 := by
                  by_contra h; have h6 : 6 ≤ sideSize r a 14 i := by omega
                  rw [hcv, h1_4] at hpos
                  have ha2 := inv_le_inv_of_le (by omega : 0 < 6) h6; norm_num at ha2; linarith
                have := inv_le_inv_of_le (sideSize_pos r hf a 14 i) h2_le5
                rw [h1_4]; norm_num at this; linarith
              · have h2_4 : sideSize r a 14 i = 4 := by omega
                have h1_le5 : sideSize r a 14 (i - 1) ≤ 5 := by
                  by_contra h; have h6 : 6 ≤ sideSize r a 14 (i - 1) := by omega
                  rw [hcv, h2_4] at hpos
                  have ha1 := inv_le_inv_of_le (by omega : 0 < 6) h6; norm_num at ha1; linarith
                have := inv_le_inv_of_le (sideSize_pos r hf a 14 (i - 1)) h1_le5
                rw [h2_4]; norm_num at this; linarith
            · rw [if_neg hnn]
              have h3_or : sideSize r a 14 (i - 1) = 3 ∨ sideSize r a 14 i = 3 := by tauto
              rcases h3_or with h1 | h2
              · have h2_le9 : sideSize r a 14 i ≤ 9 := by
                  by_contra h; have h11 : 11 ≤ sideSize r a 14 i := by omega
                  rw [hcv, h1] at hpos
                  have ha1 := inv_le_inv_of_le (by omega : 0 < 11) h11; norm_num at ha1; linarith
                have := inv_le_inv_of_le (sideSize_pos r hf a 14 i) h2_le9
                rw [h1]; norm_num at this; linarith
              · have h1_le9 : sideSize r a 14 (i - 1) ≤ 9 := by
                  by_contra h; have h11 : 11 ≤ sideSize r a 14 (i - 1) := by omega
                  rw [hcv, h2] at hpos
                  have ha1 := inv_le_inv_of_le (by omega : 0 < 11) h11; norm_num at ha1; linarith
                have := inv_le_inv_of_le (sideSize_pos r hf a 14 (i - 1)) h1_le9
                rw [h2]; norm_num at this; linarith
  have hstep : ∀ i : ZMod 14, 0 < dartContrib r (dartF r a 14 i) + P i - P (i + 1) := by
    intro i
    have hd := hdir_bound i
    have hin : 0 ≤ inTriCharge r (dartF r a 14 i) := inTriCharge_nonneg r _
    unfold dartContrib
    by_cases h1 : sideSize r a 14 (i - 1) = 10
    · have h2 : sideSize r a 14 i = 3 := hside_10 i h1
      rw [if_pos (Or.inl h1)] at hd
      have hPi : P i = 0 := by simp [P, h1]
      by_cases h3 : sideSize r a 14 (i + 1) = 10
      · have hPi1 : P (i + 1) = 1 / 180 := by simp [P, h2, h3]
        have hab := apex_3bb_bonus r hr hmin hf hmax hk a 14 hka hk12 i 10 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h1 h2 h3
        unfold listCurv at hab; simp at hab
        rw [hPi, hPi1, hab]; norm_num; linarith
      · have hPi1 : P (i + 1) = -1 / 180 := by simp [P, h2, h3]
        rw [hPi, hPi1]; linarith
    · by_cases h2 : sideSize r a 14 i = 10
      · have h1' : sideSize r a 14 (i - 1) = 3 := hside_10' i h2
        rw [if_pos (Or.inr h2)] at hd
        have hPi : P i = 1 / 180 := by simp [P, h1', h2]
        have hPi1 : P (i + 1) = 0 := by simp [P, h2]
        rw [hPi, hPi1]; linarith
      · rw [if_neg (by tauto)] at hd
        by_cases h33 : sideSize r a 14 (i - 1) = 3 ∧ sideSize r a 14 i = 3
        · rw [if_pos h33] at hd
          have hPi : P i = -1 / 180 := by simp [P, h33.1, h33.2]
          have hPi1 : P (i + 1) ≤ 1 / 180 := by simp only [P]; split_ifs <;> norm_num
          rw [hPi]; linarith
        · rw [if_neg h33] at hd
          by_cases hnn : sideSize r a 14 (i - 1) ≠ 3 ∧ sideSize r a 14 i ≠ 3
          · rw [if_pos hnn] at hd
            have hPi : P i = 0 := by simp [P, hnn.1]
            have hPi1 : P (i + 1) = 0 := by simp [P, hnn.2]
            rw [hPi, hPi1]; linarith
          · rw [if_neg hnn] at hd
            by_cases h1_3 : sideSize r a 14 (i - 1) = 3
            · have h2_ne3 : sideSize r a 14 i ≠ 3 := fun h => h33 ⟨h1_3, h⟩
              have hPi : P i = -1 / 180 := by simp [P, h1_3, h2]
              have hPi1 : P (i + 1) = 0 := by simp [P, h2_ne3]
              rw [hPi, hPi1]; linarith
            · have h2_3 : sideSize r a 14 i = 3 := by tauto
              have hPi : P i = 0 := by simp [P, h1_3]
              have hPi1 : P (i + 1) ≤ 1 / 180 := by simp only [P]; split_ifs <;> norm_num
              rw [hPi]; linarith
  exact Finset.sum_pos (fun i _ => hstep i) Finset.univ_nonempty

private lemma faceCharge_pos_12 [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hmax : ∀ d, faceSize r d ≤ 105)
    (hk : ∀ v, 0 < curvature r v)
    (a : G.Dart) (hka : faceSize r a = 12) :
    0 < faceCharge r a := by
  have hk12 : 12 ≤ 12 := le_rfl
  have hkinL : inL 12 = true := by decide
  rw [faceCharge_eq_zmod_sum r a 12 hka (by omega)]
  let P : ZMod 12 → ℚ := fun i =>
    if sideSize r a 12 (i - 1) = 3 ∧ sideSize r a 12 i = 11 then 1 / 400
    else if sideSize r a 12 (i - 1) = 3 ∧ sideSize r a 12 i ≠ 11 then -1 / 400
    else 0
  rw [zmod_sum_potential _ P]
  have hside_11 : ∀ i : ZMod 12, sideSize r a 12 (i - 1) = 11 → sideSize r a 12 i = 3 := by
    intro i h11
    rcases dart_ge12_sides_spec r hr hmin hf hmax hk a 12 hka hk12 i with ⟨_, h3, _, _⟩ | ⟨_, _, hcv⟩
    · omega
    · by_contra hne3
      have hge4 : 4 ≤ sideSize r a 12 i := by have := hf (dartF r a 12 i).symm; change 3 ≤ sideSize r a 12 i at this; omega
      have hpos : 0 < listCurv (fvec r (dartF r a 12 i).fst) := by rw [← curvature_eq_listCurv]; exact hk _
      rw [hcv, h11] at hpos
      have h1 := inv_le_inv_of_le (by omega : 0 < 4) hge4
      norm_num at h1; linarith
  have hside_11' : ∀ i : ZMod 12, sideSize r a 12 i = 11 → sideSize r a 12 (i - 1) = 3 := by
    intro i h11
    rcases dart_ge12_sides_spec r hr hmin hf hmax hk a 12 hka hk12 i with ⟨_, _, h3, _⟩ | ⟨_, _, hcv⟩
    · omega
    · by_contra hne3
      have hge4 : 4 ≤ sideSize r a 12 (i - 1) := by have := hf (dartF r a 12 (i - 1)).symm; change 3 ≤ sideSize r a 12 (i - 1) at this; omega
      have hpos : 0 < listCurv (fvec r (dartF r a 12 i).fst) := by rw [← curvature_eq_listCurv]; exact hk _
      rw [hcv, h11] at hpos
      have h1 := inv_le_inv_of_le (by omega : 0 < 4) hge4
      norm_num at h1; linarith
  have hdir_bound : ∀ i : ZMod 12,
      (if sideSize r a 12 (i - 1) = 11 ∨ sideSize r a 12 i = 11 then -3 / 1540
       else if sideSize r a 12 (i - 1) = 3 ∧ sideSize r a 12 i = 3 then 31 / 420
       else if sideSize r a 12 (i - 1) ≠ 3 ∧ sideSize r a 12 i ≠ 3 then 1 / 42
       else 1 / 140) ≤ directCharge r (dartF r a 12 i) := by
    intro i
    unfold directCharge; rw [faceSize_dartF hka i]
    set L := fvec r (dartF r a 12 i).fst
    have hLs : L.Pairwise (· ≤ ·) := fvec_sorted r (dartF r a 12 i).fst
    have hlen : L.length = 3 ∨ L.length = 4 ∨ L.length = 5 := by
      rw [fvec_length]; have := hmin (dartF r a 12 i).fst; have := deg_le_five r hf hk (dartF r a 12 i).fst; omega
    have hge : ∀ x ∈ L, 3 ≤ x := fun x hx => by
      obtain ⟨d, _, rfl⟩ := (fvec_mem_iff r _ x).mp hx; exact hf d
    have hpos : 0 < listCurv L := by rw [← curvature_eq_listCurv]; exact hk _
    have hmem : 12 ∈ L := (fvec_mem_iff r _ 12).mpr ⟨dartF r a 12 i, rfl, faceSize_dartF hka i⟩
    rcases directVal_ge12_formula hLs hlen hge hpos hk12 hkinL hmem with
      ⟨_, h17, _⟩ | ⟨_, h19, _⟩ | ⟨h35, hdv⟩ | hdv
    · omega
    · omega
    · rw [hdv]
      have hne33 : ¬ (sideSize r a 12 (i - 1) = 3 ∧ sideSize r a 12 i = 3) := by
        rintro ⟨h1, h2⟩
        rcases dart_ge12_sides_spec r hr hmin hf hmax hk a 12 hka hk12 i with ⟨_, _, _, hfv⟩ | ⟨_, hp, _⟩
        · change L = _ at hfv; rw [h35] at hfv; simp at hfv
        · change L.Perm _ at hp; rw [h1, h2, h35] at hp; have hc := hp.count_eq (a := 5); simp at hc
      split_ifs <;> norm_num
    · rw [hdv]
      rcases dart_ge12_sides_spec r hr hmin hf hmax hk a 12 hka hk12 i with ⟨_, hs1, hs2, hfv⟩ | ⟨_, _, hcv⟩
      · change L = _ at hfv; rw [hfv]; unfold listCurv; simp; rw [if_neg (by omega), if_pos ⟨hs1, hs2⟩]; norm_num
      · change listCurv L = _ at hcv; rw [hcv]
        by_cases h11 : sideSize r a 12 (i - 1) = 11 ∨ sideSize r a 12 i = 11
        · rw [if_pos h11]
          rcases h11 with h11l | h11r
          · rw [h11l, hside_11 i h11l]; norm_num
          · rw [h11r, hside_11' i h11r]; norm_num
        · rw [if_neg h11]
          have h1ne : sideSize r a 12 (i - 1) ≠ 11 := fun h => h11 (Or.inl h)
          have h2ne : sideSize r a 12 i ≠ 11 := fun h => h11 (Or.inr h)
          by_cases h33 : sideSize r a 12 (i - 1) = 3 ∧ sideSize r a 12 i = 3
          · rw [if_pos h33, h33.1, h33.2]; norm_num
          · rw [if_neg h33]
            by_cases hnn : sideSize r a 12 (i - 1) ≠ 3 ∧ sideSize r a 12 i ≠ 3
            · rw [if_pos hnn]
              have hs1_3 : 3 ≤ sideSize r a 12 (i - 1) := hf _; have hs2_3 : 3 ≤ sideSize r a 12 i := hf _
              have hle4 : sideSize r a 12 (i - 1) ≤ 4 ∨ sideSize r a 12 i ≤ 4 := by
                by_contra h; push Not at h
                rw [hcv] at hpos
                have ha1 := inv_le_inv_of_le (by omega : 0 < 5) (by omega : 5 ≤ sideSize r a 12 (i - 1))
                have ha2 := inv_le_inv_of_le (by omega : 0 < 5) (by omega : 5 ≤ sideSize r a 12 i)
                norm_num at ha1 ha2; linarith
              rcases hle4 with h1 | h2
              · have h1_4 : sideSize r a 12 (i - 1) = 4 := by omega
                have h2_le5 : sideSize r a 12 i ≤ 5 := by
                  by_contra h; have h6 : 6 ≤ sideSize r a 12 i := by omega
                  rw [hcv, h1_4] at hpos
                  have ha2 := inv_le_inv_of_le (by omega : 0 < 6) h6; norm_num at ha2; linarith
                have := inv_le_inv_of_le (sideSize_pos r hf a 12 i) h2_le5
                rw [h1_4]; norm_num at this; linarith
              · have h2_4 : sideSize r a 12 i = 4 := by omega
                have h1_le5 : sideSize r a 12 (i - 1) ≤ 5 := by
                  by_contra h; have h6 : 6 ≤ sideSize r a 12 (i - 1) := by omega
                  rw [hcv, h2_4] at hpos
                  have ha1 := inv_le_inv_of_le (by omega : 0 < 6) h6; norm_num at ha1; linarith
                have := inv_le_inv_of_le (sideSize_pos r hf a 12 (i - 1)) h1_le5
                rw [h2_4]; norm_num at this; linarith
            · rw [if_neg hnn]
              have h3_or : sideSize r a 12 (i - 1) = 3 ∨ sideSize r a 12 i = 3 := by tauto
              rcases h3_or with h1 | h2
              · have h2_le10 : sideSize r a 12 i ≤ 10 := by
                  by_contra h; have h12' : 12 ≤ sideSize r a 12 i := by omega
                  rw [hcv, h1] at hpos
                  have ha1 := inv_le_inv_of_le (by omega : 0 < 12) h12'; norm_num at ha1; linarith
                have := inv_le_inv_of_le (sideSize_pos r hf a 12 i) h2_le10
                rw [h1]; norm_num at this; linarith
              · have h1_le10 : sideSize r a 12 (i - 1) ≤ 10 := by
                  by_contra h; have h12' : 12 ≤ sideSize r a 12 (i - 1) := by omega
                  rw [hcv, h2] at hpos
                  have ha1 := inv_le_inv_of_le (by omega : 0 < 12) h12'; norm_num at ha1; linarith
                have := inv_le_inv_of_le (sideSize_pos r hf a 12 (i - 1)) h1_le10
                rw [h2]; norm_num at this; linarith
  have hstep : ∀ i : ZMod 12, 0 < dartContrib r (dartF r a 12 i) + P i - P (i + 1) := by
    intro i
    have hd := hdir_bound i
    have hin : 0 ≤ inTriCharge r (dartF r a 12 i) := inTriCharge_nonneg r _
    unfold dartContrib
    by_cases h1 : sideSize r a 12 (i - 1) = 11
    · have h2 : sideSize r a 12 i = 3 := hside_11 i h1
      rw [if_pos (Or.inl h1)] at hd
      have hPi : P i = 0 := by simp [P, h1]
      by_cases h3 : sideSize r a 12 (i + 1) = 11
      · have hPi1 : P (i + 1) = 1 / 400 := by simp [P, h2, h3]
        have hab := apex_3bb_bonus r hr hmin hf hmax hk a 12 hka hk12 i 11 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) h1 h2 h3
        unfold listCurv at hab; simp at hab
        rw [hPi, hPi1, hab]; norm_num; linarith
      · have hPi1 : P (i + 1) = -1 / 400 := by simp [P, h2, h3]
        rw [hPi, hPi1]; linarith
    · by_cases h2 : sideSize r a 12 i = 11
      · have h1' : sideSize r a 12 (i - 1) = 3 := hside_11' i h2
        rw [if_pos (Or.inr h2)] at hd
        have hPi : P i = 1 / 400 := by simp [P, h1', h2]
        have hPi1 : P (i + 1) = 0 := by simp [P, h2]
        rw [hPi, hPi1]; linarith
      · rw [if_neg (by tauto)] at hd
        by_cases h33 : sideSize r a 12 (i - 1) = 3 ∧ sideSize r a 12 i = 3
        · rw [if_pos h33] at hd
          have hPi : P i = -1 / 400 := by simp [P, h33.1, h33.2]
          have hPi1 : P (i + 1) ≤ 1 / 400 := by simp only [P]; split_ifs <;> norm_num
          rw [hPi]; linarith
        · rw [if_neg h33] at hd
          by_cases hnn : sideSize r a 12 (i - 1) ≠ 3 ∧ sideSize r a 12 i ≠ 3
          · rw [if_pos hnn] at hd
            have hPi : P i = 0 := by simp [P, hnn.1]
            have hPi1 : P (i + 1) = 0 := by simp [P, hnn.2]
            rw [hPi, hPi1]; linarith
          · rw [if_neg hnn] at hd
            by_cases h1_3 : sideSize r a 12 (i - 1) = 3
            · have h2_ne3 : sideSize r a 12 i ≠ 3 := fun h => h33 ⟨h1_3, h⟩
              have hPi : P i = -1 / 400 := by simp [P, h1_3, h2]
              have hPi1 : P (i + 1) = 0 := by simp [P, h2_ne3]
              rw [hPi, hPi1]; linarith
            · have h2_3 : sideSize r a 12 i = 3 := by tauto
              have hPi : P i = 0 := by simp [P, h1_3]
              have hPi1 : P (i + 1) ≤ 1 / 400 := by simp only [P]; split_ifs <;> norm_num
              rw [hPi]; linarith
  exact Finset.sum_pos (fun i _ => hstep i) Finset.univ_nonempty

private lemma apex_3_10_11_bonus [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hmax : ∀ d, faceSize r d ≤ 105)
    (hk : ∀ v, 0 < curvature r v)
    (a : G.Dart) (hka : faceSize r a = 13)
    (i : ZMod 13)
    (hprev : sideSize r a 13 (i - 1) = 10) (hcurr : sideSize r a 13 i = 3)
    (hnext : sideSize r a 13 (i + 1) = 11) :
    inTriCharge r (dartF r a 13 i) = 17 / 1155 := by
  have hk12 : 12 ≤ 13 := by omega
  have hdeg_i : Nat.card (G.neighborSet (dartF r a 13 i).fst) = 3 := by
    rcases dart_ge12_sides_spec r hr hmin hf hmax hk a 13 hka hk12 i with ⟨_, h3, _, _⟩ | ⟨h3, _, _⟩
    · omega
    · exact h3
  have hdeg_i1 : Nat.card (G.neighborSet (dartF r a 13 (i + 1)).fst) = 3 := by
    rcases dart_ge12_sides_spec r hr hmin hf hmax hk a 13 hka hk12 (i + 1) with ⟨_, _, h3, _⟩ | ⟨h3, _, _⟩
    · omega
    · exact h3
  have h3e : faceSize r (dartF r a 13 i).symm = 3 := hcurr
  have hap := apex_dart_spec r (dartF r a 13 i) h3e
  set d := (faceSuccessor r) ((faceSuccessor r) (dartF r a 13 i).symm)
  have hi_sides := dartF_side_sizes r a 13 hka (by omega) i
  have hi1_sides := dartF_side_sizes r a 13 hka (by omega) (i + 1)
  have hper_i : r (r (r (dartF r a 13 i))) = dartF r a 13 i := (curvature_eq_deg3 r hr _ hdeg_i).1
  have hr2_i : r (r (dartF r a 13 i)) = r.symm (dartF r a 13 i) := (Equiv.eq_symm_apply r).mpr hper_i
  have hper_i1 : r (r (r (dartF r a 13 (i + 1)))) = dartF r a 13 (i + 1) := (curvature_eq_deg3 r hr _ hdeg_i1).1
  have hrs2_i1 : r.symm (r.symm (dartF r a 13 (i + 1))) = r (dartF r a 13 (i + 1)) := by
    apply r.injective; apply r.injective
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hper_i1.symm
  have hfs_l : faceSize r (r.symm d) = 10 := by rw [hap.2.2.2.1, hr2_i, hi_sides.2.2, hprev]
  have hfs_r : faceSize r (r d) = 11 := by rw [hap.2.2.2.2, dartF_succ hka (by omega) i, hrs2_i1, hi1_sides.2.1, hnext]
  have hfvec_d : fvec r d.fst = [3, 10, 11] := by
    have hpos : 0 < listCurv (fvec r d.fst) := by rw [← curvature_eq_listCurv]; exact hk d.fst
    rcases fvec_of_dart_sides r hr hmin hf hmax hk d with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
    · rw [hap.1, hfs_r, hfs_l] at hp
      exact list_eq_of_sorted_perm (fvec_sorted r d.fst) (by decide) (hp.trans perm3_sort.2.2.2.1)
    · exfalso; rw [hap.1, hfs_r, hfs_l] at hp; rw [listCurv_perm hp] at hpos
      unfold listCurv at hpos; simp at hpos
      have := inv_le_inv_of_le (by omega : 0 < 3) (hf (r (r d))); norm_num at this; linarith
    · exfalso; rw [hap.1, hfs_r, hfs_l] at hp; rw [listCurv_perm hp] at hpos
      unfold listCurv at hpos; simp at hpos
      have h1 := inv_le_inv_of_le (by omega : 0 < 3) (hf (r (r d)))
      have h2 := inv_le_inv_of_le (by omega : 0 < 3) (hf (r (r (r d)))); norm_num at h1 h2; linarith
  unfold inTriCharge triCharge
  rw [if_pos h3e]
  change triW (fvec r d.fst) (faceSize r d) * (listCurv (fvec r d.fst) - 1 / 105) = _
  rw [hfvec_d, hap.1]; unfold triW listCurv; norm_num

private lemma apex_3_3_11_bonus [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hmax : ∀ d, faceSize r d ≤ 105)
    (hk : ∀ v, 0 < curvature r v)
    (hno11 : ∀ v, fvec r v ≠ [3, 3, 4, 11])
    (a : G.Dart) (hka : faceSize r a = 13)
    (i : ZMod 13)
    (hcurr : sideSize r a 13 i = 3)
    (hcase : (sideSize r a 13 (i - 1) = 11 ∧ sideSize r a 13 (i + 1) = 3) ∨
             (sideSize r a 13 (i - 1) = 3 ∧ sideSize r a 13 (i + 1) = 11)) :
    47 / 3465 ≤ inTriCharge r (dartF r a 13 i) := by
  have hk12 : 12 ≤ 13 := by omega
  have h3e : faceSize r (dartF r a 13 i).symm = 3 := hcurr
  have hap := apex_dart_spec r (dartF r a 13 i) h3e
  set d := (faceSuccessor r) ((faceSuccessor r) (dartF r a 13 i).symm)
  have hi_sides := dartF_side_sizes r a 13 hka (by omega) i
  have hi1_sides := dartF_side_sizes r a 13 hka (by omega) (i + 1)
  have hlr : (faceSize r (r.symm d) = 11 ∧ faceSize r (r d) = 3) ∨
      (faceSize r (r.symm d) = 3 ∧ faceSize r (r d) = 11) := by
    rcases hcase with ⟨h11, h3⟩ | ⟨h3, h11⟩
    · left; constructor
      · have hdeg : Nat.card (G.neighborSet (dartF r a 13 i).fst) = 3 := by
          rcases dart_ge12_sides_spec r hr hmin hf hmax hk a 13 hka hk12 i with ⟨_, h, _, _⟩ | ⟨h, _, _⟩
          · omega
          · exact h
        have hper := (curvature_eq_deg3 r hr _ hdeg).1
        have hr2 : r (r (dartF r a 13 i)) = r.symm (dartF r a 13 i) := (Equiv.eq_symm_apply r).mpr hper
        rw [hap.2.2.2.1, hr2, hi_sides.2.2, h11]
      · rw [hap.2.2.2.2, dartF_succ hka (by omega) i]
        rcases dart_ge12_sides_spec r hr hmin hf hmax hk a 13 hka hk12 (i + 1) with ⟨h4, _, _, hfv⟩ | ⟨h3d, _, _⟩
        · have hper := (curvature_eq_deg4 r hr _ h4).1
          have hrs2 : r.symm (r.symm (dartF r a 13 (i + 1))) = r (r (dartF r a 13 (i + 1))) := by
            apply r.injective; apply r.injective
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hper.symm
          rw [hrs2]
          have hp4 := fvec_perm_deg4 r hr (dartF r a 13 (i + 1)) h4
          rw [hfv, hi1_sides.1] at hp4
          have hm : faceSize r (r (r (dartF r a 13 (i + 1)))) ∈ ([3, 3, 3, 13] : List ℕ) :=
            hp4.mem_iff.mpr (by simp)
          have hne13 : faceSize r (r (r (dartF r a 13 (i + 1)))) ≠ 13 := by
            intro he
            have hc2 : 2 ≤ ([13, faceSize r (r (dartF r a 13 (i + 1))),
                faceSize r (r (r (dartF r a 13 (i + 1)))),
                faceSize r (r.symm (dartF r a 13 (i + 1)))] : List ℕ).count 13 := by
              rw [he]; simp
            rw [← hp4.count_eq] at hc2; simp at hc2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h | h | h <;> omega
        · have hper := (curvature_eq_deg3 r hr _ h3d).1
          have hrs2 : r.symm (r.symm (dartF r a 13 (i + 1))) = r (dartF r a 13 (i + 1)) := by
            apply r.injective; apply r.injective
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hper.symm
          rw [hrs2, hi1_sides.2.1, h3]
    · right; constructor
      · rw [hap.2.2.2.1]
        rcases dart_ge12_sides_spec r hr hmin hf hmax hk a 13 hka hk12 i with ⟨h4, _, _, hfv⟩ | ⟨h3d, _, _⟩
        · have hp4 := fvec_perm_deg4 r hr (dartF r a 13 i) h4
          rw [hfv, hi_sides.1] at hp4
          have hm : faceSize r (r (r (dartF r a 13 i))) ∈ ([3, 3, 3, 13] : List ℕ) := hp4.mem_iff.mpr (by simp)
          have hne13 : faceSize r (r (r (dartF r a 13 i))) ≠ 13 := by
            intro he
            have hc2 : 2 ≤ ([13, faceSize r (r (dartF r a 13 i)),
                faceSize r (r (r (dartF r a 13 i))),
                faceSize r (r.symm (dartF r a 13 i))] : List ℕ).count 13 := by
              rw [he]; simp
            rw [← hp4.count_eq] at hc2; simp at hc2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h | h | h <;> omega
        · have hper := (curvature_eq_deg3 r hr _ h3d).1
          have hr2 : r (r (dartF r a 13 i)) = r.symm (dartF r a 13 i) := (Equiv.eq_symm_apply r).mpr hper
          rw [hr2, hi_sides.2.2, h3]
      · have hdeg : Nat.card (G.neighborSet (dartF r a 13 (i + 1)).fst) = 3 := by
          rcases dart_ge12_sides_spec r hr hmin hf hmax hk a 13 hka hk12 (i + 1) with ⟨_, _, h, _⟩ | ⟨h, _, _⟩
          · omega
          · exact h
        have hper := (curvature_eq_deg3 r hr _ hdeg).1
        have hrs2 : r.symm (r.symm (dartF r a 13 (i + 1))) = r (dartF r a 13 (i + 1)) := by
          apply r.injective; apply r.injective
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hper.symm
        rw [hap.2.2.2.2, dartF_succ hka (by omega) i, hrs2, hi1_sides.2.1, h11]
  have hfvec_d : fvec r d.fst = [3, 3, 11] ∨ fvec r d.fst = [3, 3, 3, 11] := by
    have hpos : 0 < listCurv (fvec r d.fst) := by rw [← curvature_eq_listCurv]; exact hk d.fst
    rcases fvec_of_dart_sides r hr hmin hf hmax hk d with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
    · left; rw [hap.1] at hp
      rcases hlr with ⟨hl, hr'⟩ | ⟨hl, hr'⟩
      · rw [hl, hr'] at hp; exact list_eq_of_sorted_perm (fvec_sorted r d.fst) (by decide) hp
      · rw [hl, hr'] at hp; exact list_eq_of_sorted_perm (fvec_sorted r d.fst) (by decide) (hp.trans perm3_sort.2.2.2.1)
    · right; rw [hap.1] at hp
      set x := faceSize r (r (r d))
      have hx3 : 3 ≤ x := hf _
      have hcv : listCurv (fvec r d.fst) = -1 + 2 / 3 + (11 : ℚ)⁻¹ + (x : ℚ)⁻¹ := by
        rw [listCurv_perm hp]; unfold listCurv
        rcases hlr with ⟨hl, hr'⟩ | ⟨hl, hr'⟩ <;> (rw [hl, hr']; simp; ring)
      rw [hcv] at hpos
      have hx_le4 : x ≤ 4 := by
        by_contra h; have h5 : 5 ≤ x := by omega
        have := inv_le_inv_of_le (by omega : 0 < 5) h5; norm_num at this; linarith
      have hp4 : (fvec r d.fst).Perm [3, 3, x, 11] := by
        rcases hlr with ⟨hl, hr'⟩ | ⟨hl, hr'⟩
        · rw [hl, hr'] at hp; exact hp
        · rw [hl, hr'] at hp
          exact hp.trans ((List.Perm.cons 3 (List.Perm.swap x 11 [3])).trans
            ((List.Perm.cons 3 (List.Perm.cons x (List.Perm.swap 3 11 []))).trans
              (List.Perm.cons 3 (List.Perm.swap 3 x [11]))))
      have hx_ne4 : x ≠ 4 := by
        intro hx4; rw [hx4] at hp4
        exact hno11 d.fst (list_eq_of_sorted_perm (fvec_sorted r d.fst) (by decide) hp4)
      have hx_eq3 : x = 3 := by omega
      rw [hx_eq3] at hp4
      exact list_eq_of_sorted_perm (fvec_sorted r d.fst) (by decide) hp4
    · exfalso; rw [hap.1] at hp; rw [listCurv_perm hp] at hpos; unfold listCurv at hpos
      have h1 := inv_le_inv_of_le (by omega : 0 < 3) (hf (r (r d)))
      have h2 := inv_le_inv_of_le (by omega : 0 < 3) (hf (r (r (r d))))
      rcases hlr with ⟨hl, hr'⟩ | ⟨hl, hr'⟩ <;> (rw [hl, hr'] at hpos; simp at hpos; norm_num at h1 h2; linarith)
  unfold inTriCharge triCharge
  rw [if_pos h3e]
  change 47 / 3465 ≤ triW (fvec r d.fst) (faceSize r d) * (listCurv (fvec r d.fst) - 1 / 105)
  rw [hap.1]
  rcases hfvec_d with h | h <;> (rw [h]; unfold triW listCurv; norm_num)

private lemma dir_bound_13 [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hmax : ∀ d, faceSize r d ≤ 105)
    (hk : ∀ v, 0 < curvature r v)
    (a : G.Dart) (hka : faceSize r a = 13)
    (hside_11 : ∀ i : ZMod 13, sideSize r a 13 (i - 1) = 11 → sideSize r a 13 i = 3)
    (hside_11' : ∀ i : ZMod 13, sideSize r a 13 i = 11 → sideSize r a 13 (i - 1) = 3)
    (hnn_le5 : ∀ i : ZMod 13, sideSize r a 13 (i - 1) ≠ 3 → sideSize r a 13 i ≠ 3 →
      sideSize r a 13 (i - 1) ≤ 5 ∧ sideSize r a 13 i ≤ 5)
    (i : ZMod 13) :
    (if sideSize r a 13 (i - 1) = 11 ∨ sideSize r a 13 i = 11 then -251 / 30030
     else if sideSize r a 13 (i - 1) = 3 ∧ sideSize r a 13 i = 3 then 92 / 1365
     else if sideSize r a 13 (i - 1) ≠ 3 ∧ sideSize r a 13 i ≠ 3 then 19 / 1092
     else if (sideSize r a 13 (i - 1) = 3 ∧ sideSize r a 13 i ≤ 5) ∨
             (sideSize r a 13 i = 3 ∧ sideSize r a 13 (i - 1) ≤ 5) then 55 / 1092
     else if sideSize r a 13 (i - 1) ≤ 9 ∧ sideSize r a 13 i ≤ 9 then 97 / 8190
     else 1 / 1365) ≤ directCharge r (dartF r a 13 i) := by
  have hk12 : 12 ≤ 13 := by omega
  have hkinL : inL 13 = true := by decide
  unfold directCharge; rw [faceSize_dartF hka i]
  set L := fvec r (dartF r a 13 i).fst
  have hLs : L.Pairwise (· ≤ ·) := fvec_sorted r (dartF r a 13 i).fst
  have hlen : L.length = 3 ∨ L.length = 4 ∨ L.length = 5 := by
    rw [fvec_length]; have := hmin (dartF r a 13 i).fst; have := deg_le_five r hf hk (dartF r a 13 i).fst; omega
  have hge : ∀ x ∈ L, 3 ≤ x := fun x hx => by
    obtain ⟨d, _, rfl⟩ := (fvec_mem_iff r _ x).mp hx; exact hf d
  have hpos : 0 < listCurv L := by rw [← curvature_eq_listCurv]; exact hk _
  have hmem : 13 ∈ L := (fvec_mem_iff r _ 13).mpr ⟨dartF r a 13 i, rfl, faceSize_dartF hka i⟩
  rcases directVal_ge12_formula hLs hlen hge hpos hk12 hkinL hmem with
    ⟨_, h17, _⟩ | ⟨_, h19, _⟩ | ⟨h35, hdv⟩ | hdv
  · omega
  · omega
  · rw [hdv]
    have hne33 : ¬ (sideSize r a 13 (i - 1) = 3 ∧ sideSize r a 13 i = 3) := by
      rintro ⟨h1, h2⟩
      rcases dart_ge12_sides_spec r hr hmin hf hmax hk a 13 hka hk12 i with ⟨_, _, _, hfv⟩ | ⟨_, hp, _⟩
      · change L = _ at hfv; rw [h35] at hfv; simp at hfv
      · change L.Perm _ at hp; rw [h1, h2, h35] at hp; have hc := hp.count_eq (a := 5); simp at hc
    split_ifs <;> norm_num
  · rw [hdv]
    rcases dart_ge12_sides_spec r hr hmin hf hmax hk a 13 hka hk12 i with ⟨_, hs1, hs2, hfv⟩ | ⟨_, _, hcv⟩
    · change L = _ at hfv; rw [hfv]; unfold listCurv; simp; rw [if_neg (by omega), if_pos ⟨hs1, hs2⟩]; norm_num
    · change listCurv L = _ at hcv; rw [hcv]
      by_cases h11 : sideSize r a 13 (i - 1) = 11 ∨ sideSize r a 13 i = 11
      · rw [if_pos h11]
        rcases h11 with h11l | h11r
        · rw [h11l, hside_11 i h11l]; norm_num
        · rw [h11r, hside_11' i h11r]; norm_num
      · rw [if_neg h11]
        have h1ne : sideSize r a 13 (i - 1) ≠ 11 := fun h => h11 (Or.inl h)
        have h2ne : sideSize r a 13 i ≠ 11 := fun h => h11 (Or.inr h)
        by_cases h33 : sideSize r a 13 (i - 1) = 3 ∧ sideSize r a 13 i = 3
        · rw [if_pos h33, h33.1, h33.2]; norm_num
        · rw [if_neg h33]
          by_cases hnn : sideSize r a 13 (i - 1) ≠ 3 ∧ sideSize r a 13 i ≠ 3
          · rw [if_pos hnn]
            obtain ⟨h1_5, h2_5⟩ := hnn_le5 i hnn.1 hnn.2
            have hs1_3 : 3 ≤ sideSize r a 13 (i - 1) := hf _; have hs2_3 : 3 ≤ sideSize r a 13 i := hf _
            have h4 : sideSize r a 13 (i - 1) = 4 ∨ sideSize r a 13 i = 4 := by
              by_contra h; push Not at h
              have h15 : sideSize r a 13 (i - 1) = 5 := by omega
              have h25 : sideSize r a 13 i = 5 := by omega
              rw [hcv, h15, h25] at hpos; norm_num at hpos
            rcases h4 with h14 | h24
            · have := inv_le_inv_of_le (sideSize_pos r hf a 13 i) h2_5; rw [h14]; norm_num at this; linarith
            · have := inv_le_inv_of_le (sideSize_pos r hf a 13 (i - 1)) h1_5; rw [h24]; norm_num at this; linarith
          · rw [if_neg hnn]
            by_cases hle5 : (sideSize r a 13 (i - 1) = 3 ∧ sideSize r a 13 i ≤ 5) ∨ (sideSize r a 13 i = 3 ∧ sideSize r a 13 (i - 1) ≤ 5)
            · rw [if_pos hle5]
              rcases hle5 with ⟨h1, h2⟩ | ⟨h2, h1⟩
              · have := inv_le_inv_of_le (sideSize_pos r hf a 13 i) h2; rw [h1]; norm_num at this; linarith
              · have := inv_le_inv_of_le (sideSize_pos r hf a 13 (i - 1)) h1; rw [h2]; norm_num at this; linarith
            · rw [if_neg hle5]
              by_cases hle9 : sideSize r a 13 (i - 1) ≤ 9 ∧ sideSize r a 13 i ≤ 9
              · rw [if_pos hle9]
                have h3_or : sideSize r a 13 (i - 1) = 3 ∨ sideSize r a 13 i = 3 := by tauto
                rcases h3_or with h1 | h2
                · have := inv_le_inv_of_le (sideSize_pos r hf a 13 i) hle9.2; rw [h1]; norm_num at this; linarith
                · have := inv_le_inv_of_le (sideSize_pos r hf a 13 (i - 1)) hle9.1; rw [h2]; norm_num at this; linarith
              · rw [if_neg hle9]
                have h3_or : sideSize r a 13 (i - 1) = 3 ∨ sideSize r a 13 i = 3 := by
                  by_contra hc; push Not at hc; exact hnn hc
                rcases h3_or with h1 | h2
                · have h2_le10 : sideSize r a 13 i ≤ 10 := by
                    by_contra h; have h12' : 12 ≤ sideSize r a 13 i := by omega
                    rw [hcv, h1] at hpos
                    have ha := inv_le_inv_of_le (by omega : 0 < 12) h12'; norm_num at ha; linarith
                  have := inv_le_inv_of_le (sideSize_pos r hf a 13 i) h2_le10; rw [h1]; norm_num at this; linarith
                · have h1_le10 : sideSize r a 13 (i - 1) ≤ 10 := by
                    by_contra h; have h12' : 12 ≤ sideSize r a 13 (i - 1) := by omega
                    rw [hcv, h2] at hpos
                    have ha := inv_le_inv_of_le (by omega : 0 < 12) h12'; norm_num at ha; linarith
                  have := inv_le_inv_of_le (sideSize_pos r hf a 13 (i - 1)) h1_le10; rw [h2]; norm_num at this; linarith

private lemma faceCharge_pos_13 [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hmax : ∀ d, faceSize r d ≤ 105)
    (hk : ∀ v, 0 < curvature r v)
    (hno11 : ∀ v, fvec r v ≠ [3, 3, 4, 11])
    (a : G.Dart) (hka : faceSize r a = 13)
    (hex : ∃ i0 : ZMod 13, directCharge r (dartF r a 13 i0) < 0) :
    0 < faceCharge r a := by
  have hk12 : 12 ≤ 13 := by omega
  have hkinL : inL 13 = true := by decide
  rw [faceCharge_eq_zmod_sum r a 13 hka (by omega)]
  let P : ZMod 13 → ℚ := fun i =>
    if sideSize r a 13 (i - 1) = 3 ∧ sideSize r a 13 i = 11 then 7 / 2500
    else if sideSize r a 13 (i - 1) = 3 ∧ sideSize r a 13 i ≠ 11 ∧ sideSize r a 13 i ≠ 3 then -7 / 2500
    else if sideSize r a 13 (i - 1) ≠ 3 ∧ sideSize r a 13 i ≠ 3 then -22 / 1000
    else 0
  rw [zmod_sum_potential _ P]
  have hside_11 : ∀ i : ZMod 13, sideSize r a 13 (i - 1) = 11 → sideSize r a 13 i = 3 := by
    intro i h11
    rcases dart_ge12_sides_spec r hr hmin hf hmax hk a 13 hka hk12 i with ⟨_, h3, _, _⟩ | ⟨_, _, hcv⟩
    · omega
    · by_contra hne3
      have hge4 : 4 ≤ sideSize r a 13 i := by have := hf (dartF r a 13 i).symm; change 3 ≤ sideSize r a 13 i at this; omega
      have hpos : 0 < listCurv (fvec r (dartF r a 13 i).fst) := by rw [← curvature_eq_listCurv]; exact hk _
      rw [hcv, h11] at hpos
      have h1 := inv_le_inv_of_le (by omega : 0 < 4) hge4; norm_num at h1; linarith
  have hside_11' : ∀ i : ZMod 13, sideSize r a 13 i = 11 → sideSize r a 13 (i - 1) = 3 := by
    intro i h11
    rcases dart_ge12_sides_spec r hr hmin hf hmax hk a 13 hka hk12 i with ⟨_, _, h3, _⟩ | ⟨_, _, hcv⟩
    · omega
    · by_contra hne3
      have hge4 : 4 ≤ sideSize r a 13 (i - 1) := by have := hf (dartF r a 13 (i - 1)).symm; change 3 ≤ sideSize r a 13 (i - 1) at this; omega
      have hpos : 0 < listCurv (fvec r (dartF r a 13 i).fst) := by rw [← curvature_eq_listCurv]; exact hk _
      rw [hcv, h11] at hpos
      have h1 := inv_le_inv_of_le (by omega : 0 < 4) hge4; norm_num at h1; linarith
  have hnn_le5 : ∀ i : ZMod 13, sideSize r a 13 (i - 1) ≠ 3 → sideSize r a 13 i ≠ 3 → sideSize r a 13 (i - 1) ≤ 5 ∧ sideSize r a 13 i ≤ 5 := by
    intro i h1 h2
    rcases dart_ge12_sides_spec r hr hmin hf hmax hk a 13 hka hk12 i with ⟨_, h3, _, _⟩ | ⟨_, _, hcv⟩
    · exact False.elim (h1 h3)
    · have hpos : 0 < listCurv (fvec r (dartF r a 13 i).fst) := by rw [← curvature_eq_listCurv]; exact hk _
      rw [hcv] at hpos
      have hs1_3 : 3 ≤ sideSize r a 13 (i - 1) := hf _; have hs2_3 : 3 ≤ sideSize r a 13 i := hf _
      constructor
      · by_contra h; have h6 : 6 ≤ sideSize r a 13 (i - 1) := by omega
        have h4 : 4 ≤ sideSize r a 13 i := by omega
        have ha1 := inv_le_inv_of_le (by omega : 0 < 6) h6
        have ha2 := inv_le_inv_of_le (by omega : 0 < 4) h4; norm_num at ha1 ha2; linarith
      · by_contra h; have h6 : 6 ≤ sideSize r a 13 i := by omega
        have h4 : 4 ≤ sideSize r a 13 (i - 1) := by omega
        have ha1 := inv_le_inv_of_le (by omega : 0 < 4) h4
        have ha2 := inv_le_inv_of_le (by omega : 0 < 6) h6; norm_num at ha1 ha2; linarith
  have hdir_bound := dir_bound_13 r hr hmin hf hmax hk a hka hside_11 hside_11' hnn_le5
  have hnorm : ∀ i : ZMod 13,
      -7 / 1250 ≤ dartContrib r (dartF r a 13 i) + P i - P (i + 1) := by
    intro i
    have hd := hdir_bound i
    have hin : 0 ≤ inTriCharge r (dartF r a 13 i) := inTriCharge_nonneg r _
    unfold dartContrib
    by_cases h1 : sideSize r a 13 (i - 1) = 11
    · have h2 : sideSize r a 13 i = 3 := hside_11 i h1
      rw [if_pos (Or.inl h1)] at hd
      have hPi : P i = 0 := by simp [P, h1, h2]
      by_cases h3 : sideSize r a 13 (i + 1) = 11
      · have hPi1 : P (i + 1) = 7 / 2500 := by simp [P, h2, h3]
        have hab := apex_3bb_bonus r hr hmin hf hmax hk a 13 hka hk12 i 11 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) h1 h2 h3
        unfold listCurv at hab; simp at hab
        rw [hPi, hPi1, hab]; norm_num; linarith
      · by_cases h3' : sideSize r a 13 (i + 1) = 3
        · have hPi1 : P (i + 1) = 0 := by simp [P, h2, h3']
          have hab := apex_3_3_11_bonus r hr hmin hf hmax hk hno11 a hka i h2 (Or.inl ⟨h1, h3'⟩)
          rw [hPi, hPi1]; linarith
        · have hPi1 : P (i + 1) = -7 / 2500 := by simp [P, h2, h3, h3']
          rw [hPi, hPi1]; linarith
    · by_cases h2 : sideSize r a 13 i = 11
      · have h1' : sideSize r a 13 (i - 1) = 3 := hside_11' i h2
        rw [if_pos (Or.inr h2)] at hd
        have hPi : P i = 7 / 2500 := by simp [P, h1', h2]
        have h3' : sideSize r a 13 (i + 1) = 3 := hside_11 (i + 1) (by rw [add_sub_cancel_right]; exact h2)
        have hPi1 : P (i + 1) = 0 := by simp [P, h2, h3']
        rw [hPi, hPi1]; linarith
      · rw [if_neg (by tauto)] at hd
        by_cases h33 : sideSize r a 13 (i - 1) = 3 ∧ sideSize r a 13 i = 3
        · rw [if_pos h33] at hd
          have hPi : P i = 0 := by simp [P, h33.1, h33.2]
          have hPi1 : P (i + 1) ≤ 7 / 2500 := by simp only [P]; split_ifs <;> norm_num
          rw [hPi]; linarith
        · rw [if_neg h33] at hd
          by_cases hnn : sideSize r a 13 (i - 1) ≠ 3 ∧ sideSize r a 13 i ≠ 3
          · rw [if_pos hnn] at hd
            have hPi : P i = -22 / 1000 := by simp [P, hnn.1, hnn.2]
            have hPi1 : P (i + 1) ≤ 0 := by
              by_cases h3 : sideSize r a 13 (i + 1) = 3
              · simp [P, hnn.2, h3]
              · simp [P, hnn.2, h3]; norm_num
            rw [hPi]; linarith
          · rw [if_neg hnn] at hd
            by_cases h1_3 : sideSize r a 13 (i - 1) = 3
            · have h2_ne3 : sideSize r a 13 i ≠ 3 := fun h => h33 ⟨h1_3, h⟩
              have hPi : P i = -7 / 2500 := by simp [P, h1_3, h2, h2_ne3]
              have hPi1 : P (i + 1) ≤ 0 := by
                by_cases h3 : sideSize r a 13 (i + 1) = 3
                · simp [P, h2_ne3, h3]
                · simp [P, h2_ne3, h3]; norm_num
              have hd0 : 1 / 1365 ≤ directCharge r (dartF r a 13 i) := by
                split_ifs at hd <;> linarith
              rw [hPi]; linarith
            · have h2_3 : sideSize r a 13 i = 3 := by
                by_contra hc; exact hnn ⟨h1_3, hc⟩
              have hPi : P i = 0 := by simp [P, h1_3, h2_3]
              by_cases h3 : sideSize r a 13 (i + 1) = 11
              · have hPi1 : P (i + 1) = 7 / 2500 := by simp [P, h2_3, h3]
                by_cases h1_10 : sideSize r a 13 (i - 1) = 10
                · have hab := apex_3_10_11_bonus r hr hmin hf hmax hk a hka i h1_10 h2_3 h3
                  have hd0 : 1 / 1365 ≤ directCharge r (dartF r a 13 i) := by split_ifs at hd <;> linarith
                  rw [hPi, hPi1, hab]; linarith
                · have h1_le9 : sideSize r a 13 (i - 1) ≤ 9 := by
                    rcases dart_ge12_sides_spec r hr hmin hf hmax hk a 13 hka hk12 i with ⟨_, h, _, _⟩ | ⟨_, _, hcv⟩
                    · exact False.elim (h1_3 h)
                    · by_contra h; have h12' : 12 ≤ sideSize r a 13 (i - 1) := by omega
                      have hpos : 0 < listCurv (fvec r (dartF r a 13 i).fst) := by rw [← curvature_eq_listCurv]; exact hk _
                      rw [hcv, h2_3] at hpos
                      have ha := inv_le_inv_of_le (by omega : 0 < 12) h12'; norm_num at ha; linarith
                  have hd9 : 97 / 8190 ≤ directCharge r (dartF r a 13 i) := by
                    split_ifs at hd with ha hb
                    · linarith
                    · linarith
                    · exfalso; exact hb ⟨h1_le9, by omega⟩
                  rw [hPi, hPi1]; linarith
              · have hPi1 : P (i + 1) ≤ 0 := by
                  by_cases h3' : sideSize r a 13 (i + 1) = 3
                  · simp [P, h2_3, h3']
                  · simp [P, h2_3, h3, h3']; norm_num
                have hd0 : 1 / 1365 ≤ directCharge r (dartF r a 13 i) := by split_ifs at hd <;> linarith
                rw [hPi]; linarith
  have htrig : ∃ i0 : ZMod 13, 92 / 1365 ≤ dartContrib r (dartF r a 13 i0) + P i0 - P (i0 + 1) := by
    obtain ⟨j0, hj0⟩ := zmod_odd_exists_same_bool (by decide : 13 % 2 = 1) (fun i : ZMod 13 => decide (sideSize r a 13 i = 3))
    by_cases h3 : sideSize r a 13 j0 = 3
    · have h3' : sideSize r a 13 (j0 + 1) = 3 := by simpa [h3] using hj0.symm
      refine ⟨j0 + 1, ?_⟩
      have hd := hdir_bound (j0 + 1)
      have hin : 0 ≤ inTriCharge r (dartF r a 13 (j0 + 1)) := inTriCharge_nonneg r _
      unfold dartContrib
      have hs_prev : sideSize r a 13 (j0 + 1 - 1) = 3 := by rw [add_sub_cancel_right]; exact h3
      rw [if_neg (by omega), if_pos ⟨hs_prev, h3'⟩] at hd
      have hPi : P (j0 + 1) = 0 := by simp [P, hs_prev, h3']
      by_cases hnext11 : sideSize r a 13 (j0 + 1 + 1) = 11
      · have hPi1 : P (j0 + 1 + 1) = 7 / 2500 := by simp [P, h3', hnext11]
        have hab := apex_3_3_11_bonus r hr hmin hf hmax hk hno11 a hka (j0 + 1) h3' (Or.inr ⟨hs_prev, hnext11⟩)
        rw [hPi, hPi1]; linarith
      · have hPi1 : P (j0 + 1 + 1) ≤ 0 := by
          by_cases hn3 : sideSize r a 13 (j0 + 1 + 1) = 3
          · simp [P, h3', hn3]
          · simp [P, h3', hnext11, hn3]; norm_num
        rw [hPi]; linarith
    · have h3' : sideSize r a 13 (j0 + 1) ≠ 3 := by simpa [h3] using hj0.symm
      let Q : ZMod 13 → Bool := fun i => decide (sideSize r a 13 (i - 1) ≠ 3 ∧ sideSize r a 13 i ≠ 3)
      have hQt : ∃ i, Q i = true := ⟨j0 + 1, by simp [Q, h3, h3']⟩
      have hQf : ∃ i, Q i = false := by
        obtain ⟨in0, hin0⟩ := hex
        have hd := hdir_bound in0
        have h11 : sideSize r a 13 (in0 - 1) = 11 ∨ sideSize r a 13 in0 = 11 := by
          by_contra hno; rw [if_neg hno] at hd; split_ifs at hd <;> linarith
        refine ⟨in0, ?_⟩
        rcases h11 with h11l | h11r
        · have h2 := hside_11 in0 h11l; simp [Q, h2]
        · have h1 := hside_11' in0 h11r; simp [Q, h1]
      obtain ⟨_, ⟨i0, hi0f, hi0t⟩⟩ := zmod_exists_transition Q hQt hQf
      have h1t : sideSize r a 13 i0 ≠ 3 ∧ sideSize r a 13 (i0 + 1) ≠ 3 := by
        have h := hi0t; simp only [Q, add_sub_cancel_right, decide_eq_true_eq] at h; exact h
      have h0f : sideSize r a 13 (i0 - 1) = 3 := by
        have h : ¬ (sideSize r a 13 (i0 - 1) ≠ 3 ∧ sideSize r a 13 i0 ≠ 3) := by
          simpa [Q] using hi0f
        by_contra hc; exact h ⟨hc, h1t.1⟩
      have hne11 : sideSize r a 13 i0 ≠ 11 := fun h =>
        h1t.2 (hside_11 (i0 + 1) (by rw [add_sub_cancel_right]; exact h))
      have hle5 : sideSize r a 13 i0 ≤ 5 := by
        have h := (hnn_le5 (i0 + 1) (by rw [add_sub_cancel_right]; exact h1t.1) h1t.2).1
        rwa [add_sub_cancel_right] at h
      refine ⟨i0, ?_⟩
      have hd := hdir_bound i0
      have hin : 0 ≤ inTriCharge r (dartF r a 13 i0) := inTriCharge_nonneg r _
      unfold dartContrib
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (Or.inl ⟨h0f, hle5⟩)] at hd
      have hPi : P i0 = -7 / 2500 := by simp [P, h0f, hne11, h1t.1]
      have hPi1 : P (i0 + 1) = -22 / 1000 := by simp [P, h1t.1, h1t.2]
      rw [hPi, hPi1]; linarith
  obtain ⟨i0, hi0⟩ := htrig
  have hsum : ∑ i : ZMod 13, (dartContrib r (dartF r a 13 i) + P i - P (i + 1)) =
      (dartContrib r (dartF r a 13 i0) + P i0 - P (i0 + 1)) +
      ∑ i ∈ Finset.univ.erase i0, (dartContrib r (dartF r a 13 i) + P i - P (i + 1)) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
  rw [hsum]
  have hrest : (12 : ℚ) * (-7 / 1250) ≤
      ∑ i ∈ Finset.univ.erase i0, (dartContrib r (dartF r a 13 i) + P i - P (i + 1)) := by
    have h1 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ.erase i0) => hnorm i)
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, ZMod.card,
      nsmul_eq_mul] at h1
    norm_num at h1 ⊢; linarith
  linarith

private lemma faceCharge_pos_19 [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hmax : ∀ d, faceSize r d ≤ 105)
    (hk : ∀ v, 0 < curvature r v)
    (a : G.Dart) (hka : faceSize r a = 19)
    (hex : ∃ i0 : ZMod 19, directCharge r (dartF r a 19 i0) < 0) :
    0 < faceCharge r a := by
  have hk12 : 12 ≤ 19 := by omega
  have hkinL : inL 19 = true := by decide
  rw [faceCharge_eq_zmod_sum r a 19 hka (by omega)]
  let isAlt : ZMod 19 → Bool := fun i =>
    decide ((sideSize r a 19 (i - 1) = 4 ∧ sideSize r a 19 i = 5) ∨ (sideSize r a 19 (i - 1) = 5 ∧ sideSize r a 19 i = 4))
  have hdir_bound : ∀ i : ZMod 19,
      (if isAlt i = true then -11 / 6384
       else if (sideSize r a 19 (i - 1) = 4 ∨ sideSize r a 19 (i - 1) = 5 ∨ sideSize r a 19 i = 4 ∨ sideSize r a 19 i = 5) then 61 / 1596
       else 0) ≤ directCharge r (dartF r a 19 i) := by
    intro i
    unfold directCharge; rw [faceSize_dartF hka i]
    set L := fvec r (dartF r a 19 i).fst
    have hLs : L.Pairwise (· ≤ ·) := fvec_sorted r (dartF r a 19 i).fst
    have hlen : L.length = 3 ∨ L.length = 4 ∨ L.length = 5 := by
      rw [fvec_length]; have := hmin (dartF r a 19 i).fst; have := deg_le_five r hf hk (dartF r a 19 i).fst; omega
    have hge : ∀ x ∈ L, 3 ≤ x := fun x hx => by
      obtain ⟨d, _, rfl⟩ := (fvec_mem_iff r _ x).mp hx; exact hf d
    have hpos : 0 < listCurv L := by rw [← curvature_eq_listCurv]; exact hk _
    have hmem : 19 ∈ L := (fvec_mem_iff r _ 19).mpr ⟨dartF r a 19 i, rfl, faceSize_dartF hka i⟩
    rcases directVal_ge12_formula hLs hlen hge hpos hk12 hkinL hmem with
      ⟨_, h17, _⟩ | ⟨h45, _, hdv⟩ | ⟨h35, hdv⟩ | hdv
    · omega
    · rw [hdv]
      have halt : isAlt i = true := by
        rcases dart_ge12_sides_spec r hr hmin hf hmax hk a 19 hka hk12 i with ⟨_, _, _, hfv⟩ | ⟨_, hp, _⟩
        · change L = _ at hfv; rw [h45] at hfv; simp at hfv
        · change L.Perm _ at hp; rw [h45] at hp
          have h1m : sideSize r a 19 (i - 1) ∈ ([4, 5, 19] : List ℕ) := hp.mem_iff.mpr (by simp)
          have h2m : sideSize r a 19 i ∈ ([4, 5, 19] : List ℕ) := hp.mem_iff.mpr (by simp)
          have hc4 : ([sideSize r a 19 (i - 1), sideSize r a 19 i, 19] : List ℕ).count 4 = 1 := by rw [← hp.count_eq]; decide
          have hc5 : ([sideSize r a 19 (i - 1), sideSize r a 19 i, 19] : List ℕ).count 5 = 1 := by rw [← hp.count_eq]; decide
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h1m h2m
          simp only [isAlt, decide_eq_true_eq]
          rcases h1m with h1 | h1 | h1 <;> rcases h2m with h2 | h2 | h2
          · rw [h1, h2] at hc5; simp at hc5
          · exact Or.inl ⟨h1, h2⟩
          · rw [h1, h2] at hc5; simp at hc5
          · exact Or.inr ⟨h1, h2⟩
          · rw [h1, h2] at hc4; simp at hc4
          · rw [h1, h2] at hc4; simp at hc4
          · rw [h1, h2] at hc5; simp at hc5
          · rw [h1, h2] at hc4; simp at hc4
          · rw [h1, h2] at hc4; simp at hc4
      rw [if_pos halt]
    · rw [hdv]; split_ifs <;> norm_num
    · rw [hdv]
      rcases dart_ge12_sides_spec r hr hmin hf hmax hk a 19 hka hk12 i with ⟨_, hs1, hs2, hfv⟩ | ⟨_, hp, hcv⟩
      · change L = _ at hfv; rw [hfv]; unfold listCurv; simp; rw [if_neg (by simp [isAlt, hs1, hs2]), if_neg (by omega)]; norm_num
      · change listCurv L = _ at hcv; change L.Perm _ at hp; by_cases halt : isAlt i = true
        · exfalso
          have h45' : (sideSize r a 19 (i - 1) = 4 ∧ sideSize r a 19 i = 5) ∨ (sideSize r a 19 (i - 1) = 5 ∧ sideSize r a 19 i = 4) := by simpa [isAlt] using halt
          have hL45 : L = [4, 5, 19] := by
            rcases h45' with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2] at hp; exact list_eq_of_sorted_perm hLs (by decide) hp
            · rw [h1, h2] at hp; exact list_eq_of_sorted_perm hLs (by decide) (hp.trans perm3_sort.2.2.2.2)
          rw [hL45] at hdv; unfold directVal dartW listCurv at hdv; norm_num at hdv
        · rw [if_neg halt, hcv]
          have hnot45 : ¬ ((sideSize r a 19 (i - 1) = 4 ∧ sideSize r a 19 i = 5) ∨ (sideSize r a 19 (i - 1) = 5 ∧ sideSize r a 19 i = 4)) := by simpa [isAlt] using halt
          by_cases h45 : sideSize r a 19 (i - 1) = 4 ∨ sideSize r a 19 (i - 1) = 5 ∨ sideSize r a 19 i = 4 ∨ sideSize r a 19 i = 5
          · rw [if_pos h45]
            have hs1_3 : 3 ≤ sideSize r a 19 (i - 1) := hf _; have hs2_3 : 3 ≤ sideSize r a 19 i := hf _
            rcases h45 with h1 | h1 | h2 | h2
            · have h2_le4 : sideSize r a 19 i ≤ 4 := by
                by_contra h; have h6 : 6 ≤ sideSize r a 19 i := by omega
                rw [hcv, h1] at hpos; have ha := inv_le_inv_of_le (by omega : 0 < 6) h6; norm_num at ha; linarith
              have := inv_le_inv_of_le (sideSize_pos r hf a 19 i) h2_le4; rw [h1]; norm_num at this; linarith
            · have h2_eq3 : sideSize r a 19 i = 3 := by
                by_contra h; have h5 : 5 ≤ sideSize r a 19 i := by omega
                rw [hcv, h1] at hpos; have ha := inv_le_inv_of_le (by omega : 0 < 5) h5; norm_num at ha; linarith
              rw [h1, h2_eq3]; norm_num
            · have h1_le4 : sideSize r a 19 (i - 1) ≤ 4 := by
                by_contra h; have h6 : 6 ≤ sideSize r a 19 (i - 1) := by omega
                rw [hcv, h2] at hpos; have ha := inv_le_inv_of_le (by omega : 0 < 6) h6; norm_num at ha; linarith
              have := inv_le_inv_of_le (sideSize_pos r hf a 19 (i - 1)) h1_le4; rw [h2]; norm_num at this; linarith
            · have h1_eq3 : sideSize r a 19 (i - 1) = 3 := by
                by_contra h; have h5 : 5 ≤ sideSize r a 19 (i - 1) := by omega
                rw [hcv, h2] at hpos; have ha := inv_le_inv_of_le (by omega : 0 < 5) h5; norm_num at ha; linarith
              rw [h1_eq3, h2]; norm_num
          · rw [if_neg h45]
            have h1_le8 : sideSize r a 19 (i - 1) = 3 ∨ sideSize r a 19 i = 3 := by
              by_contra h; push Not at h
              have h16 : 6 ≤ sideSize r a 19 (i - 1) := by have := hf (dartF r a 19 (i - 1)).symm; change 3 ≤ sideSize r a 19 (i - 1) at this; omega
              have h26 : 6 ≤ sideSize r a 19 i := by have := hf (dartF r a 19 i).symm; change 3 ≤ sideSize r a 19 i at this; omega
              rw [hcv] at hpos
              have ha1 := inv_le_inv_of_le (by omega : 0 < 6) h16
              have ha2 := inv_le_inv_of_le (by omega : 0 < 6) h26; norm_num at ha1 ha2; linarith
            rcases h1_le8 with h1 | h2
            · have h2_le8 : sideSize r a 19 i ≤ 8 := by
                by_contra h; have h9 : 9 ≤ sideSize r a 19 i := by omega
                rw [hcv, h1] at hpos
                have ha := inv_le_inv_of_le (by omega : 0 < 9) h9; norm_num at ha; linarith
              have := inv_le_inv_of_le (sideSize_pos r hf a 19 i) h2_le8; rw [h1]; norm_num at this; linarith
            · have h1_le8' : sideSize r a 19 (i - 1) ≤ 8 := by
                by_contra h; have h9 : 9 ≤ sideSize r a 19 (i - 1) := by omega
                rw [hcv, h2] at hpos
                have ha := inv_le_inv_of_le (by omega : 0 < 9) h9; norm_num at ha; linarith
              have := inv_le_inv_of_le (sideSize_pos r hf a 19 (i - 1)) h1_le8'; rw [h2]; norm_num at this; linarith
  have hbound : ∀ i : ZMod 19,
      (if isAlt i = true then -11 / 6384
       else if (sideSize r a 19 (i - 1) = 4 ∨ sideSize r a 19 (i - 1) = 5 ∨ sideSize r a 19 i = 4 ∨ sideSize r a 19 i = 5) then 61 / 1596
       else 0) ≤ dartContrib r (dartF r a 19 i) := fun i => by
    unfold dartContrib; linarith [hdir_bound i, inTriCharge_nonneg r (dartF r a 19 i)]
  have hAt : ∃ i, isAlt i = true := by
    obtain ⟨i0, hi0⟩ := hex; refine ⟨i0, ?_⟩
    by_contra h; have hb := hdir_bound i0; rw [if_neg h] at hb; split_ifs at hb <;> linarith
  have hAf : ∃ i, isAlt i = false := by
    obtain ⟨j0, hj0⟩ := zmod_odd_exists_same_bool (by decide : 19 % 2 = 1) (fun i : ZMod 19 => decide (sideSize r a 19 i = 4))
    refine ⟨j0 + 1, ?_⟩
    by_cases h4 : sideSize r a 19 j0 = 4
    · have h4' : sideSize r a 19 (j0 + 1) = 4 := by simpa [h4] using hj0.symm
      simp [isAlt, h4, h4']
    · have h4' : sideSize r a 19 (j0 + 1) ≠ 4 := by simpa [h4] using hj0.symm
      simp [isAlt, h4, h4']
  obtain ⟨⟨i0, hi0t, hi0f⟩, _⟩ := zmod_exists_transition isAlt hAt hAf
  have hi01 : 61 / 1596 ≤ dartContrib r (dartF r a 19 (i0 + 1)) := by
    have hb := hbound (i0 + 1)
    rw [if_neg (by simp [hi0f])] at hb
    have h45 : sideSize r a 19 (i0 + 1 - 1) = 4 ∨ sideSize r a 19 (i0 + 1 - 1) = 5 ∨ sideSize r a 19 (i0 + 1) = 4 ∨ sideSize r a 19 (i0 + 1) = 5 := by
      rw [add_sub_cancel_right]
      have ht : (sideSize r a 19 (i0 - 1) = 4 ∧ sideSize r a 19 i0 = 5) ∨ (sideSize r a 19 (i0 - 1) = 5 ∧ sideSize r a 19 i0 = 4) := by simpa [isAlt] using hi0t
      rcases ht with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
    rw [if_pos h45] at hb; exact hb
  have hall : ∀ i : ZMod 19, -11 / 6384 ≤ dartContrib r (dartF r a 19 i) := by
    intro i; have hb := hbound i; split_ifs at hb <;> linarith
  have hsum : ∑ i : ZMod 19, dartContrib r (dartF r a 19 i) =
      dartContrib r (dartF r a 19 (i0 + 1)) +
      ∑ i ∈ Finset.univ.erase (i0 + 1), dartContrib r (dartF r a 19 i) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ (i0 + 1))).symm
  rw [hsum]
  have hrest : (18 : ℚ) * (-11 / 6384) ≤
      ∑ i ∈ Finset.univ.erase (i0 + 1), dartContrib r (dartF r a 19 i) := by
    have h1 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ.erase (i0 + 1)) => hall i)
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
      nsmul_eq_mul] at h1
    norm_num at h1 ⊢; linarith
  linarith

private lemma faceCharge_pos_11 [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hmax : ∀ d, faceSize r d ≤ 105)
    (hk : ∀ v, 0 < curvature r v)
    (hno11 : ∀ v, fvec r v ≠ [3, 3, 4, 11])
    (a : G.Dart) (hka : faceSize r a = 11)
    (hex : ∃ i0 : ZMod 11, directCharge r (dartF r a 11 i0) < 0) :
    0 < faceCharge r a := by
  rw [faceCharge_eq_zmod_sum r a 11 hka (by omega)]
  let isAlt : ZMod 11 → Bool := fun i =>
    decide ((sideSize r a 11 (i - 1) = 4 ∧ sideSize r a 11 i = 6) ∨ (sideSize r a 11 (i - 1) = 6 ∧ sideSize r a 11 i = 4))
  have hdir_bound : ∀ i : ZMod 11,
      (if isAlt i = true then -3 / 1540
       else if (sideSize r a 11 (i - 1) = 4 ∨ sideSize r a 11 (i - 1) = 6 ∨ sideSize r a 11 i = 4 ∨ sideSize r a 11 i = 6) then 29 / 924
       else 0) ≤ directCharge r (dartF r a 11 i) := by
    intro i
    unfold directCharge; rw [faceSize_dartF hka i]
    set L := fvec r (dartF r a 11 i).fst
    have hLs : L.Pairwise (· ≤ ·) := fvec_sorted r (dartF r a 11 i).fst
    have hlen : L.length = 3 ∨ L.length = 4 ∨ L.length = 5 := by
      rw [fvec_length]; have := hmin (dartF r a 11 i).fst; have := deg_le_five r hf hk (dartF r a 11 i).fst; omega
    have hge : ∀ x ∈ L, 3 ≤ x := fun x hx => by
      obtain ⟨d, _, rfl⟩ := (fvec_mem_iff r _ x).mp hx; exact hf d
    have hle : ∀ x ∈ L, x ≤ 105 := fun x hx => by
      obtain ⟨d, _, rfl⟩ := (fvec_mem_iff r _ x).mp hx; exact hmax d
    have hpos : 0 < listCurv L := by rw [← curvature_eq_listCurv]; exact hk _
    have hsides := dartF_side_sizes r a 11 hka (by omega) i
    by_cases h46 : sideSize r a 11 (i - 1) = 4 ∨ sideSize r a 11 (i - 1) = 6 ∨ sideSize r a 11 i = 4 ∨ sideSize r a 11 i = 6
    · -- Any vertex on an 11-gon with side 4 or 6 must have deg = 3 (since [3,3,4,11] is excluded!)
      have hdeg3 : Nat.card (G.neighborSet (dartF r a 11 i).fst) = 3 ∧
          L.Perm [sideSize r a 11 (i - 1), sideSize r a 11 i, 11] ∧
          listCurv L = -1 / 2 + (sideSize r a 11 (i - 1) : ℚ)⁻¹ + (sideSize r a 11 i : ℚ)⁻¹ + (11 : ℚ)⁻¹ := by
        rcases fvec_of_dart_sides r hr hmin hf hmax hk (dartF r a 11 i) with ⟨h3, hp⟩ | ⟨h4, hp⟩ | ⟨h5, hp⟩
        · rw [hsides.1, hsides.2.1, hsides.2.2] at hp
          have hp' : L.Perm [sideSize r a 11 (i - 1), sideSize r a 11 i, 11] := hp.trans perm3_sort.1
          exact ⟨h3, hp', by rw [listCurv_perm hp']; unfold listCurv; simp; ring⟩
        · exfalso
          rw [hsides.1, hsides.2.1, hsides.2.2] at hp
          rw [listCurv_perm hp] at hpos; unfold listCurv at hpos; simp at hpos
          set x := faceSize r (r (r (dartF r a 11 i)))
          have hx3 : 3 ≤ x := hf _; have h1_3 : 3 ≤ sideSize r a 11 (i - 1) := hf _; have h2_3 : 3 ≤ sideSize r a 11 i := hf _
          rcases h46 with h | h | h | h
          · rw [h] at hpos
            have hx_eq3 : x = 3 := by
              by_contra hn; have h4' : 4 ≤ x := by omega
              have ha := inv_le_inv_of_le (by omega : 0 < 4) h4'
              have hb := inv_le_inv_of_le (by omega : 0 < 3) h2_3; norm_num at ha hb; linarith
            have h2_eq3 : sideSize r a 11 i = 3 := by
              by_contra hn; have h4' : 4 ≤ sideSize r a 11 i := by omega
              have ha := inv_le_inv_of_le (by omega : 0 < 4) h4'
              rw [hx_eq3] at hpos; norm_num at ha; linarith
            rw [h, h2_eq3, hx_eq3] at hp
            exact hno11 _ (list_eq_of_sorted_perm hLs (by decide)
              (hp.trans ((List.Perm.swap 3 11 [3, 4]).trans
                ((List.Perm.cons 3 (List.Perm.swap 3 11 [4])).trans
                  (List.Perm.cons 3 (List.Perm.cons 3 (List.Perm.swap 4 11 [])))))))
          · rw [h] at hpos
            have ha := inv_le_inv_of_le (by omega : 0 < 3) h2_3
            have hb := inv_le_inv_of_le (by omega : 0 < 3) hx3; norm_num at ha hb; linarith
          · rw [h] at hpos
            have hx_eq3 : x = 3 := by
              by_contra hn; have h4' : 4 ≤ x := by omega
              have ha := inv_le_inv_of_le (by omega : 0 < 4) h4'
              have hb := inv_le_inv_of_le (by omega : 0 < 3) h1_3; norm_num at ha hb; linarith
            have h1_eq3 : sideSize r a 11 (i - 1) = 3 := by
              by_contra hn; have h4' : 4 ≤ sideSize r a 11 (i - 1) := by omega
              have ha := inv_le_inv_of_le (by omega : 0 < 4) h4'
              rw [hx_eq3] at hpos; norm_num at ha; linarith
            rw [h, h1_eq3, hx_eq3] at hp
            exact hno11 _ (list_eq_of_sorted_perm hLs (by decide)
              (hp.trans ((List.Perm.swap 4 11 [3, 3]).trans
                ((List.Perm.cons 4 (List.Perm.swap 3 11 [3])).trans
                  ((List.Perm.cons 4 (List.Perm.cons 3 (List.Perm.swap 3 11 []))).trans
                    ((List.Perm.swap 3 4 [3, 11]).trans
                      (List.Perm.cons 3 (List.Perm.swap 3 4 [11]))))))))
          · rw [h] at hpos
            have ha := inv_le_inv_of_le (by omega : 0 < 3) h1_3
            have hb := inv_le_inv_of_le (by omega : 0 < 3) hx3; norm_num at ha hb; linarith
        · exfalso
          rw [hsides.1, hsides.2.1, hsides.2.2] at hp
          rw [listCurv_perm hp] at hpos; unfold listCurv at hpos; simp at hpos
          have ha := inv_le_inv_of_le (by omega : 0 < 3) (sideSize_ge3 r hf a 11 (i - 1))
          have hb := inv_le_inv_of_le (by omega : 0 < 3) (sideSize_ge3 r hf a 11 i)
          have hc := inv_le_inv_of_le (by omega : 0 < 3) (hf (r (r (dartF r a 11 i))))
          have hd := inv_le_inv_of_le (by omega : 0 < 3) (hf (r (r (r (dartF r a 11 i)))))
          norm_num at ha hb hc hd; linarith
      obtain ⟨_, hp, hcv⟩ := hdeg3
      have h1_3 : 3 ≤ sideSize r a 11 (i - 1) := hf _; have h2_3 : 3 ≤ sideSize r a 11 i := hf _
      have hpair_cases : (sideSize r a 11 (i - 1) = 4 ∧ sideSize r a 11 i = 6) ∨ (sideSize r a 11 (i - 1) = 6 ∧ sideSize r a 11 i = 4) ∨
          (sideSize r a 11 (i - 1) = 4 ∧ sideSize r a 11 i = 4) ∨
          (sideSize r a 11 (i - 1) = 4 ∧ (sideSize r a 11 i = 3 ∨ sideSize r a 11 i = 5)) ∨ (sideSize r a 11 i = 4 ∧ (sideSize r a 11 (i - 1) = 3 ∨ sideSize r a 11 (i - 1) = 5)) ∨
          (sideSize r a 11 (i - 1) = 6 ∧ sideSize r a 11 i = 3) ∨ (sideSize r a 11 i = 6 ∧ sideSize r a 11 (i - 1) = 3) := by
        rw [hcv] at hpos
        rcases h46 with h1 | h1 | h2 | h2
        · have h2_le6 : sideSize r a 11 i ≤ 6 := by
            by_contra h; have h7 : 7 ≤ sideSize r a 11 i := by omega
            rw [h1] at hpos
            have ha := inv_le_inv_of_le (by omega : 0 < 7) h7; norm_num at ha; linarith
          omega
        · have h2_le4 : sideSize r a 11 i ≤ 4 := by
            by_contra h; have h5 : 5 ≤ sideSize r a 11 i := by omega
            rw [h1] at hpos
            have ha := inv_le_inv_of_le (by omega : 0 < 5) h5; norm_num at ha; linarith
          omega
        · have h1_le6 : sideSize r a 11 (i - 1) ≤ 6 := by
            by_contra h; have h7 : 7 ≤ sideSize r a 11 (i - 1) := by omega
            rw [h2] at hpos
            have ha := inv_le_inv_of_le (by omega : 0 < 7) h7; norm_num at ha; linarith
          omega
        · have h1_le4 : sideSize r a 11 (i - 1) ≤ 4 := by
            by_contra h; have h5 : 5 ≤ sideSize r a 11 (i - 1) := by omega
            rw [h2] at hpos
            have ha := inv_le_inv_of_le (by omega : 0 < 5) h5; norm_num at ha; linarith
          omega
      rcases hpair_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩
      · have hL : L = [4, 6, 11] := list_eq_of_sorted_perm hLs (by decide) (by rw [h1, h2] at hp; exact hp)
        rw [if_pos (by simp [isAlt, h1, h2]), hL]; unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
      · have hL : L = [4, 6, 11] := list_eq_of_sorted_perm hLs (by decide)
          (by rw [h1, h2] at hp; exact hp.trans perm3_sort.2.2.2.2)
        rw [if_pos (by simp [isAlt, h1, h2]), hL]; unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
      · have hL : L = [4, 4, 11] := list_eq_of_sorted_perm hLs (by decide) (by rw [h1, h2] at hp; exact hp)
        rw [if_neg (by simp [isAlt, h1, h2]), if_pos h46, hL]; unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
      · have hL : L = [3, 4, 11] := list_eq_of_sorted_perm hLs (by decide)
          (by rw [h1, h2] at hp; exact hp.trans perm3_sort.2.2.2.2)
        rw [if_neg (by simp [isAlt, h1, h2]), if_pos h46, hL]; unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
      · have hL : L = [4, 5, 11] := list_eq_of_sorted_perm hLs (by decide) (by rw [h1, h2] at hp; exact hp)
        rw [if_neg (by simp [isAlt, h1, h2]), if_pos h46, hL]; unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
      · have hL : L = [3, 4, 11] := list_eq_of_sorted_perm hLs (by decide) (by rw [h1, h2] at hp; exact hp)
        rw [if_neg (by simp [isAlt, h1, h2]), if_pos h46, hL]; unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
      · have hL : L = [4, 5, 11] := list_eq_of_sorted_perm hLs (by decide)
          (by rw [h1, h2] at hp; exact hp.trans perm3_sort.2.2.2.2)
        rw [if_neg (by simp [isAlt, h1, h2]), if_pos h46, hL]; unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
      · have hL : L = [3, 6, 11] := list_eq_of_sorted_perm hLs (by decide)
          (by rw [h1, h2] at hp; exact hp.trans perm3_sort.2.2.2.2)
        rw [if_neg (by simp [isAlt, h1, h2]), if_pos h46, hL]; unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
      · have hL : L = [3, 6, 11] := list_eq_of_sorted_perm hLs (by decide) (by rw [h1, h2] at hp; exact hp)
        rw [if_neg (by simp [isAlt, h1, h2]), if_pos h46, hL]; unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
    · rw [if_neg (by simp only [isAlt, decide_eq_true_eq]; tauto), if_neg h46]
      by_cases hdef : listCurv L < 1 / 105
      · obtain ⟨a1, b1, c1, hL, hcas⟩ := deficit_classification hLs hlen hge hle (hno11 _) hpos hdef
        have h11m : 11 ∈ L := (fvec_mem_iff r _ 11).mpr ⟨dartF r a 11 i, rfl, hsides.1⟩
        rw [hL] at h11m ⊢
        rcases hcas with ⟨rfl, rfl, hc1, hc2⟩ | ⟨rfl, rfl, hc1, hc2⟩ | ⟨rfl, rfl, hc | hc⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hc | hc⟩ | ⟨rfl, rfl, hc | hc | hc⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · simp at h11m; omega
        · simp at h11m; omega
        · subst hc; simp at h11m
        · subst hc; simp at h11m
        · simp at h11m
        · subst hc; unfold directVal dartW; norm_num [is35L, inL, maxInL]
        · subst hc; unfold directVal dartW; norm_num [is35L, inL, maxInL]
        · subst hc; simp at h11m
        · subst hc; simp at h11m
        · subst hc; simp at h11m
        · exfalso
          rcases fvec_of_dart_sides r hr hmin hf hmax hk (dartF r a 11 i) with ⟨_, hp⟩ | ⟨h4, _⟩ | ⟨h5, _⟩
          · change L.Perm _ at hp; rw [hsides.1, hsides.2.1, hsides.2.2, hL] at hp
            have h4m : 4 ∈ [11, sideSize r a 11 i, sideSize r a 11 (i - 1)] := hp.mem_iff.mp (by simp)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h4m
            rcases h4m with h | h | h <;> tauto
          · have : L.length = 4 := by rw [fvec_length]; exact h4
            rw [hL] at this; simp at this
          · have : L.length = 5 := by rw [fvec_length]; exact h5
            rw [hL] at this; simp at this
        · simp at h11m
      · exact directVal_nonneg_of_not_deficit (by linarith) 11
  have hbound : ∀ i : ZMod 11,
      (if isAlt i = true then -3 / 1540
       else if (sideSize r a 11 (i - 1) = 4 ∨ sideSize r a 11 (i - 1) = 6 ∨ sideSize r a 11 i = 4 ∨ sideSize r a 11 i = 6) then 29 / 924
       else 0) ≤ dartContrib r (dartF r a 11 i) := fun i => by
    unfold dartContrib; linarith [hdir_bound i, inTriCharge_nonneg r (dartF r a 11 i)]
  have hAt : ∃ i, isAlt i = true := by
    obtain ⟨i0, hi0⟩ := hex; refine ⟨i0, ?_⟩
    by_contra h; have hb := hdir_bound i0; rw [if_neg h] at hb; split_ifs at hb <;> linarith
  have hAf : ∃ i, isAlt i = false := by
    obtain ⟨j0, hj0⟩ := zmod_odd_exists_same_bool (by decide : 11 % 2 = 1) (fun i : ZMod 11 => decide (sideSize r a 11 i = 4))
    refine ⟨j0 + 1, ?_⟩
    by_cases h4 : sideSize r a 11 j0 = 4
    · have h4' : sideSize r a 11 (j0 + 1) = 4 := by simpa [h4] using hj0.symm
      simp [isAlt, h4, h4']
    · have h4' : sideSize r a 11 (j0 + 1) ≠ 4 := by simpa [h4] using hj0.symm
      simp [isAlt, h4, h4']
  obtain ⟨⟨i0, hi0t, hi0f⟩, _⟩ := zmod_exists_transition isAlt hAt hAf
  have hi01 : 29 / 924 ≤ dartContrib r (dartF r a 11 (i0 + 1)) := by
    have hb := hbound (i0 + 1)
    rw [if_neg (by simp [hi0f])] at hb
    have h46 : sideSize r a 11 (i0 + 1 - 1) = 4 ∨ sideSize r a 11 (i0 + 1 - 1) = 6 ∨ sideSize r a 11 (i0 + 1) = 4 ∨ sideSize r a 11 (i0 + 1) = 6 := by
      rw [add_sub_cancel_right]
      have ht : (sideSize r a 11 (i0 - 1) = 4 ∧ sideSize r a 11 i0 = 6) ∨ (sideSize r a 11 (i0 - 1) = 6 ∧ sideSize r a 11 i0 = 4) := by simpa [isAlt] using hi0t
      rcases ht with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
    rw [if_pos h46] at hb; exact hb
  have hall : ∀ i : ZMod 11, -3 / 1540 ≤ dartContrib r (dartF r a 11 i) := by
    intro i; have hb := hbound i; split_ifs at hb <;> linarith
  have hsum : ∑ i : ZMod 11, dartContrib r (dartF r a 11 i) =
      dartContrib r (dartF r a 11 (i0 + 1)) +
      ∑ i ∈ Finset.univ.erase (i0 + 1), dartContrib r (dartF r a 11 i) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ (i0 + 1))).symm
  rw [hsum]
  have hrest : (10 : ℚ) * (-3 / 1540) ≤
      ∑ i ∈ Finset.univ.erase (i0 + 1), dartContrib r (dartF r a 11 i) := by
    have h1 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ.erase (i0 + 1)) => hall i)
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
      nsmul_eq_mul] at h1
    norm_num at h1 ⊢; linarith
  linarith

private lemma dir_bound_9 [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hmax : ∀ d, faceSize r d ≤ 105)
    (hk : ∀ v, 0 < curvature r v)
    (hno11 : ∀ v, fvec r v ≠ [3, 3, 4, 11])
    (a : G.Dart) (hka : faceSize r a = 9) (i : ZMod 9) :
    let isAlt : ZMod 9 → Bool := fun j =>
      decide ((sideSize r a 9 (j - 1) = 4 ∧ sideSize r a 9 j = 7) ∨
              (sideSize r a 9 (j - 1) = 7 ∧ sideSize r a 9 j = 4))
    (if isAlt i = true then -1 / 180
     else if (sideSize r a 9 (i - 1) = 4 ∧ sideSize r a 9 i = 4) ∨
             (sideSize r a 9 (i - 1) = 7 ∧ sideSize r a 9 i ≠ 4) ∨
             (sideSize r a 9 (i - 1) ≠ 4 ∧ sideSize r a 9 i = 7) then 7 / 90
     else if sideSize r a 9 (i - 1) = 4 ∨ sideSize r a 9 i = 4 then 23 / 1260
     else 0) ≤ directCharge r (dartF r a 9 i) := by
  intro isAlt
  unfold directCharge; rw [faceSize_dartF hka i]
  set L := fvec r (dartF r a 9 i).fst
  have hLs : L.Pairwise (· ≤ ·) := fvec_sorted r (dartF r a 9 i).fst
  have hlen : L.length = 3 ∨ L.length = 4 ∨ L.length = 5 := by
    rw [fvec_length]; have := hmin (dartF r a 9 i).fst; have := deg_le_five r hf hk (dartF r a 9 i).fst; omega
  have hge : ∀ x ∈ L, 3 ≤ x := fun x hx => by
    obtain ⟨d, _, rfl⟩ := (fvec_mem_iff r _ x).mp hx; exact hf d
  have hle : ∀ x ∈ L, x ≤ 105 := fun x hx => by
    obtain ⟨d, _, rfl⟩ := (fvec_mem_iff r _ x).mp hx; exact hmax d
  have hpos : 0 < listCurv L := by rw [← curvature_eq_listCurv]; exact hk _
  have hsides := dartF_side_sizes r a 9 hka (by omega) i
  by_cases h47 : sideSize r a 9 (i - 1) = 4 ∨ sideSize r a 9 (i - 1) = 7 ∨ sideSize r a 9 i = 4 ∨ sideSize r a 9 i = 7
  · rcases fvec_of_dart_sides r hr hmin hf hmax hk (dartF r a 9 i) with ⟨h3, hp⟩ | ⟨h4, hp⟩ | ⟨h5, hp⟩
    · rw [hsides.1, hsides.2.1, hsides.2.2] at hp
      have hp' : L.Perm [sideSize r a 9 (i - 1), sideSize r a 9 i, 9] := hp.trans perm3_sort.1
      have hcv : listCurv L = -1 / 2 + (sideSize r a 9 (i - 1) : ℚ)⁻¹ + (sideSize r a 9 i : ℚ)⁻¹ + (9 : ℚ)⁻¹ := by
        rw [listCurv_perm hp']; unfold listCurv; simp; ring
      rw [hcv] at hpos
      have h1_3 : 3 ≤ sideSize r a 9 (i - 1) := hf _; have h2_3 : 3 ≤ sideSize r a 9 i := hf _
      have hpc : (sideSize r a 9 (i - 1) = 4 ∧ sideSize r a 9 i = 7) ∨ (sideSize r a 9 (i - 1) = 7 ∧ sideSize r a 9 i = 4) ∨
          (sideSize r a 9 (i - 1) = 4 ∧ sideSize r a 9 i = 4) ∨ (sideSize r a 9 (i - 1) = 7 ∧ sideSize r a 9 i = 3) ∨ (sideSize r a 9 i = 7 ∧ sideSize r a 9 (i - 1) = 3) ∨
          (sideSize r a 9 (i - 1) = 4 ∧ (sideSize r a 9 i = 3 ∨ sideSize r a 9 i = 5 ∨ sideSize r a 9 i = 6)) ∨
          (sideSize r a 9 i = 4 ∧ (sideSize r a 9 (i - 1) = 3 ∨ sideSize r a 9 (i - 1) = 5 ∨ sideSize r a 9 (i - 1) = 6)) := by
        rcases h47 with h1 | h1 | h2 | h2
        · have h2_le7 : sideSize r a 9 i ≤ 7 := by
            by_contra h; have h8 : 8 ≤ sideSize r a 9 i := by omega
            rw [h1] at hpos
            have ha := inv_le_inv_of_le (by omega : 0 < 8) h8; norm_num at ha; linarith
          omega
        · have h2_le4 : sideSize r a 9 i ≤ 4 := by
            by_contra h; have h5 : 5 ≤ sideSize r a 9 i := by omega
            rw [h1] at hpos
            have ha := inv_le_inv_of_le (by omega : 0 < 5) h5; norm_num at ha; linarith
          omega
        · have h1_le7 : sideSize r a 9 (i - 1) ≤ 7 := by
            by_contra h; have h8 : 8 ≤ sideSize r a 9 (i - 1) := by omega
            rw [h2] at hpos
            have ha := inv_le_inv_of_le (by omega : 0 < 8) h8; norm_num at ha; linarith
          omega
        · have h1_le4 : sideSize r a 9 (i - 1) ≤ 4 := by
            by_contra h; have h5 : 5 ≤ sideSize r a 9 (i - 1) := by omega
            rw [h2] at hpos
            have ha := inv_le_inv_of_le (by omega : 0 < 5) h5; norm_num at ha; linarith
          omega
      rcases hpc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ |
          ⟨h1, h2 | h2 | h2⟩ | ⟨h2, h1 | h1 | h1⟩
      · have hL : L = [4, 7, 9] := list_eq_of_sorted_perm hLs (by decide) (by rw [h1, h2] at hp'; exact hp')
        rw [if_pos (by simp [isAlt, h1, h2]), hL]; unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
      · have hL : L = [4, 7, 9] := list_eq_of_sorted_perm hLs (by decide)
          (by rw [h1, h2] at hp'; exact hp'.trans perm3_sort.2.2.2.2)
        rw [if_pos (by simp [isAlt, h1, h2]), hL]; unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
      · have hL : L = [4, 4, 9] := list_eq_of_sorted_perm hLs (by decide) (by rw [h1, h2] at hp'; exact hp')
        rw [if_neg (by simp [isAlt, h1, h2]), if_pos (Or.inl ⟨h1, h2⟩), hL]; unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
      · have hL : L = [3, 7, 9] := list_eq_of_sorted_perm hLs (by decide)
          (by rw [h1, h2] at hp'; exact hp'.trans perm3_sort.2.2.2.2)
        rw [if_neg (by simp [isAlt, h1, h2]), if_pos (Or.inr (Or.inl ⟨h1, by omega⟩)), hL]; unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
      · have hL : L = [3, 7, 9] := list_eq_of_sorted_perm hLs (by decide) (by rw [h1, h2] at hp'; exact hp')
        rw [if_neg (by simp [isAlt, h1, h2]), if_pos (Or.inr (Or.inr ⟨by omega, h2⟩)), hL]; unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
      · have hL : L = [3, 4, 9] := list_eq_of_sorted_perm hLs (by decide)
          (by rw [h1, h2] at hp'; exact hp'.trans perm3_sort.2.2.2.2)
        rw [if_neg (by simp [isAlt, h1, h2]), if_neg (by omega), if_pos (Or.inl h1), hL]; unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
      · have hL : L = [4, 5, 9] := list_eq_of_sorted_perm hLs (by decide) (by rw [h1, h2] at hp'; exact hp')
        rw [if_neg (by simp [isAlt, h1, h2]), if_neg (by omega), if_pos (Or.inl h1), hL]; unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
      · have hL : L = [4, 6, 9] := list_eq_of_sorted_perm hLs (by decide) (by rw [h1, h2] at hp'; exact hp')
        rw [if_neg (by simp [isAlt, h1, h2]), if_neg (by omega), if_pos (Or.inl h1), hL]; unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
      · have hL : L = [3, 4, 9] := list_eq_of_sorted_perm hLs (by decide) (by rw [h1, h2] at hp'; exact hp')
        rw [if_neg (by simp [isAlt, h1, h2]), if_neg (by omega), if_pos (Or.inr h2), hL]; unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
      · have hL : L = [4, 5, 9] := list_eq_of_sorted_perm hLs (by decide)
          (by rw [h1, h2] at hp'; exact hp'.trans perm3_sort.2.2.2.2)
        rw [if_neg (by simp [isAlt, h1, h2]), if_neg (by omega), if_pos (Or.inr h2), hL]; unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
      · have hL : L = [4, 6, 9] := list_eq_of_sorted_perm hLs (by decide)
          (by rw [h1, h2] at hp'; exact hp'.trans perm3_sort.2.2.2.2)
        rw [if_neg (by simp [isAlt, h1, h2]), if_neg (by omega), if_pos (Or.inr h2), hL]; unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
    · -- deg = 4: only [3, 3, 4, 9] is possible!
      rw [hsides.1, hsides.2.1, hsides.2.2] at hp
      rw [listCurv_perm hp] at hpos; unfold listCurv at hpos; simp at hpos
      set x := faceSize r (r (r (dartF r a 9 i)))
      have hx3 : 3 ≤ x := hf _; have h1_3 : 3 ≤ sideSize r a 9 (i - 1) := hf _; have h2_3 : 3 ≤ sideSize r a 9 i := hf _
      rcases h47 with h | h | h | h
      · rw [h] at hpos
        have hx_eq3 : x = 3 := by
          by_contra hn; have h4' : 4 ≤ x := by omega
          have ha := inv_le_inv_of_le (by omega : 0 < 4) h4'
          have hb := inv_le_inv_of_le (by omega : 0 < 3) h2_3; norm_num at ha hb; linarith
        have h2_eq3 : sideSize r a 9 i = 3 := by
          by_contra hn; have h4' : 4 ≤ sideSize r a 9 i := by omega
          have ha := inv_le_inv_of_le (by omega : 0 < 4) h4'
          rw [hx_eq3] at hpos; norm_num at ha; linarith
        have hL : L = [3, 3, 4, 9] := list_eq_of_sorted_perm hLs (by decide)
          (by rw [h, h2_eq3, hx_eq3] at hp
              exact hp.trans ((List.Perm.swap 3 9 [3, 4]).trans
                ((List.Perm.cons 3 (List.Perm.swap 3 9 [4])).trans
                  (List.Perm.cons 3 (List.Perm.cons 3 (List.Perm.swap 4 9 []))))))
        rw [if_neg (by simp [isAlt, h, h2_eq3]), if_neg (by omega), if_pos (Or.inl h), hL]
        unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
      · exfalso; rw [h] at hpos
        have ha := inv_le_inv_of_le (by omega : 0 < 3) h2_3
        have hb := inv_le_inv_of_le (by omega : 0 < 3) hx3; norm_num at ha hb; linarith
      · rw [h] at hpos
        have hx_eq3 : x = 3 := by
          by_contra hn; have h4' : 4 ≤ x := by omega
          have ha := inv_le_inv_of_le (by omega : 0 < 4) h4'
          have hb := inv_le_inv_of_le (by omega : 0 < 3) h1_3; norm_num at ha hb; linarith
        have h1_eq3 : sideSize r a 9 (i - 1) = 3 := by
          by_contra hn; have h4' : 4 ≤ sideSize r a 9 (i - 1) := by omega
          have ha := inv_le_inv_of_le (by omega : 0 < 4) h4'
          rw [hx_eq3] at hpos; norm_num at ha; linarith
        have hL : L = [3, 3, 4, 9] := list_eq_of_sorted_perm hLs (by decide)
          (by rw [h, h1_eq3, hx_eq3] at hp
              exact hp.trans ((List.Perm.swap 4 9 [3, 3]).trans
                ((List.Perm.cons 4 (List.Perm.swap 3 9 [3])).trans
                  ((List.Perm.cons 4 (List.Perm.cons 3 (List.Perm.swap 3 9 []))).trans
                    ((List.Perm.swap 3 4 [3, 9]).trans
                      (List.Perm.cons 3 (List.Perm.swap 3 4 [9])))))))
        rw [if_neg (by simp [isAlt, h, h1_eq3]), if_neg (by omega), if_pos (Or.inr h), hL]
        unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
      · exfalso; rw [h] at hpos
        have ha := inv_le_inv_of_le (by omega : 0 < 3) h1_3
        have hb := inv_le_inv_of_le (by omega : 0 < 3) hx3; norm_num at ha hb; linarith
    · exfalso
      rw [hsides.1, hsides.2.1, hsides.2.2] at hp
      rw [listCurv_perm hp] at hpos; unfold listCurv at hpos; simp at hpos
      have ha := inv_le_inv_of_le (by omega : 0 < 3) (sideSize_ge3 r hf a 9 (i - 1))
      have hb := inv_le_inv_of_le (by omega : 0 < 3) (sideSize_ge3 r hf a 9 i)
      have hc := inv_le_inv_of_le (by omega : 0 < 3) (hf (r (r (dartF r a 9 i))))
      have hd := inv_le_inv_of_le (by omega : 0 < 3) (hf (r (r (r (dartF r a 9 i)))))
      norm_num at ha hb hc hd; linarith
  · rw [if_neg (by simp only [isAlt, decide_eq_true_eq]; tauto), if_neg (by tauto), if_neg (by tauto)]
    by_cases hdef : listCurv L < 1 / 105
    · obtain ⟨a1, b1, c1, hL, hcas⟩ := deficit_classification hLs hlen hge hle (hno11 _) hpos hdef
      have h9m : 9 ∈ L := (fvec_mem_iff r _ 9).mpr ⟨dartF r a 9 i, rfl, hsides.1⟩
      rw [hL] at h9m ⊢
      rcases hcas with ⟨rfl, rfl, hc1, hc2⟩ | ⟨rfl, rfl, hc1, hc2⟩ | ⟨rfl, rfl, hc | hc⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hc | hc⟩ | ⟨rfl, rfl, hc | hc | hc⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · simp at h9m; omega
      · simp at h9m; omega
      · subst hc; unfold directVal dartW; norm_num [is35L, inL, maxInL]
      · subst hc; unfold directVal dartW; norm_num [is35L, inL, maxInL]
      · simp at h9m
      · subst hc; simp at h9m
      · subst hc; simp at h9m
      · subst hc; simp at h9m
      · subst hc; simp at h9m
      · subst hc; simp at h9m
      · simp at h9m
      · exfalso
        rcases fvec_of_dart_sides r hr hmin hf hmax hk (dartF r a 9 i) with ⟨_, hp⟩ | ⟨h4, _⟩ | ⟨h5, _⟩
        · change L.Perm _ at hp; rw [hsides.1, hsides.2.1, hsides.2.2, hL] at hp
          have h4m : 4 ∈ [9, sideSize r a 9 i, sideSize r a 9 (i - 1)] := hp.mem_iff.mp (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h4m
          rcases h4m with h | h | h <;> tauto
        · have : L.length = 4 := by rw [fvec_length]; exact h4
          rw [hL] at this; simp at this
        · have : L.length = 5 := by rw [fvec_length]; exact h5
          rw [hL] at this; simp at this
    · exact directVal_nonneg_of_not_deficit (by linarith) 9

private lemma faceCharge_pos_9 [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hmax : ∀ d, faceSize r d ≤ 105)
    (hk : ∀ v, 0 < curvature r v)
    (hno11 : ∀ v, fvec r v ≠ [3, 3, 4, 11])
    (a : G.Dart) (hka : faceSize r a = 9)
    (hex : ∃ i0 : ZMod 9, directCharge r (dartF r a 9 i0) < 0) :
    0 < faceCharge r a := by
  classical
  rw [faceCharge_eq_zmod_sum r a 9 hka (by omega)]
  let isAlt : ZMod 9 → Bool := fun i =>
    decide ((sideSize r a 9 (i - 1) = 4 ∧ sideSize r a 9 i = 7) ∨ (sideSize r a 9 (i - 1) = 7 ∧ sideSize r a 9 i = 4))
  have hdir_bound : ∀ i : ZMod 9,
      (if isAlt i = true then -1 / 180
       else if (sideSize r a 9 (i - 1) = 4 ∧ sideSize r a 9 i = 4) ∨ (sideSize r a 9 (i - 1) = 7 ∧ sideSize r a 9 i ≠ 4) ∨ (sideSize r a 9 (i - 1) ≠ 4 ∧ sideSize r a 9 i = 7) then 7 / 90
       else if sideSize r a 9 (i - 1) = 4 ∨ sideSize r a 9 i = 4 then 23 / 1260
       else 0) ≤ directCharge r (dartF r a 9 i) :=
    dir_bound_9 r hr hmin hf hmax hk hno11 a hka
  have hbound : ∀ i : ZMod 9,
      (if isAlt i = true then -1 / 180
       else if (sideSize r a 9 (i - 1) = 4 ∧ sideSize r a 9 i = 4) ∨ (sideSize r a 9 (i - 1) = 7 ∧ sideSize r a 9 i ≠ 4) ∨ (sideSize r a 9 (i - 1) ≠ 4 ∧ sideSize r a 9 i = 7) then 7 / 90
       else if sideSize r a 9 (i - 1) = 4 ∨ sideSize r a 9 i = 4 then 23 / 1260
       else 0) ≤ dartContrib r (dartF r a 9 i) := fun i => by
    unfold dartContrib; linarith [hdir_bound i, inTriCharge_nonneg r (dartF r a 9 i)]
  have hall : ∀ i : ZMod 9, -1 / 180 ≤ dartContrib r (dartF r a 9 i) := by
    intro i; have hb := hbound i; split_ifs at hb <;> linarith
  by_cases hbig : ∃ i0 : ZMod 9, isAlt i0 = false ∧
      ((sideSize r a 9 (i0 - 1) = 4 ∧ sideSize r a 9 i0 = 4) ∨ (sideSize r a 9 (i0 - 1) = 7 ∧ sideSize r a 9 i0 ≠ 4) ∨ (sideSize r a 9 (i0 - 1) ≠ 4 ∧ sideSize r a 9 i0 = 7))
  · obtain ⟨i0, hf0, hcond⟩ := hbig
    have hi0 : 7 / 90 ≤ dartContrib r (dartF r a 9 i0) := by
      have hb := hbound i0; rw [if_neg (by simp [hf0]), if_pos hcond] at hb; exact hb
    have hsum : ∑ i : ZMod 9, dartContrib r (dartF r a 9 i) =
        dartContrib r (dartF r a 9 i0) + ∑ i ∈ Finset.univ.erase i0, dartContrib r (dartF r a 9 i) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
    rw [hsum]
    have hrest : (8 : ℚ) * (-1 / 180) ≤ ∑ i ∈ Finset.univ.erase i0, dartContrib r (dartF r a 9 i) := by
      have h1 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ.erase i0) => hall i)
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
        nsmul_eq_mul] at h1
      norm_num at h1 ⊢; linarith
    linarith
  · -- Every 7 has 4 on both sides, and no (4, 4)!
    have h7_sides : ∀ i : ZMod 9, sideSize r a 9 i = 7 → sideSize r a 9 (i - 1) = 4 ∧ sideSize r a 9 (i + 1) = 4 := by
      intro i h7
      constructor
      · by_contra hne
        have hf0 : isAlt i = false := by simp [isAlt, hne, h7]
        exact hbig ⟨i, hf0, Or.inr (Or.inr ⟨hne, h7⟩)⟩
      · by_contra hne
        have hf0 : isAlt (i + 1) = false := by simp [isAlt, hne, h7, add_sub_cancel_right]
        exact hbig ⟨i + 1, hf0, Or.inr (Or.inl ⟨by rw [add_sub_cancel_right]; exact h7, hne⟩)⟩
    have hno44 : ∀ i : ZMod 9, ¬ (sideSize r a 9 (i - 1) = 4 ∧ sideSize r a 9 i = 4) := by
      intro i ⟨h1, h2⟩
      exact hbig ⟨i, by simp [isAlt, h1, h2], Or.inl ⟨h1, h2⟩⟩
    have hAt : ∃ i, isAlt i = true := by
      obtain ⟨i0, hi0⟩ := hex; refine ⟨i0, ?_⟩
      by_contra h; have hb := hdir_bound i0; rw [if_neg h] at hb; split_ifs at hb <;> linarith
    have hAf : ∃ i, isAlt i = false := by
      obtain ⟨j0, hj0⟩ := zmod_odd_exists_same_bool (by decide : 9 % 2 = 1) (fun i : ZMod 9 => decide (sideSize r a 9 i = 4))
      refine ⟨j0 + 1, ?_⟩
      by_cases h4 : sideSize r a 9 j0 = 4
      · have h4' : sideSize r a 9 (j0 + 1) = 4 := by simpa [h4] using hj0.symm
        simp [isAlt, h4, h4']
      · have h4' : sideSize r a 9 (j0 + 1) ≠ 4 := by simpa [h4] using hj0.symm
        simp [isAlt, h4, h4']
    obtain ⟨⟨i1, hi1t, hi1f⟩, ⟨i2, hi2f, hi2t⟩⟩ := zmod_exists_transition isAlt hAt hAf
    -- i1 + 1 has s(i1) = 4, s(i1+1) != 4,7; i2 has s(i2) = 4, s(i2-1) != 4,7
    have hs_i1 : sideSize r a 9 i1 = 4 := by
      have ht : (sideSize r a 9 (i1 - 1) = 4 ∧ sideSize r a 9 i1 = 7) ∨ (sideSize r a 9 (i1 - 1) = 7 ∧ sideSize r a 9 i1 = 4) := by simpa [isAlt] using hi1t
      rcases ht with ⟨_, h7⟩ | ⟨_, h4⟩
      · exfalso; have h4' := (h7_sides i1 h7).2
        have : isAlt (i1 + 1) = true := by simp [isAlt, h7, h4']
        rw [this] at hi1f; exact Bool.noConfusion hi1f
      · exact h4
    have hs_i2 : sideSize r a 9 i2 = 4 := by
      have ht : (sideSize r a 9 (i2 + 1 - 1) = 4 ∧ sideSize r a 9 (i2 + 1) = 7) ∨ (sideSize r a 9 (i2 + 1 - 1) = 7 ∧ sideSize r a 9 (i2 + 1) = 4) := by
        simpa [isAlt] using hi2t
      rw [add_sub_cancel_right] at ht
      rcases ht with ⟨h4, _⟩ | ⟨h7, _⟩
      · exact h4
      · exfalso; have h4' := (h7_sides i2 h7).1
        have : isAlt i2 = true := by simp [isAlt, h7, h4']
        rw [this] at hi2f; exact Bool.noConfusion hi2f
    have hne_i12 : i1 + 1 ≠ i2 := by
      intro heq
      have : sideSize r a 9 (i2 - 1) = 4 := by rw [← heq, add_sub_cancel_right]; exact hs_i1
      exact hno44 i2 ⟨this, hs_i2⟩
    have hv1 : 23 / 1260 ≤ dartContrib r (dartF r a 9 (i1 + 1)) := by
      have hb := hbound (i1 + 1)
      rw [if_neg (by simp [hi1f])] at hb
      have hnb : ¬ ((sideSize r a 9 (i1 + 1 - 1) = 4 ∧ sideSize r a 9 (i1 + 1) = 4) ∨ (sideSize r a 9 (i1 + 1 - 1) = 7 ∧ sideSize r a 9 (i1 + 1) ≠ 4) ∨
          (sideSize r a 9 (i1 + 1 - 1) ≠ 4 ∧ sideSize r a 9 (i1 + 1) = 7)) :=
        fun h => hbig ⟨i1 + 1, hi1f, h⟩
      rw [if_neg hnb, if_pos (Or.inl (by rw [add_sub_cancel_right]; exact hs_i1))] at hb; exact hb
    have hv2 : 23 / 1260 ≤ dartContrib r (dartF r a 9 i2) := by
      have hb := hbound i2
      rw [if_neg (by simp [hi2f])] at hb
      have hnb : ¬ ((sideSize r a 9 (i2 - 1) = 4 ∧ sideSize r a 9 i2 = 4) ∨ (sideSize r a 9 (i2 - 1) = 7 ∧ sideSize r a 9 i2 ≠ 4) ∨
          (sideSize r a 9 (i2 - 1) ≠ 4 ∧ sideSize r a 9 i2 = 7)) :=
        fun h => hbig ⟨i2, hi2f, h⟩
      rw [if_neg hnb, if_pos (Or.inr hs_i2)] at hb; exact hb
    let N := Finset.univ.filter (fun i : ZMod 9 => isAlt i = true)
    have hN_even : Even N.card := by
      let N1 := Finset.univ.filter (fun i : ZMod 9 => sideSize r a 9 i = 7)
      let N2 := Finset.univ.filter (fun i : ZMod 9 => sideSize r a 9 (i - 1) = 7)
      have hdisj : Disjoint N1 N2 := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        have h1 : sideSize r a 9 i = 7 := (Finset.mem_filter.mp hi1).2
        have h2 : sideSize r a 9 (i - 1) = 7 := (Finset.mem_filter.mp hi2).2
        have := (h7_sides i h1).1; omega
      have hunion : N = N1 ∪ N2 := by
        ext i; simp only [N, N1, N2, isAlt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, decide_eq_true_eq]
        constructor
        · rintro (⟨_, h7⟩ | ⟨h7, _⟩)
          · left; exact h7
          · right; exact h7
        · rintro (h7 | h7)
          · left; exact ⟨(h7_sides i h7).1, h7⟩
          · right; exact ⟨h7, by simpa [sub_add_cancel] using (h7_sides (i - 1) h7).2⟩
      have hcard_eq : N1.card = N2.card := by
        apply Finset.card_bij (fun i _ => i + 1)
        · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [add_sub_cancel_right]; exact (Finset.mem_filter.mp hi).2⟩
        · intro i _ j _ h; linear_combination h
        · intro j hj; exact ⟨j - 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, sub_add_cancel j 1⟩
      rw [hunion, Finset.card_union_of_disjoint hdisj, ← hcard_eq]
      exact ⟨N1.card, rfl⟩
    have hN_sub : N ⊆ (Finset.univ.erase (i1 + 1)).erase i2 := by
      intro i hi
      have hit : isAlt i = true := (Finset.mem_filter.mp hi).2
      apply Finset.mem_erase.mpr; refine ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ i⟩⟩
      · intro he; subst he; rw [hi2f] at hit; exact Bool.noConfusion hit
      · intro he; subst he; rw [hi1f] at hit; exact Bool.noConfusion hit
    have hN_le7 : N.card ≤ 7 := by
      have h1 := Finset.card_le_card hN_sub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_i12.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at h1
      exact h1
    have hN_le6 : N.card ≤ 6 := by obtain ⟨m, hm⟩ := hN_even; omega
    have hlow : ∀ i : ZMod 9,
        (if i = i1 + 1 ∨ i = i2 then (23 / 1260 : ℚ)
         else if i ∈ N then -1 / 180
         else 0) ≤ dartContrib r (dartF r a 9 i) := by
      intro i
      split_ifs with h12 hN
      · rcases h12 with rfl | rfl; exact hv1; exact hv2
      · exact hall i
      · have hf0 : isAlt i = false := by
          by_contra ht; apply hN; apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ i, ?_⟩
          cases h : isAlt i <;> simp_all
        have hb := hbound i; rw [if_neg (by simp [hf0])] at hb; split_ifs at hb <;> linarith
    have hsum_le := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (ZMod 9))) => hlow i)
    have heval : (∑ i : ZMod 9, if i = i1 + 1 ∨ i = i2 then (23 / 1260 : ℚ)
        else if i ∈ N then -1 / 180 else 0) = 2 * (23 / 1260) + (N.card : ℚ) * (-1 / 180) := by
      have hdisj : Disjoint ({i1 + 1, i2} : Finset (ZMod 9)) N := by
        rw [Finset.disjoint_left]; intro i hi hni
        have hmem := hN_sub hni
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1 rfl
        · exact (Finset.mem_erase.mp hmem).1 rfl
      have hrew : ∀ i : ZMod 9,
          (if i = i1 + 1 ∨ i = i2 then (23 / 1260 : ℚ) else if i ∈ N then -1 / 180 else 0) =
          (if i ∈ ({i1 + 1, i2} : Finset (ZMod 9)) then (23 / 1260 : ℚ) else 0) +
          (if i ∈ N then (-1 / 180 : ℚ) else 0) := by
        intro i
        by_cases h1 : i ∈ ({i1 + 1, i2} : Finset (ZMod 9))
        · have hnotN : i ∉ N := Finset.disjoint_left.mp hdisj h1
          have h1' : i = i1 + 1 ∨ i = i2 := by simpa using h1
          simp [h1, h1', hnotN]
        · have h1' : ¬ (i = i1 + 1 ∨ i = i2) := by simpa using h1
          simp [h1, h1']
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.sum_filter]
      have hf1 : Finset.univ.filter (fun i : ZMod 9 => i ∈ ({i1 + 1, i2} : Finset (ZMod 9))) = {i1 + 1, i2} := by ext i; simp
      have hf2 : Finset.univ.filter (fun i : ZMod 9 => i ∈ N) = N := by ext i; simp
      rw [hf1, hf2, Finset.sum_const, Finset.sum_const, Finset.card_pair hne_i12, nsmul_eq_mul, nsmul_eq_mul]
      norm_num
    rw [heval] at hsum_le
    have hNq : (N.card : ℚ) ≤ 6 := by exact_mod_cast hN_le6
    linarith

private lemma dir_bound_5 [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hmax : ∀ d, faceSize r d ≤ 105)
    (hk : ∀ v, 0 < curvature r v)
    (hno11 : ∀ v, fvec r v ≠ [3, 3, 4, 11])
    (a : G.Dart) (hka : faceSize r a = 5) (i : ZMod 5) :
    let isBig : ℕ → Bool := fun x => x == 17 || x == 18 || x == 19
    let isAlt : ZMod 5 → Bool := fun j =>
      decide ((sideSize r a 5 (j - 1) = 4 ∧ isBig (sideSize r a 5 j) = true) ∨
              (isBig (sideSize r a 5 (j - 1)) = true ∧ sideSize r a 5 j = 4))
    (if isAlt i = true then -11 / 2128
     else if (sideSize r a 5 (i - 1) = 4 ∧ sideSize r a 5 i = 4) ∨
             (isBig (sideSize r a 5 (i - 1)) = true ∧ sideSize r a 5 i ≠ 4) ∨
             (sideSize r a 5 (i - 1) ≠ 4 ∧ isBig (sideSize r a 5 i) = true) then 1 / 42
     else 0) ≤ directCharge r (dartF r a 5 i) := by
  intro isBig isAlt
  have hdeg3_of_big : ∀ i : ZMod 5, isBig (sideSize r a 5 (i - 1)) = true ∨ isBig (sideSize r a 5 i) = true →
      Nat.card (G.neighborSet (dartF r a 5 i).fst) = 3 ∧
      (fvec r (dartF r a 5 i).fst).Perm [sideSize r a 5 (i - 1), sideSize r a 5 i, 5] ∧
      listCurv (fvec r (dartF r a 5 i).fst) = -1 / 2 + (sideSize r a 5 (i - 1) : ℚ)⁻¹ + (sideSize r a 5 i : ℚ)⁻¹ + (5 : ℚ)⁻¹ := by
    intro i hbig
    have hsides := dartF_side_sizes r a 5 hka (by omega) i
    have hpos : 0 < listCurv (fvec r (dartF r a 5 i).fst) := by rw [← curvature_eq_listCurv]; exact hk _
    have hge17 : 17 ≤ sideSize r a 5 (i - 1) ∨ 17 ≤ sideSize r a 5 i := by
      rcases hbig with h | h <;> (simp only [isBig, Bool.or_eq_true, beq_iff_eq] at h; omega)
    rcases fvec_of_dart_sides r hr hmin hf hmax hk (dartF r a 5 i) with ⟨h3, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
    · rw [hsides.1, hsides.2.1, hsides.2.2] at hp
      have hp' := hp.trans perm3_sort.1
      exact ⟨h3, hp', by rw [listCurv_perm hp']; unfold listCurv; simp; ring⟩
    · exfalso; rw [hsides.1, hsides.2.1, hsides.2.2] at hp
      rw [listCurv_perm hp] at hpos; unfold listCurv at hpos; simp at hpos
      have hx := inv_le_inv_of_le (by omega : 0 < 3) (hf (r (r (dartF r a 5 i))))
      rcases hge17 with h | h
      · have h1 := inv_le_inv_of_le (by omega : 0 < 17) h
        have h2 := inv_le_inv_of_le (by omega : 0 < 3) (sideSize_ge3 r hf a 5 i); norm_num at h1 h2 hx; linarith
      · have h1 := inv_le_inv_of_le (by omega : 0 < 17) h
        have h2 := inv_le_inv_of_le (by omega : 0 < 3) (sideSize_ge3 r hf a 5 (i - 1)); norm_num at h1 h2 hx; linarith
    · exfalso; rw [hsides.1, hsides.2.1, hsides.2.2] at hp
      rw [listCurv_perm hp] at hpos; unfold listCurv at hpos; simp at hpos
      have hx := inv_le_inv_of_le (by omega : 0 < 3) (hf (r (r (dartF r a 5 i))))
      have hy := inv_le_inv_of_le (by omega : 0 < 3) (hf (r (r (r (dartF r a 5 i)))))
      rcases hge17 with h | h
      · have h1 := inv_le_inv_of_le (by omega : 0 < 17) h
        have h2 := inv_le_inv_of_le (by omega : 0 < 3) (sideSize_ge3 r hf a 5 i); norm_num at h1 h2 hx hy; linarith
      · have h1 := inv_le_inv_of_le (by omega : 0 < 17) h
        have h2 := inv_le_inv_of_le (by omega : 0 < 3) (sideSize_ge3 r hf a 5 (i - 1)); norm_num at h1 h2 hx hy; linarith
  unfold directCharge; rw [faceSize_dartF hka i]
  set L := fvec r (dartF r a 5 i).fst
  have hLs : L.Pairwise (· ≤ ·) := fvec_sorted r (dartF r a 5 i).fst
  have hlen : L.length = 3 ∨ L.length = 4 ∨ L.length = 5 := by
    rw [fvec_length]; have := hmin (dartF r a 5 i).fst; have := deg_le_five r hf hk (dartF r a 5 i).fst; omega
  have hge : ∀ x ∈ L, 3 ≤ x := fun x hx => by
    obtain ⟨d, _, rfl⟩ := (fvec_mem_iff r _ x).mp hx; exact hf d
  have hle : ∀ x ∈ L, x ≤ 105 := fun x hx => by
    obtain ⟨d, _, rfl⟩ := (fvec_mem_iff r _ x).mp hx; exact hmax d
  have hpos : 0 < listCurv L := by rw [← curvature_eq_listCurv]; exact hk _
  have hsides := dartF_side_sizes r a 5 hka (by omega) i
  by_cases hbig : isBig (sideSize r a 5 (i - 1)) = true ∨ isBig (sideSize r a 5 i) = true
  · obtain ⟨_, hp, hcv⟩ := hdeg3_of_big i hbig
    rw [hcv] at hpos
    have h1_3 : 3 ≤ sideSize r a 5 (i - 1) := hf _; have h2_3 : 3 ≤ sideSize r a 5 i := hf _
    rcases hbig with hb1 | hb2
    · have h1_cases : sideSize r a 5 (i - 1) = 17 ∨ sideSize r a 5 (i - 1) = 18 ∨ sideSize r a 5 (i - 1) = 19 := by
        simp only [isBig, Bool.or_eq_true, beq_iff_eq] at hb1; omega
      have h2_le4 : sideSize r a 5 i ≤ 4 := by
        by_contra h; have h5 : 5 ≤ sideSize r a 5 i := by omega
        have ha := inv_le_inv_of_le (by omega : 0 < 5) h5
        have hb := inv_le_inv_of_le (by omega : 0 < 17) (by omega : 17 ≤ sideSize r a 5 (i - 1)); norm_num at ha hb; linarith
      have h2_34 : sideSize r a 5 i = 3 ∨ sideSize r a 5 i = 4 := by omega
      rcases h1_cases with h1 | h1 | h1 <;> rcases h2_34 with h2 | h2
      · have hL : L = [3, 5, 17] := list_eq_of_sorted_perm hLs (by decide)
          (by rw [h1, h2] at hp; exact hp.trans perm3_sort.2.1)
        rw [if_neg (by simp [isAlt, h1, h2]), if_pos (Or.inr (Or.inl ⟨hb1, by omega⟩)), hL]
        unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
      · have hL : L = [4, 5, 17] := list_eq_of_sorted_perm hLs (by decide)
          (by rw [h1, h2] at hp; exact hp.trans perm3_sort.2.1)
        rw [if_pos (by simp [isAlt, hb1, h2]), hL]; unfold directVal dartW listCurv; norm_num
      · have hL : L = [3, 5, 18] := list_eq_of_sorted_perm hLs (by decide)
          (by rw [h1, h2] at hp; exact hp.trans perm3_sort.2.1)
        rw [if_neg (by simp [isAlt, h1, h2]), if_pos (Or.inr (Or.inl ⟨hb1, by omega⟩)), hL]
        unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
      · have hL : L = [4, 5, 18] := list_eq_of_sorted_perm hLs (by decide)
          (by rw [h1, h2] at hp; exact hp.trans perm3_sort.2.1)
        rw [if_pos (by simp [isAlt, hb1, h2]), hL]; unfold directVal dartW listCurv; norm_num
      · have hL : L = [3, 5, 19] := list_eq_of_sorted_perm hLs (by decide)
          (by rw [h1, h2] at hp; exact hp.trans perm3_sort.2.1)
        rw [if_neg (by simp [isAlt, h1, h2]), if_pos (Or.inr (Or.inl ⟨hb1, by omega⟩)), hL]
        unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
      · have hL : L = [4, 5, 19] := list_eq_of_sorted_perm hLs (by decide)
          (by rw [h1, h2] at hp; exact hp.trans perm3_sort.2.1)
        rw [if_pos (by simp [isAlt, hb1, h2]), hL]; unfold directVal dartW listCurv; norm_num
    · have h2_cases : sideSize r a 5 i = 17 ∨ sideSize r a 5 i = 18 ∨ sideSize r a 5 i = 19 := by
        simp only [isBig, Bool.or_eq_true, beq_iff_eq] at hb2; omega
      have h1_le4 : sideSize r a 5 (i - 1) ≤ 4 := by
        by_contra h; have h5 : 5 ≤ sideSize r a 5 (i - 1) := by omega
        have ha := inv_le_inv_of_le (by omega : 0 < 5) h5
        have hb := inv_le_inv_of_le (by omega : 0 < 17) (by omega : 17 ≤ sideSize r a 5 i); norm_num at ha hb; linarith
      have h1_34 : sideSize r a 5 (i - 1) = 3 ∨ sideSize r a 5 (i - 1) = 4 := by omega
      rcases h2_cases with h2 | h2 | h2 <;> rcases h1_34 with h1 | h1
      · have hL : L = [3, 5, 17] := list_eq_of_sorted_perm hLs (by decide)
          (by rw [h1, h2] at hp; exact hp.trans perm3_sort.2.2.2.1)
        rw [if_neg (by simp [isAlt, h1, h2]), if_pos (Or.inr (Or.inr ⟨by omega, hb2⟩)), hL]
        unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
      · have hL : L = [4, 5, 17] := list_eq_of_sorted_perm hLs (by decide)
          (by rw [h1, h2] at hp; exact hp.trans perm3_sort.2.2.2.1)
        rw [if_pos (by simp [isAlt, h1, hb2]), hL]; unfold directVal dartW listCurv; norm_num
      · have hL : L = [3, 5, 18] := list_eq_of_sorted_perm hLs (by decide)
          (by rw [h1, h2] at hp; exact hp.trans perm3_sort.2.2.2.1)
        rw [if_neg (by simp [isAlt, h1, h2]), if_pos (Or.inr (Or.inr ⟨by omega, hb2⟩)), hL]
        unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
      · have hL : L = [4, 5, 18] := list_eq_of_sorted_perm hLs (by decide)
          (by rw [h1, h2] at hp; exact hp.trans perm3_sort.2.2.2.1)
        rw [if_pos (by simp [isAlt, h1, hb2]), hL]; unfold directVal dartW listCurv; norm_num
      · have hL : L = [3, 5, 19] := list_eq_of_sorted_perm hLs (by decide)
          (by rw [h1, h2] at hp; exact hp.trans perm3_sort.2.2.2.1)
        rw [if_neg (by simp [isAlt, h1, h2]), if_pos (Or.inr (Or.inr ⟨by omega, hb2⟩)), hL]
        unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
      · have hL : L = [4, 5, 19] := list_eq_of_sorted_perm hLs (by decide)
          (by rw [h1, h2] at hp; exact hp.trans perm3_sort.2.2.2.1)
        rw [if_pos (by simp [isAlt, h1, hb2]), hL]; unfold directVal dartW listCurv; norm_num
  · push Not at hbig
    rw [if_neg (by simp [isAlt, hbig.1, hbig.2])]
    by_cases h44 : sideSize r a 5 (i - 1) = 4 ∧ sideSize r a 5 i = 4
    · rw [if_pos (Or.inl h44)]
      rcases fvec_of_dart_sides r hr hmin hf hmax hk (dartF r a 5 i) with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
      · rw [hsides.1, hsides.2.1, hsides.2.2, h44.1, h44.2] at hp
        have hL : L = [4, 4, 5] := list_eq_of_sorted_perm hLs (by decide) (hp.trans perm3_sort.1)
        rw [hL]; unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
      · rw [hsides.1, hsides.2.1, hsides.2.2, h44.1, h44.2] at hp
        set x := faceSize r (r (r (dartF r a 5 i)))
        have hx3 : 3 ≤ x := hf _
        rw [listCurv_perm hp] at hpos; unfold listCurv at hpos; simp at hpos
        have hx_eq3 : x = 3 := by
          by_contra h; have h4' : 4 ≤ x := by omega
          have ha := inv_le_inv_of_le (by omega : 0 < 4) h4'; norm_num at ha; linarith
        have hL : L = [3, 4, 4, 5] := list_eq_of_sorted_perm hLs (by decide)
          (by rw [hx_eq3] at hp
              exact hp.trans ((List.Perm.swap 4 5 [3, 4]).trans
                ((List.Perm.cons 4 (List.Perm.swap 3 5 [4])).trans
                  ((List.Perm.cons 4 (List.Perm.cons 3 (List.Perm.swap 4 5 []))).trans
                    (List.Perm.swap 3 4 [4, 5])))))
        rw [hL]; unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
      · exfalso; rw [hsides.1, hsides.2.1, hsides.2.2, h44.1, h44.2] at hp
        rw [listCurv_perm hp] at hpos; unfold listCurv at hpos; simp at hpos
        have ha := inv_le_inv_of_le (by omega : 0 < 3) (hf (r (r (dartF r a 5 i))))
        have hb := inv_le_inv_of_le (by omega : 0 < 3) (hf (r (r (r (dartF r a 5 i)))))
        norm_num at ha hb; linarith
    · rw [if_neg (by tauto)]
      by_cases hdef : listCurv L < 1 / 105
      · obtain ⟨a1, b1, c1, hL, hcas⟩ := deficit_classification hLs hlen hge hle (hno11 _) hpos hdef
        have h5m : 5 ∈ L := (fvec_mem_iff r _ 5).mpr ⟨dartF r a 5 i, rfl, hsides.1⟩
        rw [hL] at h5m ⊢
        rcases hcas with ⟨rfl, rfl, hc1, hc2⟩ | ⟨rfl, rfl, hc1, hc2⟩ | ⟨rfl, rfl, hc | hc⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hc | hc⟩ | ⟨rfl, rfl, hc | hc | hc⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · simp at h5m; omega
        · simp at h5m; omega
        · subst hc; simp at h5m
        · subst hc; simp at h5m
        · simp at h5m
        · subst hc; simp at h5m
        · subst hc; simp at h5m
        · exfalso; subst hc
          rcases fvec_of_dart_sides r hr hmin hf hmax hk (dartF r a 5 i) with ⟨_, hp⟩ | ⟨h4, _⟩ | ⟨h5, _⟩
          · change L.Perm _ at hp; rw [hsides.1, hsides.2.1, hsides.2.2, hL] at hp
            have h17m : 17 ∈ [5, sideSize r a 5 i, sideSize r a 5 (i - 1)] := hp.mem_iff.mp (by simp)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h17m
            rcases h17m with h | h | h
            · omega
            · exact hbig.2 (by simp [isBig, h])
            · exact hbig.1 (by simp [isBig, h])
          · have : L.length = 4 := by rw [fvec_length]; exact h4
            rw [hL] at this; simp at this
          · have : L.length = 5 := by rw [fvec_length]; exact h5
            rw [hL] at this; simp at this
        · exfalso; subst hc
          rcases fvec_of_dart_sides r hr hmin hf hmax hk (dartF r a 5 i) with ⟨_, hp⟩ | ⟨h4, _⟩ | ⟨h5, _⟩
          · change L.Perm _ at hp; rw [hsides.1, hsides.2.1, hsides.2.2, hL] at hp
            have h18m : 18 ∈ [5, sideSize r a 5 i, sideSize r a 5 (i - 1)] := hp.mem_iff.mp (by simp)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h18m
            rcases h18m with h | h | h
            · omega
            · exact hbig.2 (by simp [isBig, h])
            · exact hbig.1 (by simp [isBig, h])
          · have : L.length = 4 := by rw [fvec_length]; exact h4
            rw [hL] at this; simp at this
          · have : L.length = 5 := by rw [fvec_length]; exact h5
            rw [hL] at this; simp at this
        · exfalso; subst hc
          rcases fvec_of_dart_sides r hr hmin hf hmax hk (dartF r a 5 i) with ⟨_, hp⟩ | ⟨h4, _⟩ | ⟨h5, _⟩
          · change L.Perm _ at hp; rw [hsides.1, hsides.2.1, hsides.2.2, hL] at hp
            have h19m : 19 ∈ [5, sideSize r a 5 i, sideSize r a 5 (i - 1)] := hp.mem_iff.mp (by simp)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h19m
            rcases h19m with h | h | h
            · omega
            · exact hbig.2 (by simp [isBig, h])
            · exact hbig.1 (by simp [isBig, h])
          · have : L.length = 4 := by rw [fvec_length]; exact h4
            rw [hL] at this; simp at this
          · have : L.length = 5 := by rw [fvec_length]; exact h5
            rw [hL] at this; simp at this
        · simp at h5m
        · simp at h5m
      · exact directVal_nonneg_of_not_deficit (by linarith) 5

private lemma faceCharge_pos_5 [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hmax : ∀ d, faceSize r d ≤ 105)
    (hk : ∀ v, 0 < curvature r v)
    (hno11 : ∀ v, fvec r v ≠ [3, 3, 4, 11])
    (a : G.Dart) (hka : faceSize r a = 5)
    (hex : ∃ i0 : ZMod 5, directCharge r (dartF r a 5 i0) < 0) :
    0 < faceCharge r a := by
  classical
  rw [faceCharge_eq_zmod_sum r a 5 hka (by omega)]
  let isBig : ℕ → Bool := fun x => x == 17 || x == 18 || x == 19
  let isAlt : ZMod 5 → Bool := fun i =>
    decide ((sideSize r a 5 (i - 1) = 4 ∧ isBig (sideSize r a 5 i) = true) ∨ (isBig (sideSize r a 5 (i - 1)) = true ∧ sideSize r a 5 i = 4))
  have hdir_bound : ∀ i : ZMod 5,
      (if isAlt i = true then -11 / 2128
       else if (sideSize r a 5 (i - 1) = 4 ∧ sideSize r a 5 i = 4) ∨ (isBig (sideSize r a 5 (i - 1)) = true ∧ sideSize r a 5 i ≠ 4) ∨
               (sideSize r a 5 (i - 1) ≠ 4 ∧ isBig (sideSize r a 5 i) = true) then 1 / 42
       else 0) ≤ directCharge r (dartF r a 5 i) :=
    dir_bound_5 r hr hmin hf hmax hk hno11 a hka
  have hbound : ∀ i : ZMod 5,
      (if isAlt i = true then -11 / 2128
       else if (sideSize r a 5 (i - 1) = 4 ∧ sideSize r a 5 i = 4) ∨ (isBig (sideSize r a 5 (i - 1)) = true ∧ sideSize r a 5 i ≠ 4) ∨
               (sideSize r a 5 (i - 1) ≠ 4 ∧ isBig (sideSize r a 5 i) = true) then 1 / 42
       else 0) ≤ dartContrib r (dartF r a 5 i) := fun i => by
    unfold dartContrib; linarith [hdir_bound i, inTriCharge_nonneg r (dartF r a 5 i)]
  have hall : ∀ i : ZMod 5, -11 / 2128 ≤ dartContrib r (dartF r a 5 i) := by
    intro i; have hb := hbound i; split_ifs at hb <;> linarith
  by_cases hgood : ∃ i0 : ZMod 5, isAlt i0 = false ∧
      ((sideSize r a 5 (i0 - 1) = 4 ∧ sideSize r a 5 i0 = 4) ∨ (isBig (sideSize r a 5 (i0 - 1)) = true ∧ sideSize r a 5 i0 ≠ 4) ∨
       (sideSize r a 5 (i0 - 1) ≠ 4 ∧ isBig (sideSize r a 5 i0) = true))
  · obtain ⟨i0, hf0, hc0⟩ := hgood
    have hi0 : 1 / 42 ≤ dartContrib r (dartF r a 5 i0) := by
      have hb := hbound i0; rw [if_neg (by simp [hf0]), if_pos hc0] at hb; exact hb
    have hsum : ∑ i : ZMod 5, dartContrib r (dartF r a 5 i) =
        dartContrib r (dartF r a 5 i0) + ∑ i ∈ Finset.univ.erase i0, dartContrib r (dartF r a 5 i) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
    rw [hsum]
    have hrest : (4 : ℚ) * (-11 / 2128) ≤ ∑ i ∈ Finset.univ.erase i0, dartContrib r (dartF r a 5 i) := by
      have h1 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ.erase i0) => hall i)
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
        nsmul_eq_mul] at h1
      norm_num at h1 ⊢; linarith
    linarith
  · have hb4 : isBig 4 = false := by decide
    have hbig_ne4 : ∀ x, isBig x = true → x ≠ 4 := fun x h he => by subst he; simp [hb4] at h
    have hbig_sides : ∀ i : ZMod 5, isBig (sideSize r a 5 i) = true → sideSize r a 5 (i - 1) = 4 ∧ sideSize r a 5 (i + 1) = 4 := by
      intro i hb
      have hne4 := hbig_ne4 _ hb
      constructor
      · by_contra hne; exact hgood ⟨i, by simp [isAlt, hne, hne4], Or.inr (Or.inr ⟨hne, hb⟩)⟩
      · by_contra hne; exact hgood ⟨i + 1, by simp [isAlt, hne, hne4, add_sub_cancel_right], Or.inr (Or.inl ⟨by rw [add_sub_cancel_right]; exact hb, hne⟩)⟩
    have hno44 : ∀ i : ZMod 5, ¬ (sideSize r a 5 (i - 1) = 4 ∧ sideSize r a 5 i = 4) := fun i ⟨h1, h2⟩ =>
      hgood ⟨i, by simp [isAlt, h1, h2, hb4], Or.inl ⟨h1, h2⟩⟩
    have hAt : ∃ i, isAlt i = true := by
      obtain ⟨i0, hi0⟩ := hex; refine ⟨i0, ?_⟩
      by_contra h; have hb := hdir_bound i0; rw [if_neg h] at hb; split_ifs at hb <;> linarith
    obtain ⟨j1, hj1⟩ := hAt
    obtain ⟨i0, hi0big⟩ : ∃ i0 : ZMod 5, isBig (sideSize r a 5 i0) = true := by
      have ht : (sideSize r a 5 (j1 - 1) = 4 ∧ isBig (sideSize r a 5 j1) = true) ∨ (isBig (sideSize r a 5 (j1 - 1)) = true ∧ sideSize r a 5 j1 = 4) := by
        simpa [isAlt] using hj1
      rcases ht with ⟨_, h⟩ | ⟨h, _⟩; exact ⟨j1, h⟩; exact ⟨j1 - 1, h⟩
    have hsm1 : sideSize r a 5 (i0 - 1) = 4 := (hbig_sides i0 hi0big).1
    have hsp1 : sideSize r a 5 (i0 + 1) = 4 := (hbig_sides i0 hi0big).2
    have hm1_eq : i0 + 4 = i0 - 1 := by
      have : (4 : ZMod 5) = -1 := by decide
      rw [this]; ring
    have hsp2_ne4 : sideSize r a 5 (i0 + 2) ≠ 4 := fun h => hno44 (i0 + 2) ⟨by rw [show i0 + 2 - 1 = i0 + 1 by ring]; exact hsp1, h⟩
    have hsp3_ne4 : sideSize r a 5 (i0 + 3) ≠ 4 := fun h => hno44 (i0 + 4) ⟨by rw [show i0 + 4 - 1 = i0 + 3 by ring]; exact h, by rw [hm1_eq]; exact hsm1⟩
    have hsp2_nb : isBig (sideSize r a 5 (i0 + 2)) ≠ true := fun h => hsp3_ne4 (by rw [show i0 + 3 = i0 + 2 + 1 by ring]; exact (hbig_sides (i0 + 2) h).2)
    have hsp3_nb : isBig (sideSize r a 5 (i0 + 3)) ≠ true := fun h => hsp2_ne4 (by rw [show i0 + 2 = i0 + 3 - 1 by ring]; exact (hbig_sides (i0 + 3) h).1)
    -- Only i0 and i0 + 1 are negative; i0 + 2, i0 + 3, i0 + 4 are >= 0, and one of i0+2, i0+4 is >= 1/42!
    have h5sum : ∑ i : ZMod 5, dartContrib r (dartF r a 5 i) =
        dartContrib r (dartF r a 5 i0) + dartContrib r (dartF r a 5 (i0 + 1)) +
        dartContrib r (dartF r a 5 (i0 + 2)) + dartContrib r (dartF r a 5 (i0 + 3)) +
        dartContrib r (dartF r a 5 (i0 + 4)) := by
      have heq : ∑ i : ZMod 5, dartContrib r (dartF r a 5 i) =
          ∑ t : ZMod 5, dartContrib r (dartF r a 5 (i0 + t)) :=
        (Equiv.sum_comp (Equiv.addLeft i0) (fun i => dartContrib r (dartF r a 5 i))).symm
      have hu : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
      rw [heq, hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_zero]
      ring
    rw [h5sum]
    have hnn_2 : 0 ≤ dartContrib r (dartF r a 5 (i0 + 2)) := by
      have hb := hbound (i0 + 2)
      have hna : isAlt (i0 + 2) = false := by
        simp [isAlt, show i0 + 2 - 1 = i0 + 1 by ring, hsp1, hb4, Bool.eq_false_iff.mpr hsp2_nb, hsp2_ne4]
      rw [if_neg (by simp [hna])] at hb; split_ifs at hb <;> linarith
    have hnn_3 : 0 ≤ dartContrib r (dartF r a 5 (i0 + 3)) := by
      have hb := hbound (i0 + 3)
      have hna : isAlt (i0 + 3) = false := by
        simp [isAlt, show i0 + 3 - 1 = i0 + 2 by ring, hsp2_ne4, Bool.eq_false_iff.mpr hsp2_nb, hsp3_ne4, Bool.eq_false_iff.mpr hsp3_nb]
      rw [if_neg (by simp [hna])] at hb; split_ifs at hb <;> linarith
    have hnn_4 : 0 ≤ dartContrib r (dartF r a 5 (i0 + 4)) := by
      have hb := hbound (i0 + 4)
      have hna : isAlt (i0 + 4) = false := by
        have h1 : i0 + 4 - 1 = i0 + 3 := by ring
        unfold isAlt
        rw [h1, hm1_eq, hsm1, hb4, Bool.eq_false_iff.mpr hsp3_nb]
        simp [hsp3_ne4]
      rw [if_neg (by simp [hna])] at hb; split_ifs at hb <;> linarith
    have h4x_ge : ∀ j : ZMod 5, (sideSize r a 5 (j - 1) = 4 ∧ sideSize r a 5 j ≤ 8 ∧ sideSize r a 5 j ≠ 4) ∨ (sideSize r a 5 j = 4 ∧ sideSize r a 5 (j - 1) ≤ 8 ∧ sideSize r a 5 (j - 1) ≠ 4) →
        1 / 42 ≤ dartContrib r (dartF r a 5 j) := by
      intro j hj
      have hin := inTriCharge_nonneg r (dartF r a 5 j)
      unfold dartContrib
      suffices h : 1 / 42 ≤ directCharge r (dartF r a 5 j) by linarith
      unfold directCharge; rw [faceSize_dartF hka j]
      set L := fvec r (dartF r a 5 j).fst
      have hLs : L.Pairwise (· ≤ ·) := fvec_sorted r (dartF r a 5 j).fst
      have hpos : 0 < listCurv L := by rw [← curvature_eq_listCurv]; exact hk _
      have hsides := dartF_side_sizes r a 5 hka (by omega) j
      have h1_3 : 3 ≤ sideSize r a 5 (j - 1) := hf _; have h2_3 : 3 ≤ sideSize r a 5 j := hf _
      rcases fvec_of_dart_sides r hr hmin hf hmax hk (dartF r a 5 j) with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
      · rw [hsides.1, hsides.2.1, hsides.2.2] at hp
        have hp' := hp.trans perm3_sort.1
        rcases hj with ⟨h4, hx8, hxne4⟩ | ⟨h4, hx8, hxne4⟩
        · have hx_cases : sideSize r a 5 j = 3 ∨ sideSize r a 5 j = 5 ∨ sideSize r a 5 j = 6 ∨ sideSize r a 5 j = 7 ∨ sideSize r a 5 j = 8 := by omega
          rcases hx_cases with hx | hx | hx | hx | hx
          · have hL : L = [3, 4, 5] := list_eq_of_sorted_perm hLs (by decide) (by rw [h4, hx] at hp'; exact hp'.trans perm3_sort.2.2.2.2)
            rw [hL]; unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
          · have hL : L = [4, 5, 5] := list_eq_of_sorted_perm hLs (by decide) (by rw [h4, hx] at hp'; exact hp')
            rw [hL]; unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
          · have hL : L = [4, 5, 6] := list_eq_of_sorted_perm hLs (by decide) (by rw [h4, hx] at hp'; exact hp'.trans perm3_sort.2.2.2.1)
            rw [hL]; unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
          · have hL : L = [4, 5, 7] := list_eq_of_sorted_perm hLs (by decide) (by rw [h4, hx] at hp'; exact hp'.trans perm3_sort.2.2.2.1)
            rw [hL]; unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
          · have hL : L = [4, 5, 8] := list_eq_of_sorted_perm hLs (by decide) (by rw [h4, hx] at hp'; exact hp'.trans perm3_sort.2.2.2.1)
            rw [hL]; unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
        · have hx_cases : sideSize r a 5 (j - 1) = 3 ∨ sideSize r a 5 (j - 1) = 5 ∨ sideSize r a 5 (j - 1) = 6 ∨ sideSize r a 5 (j - 1) = 7 ∨ sideSize r a 5 (j - 1) = 8 := by omega
          rcases hx_cases with hx | hx | hx | hx | hx
          · have hL : L = [3, 4, 5] := list_eq_of_sorted_perm hLs (by decide) (by rw [h4, hx] at hp'; exact hp')
            rw [hL]; unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
          · have hL : L = [4, 5, 5] := list_eq_of_sorted_perm hLs (by decide) (by rw [h4, hx] at hp'; exact hp'.trans perm3_sort.2.2.2.2)
            rw [hL]; unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
          · have hL : L = [4, 5, 6] := list_eq_of_sorted_perm hLs (by decide) (by rw [h4, hx] at hp'; exact hp'.trans perm3_sort.2.1)
            rw [hL]; unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
          · have hL : L = [4, 5, 7] := list_eq_of_sorted_perm hLs (by decide) (by rw [h4, hx] at hp'; exact hp'.trans perm3_sort.2.1)
            rw [hL]; unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
          · have hL : L = [4, 5, 8] := list_eq_of_sorted_perm hLs (by decide) (by rw [h4, hx] at hp'; exact hp'.trans perm3_sort.2.1)
            rw [hL]; unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
      · -- deg 4 with 4 and 5: only [3, 3, 4, 5] and [3, 4, 4, 5]!
        rw [hsides.1, hsides.2.1, hsides.2.2] at hp
        set y := faceSize r (r (r (dartF r a 5 j)))
        have hy3 : 3 ≤ y := hf _
        rw [listCurv_perm hp] at hpos; unfold listCurv at hpos; simp at hpos
        have hsum_le : (sideSize r a 5 (j - 1) = 4 ∧ sideSize r a 5 j = 3 ∧ (y = 3 ∨ y = 4)) ∨
            (sideSize r a 5 j = 4 ∧ sideSize r a 5 (j - 1) = 3 ∧ (y = 3 ∨ y = 4)) := by
          rcases hj with ⟨h4, _, hxne4⟩ | ⟨h4, _, hxne4⟩
          · rw [h4] at hpos
            have h2_eq3 : sideSize r a 5 j = 3 := by
              by_contra h; have h5 : 5 ≤ sideSize r a 5 j := by omega
              have ha := inv_le_inv_of_le (by omega : 0 < 5) h5
              have hb := inv_le_inv_of_le (by omega : 0 < 3) hy3; norm_num at ha hb; linarith
            have hy_le4 : y ≤ 4 := by
              by_contra h; have h5 : 5 ≤ y := by omega
              rw [h2_eq3] at hpos
              have ha := inv_le_inv_of_le (by omega : 0 < 5) h5; norm_num at ha; linarith
            left; exact ⟨h4, h2_eq3, by omega⟩
          · rw [h4] at hpos
            have h1_eq3 : sideSize r a 5 (j - 1) = 3 := by
              by_contra h; have h5 : 5 ≤ sideSize r a 5 (j - 1) := by omega
              have ha := inv_le_inv_of_le (by omega : 0 < 5) h5
              have hb := inv_le_inv_of_le (by omega : 0 < 3) hy3; norm_num at ha hb; linarith
            have hy_le4 : y ≤ 4 := by
              by_contra h; have h5 : 5 ≤ y := by omega
              rw [h1_eq3] at hpos
              have ha := inv_le_inv_of_le (by omega : 0 < 5) h5; norm_num at ha; linarith
            right; exact ⟨h4, h1_eq3, by omega⟩
        rcases hsum_le with ⟨h4, h3, hy | hy⟩ | ⟨h4, h3, hy | hy⟩
        · have hL : L = [3, 3, 4, 5] := list_eq_of_sorted_perm hLs (by decide)
            (by rw [h4, h3, hy] at hp
                exact hp.trans ((List.Perm.swap 3 5 [3, 4]).trans
                  ((List.Perm.cons 3 (List.Perm.swap 3 5 [4])).trans
                    (List.Perm.cons 3 (List.Perm.cons 3 (List.Perm.swap 4 5 []))))))
          rw [hL]; unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
        · have hL : L = [3, 4, 4, 5] := list_eq_of_sorted_perm hLs (by decide)
            (by rw [h4, h3, hy] at hp
                exact hp.trans ((List.Perm.swap 3 5 [4, 4]).trans
                  ((List.Perm.cons 3 (List.Perm.swap 4 5 [4])).trans
                    (List.Perm.cons 3 (List.Perm.cons 4 (List.Perm.swap 4 5 []))))))
          rw [hL]; unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
        · have hL : L = [3, 3, 4, 5] := list_eq_of_sorted_perm hLs (by decide)
            (by rw [h4, h3, hy] at hp
                exact hp.trans ((List.Perm.swap 4 5 [3, 3]).trans
                  ((List.Perm.cons 4 (List.Perm.swap 3 5 [3])).trans
                    ((List.Perm.cons 4 (List.Perm.cons 3 (List.Perm.swap 3 5 []))).trans
                      ((List.Perm.swap 3 4 [3, 5]).trans (List.Perm.cons 3 (List.Perm.swap 3 4 [5])))))))
          rw [hL]; unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
        · have hL : L = [3, 4, 4, 5] := list_eq_of_sorted_perm hLs (by decide)
            (by rw [h4, h3, hy] at hp
                exact hp.trans ((List.Perm.swap 4 5 [4, 3]).trans
                  ((List.Perm.cons 4 (List.Perm.swap 4 5 [3])).trans
                    ((List.Perm.cons 4 (List.Perm.cons 4 (List.Perm.swap 3 5 []))).trans
                      ((List.Perm.cons 4 (List.Perm.swap 3 4 [5])).trans (List.Perm.swap 3 4 [4, 5]))))))
          rw [hL]; unfold directVal dartW listCurv; norm_num [is35L, inL, maxInL]
      · exfalso; rw [hsides.1, hsides.2.1, hsides.2.2] at hp
        rw [listCurv_perm hp] at hpos; unfold listCurv at hpos; simp at hpos
        have ha := inv_le_inv_of_le (by omega : 0 < 3) (hf (r (r (dartF r a 5 j))))
        have hb := inv_le_inv_of_le (by omega : 0 < 3) (hf (r (r (r (dartF r a 5 j)))))
        rcases hj with ⟨h4, _, _⟩ | ⟨h4, _, _⟩
        · have hc := inv_le_inv_of_le (by omega : 0 < 3) h2_3; rw [h4] at hpos; norm_num at ha hb hc; linarith
        · have hc := inv_le_inv_of_le (by omega : 0 < 3) h1_3; rw [h4] at hpos; norm_num at ha hb hc; linarith
    by_cases hx8 : sideSize r a 5 (i0 + 2) ≤ 8
    · have h2 := h4x_ge (i0 + 2) (Or.inl ⟨by rw [show i0 + 2 - 1 = i0 + 1 by ring]; exact hsp1, hx8, hsp2_ne4⟩)
      have h0 := hall i0; have h1 := hall (i0 + 1)
      linarith
    · have hx9 : 9 ≤ sideSize r a 5 (i0 + 2) := by omega
      have hy_le5 : sideSize r a 5 (i0 + 3) ≤ 5 := by
        by_contra h; have h6 : 6 ≤ sideSize r a 5 (i0 + 3) := by omega
        have hsides := dartF_side_sizes r a 5 hka (by omega) (i0 + 3)
        have hpos : 0 < listCurv (fvec r (dartF r a 5 (i0 + 3)).fst) := by rw [← curvature_eq_listCurv]; exact hk _
        rcases fvec_of_dart_sides r hr hmin hf hmax hk (dartF r a 5 (i0 + 3)) with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
        · rw [hsides.1, hsides.2.1, hsides.2.2, show i0 + 3 - 1 = i0 + 2 by ring] at hp
          rw [listCurv_perm hp] at hpos; unfold listCurv at hpos; simp at hpos
          have ha := inv_le_inv_of_le (by omega : 0 < 9) hx9
          have hb := inv_le_inv_of_le (by omega : 0 < 6) h6; norm_num at ha hb; linarith
        · rw [hsides.1, hsides.2.1, hsides.2.2, show i0 + 3 - 1 = i0 + 2 by ring] at hp
          rw [listCurv_perm hp] at hpos; unfold listCurv at hpos; simp at hpos
          have ha := inv_le_inv_of_le (by omega : 0 < 9) hx9
          have hb := inv_le_inv_of_le (by omega : 0 < 6) h6
          have hc := inv_le_inv_of_le (by omega : 0 < 3) (hf (r (r (dartF r a 5 (i0 + 3)))))
          norm_num at ha hb hc; linarith
        · rw [hsides.1, hsides.2.1, hsides.2.2, show i0 + 3 - 1 = i0 + 2 by ring] at hp
          rw [listCurv_perm hp] at hpos; unfold listCurv at hpos; simp at hpos
          have ha := inv_le_inv_of_le (by omega : 0 < 9) hx9
          have hb := inv_le_inv_of_le (by omega : 0 < 6) h6
          have hc := inv_le_inv_of_le (by omega : 0 < 3) (hf (r (r (dartF r a 5 (i0 + 3)))))
          have hd := inv_le_inv_of_le (by omega : 0 < 3) (hf (r (r (r (dartF r a 5 (i0 + 3))))))
          norm_num at ha hb hc hd; linarith
      have h4 := h4x_ge (i0 + 4) (Or.inr ⟨by rw [hm1_eq]; exact hsm1,
        by rw [show i0 + 4 - 1 = i0 + 3 by ring]; omega,
        by rw [show i0 + 4 - 1 = i0 + 3 by ring]; exact hsp3_ne4⟩)
      have h0 := hall i0; have h1 := hall (i0 + 1)
      linarith

private lemma faceCharge_pos_of_neg_dart [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hmax : ∀ d, faceSize r d ≤ 105)
    (hk : ∀ v, 0 < curvature r v)
    (hno11 : ∀ v, fvec r v ≠ [3, 3, 4, 11])
    (hcrowd : ∀ a : G.Dart, (faceSize r a = 40 ∨ faceSize r a = 41) →
      (Finset.univ.filter (fun e : G.Dart =>
        (faceSuccessor r).SameCycle a e ∧ fvec r e.fst = [3, 7, faceSize r a])).card ≤ 25)
    (a d0 : G.Dart) (hsc : (faceSuccessor r).SameCycle a d0) (hneg : directCharge r d0 < 0) :
    0 < faceCharge r a := by
  have hka : faceSize r a = faceSize r d0 := faceSize_of_sameCycle r hsc
  have hface_eq : faceCharge r a = faceCharge r d0 := by
    unfold faceCharge
    apply Finset.sum_congr
    · ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => hsc.symm.trans h, fun h => hsc.trans h⟩
    · intro _ _; rfl
  rw [hface_eq]
  generalize hkd0 : faceSize r d0 = k
  have hk0 : 0 < k := by have := hf d0; omega
  have : NeZero k := ⟨by omega⟩
  have hex : ∃ i0 : ZMod k, directCharge r (dartF r d0 k i0) < 0 := ⟨0, by simpa [dartF] using hneg⟩
  set L := fvec r d0.fst
  have hLs : L.Pairwise (· ≤ ·) := fvec_sorted r d0.fst
  have hlen : L.length = 3 ∨ L.length = 4 ∨ L.length = 5 := by
    rw [fvec_length]; have := hmin d0.fst; have := deg_le_five r hf hk d0.fst; omega
  have hge : ∀ x ∈ L, 3 ≤ x := fun x hx => by
    obtain ⟨d, _, rfl⟩ := (fvec_mem_iff r d0.fst x).mp hx; exact hf d
  have hle : ∀ x ∈ L, x ≤ 105 := fun x hx => by
    obtain ⟨d, _, rfl⟩ := (fvec_mem_iff r d0.fst x).mp hx; exact hmax d
  have hpos : 0 < listCurv L := by rw [← curvature_eq_listCurv]; exact hk d0.fst
  have hdef : listCurv L < 1 / 105 := by
    by_contra h
    have hnn := directVal_nonneg_of_not_deficit (L := L) (by linarith) (faceSize r d0)
    unfold directCharge at hneg; linarith
  have hdw_pos : 0 < dartW L k := by
    unfold directCharge directVal at hneg
    rw [hkd0] at hneg
    by_contra h
    have h0 : dartW L k = 0 := le_antisymm (by linarith) (dartW_nonneg L k)
    rw [h0, zero_mul] at hneg; linarith
  obtain ⟨a1, b1, c1, hL, hcas⟩ := deficit_classification hLs hlen hge hle (hno11 d0.fst) hpos hdef
  have hkm : k ∈ L := (fvec_mem_iff r d0.fst k).mpr ⟨d0, rfl, hkd0⟩
  rw [hL] at hkm hdw_pos
  rcases hcas with ⟨rfl, rfl, hc1, hc2⟩ | ⟨rfl, rfl, hc1, hc2⟩ | ⟨rfl, rfl, hc | hc⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hc | hc⟩ | ⟨rfl, rfl, hc | hc | hc⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have hkc : k = c1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkm
      rcases hkm with rfl | rfl | rfl
      · exfalso; have h0 : dartW [3, 7, c1] 3 = 0 := by
          interval_cases c1 <;> norm_num [dartW, is35L, inL, maxInL]
        linarith
      · exfalso; have h0 : dartW [3, 7, c1] 7 = 0 := by
          interval_cases c1 <;> norm_num [dartW, is35L, inL, maxInL]
        linarith
      · rfl
    subst hkc
    by_cases h40 : k = 40 ∨ k = 41
    · exact faceCharge_pos_40_41 r hr hmin hf hmax hk d0 k hkd0 h40 (by have h := hcrowd d0 (by rw [hkd0]; exact h40); rwa [hkd0] at h)
    · exact faceCharge_pos_31_39 r hr hmin hf hmax hk d0 k hkd0 hc1 (by omega) hex
  · have hkc : k = c1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkm
      rcases hkm with rfl | rfl | rfl
      · exfalso; have h0 : dartW [3, 8, c1] 3 = 0 := by
          interval_cases c1 <;> norm_num [dartW, is35L, inL, maxInL]
        linarith
      · exfalso; have h0 : dartW [3, 8, c1] 8 = 0 := by
          interval_cases c1 <;> norm_num [dartW, is35L, inL, maxInL]
        linarith
      · rfl
    subst hkc
    exact faceCharge_pos_20_23 r hr hmin hf hmax hk d0 k hkd0 hc1 hc2
  · subst hc
    have hkc : k = 16 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkm
      rcases hkm with rfl | rfl | rfl
      · exfalso; norm_num [dartW, is35L, inL, maxInL] at hdw_pos
      · exfalso; norm_num [dartW, is35L, inL, maxInL] at hdw_pos
      · rfl
    subst hkc; exact faceCharge_pos_16_17 r hr hmin hf hmax hk d0 16 hkd0 (Or.inl rfl) hex
  · subst hc
    have hkc : k = 17 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkm
      rcases hkm with rfl | rfl | rfl
      · exfalso; norm_num [dartW, is35L, inL, maxInL] at hdw_pos
      · exfalso; norm_num [dartW, is35L, inL, maxInL] at hdw_pos
      · rfl
    subst hkc; exact faceCharge_pos_16_17 r hr hmin hf hmax hk d0 17 hkd0 (Or.inr rfl) hex
  · have hkc : k = 14 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkm
      rcases hkm with rfl | rfl | rfl
      · exfalso; norm_num [dartW, is35L, inL, maxInL] at hdw_pos
      · exfalso; norm_num [dartW, is35L, inL, maxInL] at hdw_pos
      · rfl
    subst hkc; exact faceCharge_pos_14 r hr hmin hf hmax hk d0 hkd0
  · subst hc
    have hkc : k = 12 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkm
      rcases hkm with rfl | rfl | rfl
      · exfalso; norm_num [dartW, is35L, inL, maxInL] at hdw_pos
      · exfalso; norm_num [dartW, is35L, inL, maxInL] at hdw_pos
      · rfl
    subst hkc; exact faceCharge_pos_12 r hr hmin hf hmax hk d0 hkd0
  · subst hc
    have hkc : k = 13 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkm
      rcases hkm with rfl | rfl | rfl
      · exfalso; norm_num [dartW, is35L, inL, maxInL] at hdw_pos
      · exfalso; norm_num [dartW, is35L, inL, maxInL] at hdw_pos
      · rfl
    subst hkc; exact faceCharge_pos_13 r hr hmin hf hmax hk hno11 d0 hkd0 hex
  · subst hc
    have hkc : k = 5 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkm
      rcases hkm with rfl | rfl | rfl
      · exfalso; norm_num [dartW] at hdw_pos
      · rfl
      · exfalso; norm_num [dartW] at hdw_pos
    subst hkc; exact faceCharge_pos_5 r hr hmin hf hmax hk hno11 d0 hkd0 hex
  · subst hc
    have hkc : k = 5 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkm
      rcases hkm with rfl | rfl | rfl
      · exfalso; norm_num [dartW] at hdw_pos
      · rfl
      · exfalso; norm_num [dartW] at hdw_pos
    subst hkc; exact faceCharge_pos_5 r hr hmin hf hmax hk hno11 d0 hkd0 hex
  · subst hc
    have hkc : k = 5 ∨ k = 19 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkm
      rcases hkm with rfl | rfl | rfl
      · exfalso; norm_num [dartW] at hdw_pos
      · left; rfl
      · right; rfl
    rcases hkc with rfl | rfl
    · exact faceCharge_pos_5 r hr hmin hf hmax hk hno11 d0 hkd0 hex
    · exact faceCharge_pos_19 r hr hmin hf hmax hk d0 hkd0 hex
  · have hkc : k = 11 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkm
      rcases hkm with rfl | rfl | rfl
      · exfalso; norm_num [dartW, is35L, inL, maxInL] at hdw_pos
      · exfalso; norm_num [dartW, is35L, inL, maxInL] at hdw_pos
      · rfl
    subst hkc; exact faceCharge_pos_11 r hr hmin hf hmax hk hno11 d0 hkd0 hex
  · have hkc : k = 9 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkm
      rcases hkm with rfl | rfl | rfl
      · exfalso; norm_num [dartW, is35L, inL, maxInL] at hdw_pos
      · exfalso; norm_num [dartW, is35L, inL, maxInL] at hdw_pos
      · rfl
    subst hkc; exact faceCharge_pos_9 r hr hmin hf hmax hk hno11 d0 hkd0 hex

private lemma all_curv_eq_105 [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hn210 : 210 ≤ n)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hmax : ∀ d, faceSize r d ≤ 105)
    (hk : ∀ v, 0 < curvature r v)
    (hno11 : ∀ v, fvec r v ≠ [3, 3, 4, 11])
    (hcrowd : ∀ a : G.Dart, (faceSize r a = 40 ∨ faceSize r a = 41) →
      (Finset.univ.filter (fun e : G.Dart =>
        (faceSuccessor r).SameCycle a e ∧ fvec r e.fst = [3, 7, faceSize r a])).card ≤ 25) :
    ∀ v : Fin n, curvature r v = 1 / 105 := by
  classical
  let p := faceSuccessor r
  let Q := Quotient (Equiv.Perm.SameCycle.setoid p)
  let q : G.Dart → Q := Quotient.mk _
  let : Finite Q := Finite.of_surjective q Quotient.mk_surjective
  let : Fintype Q := Fintype.ofFinite _
  let fiber (σ : Q) := Finset.univ.filter (fun d : G.Dart => q d = σ)
  have hfib_eq : ∀ d : G.Dart, fiber (q d) = Finset.univ.filter (fun e : G.Dart => p.SameCycle d e) := by
    intro d; ext e; simp only [fiber, q, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => (Quotient.exact h).symm, fun h => (Quotient.sound h).symm⟩
  have hfib_nn : ∀ σ : Q, 0 ≤ ∑ d ∈ fiber σ, dartContrib r d := by
    intro σ
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective σ
    rw [hfib_eq a]
    by_cases hneg : ∃ d0 ∈ Finset.univ.filter (fun e : G.Dart => p.SameCycle a e), directCharge r d0 < 0
    · obtain ⟨d0, hd0, hlt⟩ := hneg
      exact (faceCharge_pos_of_neg_dart r hr hmin hf hmax hk hno11 hcrowd a d0
        (Finset.mem_filter.mp hd0).2 hlt).le
    · push Not at hneg
      apply Finset.sum_nonneg
      intro d hd
      exact add_nonneg (hneg d hd) (inTriCharge_nonneg r d)
  have hno_def : ∀ v : Fin n, 1 / 105 ≤ curvature r v := by
    intro v
    by_contra hlt
    push Not at hlt
    have hlen : (fvec r v).length = 3 ∨ (fvec r v).length = 4 ∨ (fvec r v).length = 5 := by
      rw [fvec_length]; have := hmin v; have := deg_le_five r hf hk v; omega
    have hge : ∀ x ∈ fvec r v, 3 ≤ x := fun x hx => by
      obtain ⟨d, _, rfl⟩ := (fvec_mem_iff r v x).mp hx; exact hf d
    have hle : ∀ x ∈ fvec r v, x ≤ 105 := fun x hx => by
      obtain ⟨d, _, rfl⟩ := (fvec_mem_iff r v x).mp hx; exact hmax d
    have hpos : 0 < listCurv (fvec r v) := by rw [← curvature_eq_listCurv]; exact hk v
    have hdef : listCurv (fvec r v) < 1 / 105 := by rw [← curvature_eq_listCurv]; exact hlt
    have hsum1 := sum_weights_eq_one_of_deficit (fvec_sorted r v) hlen hge hle (hno11 v) hpos hdef
    have htri0 : ∀ f, triW (fvec r v) f = 0 := by
      intro f
      obtain ⟨a1, b1, c1, hL, hcas⟩ := deficit_classification (fvec_sorted r v) hlen hge hle (hno11 v) hpos hdef
      rw [hL]; unfold triW
      rcases hcas with ⟨rfl, rfl, hc1, hc2⟩ | ⟨rfl, rfl, hc1, hc2⟩ | ⟨rfl, rfl, hc | hc⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hc | hc⟩ | ⟨rfl, rfl, hc | hc | hc⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rw [if_neg (by rintro (h | h | h | h | h | h) <;> simp at h <;> omega),
            if_neg (by rintro (h | h) <;> simp at h)]
      · rw [if_neg (by rintro (h | h | h | h | h | h) <;> simp at h <;> omega),
            if_neg (by rintro (h | h) <;> simp at h)]
      · subst hc; simp
      · subst hc; simp
      · simp
      · subst hc; simp
      · subst hc; simp
      · subst hc; simp
      · subst hc; simp
      · subst hc; simp
      · simp
      · simp
    have hd_ex : ∃ d0 : G.Dart, d0.fst = v ∧ 0 < dartW (fvec r v) (faceSize r d0) := by
      by_contra hnone; push Not at hnone
      have h0 : ∑ d ∈ Finset.univ.filter (fun e : G.Dart => e.fst = v),
          (dartW (fvec r v) (faceSize r d) + triW (fvec r v) (faceSize r d)) = 0 := by
        apply Finset.sum_eq_zero; intro d hd
        have hdw0 : dartW (fvec r v) (faceSize r d) = 0 :=
          le_antisymm (hnone d (Finset.mem_filter.mp hd).2) (dartW_nonneg _ _)
        rw [hdw0, htri0, add_zero]
      rw [← fvec_sum_map r v (fun f => dartW (fvec r v) f + triW (fvec r v) f)] at h0; linarith
    obtain ⟨d0, hd0v, hdw_pos⟩ := hd_ex
    have hd0_neg : directCharge r d0 < 0 := by
      unfold directCharge directVal; rw [hd0v]; nlinarith
    have hpos_fib : 0 < ∑ d ∈ fiber (q d0), dartContrib r d := by
      rw [hfib_eq d0]
      exact faceCharge_pos_of_neg_dart r hr hmin hf hmax hk hno11 hcrowd d0 d0 (Equiv.Perm.SameCycle.refl _ _) hd0_neg
    have hsum_pos : 0 < ∑ d : G.Dart, dartContrib r d := by
      rw [← Finset.sum_fiberwise Finset.univ q]
      exact Finset.sum_pos' (fun σ _ => hfib_nn σ) ⟨q d0, Finset.mem_univ _, hpos_fib⟩
    have hsum_le := sum_dartContrib_le r hmin he hf hmax hk hno11
    have hnq : (210 : ℚ) ≤ n := by exact_mod_cast hn210
    linarith
  have hsum_eq : ∑ v : Fin n, (curvature r v - 1 / 105) = 0 := by
    have hnn : 0 ≤ ∑ v : Fin n, (curvature r v - 1 / 105) :=
      Finset.sum_nonneg (fun v _ => by linarith [hno_def v])
    have hgb : ∑ v : Fin n, (curvature r v - 1 / 105) = 2 - (n : ℚ) / 105 := by
      rw [Finset.sum_sub_distrib, gaussBonnet G r he, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; ring
    have hnq : (210 : ℚ) ≤ n := by exact_mod_cast hn210
    linarith
  intro v
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => by linarith [hno_def u])).mp hsum_eq v (Finset.mem_univ v)
  linarith

end FaceCharges

section EqualityCase

variable {n : ℕ} {G : SimpleGraph (Fin n)}

private lemma no_eq_3_7_30 [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hmax : ∀ d, faceSize r d ≤ 105)
    (hk : ∀ v, 0 < curvature r v)
    (h6 : ∀ v : Fin n, fvec r v = [3, 6, 105] ∨ fvec r v = [3, 7, 30] ∨ fvec r v = [4, 4, 105] ∨
      fvec r v = [5, 6, 7] ∨ fvec r v = [3, 3, 3, 105] ∨ fvec r v = [3, 3, 5, 7])
    (v0 : Fin n) (hv0 : fvec r v0 = [3, 7, 30]) : False := by
  have h30m : 30 ∈ fvec r v0 := by rw [hv0]; simp
  obtain ⟨a, _, hka⟩ := (fvec_mem_iff r v0 30).mp h30m
  have hall30 : ∀ i : ZMod 30, fvec r (dartF r a 30 i).fst = [3, 7, 30] := by
    intro i
    have hm : 30 ∈ fvec r (dartF r a 30 i).fst :=
      (fvec_mem_iff r _ 30).mpr ⟨dartF r a 30 i, rfl, faceSize_dartF hka i⟩
    rcases h6 (dartF r a 30 i).fst with h | h | h | h | h | h <;> (try exact h) <;>
      (rw [h] at hm; simp at hm)
  have hdeg3 : ∀ i : ZMod 30, Nat.card (G.neighborSet (dartF r a 30 i).fst) = 3 := by
    intro i; rw [← fvec_length r, hall30 i]; rfl
  have hside37 : ∀ i : ZMod 30,
      (sideSize r a 30 (i - 1) = 3 ∧ sideSize r a 30 i = 7) ∨
      (sideSize r a 30 (i - 1) = 7 ∧ sideSize r a 30 i = 3) := by
    intro i
    have hs := dartF_side_sizes r a 30 hka (by omega) i
    have hp := fvec_perm_deg3 r hr (dartF r a 30 i) (hdeg3 i)
    rw [hall30 i, hs.1, hs.2.1, hs.2.2] at hp
    have h1m : sideSize r a 30 (i - 1) ∈ ([3, 7, 30] : List ℕ) := hp.mem_iff.mpr (by simp)
    have h2m : sideSize r a 30 i ∈ ([3, 7, 30] : List ℕ) := hp.mem_iff.mpr (by simp)
    have hc3 : ([30, sideSize r a 30 i, sideSize r a 30 (i - 1)] : List ℕ).count 3 = 1 := by
      rw [← hp.count_eq]; decide
    have hc7 : ([30, sideSize r a 30 i, sideSize r a 30 (i - 1)] : List ℕ).count 7 = 1 := by
      rw [← hp.count_eq]; decide
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1m h2m
    rcases h1m with h1 | h1 | h1 <;> rcases h2m with h2 | h2 | h2
    · rw [h1, h2] at hc7; simp at hc7
    · exact Or.inl ⟨h1, h2⟩
    · rw [h1, h2] at hc7; simp at hc7
    · exact Or.inr ⟨h1, h2⟩
    · rw [h1, h2] at hc3; simp at hc3
    · rw [h1, h2] at hc3; simp at hc3
    · rw [h1, h2] at hc7; simp at hc7
    · rw [h1, h2] at hc3; simp at hc3
    · rw [h1, h2] at hc3; simp at hc3
  obtain ⟨i0, hi0⟩ : ∃ i0 : ZMod 30, sideSize r a 30 i0 = 3 := by
    rcases hside37 0 with ⟨h, _⟩ | ⟨_, h⟩
    · exact ⟨0 - 1, h⟩
    · exact ⟨0, h⟩
  have hprev7 : sideSize r a 30 (i0 - 1) = 7 := by
    rcases hside37 i0 with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
  have hnext7 : sideSize r a 30 (i0 + 1) = 7 := by
    rcases hside37 (i0 + 1) with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · rw [add_sub_cancel_right] at h; omega
  have h3e : faceSize r (dartF r a 30 i0).symm = 3 := hi0
  have hap := apex_dart_spec r (dartF r a 30 i0) h3e
  set d := (faceSuccessor r) ((faceSuccessor r) (dartF r a 30 i0).symm)
  have hi_sides := dartF_side_sizes r a 30 hka (by omega) i0
  have hi1_sides := dartF_side_sizes r a 30 hka (by omega) (i0 + 1)
  have hper_i := (curvature_eq_deg3 r hr _ (hdeg3 i0)).1
  have hr2_i : r (r (dartF r a 30 i0)) = r.symm (dartF r a 30 i0) := (Equiv.eq_symm_apply r).mpr hper_i
  have hper_i1 := (curvature_eq_deg3 r hr _ (hdeg3 (i0 + 1))).1
  have hrs2_i1 : r.symm (r.symm (dartF r a 30 (i0 + 1))) = r (dartF r a 30 (i0 + 1)) := by
    apply r.injective; apply r.injective
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hper_i1.symm
  have hfl : faceSize r (r.symm d) = 7 := by rw [hap.2.2.2.1, hr2_i, hi_sides.2.2, hprev7]
  have hfr : faceSize r (r d) = 7 := by rw [hap.2.2.2.2, dartF_succ hka (by omega) i0, hrs2_i1, hi1_sides.2.1, hnext7]
  have hc7 : 2 ≤ (fvec r d.fst).count 7 := by
    rcases fvec_of_dart_sides r hr hmin hf hmax hk d with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ <;>
      (rw [hap.1, hfl, hfr] at hp; rw [hp.count_eq]; simp; try omega)
  rcases h6 d.fst with h | h | h | h | h | h <;> (rw [h] at hc7; simp at hc7)

private lemma no_eq_3_6_105 [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hmax : ∀ d, faceSize r d ≤ 105)
    (hk : ∀ v, 0 < curvature r v)
    (h6 : ∀ v : Fin n, fvec r v = [3, 6, 105] ∨ fvec r v = [3, 7, 30] ∨ fvec r v = [4, 4, 105] ∨
      fvec r v = [5, 6, 7] ∨ fvec r v = [3, 3, 3, 105] ∨ fvec r v = [3, 3, 5, 7])
    (v0 : Fin n) (hv0 : fvec r v0 = [3, 6, 105]) : False := by
  have h105m : 105 ∈ fvec r v0 := by rw [hv0]; simp
  obtain ⟨a, ha_fst, hka⟩ := (fvec_mem_iff r v0 105).mp h105m
  have h105_types : ∀ i : ZMod 105,
      fvec r (dartF r a 105 i).fst = [3, 6, 105] ∨
      fvec r (dartF r a 105 i).fst = [4, 4, 105] ∨
      fvec r (dartF r a 105 i).fst = [3, 3, 3, 105] := by
    intro i
    have hm : 105 ∈ fvec r (dartF r a 105 i).fst :=
      (fvec_mem_iff r _ 105).mpr ⟨dartF r a 105 i, rfl, faceSize_dartF hka i⟩
    rcases h6 (dartF r a 105 i).fst with h | h | h | h | h | h
    · left; exact h
    · rw [h] at hm; simp at hm
    · right; left; exact h
    · rw [h] at hm; simp at hm
    · right; right; exact h
    · rw [h] at hm; simp at hm
  have h0_fv : fvec r (dartF r a 105 0).fst = [3, 6, 105] := by simpa [dartF, ha_fst] using hv0
  have h0_deg : Nat.card (G.neighborSet (dartF r a 105 0).fst) = 3 := by
    rw [← fvec_length r, h0_fv]; rfl
  have h0_sides : (sideSize r a 105 (0 - 1) = 3 ∧ sideSize r a 105 0 = 6) ∨
      (sideSize r a 105 (0 - 1) = 6 ∧ sideSize r a 105 0 = 3) := by
    have hs := dartF_side_sizes r a 105 hka (by omega) 0
    have hp := fvec_perm_deg3 r hr (dartF r a 105 0) h0_deg
    rw [h0_fv, hs.1, hs.2.1, hs.2.2] at hp
    have h1m : sideSize r a 105 (0 - 1) ∈ ([3, 6, 105] : List ℕ) := hp.mem_iff.mpr (by simp)
    have h2m : sideSize r a 105 0 ∈ ([3, 6, 105] : List ℕ) := hp.mem_iff.mpr (by simp)
    have hc3 : ([105, sideSize r a 105 0, sideSize r a 105 (0 - 1)] : List ℕ).count 3 = 1 := by
      rw [← hp.count_eq]; decide
    have hc6 : ([105, sideSize r a 105 0, sideSize r a 105 (0 - 1)] : List ℕ).count 6 = 1 := by
      rw [← hp.count_eq]; decide
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1m h2m
    rcases h1m with h1 | h1 | h1 <;> rcases h2m with h2 | h2 | h2
    · rw [h1, h2] at hc6; simp at hc6
    · exact Or.inl ⟨h1, h2⟩
    · rw [h1, h2] at hc6; simp at hc6
    · exact Or.inr ⟨h1, h2⟩
    · rw [h1, h2] at hc3; simp at hc3
    · rw [h1, h2] at hc3; simp at hc3
    · rw [h1, h2] at hc6; simp at hc6
    · rw [h1, h2] at hc3; simp at hc3
    · rw [h1, h2] at hc3; simp at hc3
  have hex_i : ∃ i0 : ZMod 105, sideSize r a 105 i0 = 3 ∧
      (sideSize r a 105 (i0 - 1) = 6 ∨ sideSize r a 105 (i0 + 1) = 6) := by
    rcases h0_sides with ⟨h3, h6'⟩ | ⟨h6', h3⟩
    · exact ⟨0 - 1, h3, Or.inr (by simpa using h6')⟩
    · exact ⟨0, h3, Or.inl h6'⟩
  obtain ⟨i0, hi03, hhas6⟩ := hex_i
  have h3e : faceSize r (dartF r a 105 i0).symm = 3 := hi03
  have hap := apex_dart_spec r (dartF r a 105 i0) h3e
  set d := (faceSuccessor r) ((faceSuccessor r) (dartF r a 105 i0).symm)
  have hi_sides := dartF_side_sizes r a 105 hka (by omega) i0
  have hi1_sides := dartF_side_sizes r a 105 hka (by omega) (i0 + 1)
  have hside_end : ∀ j : ZMod 105, sideSize r a 105 (j - 1) = 3 ∨ sideSize r a 105 j = 3 →
      (Nat.card (G.neighborSet (dartF r a 105 j).fst) = 3 ∧ fvec r (dartF r a 105 j).fst = [3, 6, 105] ∧
        ((sideSize r a 105 (j - 1) = 3 ∧ sideSize r a 105 j = 6) ∨ (sideSize r a 105 (j - 1) = 6 ∧ sideSize r a 105 j = 3))) ∨
      (Nat.card (G.neighborSet (dartF r a 105 j).fst) = 4 ∧ fvec r (dartF r a 105 j).fst = [3, 3, 3, 105]) := by
    intro j hj3
    have hsj := dartF_side_sizes r a 105 hka (by omega) j
    have h3in : 3 ∈ fvec r (dartF r a 105 j).fst := by
      rcases hj3 with h | h
      · exact (fvec_mem_iff r _ 3).mpr ⟨r.symm (dartF r a 105 j), r_symm_fst r hr _, by rw [hsj.2.2, h]⟩
      · exact (fvec_mem_iff r _ 3).mpr ⟨r (dartF r a 105 j), r_fst r hr _, by rw [hsj.2.1, h]⟩
    rcases h105_types j with h | h | h
    · left
      have hd3 : Nat.card (G.neighborSet (dartF r a 105 j).fst) = 3 := by rw [← fvec_length r, h]; rfl
      have hp := fvec_perm_deg3 r hr (dartF r a 105 j) hd3
      rw [h, hsj.1, hsj.2.1, hsj.2.2] at hp
      have h1m : sideSize r a 105 (j - 1) ∈ ([3, 6, 105] : List ℕ) := hp.mem_iff.mpr (by simp)
      have h2m : sideSize r a 105 j ∈ ([3, 6, 105] : List ℕ) := hp.mem_iff.mpr (by simp)
      have hc3 : ([105, sideSize r a 105 j, sideSize r a 105 (j - 1)] : List ℕ).count 3 = 1 := by
        rw [← hp.count_eq]; decide
      have hc6 : ([105, sideSize r a 105 j, sideSize r a 105 (j - 1)] : List ℕ).count 6 = 1 := by
        rw [← hp.count_eq]; decide
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1m h2m
      refine ⟨hd3, h, ?_⟩
      rcases h1m with h1 | h1 | h1 <;> rcases h2m with h2 | h2 | h2
      · rw [h1, h2] at hc6; simp at hc6
      · exact Or.inl ⟨h1, h2⟩
      · rw [h1, h2] at hc6; simp at hc6
      · exact Or.inr ⟨h1, h2⟩
      · rw [h1, h2] at hc3; simp at hc3
      · rw [h1, h2] at hc3; simp at hc3
      · rw [h1, h2] at hc6; simp at hc6
      · rw [h1, h2] at hc3; simp at hc3
      · rw [h1, h2] at hc3; simp at hc3
    · rw [h] at h3in; simp at h3in
    · right; exact ⟨by rw [← fvec_length r, h]; rfl, h⟩
  have hfl_36 : faceSize r (r.symm d) = 6 ∨ faceSize r (r.symm d) = 3 := by
    rw [hap.2.2.2.1]
    rcases hside_end i0 (Or.inr hi03) with ⟨hd3, _, hc⟩ | ⟨hd4, hfv⟩
    · left
      have hper := (curvature_eq_deg3 r hr _ hd3).1
      have hr2 : r (r (dartF r a 105 i0)) = r.symm (dartF r a 105 i0) := (Equiv.eq_symm_apply r).mpr hper
      rw [hr2, hi_sides.2.2]; rcases hc with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
    · right
      have hp4 := fvec_perm_deg4 r hr (dartF r a 105 i0) hd4
      rw [hfv, hi_sides.1] at hp4
      have hm : faceSize r (r (r (dartF r a 105 i0))) ∈ ([3, 3, 3, 105] : List ℕ) := hp4.mem_iff.mpr (by simp)
      have hne : faceSize r (r (r (dartF r a 105 i0))) ≠ 105 := by
        intro he
        have hc2 : 2 ≤ ([105, faceSize r (r (dartF r a 105 i0)), faceSize r (r (r (dartF r a 105 i0))),
            faceSize r (r.symm (dartF r a 105 i0))] : List ℕ).count 105 := by rw [he]; simp
        rw [← hp4.count_eq] at hc2; simp at hc2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with h | h | h | h <;> omega
  have hfr_36 : faceSize r (r d) = 6 ∨ faceSize r (r d) = 3 := by
    rw [hap.2.2.2.2, dartF_succ hka (by omega) i0]
    rcases hside_end (i0 + 1) (Or.inl (by rw [add_sub_cancel_right]; exact hi03)) with ⟨hd3, _, hc⟩ | ⟨hd4, hfv⟩
    · left
      have hper := (curvature_eq_deg3 r hr _ hd3).1
      have hrs2 : r.symm (r.symm (dartF r a 105 (i0 + 1))) = r (dartF r a 105 (i0 + 1)) := by
        apply r.injective; apply r.injective
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hper.symm
      rw [hrs2, hi1_sides.2.1]; rcases hc with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · rw [add_sub_cancel_right] at h; omega
    · right
      have hper := (curvature_eq_deg4 r hr _ hd4).1
      have hrs2 : r.symm (r.symm (dartF r a 105 (i0 + 1))) = r (r (dartF r a 105 (i0 + 1))) := by
        apply r.injective; apply r.injective
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hper.symm
      rw [hrs2]
      have hp4 := fvec_perm_deg4 r hr (dartF r a 105 (i0 + 1)) hd4
      rw [hfv, hi1_sides.1] at hp4
      have hm : faceSize r (r (r (dartF r a 105 (i0 + 1)))) ∈ ([3, 3, 3, 105] : List ℕ) := hp4.mem_iff.mpr (by simp)
      have hne : faceSize r (r (r (dartF r a 105 (i0 + 1)))) ≠ 105 := by
        intro he
        have hc2 : 2 ≤ ([105, faceSize r (r (dartF r a 105 (i0 + 1))), faceSize r (r (r (dartF r a 105 (i0 + 1)))),
            faceSize r (r.symm (dartF r a 105 (i0 + 1)))] : List ℕ).count 105 := by rw [he]; simp
        rw [← hp4.count_eq] at hc2; simp at hc2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with h | h | h | h <;> omega
  have hone6 : faceSize r (r.symm d) = 6 ∨ faceSize r (r d) = 6 := by
    rcases hhas6 with h6l | h6r
    · left
      rcases hside_end i0 (Or.inr hi03) with ⟨hd3, _, _⟩ | ⟨_, hfv⟩
      · have hper := (curvature_eq_deg3 r hr _ hd3).1
        have hr2 : r (r (dartF r a 105 i0)) = r.symm (dartF r a 105 i0) := (Equiv.eq_symm_apply r).mpr hper
        rw [hap.2.2.2.1, hr2, hi_sides.2.2, h6l]
      · exfalso
        have h6in : 6 ∈ fvec r (dartF r a 105 i0).fst :=
          (fvec_mem_iff r _ 6).mpr ⟨r.symm (dartF r a 105 i0), r_symm_fst r hr _, by rw [hi_sides.2.2, h6l]⟩
        rw [hfv] at h6in; simp at h6in
    · right
      rcases hside_end (i0 + 1) (Or.inl (by rw [add_sub_cancel_right]; exact hi03)) with ⟨hd3, _, _⟩ | ⟨_, hfv⟩
      · have hper := (curvature_eq_deg3 r hr _ hd3).1
        have hrs2 : r.symm (r.symm (dartF r a 105 (i0 + 1))) = r (dartF r a 105 (i0 + 1)) := by
          apply r.injective; apply r.injective
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hper.symm
        rw [hap.2.2.2.2, dartF_succ hka (by omega) i0, hrs2, hi1_sides.2.1, h6r]
      · exfalso
        have h6in : 6 ∈ fvec r (dartF r a 105 (i0 + 1)).fst :=
          (fvec_mem_iff r _ 6).mpr ⟨r (dartF r a 105 (i0 + 1)), r_fst r hr _, by rw [hi1_sides.2.1, h6r]⟩
        rw [hfv] at h6in; simp at h6in
  have hbad : 2 ≤ (fvec r d.fst).count 6 ∨ (2 ≤ (fvec r d.fst).count 3 ∧ 1 ≤ (fvec r d.fst).count 6) := by
    rcases fvec_of_dart_sides r hr hmin hf hmax hk d with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
    all_goals
      rw [hap.1] at hp
      rcases hfl_36 with h1 | h1 <;> rcases hfr_36 with h2 | h2
      · left; rw [h1, h2] at hp; rw [hp.count_eq]; simp; try omega
      · right; rw [h1, h2] at hp; rw [hp.count_eq, hp.count_eq]; constructor <;> (simp; try omega)
      · right; rw [h1, h2] at hp; rw [hp.count_eq, hp.count_eq]; constructor <;> (simp; try omega)
      · exfalso; rcases hone6 with h | h <;> omega
  rcases h6 d.fst with h | h | h | h | h | h <;> (rw [h] at hbad; simp at hbad)

private lemma no_eq_105 [DecidableRel G.Adj] (hp : IsPCC G) (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hmax : ∀ d, faceSize r d ≤ 105)
    (hk : ∀ v, 0 < curvature r v)
    (h6 : ∀ v : Fin n, fvec r v = [3, 6, 105] ∨ fvec r v = [3, 7, 30] ∨ fvec r v = [4, 4, 105] ∨
      fvec r v = [5, 6, 7] ∨ fvec r v = [3, 3, 3, 105] ∨ fvec r v = [3, 3, 5, 7])
    (v0 : Fin n) (hv0 : fvec r v0 = [4, 4, 105] ∨ fvec r v0 = [3, 3, 3, 105]) : False := by
  have h105m : 105 ∈ fvec r v0 := by rcases hv0 with h | h <;> (rw [h]; simp)
  obtain ⟨a, _, hka⟩ := (fvec_mem_iff r v0 105).mp h105m
  have htwo : ∀ i : ZMod 105,
      fvec r (vertF r a 105 i) = [4, 4, 105] ∨ fvec r (vertF r a 105 i) = [3, 3, 3, 105] := by
    intro i
    have hm : 105 ∈ fvec r (vertF r a 105 i) :=
      (fvec_mem_iff r _ 105).mpr ⟨dartF r a 105 i, rfl, faceSize_dartF hka i⟩
    rcases h6 (vertF r a 105 i) with h | h | h | h | h | h
    · exact False.elim (no_eq_3_6_105 r hr hp.2.1 hf hmax hk h6 _ h)
    · rw [h] at hm; simp at hm
    · left; exact h
    · rw [h] at hm; simp at hm
    · right; exact h
    · rw [h] at hm; simp at hm
  have hsame : ∀ i : ZMod 105,
      (sideSize r a 105 (i - 1) = 4 ∧ sideSize r a 105 i = 4) ∨
      (sideSize r a 105 (i - 1) = 3 ∧ sideSize r a 105 i = 3 ∧
        Nat.card (G.neighborSet (vertF r a 105 i)) = 4) := by
    intro i
    rcases dart_ge12_sides_spec r hr hp.2.1 hf hmax hk a 105 hka (by omega) i with ⟨h4, hs1, hs2, _⟩ | ⟨h3, hp', _⟩
    · right; exact ⟨hs1, hs2, h4⟩
    · left
      rcases htwo i with h44 | h333
      · change (fvec r (vertF r a 105 i)).Perm _ at hp'; rw [h44] at hp'
        have h1m : sideSize r a 105 (i - 1) ∈ ([4, 4, 105] : List ℕ) := hp'.mem_iff.mpr (by simp)
        have h2m : sideSize r a 105 i ∈ ([4, 4, 105] : List ℕ) := hp'.mem_iff.mpr (by simp)
        have hc4 : ([sideSize r a 105 (i - 1), sideSize r a 105 i, 105] : List ℕ).count 4 = 2 := by
          rw [← hp'.count_eq]; decide
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1m h2m
        rcases h1m with h1 | h1 | h1 <;> rcases h2m with h2 | h2 | h2
        · exact ⟨h1, h2⟩
        · exact ⟨h1, h2⟩
        · rw [h1, h2] at hc4; simp at hc4
        · exact ⟨h1, h2⟩
        · exact ⟨h1, h2⟩
        · rw [h1, h2] at hc4; simp at hc4
        · rw [h1, h2] at hc4; simp at hc4
        · rw [h1, h2] at hc4; simp at hc4
        · rw [h1, h2] at hc4; simp at hc4
      · exfalso; have hl : (fvec r (vertF r a 105 i)).length = 3 := by rw [fvec_length]; exact h3
        rw [h333] at hl; simp at hl
  have hconst : ∀ i : ZMod 105, sideSize r a 105 i = sideSize r a 105 0 := by
    have hstep : ∀ t : ℕ, sideSize r a 105 (t : ZMod 105) = sideSize r a 105 0 := by
      intro t; induction t with
      | zero => simp
      | succ t ih =>
        push_cast
        rcases hsame ((t : ZMod 105) + 1) with ⟨h1, h2⟩ | ⟨h1, h2, _⟩ <;>
          (rw [add_sub_cancel_right, ih] at h1; omega)
    intro i; have := hstep i.val; simpa [ZMod.natCast_zmod_val] using this
  rcases hsame 0 with ⟨_, h4⟩ | ⟨_, h3, _⟩
  · exact no_all_quads hp hr he hf hk hka (by omega) (fun i => (hconst i).trans h4)
  · refine no_all_deg4 hp hr he hf hk hka (by omega) (fun i => ?_)
    have hsi : sideSize r a 105 i = 3 := (hconst i).trans h3
    rcases hsame i with ⟨_, h4⟩ | ⟨_, _, hd4⟩
    · omega
    · exact hd4

private lemma count_6_on_5_or_7 [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hmax : ∀ d, faceSize r d ≤ 105)
    (hk : ∀ v, 0 < curvature r v)
    (h2 : ∀ v : Fin n, fvec r v = [5, 6, 7] ∨ fvec r v = [3, 3, 5, 7])
    (a : G.Dart) (m : ℕ) (hka : faceSize r a = m) (hm : m = 5 ∨ m = 7) :
    (Finset.univ.filter (fun e : G.Dart => (faceSuccessor r).SameCycle a e ∧ faceSize r e.symm = 6)).card =
      if m = 5 then 1 else 2 := by
  classical
  have hm0 : 0 < m := by omega
  have : NeZero m := ⟨by omega⟩
  let other : ℕ := if m = 5 then 7 else 5
  have hmo : (m = 5 ∧ other = 7) ∨ (m = 7 ∧ other = 5) := by rcases hm with rfl | rfl <;> simp [other]
  -- Biject the filter with {i : ZMod m | sideSize r a m i = 6}
  have hcard_bij : (Finset.univ.filter (fun e : G.Dart => (faceSuccessor r).SameCycle a e ∧ faceSize r e.symm = 6)).card =
      (Finset.univ.filter (fun i : ZMod m => sideSize r a m i = 6)).card := by
    symm
    apply Finset.card_bij (fun i _ => dartF r a m i)
    · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, dartF_sameCycle i, (Finset.mem_filter.mp hi).2⟩
    · intro i _ j _ h; exact dartF_inj hka hm0 h
    · intro e he
      obtain ⟨hsc, h6⟩ := (Finset.mem_filter.mp he).2
      have hcard : (Finset.univ.filter (fun y => (faceSuccessor r).SameCycle a y)).card = m := by
        rw [← faceSize_eq_card]; exact hka
      obtain ⟨_, _, _, hiff⟩ := perm_iterate_period (faceSuccessor r) a
      rw [hcard] at hiff
      obtain ⟨t, ht, rfl⟩ := (hiff e).mp hsc
      refine ⟨(t : ZMod m), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · unfold sideSize dartF; rw [ZMod.val_natCast, Nat.mod_eq_of_lt ht]; exact h6
      · unfold dartF; rw [ZMod.val_natCast, Nat.mod_eq_of_lt ht]
  rw [hcard_bij]
  -- Local pair structure at each i : ZMod m
  have hlocal : ∀ i : ZMod m,
      ((sideSize r a m (i - 1) = 6 ∧ sideSize r a m i = other) ∨
       (sideSize r a m (i - 1) = other ∧ sideSize r a m i = 6)) ∨
      (Nat.card (G.neighborSet (dartF r a m i).fst) = 4 ∧
        ((sideSize r a m (i - 1) = 3 ∧ sideSize r a m i = other ∧ faceSize r (r (r (dartF r a m i))) = 3) ∨
         (sideSize r a m (i - 1) = other ∧ sideSize r a m i = 3 ∧ faceSize r (r (r (dartF r a m i))) = 3) ∨
         (sideSize r a m (i - 1) = 3 ∧ sideSize r a m i = 3 ∧ faceSize r (r (r (dartF r a m i))) = other))) := by
    intro i
    have hs := dartF_side_sizes r a m hka hm0 i
    rcases h2 (dartF r a m i).fst with h567 | h3357
    · left
      have hd3 : Nat.card (G.neighborSet (dartF r a m i).fst) = 3 := by rw [← fvec_length r, h567]; rfl
      have hp := fvec_perm_deg3 r hr (dartF r a m i) hd3
      rw [h567, hs.1, hs.2.1, hs.2.2] at hp
      have h1m : sideSize r a m (i - 1) ∈ ([5, 6, 7] : List ℕ) := hp.mem_iff.mpr (by simp)
      have h2m : sideSize r a m i ∈ ([5, 6, 7] : List ℕ) := hp.mem_iff.mpr (by simp)
      have hc6 : ([m, sideSize r a m i, sideSize r a m (i - 1)] : List ℕ).count 6 = 1 := by
        rw [← hp.count_eq]; decide
      have hco : ([m, sideSize r a m i, sideSize r a m (i - 1)] : List ℕ).count other = 1 := by
        rw [← hp.count_eq]; rcases hmo with ⟨rfl, ho⟩ | ⟨rfl, ho⟩ <;> (rw [ho]; decide)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1m h2m
      generalize sideSize r a m (i - 1) = s1 at h1m hc6 hco ⊢
      generalize sideSize r a m i = s2 at h2m hc6 hco ⊢
      rcases hmo with ⟨hm5, ho7⟩ | ⟨hm7, ho5⟩
      · rw [hm5] at hc6 hco; rw [ho7] at hco ⊢
        rcases h1m with h1 | h1 | h1 <;> rcases h2m with h2 | h2 | h2
        · rw [h1, h2] at hc6; simp at hc6
        · rw [h1, h2] at hco; simp at hco
        · rw [h1, h2] at hc6; simp at hc6
        · rw [h1, h2] at hco; simp at hco
        · rw [h1, h2] at hco; simp at hco
        · exact Or.inl ⟨h1, h2⟩
        · rw [h1, h2] at hc6; simp at hc6
        · exact Or.inr ⟨h1, h2⟩
        · rw [h1, h2] at hc6; simp at hc6
      · rw [hm7] at hc6 hco; rw [ho5] at hco ⊢
        rcases h1m with h1 | h1 | h1 <;> rcases h2m with h2 | h2 | h2
        · rw [h1, h2] at hc6; simp at hc6
        · exact Or.inr ⟨h1, h2⟩
        · rw [h1, h2] at hc6; simp at hc6
        · exact Or.inl ⟨h1, h2⟩
        · rw [h1, h2] at hco; simp at hco
        · rw [h1, h2] at hco; simp at hco
        · rw [h1, h2] at hc6; simp at hc6
        · rw [h1, h2] at hco; simp at hco
        · rw [h1, h2] at hc6; simp at hc6
    · right
      have hd4 : Nat.card (G.neighborSet (dartF r a m i).fst) = 4 := by rw [← fvec_length r, h3357]; rfl
      refine ⟨hd4, ?_⟩
      have hp := fvec_perm_deg4 r hr (dartF r a m i) hd4
      rw [h3357, hs.1, hs.2.1, hs.2.2] at hp
      set x := faceSize r (r (r (dartF r a m i)))
      have h1m : sideSize r a m (i - 1) ∈ ([3, 3, 5, 7] : List ℕ) := hp.mem_iff.mpr (by simp)
      have h2m : sideSize r a m i ∈ ([3, 3, 5, 7] : List ℕ) := hp.mem_iff.mpr (by simp)
      have hxm : x ∈ ([3, 3, 5, 7] : List ℕ) := hp.mem_iff.mpr (by simp)
      have hc3 : ([m, sideSize r a m i, x, sideSize r a m (i - 1)] : List ℕ).count 3 = 2 := by
        rw [← hp.count_eq]; decide
      have hco : ([m, sideSize r a m i, x, sideSize r a m (i - 1)] : List ℕ).count other = 1 := by
        rw [← hp.count_eq]; rcases hmo with ⟨rfl, ho⟩ | ⟨rfl, ho⟩ <;> (rw [ho]; decide)
      have hcm : ([m, sideSize r a m i, x, sideSize r a m (i - 1)] : List ℕ).count m = 1 := by
        rw [← hp.count_eq]; rcases hm with rfl | rfl <;> decide
      generalize sideSize r a m (i - 1) = s1 at h1m hc3 hco hcm ⊢
      generalize sideSize r a m i = s2 at h2m hc3 hco hcm ⊢
      have h1_3o : s1 = 3 ∨ s1 = other := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1m
        rcases h1m with h | h | h | h
        · left; exact h
        · left; exact h
        · rcases hmo with ⟨hm5, ho7⟩ | ⟨hm7, ho5⟩
          · exfalso; rw [hm5, h] at hcm; simp only [List.count_cons, List.count_nil, beq_iff_eq] at hcm; split_ifs at hcm <;> omega
          · right; omega
        · rcases hmo with ⟨hm5, ho7⟩ | ⟨hm7, ho5⟩
          · right; omega
          · exfalso; rw [hm7, h] at hcm; simp only [List.count_cons, List.count_nil, beq_iff_eq] at hcm; split_ifs at hcm <;> omega
      have h2_3o : s2 = 3 ∨ s2 = other := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h2m
        rcases h2m with h | h | h | h
        · left; exact h
        · left; exact h
        · rcases hmo with ⟨hm5, ho7⟩ | ⟨hm7, ho5⟩
          · exfalso; rw [hm5, h] at hcm; simp only [List.count_cons, List.count_nil, beq_iff_eq] at hcm; split_ifs at hcm <;> omega
          · right; omega
        · rcases hmo with ⟨hm5, ho7⟩ | ⟨hm7, ho5⟩
          · right; omega
          · exfalso; rw [hm7, h] at hcm; simp only [List.count_cons, List.count_nil, beq_iff_eq] at hcm; split_ifs at hcm <;> omega
      have hx_3o : x = 3 ∨ x = other := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hxm
        rcases hxm with h | h | h | h
        · left; exact h
        · left; exact h
        · rcases hmo with ⟨hm5, ho7⟩ | ⟨hm7, ho5⟩
          · exfalso; rw [hm5, h] at hcm; simp only [List.count_cons, List.count_nil, beq_iff_eq] at hcm; split_ifs at hcm <;> omega
          · right; omega
        · rcases hmo with ⟨hm5, ho7⟩ | ⟨hm7, ho5⟩
          · right; omega
          · exfalso; rw [hm7, h] at hcm; simp only [List.count_cons, List.count_nil, beq_iff_eq] at hcm; split_ifs at hcm <;> omega
      rcases h1_3o with h1 | h1 <;> rcases h2_3o with h2 | h2 <;> rcases hx_3o with hx | hx
      · exfalso; rw [h1, h2, hx] at hc3; rcases hm with rfl | rfl <;> simp at hc3
      · right; right; exact ⟨h1, h2, hx⟩
      · left; exact ⟨h1, h2, hx⟩
      · exfalso; rw [h1, h2, hx] at hc3; rcases hmo with ⟨rfl, ho⟩ | ⟨rfl, ho⟩ <;> (rw [ho] at hc3; simp at hc3)
      · right; left; exact ⟨h1, h2, hx⟩
      · exfalso; rw [h1, h2, hx] at hc3; rcases hmo with ⟨rfl, ho⟩ | ⟨rfl, ho⟩ <;> (rw [ho] at hc3; simp at hc3)
      · exfalso; rw [h1, h2, hx] at hc3; rcases hmo with ⟨rfl, ho⟩ | ⟨rfl, ho⟩ <;> (rw [ho] at hc3; simp at hc3)
      · exfalso; rw [h1, h2, hx] at hc3; rcases hmo with ⟨rfl, ho⟩ | ⟨rfl, ho⟩ <;> (rw [ho] at hc3; simp at hc3)
  -- For every i with sideSize i = 3, {sideSize(i-1), sideSize(i+1)} = {3, other}
  have htri_nbr : ∀ i : ZMod m, sideSize r a m i = 3 →
      (sideSize r a m (i - 1) = 3 ∧ sideSize r a m (i + 1) = other) ∨
      (sideSize r a m (i - 1) = other ∧ sideSize r a m (i + 1) = 3) := by
    intro i h3
    have h3e : faceSize r (dartF r a m i).symm = 3 := h3
    have hap := apex_dart_spec r (dartF r a m i) h3e
    set d := (faceSuccessor r) ((faceSuccessor r) (dartF r a m i).symm)
    have h1_c : (sideSize r a m (i - 1) = other ∧ faceSize r (r.symm d) = 3) ∨
        (sideSize r a m (i - 1) = 3 ∧ faceSize r (r.symm d) = other) := by
      rw [hap.2.2.2.1]
      rcases hlocal i with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, (⟨_, h, _⟩ | ⟨h1, _, hx⟩ | ⟨h1, _, hx⟩)⟩
      · rcases hmo with ⟨_, ho⟩ | ⟨_, ho⟩ <;> omega
      · omega
      · rcases hmo with ⟨_, ho⟩ | ⟨_, ho⟩ <;> omega
      · left; exact ⟨h1, hx⟩
      · right; exact ⟨h1, hx⟩
    have h2_c : (sideSize r a m (i + 1) = other ∧ faceSize r (r d) = 3) ∨
        (sideSize r a m (i + 1) = 3 ∧ faceSize r (r d) = other) := by
      rw [hap.2.2.2.2, dartF_succ hka hm0 i]
      rcases hlocal (i + 1) with (⟨h, _⟩ | ⟨h, _⟩) | ⟨hd4, (⟨_, h2, hx⟩ | ⟨h, _, _⟩ | ⟨_, h2, hx⟩)⟩
      · rw [add_sub_cancel_right] at h; omega
      · rw [add_sub_cancel_right] at h; rcases hmo with ⟨_, ho⟩ | ⟨_, ho⟩ <;> omega
      · have hper := (curvature_eq_deg4 r hr _ hd4).1
        have hrs2 : r.symm (r.symm (dartF r a m (i + 1))) = r (r (dartF r a m (i + 1))) := by
          apply r.injective; apply r.injective
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hper.symm
        left; rw [hrs2]; exact ⟨h2, hx⟩
      · rw [add_sub_cancel_right] at h; rcases hmo with ⟨_, ho⟩ | ⟨_, ho⟩ <;> omega
      · have hper := (curvature_eq_deg4 r hr _ hd4).1
        have hrs2 : r.symm (r.symm (dartF r a m (i + 1))) = r (r (dartF r a m (i + 1))) := by
          apply r.injective; apply r.injective
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hper.symm
        right; rw [hrs2]; exact ⟨h2, hx⟩
    have hfv_d : fvec r d.fst = [3, 3, 5, 7] := by
      have h3in : 3 ∈ fvec r d.fst := (fvec_mem_iff r _ 3).mpr ⟨d, rfl, hap.1⟩
      rcases h2 d.fst with h | h
      · rw [h] at h3in; simp at h3in
      · exact h
    have hd4_d : Nat.card (G.neighborSet d.fst) = 4 := by rw [← fvec_length r, hfv_d]; rfl
    have hpd := fvec_perm_deg4 r hr d hd4_d
    rw [hfv_d, hap.1] at hpd
    rcases h1_c with ⟨h1o, hl3⟩ | ⟨h13, hlo⟩ <;> rcases h2_c with ⟨h2o, hr3⟩ | ⟨h23, hro⟩
    · exfalso; rw [hl3, hr3] at hpd
      have hc3 : 3 ≤ ([3, 3, faceSize r (r (r d)), 3] : List ℕ).count 3 := by simp
      rw [← hpd.count_eq] at hc3; simp at hc3
    · right; exact ⟨h1o, h23⟩
    · left; exact ⟨h13, h2o⟩
    · exfalso; rw [hlo, hro] at hpd
      have hco : 2 ≤ ([3, other, faceSize r (r (r d)), other] : List ℕ).count other := by
        simp [List.count_cons]; omega
      rw [← hpd.count_eq] at hco; rcases hmo with ⟨_, ho⟩ | ⟨_, ho⟩ <;> (rw [ho] at hco; simp at hco)
  -- Now count S3, S6, So on ZMod m: 3 * p + 2 * c6 = m!
  let S3 := Finset.univ.filter (fun i : ZMod m => sideSize r a m i = 3)
  let S6 := Finset.univ.filter (fun i : ZMod m => sideSize r a m i = 6)
  let So := Finset.univ.filter (fun i : ZMod m => sideSize r a m i = other)
  let S3L := Finset.univ.filter (fun i : ZMod m => sideSize r a m i = 3 ∧ sideSize r a m (i + 1) = 3)
  let S3R := Finset.univ.filter (fun i : ZMod m => sideSize r a m i = 3 ∧ sideSize r a m (i - 1) = 3)
  have hS3_eq : S3 = S3L ∪ S3R := by
    ext i; simp only [S3, S3L, S3R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h3; rcases htri_nbr i h3 with ⟨h1, _⟩ | ⟨_, h2⟩
      · right; exact ⟨h3, h1⟩
      · left; exact ⟨h3, h2⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hS3_disj : Disjoint S3L S3R := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have ⟨h3, hp⟩ := (Finset.mem_filter.mp h1).2
    have ⟨_, hm'⟩ := (Finset.mem_filter.mp h2).2
    rcases htri_nbr i h3 with ⟨_, h⟩ | ⟨h, _⟩ <;> (rcases hmo with ⟨_, ho⟩ | ⟨_, ho⟩ <;> omega)
  have hS3_LR : S3L.card = S3R.card := by
    apply Finset.card_bij (fun i _ => i + 1)
    · intro i hi; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, by rw [add_sub_cancel_right]; exact h1⟩
    · intro i _ j _ h; linear_combination h
    · intro j hj; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
      exact ⟨j - 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, by simpa [sub_add_cancel] using h1⟩, sub_add_cancel j 1⟩
  have hS3_card : S3.card = 2 * S3L.card := by
    rw [hS3_eq, Finset.card_union_of_disjoint hS3_disj, ← hS3_LR]; omega
  -- Every i ∈ So has s(i+1) ∈ {3, 6}, specifically s(i+1) = 6 OR i+1 ∈ S3L!
  have hSo_eq : So.card = S6.card + S3L.card := by
    have hdisj : Disjoint S6 S3L := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.1; omega
    rw [← Finset.card_union_of_disjoint hdisj]
    apply Finset.card_bij (fun i _ => i + 1)
    · intro i hi
      have ho : sideSize r a m i = other := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_union]
      rcases hlocal (i + 1) with (⟨h1, _⟩ | ⟨_, h2⟩) | ⟨_, (⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨h1, _, _⟩)⟩
      · rw [add_sub_cancel_right] at h1; rcases hmo with ⟨_, ho'⟩ | ⟨_, ho'⟩ <;> omega
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      · rw [add_sub_cancel_right] at h1; rcases hmo with ⟨_, ho'⟩ | ⟨_, ho'⟩ <;> omega
      · right
        have h3_1 : sideSize r a m (i + 1) = 3 := h2
        have h3_2 : sideSize r a m (i + 1 + 1) = 3 := by
          rcases htri_nbr (i + 1) h3_1 with ⟨h, _⟩ | ⟨_, h⟩
          · rw [add_sub_cancel_right] at h; rcases hmo with ⟨_, ho'⟩ | ⟨_, ho'⟩ <;> omega
          · exact h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3_1, h3_2⟩
      · rw [add_sub_cancel_right] at h1; rcases hmo with ⟨_, ho'⟩ | ⟨_, ho'⟩ <;> omega
    · intro i _ j _ h; linear_combination h
    · intro j hj
      refine ⟨j - 1, ?_, sub_add_cancel j 1⟩
      apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _, ?_⟩
      rw [Finset.mem_union] at hj
      rcases hj with h6 | h3l
      · have h6' : sideSize r a m j = 6 := (Finset.mem_filter.mp h6).2
        rcases hlocal j with (⟨_, h⟩ | ⟨h, _⟩) | ⟨_, (⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩)⟩
        · rcases hmo with ⟨_, ho'⟩ | ⟨_, ho'⟩ <;> omega
        · exact h
        · rcases hmo with ⟨_, ho'⟩ | ⟨_, ho'⟩ <;> omega
        · omega
        · omega
      · have ⟨h3, h3p⟩ := (Finset.mem_filter.mp h3l).2
        rcases htri_nbr j h3 with ⟨_, h⟩ | ⟨h, _⟩
        · rcases hmo with ⟨_, ho'⟩ | ⟨_, ho'⟩ <;> omega
        · exact h
  -- Partition ZMod m into S3 ∪ S6 ∪ So
  have hpart : S3.card + S6.card + So.card = m := by
    have hd1 : Disjoint S3 S6 := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hd2 : Disjoint (S3 ∪ S6) So := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have ho := (Finset.mem_filter.mp h2).2
      rw [Finset.mem_union] at h1
      rcases h1 with h3 | h6
      · have := (Finset.mem_filter.mp h3).2; rcases hmo with ⟨_, ho'⟩ | ⟨_, ho'⟩ <;> omega
      · have := (Finset.mem_filter.mp h6).2; rcases hmo with ⟨_, ho'⟩ | ⟨_, ho'⟩ <;> omega
    have hu : S3 ∪ S6 ∪ So = Finset.univ := by
      ext i; simp only [S3, S6, So, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases hlocal i with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, (⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩)⟩
      · right; exact h
      · left; right; exact h
      · right; exact h
      · left; left; exact h
      · left; left; exact h
    have h1 := Finset.card_union_of_disjoint hd2
    rw [hu, Finset.card_univ, ZMod.card, Finset.card_union_of_disjoint hd1] at h1
    omega
  change S6.card = if m = 5 then 1 else 2
  rcases hm with rfl | rfl <;> (simp; omega)

private lemma count_5_eq_7_on_6 [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (h2 : ∀ v : Fin n, fvec r v = [5, 6, 7] ∨ fvec r v = [3, 3, 5, 7])
    (a : G.Dart) (hka : faceSize r a = 6) :
    (Finset.univ.filter (fun e : G.Dart => (faceSuccessor r).SameCycle a e ∧ faceSize r e.symm = 5)).card =
    (Finset.univ.filter (fun e : G.Dart => (faceSuccessor r).SameCycle a e ∧ faceSize r e.symm = 7)).card := by
  classical
  have h567 : ∀ e : G.Dart, (faceSuccessor r).SameCycle a e →
      (faceSize r e.symm = 5 ∧ faceSize r ((faceSuccessor r) e).symm = 7) ∨
      (faceSize r e.symm = 7 ∧ faceSize r ((faceSuccessor r) e).symm = 5) := by
    intro e hsc
    set e1 := (faceSuccessor r) e
    have hfe1 : faceSize r e1 = 6 :=
      (faceSize_faceSuccessor r e).trans ((faceSize_of_sameCycle r hsc).symm.trans hka)
    have h6in : 6 ∈ fvec r e1.fst := (fvec_mem_iff r _ 6).mpr ⟨e1, rfl, hfe1⟩
    have hfv : fvec r e1.fst = [5, 6, 7] := by
      rcases h2 e1.fst with h | h; exact h; rw [h] at h6in; simp at h6in
    have hd3 : Nat.card (G.neighborSet e1.fst) = 3 := by rw [← fvec_length r, hfv]; rfl
    have hp := fvec_perm_deg3 r hr e1 hd3
    have hrs : faceSize r (r.symm e1) = faceSize r e.symm := by
      rw [faceSize_r_symm_eq_prev_symm]; simp [e1]
    have hr1 : faceSize r (r e1) = faceSize r e1.symm := by
      have := faceSize_faceSuccessor r e1.symm
      rw [faceSuccessor_apply, SimpleGraph.Dart.symm_symm] at this; exact this
    rw [hfv, hfe1, hr1, hrs] at hp
    have h1m : faceSize r e.symm ∈ ([5, 6, 7] : List ℕ) := hp.mem_iff.mpr (by simp)
    have h2m : faceSize r e1.symm ∈ ([5, 6, 7] : List ℕ) := hp.mem_iff.mpr (by simp)
    have hc5 : ([6, faceSize r e1.symm, faceSize r e.symm] : List ℕ).count 5 = 1 := by rw [← hp.count_eq]; decide
    have hc7 : ([6, faceSize r e1.symm, faceSize r e.symm] : List ℕ).count 7 = 1 := by rw [← hp.count_eq]; decide
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1m h2m
    rcases h1m with h1 | h1 | h1 <;> rcases h2m with h2 | h2 | h2
    · rw [h1, h2] at hc7; simp at hc7
    · rw [h1, h2] at hc7; simp at hc7
    · exact Or.inl ⟨h1, h2⟩
    · rw [h1, h2] at hc7; simp at hc7
    · rw [h1, h2] at hc5; simp at hc5
    · rw [h1, h2] at hc5; simp at hc5
    · exact Or.inr ⟨h1, h2⟩
    · rw [h1, h2] at hc5; simp at hc5
    · rw [h1, h2] at hc5; simp at hc5
  apply Finset.card_bij (fun e _ => (faceSuccessor r) e)
  · intro e he
    obtain ⟨hsc, h5⟩ := (Finset.mem_filter.mp he).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsc.trans ⟨1, by simp⟩, ?_⟩
    rcases h567 e hsc with ⟨_, h7⟩ | ⟨h7, _⟩ <;> omega
  · intro e1 _ e2 _ h; exact (faceSuccessor r).injective h
  · intro e1 he1
    obtain ⟨hsc1, h7⟩ := (Finset.mem_filter.mp he1).2
    set e := (faceSuccessor r).symm e1
    have hsc : (faceSuccessor r).SameCycle a e := hsc1.trans ⟨-1, by simp [e]⟩
    refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsc, ?_⟩, Equiv.apply_symm_apply _ _⟩
    have hpe : (faceSuccessor r) e = e1 := Equiv.apply_symm_apply _ _
    rcases h567 e hsc with ⟨h5, _⟩ | ⟨_, h5⟩
    · exact h5
    · rw [hpe] at h5; omega

private lemma no_all_567_3357 [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hn210 : 210 ≤ n)
    (hf : ∀ d, 3 ≤ faceSize r d) (hmax : ∀ d, faceSize r d ≤ 105)
    (hk : ∀ v, 0 < curvature r v)
    (h2 : ∀ v : Fin n, fvec r v = [5, 6, 7] ∨ fvec r v = [3, 3, 5, 7]) : False := by
  classical
  let p := faceSuccessor r
  let Q := Quotient (Equiv.Perm.SameCycle.setoid p)
  let q : G.Dart → Q := Quotient.mk _
  let : Finite Q := Finite.of_surjective q Quotient.mk_surjective
  let : Fintype Q := Fintype.ofFinite _
  let fiber (σ : Q) := Finset.univ.filter (fun d : G.Dart => q d = σ)
  have hfib_eq : ∀ d : G.Dart, fiber (q d) = Finset.univ.filter (fun e : G.Dart => p.SameCycle d e) := by
    intro d; ext e; simp only [fiber, q, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => (Quotient.exact h).symm, fun h => (Quotient.sound h).symm⟩
  let E56 := Finset.univ.filter (fun d : G.Dart => faceSize r d = 5 ∧ faceSize r d.symm = 6)
  let E76 := Finset.univ.filter (fun d : G.Dart => faceSize r d = 7 ∧ faceSize r d.symm = 6)
  have hD5 : (Finset.univ.filter (fun d : G.Dart => faceSize r d = 5)).card = n := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := fun d : G.Dart => d.fst)
      (s := Finset.univ.filter (fun d : G.Dart => faceSize r d = 5)) (t := (Finset.univ : Finset (Fin n)))
      (fun _ _ => Finset.mem_univ _)
    rw [h1]
    have hv1 : ∀ v : Fin n, ((Finset.univ.filter (fun d : G.Dart => faceSize r d = 5)).filter (fun d => d.fst = v)).card = 1 := by
      intro v
      have heq : (Finset.univ.filter (fun d : G.Dart => faceSize r d = 5)).filter (fun d => d.fst = v) =
          Finset.univ.filter (fun d : G.Dart => d.fst = v ∧ faceSize r d = 5) := by ext d; simp [and_comm]
      rw [heq, ← fvec_count_eq r v 5]
      rcases h2 v with h | h <;> (rw [h]; decide)
    simp [hv1]
  have hD7 : (Finset.univ.filter (fun d : G.Dart => faceSize r d = 7)).card = n := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := fun d : G.Dart => d.fst)
      (s := Finset.univ.filter (fun d : G.Dart => faceSize r d = 7)) (t := (Finset.univ : Finset (Fin n)))
      (fun _ _ => Finset.mem_univ _)
    rw [h1]
    have hv1 : ∀ v : Fin n, ((Finset.univ.filter (fun d : G.Dart => faceSize r d = 7)).filter (fun d => d.fst = v)).card = 1 := by
      intro v
      have heq : (Finset.univ.filter (fun d : G.Dart => faceSize r d = 7)).filter (fun d => d.fst = v) =
          Finset.univ.filter (fun d : G.Dart => d.fst = v ∧ faceSize r d = 7) := by ext d; simp [and_comm]
      rw [heq, ← fvec_count_eq r v 7]
      rcases h2 v with h | h <;> (rw [h]; decide)
    simp [hv1]
  have h5_rel : 5 * E56.card = (Finset.univ.filter (fun d : G.Dart => faceSize r d = 5)).card := by
    have hL := Finset.card_eq_sum_card_fiberwise (f := q) (s := E56) (t := (Finset.univ : Finset Q)) (fun _ _ => Finset.mem_univ _)
    have hR := Finset.card_eq_sum_card_fiberwise (f := q) (s := Finset.univ.filter (fun d : G.Dart => faceSize r d = 5))
      (t := (Finset.univ : Finset Q)) (fun _ _ => Finset.mem_univ _)
    rw [hL, hR, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective σ
    by_cases h5 : faceSize r a = 5
    · have hfl : (E56.filter (fun d => q d = q a)) =
          Finset.univ.filter (fun e : G.Dart => p.SameCycle a e ∧ faceSize r e.symm = 6) := by
        ext e; simp only [E56, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨_, h6⟩, hq⟩; exact ⟨(Quotient.exact hq).symm, h6⟩
        · rintro ⟨hsc, h6⟩; exact ⟨⟨(faceSize_of_sameCycle r hsc).symm.trans h5, h6⟩, (Quotient.sound hsc).symm⟩
      have hfr : ((Finset.univ.filter (fun d : G.Dart => faceSize r d = 5)).filter (fun d => q d = q a)) =
          Finset.univ.filter (fun e : G.Dart => p.SameCycle a e) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, hq⟩; exact (Quotient.exact hq).symm
        · intro hsc; exact ⟨(faceSize_of_sameCycle r hsc).symm.trans h5, (Quotient.sound hsc).symm⟩
      rw [hfl, hfr, count_6_on_5_or_7 r hr hmin hf hmax hk h2 a 5 h5 (Or.inl rfl), if_pos rfl,
        ← faceSize_eq_card r a, h5]; omega
    · have hfl : (E56.filter (fun d => q d = q a)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro e he
        have he5 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1
        have hq := (Finset.mem_filter.mp he).2
        exact h5 ((faceSize_of_sameCycle r (Quotient.exact hq).symm).trans he5)
      have hfr : ((Finset.univ.filter (fun d : G.Dart => faceSize r d = 5)).filter (fun d => q d = q a)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro e he
        have he5 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
        have hq := (Finset.mem_filter.mp he).2
        exact h5 ((faceSize_of_sameCycle r (Quotient.exact hq).symm).trans he5)
      rw [hfl, hfr]; simp
  have h7_rel : 7 * E76.card = 2 * (Finset.univ.filter (fun d : G.Dart => faceSize r d = 7)).card := by
    have hL := Finset.card_eq_sum_card_fiberwise (f := q) (s := E76) (t := (Finset.univ : Finset Q)) (fun _ _ => Finset.mem_univ _)
    have hR := Finset.card_eq_sum_card_fiberwise (f := q) (s := Finset.univ.filter (fun d : G.Dart => faceSize r d = 7))
      (t := (Finset.univ : Finset Q)) (fun _ _ => Finset.mem_univ _)
    rw [hL, hR, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective σ
    by_cases h7 : faceSize r a = 7
    · have hfl : (E76.filter (fun d => q d = q a)) =
          Finset.univ.filter (fun e : G.Dart => p.SameCycle a e ∧ faceSize r e.symm = 6) := by
        ext e; simp only [E76, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨_, h6⟩, hq⟩; exact ⟨(Quotient.exact hq).symm, h6⟩
        · rintro ⟨hsc, h6⟩; exact ⟨⟨(faceSize_of_sameCycle r hsc).symm.trans h7, h6⟩, (Quotient.sound hsc).symm⟩
      have hfr : ((Finset.univ.filter (fun d : G.Dart => faceSize r d = 7)).filter (fun d => q d = q a)) =
          Finset.univ.filter (fun e : G.Dart => p.SameCycle a e) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, hq⟩; exact (Quotient.exact hq).symm
        · intro hsc; exact ⟨(faceSize_of_sameCycle r hsc).symm.trans h7, (Quotient.sound hsc).symm⟩
      rw [hfl, hfr, count_6_on_5_or_7 r hr hmin hf hmax hk h2 a 7 h7 (Or.inr rfl), if_neg (by omega),
        ← faceSize_eq_card r a, h7]; rfl
    · have hfl : (E76.filter (fun d => q d = q a)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro e he
        have he7 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1
        have hq := (Finset.mem_filter.mp he).2
        exact h7 ((faceSize_of_sameCycle r (Quotient.exact hq).symm).trans he7)
      have hfr : ((Finset.univ.filter (fun d : G.Dart => faceSize r d = 7)).filter (fun d => q d = q a)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro e he
        have he7 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
        have hq := (Finset.mem_filter.mp he).2
        exact h7 ((faceSize_of_sameCycle r (Quotient.exact hq).symm).trans he7)
      rw [hfl, hfr]; simp
  have h56_eq_76 : E56.card = E76.card := by
    let E65 := Finset.univ.filter (fun d : G.Dart => faceSize r d = 6 ∧ faceSize r d.symm = 5)
    let E67 := Finset.univ.filter (fun d : G.Dart => faceSize r d = 6 ∧ faceSize r d.symm = 7)
    have h1 : E56.card = E65.card := by
      apply Finset.card_bij (fun d _ => d.symm)
      · intro d hd; have ⟨h5, h6⟩ := (Finset.mem_filter.mp hd).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h6, by simpa using h5⟩
      · intro d1 _ d2 _ h; have := congrArg SimpleGraph.Dart.symm h; simpa using this
      · intro d hd; have ⟨h6, h5⟩ := (Finset.mem_filter.mp hd).2
        exact ⟨d.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h5, by simpa using h6⟩, SimpleGraph.Dart.symm_symm d⟩
    have h2' : E76.card = E67.card := by
      apply Finset.card_bij (fun d _ => d.symm)
      · intro d hd; have ⟨h7, h6⟩ := (Finset.mem_filter.mp hd).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h6, by simpa using h7⟩
      · intro d1 _ d2 _ h; have := congrArg SimpleGraph.Dart.symm h; simpa using this
      · intro d hd; have ⟨h6, h7⟩ := (Finset.mem_filter.mp hd).2
        exact ⟨d.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h7, by simpa using h6⟩, SimpleGraph.Dart.symm_symm d⟩
    rw [h1, h2']
    have hL := Finset.card_eq_sum_card_fiberwise (f := q) (s := E65) (t := (Finset.univ : Finset Q)) (fun _ _ => Finset.mem_univ _)
    have hR := Finset.card_eq_sum_card_fiberwise (f := q) (s := E67) (t := (Finset.univ : Finset Q)) (fun _ _ => Finset.mem_univ _)
    rw [hL, hR]
    apply Finset.sum_congr rfl
    intro σ _
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective σ
    by_cases h6 : faceSize r a = 6
    · have hfl : (E65.filter (fun d => q d = q a)) =
          Finset.univ.filter (fun e : G.Dart => p.SameCycle a e ∧ faceSize r e.symm = 5) := by
        ext e; simp only [E65, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨_, h5⟩, hq⟩; exact ⟨(Quotient.exact hq).symm, h5⟩
        · rintro ⟨hsc, h5⟩; exact ⟨⟨(faceSize_of_sameCycle r hsc).symm.trans h6, h5⟩, (Quotient.sound hsc).symm⟩
      have hfr : (E67.filter (fun d => q d = q a)) =
          Finset.univ.filter (fun e : G.Dart => p.SameCycle a e ∧ faceSize r e.symm = 7) := by
        ext e; simp only [E67, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨_, h7⟩, hq⟩; exact ⟨(Quotient.exact hq).symm, h7⟩
        · rintro ⟨hsc, h7⟩; exact ⟨⟨(faceSize_of_sameCycle r hsc).symm.trans h6, h7⟩, (Quotient.sound hsc).symm⟩
      rw [hfl, hfr]
      exact count_5_eq_7_on_6 r hr h2 a h6
    · have hfl : (E65.filter (fun d => q d = q a)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro e he
        have he6 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1
        have hq := (Finset.mem_filter.mp he).2
        exact h6 ((faceSize_of_sameCycle r (Quotient.exact hq).symm).trans he6)
      have hfr : (E67.filter (fun d => q d = q a)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro e he
        have he6 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1
        have hq := (Finset.mem_filter.mp he).2
        exact h6 ((faceSize_of_sameCycle r (Quotient.exact hq).symm).trans he6)
      rw [hfl, hfr]
  omega

open scoped Classical in
private theorem main_H1 {n : ℕ} (G : SimpleGraph (Fin n)) (hp : IsPCC G) (hn210 : 210 ≤ n)
    (r : Equiv.Perm G.Dart) (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v) :
    let vec (v : Fin n) := (((Finset.univ.filter fun e : G.Dart => e.fst = v).val.map (faceSize r)).sort (· ≤ ·))
    (∃ v, vec v = [3,3,4,11]) ∨ (∃ a : G.Dart, 106 ≤ faceSize r a) ∨ (∃ a : G.Dart, (faceSize r a = 40 ∨ faceSize r a = 41) ∧
      26 ≤ (Finset.univ.filter (fun e : G.Dart =>
        (faceSuccessor r).SameCycle a e ∧ vec e.fst = [3,7,faceSize r a])).card) := by
  classical
  intro vec
  by_contra h
  push Not at h
  obtain ⟨hno11, hle105, hcrowd⟩ := h
  have hmax : ∀ d : G.Dart, faceSize r d ≤ 105 := fun d => by have := hle105 d; omega
  have hfv_eq : ∀ v : Fin n, fvec r v = vec v := fun _ => rfl
  have hno11' : ∀ v : Fin n, fvec r v ≠ [3, 3, 4, 11] := fun v => by rw [hfv_eq]; exact hno11 v
  have hcrowd' : ∀ a : G.Dart, (faceSize r a = 40 ∨ faceSize r a = 41) →
      (Finset.univ.filter (fun e : G.Dart =>
        (faceSuccessor r).SameCycle a e ∧ fvec r e.fst = [3, 7, faceSize r a])).card ≤ 25 := by
    intro a ha
    have hlt := hcrowd a ha
    have hce : (Finset.univ.filter (fun e : G.Dart =>
        (faceSuccessor r).SameCycle a e ∧ fvec r e.fst = [3, 7, faceSize r a])).card =
      (Finset.univ.filter (fun e : G.Dart =>
        (faceSuccessor r).SameCycle a e ∧ vec e.fst = [3, 7, faceSize r a])).card := by
      apply Finset.card_bij (fun e _ => e)
      · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        rw [← hfv_eq]; exact he
      · intro _ _ _ _ h; exact h
      · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.1, (hfv_eq e.fst).trans he.2⟩, rfl⟩
    omega
  have heq105 := all_curv_eq_105 r hr hp.2.1 hn210 he hf hmax hk hno11' hcrowd'
  have h6 : ∀ v : Fin n, fvec r v = [3, 6, 105] ∨ fvec r v = [3, 7, 30] ∨ fvec r v = [4, 4, 105] ∨
      fvec r v = [5, 6, 7] ∨ fvec r v = [3, 3, 3, 105] ∨ fvec r v = [3, 3, 5, 7] := by
    intro v
    have hlen : (fvec r v).length = 3 ∨ (fvec r v).length = 4 ∨ (fvec r v).length = 5 := by
      rw [fvec_length]; have := hp.2.1 v; have := deg_le_five r hf hk v; omega
    have hge : ∀ x ∈ fvec r v, 3 ≤ x := fun x hx => by
      obtain ⟨d, _, rfl⟩ := (fvec_mem_iff r v x).mp hx; exact hf d
    have hle : ∀ x ∈ fvec r v, x ≤ 105 := fun x hx => by
      obtain ⟨d, _, rfl⟩ := (fvec_mem_iff r v x).mp hx; exact hmax d
    exact zero_excess_classification (fvec_sorted r v) hlen hge hle (by rw [← curvature_eq_listCurv]; exact heq105 v)
  have h2 : ∀ v : Fin n, fvec r v = [5, 6, 7] ∨ fvec r v = [3, 3, 5, 7] := by
    intro v
    rcases h6 v with h | h | h | h | h | h
    · exact False.elim (no_eq_3_6_105 r hr hp.2.1 hf hmax hk h6 v h)
    · exact False.elim (no_eq_3_7_30 r hr hp.2.1 hf hmax hk h6 v h)
    · exact False.elim (no_eq_105 hp r hr he hf hmax hk h6 v (Or.inl h))
    · left; exact h
    · exact False.elim (no_eq_105 hp r hr he hf hmax hk h6 v (Or.inr h))
    · right; exact h
  exact no_all_567_3357 r hr hp.2.1 hn210 hf hmax hk h2

end EqualityCase

end OMA.P_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R1_H1

theorem OMA.solution :
    OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R1.H1 := by
  intro n G hp hn210 r hr he hf hk
  exact OMA.P_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R1_H1.main_H1
    G hp hn210 r hr he hf hk
