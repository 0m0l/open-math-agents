import OMAReductions.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R1

/-!
# Proof of `opg-what-is-the-largest-graph-of-positive-curvature.R2.H3.R1.H2`

No planar positive-curvature graph (excluding prisms and antiprisms) with `n ≥ 210`
has a face of size `k ≥ 106`.

The proof proceeds in four algebraic steps on the dart rotation system `r`:
1. Gauss--Bonnet (`∑ v, curvature r v = 2`) and classification of every vertex on any face
   of size `m ≥ 42`: every such face is a simple cycle (`e ↦ e.fst` injective), its vertices
   all have degree 3 or 4 and curvature `≥ 1/m` (so total curvature on the face is `≥ 1`),
   and any two distinct faces of size `≥ 42` are vertex-disjoint.
2. If a second face of size `≥ 42` exists, total curvature forces `V = F ⊔ F'` with every
   vertex flat (`[4,4,·]`, `[3,3,3,·]`, or `[3,6,·]`). The `[3,6,·]` type contradicts
   disjointness of `F` and `F'`, while all-`[4,4,k]` and all-`[3,3,3,k]` yield explicit
   graph isomorphisms to the prism `cycleGraph k □ K₂` and `antiprismGraph k`, respectively.
3. No chord of `F` can lie on a `4`-face, a `(3,6)`-edge, or between two `3`-faces, proved
   by minimizing the cyclic gap along `F` via pure permutation algebra (`faceSuccessor`).
4. When every face other than `F` has size `≤ 41`, a 3-rule discharging weight across edges
   between `F` and `V \ F` (`1/200` on `(3,3)`, `1/105` on `(3,6)` and `(4,4)`) sends at most
   `curvature r w` out of every `w ∉ F` and delivers at least `1/105` to every `v ∈ F`,
   contradicting `k ≥ 106` and total remaining curvature `1`.
-/

namespace PCCLargeFace

open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open SimpleGraph Finset
open scoped BigOperators

section PermOrbit

variable {α : Type*} [Fintype α]

private lemma perm_isPeriodicPt (σ : Equiv.Perm α) (a : α) : a ∈ Function.periodicPts σ := by
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => (σ^[k]) a)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  refine ⟨j - i, Nat.sub_pos_of_lt hlt, ?_⟩
  have h1 : (σ^[i]) ((σ^[j - i]) a) = (σ^[i]) a := by
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le, heq]
  exact (σ.injective.iterate i) h1

private lemma perm_minimalPeriod_pos (σ : Equiv.Perm α) (a : α) :
    0 < Function.minimalPeriod σ a :=
  Function.minimalPeriod_pos_of_mem_periodicPts (perm_isPeriodicPt σ a)

private lemma perm_zpow_eq_iterate_mod (σ : Equiv.Perm α) (a : α) (z : ℤ) :
    (σ ^ z) a = (σ^[(z % (Function.minimalPeriod σ a : ℤ)).toNat]) a := by
  set m := Function.minimalPeriod σ a
  have hm : 0 < m := perm_minimalPeriod_pos σ a
  have hmZ : (0 : ℤ) < m := by exact_mod_cast hm
  have hper : ∀ k : ℤ, (σ ^ (k * (m : ℤ))) a = a := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih =>
      rw [add_mul, one_mul, zpow_add, Equiv.Perm.mul_apply, zpow_natCast,
        Equiv.Perm.coe_pow, Function.iterate_minimalPeriod, ih]
    | pred i ih =>
      rw [sub_mul, one_mul, zpow_sub, Equiv.Perm.mul_apply, zpow_natCast]
      have hinv : (σ ^ m)⁻¹ a = a := by
        apply σ.injective.iterate m
        change (σ ^ m) ((σ ^ m)⁻¹ a) = (σ^[m]) a
        rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        exact (Function.iterate_minimalPeriod (f := σ) (x := a)).symm
      rw [hinv, ih]
  have hdiv : z = (z % (m : ℤ)) + (z / (m : ℤ)) * (m : ℤ) := by
    have := Int.mul_ediv_add_emod z (m : ℤ)
    linarith
  have hnn : 0 ≤ z % (m : ℤ) := Int.emod_nonneg z hmZ.ne'
  conv_lhs => rw [hdiv, zpow_add, Equiv.Perm.mul_apply, hper]
  rw [← Int.toNat_of_nonneg hnn, zpow_natCast, Equiv.Perm.coe_pow]
  simp [max_eq_left hnn]

private lemma perm_sameCycle_iff_exists_lt (σ : Equiv.Perm α) (a e : α) :
    σ.SameCycle a e ↔ ∃ i < Function.minimalPeriod σ a, (σ^[i]) a = e := by
  set m := Function.minimalPeriod σ a
  have hm : 0 < m := perm_minimalPeriod_pos σ a
  have hmZ : (0 : ℤ) < m := by exact_mod_cast hm
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨(z % (m : ℤ)).toNat, ?_, (perm_zpow_eq_iterate_mod σ a z).symm⟩
    have hlt : z % (m : ℤ) < m := Int.emod_lt_of_pos z hmZ
    have hnn : 0 ≤ z % (m : ℤ) := Int.emod_nonneg z hmZ.ne'
    omega
  · rintro ⟨i, _, rfl⟩
    exact ⟨(i : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩

private lemma perm_orbit_card_eq_minimalPeriod [DecidableEq α] (σ : Equiv.Perm α) (a : α) :
    (Finset.univ.filter fun e => σ.SameCycle a e).card = Function.minimalPeriod σ a := by
  set m := Function.minimalPeriod σ a
  symm
  rw [← Finset.card_fin m]
  refine Finset.card_nbij (fun i : Fin m => (σ^[i.val]) a) ?_ ?_ ?_
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (perm_sameCycle_iff_exists_lt σ a _).mpr ⟨i.val, i.isLt, rfl⟩⟩
  · intro i _ j _ hij
    exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt hij)
  · intro e he
    obtain ⟨i, hi, rfl⟩ := (perm_sameCycle_iff_exists_lt σ a e).mp (Finset.mem_filter.mp he).2
    exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩

private lemma perm_iterate_eq_iff_mod (σ : Equiv.Perm α) (a : α) (i j : ℕ) :
    (σ^[i]) a = (σ^[j]) a ↔ i % Function.minimalPeriod σ a = j % Function.minimalPeriod σ a := by
  set m := Function.minimalPeriod σ a
  have hm : 0 < m := perm_minimalPeriod_pos σ a
  have hmod : ∀ t : ℕ, (σ^[t]) a = (σ^[t % m]) a := by
    intro t
    have h := perm_zpow_eq_iterate_mod σ a (t : ℤ)
    rw [zpow_natCast, Equiv.Perm.coe_pow] at h
    have heq : ((t : ℤ) % (m : ℤ)).toNat = t % m := by
      have : (t : ℤ) % (m : ℤ) = ((t % m : ℕ) : ℤ) := by omega
      rw [this]; rfl
    rwa [heq] at h
  rw [hmod i, hmod j]
  constructor
  · intro heq
    exact Function.iterate_injOn_Iio_minimalPeriod (Nat.mod_lt i hm) (Nat.mod_lt j hm) heq
  · intro heq; rw [heq]

private lemma perm_inv_eq_iterate (σ : Equiv.Perm α) (a : α) :
    σ⁻¹ a = (σ^[Function.minimalPeriod σ a - 1]) a := by
  set m := Function.minimalPeriod σ a
  have hm : 0 < m := perm_minimalPeriod_pos σ a
  apply σ.injective
  rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, ← Function.iterate_succ_apply' σ (m - 1) a,
    Nat.succ_eq_add_one, Nat.sub_add_cancel hm, Function.iterate_minimalPeriod]

omit [Fintype α] in
private lemma perm_sameCycle_inv (σ : Equiv.Perm α) (a : α) : σ.SameCycle a (σ⁻¹ a) :=
  ⟨-1, by rw [zpow_neg_one]⟩

omit [Fintype α] in
private lemma perm_sameCycle_inv_iterate (σ : Equiv.Perm α) (a : α) (t : ℕ) :
    σ.SameCycle a (((σ⁻¹ : Equiv.Perm α)^[t]) a) := by
  induction t with
  | zero => exact Equiv.Perm.SameCycle.rfl
  | succ t ih => rw [Function.iterate_succ_apply']; exact ih.trans (perm_sameCycle_inv σ _)

omit [Fintype α] in
private lemma perm_minimalPeriod_inv (σ : Equiv.Perm α) (a : α) :
    Function.minimalPeriod (σ⁻¹ : Equiv.Perm α) a = Function.minimalPeriod σ a := by
  have hper : ∀ (τ : Equiv.Perm α),
      Function.IsPeriodicPt (τ⁻¹ : Equiv.Perm α) (Function.minimalPeriod τ a) a := by
    intro τ
    set m := Function.minimalPeriod τ a
    apply τ.injective.iterate m
    have hcancel : ∀ k : ℕ, (τ^[k]) (((τ⁻¹ : Equiv.Perm α)^[k]) a) = a := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply', Equiv.Perm.inv_def,
          Equiv.apply_symm_apply]
        exact ih
    rw [hcancel m]
    exact (Function.iterate_minimalPeriod (f := τ) (x := a)).symm
  have h1 : Function.minimalPeriod (σ⁻¹ : Equiv.Perm α) a ∣ Function.minimalPeriod σ a :=
    Function.IsPeriodicPt.minimalPeriod_dvd (hper σ)
  have h2 : Function.minimalPeriod σ a ∣ Function.minimalPeriod (σ⁻¹ : Equiv.Perm α) a := by
    simpa using Function.IsPeriodicPt.minimalPeriod_dvd (hper σ⁻¹)
  exact Nat.dvd_antisymm h1 h2

omit [Fintype α] in
private lemma perm_iterate_pred_eq_inv (σ : Equiv.Perm α) (a : α) {k : ℕ} (hk : 1 ≤ k) :
    (σ^[k - 1]) a = σ⁻¹ ((σ^[k]) a) := by
  apply σ.injective
  rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, ← Function.iterate_succ_apply' σ (k - 1) a,
    Nat.succ_eq_add_one, Nat.sub_add_cancel hk]

private lemma add_mod_eq_imp {k i x y : ℕ} (hx : x < k) (hy : y < k)
    (h : (i + x) % k = (i + y) % k) : x = y := by
  have h1 : (i + x) % k = (i % k + x) % k := (Nat.mod_add_mod i k x).symm
  have h2 : (i + y) % k = (i % k + y) % k := (Nat.mod_add_mod i k y).symm
  rw [h1, h2] at h
  set r := i % k
  have hr : r < k := Nat.mod_lt i (by omega)
  by_cases hrx : r + x < k <;> by_cases hry : r + y < k
  · rw [Nat.mod_eq_of_lt hrx, Nat.mod_eq_of_lt hry] at h; omega
  · rw [Nat.mod_eq_of_lt hrx, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hry] at h; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega

end PermOrbit

section Basics

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

private theorem sum_face_inv (r : Equiv.Perm G.Dart) :
    ∑ d : G.Dart, (faceSize r d : ℚ)⁻¹ = Nat.card (Quot (faceSuccessor r).SameCycle) := by
  classical
  let p := faceSuccessor r
  let Q := Quotient (Equiv.Perm.SameCycle.setoid p)
  let q : G.Dart → Q := Quotient.mk _
  let _ : Finite Q := Finite.of_surjective q Quotient.mk_surjective
  let _ : Fintype Q := Fintype.ofFinite _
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
    calc ∑ d ∈ fiber a, ((fiber (q d)).card : ℚ)⁻¹
        = ∑ _d ∈ fiber a, ((fiber a).card : ℚ)⁻¹ :=
          Finset.sum_congr rfl fun d hd => by rw [(Finset.mem_filter.mp hd).2]
      _ = 1 := by
          have hpos : (0 : ℚ) < (fiber a).card := by exact_mod_cast hn.card_pos
          simp [nsmul_eq_mul, ne_of_gt hpos]
  change ∑ a : Q, (∑ d ∈ fiber a, ((fiber (q d)).card : ℚ)⁻¹) = (Nat.card Q : ℚ)
  simp [one, Nat.card_eq_fintype_card]

private theorem gauss_bonnet (r : Equiv.Perm G.Dart)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2) :
    ∑ v : Fin n, curvature r v = 2 := by
  classical
  have hand : ∑ v : Fin n, (Nat.card (G.neighborSet v) : ℚ) = 2 * (Nat.card G.edgeSet : ℚ) := by
    exact_mod_cast (by simpa only [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree,
      G.edgeFinset_card] using G.sum_degrees_eq_twice_card_edges :
      ∑ v : Fin n, Nat.card (G.neighborSet v) = 2 * Nat.card G.edgeSet)
  have euler : (n : ℚ) + Nat.card (Quot (faceSuccessor r).SameCycle) =
      Nat.card G.edgeSet + (2 : ℚ) := by exact_mod_cast he
  simp only [curvature, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Finset.sum_fiberwise, sum_face_inv, hand]
  linarith

private lemma darts_card_eq_deg (v : Fin n) :
    (Finset.univ.filter fun d : G.Dart => d.fst = v).card = Nat.card (G.neighborSet v) := by
  classical
  rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree, ← G.card_neighborFinset_eq_degree]
  refine Finset.card_nbij (fun d : G.Dart => d.snd) ?_ ?_ ?_
  · intro d hd
    have hf : d.fst = v := (Finset.mem_filter.mp hd).2
    simp only [Finset.mem_coe, G.mem_neighborFinset, ← hf]
    exact d.adj
  · intro d₁ hd₁ d₂ hd₂ heq
    have hf₁ : d₁.fst = v := (Finset.mem_filter.mp hd₁).2
    have hf₂ : d₂.fst = v := (Finset.mem_filter.mp hd₂).2
    exact SimpleGraph.Dart.ext _ _ (Prod.ext (hf₁.trans hf₂.symm) heq)
  · intro w hw
    have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    exact ⟨⟨(v, w), hadj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩

omit [DecidableRel G.Adj] in
private lemma faceSize_congr (r : Equiv.Perm G.Dart) {d e : G.Dart}
    (h : (faceSuccessor r).SameCycle d e) : faceSize r d = faceSize r e := by
  unfold faceSize
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x =>
    ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩)

omit [DecidableRel G.Adj] in
@[simp] private lemma faceSuccessor_apply (r : Equiv.Perm G.Dart) (d : G.Dart) :
    faceSuccessor r d = r d.symm := rfl

omit [DecidableRel G.Adj] in
private lemma faceSize_faceSuccessor (r : Equiv.Perm G.Dart) (d : G.Dart) :
    faceSize r (faceSuccessor r d) = faceSize r d :=
  (faceSize_congr r Equiv.Perm.SameCycle.rfl.apply_right).symm

omit [DecidableRel G.Adj] in
private lemma faceSize_rot_eq_symm (r : Equiv.Perm G.Dart) (d : G.Dart) :
    faceSize r (r d) = faceSize r d.symm := by
  have h : faceSuccessor r d.symm = r d := by change r d.symm.symm = r d; simp
  rw [← h]
  exact faceSize_faceSuccessor r d.symm

omit [DecidableRel G.Adj] in
private lemma rot_fst (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
    (r d).fst = d.fst :=
  ((hr d (r d)).mp Equiv.Perm.SameCycle.rfl.apply_right).symm

omit [DecidableRel G.Adj] in
private lemma rot_inv_fst (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
    (r⁻¹ d).fst = d.fst := by
  have h := rot_fst r hr (r⁻¹ d)
  simpa using h.symm

omit [DecidableRel G.Adj] in
private lemma faceSuccessor_fst (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
    (faceSuccessor r d).fst = d.snd := by
  change (r d.symm).fst = d.snd
  rw [rot_fst r hr d.symm]
  rfl

omit [DecidableRel G.Adj] in
private lemma faceSuccessor_inv_eq (r : Equiv.Perm G.Dart) (d : G.Dart) :
    ((faceSuccessor r)⁻¹ d) = (r⁻¹ d).symm := by
  apply (faceSuccessor r).injective
  rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  change d = r (r⁻¹ d).symm.symm
  simp

private lemma faceSize_eq_minimalPeriod (r : Equiv.Perm G.Dart) (d : G.Dart) :
    faceSize r d = Function.minimalPeriod (faceSuccessor r) d := by
  classical
  unfold faceSize
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, perm_orbit_card_eq_minimalPeriod]

private lemma rot_minimalPeriod_eq_deg (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
    Function.minimalPeriod r d = Nat.card (G.neighborSet d.fst) := by
  classical
  rw [← perm_orbit_card_eq_minimalPeriod, ← darts_card_eq_deg]
  congr 1; ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hr, eq_comm]

private lemma rot_ne_self (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hdeg : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (d : G.Dart) :
    r d ≠ d := by
  intro h
  have h1 : Function.minimalPeriod r d = 1 := Function.minimalPeriod_eq_one_iff_isFixedPt.mpr h
  have h2 := rot_minimalPeriod_eq_deg r hr d
  have h3 := hdeg d.fst
  omega

private lemma rot_sq_ne_self (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hdeg : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (d : G.Dart) :
    r (r d) ≠ d := by
  intro h
  have hper : Function.IsPeriodicPt r 2 d := h
  have hdvd : Function.minimalPeriod r d ∣ 2 := Function.IsPeriodicPt.minimalPeriod_dvd hper
  have hle : Function.minimalPeriod r d ≤ 2 := Nat.le_of_dvd (by omega) hdvd
  have h2 := rot_minimalPeriod_eq_deg r hr d
  have h3 := hdeg d.fst
  omega

private lemma rot_ne_inv (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hdeg : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (d : G.Dart) :
    r d ≠ r⁻¹ d := by
  intro h
  apply rot_sq_ne_self r hr hdeg d
  have := congrArg r h
  simpa using this

private lemma darts_at_eq_orbit (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
    (Finset.univ.filter fun e : G.Dart => e.fst = d.fst) =
      (Finset.range (Nat.card (G.neighborSet d.fst))).image (fun i => (r^[i]) d) := by
  classical
  have hm := rot_minimalPeriod_eq_deg r hr d
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
  rw [eq_comm, ← hr d e, perm_sameCycle_iff_exists_lt, hm]

private lemma curvature_eq_orbit_sum (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
    curvature r d.fst = 1 - (Nat.card (G.neighborSet d.fst) : ℚ) / 2 +
      ∑ i ∈ Finset.range (Nat.card (G.neighborSet d.fst)),
        (faceSize r ((r^[i]) d) : ℚ)⁻¹ := by
  classical
  unfold curvature
  congr 1
  rw [← Finset.sum_image (f := fun e : G.Dart => (faceSize r e : ℚ)⁻¹) (g := fun i => (r^[i]) d)]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    rw [eq_comm, ← hr d e, perm_sameCycle_iff_exists_lt, rot_minimalPeriod_eq_deg r hr d]
  · intro i hi j hj hij
    have hm := rot_minimalPeriod_eq_deg r hr d
    rw [Finset.mem_coe, Finset.mem_range, ← hm] at hi hj
    exact Function.iterate_injOn_Iio_minimalPeriod hi hj hij

private lemma deg_le_five (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (d : G.Dart) : Nat.card (G.neighborSet d.fst) ≤ 5 := by
  set deg := Nat.card (G.neighborSet d.fst)
  have hcurv := hk d.fst
  rw [curvature_eq_orbit_sum r hr d] at hcurv
  have hsum : ∑ i ∈ Finset.range deg, (faceSize r ((r^[i]) d) : ℚ)⁻¹ ≤ (deg : ℚ) / 3 := by
    calc ∑ i ∈ Finset.range deg, (faceSize r ((r^[i]) d) : ℚ)⁻¹
        ≤ ∑ _i ∈ Finset.range deg, (3 : ℚ)⁻¹ := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h3 : (3 : ℚ) ≤ faceSize r ((r^[i]) d) := by exact_mod_cast hf _
          exact inv_anti₀ (by norm_num) h3
      _ = (deg : ℚ) / 3 := by simp [div_eq_mul_inv]
  have hdegQ : (deg : ℚ) < 6 := by linarith
  exact_mod_cast (show (deg : ℚ) < 6 from hdegQ) |> fun h => Nat.lt_succ_iff.mp (by exact_mod_cast h)

end Basics

section LargeFaceClass

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- On any face of size `m ≥ 42`, every incident vertex has degree 3 or 4, all other
incident faces have size `≤ 6`, and `curvature r d.fst ≥ 1 / m`. -/
private lemma large_face_vert_class (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hdeg : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (d : G.Dart) (hm : 42 ≤ faceSize r d) :
    (∀ e : G.Dart, e.fst = d.fst → e ≠ d → faceSize r e ≤ 6) ∧
    (1 / (faceSize r d : ℚ) ≤ curvature r d.fst) ∧
    (1 / (faceSize r d : ℚ) + 1 / 30 ≤ curvature r d.fst ∨
      (Nat.card (G.neighborSet d.fst) = 3 ∧
        ((faceSize r (r d) = 3 ∧ faceSize r (r (r d)) = 6) ∨
         (faceSize r (r d) = 6 ∧ faceSize r (r (r d)) = 3) ∨
         (faceSize r (r d) = 4 ∧ faceSize r (r (r d)) = 4))) ∨
      (Nat.card (G.neighborSet d.fst) = 4 ∧
        faceSize r (r d) = 3 ∧ faceSize r (r (r d)) = 3 ∧ faceSize r (r (r (r d))) = 3)) := by
  set deg := Nat.card (G.neighborSet d.fst) with hdeg_def
  set m := faceSize r d with hm_def
  have hmQ : (42 : ℚ) ≤ m := by exact_mod_cast hm
  have hm_inv : (m : ℚ)⁻¹ ≤ 1 / 42 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hmQ
  have hdeg_ge : 3 ≤ deg := hdeg d.fst
  have hdeg_le : deg ≤ 5 := deg_le_five r hr hf hk d
  have hcurv_eq := curvature_eq_orbit_sum r hr d
  rw [← hdeg_def] at hcurv_eq
  have hcurv_pos := hk d.fst
  -- First rule out deg = 5
  have hdeg_ne5 : deg ≠ 5 := by
    intro h5
    rw [h5] at hcurv_eq
    have hsum : ∑ i ∈ Finset.range 5, (faceSize r ((r^[i]) d) : ℚ)⁻¹ ≤ (m : ℚ)⁻¹ + 4 / 3 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        Function.iterate_zero, id_eq, Function.iterate_one]
      have h1 : (faceSize r (r d) : ℚ)⁻¹ ≤ 1 / 3 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
      have h2 : (faceSize r ((r^[2]) d) : ℚ)⁻¹ ≤ 1 / 3 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
      have h3 : (faceSize r ((r^[3]) d) : ℚ)⁻¹ ≤ 1 / 3 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
      have h4 : (faceSize r ((r^[4]) d) : ℚ)⁻¹ ≤ 1 / 3 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
      linarith
    linarith
  have hdeg_cases : deg = 3 ∨ deg = 4 := by omega
  rcases hdeg_cases with h3 | h4
  · -- Degree 3
    set f1 := faceSize r (r d) with hf1_def
    set f2 := faceSize r (r (r d)) with hf2_def
    have hc : curvature r d.fst = -1 / 2 + (m : ℚ)⁻¹ + (f1 : ℚ)⁻¹ + (f2 : ℚ)⁻¹ := by
      rw [hcurv_eq, h3]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        Function.iterate_zero, id_eq, Function.iterate_succ_apply',
        ← hm_def, ← hf2_def]
      ring
    have hf1 : 3 ≤ f1 := hf _
    have hf2 : 3 ≤ f2 := hf _
    have h12 : (1 : ℚ) / 2 - 1 / 42 < (f1 : ℚ)⁻¹ + (f2 : ℚ)⁻¹ := by linarith
    have hf1_le6 : f1 ≤ 6 := by
      by_contra! h7
      have h7q : (7 : ℚ) ≤ f1 := by exact_mod_cast h7
      have hf1i : (f1 : ℚ)⁻¹ ≤ 1 / 7 := by rw [one_div]; exact inv_anti₀ (by norm_num) h7q
      have hf2i : (f2 : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf2)
      linarith
    have hf2_le6 : f2 ≤ 6 := by
      by_contra! h7
      have h7q : (7 : ℚ) ≤ f2 := by exact_mod_cast h7
      have hf2i : (f2 : ℚ)⁻¹ ≤ 1 / 7 := by rw [one_div]; exact inv_anti₀ (by norm_num) h7q
      have hf1i : (f1 : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf1)
      linarith
    have hother : ∀ e : G.Dart, e.fst = d.fst → e ≠ d → faceSize r e ≤ 6 := by
      intro e he hne
      have hmem : e ∈ Finset.univ.filter (fun x : G.Dart => x.fst = d.fst) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
      rw [darts_at_eq_orbit r hr d, ← hdeg_def, h3] at hmem
      simp only [Finset.mem_image, Finset.mem_range] at hmem
      obtain ⟨i, hi, rfl⟩ := hmem
      interval_cases i
      · exact absurd rfl hne
      · simpa using hf1_le6
      · simpa [Function.iterate_succ_apply'] using hf2_le6
    -- Exhaustively check f1, f2 in {3, 4, 5, 6}
    have hcases : (1 / 2 + 1 / 30 ≤ (f1 : ℚ)⁻¹ + (f2 : ℚ)⁻¹) ∨
        ((f1 = 3 ∧ f2 = 6) ∨ (f1 = 6 ∧ f2 = 3) ∨ (f1 = 4 ∧ f2 = 4)) := by
      interval_cases f1 <;> interval_cases f2 <;> (try norm_num at h12) <;> norm_num
    refine ⟨hother, ?_, ?_⟩
    · rcases hcases with hbig | (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [one_div]; linarith
      · rw [one_div, hc, h1, h2]; linarith
      · rw [one_div, hc, h1, h2]; linarith
      · rw [one_div, hc, h1, h2]; linarith
    · rcases hcases with hbig | hflat
      · left; rw [one_div]; linarith
      · right; left; exact ⟨h3, hflat⟩
  · -- Degree 4
    set f1 := faceSize r (r d) with hf1_def
    set f2 := faceSize r (r (r d)) with hf2_def
    set f3 := faceSize r (r (r (r d))) with hf3_def
    have hc : curvature r d.fst = -1 + (m : ℚ)⁻¹ + (f1 : ℚ)⁻¹ + (f2 : ℚ)⁻¹ + (f3 : ℚ)⁻¹ := by
      rw [hcurv_eq, h4]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        Function.iterate_zero, id_eq, Function.iterate_succ_apply',
        ← hm_def, ← hf2_def, ← hf3_def]
      ring
    have hf1 : 3 ≤ f1 := hf _
    have hf2 : 3 ≤ f2 := hf _
    have hf3 : 3 ≤ f3 := hf _
    have hf1i : (f1 : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf1)
    have hf2i : (f2 : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf2)
    have hf3i : (f3 : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf3)
    have h1_eq3 : f1 = 3 := by
      by_contra hne
      have hge4 : (4 : ℚ) ≤ f1 := by exact_mod_cast (show 4 ≤ f1 by omega)
      have : (f1 : ℚ)⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) hge4
      linarith
    have h2_eq3 : f2 = 3 := by
      by_contra hne
      have hge4 : (4 : ℚ) ≤ f2 := by exact_mod_cast (show 4 ≤ f2 by omega)
      have : (f2 : ℚ)⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) hge4
      linarith
    have h3_eq3 : f3 = 3 := by
      by_contra hne
      have hge4 : (4 : ℚ) ≤ f3 := by exact_mod_cast (show 4 ≤ f3 by omega)
      have : (f3 : ℚ)⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) hge4
      linarith
    have hother : ∀ e : G.Dart, e.fst = d.fst → e ≠ d → faceSize r e ≤ 6 := by
      intro e he hne
      have hmem : e ∈ Finset.univ.filter (fun x : G.Dart => x.fst = d.fst) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
      rw [darts_at_eq_orbit r hr d, ← hdeg_def, h4] at hmem
      simp only [Finset.mem_image, Finset.mem_range] at hmem
      obtain ⟨i, hi, rfl⟩ := hmem
      interval_cases i
      · exact absurd rfl hne
      · show f1 ≤ 6; omega
      · show f2 ≤ 6; omega
      · show f3 ≤ 6; omega
    refine ⟨hother, ?_, Or.inr (Or.inr ⟨h4, h1_eq3, h2_eq3, h3_eq3⟩)⟩
    rw [one_div, hc, h1_eq3, h2_eq3, h3_eq3]; linarith

private lemma large_face_fst_inj (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hdeg : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    {a d₁ d₂ : G.Dart} (hm : 42 ≤ faceSize r a)
    (h1 : (faceSuccessor r).SameCycle a d₁) (h2 : (faceSuccessor r).SameCycle a d₂)
    (heq : d₁.fst = d₂.fst) : d₁ = d₂ := by
  by_contra hne
  have hm1 : 42 ≤ faceSize r d₁ := by rwa [← faceSize_congr r h1]
  have hm2 : 42 ≤ faceSize r d₂ := by rwa [← faceSize_congr r h2]
  have hle6 := (large_face_vert_class r hr hdeg hf hk d₁ hm1).1 d₂ heq.symm (Ne.symm hne)
  omega

private lemma large_faces_disjoint (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hdeg : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    {a b : G.Dart} (ha : 42 ≤ faceSize r a) (hb : 42 ≤ faceSize r b)
    (hnd : ¬ (faceSuccessor r).SameCycle a b) :
    Disjoint ((Finset.univ.filter fun d : G.Dart => (faceSuccessor r).SameCycle a d).image (fun d : G.Dart => d.fst))
             ((Finset.univ.filter fun d : G.Dart => (faceSuccessor r).SameCycle b d).image (fun d : G.Dart => d.fst)) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  obtain ⟨d₁, hd₁, rfl⟩ := Finset.mem_image.mp hv1
  obtain ⟨d₂, hd₂, heq⟩ := Finset.mem_image.mp hv2
  have h1 := (Finset.mem_filter.mp hd₁).2
  have h2 := (Finset.mem_filter.mp hd₂).2
  have hne : d₂ ≠ d₁ := fun h => hnd (h1.trans (h ▸ h2.symm))
  have hm1 : 42 ≤ faceSize r d₁ := by rwa [← faceSize_congr r h1]
  have hm2 : 42 ≤ faceSize r d₂ := by rwa [← faceSize_congr r h2]
  have hle6 := (large_face_vert_class r hr hdeg hf hk d₁ hm1).1 d₂ heq hne
  omega

private lemma large_face_curv_ge_one (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hdeg : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    {a : G.Dart} (ha : 42 ≤ faceSize r a) :
    (1 : ℚ) ≤ ∑ v ∈ (Finset.univ.filter fun d : G.Dart => (faceSuccessor r).SameCycle a d).image (fun d : G.Dart => d.fst),
      curvature r v := by
  classical
  set S := Finset.univ.filter fun d : G.Dart => (faceSuccessor r).SameCycle a d
  have hcard : S.card = faceSize r a := by
    rw [faceSize_eq_minimalPeriod, ← perm_orbit_card_eq_minimalPeriod]
  rw [Finset.sum_image]
  · calc (1 : ℚ) = (S.card : ℚ) * (1 / (faceSize r a : ℚ)) := by
          rw [hcard]
          have hpos : (0 : ℚ) < faceSize r a := by exact_mod_cast (by omega : 0 < faceSize r a)
          exact (mul_one_div_cancel hpos.ne').symm
      _ = ∑ _d ∈ S, (1 / (faceSize r a : ℚ)) := by simp [nsmul_eq_mul]
      _ ≤ ∑ d ∈ S, curvature r d.fst := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hsc := (Finset.mem_filter.mp hd).2
          have hfs := faceSize_congr r hsc
          rw [hfs]
          exact (large_face_vert_class r hr hdeg hf hk d (hfs ▸ ha)).2.1
  · intro d₁ hd₁ d₂ hd₂ heq
    exact large_face_fst_inj r hr hdeg hf hk ha
      (Finset.mem_filter.mp hd₁).2 (Finset.mem_filter.mp hd₂).2 heq

end LargeFaceClass

section ChordFree

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- A `(3, 6)`-edge leaving a `[3, 6, k]` vertex on `F` (`k ≥ 42`) cannot end on `F`. -/
private lemma no_36_chord (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hdeg : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    {a d : G.Dart} (ha : 42 ≤ faceSize r a)
    (hd : (faceSuccessor r).SameCycle a d)
    (hd3 : Nat.card (G.neighborSet d.fst) = 3)
    (h36 : (faceSize r (r d) = 3 ∧ faceSize r (r (r d)) = 6) ∨
           (faceSize r (r d) = 6 ∧ faceSize r (r (r d)) = 3)) :
    (r d).snd ∉ (Finset.univ.filter fun e : G.Dart => (faceSuccessor r).SameCycle a e).image (fun d : G.Dart => d.fst) := by
  classical
  set p := faceSuccessor r
  intro hmem
  obtain ⟨dw, hdw_f, hdw_fst⟩ := Finset.mem_image.mp hmem
  have hdw : p.SameCycle a dw := (Finset.mem_filter.mp hdw_f).2
  set e := r d
  -- Both sides of e have sizes {3, 6}
  have he_sides : (faceSize r e = 3 ∧ faceSize r e.symm = 6) ∨ (faceSize r e = 6 ∧ faceSize r e.symm = 3) := by
    have hsym : faceSize r e.symm = faceSize r (r (r d)) := (faceSize_rot_eq_symm r e).symm
    rw [hsym]; exact h36
  -- e.symm leaves dw.fst, and e.symm ≠ dw (since faceSize r dw ≥ 42 > 6)
  have hes_fst : e.symm.fst = dw.fst := hdw_fst.symm
  have hdw_size : 42 ≤ faceSize r dw := by rwa [← faceSize_congr r hdw]
  have hes_ne_dw : e.symm ≠ dw := by
    intro h; rw [h] at he_sides; omega
  -- dw.fst has a 6-face (either e.symm or r e.symm = p e)
  have hdw_has6 : faceSize r e.symm = 6 ∨ faceSize r (r e.symm) = 6 := by
    have hr_es : faceSize r (r e.symm) = faceSize r e := by
      have := faceSize_rot_eq_symm r e.symm; simpa using this
    rw [hr_es]; rcases he_sides with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> tauto
  have hdw_class := large_face_vert_class r hr hdeg hf hk dw hdw_size
  have hdw_deg3 : Nat.card (G.neighborSet dw.fst) = 3 := by
    rcases hdw_class.2.2 with hbig | ⟨h3, _⟩ | ⟨h4, h1, h2, h3⟩
    · -- Wait: could dw be excess [3, 6, k]? No, [3, 6, k] has excess 0; check deg(dw) != 4!
      -- If deg(dw) = 4, large_face_vert_class says all other faces are 3, contradicting hdw_has6!
      have hne4 : Nat.card (G.neighborSet dw.fst) ≠ 4 := by
        intro h4
        have hm := rot_minimalPeriod_eq_deg r hr dw
        have h333 : ∀ x : G.Dart, x.fst = dw.fst → x ≠ dw → faceSize r x = 3 := by
          -- actually hcurv > 0 with deg 4 forces all 3 other faces = 3!
          intro x hx hne
          have hcurv := hk dw.fst
          rw [curvature_eq_orbit_sum r hr dw, h4] at hcurv
          have hmemx : x ∈ Finset.univ.filter (fun y : G.Dart => y.fst = dw.fst) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
          rw [darts_at_eq_orbit r hr dw, h4] at hmemx
          simp only [Finset.mem_image, Finset.mem_range] at hmemx
          obtain ⟨i, hi, rfl⟩ := hmemx
          have hf1 : (faceSize r (r dw) : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
          have hf2 : (faceSize r ((r^[2]) dw) : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
          have hf3 : (faceSize r ((r^[3]) dw) : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
          have hmi : (faceSize r dw : ℚ)⁻¹ ≤ 1 / 42 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hdw_size)
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
            Function.iterate_zero, id_eq, Function.iterate_one] at hcurv
          interval_cases i
          · exact absurd rfl hne
          · by_contra hne3
            simp only [Function.iterate_one] at hne3
            have : (faceSize r (r dw) : ℚ)⁻¹ ≤ 1 / 4 := by
              rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ faceSize r (r dw) by have := hf (r dw); omega))
            linarith
          · by_contra hne3
            have : (faceSize r ((r^[2]) dw) : ℚ)⁻¹ ≤ 1 / 4 := by
              rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ faceSize r ((r^[2]) dw) by have := hf ((r^[2]) dw); omega))
            linarith
          · by_contra hne3
            have : (faceSize r ((r^[3]) dw) : ℚ)⁻¹ ≤ 1 / 4 := by
              rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ faceSize r ((r^[3]) dw) by have := hf ((r^[3]) dw); omega))
            linarith
        rcases hdw_has6 with h6 | h6
        · have := h333 e.symm hes_fst hes_ne_dw; omega
        · have hne_r : r e.symm ≠ dw := by
            intro heq; rw [heq] at h6; omega
          have := h333 (r e.symm) ((rot_fst r hr e.symm).trans hes_fst) hne_r; omega
      have hge := hdeg dw.fst
      have hle := deg_le_five r hr hf hk dw
      have hne5 : Nat.card (G.neighborSet dw.fst) ≠ 5 := by
        intro h5
        have hcurv := hk dw.fst
        rw [curvature_eq_orbit_sum r hr dw, h5] at hcurv
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          Function.iterate_zero, id_eq, Function.iterate_one] at hcurv
        have hmi : (faceSize r dw : ℚ)⁻¹ ≤ 1 / 42 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hdw_size)
        have h1 : (faceSize r (r dw) : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
        have h2 : (faceSize r ((r^[2]) dw) : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
        have h3 : (faceSize r ((r^[3]) dw) : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
        have h4 : (faceSize r ((r^[4]) dw) : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
        linarith
      omega
    · exact h3
    · exfalso
      -- deg 4 has all non-dw darts of faceSize 3
      have hne_r : r e.symm ≠ dw := by
        intro heq; rcases hdw_has6 with h6 | h6
        · have hmem : e.symm ∈ Finset.univ.filter (fun x : G.Dart => x.fst = dw.fst) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hes_fst⟩
          rw [darts_at_eq_orbit r hr dw, h4] at hmem
          simp only [Finset.mem_image, Finset.mem_range] at hmem
          obtain ⟨i, hi, hi_eq⟩ := hmem
          interval_cases i
          · exact hes_ne_dw hi_eq.symm
          · simp only [Function.iterate_one] at hi_eq; rw [hi_eq] at h1; omega
          · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hi_eq; rw [hi_eq] at h2; omega
          · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hi_eq; rw [hi_eq] at h3; omega
        · rw [heq] at h6; omega
      rcases hdw_has6 with h6 | h6
      · have hmem : e.symm ∈ Finset.univ.filter (fun x : G.Dart => x.fst = dw.fst) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hes_fst⟩
        rw [darts_at_eq_orbit r hr dw, h4] at hmem
        simp only [Finset.mem_image, Finset.mem_range] at hmem
        obtain ⟨i, hi, hi_eq⟩ := hmem
        interval_cases i
        · exact hes_ne_dw hi_eq.symm
        · simp only [Function.iterate_one] at hi_eq; rw [hi_eq] at h1; omega
        · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hi_eq; rw [hi_eq] at h2; omega
        · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hi_eq; rw [hi_eq] at h3; omega
      · have hmem : r e.symm ∈ Finset.univ.filter (fun x : G.Dart => x.fst = dw.fst) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (rot_fst r hr e.symm).trans hes_fst⟩
        rw [darts_at_eq_orbit r hr dw, h4] at hmem
        simp only [Finset.mem_image, Finset.mem_range] at hmem
        obtain ⟨i, hi, hi_eq⟩ := hmem
        interval_cases i
        · exact hne_r hi_eq.symm
        · simp only [Function.iterate_one] at hi_eq; rw [hi_eq] at h1; omega
        · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hi_eq; rw [hi_eq] at h2; omega
        · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hi_eq; rw [hi_eq] at h3; omega
  -- Now both d.fst and dw.fst have degree 3, and e.symm is neither dw nor r⁻¹ dw!
  -- Wait: e.symm could NOT be r⁻¹ dw because r⁻¹ dw = (p⁻¹ dw).symm, whose symm is p⁻¹ dw ∈ F (faceSize ≥ 42)!
  have hes_ne_inv : e.symm ≠ r⁻¹ dw := by
    intro h
    have h1 : e = (r⁻¹ dw).symm := by rw [← h, SimpleGraph.Dart.symm_symm]
    have h2 : e = p⁻¹ dw := by rw [h1, faceSuccessor_inv_eq]
    have hsc : p.SameCycle a e := hdw.trans (by rw [h2]; exact (perm_sameCycle_inv p _))
    have hge : 42 ≤ faceSize r e := by rwa [← faceSize_congr r hsc]
    omega
  have hes_eq : e.symm = r dw := by
    have hmem : e.symm ∈ Finset.univ.filter (fun x : G.Dart => x.fst = dw.fst) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hes_fst⟩
    rw [darts_at_eq_orbit r hr dw, hdw_deg3] at hmem
    simp only [Finset.mem_image, Finset.mem_range] at hmem
    obtain ⟨i, hi, hi_eq⟩ := hmem
    interval_cases i
    · exact absurd hi_eq.symm hes_ne_dw
    · simpa using hi_eq.symm
    · exfalso; apply hes_ne_inv
      have hinv := perm_inv_eq_iterate r dw
      rw [rot_minimalPeriod_eq_deg r hr dw, hdw_deg3] at hinv
      simpa [hinv] using hi_eq.symm
  -- Now look at the 3-face on whichever side of e has size 3!
  rcases he_sides with ⟨he3, _⟩ | ⟨_, hes3⟩
  · -- faceSize r e = 3: the 3-face is (d.symm, e, p e) where p e = r e.symm = r (r dw) = r⁻¹ dw = (p⁻¹ dw).symm!
    have hpe : p e = (p⁻¹ dw).symm := by
      change r e.symm = (p⁻¹ dw).symm
      rw [hes_eq, faceSuccessor_inv_eq]
      have hinv := perm_inv_eq_iterate r dw
      rw [rot_minimalPeriod_eq_deg r hr dw, hdw_deg3] at hinv
      simpa [Function.iterate_succ_apply'] using hinv.symm
    have hp3 : (p^[3]) e = e := by
      have hm := faceSize_eq_minimalPeriod r e
      rw [he3] at hm; rw [hm]; exact Function.iterate_minimalPeriod
    have hpp : p (p e) = d.symm := by
      have hpd : p d.symm = e := by simp [p, e]
      apply p.injective
      rw [hpd]; exact hp3
    rw [hpe] at hpp
    -- p ((p⁻¹ dw).symm) = r (p⁻¹ dw), so r (p⁻¹ dw) = d.symm
    have hr_prev : r (p⁻¹ dw) = d.symm := by simpa [p] using hpp
    -- Also (p⁻¹ dw).fst = (r (p⁻¹ dw)).fst = d.symm.fst = d.snd = (p d).fst!
    have hfst_eq : (p⁻¹ dw).fst = (p d).fst := by
      rw [← rot_fst r hr (p⁻¹ dw), hr_prev, faceSuccessor_fst r hr d]; rfl
    have hsame_dart : p⁻¹ dw = p d := large_face_fst_inj r hr hdeg hf hk ha
      (hdw.trans (perm_sameCycle_inv p _))
      (hd.trans (Equiv.Perm.SameCycle.rfl.apply_right)) hfst_eq
    -- Then r (p d) = d.symm = r⁻¹ (p d), contradicting deg ≥ 3!
    have hr_inv : r⁻¹ (p d) = d.symm := by
      change r⁻¹ (r d.symm) = d.symm; simp
    rw [hsame_dart, ← hr_inv] at hr_prev
    exact rot_ne_inv r hr hdeg (p d) hr_prev
  · -- faceSize r e.symm = 3: symmetric!
    have hpes : p e.symm = (p⁻¹ d).symm := by
      change r e.symm.symm = (p⁻¹ d).symm
      rw [SimpleGraph.Dart.symm_symm, faceSuccessor_inv_eq]
      have hinv := perm_inv_eq_iterate r d
      rw [rot_minimalPeriod_eq_deg r hr d, hd3] at hinv
      simpa [e, Function.iterate_succ_apply'] using hinv.symm
    have hp3 : (p^[3]) e.symm = e.symm := by
      have hm := faceSize_eq_minimalPeriod r e.symm
      rw [hes3] at hm; rw [hm]; exact Function.iterate_minimalPeriod
    have hpp : p (p e.symm) = dw.symm := by
      have hpd : p dw.symm = e.symm := by simp [p, hes_eq]
      apply p.injective
      rw [hpd]; exact hp3
    rw [hpes] at hpp
    have hr_prev : r (p⁻¹ d) = dw.symm := by simpa [p] using hpp
    have hfst_eq : (p⁻¹ d).fst = (p dw).fst := by
      rw [← rot_fst r hr (p⁻¹ d), hr_prev, faceSuccessor_fst r hr dw]; rfl
    have hsame_dart : p⁻¹ d = p dw := large_face_fst_inj r hr hdeg hf hk ha
      (hd.trans (perm_sameCycle_inv p _))
      (hdw.trans (Equiv.Perm.SameCycle.rfl.apply_right)) hfst_eq
    have hr_inv : r⁻¹ (p dw) = dw.symm := by
      change r⁻¹ (r dw.symm) = dw.symm; simp
    rw [hsame_dart, ← hr_inv] at hr_prev
    exact rot_ne_inv r hr hdeg (p dw) hr_prev

/-- No chord of `F` (`k ≥ 42`) can lie on a `4`-face. -/
private lemma no_4face_chord (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hdeg : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    {a : G.Dart} (ha : 42 ≤ faceSize r a) :
    ∀ d : G.Dart, (faceSuccessor r).SameCycle a d →
      Nat.card (G.neighborSet d.fst) = 3 → faceSize r (r d) = 4 →
      (r d).snd ∉ (Finset.univ.filter fun e : G.Dart => (faceSuccessor r).SameCycle a e).image (fun d : G.Dart => d.fst) := by
  classical
  set p := faceSuccessor r
  set k := faceSize r a
  have hk_mp : Function.minimalPeriod p a = k := (faceSize_eq_minimalPeriod r a).symm
  -- Helper: if e is a chord of F with faceSize r e = 4, then both endpoints have deg 3
  -- and the opposite edge of the 4-face reduces the cyclic gap by 2!
  have hstep : ∀ (g : ℕ), 0 < g → g < k →
      (∃ i : ℕ, i < k ∧
        let d := (p^[i]) a
        let dw := (p^[(i + g) % k]) a
        Nat.card (G.neighborSet d.fst) = 3 ∧ faceSize r (r d) = 4 ∧ (r d).snd = dw.fst) →
      False := by
    intro g
    induction g using Nat.strong_induction_on with
    | h g ih =>
      intro hg0 hgk ⟨i, hik, hd3, hf4, hsnd⟩
      set d := (p^[i]) a
      set dw := (p^[(i + g) % k]) a
      set e := r d
      have hd_sc : p.SameCycle a d := (perm_sameCycle_iff_exists_lt p a d).mpr ⟨i, hk_mp.symm ▸ hik, rfl⟩
      have hdw_sc : p.SameCycle a dw := (perm_sameCycle_iff_exists_lt p a dw).mpr
        ⟨(i + g) % k, hk_mp.symm ▸ Nat.mod_lt _ (by omega), rfl⟩
      have hdw_size : 42 ≤ faceSize r dw := by rwa [← faceSize_congr r hdw_sc]
      -- Check that dw.fst has degree 3 (because r e.symm = p e has faceSize = 4, and deg 4 on F only has 3-faces!)
      have hes_fst : e.symm.fst = dw.fst := hsnd
      have hr_es_size : faceSize r (r e.symm) = 4 := by
        have := faceSize_rot_eq_symm r e.symm; simpa [e, hf4] using this
      have hdw_deg3 : Nat.card (G.neighborSet dw.fst) = 3 := by
        have hne4 : Nat.card (G.neighborSet dw.fst) ≠ 4 := by
          intro h4
          rcases (large_face_vert_class r hr hdeg hf hk dw hdw_size).2.2 with hbig | ⟨h3, _⟩ | ⟨_, h1, h2, h3⟩
          · have hcurv := hk dw.fst
            rw [curvature_eq_orbit_sum r hr dw, h4] at hcurv
            have hmem : r e.symm ∈ Finset.univ.filter (fun x : G.Dart => x.fst = dw.fst) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (rot_fst r hr e.symm).trans hes_fst⟩
            rw [darts_at_eq_orbit r hr dw, h4] at hmem
            simp only [Finset.mem_image, Finset.mem_range] at hmem
            obtain ⟨t, ht, ht_eq⟩ := hmem
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
              Function.iterate_zero, id_eq, Function.iterate_one] at hcurv
            have hmi : (faceSize r dw : ℚ)⁻¹ ≤ 1 / 42 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hdw_size)
            have h1' : (faceSize r (r dw) : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
            have h2' : (faceSize r ((r^[2]) dw) : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
            have h3' : (faceSize r ((r^[3]) dw) : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
            interval_cases t
            · simp only [Function.iterate_zero, id_eq] at ht_eq; rw [← ht_eq] at hr_es_size; omega
            · rw [show (r^[1]) dw = r dw from rfl] at ht_eq; rw [ht_eq, hr_es_size] at hcurv; linarith
            · rw [ht_eq, hr_es_size] at hcurv; linarith
            · rw [ht_eq, hr_es_size] at hcurv; linarith
          · omega
          · have hmem : r e.symm ∈ Finset.univ.filter (fun x : G.Dart => x.fst = dw.fst) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (rot_fst r hr e.symm).trans hes_fst⟩
            rw [darts_at_eq_orbit r hr dw, h4] at hmem
            simp only [Finset.mem_image, Finset.mem_range] at hmem
            obtain ⟨t, ht, ht_eq⟩ := hmem
            interval_cases t
            · simp only [Function.iterate_zero, id_eq] at ht_eq; rw [← ht_eq] at hr_es_size; omega
            · simp only [Function.iterate_one] at ht_eq; rw [ht_eq] at h1; omega
            · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at ht_eq; rw [ht_eq] at h2; omega
            · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at ht_eq; rw [ht_eq] at h3; omega
        have hge := hdeg dw.fst
        have hle := deg_le_five r hr hf hk dw
        have hne5 : Nat.card (G.neighborSet dw.fst) ≠ 5 := by
          intro h5
          have hcurv := hk dw.fst
          rw [curvature_eq_orbit_sum r hr dw, h5] at hcurv
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
            Function.iterate_zero, id_eq, Function.iterate_one] at hcurv
          have hmi : (faceSize r dw : ℚ)⁻¹ ≤ 1 / 42 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hdw_size)
          have h1' : (faceSize r (r dw) : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
          have h2' : (faceSize r ((r^[2]) dw) : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
          have h3' : (faceSize r ((r^[3]) dw) : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
          have h4' : (faceSize r ((r^[4]) dw) : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
          linarith
        omega
      -- e.symm is neither dw nor r⁻¹ dw!
      have hes_ne_dw : e.symm ≠ dw := by
        intro h
        have hfst : d.fst = (p dw).fst := by
          rw [faceSuccessor_fst r hr dw, ← h]; exact (rot_fst r hr d).symm
        have hd_eq : d = p dw := large_face_fst_inj r hr hdeg hf hk ha hd_sc
          (hdw_sc.trans (Equiv.Perm.SameCycle.rfl.apply_right)) hfst
        have hinv : r⁻¹ (p dw) = dw.symm := by change r⁻¹ (r dw.symm) = dw.symm; simp
        have heq : r d = r⁻¹ d := by
          calc r d = e := rfl
            _ = e.symm.symm := e.symm_symm.symm
            _ = dw.symm := by rw [h]
            _ = r⁻¹ (p dw) := hinv.symm
            _ = r⁻¹ d := by rw [← hd_eq]
        exact rot_ne_inv r hr hdeg d heq
      have hes_ne_inv : e.symm ≠ r⁻¹ dw := by
        intro h
        have h1 : e = p⁻¹ dw := by
          rw [faceSuccessor_inv_eq, ← h, SimpleGraph.Dart.symm_symm]
        have hsc : p.SameCycle a e := hdw_sc.trans (by rw [h1]; exact perm_sameCycle_inv p _)
        have : 42 ≤ faceSize r e := by rwa [← faceSize_congr r hsc]
        omega
      have hes_eq : e.symm = r dw := by
        have hmem : e.symm ∈ Finset.univ.filter (fun x : G.Dart => x.fst = dw.fst) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hes_fst⟩
        rw [darts_at_eq_orbit r hr dw, hdw_deg3] at hmem
        simp only [Finset.mem_image, Finset.mem_range] at hmem
        obtain ⟨t, ht, ht_eq⟩ := hmem
        interval_cases t
        · exact absurd ht_eq.symm hes_ne_dw
        · simpa using ht_eq.symm
        · exfalso; apply hes_ne_inv
          have hinv := perm_inv_eq_iterate r dw
          rw [rot_minimalPeriod_eq_deg r hr dw, hdw_deg3] at hinv
          simpa [hinv] using ht_eq.symm
      -- Trace the 4-face: d.symm -> e -> p e = (p⁻¹ dw).symm -> r (p⁻¹ dw) -> d.symm!
      have hpe : p e = (p⁻¹ dw).symm := by
        change r e.symm = (p⁻¹ dw).symm
        rw [hes_eq, faceSuccessor_inv_eq]
        have hinv := perm_inv_eq_iterate r dw
        rw [rot_minimalPeriod_eq_deg r hr dw, hdw_deg3] at hinv
        simpa [Function.iterate_succ_apply'] using hinv.symm
      have hp4 : (p^[4]) e = e := by
        have hm := faceSize_eq_minimalPeriod r e
        rw [hf4] at hm; rw [hm]; exact Function.iterate_minimalPeriod
      have hppp : p (p (p e)) = d.symm := by
        have hpd : p d.symm = e := by simp [p, e]
        apply p.injective; rw [hpd]; exact hp4
      set d_prev := p⁻¹ dw
      set e' := r d_prev
      have hpp_eq : p (p e) = e' := by
        rw [hpe]; simp [p, e', d_prev]
      -- e' goes from d_prev.fst to (p d).fst!
      have he'_fst : e'.fst = d_prev.fst := rot_fst r hr d_prev
      have he'_snd : e'.snd = (p d).fst := by
        rw [← faceSuccessor_fst r hr e', ← hpp_eq, hppp, faceSuccessor_fst r hr d]; rfl
      have he'_size : faceSize r e' = 4 := by
        rw [← hpp_eq, faceSize_faceSuccessor, faceSize_faceSuccessor, hf4]
      -- Identify d_prev = p^[(i + g - 1) % k] a and p d = p^[(i + 1) % k] a!
      have hd_prev_eq : d_prev = (p^[(i + g - 1) % k]) a := by
        apply p.injective
        rw [show p d_prev = dw from p.apply_symm_apply dw]
        rw [← Function.iterate_succ_apply' p]
        change (p^[(i + g) % k]) a = (p^[((i + g - 1) % k) + 1]) a
        rw [perm_iterate_eq_iff_mod, hk_mp]
        have hmod : ((i + g - 1) % k + 1) % k = (i + g - 1 + 1) % k := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hmod, show i + g - 1 + 1 = i + g by omega]
        exact Nat.mod_mod _ _
      have hpd_eq : p d = (p^[(i + 1) % k]) a := by
        change p ((p^[i]) a) = (p^[(i + 1) % k]) a
        rw [← Function.iterate_succ_apply' p, perm_iterate_eq_iff_mod, hk_mp]
        exact (Nat.mod_mod _ _).symm
      -- Check small g = 1, 2, 3!
      by_cases hg1 : g = 1
      · -- dw = p d, so e.snd = d.snd and e.fst = d.fst => e = d, contradiction!
        have heq_dw : dw = p d := by
          rw [hpd_eq]; change (p^[(i + g) % k]) a = _; rw [hg1]
        have heq_snd : e.snd = d.snd := by rw [hsnd, heq_dw, faceSuccessor_fst r hr d]
        have heq_dart : e = d := SimpleGraph.Dart.ext _ _ (Prod.ext (rot_fst r hr d) heq_snd)
        exact rot_ne_self r hr hdeg d heq_dart
      by_cases hg2 : g = 2
      · -- d_prev = p d, so e' is a self-loop!
        have heq_p : d_prev = p d := by
          rw [hd_prev_eq, hpd_eq, hg2]; simp
        have hloop : e'.fst = e'.snd := by rw [he'_fst, he'_snd, heq_p]
        exact G.ne_of_adj e'.adj hloop
      by_cases hg3 : g = 3
      · -- d_prev = p (p d), so e' = (p d).symm = r⁻¹ d_prev, wait: e' = r d_prev!
        have hdp_eq : p (p d) = d_prev := by
          rw [hd_prev_eq, hpd_eq]
          rw [← Function.iterate_succ_apply' p, perm_iterate_eq_iff_mod, hk_mp]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hg3]
          simp
        have hinv : r⁻¹ d_prev = (p d).symm := by
          rw [← hdp_eq]; change r⁻¹ (r (p d).symm) = (p d).symm; simp
        -- Check e'.snd = (p d).fst = (p d).symm.snd AND e'.fst = d_prev.fst = (p d).symm.fst!
        have heq_dart : e' = (p d).symm := by
          apply SimpleGraph.Dart.ext; apply Prod.ext
          · rw [he'_fst, ← hdp_eq, faceSuccessor_fst r hr (p d)]; rfl
          · exact he'_snd
        rw [← hinv] at heq_dart
        exact rot_ne_inv r hr hdeg d_prev heq_dart
      -- Now g ≥ 4! Check deg(d_prev.fst) = 3 and check e'.symm = r (p d)!
      -- Actually we can directly apply ih to e' (from d_prev to p d) with gap g' = k - (g - 2) NO,
      -- apply ih to e'.symm! Wait: we need faceSize r (r (p d)) = 4, OR apply ih directly to d_prev -> p d?
      -- Check: (e').symm leaves (p d).fst! Wait: e' has faceSize 4, so r e'.symm = p e' = d.symm has faceSize 4!
      -- Let's check: p e' = d.symm, so e'.symm = r⁻¹ (p e') = r⁻¹ d.symm? NO! p e' = r e'.symm = d.symm!
      -- Wait: at (p d).fst: d.symm = r⁻¹ (p d), so r e'.symm = r⁻¹ (p d)!
      -- Wait: if deg((p d).fst) = 3, then r⁻¹ (p d) = r (r (p d)), so e'.symm = r (p d)!!
      -- AND DOES (p d).fst HAVE DEGREE 3?! YES, because d.symm leaves (p d).fst and has faceSize 4!!
      have hpd_sc : p.SameCycle a (p d) := hd_sc.trans (Equiv.Perm.SameCycle.rfl.apply_right)
      have hpd_size : 42 ≤ faceSize r (p d) := by rwa [← faceSize_congr r hpd_sc]
      have hds_size : faceSize r d.symm = 4 := by
        have h1 : p d.symm = e := by simp [p, e]
        rw [← faceSize_faceSuccessor r d.symm, h1, hf4]
      have hds_fst : d.symm.fst = (p d).fst := by rw [faceSuccessor_fst r hr d]; rfl
      have hpd_deg3 : Nat.card (G.neighborSet (p d).fst) = 3 := by
        have hne4 : Nat.card (G.neighborSet (p d).fst) ≠ 4 := by
          intro h4
          have hcurv := hk (p d).fst
          rw [curvature_eq_orbit_sum r hr (p d), h4] at hcurv
          have hmem : d.symm ∈ Finset.univ.filter (fun x : G.Dart => x.fst = (p d).fst) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hds_fst⟩
          rw [darts_at_eq_orbit r hr (p d), h4] at hmem
          simp only [Finset.mem_image, Finset.mem_range] at hmem
          obtain ⟨t, ht, ht_eq⟩ := hmem
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
            Function.iterate_zero, id_eq, Function.iterate_one] at hcurv
          have hmi : (faceSize r (p d) : ℚ)⁻¹ ≤ 1 / 42 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hpd_size)
          have h1' : (faceSize r (r (p d)) : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
          have h2' : (faceSize r ((r^[2]) (p d)) : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
          have h3' : (faceSize r ((r^[3]) (p d)) : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
          interval_cases t
          · simp only [Function.iterate_zero, id_eq] at ht_eq; rw [← ht_eq] at hds_size; omega
          · rw [show (r^[1]) (p d) = r (p d) from rfl] at ht_eq; rw [ht_eq, hds_size] at hcurv; linarith
          · rw [ht_eq, hds_size] at hcurv; linarith
          · rw [ht_eq, hds_size] at hcurv; linarith
        have hge := hdeg (p d).fst
        have hle := deg_le_five r hr hf hk (p d)
        have hne5 : Nat.card (G.neighborSet (p d).fst) ≠ 5 := by
          intro h5
          have hcurv := hk (p d).fst
          rw [curvature_eq_orbit_sum r hr (p d), h5] at hcurv
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
            Function.iterate_zero, id_eq, Function.iterate_one] at hcurv
          have hmi : (faceSize r (p d) : ℚ)⁻¹ ≤ 1 / 42 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hpd_size)
          have h1' : (faceSize r (r (p d)) : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
          have h2' : (faceSize r ((r^[2]) (p d)) : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
          have h3' : (faceSize r ((r^[3]) (p d)) : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
          have h4' : (faceSize r ((r^[4]) (p d)) : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
          linarith
        omega
      -- Now r e'.symm = p e' = d.symm = r⁻¹ (p d) = r (r (p d)), so e'.symm = r (p d)!
      have he'_symm_eq : e'.symm = r (p d) := by
        apply r.injective
        have h1 : r e'.symm = d.symm := by change p e' = d.symm; rw [← hpp_eq, hppp]
        have hinv := perm_inv_eq_iterate r (p d)
        rw [rot_minimalPeriod_eq_deg r hr (p d), hpd_deg3] at hinv
        have h2 : r⁻¹ (p d) = d.symm := by change r⁻¹ (r d.symm) = d.symm; simp
        rw [h1, ← h2, hinv]
        simp [Function.iterate_succ_apply']
      -- And faceSize r (r (p d)) = faceSize r e'.symm? Wait: we know faceSize r e' = 4,
      -- NOT yet faceSize r e'.symm = 4! Check! e' = r d_prev has faceSize 4, so at (p d).fst:
      -- r (r (p d)) = d.symm has faceSize 4! What is faceSize r (r (p d))?!
      -- By large_face_vert_class at (p d), the 2 other faces at (p d) are {faceSize r (r (p d)), 4}.
      -- So faceSize r (r (p d)) ∈ {3, 4}!
      -- If faceSize r (r (p d)) = 4 -> recurse by ih with g - 2!
      -- If faceSize r (r (p d)) = 3 -> the 3-face contains e'.symm = r (p d), so it is ((p d).symm, r (p d), p (r (p d)))!
      -- Let's check p (r (p d)) = r e' = r (r d_prev)!
      -- Wait: d_prev ALSO has deg 3 (since e' = r d_prev has faceSize 4!!), so r (r d_prev) = r⁻¹ d_prev = (p⁻¹ d_prev).symm!
      -- Wait: then p (p (r (p d))) = r (p⁻¹ d_prev) = (p d).symm -> WAIT: the 3-face has vertices (p (p d)).fst, (p d).fst, d_prev.fst!
      -- So (p (p d)).fst = (p⁻¹ d_prev).fst => p (p d) = p⁻¹ d_prev => d_prev = p (p (p d)) => g - 1 = 3 => g = 4!
      -- And if g = 4, r (p⁻¹ d_prev) = (p d).symm = r⁻¹ (p (p d)) = r⁻¹ (p⁻¹ d_prev), contradicting rot_ne_inv!
      have hrpd_le4 : faceSize r (r (p d)) = 3 ∨ faceSize r (r (p d)) = 4 := by
        have hclass := large_face_vert_class r hr hdeg hf hk (p d) hpd_size
        have hrr_eq : r (r (p d)) = d.symm := by
          rw [← he'_symm_eq]; change p e' = d.symm; rw [← hpp_eq, hppp]
        have hrr4 : faceSize r (r (r (p d))) = 4 := by rw [hrr_eq, hds_size]
        have hf_ge3 := hf (r (p d))
        have hcurv := hk (p d).fst
        rw [curvature_eq_orbit_sum r hr (p d), hpd_deg3] at hcurv
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          Function.iterate_zero, id_eq, Function.iterate_succ_apply'] at hcurv
        have hmi : (faceSize r (p d) : ℚ)⁻¹ ≤ 1 / 42 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hpd_size)
        rw [hrr4] at hcurv
        have hle4 : faceSize r (r (p d)) ≤ 4 := by
          by_contra! h5
          have : (faceSize r (r (p d)) : ℚ)⁻¹ ≤ 1 / 5 := by
            rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast h5)
          linarith
        omega
      rcases hrpd_le4 with hrpd3 | hrpd4
      · -- faceSize r (r (p d)) = 3 => degree-2 vertex contradiction!
        have hd_prev_sc : p.SameCycle a d_prev := hdw_sc.trans (perm_sameCycle_inv p _)
        have hd_prev_size : 42 ≤ faceSize r d_prev := by rwa [← faceSize_congr r hd_prev_sc]
        have hdp_deg3 : Nat.card (G.neighborSet d_prev.fst) = 3 := by
          have hne4 : Nat.card (G.neighborSet d_prev.fst) ≠ 4 := by
            intro h4
            have hcurv := hk d_prev.fst
            rw [curvature_eq_orbit_sum r hr d_prev, h4] at hcurv
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
              Function.iterate_zero, id_eq, Function.iterate_one] at hcurv
            have hmi : (faceSize r d_prev : ℚ)⁻¹ ≤ 1 / 42 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hd_prev_size)
            have h2' : (faceSize r ((r^[2]) d_prev) : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
            have h3' : (faceSize r ((r^[3]) d_prev) : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
            change _ < _ at hcurv
            have he'4 : faceSize r (r d_prev) = 4 := he'_size
            rw [he'4] at hcurv; linarith
          have hge := hdeg d_prev.fst
          have hle := deg_le_five r hr hf hk d_prev
          have hne5 : Nat.card (G.neighborSet d_prev.fst) ≠ 5 := by
            intro h5
            have hcurv := hk d_prev.fst
            rw [curvature_eq_orbit_sum r hr d_prev, h5] at hcurv
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
              Function.iterate_zero, id_eq, Function.iterate_one] at hcurv
            have hmi : (faceSize r d_prev : ℚ)⁻¹ ≤ 1 / 42 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hd_prev_size)
            have h1' : (faceSize r (r d_prev) : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
            have h2' : (faceSize r ((r^[2]) d_prev) : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
            have h3' : (faceSize r ((r^[3]) d_prev) : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
            have h4' : (faceSize r ((r^[4]) d_prev) : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
            linarith
          omega
        have hp_rpd : p (r (p d)) = (p⁻¹ d_prev).symm := by
          change r (r (p d)).symm = (p⁻¹ d_prev).symm
          rw [← he'_symm_eq, SimpleGraph.Dart.symm_symm, faceSuccessor_inv_eq]
          have hinv := perm_inv_eq_iterate r d_prev
          rw [rot_minimalPeriod_eq_deg r hr d_prev, hdp_deg3] at hinv
          simpa [e', Function.iterate_succ_apply'] using hinv.symm
        have hp3 : (p^[3]) (r (p d)) = r (p d) := by
          have hm := faceSize_eq_minimalPeriod r (r (p d))
          rw [hrpd3] at hm; rw [hm]; exact Function.iterate_minimalPeriod
        have hpp : p (p (r (p d))) = (p d).symm := by
          have hpd' : p (p d).symm = r (p d) := by simp [p]
          apply p.injective; rw [hpd']; exact hp3
        rw [hp_rpd] at hpp
        have hr_prev : r (p⁻¹ d_prev) = (p d).symm := by simpa [p] using hpp
        have hfst_eq : (p⁻¹ d_prev).fst = (p (p d)).fst := by
          rw [← rot_fst r hr (p⁻¹ d_prev), hr_prev, faceSuccessor_fst r hr (p d)]; rfl
        have hsame : p⁻¹ d_prev = p (p d) := large_face_fst_inj r hr hdeg hf hk ha
          (hd_prev_sc.trans (perm_sameCycle_inv p _))
          (hpd_sc.trans (Equiv.Perm.SameCycle.rfl.apply_right)) hfst_eq
        have hinv : r⁻¹ (p (p d)) = (p d).symm := by change r⁻¹ (r (p d).symm) = (p d).symm; simp
        rw [hsame, ← hinv] at hr_prev
        exact rot_ne_inv r hr hdeg (p (p d)) hr_prev
      · -- faceSize r (r (p d)) = 4 -> recurse on g - 2!
        apply ih (g - 2) (by omega) (by omega) (by omega)
        refine ⟨(i + 1) % k, Nat.mod_lt _ (by omega), ?_, ?_, ?_⟩
        · simpa [← hpd_eq] using hpd_deg3
        · simpa [← hpd_eq] using hrpd4
        · have hidx : ((i + 1) % k + (g - 2)) % k = (i + g - 1) % k := by
            have : (i + 1) + (g - 2) = i + g - 1 := by omega
            rw [Nat.mod_add_mod, this]
          rw [hidx, ← hd_prev_eq, ← hpd_eq, ← he'_symm_eq]
          exact he'_fst
  -- Now finish no_4face_chord by calling hstep!
  intro d hd hd3 hf4 hmem
  obtain ⟨dw, hdw_f, hdw_fst⟩ := Finset.mem_image.mp hmem
  have hdw := (Finset.mem_filter.mp hdw_f).2
  obtain ⟨i, hi, rfl⟩ := (perm_sameCycle_iff_exists_lt p a d).mp hd
  obtain ⟨j, hj, rfl⟩ := (perm_sameCycle_iff_exists_lt p a dw).mp hdw
  rw [hk_mp] at hi hj
  have hne_ij : i ≠ j := by
    intro h; subst h
    have hloop : (r ((p^[i]) a)).fst = (r ((p^[i]) a)).snd := (rot_fst r hr _).trans hdw_fst
    exact G.ne_of_adj (r ((p^[i]) a)).adj hloop
  set g := (j + k - i) % k
  have hg0 : 0 < g := by
    by_contra h0
    have hmod0 : (j + k - i) % k = 0 := by omega
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod0
    have hpos : 0 < j + k - i := by omega
    have hlt : j + k - i < 2 * k := by omega
    have hq1 : q = 1 := by nlinarith
    rw [hq1] at hq
    exact hne_ij (by omega)
  have hgk : g < k := Nat.mod_lt _ (by omega)
  apply hstep g hg0 hgk
  refine ⟨i, hi, hd3, hf4, ?_⟩
  have hidx : (i + g) % k = j := by
    have h1 : (i + (j + k - i)) % k = j % k := by
      have : i + (j + k - i) = j + k := by omega
      rw [this, Nat.add_mod_right]
    rw [Nat.add_mod_mod, h1, Nat.mod_eq_of_lt hj]
  rw [hidx]; exact hdw_fst.symm

/-- No chord of `F` (`k ≥ 42`) can have `3`-faces on both sides. -/
private lemma no_33_chord (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hdeg : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    {a : G.Dart} (ha : 42 ≤ faceSize r a) :
    ∀ e : G.Dart,
      e.fst ∈ (Finset.univ.filter fun x : G.Dart => (faceSuccessor r).SameCycle a x).image (fun d : G.Dart => d.fst) →
      e.snd ∈ (Finset.univ.filter fun x : G.Dart => (faceSuccessor r).SameCycle a x).image (fun d : G.Dart => d.fst) →
      faceSize r e = 3 → faceSize r e.symm = 3 → False := by
  classical
  set p := faceSuccessor r
  set k := faceSize r a
  have hk_mp : Function.minimalPeriod p a = k := (faceSize_eq_minimalPeriod r a).symm
  -- Helper: if e leaves v = d.fst on F with faceSize r e = 3 and faceSize r e.symm = 3,
  -- then e = r d or (deg v = 4 and e = r (r d)), and ALL non-F faces at v have size 3!
  have h33_at : ∀ (d e : G.Dart), p.SameCycle a d → e.fst = d.fst →
      faceSize r e = 3 → faceSize r e.symm = 3 →
      (e = r d ∨ (Nat.card (G.neighborSet d.fst) = 4 ∧ e = r (r d))) ∧
      (∀ x : G.Dart, x.fst = d.fst → x ≠ d → faceSize r x = 3) := by
    intro d e hd_sc he_fst he3 hes3
    have hd_size : 42 ≤ faceSize r d := by rwa [← faceSize_congr r hd_sc]
    have hre3 : faceSize r (r e) = 3 := by rw [faceSize_rot_eq_symm, hes3]
    have he_ne_d : e ≠ d := by intro h; rw [h] at he3; omega
    have hre_ne_d : r e ≠ d := by intro h; rw [h] at hre3; omega
    have he_ne_inv : e ≠ r⁻¹ d := by intro h; apply hre_ne_d; rw [h]; simp
    have hdeg_le4 : Nat.card (G.neighborSet d.fst) = 3 ∨ Nat.card (G.neighborSet d.fst) = 4 := by
      have hge := hdeg d.fst
      have hle := deg_le_five r hr hf hk d
      have hne5 : Nat.card (G.neighborSet d.fst) ≠ 5 := by
        intro h5
        have hcurv := hk d.fst
        rw [curvature_eq_orbit_sum r hr d, h5] at hcurv
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          Function.iterate_zero, id_eq, Function.iterate_one] at hcurv
        have hmi : (faceSize r d : ℚ)⁻¹ ≤ 1 / 42 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hd_size)
        have h1' : (faceSize r (r d) : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
        have h2' : (faceSize r ((r^[2]) d) : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
        have h3' : (faceSize r ((r^[3]) d) : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
        have h4' : (faceSize r ((r^[4]) d) : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
        linarith
      omega
    rcases hdeg_le4 with h3 | h4
    · have he_eq : e = r d := by
        have hmem : e ∈ Finset.univ.filter (fun x : G.Dart => x.fst = d.fst) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_fst⟩
        rw [darts_at_eq_orbit r hr d, h3] at hmem
        simp only [Finset.mem_image, Finset.mem_range] at hmem
        obtain ⟨t, ht, ht_eq⟩ := hmem
        interval_cases t
        · exact absurd ht_eq.symm he_ne_d
        · simpa using ht_eq.symm
        · exfalso; apply he_ne_inv
          have hinv := perm_inv_eq_iterate r d
          rw [rot_minimalPeriod_eq_deg r hr d, h3] at hinv
          simpa [hinv] using ht_eq.symm
      refine ⟨Or.inl he_eq, fun x hx hne => ?_⟩
      have hmem : x ∈ Finset.univ.filter (fun y : G.Dart => y.fst = d.fst) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      rw [darts_at_eq_orbit r hr d, h3] at hmem
      simp only [Finset.mem_image, Finset.mem_range] at hmem
      obtain ⟨t, ht, rfl⟩ := hmem
      interval_cases t
      · exact absurd rfl hne
      · simpa [← he_eq] using he3
      · simpa [Function.iterate_succ_apply', ← he_eq] using hre3
    · have hclass := large_face_vert_class r hr hdeg hf hk d hd_size
      have hall3 : faceSize r (r d) = 3 ∧ faceSize r (r (r d)) = 3 ∧ faceSize r (r (r (r d))) = 3 := by
        rcases hclass.2.2 with hbig | ⟨h3, _⟩ | ⟨_, h1, h2, h3⟩
        · have hcurv := hk d.fst
          rw [curvature_eq_orbit_sum r hr d, h4] at hcurv
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
            Function.iterate_zero, id_eq, Function.iterate_succ_apply'] at hcurv
          have hmi : (faceSize r d : ℚ)⁻¹ ≤ 1 / 42 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hd_size)
          have h1' : (faceSize r (r d) : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
          have h2' : (faceSize r (r (r d)) : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
          have h3' : (faceSize r (r (r (r d))) : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
          refine ⟨?_, ?_, ?_⟩
          · by_contra hne3; have : (faceSize r (r d) : ℚ)⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ faceSize r (r d) by have := hf (r d); omega))
            linarith
          · by_contra hne3; have : (faceSize r (r (r d)) : ℚ)⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ faceSize r (r (r d)) by have := hf (r (r d)); omega))
            linarith
          · by_contra hne3; have : (faceSize r (r (r (r d))) : ℚ)⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ faceSize r (r (r (r d))) by have := hf (r (r (r d))); omega))
            linarith
        · omega
        · exact ⟨h1, h2, h3⟩
      have he_eq : e = r d ∨ e = r (r d) := by
        have hmem : e ∈ Finset.univ.filter (fun x : G.Dart => x.fst = d.fst) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_fst⟩
        rw [darts_at_eq_orbit r hr d, h4] at hmem
        simp only [Finset.mem_image, Finset.mem_range] at hmem
        obtain ⟨t, ht, ht_eq⟩ := hmem
        interval_cases t
        · exact absurd ht_eq.symm he_ne_d
        · left; simpa using ht_eq.symm
        · right; simpa [Function.iterate_succ_apply'] using ht_eq.symm
        · exfalso; apply he_ne_inv
          have hinv := perm_inv_eq_iterate r d
          rw [rot_minimalPeriod_eq_deg r hr d, h4] at hinv
          simpa [hinv] using ht_eq.symm
      refine ⟨he_eq.imp id (fun h => ⟨h4, h⟩), fun x hx hne => ?_⟩
      have hmem : x ∈ Finset.univ.filter (fun y : G.Dart => y.fst = d.fst) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      rw [darts_at_eq_orbit r hr d, h4] at hmem
      simp only [Finset.mem_image, Finset.mem_range] at hmem
      obtain ⟨t, ht, rfl⟩ := hmem
      interval_cases t
      · exact absurd rfl hne
      · exact hall3.1
      · simpa [Function.iterate_succ_apply'] using hall3.2.1
      · simpa [Function.iterate_succ_apply'] using hall3.2.2
  -- Strong induction on the directed cyclic gap g ∈ [1, k - 1]!
  have hstep : ∀ g : ℕ, 0 < g → g < k →
      (∃ i : ℕ, i < k ∧ ∃ e : G.Dart,
        e.fst = ((p^[i]) a).fst ∧ e.snd = ((p^[(i + g) % k]) a).fst ∧
        faceSize r e = 3 ∧ faceSize r e.symm = 3) → False := by
    intro g
    induction g using Nat.strong_induction_on with
    | h g ih =>
      intro hg0 hgk ⟨i, hi, e, he_fst, he_snd, he3, hes3⟩
      set du := (p^[i]) a
      set dw := (p^[(i + g) % k]) a
      have hdu_sc : p.SameCycle a du := (perm_sameCycle_iff_exists_lt p a du).mpr ⟨i, hk_mp.symm ▸ hi, rfl⟩
      have hdw_sc : p.SameCycle a dw := (perm_sameCycle_iff_exists_lt p a dw).mpr
        ⟨(i + g) % k, hk_mp.symm ▸ Nat.mod_lt _ (by omega), rfl⟩
      have hdu_at := h33_at du e hdu_sc he_fst he3 hes3
      have hdw_at := h33_at dw e.symm hdw_sc he_snd hes3 (by simpa using he3)
      have hpd_eq : p du = (p^[(i + 1) % k]) a := by
        change p ((p^[i]) a) = (p^[(i + 1) % k]) a
        rw [← Function.iterate_succ_apply' p, perm_iterate_eq_iff_mod, hk_mp]
        exact (Nat.mod_mod _ _).symm
      have hdw_prev_eq : p⁻¹ dw = (p^[(i + g - 1) % k]) a := by
        apply p.injective
        rw [show p (p⁻¹ dw) = dw from p.apply_symm_apply dw]
        rw [← Function.iterate_succ_apply' p]
        change (p^[(i + g) % k]) a = (p^[((i + g - 1) % k) + 1]) a
        rw [perm_iterate_eq_iff_mod, hk_mp]
        have hmod : ((i + g - 1) % k + 1) % k = (i + g - 1 + 1) % k := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hmod, show i + g - 1 + 1 = i + g by omega]
        exact Nat.mod_mod _ _
      -- Case 1: e = r du
      rcases hdu_at.1 with he_rdu | ⟨hdu4, he_rrdu⟩
      · -- 3-face is (du.symm, e, p e) where p e goes dw.fst → (p du).fst
        have hp3 : (p^[3]) e = e := by
          have hm := faceSize_eq_minimalPeriod r e; rw [he3] at hm; rw [hm]; exact Function.iterate_minimalPeriod
        have hpp : p (p e) = du.symm := by
          have h1 : p du.symm = e := by simp [p, he_rdu]
          apply p.injective; rw [h1]; exact hp3
        set e' := p e
        have he'_fst : e'.fst = dw.fst := by rw [faceSuccessor_fst r hr e, he_snd]
        have he'_snd : e'.snd = (p du).fst := by
          rw [← faceSuccessor_fst r hr e', hpp, faceSuccessor_fst r hr du]; rfl
        have he'_size : faceSize r e' = 3 := by rw [faceSize_faceSuccessor, he3]
        by_cases hg1 : g = 1
        · have heq_dw : dw = p du := by rw [hpd_eq]; change (p^[(i + g) % k]) a = _; rw [hg1]
          have : e = du := SimpleGraph.Dart.ext _ _ (Prod.ext he_fst (by rw [he_snd, heq_dw, faceSuccessor_fst r hr du]))
          rw [this] at he3; have := faceSize_congr r hdu_sc; omega
        by_cases hg2 : g = 2
        · -- dw = p (p du), so e' = (p du).symm = r⁻¹ dw? Wait: p e' = du.symm!
          have heq_prev : p⁻¹ dw = p du := by rw [hdw_prev_eq, hpd_eq, hg2]; simp
          have he'_eq : e' = (p⁻¹ dw).symm := by
            apply SimpleGraph.Dart.ext; apply Prod.ext
            · rw [he'_fst]; change dw.fst = (p⁻¹ dw).snd
              have := faceSuccessor_fst r hr (p⁻¹ dw)
              rw [show faceSuccessor r (p⁻¹ dw) = dw from p.apply_symm_apply dw] at this
              exact this
            · rw [he'_snd, heq_prev]; rfl
          -- Then p e' = r (p⁻¹ dw) = du.symm = r⁻¹ (p du) = r⁻¹ (p⁻¹ dw), contradicting rot_ne_inv!
          have hr_eq : r (p⁻¹ dw) = du.symm := by
            have : p (p⁻¹ dw).symm = du.symm := he'_eq ▸ hpp
            simpa [p] using this
          have hinv : r⁻¹ (p du) = du.symm := by change r⁻¹ (r du.symm) = du.symm; simp
          rw [heq_prev, ← hinv] at hr_eq
          exact rot_ne_inv r hr hdeg (p du) hr_eq
        -- Now g ≥ 3! Check faceSize r e'.symm = 3 (using hdw_at.2 on r e'!)
        have hre'_ne : r e' ≠ dw := by
          intro h
          have he'_inv : e' = r⁻¹ dw := by rw [← h]; simp
          have heq_fst : (p⁻¹ dw).fst = (p du).fst := by
            have h1 : (p⁻¹ dw).symm = e' := by rw [faceSuccessor_inv_eq, SimpleGraph.Dart.symm_symm, he'_inv]
            rw [← he'_snd, ← h1]; rfl
          have hsame := large_face_fst_inj r hr hdeg hf hk ha
            (hdw_sc.trans (perm_sameCycle_inv p _))
            (hdu_sc.trans (Equiv.Perm.SameCycle.rfl.apply_right)) heq_fst
          rw [hdw_prev_eq, hpd_eq, perm_iterate_eq_iff_mod, hk_mp] at hsame
          simp only [Nat.mod_mod] at hsame
          have hgx := add_mod_eq_imp (k := k) (i := i) (x := g - 1) (y := 1) (by omega) (by omega)
            (by rwa [show i + (g - 1) = i + g - 1 by omega])
          omega
        have he's3 : faceSize r e'.symm = 3 := by
          rw [← faceSize_rot_eq_symm r e']
          exact hdw_at.2 (r e') ((rot_fst r hr e').trans he'_fst) hre'_ne
        apply ih (g - 1) (by omega) (by omega) (by omega)
        refine ⟨(i + 1) % k, Nat.mod_lt _ (by omega), e'.symm, ?_, ?_, he's3, by simpa using he'_size⟩
        · change e'.snd = _; rw [he'_snd, hpd_eq]
        · have hidx : ((i + 1) % k + (g - 1)) % k = (i + g) % k := by
            rw [Nat.mod_add_mod, show (i + 1) + (g - 1) = i + g by omega]
          rw [hidx]; exact he'_fst
      -- Case 2: deg du = 4 and e = r (r du), so r e = r⁻¹ du = (p⁻¹ du).symm!
      · have hre_eq : r e = (p⁻¹ du).symm := by
          rw [he_rrdu, faceSuccessor_inv_eq]
          have hinv := perm_inv_eq_iterate r du
          rw [rot_minimalPeriod_eq_deg r hr du, hdu4] at hinv
          simpa [Function.iterate_succ_apply'] using hinv.symm
        rcases hdw_at.1 with hes_rdw | ⟨hdw4, hes_rrdw⟩
        · -- Subcase 2a: e.symm = r dw! Then 3-face of e.symm is (dw.symm, e.symm, p e.symm)
          -- where p e.symm = r e = (p⁻¹ du).symm!
          have hp3 : (p^[3]) e.symm = e.symm := by
            have hm := faceSize_eq_minimalPeriod r e.symm; rw [hes3] at hm; rw [hm]; exact Function.iterate_minimalPeriod
          have hpp : p (p e.symm) = dw.symm := by
            have h1 : p dw.symm = e.symm := by simp [p, hes_rdw]
            apply p.injective; rw [h1]; exact hp3
          have hpes : p e.symm = (p⁻¹ du).symm := by
            change r e.symm.symm = _; rw [SimpleGraph.Dart.symm_symm, hre_eq]
          rw [hpes] at hpp
          have hr_prev : r (p⁻¹ du) = dw.symm := by simpa [p] using hpp
          have hfst_eq : (p⁻¹ du).fst = (p dw).fst := by
            rw [← rot_fst r hr (p⁻¹ du), hr_prev, faceSuccessor_fst r hr dw]; rfl
          have hsame := large_face_fst_inj r hr hdeg hf hk ha
            (hdu_sc.trans (perm_sameCycle_inv p _))
            (hdw_sc.trans (Equiv.Perm.SameCycle.rfl.apply_right)) hfst_eq
          have hinv : r⁻¹ (p dw) = dw.symm := by change r⁻¹ (r dw.symm) = dw.symm; simp
          rw [hsame, ← hinv] at hr_prev
          exact rot_ne_inv r hr hdeg (p dw) hr_prev
        · -- Subcase 2b: deg dw = 4 and e.symm = r (r dw), so p e = r e.symm = (p⁻¹ dw).symm!
          have hpe : p e = (p⁻¹ dw).symm := by
            change r e.symm = _
            rw [hes_rrdw, faceSuccessor_inv_eq]
            have hinv := perm_inv_eq_iterate r dw
            rw [rot_minimalPeriod_eq_deg r hr dw, hdw4] at hinv
            simpa [Function.iterate_succ_apply'] using hinv.symm
          have hp3 : (p^[3]) e = e := by
            have hm := faceSize_eq_minimalPeriod r e; rw [he3] at hm; rw [hm]; exact Function.iterate_minimalPeriod
          set e' := p (p e)
          have he'_eq : e' = r (p⁻¹ dw) := by rw [show e' = p (p e) from rfl, hpe]; simp [p]
          have hpe' : p e' = e := hp3
          have he'_fst : e'.fst = (p⁻¹ dw).fst := by rw [he'_eq, rot_fst r hr]
          have he'_snd : e'.snd = du.fst := by rw [← faceSuccessor_fst r hr e', hpe', he_fst]
          have he'_size : faceSize r e' = 3 := by
            change faceSize r (p (p e)) = 3
            rw [faceSize_faceSuccessor, faceSize_faceSuccessor, he3]
          by_cases hg1 : g = 1
          · -- p⁻¹ dw = du, so e' is a self-loop!
            have heq : p⁻¹ dw = du := by rw [hdw_prev_eq, hg1]; simp [du, Nat.mod_eq_of_lt hi]
            have hloop : e'.fst = e'.snd := by rw [he'_fst, he'_snd, heq]
            exact G.ne_of_adj e'.adj hloop
          by_cases hg2 : g = 2
          · -- p⁻¹ dw = p du, and e' = r (p⁻¹ dw) goes from (p du).fst to du.fst = (du.symm).snd!
            have heq : p⁻¹ dw = p du := by rw [hdw_prev_eq, hpd_eq, hg2]; simp
            have he'_ds : e' = du.symm := by
              apply SimpleGraph.Dart.ext; apply Prod.ext
              · rw [he'_fst, heq, faceSuccessor_fst r hr du]; rfl
              · exact he'_snd
            have hinv : r⁻¹ (p du) = du.symm := by change r⁻¹ (r du.symm) = du.symm; simp
            rw [he'_eq, heq, ← hinv] at he'_ds
            exact rot_ne_inv r hr hdeg (p du) he'_ds
          -- Now g ≥ 3! Check faceSize r e'.symm = 3 (using hdu_at.2 on r e'.symm = p e' = e? No, faceSize r (r e'.symm) = faceSize r e' = 3;
          -- we need faceSize r e'.symm = 3 directly from hdu_at.2 since e'.symm.fst = du.fst and e'.symm ≠ du!)
          have he's_ne_du : e'.symm ≠ du := by
            intro h
            have h1 : e' = du.symm := by rw [← h, SimpleGraph.Dart.symm_symm]
            have hfst : (p⁻¹ dw).fst = (p du).fst := by rw [← he'_fst, h1, faceSuccessor_fst r hr du]; rfl
            have hsame := large_face_fst_inj r hr hdeg hf hk ha
              (hdw_sc.trans (perm_sameCycle_inv p _))
              (hdu_sc.trans (Equiv.Perm.SameCycle.rfl.apply_right)) hfst
            rw [hdw_prev_eq, hpd_eq, perm_iterate_eq_iff_mod, hk_mp] at hsame
            simp only [Nat.mod_mod] at hsame
            have hgx := add_mod_eq_imp (k := k) (i := i) (x := g - 1) (y := 1) (by omega) (by omega)
              (by rwa [show i + (g - 1) = i + g - 1 by omega])
            omega
          have he's3 : faceSize r e'.symm = 3 := hdu_at.2 e'.symm he'_snd he's_ne_du
          apply ih (g - 1) (by omega) (by omega) (by omega)
          refine ⟨i, hi, e'.symm, he'_snd, ?_, he's3, by simpa using he'_size⟩
          have hidx : (i + (g - 1)) % k = (i + g - 1) % k := by congr 1; omega
          rw [hidx, ← hdw_prev_eq]; exact he'_fst
  -- Finish no_33_chord by calling hstep!
  intro e hf1 hf2 he3 hes3
  obtain ⟨du, hdu_f, hdu_fst⟩ := Finset.mem_image.mp hf1
  obtain ⟨dw, hdw_f, hdw_fst⟩ := Finset.mem_image.mp hf2
  obtain ⟨i, hi, rfl⟩ := (perm_sameCycle_iff_exists_lt p a du).mp (Finset.mem_filter.mp hdu_f).2
  obtain ⟨j, hj, rfl⟩ := (perm_sameCycle_iff_exists_lt p a dw).mp (Finset.mem_filter.mp hdw_f).2
  rw [hk_mp] at hi hj
  have hne_ij : i ≠ j := by
    intro h; subst h
    have hloop : e.fst = e.snd := hdu_fst.symm.trans hdw_fst
    exact G.ne_of_adj e.adj hloop
  set g := (j + k - i) % k
  have hg0 : 0 < g := by
    by_contra h0; have hmod0 : (j + k - i) % k = 0 := by omega
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod0
    have hpos : 0 < j + k - i := by omega
    have hlt : j + k - i < 2 * k := by omega
    have hq1 : q = 1 := by nlinarith
    rw [hq1] at hq
    exact hne_ij (by omega)
  have hgk : g < k := Nat.mod_lt _ (by omega)
  apply hstep g hg0 hgk
  refine ⟨i, hi, e, hdu_fst.symm, ?_, he3, hes3⟩
  have hidx : (i + g) % k = j := by
    have h1 : (i + (j + k - i)) % k = j % k := by
      have : i + (j + k - i) = j + k := by omega
      rw [this, Nat.add_mod_right]
    rw [Nat.add_mod_mod, h1, Nat.mod_eq_of_lt hj]
  rw [hidx]; exact hdw_fst.symm

end ChordFree

section TwoLargeFaces

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- If `f : α ≃ β` preserves adjacency from a regular graph `H` into a regular graph `G`
    of the same degree, then `f` is a graph isomorphism `H ≃g G`. -/
private def iso_of_regular_le {α β : Type*} [Fintype α] [Fintype β]
    {H : SimpleGraph α} {K : SimpleGraph β}
    (e : α ≃ β) (d : ℕ)
    (hH : ∀ u, Nat.card (H.neighborSet u) = d) (hK : ∀ v, Nat.card (K.neighborSet v) = d)
    (hmap : ∀ u v, H.Adj u v → K.Adj (e u) (e v)) :
    H ≃g K := by
  classical
  exact ⟨e, fun {u v} => ⟨fun hadj => by
    have hsub : (H.neighborFinset u).map e.toEmbedding ⊆ K.neighborFinset (e u) := by
      intro w hw
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hw
      exact (K.mem_neighborFinset _ _).mpr (hmap u x ((H.mem_neighborFinset _ _).mp hx))
    have hcard : ((H.neighborFinset u).map e.toEmbedding).card = (K.neighborFinset (e u)).card := by
      rw [Finset.card_map, H.card_neighborFinset_eq_degree, K.card_neighborFinset_eq_degree,
        ← H.card_neighborSet_eq_degree, ← K.card_neighborSet_eq_degree,
        ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hH u, hK (e u)]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
    have hmem : e v ∈ (H.neighborFinset u).map e.toEmbedding := by
      rw [heq]; exact (K.mem_neighborFinset _ _).mpr hadj
    obtain ⟨x, hx, hxv⟩ := Finset.mem_map.mp hmem
    have := e.injective hxv
    subst this
    exact (H.mem_neighborFinset _ _).mp hx, hmap u v⟩⟩

private lemma cycleGraph_adj_of_ge2 {k : ℕ} [NeZero k] (hk : 2 ≤ k) (i j : Fin k) :
    (SimpleGraph.cycleGraph k).Adj i j ↔ i - j = 1 ∨ j - i = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  exact SimpleGraph.cycleGraph_adj

/-- Degree of every vertex in the prism `(cycleGraph k).boxProd ⊤` (`k ≥ 3`) is 3. -/
private lemma prism_deg {k : ℕ} (hk : 3 ≤ k) (x : Fin k × Fin 2) :
    Nat.card (((SimpleGraph.cycleGraph k).boxProd (⊤ : SimpleGraph (Fin 2))).neighborSet x) = 3 := by
  classical
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
  have : NeZero k := ⟨by omega⟩
  rcases x with ⟨x1, x2⟩
  have hcard : (((SimpleGraph.cycleGraph k).boxProd (⊤ : SimpleGraph (Fin 2))).neighborFinset (x1, x2)) =
      {(x1 + 1, x2), (x1 - 1, x2), (x1, 1 - x2)} := by
    ext ⟨a, b⟩
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.boxProd_adj, SimpleGraph.top_adj,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro (⟨hcyc, hb⟩ | ⟨hne, ha⟩)
      · subst hb
        rw [cycleGraph_adj_of_ge2 (by omega)] at hcyc
        rcases hcyc with h1 | h2
        · right; left; exact ⟨by rw [← h1]; abel, rfl⟩
        · left; exact ⟨by rw [← h2]; abel, rfl⟩
      · subst ha
        right; right; exact ⟨rfl, by fin_cases b <;> fin_cases x2 <;> simp_all⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · left; refine ⟨?_, rfl⟩
        rw [cycleGraph_adj_of_ge2 (by omega)]; right; abel
      · left; refine ⟨?_, rfl⟩
        rw [cycleGraph_adj_of_ge2 (by omega)]; left; abel
      · right; refine ⟨?_, rfl⟩
        fin_cases x2 <;> decide
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hcard]
  have h12 : (x1 + 1, x2) ≠ (x1 - 1, x2) := by
    intro h; have h1 := congrArg Prod.fst h; dsimp only at h1
    have h2 : (1 : Fin k) + 1 = 0 := by
      calc (1 : Fin k) + 1 = (x1 + 1) - (x1 - 1) := by abel
        _ = (x1 - 1) - (x1 - 1) := by rw [h1]
        _ = 0 := sub_self _
    have hv1 : (1 : Fin k).val = 1 := by change 1 % k = 1; exact Nat.mod_eq_of_lt (by omega)
    have hval := congrArg Fin.val h2
    simp only [Fin.val_add, hv1, Fin.val_zero] at hval
    rw [Nat.mod_eq_of_lt (by omega)] at hval
    omega
  have h13 : (x1 + 1, x2) ≠ (x1, 1 - x2) := by
    intro h; have := congrArg Prod.snd h; fin_cases x2 <;> simp_all
  have h23 : (x1 - 1, x2) ≠ (x1, 1 - x2) := by
    intro h; have := congrArg Prod.snd h; fin_cases x2 <;> simp_all
  rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]

/-- Degree of every vertex in `antiprismGraph k` (`k ≥ 3`) is 4. -/
private lemma antiprism_deg {k : ℕ} (hk : 3 ≤ k) (x : Fin (2 * k)) :
    Nat.card ((antiprismGraph k).neighborSet x) = 4 := by
  classical
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
  have : NeZero (2 * k) := ⟨by omega⟩
  have h2k : 6 ≤ 2 * k := by omega
  have hval1 : (1 : Fin (2 * k)).val = 1 := by change 1 % (2 * k) = 1; exact Nat.mod_eq_of_lt (by omega)
  have hval2 : (2 : Fin (2 * k)).val = 2 := by change 2 % (2 * k) = 2; exact Nat.mod_eq_of_lt (by omega)
  have hcard : (antiprismGraph k).neighborFinset x = {x + 1, x + 2, x - 1, x - 2} := by
    ext y
    rw [SimpleGraph.mem_neighborFinset]
    simp only [antiprismGraph, SimpleGraph.fromRel_adj, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, h1 | h2⟩
      · have hlt : (y - x).val = 1 ∨ (y - x).val = 2 := by
          have hnz : (y - x).val ≠ 0 := by
            intro h0; apply hne
            have : y - x = 0 := Fin.ext h0
            exact (sub_eq_zero.mp this).symm
          omega
        rcases hlt with h1' | h2'
        · left; have hsub : y - x = (1 : Fin (2 * k)) := Fin.ext (by rw [h1', hval1])
          rw [← hsub]; abel
        · right; left; have hsub : y - x = (2 : Fin (2 * k)) := Fin.ext (by rw [h2', hval2])
          rw [← hsub]; abel
      · have hlt : (x - y).val = 1 ∨ (x - y).val = 2 := by
          have hnz : (x - y).val ≠ 0 := by
            intro h0; apply hne
            have : x - y = 0 := Fin.ext h0
            exact sub_eq_zero.mp this
          omega
        rcases hlt with h1' | h2'
        · right; right; left
          have hsub : x - y = (1 : Fin (2 * k)) := Fin.ext (by rw [h1', hval1])
          rw [← hsub]; abel
        · right; right; right
          have hsub : x - y = (2 : Fin (2 * k)) := Fin.ext (by rw [h2', hval2])
          rw [← hsub]; abel
    · rintro (rfl | rfl | rfl | rfl)
      · refine ⟨fun h => by
          have h0 : (1 : Fin (2 * k)) = 0 := by
            calc (1 : Fin (2 * k)) = (x + 1) - x := by abel
              _ = x - x := by rw [← h]
              _ = 0 := sub_self _
          have := congrArg Fin.val h0; simp only [hval1, Fin.val_zero] at this; omega, Or.inl ?_⟩
        have : x + 1 - x = 1 := by abel
        rw [this, hval1]; omega
      · refine ⟨fun h => by
          have h0 : (2 : Fin (2 * k)) = 0 := by
            calc (2 : Fin (2 * k)) = (x + 2) - x := by abel
              _ = x - x := by rw [← h]
              _ = 0 := sub_self _
          have := congrArg Fin.val h0; simp only [hval2, Fin.val_zero] at this; omega, Or.inl ?_⟩
        have : x + 2 - x = 2 := by abel
        rw [this, hval2]
      · refine ⟨fun h => by
          have h0 : (1 : Fin (2 * k)) = 0 := by
            calc (1 : Fin (2 * k)) = x - (x - 1) := by abel
              _ = x - x := by rw [← h]
              _ = 0 := sub_self _
          have := congrArg Fin.val h0; simp only [hval1, Fin.val_zero] at this; omega, Or.inr ?_⟩
        have : x - (x - 1) = 1 := by abel
        rw [this, hval1]; omega
      · refine ⟨fun h => by
          have h0 : (2 : Fin (2 * k)) = 0 := by
            calc (2 : Fin (2 * k)) = x - (x - 2) := by abel
              _ = x - x := by rw [← h]
              _ = 0 := sub_self _
          have := congrArg Fin.val h0; simp only [hval2, Fin.val_zero] at this; omega, Or.inr ?_⟩
        have : x - (x - 2) = 2 := by abel
        rw [this, hval2]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hcard]
  have hadd_ne : ∀ a b : Fin (2 * k), 0 < a.val + b.val → a.val + b.val < 2 * k → a + b ≠ 0 := by
    intro a b h1 h2 h0
    have := congrArg Fin.val h0
    simp only [Fin.val_add, Fin.val_zero, Nat.mod_eq_of_lt h2] at this
    omega
  have d12 : x + 1 ≠ x + 2 := fun h => by
    have h1 := add_left_cancel h
    have := congrArg Fin.val h1; rw [hval1, hval2] at this; omega
  have d13 : x + 1 ≠ x - 1 := fun h => hadd_ne 1 1 (by omega) (by omega) (by
    calc (1 : Fin (2 * k)) + 1 = (x + 1) - (x - 1) := by abel
      _ = (x - 1) - (x - 1) := by rw [h]
      _ = 0 := sub_self _)
  have d14 : x + 1 ≠ x - 2 := fun h => hadd_ne 1 2 (by omega) (by omega) (by
    calc (1 : Fin (2 * k)) + 2 = (x + 1) - (x - 2) := by abel
      _ = (x - 2) - (x - 2) := by rw [h]
      _ = 0 := sub_self _)
  have d23 : x + 2 ≠ x - 1 := fun h => hadd_ne 2 1 (by omega) (by omega) (by
    calc (2 : Fin (2 * k)) + 1 = (x + 2) - (x - 1) := by abel
      _ = (x - 1) - (x - 1) := by rw [h]
      _ = 0 := sub_self _)
  have d24 : x + 2 ≠ x - 2 := fun h => hadd_ne 2 2 (by omega) (by omega) (by
    calc (2 : Fin (2 * k)) + 2 = (x + 2) - (x - 2) := by abel
      _ = (x - 2) - (x - 2) := by rw [h]
      _ = 0 := sub_self _)
  have d34 : x - 1 ≠ x - 2 := fun h => by
    have h1 : (1 : Fin (2 * k)) = 2 := by
      calc (1 : Fin (2 * k)) = x - (x - 1) := by abel
        _ = x - (x - 2) := by rw [h]
        _ = 2 := by abel
    have := congrArg Fin.val h1; rw [hval1, hval2] at this; omega
  rw [Finset.card_insert_of_notMem (by simp [d12, d13, d14]),
      Finset.card_insert_of_notMem (by simp [d23, d24]),
      Finset.card_insert_of_notMem (by simp [d34]), Finset.card_singleton]

/-- Prism branch of `no_second_large_face`. -/
private lemma no_second_large_face_prism (hPCC : IsPCC G) (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    {a b : G.Dart} (ha : 42 ≤ faceSize r a) (hb : 42 ≤ faceSize r b)
    (hnd : ¬ (faceSuccessor r).SameCycle a b)
    (hall_mem : ∀ v : Fin n,
      v ∈ (Finset.univ.filter fun d : G.Dart => (faceSuccessor r).SameCycle a d).image (fun d : G.Dart => d.fst) ∪
          (Finset.univ.filter fun d : G.Dart => (faceSuccessor r).SameCycle b d).image (fun d : G.Dart => d.fst))
    (htype_b : ∀ d : G.Dart, (faceSuccessor r).SameCycle b d →
      (Nat.card (G.neighborSet d.fst) = 3 ∧
        ((faceSize r (r d) = 3 ∧ faceSize r (r (r d)) = 6) ∨
         (faceSize r (r d) = 6 ∧ faceSize r (r (r d)) = 3) ∨
         (faceSize r (r d) = 4 ∧ faceSize r (r (r d)) = 4))) ∨
      (Nat.card (G.neighborSet d.fst) = 4 ∧
        faceSize r (r d) = 3 ∧ faceSize r (r (r d)) = 3 ∧ faceSize r (r (r (r d))) = 3))
    (hall44_a : ∀ d : G.Dart, (faceSuccessor r).SameCycle a d →
      Nat.card (G.neighborSet d.fst) = 3 ∧ faceSize r (r d) = 4 ∧ faceSize r (r (r d)) = 4) : False := by
  classical
  have hdeg := hPCC.2.1
  set p := faceSuccessor r
  set k := faceSize r a
  set m := faceSize r b
  set Fa := (Finset.univ.filter fun d : G.Dart => p.SameCycle a d).image (fun d : G.Dart => d.fst)
  set Fb := (Finset.univ.filter fun d : G.Dart => p.SameCycle b d).image (fun d : G.Dart => d.fst)
  have hdisj : Disjoint Fa Fb := large_faces_disjoint r hr hdeg hf hk ha hb hnd
  have hk_mp : Function.minimalPeriod p a = k := (faceSize_eq_minimalPeriod r a).symm
  have hm_mp : Function.minimalPeriod p b = m := (faceSize_eq_minimalPeriod r b).symm
  -- For each d on Fa, e = r d lands on Fb at a [4, 4, m] vertex dw, with e.symm = r dw!
  have hrung : ∀ d : G.Dart, p.SameCycle a d →
      ∃ dw : G.Dart, p.SameCycle b dw ∧ (r d).symm = r dw ∧
        Nat.card (G.neighborSet dw.fst) = 3 ∧ faceSize r (r dw) = 4 ∧ faceSize r (r (r dw)) = 4 := by
    intro d hd
    obtain ⟨hd3, hf4, hf4'⟩ := hall44_a d hd
    have hnot_Fa : (r d).snd ∉ Fa := no_4face_chord r hr hdeg hf hk ha d hd hd3 hf4
    have hin_Fb : (r d).snd ∈ Fb := by
      rcases Finset.mem_union.mp (hall_mem (r d).snd) with h | h
      · exact absurd h hnot_Fa
      · exact h
    obtain ⟨dw, hdw_f, hdw_fst⟩ := Finset.mem_image.mp hin_Fb
    have hdw := (Finset.mem_filter.mp hdw_f).2
    have hes_fst : (r d).symm.fst = dw.fst := hdw_fst.symm
    have hes4 : faceSize r (r d).symm = 4 := by rw [← faceSize_rot_eq_symm]; exact hf4'
    have hres4 : faceSize r (r (r d).symm) = 4 := by
      have := faceSize_rot_eq_symm r (r d).symm; simpa [hf4] using this
    have hes_ne_dw : (r d).symm ≠ dw := by
      intro h; rw [h] at hes4; have := faceSize_congr r hdw; omega
    have hes_ne_inv : (r d).symm ≠ r⁻¹ dw := by
      intro h
      have h1 : r d = p⁻¹ dw := by rw [faceSuccessor_inv_eq, ← h, SimpleGraph.Dart.symm_symm]
      have hsc : p.SameCycle b (r d) := hdw.trans (by rw [h1]; exact perm_sameCycle_inv p _)
      have := faceSize_congr r hsc; omega
    -- Both e.symm and r e.symm have size 4, so dw must be [4, 4, m]!
    have hdw44 : Nat.card (G.neighborSet dw.fst) = 3 ∧ faceSize r (r dw) = 4 ∧ faceSize r (r (r dw)) = 4 := by
      rcases htype_b dw hdw with ⟨h3, h36 | h63 | h44⟩ | ⟨h4, h1, h2, h3⟩
      · exfalso
        have hmem : (r d).symm ∈ Finset.univ.filter (fun x : G.Dart => x.fst = dw.fst) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hes_fst⟩
        rw [darts_at_eq_orbit r hr dw, h3] at hmem
        simp only [Finset.mem_image, Finset.mem_range] at hmem
        obtain ⟨t, ht, hteq⟩ := hmem
        interval_cases t
        · exact hes_ne_dw hteq.symm
        · simp only [Function.iterate_one] at hteq; rw [hteq] at h36; omega
        · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hteq; rw [hteq] at h36; omega
      · exfalso
        have hmem : (r d).symm ∈ Finset.univ.filter (fun x : G.Dart => x.fst = dw.fst) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hes_fst⟩
        rw [darts_at_eq_orbit r hr dw, h3] at hmem
        simp only [Finset.mem_image, Finset.mem_range] at hmem
        obtain ⟨t, ht, hteq⟩ := hmem
        interval_cases t
        · exact hes_ne_dw hteq.symm
        · simp only [Function.iterate_one] at hteq; rw [hteq] at h63; omega
        · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hteq; rw [hteq] at h63; omega
      · exact ⟨h3, h44.1, h44.2⟩
      · exfalso
        have hmem : (r d).symm ∈ Finset.univ.filter (fun x : G.Dart => x.fst = dw.fst) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hes_fst⟩
        rw [darts_at_eq_orbit r hr dw, h4] at hmem
        simp only [Finset.mem_image, Finset.mem_range] at hmem
        obtain ⟨t, ht, hteq⟩ := hmem
        interval_cases t
        · exact hes_ne_dw hteq.symm
        · simp only [Function.iterate_one] at hteq; rw [hteq] at h1; omega
        · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hteq; rw [hteq] at h2; omega
        · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hteq; rw [hteq] at h3; omega
    have hes_eq : (r d).symm = r dw := by
      have hmem : (r d).symm ∈ Finset.univ.filter (fun x : G.Dart => x.fst = dw.fst) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hes_fst⟩
      rw [darts_at_eq_orbit r hr dw, hdw44.1] at hmem
      simp only [Finset.mem_image, Finset.mem_range] at hmem
      obtain ⟨t, ht, hteq⟩ := hmem
      interval_cases t
      · exact absurd hteq.symm hes_ne_dw
      · simpa using hteq.symm
      · exfalso; apply hes_ne_inv
        have hinv := perm_inv_eq_iterate r dw
        rw [rot_minimalPeriod_eq_deg r hr dw, hdw44.1] at hinv
        simpa [hinv] using hteq.symm
    exact ⟨dw, hdw, hes_eq, hdw44⟩
  -- Tracing the 4-face at d shows: if (r d).symm = r dw, then (r (p d)).symm = r (p⁻¹ dw)!
  have hrung_step : ∀ d dw : G.Dart, p.SameCycle a d → p.SameCycle b dw → (r d).symm = r dw →
      (r (p d)).symm = r (p⁻¹ dw) := by
    intro d dw hd hdw hsym
    obtain ⟨hd3, hf4, _⟩ := hall44_a d hd
    obtain ⟨dw', hdw', hsym', hdw3', _, _⟩ := hrung d hd
    have hdw_eq : dw' = dw := r.injective (hsym'.symm.trans hsym)
    rw [hdw_eq] at hdw3'
    have hpe : p (r d) = (p⁻¹ dw).symm := by
      change r (r d).symm = _; rw [hsym, faceSuccessor_inv_eq]
      have hinv := perm_inv_eq_iterate r dw
      rw [rot_minimalPeriod_eq_deg r hr dw, hdw3'] at hinv
      simpa [Function.iterate_succ_apply'] using hinv.symm
    have hp4 : (p^[4]) (r d) = r d := by
      have hm := faceSize_eq_minimalPeriod r (r d); rw [hf4] at hm; rw [hm]; exact Function.iterate_minimalPeriod
    have hppp : p (p (p (r d))) = d.symm := by
      have h1 : p d.symm = r d := by simp [p]
      apply p.injective; rw [h1]; exact hp4
    have hpp : p (p (r d)) = r (p⁻¹ dw) := by rw [hpe]; simp [p]
    rw [hpp] at hppp
    -- Now r (r (p⁻¹ dw)).symm = p (r (p⁻¹ dw)) = d.symm = r⁻¹ (p d) = r (r (p d))!
    have hpd_deg3 : Nat.card (G.neighborSet (p d).fst) = 3 :=
      (hall44_a (p d) (hd.trans (Equiv.Perm.SameCycle.rfl.apply_right))).1
    have hinv := perm_inv_eq_iterate r (p d)
    rw [rot_minimalPeriod_eq_deg r hr (p d), hpd_deg3] at hinv
    have h2 : r⁻¹ (p d) = d.symm := by change r⁻¹ (r d.symm) = d.symm; simp
    have h3 : r (r (p⁻¹ dw)).symm = r (r (p d)) := by
      change p (r (p⁻¹ dw)) = r (r (p d))
      rw [hppp, ← h2, hinv]; simp [Function.iterate_succ_apply']
    have h4 := r.injective h3
    have h5 := congrArg SimpleGraph.Dart.symm h4
    simpa using h5.symm
  -- Pick base dart b₀ on Fb with (r a).symm = r b₀!
  obtain ⟨b₀, hb₀, hsym₀, _⟩ := hrung a Equiv.Perm.SameCycle.rfl
  have hiter : ∀ t : ℕ, (r ((p^[t]) a)).symm = r (((p⁻¹ : Equiv.Perm G.Dart)^[t]) b₀) := by
    intro t
    induction t with
    | zero => simpa using hsym₀
    | succ t iht =>
      have ht_sc : p.SameCycle a ((p^[t]) a) :=
        (perm_sameCycle_iff_exists_lt p a _).mpr ⟨t % k, hk_mp.symm ▸ Nat.mod_lt _ (by omega), by
          rw [perm_iterate_eq_iff_mod, hk_mp]; exact Nat.mod_mod _ _⟩
      have hbt_sc : p.SameCycle b (((p⁻¹ : Equiv.Perm G.Dart)^[t]) b₀) :=
        hb₀.trans (perm_sameCycle_inv_iterate p b₀ t)
      rw [Function.iterate_succ_apply' p, Function.iterate_succ_apply' (p⁻¹ : Equiv.Perm G.Dart)]
      exact hrung_step _ _ ht_sc hbt_sc iht
  -- Deduce m = k!
  have hpinv_k : ((p⁻¹ : Equiv.Perm G.Dart)^[k]) b₀ = b₀ := by
    apply r.injective
    rw [← hiter k, ← hk_mp, Function.iterate_minimalPeriod, hsym₀]
  have hmk : m = k := by
    have hm_le_k : m ≤ k := by
      have hper : Function.IsPeriodicPt (p⁻¹ : Equiv.Perm G.Dart) k b₀ := hpinv_k
      have hdvd : Function.minimalPeriod (p⁻¹ : Equiv.Perm G.Dart) b₀ ∣ k := Function.IsPeriodicPt.minimalPeriod_dvd hper
      have hmp_inv : Function.minimalPeriod (p⁻¹ : Equiv.Perm G.Dart) b₀ = m := by
        have h1 := (faceSize_congr r hb₀).symm
        rw [faceSize_eq_minimalPeriod] at h1
        rw [perm_minimalPeriod_inv, h1]
      rw [hmp_inv] at hdvd
      exact Nat.le_of_dvd (by omega) hdvd
    have hk_le_m : k ≤ m := by
      -- bot : Fin k → Fb is injective!
      have hcard_a : Fa.card = k := by
        rw [Finset.card_image_of_injOn (fun d₁ hd₁ d₂ hd₂ => large_face_fst_inj r hr hdeg hf hk ha
          (Finset.mem_filter.mp hd₁).2 (Finset.mem_filter.mp hd₂).2),
          perm_orbit_card_eq_minimalPeriod, hk_mp]
      have hcard_b : Fb.card = m := by
        rw [Finset.card_image_of_injOn (fun d₁ hd₁ d₂ hd₂ => large_face_fst_inj r hr hdeg hf hk hb
          (Finset.mem_filter.mp hd₁).2 (Finset.mem_filter.mp hd₂).2),
          perm_orbit_card_eq_minimalPeriod, hm_mp]
      have hinj : Function.Injective (fun i : Fin k => (((p⁻¹ : Equiv.Perm G.Dart)^[i.val]) b₀).fst) := by
        intro i j hij
        have hsc_i : p.SameCycle b (((p⁻¹ : Equiv.Perm G.Dart)^[i.val]) b₀) :=
          hb₀.trans (perm_sameCycle_inv_iterate p b₀ (i.val))
        have hsc_j : p.SameCycle b (((p⁻¹ : Equiv.Perm G.Dart)^[j.val]) b₀) :=
          hb₀.trans (perm_sameCycle_inv_iterate p b₀ (j.val))
        have hdart := large_face_fst_inj r hr hdeg hf hk hb hsc_i hsc_j hij
        have hr_eq : (r ((p^[i.val]) a)).symm = (r ((p^[j.val]) a)).symm := by
          rw [hiter i.val, hiter j.val, hdart]
        have hda := r.injective (SimpleGraph.Dart.symm_involutive.injective hr_eq)
        exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod (hk_mp.symm ▸ i.isLt) (hk_mp.symm ▸ j.isLt) hda)
      have hsub : Finset.univ.image (fun i : Fin k => (((p⁻¹ : Equiv.Perm G.Dart)^[i.val]) b₀).fst) ⊆ Fb := by
        intro v hv
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
        have hsc_i : p.SameCycle b (((p⁻¹ : Equiv.Perm G.Dart)^[i.val]) b₀) :=
          hb₀.trans (perm_sameCycle_inv_iterate p b₀ (i.val))
        exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsc_i⟩, rfl⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, hcard_b] at hle
      exact hle
    omega
  -- Build the explicit prism isomorphism (cycleGraph k).boxProd ⊤ ≃g G!
  have : NeZero k := ⟨by omega⟩
  let f : Fin k × Fin 2 → Fin n := fun x =>
    if x.2 = 0 then ((p^[x.1.val]) a).fst else (((p⁻¹ : Equiv.Perm G.Dart)^[x.1.val]) b₀).fst
  have hf_inj : Function.Injective f := by
    intro ⟨i, s⟩ ⟨j, t⟩ heq
    have hin_a : ∀ u : Fin k, ((p^[u.val]) a).fst ∈ Fa := fun u =>
      Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (perm_sameCycle_iff_exists_lt p a _).mpr ⟨u.val, hk_mp.symm ▸ u.isLt, rfl⟩⟩, rfl⟩
    have hin_b : ∀ u : Fin k, (((p⁻¹ : Equiv.Perm G.Dart)^[u.val]) b₀).fst ∈ Fb := fun u =>
      Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hb₀.trans (perm_sameCycle_inv_iterate p b₀ (u.val))⟩, rfl⟩
    fin_cases s <;> fin_cases t
    · simp only [f] at heq
      have hdart := large_face_fst_inj r hr hdeg hf hk ha
        ((perm_sameCycle_iff_exists_lt p a _).mpr ⟨i.val, hk_mp.symm ▸ i.isLt, rfl⟩)
        ((perm_sameCycle_iff_exists_lt p a _).mpr ⟨j.val, hk_mp.symm ▸ j.isLt, rfl⟩) heq
      exact Prod.ext (Fin.ext (Function.iterate_injOn_Iio_minimalPeriod (hk_mp.symm ▸ i.isLt) (hk_mp.symm ▸ j.isLt) hdart)) rfl
    · simp [f] at heq
      exact absurd (heq ▸ hin_b j) (Finset.disjoint_left.mp hdisj (hin_a i))
    · simp [f] at heq
      exact absurd (heq.symm ▸ hin_b i) (Finset.disjoint_left.mp hdisj (hin_a j))
    · simp [f] at heq
      have hsc_i : p.SameCycle b (((p⁻¹ : Equiv.Perm G.Dart)^[i.val]) b₀) :=
        hb₀.trans (perm_sameCycle_inv_iterate p b₀ (i.val))
      have hsc_j : p.SameCycle b (((p⁻¹ : Equiv.Perm G.Dart)^[j.val]) b₀) :=
        hb₀.trans (perm_sameCycle_inv_iterate p b₀ (j.val))
      have hdart := large_face_fst_inj r hr hdeg hf hk hb hsc_i hsc_j heq
      have hr_eq : (r ((p^[i.val]) a)).symm = (r ((p^[j.val]) a)).symm := by rw [hiter, hiter, hdart]
      have hda := r.injective (SimpleGraph.Dart.symm_involutive.injective hr_eq)
      exact Prod.ext (Fin.ext (Function.iterate_injOn_Iio_minimalPeriod (hk_mp.symm ▸ i.isLt) (hk_mp.symm ▸ j.isLt) hda)) rfl
  have hcard_n : Fintype.card (Fin k × Fin 2) = Fintype.card (Fin n) := by
    have hcard_a : Fa.card = k := by
      rw [Finset.card_image_of_injOn (fun d₁ hd₁ d₂ hd₂ => large_face_fst_inj r hr hdeg hf hk ha
        (Finset.mem_filter.mp hd₁).2 (Finset.mem_filter.mp hd₂).2),
        perm_orbit_card_eq_minimalPeriod, hk_mp]
    have hcard_b : Fb.card = m := by
      rw [Finset.card_image_of_injOn (fun d₁ hd₁ d₂ hd₂ => large_face_fst_inj r hr hdeg hf hk hb
        (Finset.mem_filter.mp hd₁).2 (Finset.mem_filter.mp hd₂).2),
        perm_orbit_card_eq_minimalPeriod, hm_mp]
    have hunion_card : (Fa ∪ Fb).card = n := by
      rw [show Fa ∪ Fb = Finset.univ by ext x; simp [hall_mem x]]; simp
    rw [Finset.card_union_of_disjoint hdisj, hcard_a, hcard_b, hmk] at hunion_card
    simp only [Fintype.card_prod, Fintype.card_fin]; omega
  let eqv : Fin k × Fin 2 ≃ Fin n := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_n⟩)
  -- Every vertex of G has degree 3!
  have hG_deg3 : ∀ v : Fin n, Nat.card (G.neighborSet v) = 3 := by
    intro v
    obtain ⟨⟨i, s⟩, rfl⟩ := eqv.surjective v
    fin_cases s
    · exact (hall44_a _ ((perm_sameCycle_iff_exists_lt p a _).mpr ⟨i.val, hk_mp.symm ▸ i.isLt, rfl⟩)).1
    · have hd := (perm_sameCycle_iff_exists_lt p a ((p^[i.val]) a)).mpr ⟨i.val, hk_mp.symm ▸ i.isLt, rfl⟩
      obtain ⟨dw, hdw, hsym, hdw3, _, _⟩ := hrung _ hd
      have heq : dw = ((p⁻¹ : Equiv.Perm G.Dart)^[i.val]) b₀ := r.injective (hsym.symm.trans (hiter i.val))
      simpa [eqv, f, heq] using hdw3
  -- Map edges of prism into G!
  have hmap : ∀ u v : Fin k × Fin 2,
      ((SimpleGraph.cycleGraph k).boxProd (⊤ : SimpleGraph (Fin 2))).Adj u v → G.Adj (eqv u) (eqv v) := by
    -- helper: (p^[(i+1).val]) a = p ((p^[i.val]) a)
    have hsucc_a : ∀ i : Fin k, (p^[(i + 1 : Fin k).val]) a = p ((p^[i.val]) a) := by
      intro i
      rw [← Function.iterate_succ_apply' p, perm_iterate_eq_iff_mod, hk_mp]
      have hval : (i + 1 : Fin k).val = (i.val + 1) % k := by
        change (i.val + (1 : Fin k).val) % k = (i.val + 1) % k
        rw [show (1 : Fin k).val = 1 from by change 1 % k = 1; exact Nat.mod_eq_of_lt (by omega)]
      rw [hval, Nat.mod_mod]
    have hsucc_b : ∀ i : Fin k, ((p⁻¹ : Equiv.Perm G.Dart)^[(i + 1 : Fin k).val]) b₀ = p⁻¹ (((p⁻¹ : Equiv.Perm G.Dart)^[i.val]) b₀) := by
      intro i
      have hmp_inv : Function.minimalPeriod (p⁻¹ : Equiv.Perm G.Dart) b₀ = k := by
        have h1 := (faceSize_congr r hb₀).symm
        rw [faceSize_eq_minimalPeriod] at h1
        rw [perm_minimalPeriod_inv, h1]; exact hmk
      rw [← Function.iterate_succ_apply' (p⁻¹ : Equiv.Perm G.Dart), perm_iterate_eq_iff_mod, hmp_inv]
      have hval : (i + 1 : Fin k).val = (i.val + 1) % k := by
        change (i.val + (1 : Fin k).val) % k = (i.val + 1) % k
        rw [show (1 : Fin k).val = 1 from by change 1 % k = 1; exact Nat.mod_eq_of_lt (by omega)]
      rw [hval, Nat.mod_mod]
    have hadj_a : ∀ i : Fin k, G.Adj ((p^[i.val]) a).fst ((p^[(i + 1 : Fin k).val]) a).fst := by
      intro i; rw [hsucc_a i, faceSuccessor_fst r hr]; exact ((p^[i.val]) a).adj
    have hadj_b : ∀ i : Fin k, G.Adj (((p⁻¹ : Equiv.Perm G.Dart)^[i.val]) b₀).fst (((p⁻¹ : Equiv.Perm G.Dart)^[(i + 1 : Fin k).val]) b₀).fst := by
      intro i; rw [hsucc_b i]
      have h1 : (((p⁻¹ : Equiv.Perm G.Dart)^[i.val]) b₀).fst = (p⁻¹ (((p⁻¹ : Equiv.Perm G.Dart)^[i.val]) b₀)).snd := by
        have := faceSuccessor_fst r hr (p⁻¹ (((p⁻¹ : Equiv.Perm G.Dart)^[i.val]) b₀))
        rw [show faceSuccessor r (p⁻¹ (((p⁻¹ : Equiv.Perm G.Dart)^[i.val]) b₀)) = ((p⁻¹ : Equiv.Perm G.Dart)^[i.val]) b₀ from p.apply_symm_apply _] at this
        exact this
      rw [h1]; exact (p⁻¹ (((p⁻¹ : Equiv.Perm G.Dart)^[i.val]) b₀)).adj.symm
    have hadj_rung : ∀ i : Fin k, G.Adj ((p^[i.val]) a).fst (((p⁻¹ : Equiv.Perm G.Dart)^[i.val]) b₀).fst := by
      intro i
      have h1 : (r ((p^[i.val]) a)).fst = ((p^[i.val]) a).fst := rot_fst r hr _
      have h2 : (r ((p^[i.val]) a)).snd = (((p⁻¹ : Equiv.Perm G.Dart)^[i.val]) b₀).fst := by
        change ((r ((p^[i.val]) a)).symm).fst = _
        rw [hiter i.val, rot_fst r hr]
      rw [← h1, ← h2]; exact (r ((p^[i.val]) a)).adj
    rintro ⟨i, s⟩ ⟨j, t⟩ (⟨hcyc, rfl⟩ | ⟨hne, rfl⟩)
    · rw [cycleGraph_adj_of_ge2 (by omega)] at hcyc
      rcases hcyc with h1 | h2
      · have hj : i = j + 1 := by rw [← h1]; abel
        subst hj
        fin_cases s
        · exact (hadj_a j).symm
        · exact (hadj_b j).symm
      · have hj : j = i + 1 := by rw [← h2]; abel
        subst hj
        fin_cases s
        · exact hadj_a i
        · exact hadj_b i
    · fin_cases s <;> fin_cases t
      · exact absurd rfl hne
      · exact hadj_rung i
      · exact (hadj_rung i).symm
      · exact absurd rfl hne
  have hiso : G ≃g (SimpleGraph.cycleGraph k).boxProd (⊤ : SimpleGraph (Fin 2)) :=
    (iso_of_regular_le eqv 3 (prism_deg (by omega)) hG_deg3 hmap).symm
  exact (hPCC.2.2.1 k (by omega)).1 ⟨hiso⟩

/-- Antiprism branch of `no_second_large_face`. -/
private lemma no_second_large_face_antiprism (hPCC : IsPCC G) (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    {a b : G.Dart} (ha : 42 ≤ faceSize r a) (hb : 42 ≤ faceSize r b)
    (hnd : ¬ (faceSuccessor r).SameCycle a b)
    (hall_mem : ∀ v : Fin n,
      v ∈ (Finset.univ.filter fun d : G.Dart => (faceSuccessor r).SameCycle a d).image (fun d : G.Dart => d.fst) ∪
          (Finset.univ.filter fun d : G.Dart => (faceSuccessor r).SameCycle b d).image (fun d : G.Dart => d.fst))
    (htype_b : ∀ d : G.Dart, (faceSuccessor r).SameCycle b d →
      (Nat.card (G.neighborSet d.fst) = 3 ∧
        ((faceSize r (r d) = 3 ∧ faceSize r (r (r d)) = 6) ∨
         (faceSize r (r d) = 6 ∧ faceSize r (r (r d)) = 3) ∨
         (faceSize r (r d) = 4 ∧ faceSize r (r (r d)) = 4))) ∨
      (Nat.card (G.neighborSet d.fst) = 4 ∧
        faceSize r (r d) = 3 ∧ faceSize r (r (r d)) = 3 ∧ faceSize r (r (r (r d))) = 3))
    (hall333_a : ∀ d : G.Dart, (faceSuccessor r).SameCycle a d →
      Nat.card (G.neighborSet d.fst) = 4 ∧ faceSize r (r d) = 3 ∧
      faceSize r (r (r d)) = 3 ∧ faceSize r (r (r (r d))) = 3) : False := by
  classical
  have hdeg := hPCC.2.1
  set p := faceSuccessor r
  set k := faceSize r a
  set m := faceSize r b
  set Fa := (Finset.univ.filter fun d : G.Dart => p.SameCycle a d).image (fun d : G.Dart => d.fst)
  set Fb := (Finset.univ.filter fun d : G.Dart => p.SameCycle b d).image (fun d : G.Dart => d.fst)
  have hdisj : Disjoint Fa Fb := large_faces_disjoint r hr hdeg hf hk ha hb hnd
  have hk_mp : Function.minimalPeriod p a = k := (faceSize_eq_minimalPeriod r a).symm
  have hm_mp : Function.minimalPeriod p b = m := (faceSize_eq_minimalPeriod r b).symm
  -- For each d on Fa, r d lands on Fb at a [3, 3, 3, m] vertex dw with (r d).symm = r dw
  -- and (r (p d)).symm = r (p⁻¹ dw)!
  have hbot_prop : ∀ d : G.Dart, p.SameCycle a d →
      ∃ dw : G.Dart, p.SameCycle b dw ∧ (r d).symm = r dw ∧
        Nat.card (G.neighborSet dw.fst) = 4 ∧ (r (p d)).symm = r (p⁻¹ dw) := by
    intro d hd
    obtain ⟨hd4, hf3_1, hf3_2, hf3_3⟩ := hall333_a d hd
    have he1_symm3 : faceSize r (r d).symm = 3 := by rw [← faceSize_rot_eq_symm]; exact hf3_2
    have hnot_Fa : (r d).snd ∉ Fa := fun hmem =>
      no_33_chord r hr hdeg hf hk ha (r d)
        (Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, (rot_fst r hr d).symm⟩)
        hmem hf3_1 he1_symm3
    have hin_Fb : (r d).snd ∈ Fb := by
      rcases Finset.mem_union.mp (hall_mem (r d).snd) with h | h
      · exact absurd h hnot_Fa
      · exact h
    obtain ⟨dw, hdw_f, hdw_fst⟩ := Finset.mem_image.mp hin_Fb
    have hdw := (Finset.mem_filter.mp hdw_f).2
    have hes_fst : (r d).symm.fst = dw.fst := hdw_fst.symm
    -- Both (r d).symm and r (r d).symm have size 3, so dw.fst has two 3-faces -> must be [3, 3, 3, m]!
    have hdw4 : Nat.card (G.neighborSet dw.fst) = 4 := by
      rcases htype_b dw hdw with ⟨h3, ⟨h36a, h36b⟩ | ⟨h63a, h63b⟩ | ⟨h44a, h44b⟩⟩ | ⟨h4, _⟩
      · -- dw has only ONE 3-face, but (r d).symm and r (r d).symm are TWO distinct darts at dw with size 3!
        exfalso
        have h1 : faceSize r (r d).symm = 3 := he1_symm3
        have h2 : faceSize r (r (r d).symm) = 3 := by
          have := faceSize_rot_eq_symm r (r d).symm; simpa [hf3_1] using this
        have hne : r (r d).symm ≠ (r d).symm := rot_ne_self r hr hdeg _
        have hmem1 : (r d).symm ∈ Finset.univ.filter (fun x : G.Dart => x.fst = dw.fst) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hes_fst⟩
        have hmem2 : r (r d).symm ∈ Finset.univ.filter (fun x : G.Dart => x.fst = dw.fst) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (rot_fst r hr _).trans hes_fst⟩
        rw [darts_at_eq_orbit r hr dw, h3] at hmem1 hmem2
        simp only [Finset.mem_image, Finset.mem_range] at hmem1 hmem2
        obtain ⟨t1, ht1, ht1e⟩ := hmem1
        obtain ⟨t2, ht2, ht2e⟩ := hmem2
        have hdw_sz : 42 ≤ faceSize r dw := by rwa [← faceSize_congr r hdw]
        interval_cases t1 <;> interval_cases t2
        all_goals simp only [Function.iterate_zero, Function.iterate_succ_apply', id_eq] at ht1e ht2e
        all_goals (try exact hne (ht2e.symm.trans ht1e))
        all_goals (try rw [← ht1e] at h1)
        all_goals (try rw [← ht2e] at h2)
        all_goals omega
      · exfalso
        have h1 : faceSize r (r d).symm = 3 := he1_symm3
        have h2 : faceSize r (r (r d).symm) = 3 := by
          have := faceSize_rot_eq_symm r (r d).symm; simpa [hf3_1] using this
        have hne : r (r d).symm ≠ (r d).symm := rot_ne_self r hr hdeg _
        have hmem1 : (r d).symm ∈ Finset.univ.filter (fun x : G.Dart => x.fst = dw.fst) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hes_fst⟩
        have hmem2 : r (r d).symm ∈ Finset.univ.filter (fun x : G.Dart => x.fst = dw.fst) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (rot_fst r hr _).trans hes_fst⟩
        rw [darts_at_eq_orbit r hr dw, h3] at hmem1 hmem2
        simp only [Finset.mem_image, Finset.mem_range] at hmem1 hmem2
        obtain ⟨t1, ht1, ht1e⟩ := hmem1
        obtain ⟨t2, ht2, ht2e⟩ := hmem2
        have hdw_sz : 42 ≤ faceSize r dw := by rwa [← faceSize_congr r hdw]
        interval_cases t1 <;> interval_cases t2
        all_goals simp only [Function.iterate_zero, Function.iterate_succ_apply', id_eq] at ht1e ht2e
        all_goals (try exact hne (ht2e.symm.trans ht1e))
        all_goals (try rw [← ht1e] at h1)
        all_goals (try rw [← ht2e] at h2)
        all_goals omega
      · exfalso
        have h1 : faceSize r (r d).symm = 3 := he1_symm3
        have hmem1 : (r d).symm ∈ Finset.univ.filter (fun x : G.Dart => x.fst = dw.fst) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hes_fst⟩
        rw [darts_at_eq_orbit r hr dw, h3] at hmem1
        simp only [Finset.mem_image, Finset.mem_range] at hmem1
        obtain ⟨t1, ht1, ht1e⟩ := hmem1
        have hdw_sz : 42 ≤ faceSize r dw := by rwa [← faceSize_congr r hdw]
        interval_cases t1
        all_goals simp [Function.iterate_succ_apply'] at ht1e
        all_goals (rw [← ht1e] at h1; omega)
      · exact h4
    -- Check the 3-face T_R = (d.symm, r d, p (r d)): p (p (r d)) = d.symm = r⁻¹ (p d) = r (r (r (p d)))!
    have hp3_1 : (p^[3]) (r d) = r d := by
      have hm := faceSize_eq_minimalPeriod r (r d); rw [hf3_1] at hm; rw [hm]; exact Function.iterate_minimalPeriod
    have hpp_1 : p (p (r d)) = d.symm := by
      have h1 : p d.symm = r d := by simp [p]
      apply p.injective; rw [h1]; exact hp3_1
    have hpd_sc := hd.trans (Equiv.Perm.SameCycle.rfl.apply_right)
    obtain ⟨hpd4, hpf3_1, hpf3_2, _⟩ := hall333_a (p d) hpd_sc
    have hprd_symm : (p (r d)).symm = r (r (p d)) := by
      apply r.injective
      have h1 : r (p (r d)).symm = d.symm := hpp_1
      have hinv := perm_inv_eq_iterate r (p d)
      rw [rot_minimalPeriod_eq_deg r hr (p d), hpd4] at hinv
      have h2 : r⁻¹ (p d) = d.symm := by change r⁻¹ (r d.symm) = d.symm; simp
      rw [h1, ← h2, hinv]; simp [Function.iterate_succ_apply']
    -- Now check (r d).symm ∈ {r dw, r (r dw)}!
    -- Rule out (r d).symm = r dw: if (r d).symm = r dw, then p (r d) = r (r dw), while
    -- p dw.symm = r dw = (r d).symm, so (dw.symm, (r d).symm, p (r d).symm) is the 3-face T_M!
    -- Actually p (r d).symm = r (r d) (leaves d.fst!), so (r (r d)).snd = (dw.symm).fst = (p dw).fst ∈ Fb,
    -- wait: p (r d) = r (r dw) has .snd = (p d).fst ∈ Fa, AND r (p (r d)) = r⁻¹ dw = (p⁻¹ dw).symm,
    -- so in T_M' = ((p (r d)).symm, ..., ...) wait: let's check BOTH sides of p (r d)!
    -- (p (r d)).symm = r (r (p d))! So faceSize r (p (r d)).symm = faceSize r (r (r (p d))) = 3,
    -- AND faceSize r (r (p (r d))) = faceSize r (p (r d)).symm = 3!
    -- If (r d).symm = r dw, then p (r d) = r (r dw), so r (p (r d)) = r (r (r dw)) = r⁻¹ dw = (p⁻¹ dw).symm!
    -- Wait: faceSize r (r⁻¹ dw) = 3, AND r⁻¹ dw = (p⁻¹ dw).symm leaves dw.fst, while p (r (r (p d)))
    -- has fst = (r (r (p d))).snd = (p (r d)).fst = dw.fst? NO!
    -- Look at (r d).symm: it leaves dw.fst. It CANNOT be dw (size ≥ 42) and CANNOT be r⁻¹ dw (whose symm is p⁻¹ dw, size ≥ 42).
    -- So (r d).symm = r dw OR (r d).symm = r (r dw)!
    have hes_cases : (r d).symm = r dw ∨ (r d).symm = r (r dw) := by
      have hne_dw : (r d).symm ≠ dw := by intro h; rw [h] at he1_symm3; have := faceSize_congr r hdw; omega
      have hne_inv : (r d).symm ≠ r⁻¹ dw := by
        intro h
        have h1 : r d = p⁻¹ dw := by rw [faceSuccessor_inv_eq, ← h, SimpleGraph.Dart.symm_symm]
        have hsc : p.SameCycle b (r d) := hdw.trans (by rw [h1]; exact perm_sameCycle_inv p _)
        have := faceSize_congr r hsc; omega
      have hmem : (r d).symm ∈ Finset.univ.filter (fun x : G.Dart => x.fst = dw.fst) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hes_fst⟩
      rw [darts_at_eq_orbit r hr dw, hdw4] at hmem
      simp only [Finset.mem_image, Finset.mem_range] at hmem
      obtain ⟨t, ht, hteq⟩ := hmem
      interval_cases t
      · exact absurd hteq.symm hne_dw
      · left; simpa using hteq.symm
      · right; simpa [Function.iterate_succ_apply'] using hteq.symm
      · exfalso; apply hne_inv
        have hinv := perm_inv_eq_iterate r dw
        rw [rot_minimalPeriod_eq_deg r hr dw, hdw4] at hinv
        simpa [hinv] using hteq.symm
    have hdw_inv : r (r (r dw)) = (p⁻¹ dw).symm := by
      have hinv := perm_inv_eq_iterate r dw
      rw [rot_minimalPeriod_eq_deg r hr dw, hdw4] at hinv
      rw [faceSuccessor_inv_eq, SimpleGraph.Dart.symm_symm]
      simpa [Function.iterate_succ_apply'] using hinv.symm
    have hes_eq : (r d).symm = r dw := by
      rcases hes_cases with hok | hbad
      · exact hok
      · exfalso
        have hprd_eq : p (r d) = (p⁻¹ dw).symm := by
          change r (r d).symm = _; rw [hbad, hdw_inv]
        have hsnd_b : (p (r d)).snd ∈ Fb := by
          rw [hprd_eq]
          change (p⁻¹ dw).fst ∈ Fb
          exact Finset.mem_image.mpr ⟨p⁻¹ dw, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hdw.trans (perm_sameCycle_inv p _)⟩, rfl⟩
        have hsnd_a : (p (r d)).snd ∈ Fa := by
          rw [← faceSuccessor_fst r hr (p (r d)), hpp_1, show d.symm.fst = (p d).fst from (faceSuccessor_fst r hr d).symm]
          exact Finset.mem_image.mpr ⟨p d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpd_sc⟩, rfl⟩
        exact Finset.disjoint_left.mp hdisj hsnd_a hsnd_b
    have hstep : (r (p d)).symm = r (p⁻¹ dw) := by
      have hp_rrd : p (r (r (p d))) = (p⁻¹ dw).symm := by
        change r (r (r (p d))).symm = _
        rw [← hprd_symm, SimpleGraph.Dart.symm_symm]
        change r (r (r d).symm) = _
        rw [hes_eq, hdw_inv]
      have hp3_2 : (p^[3]) (r (r (p d))) = r (r (p d)) := by
        have hm := faceSize_eq_minimalPeriod r (r (r (p d)))
        rw [hpf3_2] at hm; rw [hm]; exact Function.iterate_minimalPeriod
      have hpp_2 : p (p (r (r (p d)))) = (r (p d)).symm := by
        have h1 : p (r (p d)).symm = r (r (p d)) := by simp [p]
        apply p.injective; rw [h1]; exact hp3_2
      rw [← hpp_2, hp_rrd]
      simp [p]
    exact ⟨dw, hdw, hes_eq, hdw4, hstep⟩
  -- Pick base dart b₀ on Fb with (r a).symm = r b₀ and induct around Fa!
  obtain ⟨b₀, hb₀, hsym₀, _, _⟩ := hbot_prop a Equiv.Perm.SameCycle.rfl
  have hiter : ∀ t : ℕ, (r ((p^[t]) a)).symm = r (((p⁻¹ : Equiv.Perm G.Dart)^[t]) b₀) := by
    intro t
    induction t with
    | zero => simpa using hsym₀
    | succ t iht =>
      have ht_sc : p.SameCycle a ((p^[t]) a) :=
        (perm_sameCycle_iff_exists_lt p a _).mpr ⟨t % k, hk_mp.symm ▸ Nat.mod_lt _ (by omega), by
          rw [perm_iterate_eq_iff_mod, hk_mp]; exact Nat.mod_mod _ _⟩
      obtain ⟨dw', _, hsym', _, hstep'⟩ := hbot_prop _ ht_sc
      have hdw_eq : dw' = ((p⁻¹ : Equiv.Perm G.Dart)^[t]) b₀ := r.injective (hsym'.symm.trans iht)
      subst hdw_eq
      rw [Function.iterate_succ_apply' p, Function.iterate_succ_apply' (p⁻¹ : Equiv.Perm G.Dart)]
      exact hstep'
  have hmp_inv_b0 : Function.minimalPeriod (p⁻¹ : Equiv.Perm G.Dart) b₀ = m := by
    have h1 := (faceSize_congr r hb₀).symm
    rw [faceSize_eq_minimalPeriod] at h1
    rw [perm_minimalPeriod_inv, h1]
  have hpinv_k : ((p⁻¹ : Equiv.Perm G.Dart)^[k]) b₀ = b₀ := by
    apply r.injective
    rw [← hiter k, ← hk_mp, Function.iterate_minimalPeriod, hsym₀]
  have hcard_a : Fa.card = k := by
    rw [Finset.card_image_of_injOn (fun d₁ hd₁ d₂ hd₂ => large_face_fst_inj r hr hdeg hf hk ha
      (Finset.mem_filter.mp hd₁).2 (Finset.mem_filter.mp hd₂).2),
      perm_orbit_card_eq_minimalPeriod, hk_mp]
  have hcard_b : Fb.card = m := by
    rw [Finset.card_image_of_injOn (fun d₁ hd₁ d₂ hd₂ => large_face_fst_inj r hr hdeg hf hk hb
      (Finset.mem_filter.mp hd₁).2 (Finset.mem_filter.mp hd₂).2),
      perm_orbit_card_eq_minimalPeriod, hm_mp]
  have hmk : m = k := by
    have hm_le_k : m ≤ k := by
      have hdvd : Function.minimalPeriod (p⁻¹ : Equiv.Perm G.Dart) b₀ ∣ k := Function.IsPeriodicPt.minimalPeriod_dvd hpinv_k
      rw [hmp_inv_b0] at hdvd
      exact Nat.le_of_dvd (by omega) hdvd
    have hk_le_m : k ≤ m := by
      have hinj : Function.Injective (fun i : Fin k => (((p⁻¹ : Equiv.Perm G.Dart)^[i.val]) b₀).fst) := by
        intro i j hij
        have hsc_i : p.SameCycle b (((p⁻¹ : Equiv.Perm G.Dart)^[i.val]) b₀) :=
          hb₀.trans (perm_sameCycle_inv_iterate p b₀ (i.val))
        have hsc_j : p.SameCycle b (((p⁻¹ : Equiv.Perm G.Dart)^[j.val]) b₀) :=
          hb₀.trans (perm_sameCycle_inv_iterate p b₀ (j.val))
        have hdart := large_face_fst_inj r hr hdeg hf hk hb hsc_i hsc_j hij
        have hr_eq : (r ((p^[i.val]) a)).symm = (r ((p^[j.val]) a)).symm := by rw [hiter, hiter, hdart]
        have hda := r.injective (SimpleGraph.Dart.symm_involutive.injective hr_eq)
        exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod (hk_mp.symm ▸ i.isLt) (hk_mp.symm ▸ j.isLt) hda)
      have hsub : Finset.univ.image (fun i : Fin k => (((p⁻¹ : Equiv.Perm G.Dart)^[i.val]) b₀).fst) ⊆ Fb := by
        intro v hv
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
        have hsc_i : p.SameCycle b (((p⁻¹ : Equiv.Perm G.Dart)^[i.val]) b₀) :=
          hb₀.trans (perm_sameCycle_inv_iterate p b₀ (i.val))
        exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsc_i⟩, rfl⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, hcard_b] at hle
      exact hle
    omega
  -- Build the explicit antiprism isomorphism antiprismGraph k ≃g G!
  have : NeZero (2 * k) := ⟨by omega⟩
  let f : Fin (2 * k) → Fin n := fun x =>
    if x.val % 2 = 0 then ((p^[x.val / 2]) a).fst else (((p⁻¹ : Equiv.Perm G.Dart)^[x.val / 2]) b₀).fst
  have hf_inj : Function.Injective f := by
    intro x y heq
    have hx2 : x.val / 2 < k := by omega
    have hy2 : y.val / 2 < k := by omega
    have hin_a : ∀ t < k, ((p^[t]) a).fst ∈ Fa := fun t ht =>
      Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (perm_sameCycle_iff_exists_lt p a _).mpr ⟨t, hk_mp.symm ▸ ht, rfl⟩⟩, rfl⟩
    have hin_b : ∀ t < k, (((p⁻¹ : Equiv.Perm G.Dart)^[t]) b₀).fst ∈ Fb := fun t _ =>
      Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hb₀.trans (perm_sameCycle_inv_iterate p b₀ (t))⟩, rfl⟩
    by_cases hx : x.val % 2 = 0 <;> by_cases hy : y.val % 2 = 0
    · simp only [f, hx, hy, ↓reduceIte] at heq
      have hdart := large_face_fst_inj r hr hdeg hf hk ha
        ((perm_sameCycle_iff_exists_lt p a _).mpr ⟨x.val / 2, hk_mp.symm ▸ hx2, rfl⟩)
        ((perm_sameCycle_iff_exists_lt p a _).mpr ⟨y.val / 2, hk_mp.symm ▸ hy2, rfl⟩) heq
      have hdiv := Function.iterate_injOn_Iio_minimalPeriod (hk_mp.symm ▸ hx2) (hk_mp.symm ▸ hy2) hdart
      exact Fin.ext (by omega)
    · simp only [f, hx, hy, ↓reduceIte] at heq
      exact absurd (heq ▸ hin_b (y.val / 2) hy2) (Finset.disjoint_left.mp hdisj (hin_a (x.val / 2) hx2))
    · simp only [f, hx, hy, ↓reduceIte] at heq
      exact absurd (heq.symm ▸ hin_b (x.val / 2) hx2) (Finset.disjoint_left.mp hdisj (hin_a (y.val / 2) hy2))
    · simp only [f, hx, hy, ↓reduceIte] at heq
      have hsc_x : p.SameCycle b (((p⁻¹ : Equiv.Perm G.Dart)^[x.val / 2]) b₀) :=
        hb₀.trans (perm_sameCycle_inv_iterate p b₀ (x.val / 2))
      have hsc_y : p.SameCycle b (((p⁻¹ : Equiv.Perm G.Dart)^[y.val / 2]) b₀) :=
        hb₀.trans (perm_sameCycle_inv_iterate p b₀ (y.val / 2))
      have hdart := large_face_fst_inj r hr hdeg hf hk hb hsc_x hsc_y heq
      have hr_eq : (r ((p^[x.val / 2]) a)).symm = (r ((p^[y.val / 2]) a)).symm := by rw [hiter, hiter, hdart]
      have hda := r.injective (SimpleGraph.Dart.symm_involutive.injective hr_eq)
      have hdiv := Function.iterate_injOn_Iio_minimalPeriod (hk_mp.symm ▸ hx2) (hk_mp.symm ▸ hy2) hda
      exact Fin.ext (by omega)
  have hcard_n : Fintype.card (Fin (2 * k)) = Fintype.card (Fin n) := by
    have hunion_card : (Fa ∪ Fb).card = n := by
      rw [show Fa ∪ Fb = Finset.univ by ext x; simp [hall_mem x]]; simp
    rw [Finset.card_union_of_disjoint hdisj, hcard_a, hcard_b, hmk] at hunion_card
    simp only [Fintype.card_fin]; omega
  let eqv : Fin (2 * k) ≃ Fin n :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_n⟩)
  have hG_deg4 : ∀ v : Fin n, Nat.card (G.neighborSet v) = 4 := by
    intro v
    obtain ⟨x, rfl⟩ := eqv.surjective v
    change Nat.card (G.neighborSet (f x)) = 4
    have hx2 : x.val / 2 < k := by omega
    have hd := (perm_sameCycle_iff_exists_lt p a ((p^[x.val / 2]) a)).mpr ⟨x.val / 2, hk_mp.symm ▸ hx2, rfl⟩
    by_cases hx : x.val % 2 = 0
    · simp only [f, hx, ↓reduceIte]
      exact (hall333_a _ hd).1
    · simp only [f, hx, ↓reduceIte]
      obtain ⟨dw, _, hsym, hdw4, _⟩ := hbot_prop _ hd
      have heq : dw = ((p⁻¹ : Equiv.Perm G.Dart)^[x.val / 2]) b₀ := r.injective (hsym.symm.trans (hiter (x.val / 2)))
      simpa [heq] using hdw4
  have hmap : ∀ u v : Fin (2 * k), (antiprismGraph k).Adj u v → G.Adj (eqv u) (eqv v) := by
    have hsucc_a : ∀ i : ℕ, (p^[(i + 1) % k]) a = p ((p^[i]) a) := by
      intro i
      rw [← Function.iterate_succ_apply' p, perm_iterate_eq_iff_mod, hk_mp, Nat.mod_mod]
    have hsucc_b : ∀ i : ℕ, ((p⁻¹ : Equiv.Perm G.Dart)^[(i + 1) % k]) b₀ = p⁻¹ (((p⁻¹ : Equiv.Perm G.Dart)^[i]) b₀) := by
      intro i
      rw [← Function.iterate_succ_apply' (p⁻¹ : Equiv.Perm G.Dart), perm_iterate_eq_iff_mod, hmp_inv_b0, hmk, Nat.mod_mod]
    have hadj_a : ∀ i : ℕ, G.Adj ((p^[i]) a).fst ((p^[(i + 1) % k]) a).fst := by
      intro i; rw [hsucc_a i, faceSuccessor_fst r hr]; exact ((p^[i]) a).adj
    have hadj_b : ∀ i : ℕ, G.Adj (((p⁻¹ : Equiv.Perm G.Dart)^[i]) b₀).fst (((p⁻¹ : Equiv.Perm G.Dart)^[(i + 1) % k]) b₀).fst := by
      intro i; rw [hsucc_b i]
      have h1 : (((p⁻¹ : Equiv.Perm G.Dart)^[i]) b₀).fst = (p⁻¹ (((p⁻¹ : Equiv.Perm G.Dart)^[i]) b₀)).snd := by
        have := faceSuccessor_fst r hr (p⁻¹ (((p⁻¹ : Equiv.Perm G.Dart)^[i]) b₀))
        rw [show faceSuccessor r (p⁻¹ (((p⁻¹ : Equiv.Perm G.Dart)^[i]) b₀)) = ((p⁻¹ : Equiv.Perm G.Dart)^[i]) b₀ from p.apply_symm_apply _] at this
        exact this
      rw [h1]; exact (p⁻¹ (((p⁻¹ : Equiv.Perm G.Dart)^[i]) b₀)).adj.symm
    have hadj_ab : ∀ i : ℕ, G.Adj ((p^[i]) a).fst (((p⁻¹ : Equiv.Perm G.Dart)^[i]) b₀).fst := by
      intro i
      have h1 : (r ((p^[i]) a)).fst = ((p^[i]) a).fst := rot_fst r hr _
      have h2 : (r ((p^[i]) a)).snd = (((p⁻¹ : Equiv.Perm G.Dart)^[i]) b₀).fst := by
        change ((r ((p^[i]) a)).symm).fst = _
        rw [hiter i, rot_fst r hr]
      rw [← h1, ← h2]; exact (r ((p^[i]) a)).adj
    have hadj_ba : ∀ i : ℕ, G.Adj (((p⁻¹ : Equiv.Perm G.Dart)^[i]) b₀).fst ((p^[(i + 1) % k]) a).fst := by
      intro i
      set d := (p^[i]) a
      have hd_sc : p.SameCycle a d :=
        (perm_sameCycle_iff_exists_lt p a d).mpr ⟨i % k, hk_mp.symm ▸ Nat.mod_lt _ (by omega), by
          rw [perm_iterate_eq_iff_mod, hk_mp]; exact Nat.mod_mod _ _⟩
      have hf3 : faceSize r (r d) = 3 := (hall333_a d hd_sc).2.1
      have hp3 : (p^[3]) (r d) = r d := by
        have hm := faceSize_eq_minimalPeriod r (r d); rw [hf3] at hm; rw [hm]; exact Function.iterate_minimalPeriod
      have hpp : p (p (r d)) = d.symm := by
        have h1 : p d.symm = r d := by simp [p]
        apply p.injective; rw [h1]; exact hp3
      have h1 : (p (r d)).fst = (((p⁻¹ : Equiv.Perm G.Dart)^[i]) b₀).fst := by
        rw [faceSuccessor_fst r hr]
        change ((r d).symm).fst = _
        rw [hiter i, rot_fst r hr]
      have h2 : (p (r d)).snd = ((p^[(i + 1) % k]) a).fst := by
        rw [← faceSuccessor_fst r hr (p (r d)), hpp, hsucc_a i]
        change d.symm.fst = (p d).fst
        rw [faceSuccessor_fst r hr d]; rfl
      rw [← h1, ← h2]; exact (p (r d)).adj
    have hval1 : (1 : Fin (2 * k)).val = 1 := by change 1 % (2 * k) = 1; exact Nat.mod_eq_of_lt (by omega)
    have hval2 : (2 : Fin (2 * k)).val = 2 := by change 2 % (2 * k) = 2; exact Nat.mod_eq_of_lt (by omega)
    have hstep1 : ∀ x : Fin (2 * k), G.Adj (f x) (f (x + 1)) := by
      intro x
      have hx1 : (x + 1).val = (x.val + 1) % (2 * k) := by
        change (x.val + (1 : Fin (2 * k)).val) % (2 * k) = _; rw [hval1]
      by_cases hx : x.val % 2 = 0
      · have hlt : x.val + 1 < 2 * k := by omega
        have hx1' : (x + 1).val = x.val + 1 := by rw [hx1, Nat.mod_eq_of_lt hlt]
        have hodd : (x + 1).val % 2 = 1 := by omega
        have hdiv : (x + 1).val / 2 = x.val / 2 := by omega
        simp only [f, hx, ↓reduceIte, hodd, Nat.one_ne_zero, hdiv]
        exact hadj_ab (x.val / 2)
      · by_cases hlt : x.val + 1 < 2 * k
        · have hx1' : (x + 1).val = x.val + 1 := by rw [hx1, Nat.mod_eq_of_lt hlt]
          have heven : (x + 1).val % 2 = 0 := by omega
          have hdiv : (x + 1).val / 2 = (x.val / 2 + 1) % k := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          simp only [f, hx, ↓reduceIte, heven, hdiv]
          exact hadj_ba (x.val / 2)
        · have htop : x.val + 1 = 2 * k := by omega
          have hx1' : (x + 1).val = 0 := by rw [hx1, htop, Nat.mod_self]
          have heven : (x + 1).val % 2 = 0 := by omega
          have hdiv : (x + 1).val / 2 = (x.val / 2 + 1) % k := by
            rw [show x.val / 2 + 1 = k by omega, Nat.mod_self, hx1']
          simp only [f, hx, ↓reduceIte, heven, hdiv]
          exact hadj_ba (x.val / 2)
    have hstep2 : ∀ x : Fin (2 * k), G.Adj (f x) (f (x + 2)) := by
      intro x
      have hx2 : (x + 2).val = (x.val + 2) % (2 * k) := by
        change (x.val + (2 : Fin (2 * k)).val) % (2 * k) = _; rw [hval2]
      by_cases hx : x.val % 2 = 0
      · by_cases hlt : x.val + 2 < 2 * k
        · have hx2' : (x + 2).val = x.val + 2 := by rw [hx2, Nat.mod_eq_of_lt hlt]
          have heven : (x + 2).val % 2 = 0 := by omega
          have hdiv : (x + 2).val / 2 = (x.val / 2 + 1) % k := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          simp only [f, hx, ↓reduceIte, heven, hdiv]
          exact hadj_a (x.val / 2)
        · have htop : x.val + 2 = 2 * k := by omega
          have hx2' : (x + 2).val = 0 := by rw [hx2, htop, Nat.mod_self]
          have heven : (x + 2).val % 2 = 0 := by omega
          have hdiv : (x + 2).val / 2 = (x.val / 2 + 1) % k := by
            rw [show x.val / 2 + 1 = k by omega, Nat.mod_self, hx2']
          simp only [f, hx, ↓reduceIte, heven, hdiv]
          exact hadj_a (x.val / 2)
      · by_cases hlt : x.val + 2 < 2 * k
        · have hx2' : (x + 2).val = x.val + 2 := by rw [hx2, Nat.mod_eq_of_lt hlt]
          have hodd : (x + 2).val % 2 = 1 := by omega
          have hdiv : (x + 2).val / 2 = (x.val / 2 + 1) % k := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          simp only [f, hx, ↓reduceIte, hodd, Nat.one_ne_zero, hdiv]
          exact hadj_b (x.val / 2)
        · have htop : x.val + 2 = 2 * k + 1 := by omega
          have hx2' : (x + 2).val = 1 := by
            rw [hx2, htop, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have hodd : (x + 2).val % 2 = 1 := by omega
          have hdiv : (x + 2).val / 2 = (x.val / 2 + 1) % k := by
            rw [show x.val / 2 + 1 = k by omega, Nat.mod_self, hx2']
          simp only [f, hx, ↓reduceIte, hodd, Nat.one_ne_zero, hdiv]
          exact hadj_b (x.val / 2)
    intro u v hadj
    rw [antiprismGraph, SimpleGraph.fromRel_adj] at hadj
    rcases hadj with ⟨hne, hle | hle⟩
    · have hnz : (v - u).val ≠ 0 := fun h0 => hne (sub_eq_zero.mp (Fin.ext h0)).symm
      have h12 : (v - u).val = 1 ∨ (v - u).val = 2 := by omega
      rcases h12 with h1 | h2
      · have hv : v = u + 1 := by
          have hsub : v - u = 1 := Fin.ext (by rw [h1, hval1])
          rw [← hsub]; abel
        subst hv; exact hstep1 u
      · have hv : v = u + 2 := by
          have hsub : v - u = 2 := Fin.ext (by rw [h2, hval2])
          rw [← hsub]; abel
        subst hv; exact hstep2 u
    · have hnz : (u - v).val ≠ 0 := fun h0 => hne (sub_eq_zero.mp (Fin.ext h0))
      have h12 : (u - v).val = 1 ∨ (u - v).val = 2 := by omega
      rcases h12 with h1 | h2
      · have hu : u = v + 1 := by
          have hsub : u - v = 1 := Fin.ext (by rw [h1, hval1])
          rw [← hsub]; abel
        subst hu; exact (hstep1 v).symm
      · have hu : u = v + 2 := by
          have hsub : u - v = 2 := Fin.ext (by rw [h2, hval2])
          rw [← hsub]; abel
        subst hu; exact (hstep2 v).symm
  have hiso : G ≃g antiprismGraph k :=
    (iso_of_regular_le eqv 4 (antiprism_deg (by omega)) hG_deg4 hmap).symm
  exact (hPCC.2.2.1 k (by omega)).2 ⟨hiso⟩

/-- If a second face `b` of size `≥ 42` exists alongside `a` (`k ≥ 106`), then `G` must be
    isomorphic to either a prism or an antiprism, contradicting `IsPCC G`. -/
private lemma no_second_large_face (hPCC : IsPCC G) (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    {a b : G.Dart} (ha : 42 ≤ faceSize r a) (hb : 42 ≤ faceSize r b)
    (hnd : ¬ (faceSuccessor r).SameCycle a b) : False := by
  classical
  have hdeg := hPCC.2.1
  set p := faceSuccessor r
  set k := faceSize r a
  set m := faceSize r b
  set Fa := (Finset.univ.filter fun d : G.Dart => p.SameCycle a d).image (fun d : G.Dart => d.fst)
  set Fb := (Finset.univ.filter fun d : G.Dart => p.SameCycle b d).image (fun d : G.Dart => d.fst)
  have hdisj : Disjoint Fa Fb := large_faces_disjoint r hr hdeg hf hk ha hb hnd
  have hsum_a : (1 : ℚ) ≤ ∑ v ∈ Fa, curvature r v := large_face_curv_ge_one r hr hdeg hf hk ha
  have hsum_b : (1 : ℚ) ≤ ∑ v ∈ Fb, curvature r v := large_face_curv_ge_one r hr hdeg hf hk hb
  have hgb : ∑ v : Fin n, curvature r v = 2 := gauss_bonnet r he
  have hunion_sum : ∑ v ∈ Fa ∪ Fb, curvature r v = (∑ v ∈ Fa, curvature r v) + ∑ v ∈ Fb, curvature r v :=
    Finset.sum_union hdisj
  -- Every vertex is in Fa ∪ Fb!
  have hall_mem : ∀ v : Fin n, v ∈ Fa ∪ Fb := by
    intro v
    by_contra hnv
    have hlt : ∑ w ∈ Fa ∪ Fb, curvature r w < ∑ w : Fin n, curvature r w := by
      have h1 : ∑ w ∈ Fa ∪ Fb, curvature r w + curvature r v ≤ ∑ w : Fin n, curvature r w := by
        rw [add_comm, ← Finset.sum_insert hnv]
        exact Finset.sum_le_univ_sum_of_nonneg fun w => (hk w).le
      linarith [hk v]
    linarith
  -- Every vertex on Fa has curvature = 1 / k, and every vertex on Fb has curvature = 1 / m!
  have hflat_a : ∀ d : G.Dart, p.SameCycle a d → curvature r d.fst = 1 / (k : ℚ) := by
    intro d hd
    have hge : ∀ x ∈ Finset.univ.filter (fun y : G.Dart => p.SameCycle a y),
        (1 / (k : ℚ)) ≤ curvature r x.fst := by
      intro x hx
      have hsc := (Finset.mem_filter.mp hx).2
      have hfs := faceSize_congr r hsc
      change 1 / (faceSize r a : ℚ) ≤ curvature r x.fst
      rw [hfs]; exact (large_face_vert_class r hr hdeg hf hk x (hfs ▸ ha)).2.1
    have hsum_eq : ∑ v ∈ Fa, curvature r v = 1 := by
      have : ∑ v ∈ Fa ∪ Fb, curvature r v = 2 := by
        rw [show Fa ∪ Fb = Finset.univ by ext x; simp [hall_mem x]]; exact hgb
      linarith
    have hsum_eq' : ∑ x ∈ Finset.univ.filter (fun y : G.Dart => p.SameCycle a y),
        (curvature r x.fst - 1 / (k : ℚ)) = 0 := by
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ x ∈ Finset.univ.filter (fun y : G.Dart => p.SameCycle a y), curvature r x.fst = 1 := by
        rw [← Finset.sum_image (fun d₁ hd₁ d₂ hd₂ => large_face_fst_inj r hr hdeg hf hk ha
          (Finset.mem_filter.mp hd₁).2 (Finset.mem_filter.mp hd₂).2)]
        exact hsum_eq
      have hcard : (Finset.univ.filter (fun y : G.Dart => p.SameCycle a y)).card = k := by
        change (Finset.univ.filter (fun y : G.Dart => p.SameCycle a y)).card = faceSize r a
        rw [faceSize_eq_minimalPeriod, ← perm_orbit_card_eq_minimalPeriod]
      rw [h1, Finset.sum_const, hcard, nsmul_eq_mul]
      have hpos : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
      rw [mul_one_div_cancel hpos.ne', sub_self]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun x hx => sub_nonneg.mpr (hge x hx)).mp hsum_eq'
      d (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
    linarith
  have hflat_b : ∀ d : G.Dart, p.SameCycle b d → curvature r d.fst = 1 / (m : ℚ) := by
    intro d hd
    have hge : ∀ x ∈ Finset.univ.filter (fun y : G.Dart => p.SameCycle b y),
        (1 / (m : ℚ)) ≤ curvature r x.fst := by
      intro x hx
      have hsc := (Finset.mem_filter.mp hx).2
      have hfs := faceSize_congr r hsc
      change 1 / (faceSize r b : ℚ) ≤ curvature r x.fst
      rw [hfs]; exact (large_face_vert_class r hr hdeg hf hk x (hfs ▸ hb)).2.1
    have hsum_eq : ∑ v ∈ Fb, curvature r v = 1 := by
      have : ∑ v ∈ Fa ∪ Fb, curvature r v = 2 := by
        rw [show Fa ∪ Fb = Finset.univ by ext x; simp [hall_mem x]]; exact hgb
      linarith
    have hsum_eq' : ∑ x ∈ Finset.univ.filter (fun y : G.Dart => p.SameCycle b y),
        (curvature r x.fst - 1 / (m : ℚ)) = 0 := by
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ x ∈ Finset.univ.filter (fun y : G.Dart => p.SameCycle b y), curvature r x.fst = 1 := by
        rw [← Finset.sum_image (fun d₁ hd₁ d₂ hd₂ => large_face_fst_inj r hr hdeg hf hk hb
          (Finset.mem_filter.mp hd₁).2 (Finset.mem_filter.mp hd₂).2)]
        exact hsum_eq
      have hcard : (Finset.univ.filter (fun y : G.Dart => p.SameCycle b y)).card = m := by
        change (Finset.univ.filter (fun y : G.Dart => p.SameCycle b y)).card = faceSize r b
        rw [faceSize_eq_minimalPeriod, ← perm_orbit_card_eq_minimalPeriod]
      rw [h1, Finset.sum_const, hcard, nsmul_eq_mul]
      have hpos : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
      rw [mul_one_div_cancel hpos.ne', sub_self]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun x hx => sub_nonneg.mpr (hge x hx)).mp hsum_eq'
      d (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
    linarith
  -- Helper: flat type on Fa (or Fb)
  have htype_a : ∀ d : G.Dart, p.SameCycle a d →
      (Nat.card (G.neighborSet d.fst) = 3 ∧
        ((faceSize r (r d) = 3 ∧ faceSize r (r (r d)) = 6) ∨
         (faceSize r (r d) = 6 ∧ faceSize r (r (r d)) = 3) ∨
         (faceSize r (r d) = 4 ∧ faceSize r (r (r d)) = 4))) ∨
      (Nat.card (G.neighborSet d.fst) = 4 ∧
        faceSize r (r d) = 3 ∧ faceSize r (r (r d)) = 3 ∧ faceSize r (r (r (r d))) = 3) := by
    intro d hd
    have hfs := faceSize_congr r hd
    have hc := hflat_a d hd
    rcases (large_face_vert_class r hr hdeg hf hk d (hfs ▸ ha)).2.2 with hbig | h3 | h4
    · rw [← hfs] at hbig; linarith
    · exact Or.inl h3
    · exact Or.inr h4
  have htype_b : ∀ d : G.Dart, p.SameCycle b d →
      (Nat.card (G.neighborSet d.fst) = 3 ∧
        ((faceSize r (r d) = 3 ∧ faceSize r (r (r d)) = 6) ∨
         (faceSize r (r d) = 6 ∧ faceSize r (r (r d)) = 3) ∨
         (faceSize r (r d) = 4 ∧ faceSize r (r (r d)) = 4))) ∨
      (Nat.card (G.neighborSet d.fst) = 4 ∧
        faceSize r (r d) = 3 ∧ faceSize r (r (r d)) = 3 ∧ faceSize r (r (r (r d))) = 3) := by
    intro d hd
    have hfs := faceSize_congr r hd
    have hc := hflat_b d hd
    rcases (large_face_vert_class r hr hdeg hf hk d (hfs ▸ hb)).2.2 with hbig | h3 | h4
    · rw [← hfs] at hbig; linarith
    · exact Or.inl h3
    · exact Or.inr h4
  -- Rule out [3, 6, k] on Fa!
  have hno36 : ∀ d : G.Dart, p.SameCycle a d →
      ¬ (Nat.card (G.neighborSet d.fst) = 3 ∧
        ((faceSize r (r d) = 3 ∧ faceSize r (r (r d)) = 6) ∨
         (faceSize r (r d) = 6 ∧ faceSize r (r (r d)) = 3))) := by
    intro d hd ⟨hd3, h36⟩
    set e := r d
    have hnot_Fa : e.snd ∉ Fa := no_36_chord r hr hdeg hf hk ha hd hd3 h36
    have hin_Fb : e.snd ∈ Fb := by
      rcases Finset.mem_union.mp (hall_mem e.snd) with h | h
      · exact absurd h hnot_Fa
      · exact h
    obtain ⟨dw, hdw_f, hdw_fst⟩ := Finset.mem_image.mp hin_Fb
    have hdw := (Finset.mem_filter.mp hdw_f).2
    have he_sides : (faceSize r e = 3 ∧ faceSize r e.symm = 6) ∨ (faceSize r e = 6 ∧ faceSize r e.symm = 3) := by
      rw [← faceSize_rot_eq_symm r e]; exact h36
    have hes_fst : e.symm.fst = dw.fst := hdw_fst.symm
    have hdw_size : 42 ≤ faceSize r dw := by rwa [← faceSize_congr r hdw]
    have hes_ne_dw : e.symm ≠ dw := by intro h; rw [h] at he_sides; omega
    have hes_ne_inv : e.symm ≠ r⁻¹ dw := by
      intro h
      have h1 : e = p⁻¹ dw := by rw [faceSuccessor_inv_eq, ← h, SimpleGraph.Dart.symm_symm]
      have hsc : p.SameCycle b e := hdw.trans (by rw [h1]; exact perm_sameCycle_inv p _)
      have : 42 ≤ faceSize r e := by rwa [← faceSize_congr r hsc]
      omega
    -- dw must have deg 3 (since e.symm or r e.symm has size 6!)
    have hdw_deg3 : Nat.card (G.neighborSet dw.fst) = 3 := by
      rcases htype_b dw hdw with ⟨h3, _⟩ | ⟨h4, h1, h2, h3⟩
      · exact h3
      · exfalso
        have hr_es : faceSize r (r e.symm) = faceSize r e := by
          have := faceSize_rot_eq_symm r e.symm; simpa using this
        have hmem1 : e.symm ∈ Finset.univ.filter (fun x : G.Dart => x.fst = dw.fst) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hes_fst⟩
        have hmem2 : r e.symm ∈ Finset.univ.filter (fun x : G.Dart => x.fst = dw.fst) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (rot_fst r hr e.symm).trans hes_fst⟩
        rw [darts_at_eq_orbit r hr dw, h4] at hmem1 hmem2
        simp only [Finset.mem_image, Finset.mem_range] at hmem1 hmem2
        obtain ⟨t1, ht1, h1eq⟩ := hmem1
        obtain ⟨t2, ht2, h2eq⟩ := hmem2
        have he_s3 : faceSize r e.symm = 3 := by
          interval_cases t1
          · exact absurd h1eq.symm hes_ne_dw
          · simp only [Function.iterate_one] at h1eq; simpa [h1eq] using h1
          · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at h1eq; simpa [h1eq] using h2
          · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at h1eq; simpa [h1eq] using h3
        have hne2 : r e.symm ≠ dw := by
          intro h; rw [h] at hr_es; omega
        have he_3 : faceSize r e = 3 := by
          rw [← hr_es]
          interval_cases t2
          · exact absurd h2eq.symm hne2
          · simp only [Function.iterate_one] at h2eq; simpa [h2eq] using h1
          · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at h2eq; simpa [h2eq] using h2
          · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at h2eq; simpa [h2eq] using h3
        omega
    have hes_eq : e.symm = r dw := by
      have hmem : e.symm ∈ Finset.univ.filter (fun x : G.Dart => x.fst = dw.fst) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hes_fst⟩
      rw [darts_at_eq_orbit r hr dw, hdw_deg3] at hmem
      simp only [Finset.mem_image, Finset.mem_range] at hmem
      obtain ⟨t, ht, ht_eq⟩ := hmem
      interval_cases t
      · exact absurd ht_eq.symm hes_ne_dw
      · simpa using ht_eq.symm
      · exfalso; apply hes_ne_inv
        have hinv := perm_inv_eq_iterate r dw
        rw [rot_minimalPeriod_eq_deg r hr dw, hdw_deg3] at hinv
        simpa [hinv] using ht_eq.symm
    -- Now the 3-face forces a vertex in Fa ∩ Fb!
    rcases he_sides with ⟨he3, _⟩ | ⟨_, hes3⟩
    · have hpe : p e = (p⁻¹ dw).symm := by
        change r e.symm = _; rw [hes_eq, faceSuccessor_inv_eq]
        have hinv := perm_inv_eq_iterate r dw
        rw [rot_minimalPeriod_eq_deg r hr dw, hdw_deg3] at hinv
        simpa [Function.iterate_succ_apply'] using hinv.symm
      have hp3 : (p^[3]) e = e := by
        have hm := faceSize_eq_minimalPeriod r e; rw [he3] at hm; rw [hm]; exact Function.iterate_minimalPeriod
      have hpp : p (p e) = d.symm := by
        have h1 : p d.symm = e := by simp [p, e]
        apply p.injective; rw [h1]; exact hp3
      have hv_eq : (p⁻¹ dw).fst = (p d).fst := by
        have h1 : (p (p e)).fst = (p e).snd := faceSuccessor_fst r hr (p e)
        rw [hpp] at h1
        have h2 : (p e).snd = (p⁻¹ dw).fst := by rw [hpe]; rfl
        rw [h2] at h1
        rw [faceSuccessor_fst r hr d]
        exact h1.symm
      have hin1 : (p d).fst ∈ Fa := Finset.mem_image.mpr
        ⟨p d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd.trans (Equiv.Perm.SameCycle.rfl.apply_right)⟩, rfl⟩
      have hin2 : (p⁻¹ dw).fst ∈ Fb := Finset.mem_image.mpr
        ⟨p⁻¹ dw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdw.trans (perm_sameCycle_inv p _)⟩, rfl⟩
      rw [hv_eq] at hin2
      exact Finset.disjoint_left.mp hdisj hin1 hin2
    · have hpes : p e.symm = (p⁻¹ d).symm := by
        change r e.symm.symm = _; rw [SimpleGraph.Dart.symm_symm, faceSuccessor_inv_eq]
        have hinv := perm_inv_eq_iterate r d
        rw [rot_minimalPeriod_eq_deg r hr d, hd3] at hinv
        simpa [e, Function.iterate_succ_apply'] using hinv.symm
      have hp3 : (p^[3]) e.symm = e.symm := by
        have hm := faceSize_eq_minimalPeriod r e.symm; rw [hes3] at hm; rw [hm]; exact Function.iterate_minimalPeriod
      have hpp : p (p e.symm) = dw.symm := by
        have h1 : p dw.symm = e.symm := by simp [p, hes_eq]
        apply p.injective; rw [h1]; exact hp3
      have hv_eq : (p⁻¹ d).fst = (p dw).fst := by
        have h1 : (p (p e.symm)).fst = (p e.symm).snd := faceSuccessor_fst r hr (p e.symm)
        rw [hpp] at h1
        have h2 : (p e.symm).snd = (p⁻¹ d).fst := by rw [hpes]; rfl
        rw [h2] at h1
        rw [faceSuccessor_fst r hr dw]
        exact h1.symm
      have hin1 : (p⁻¹ d).fst ∈ Fa := Finset.mem_image.mpr
        ⟨p⁻¹ d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd.trans (perm_sameCycle_inv p _)⟩, rfl⟩
      have hin2 : (p dw).fst ∈ Fb := Finset.mem_image.mpr
        ⟨p dw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdw.trans (Equiv.Perm.SameCycle.rfl.apply_right)⟩, rfl⟩
      rw [hv_eq] at hin1
      exact Finset.disjoint_left.mp hdisj hin1 hin2
  -- Therefore every d on Fa is either [4,4,k] or [3,3,3,k]!
  have h2types_a : ∀ d : G.Dart, p.SameCycle a d →
      (Nat.card (G.neighborSet d.fst) = 3 ∧ faceSize r (r d) = 4 ∧ faceSize r (r (r d)) = 4) ∨
      (Nat.card (G.neighborSet d.fst) = 4 ∧ faceSize r (r d) = 3 ∧ faceSize r (r (r d)) = 3 ∧
        faceSize r (r (r (r d))) = 3) := by
    intro d hd
    rcases htype_a d hd with ⟨h3, h36 | h63 | h44⟩ | h4
    · exact absurd ⟨h3, Or.inl h36⟩ (hno36 d hd)
    · exact absurd ⟨h3, Or.inr h63⟩ (hno36 d hd)
    · exact Or.inl ⟨h3, h44.1, h44.2⟩
    · exact Or.inr h4
  -- Adjacent vertices on Fa have the same type (because d.symm = r⁻¹ (p d) has size 4 iff d is [4,4,k])!
  have hsame_next : ∀ d : G.Dart, p.SameCycle a d →
      (Nat.card (G.neighborSet d.fst) = 3 ↔ Nat.card (G.neighborSet (p d).fst) = 3) := by
    intro d hd
    have hpd := hd.trans (Equiv.Perm.SameCycle.rfl.apply_right)
    have hds_size : faceSize r d.symm = faceSize r (r d) := (faceSize_rot_eq_symm r d).symm
    have hds_inv : d.symm = r⁻¹ (p d) := by change d.symm = r⁻¹ (r d.symm); simp
    rcases h2types_a d hd with ⟨hd3, hf4, _⟩ | ⟨hd4, hf3, _, _⟩ <;>
    rcases h2types_a (p d) hpd with ⟨hpd3, hpf4, hpf4'⟩ | ⟨hpd4, hpf3, hpf3', hpf3''⟩
    · rw [hd3, hpd3]
    · exfalso
      have hinv := perm_inv_eq_iterate r (p d)
      rw [rot_minimalPeriod_eq_deg r hr (p d), hpd4] at hinv
      rw [hds_inv, hinv] at hds_size
      simp [Function.iterate_succ_apply'] at hds_size; omega
    · exfalso
      have hinv := perm_inv_eq_iterate r (p d)
      rw [rot_minimalPeriod_eq_deg r hr (p d), hpd3] at hinv
      rw [hds_inv, hinv] at hds_size
      simp [Function.iterate_succ_apply'] at hds_size; omega
    · rw [hd4, hpd4]
  have hall_same : ∀ d : G.Dart, p.SameCycle a d →
      Nat.card (G.neighborSet d.fst) = Nat.card (G.neighborSet a.fst) := by
    intro d hd
    obtain ⟨t, _, rfl⟩ := (perm_sameCycle_iff_exists_lt p a d).mp hd
    induction t with
    | zero => rfl
    | succ t iht =>
      have ht_sc : p.SameCycle a ((p^[t]) a) :=
        (perm_sameCycle_iff_exists_lt p a _).mpr ⟨t % Function.minimalPeriod p a,
          Nat.mod_lt _ (perm_minimalPeriod_pos p a), by
            rw [perm_iterate_eq_iff_mod]; exact Nat.mod_mod _ _⟩
      rw [Function.iterate_succ_apply']
      have hiff := hsame_next ((p^[t]) a) ht_sc
      rcases h2types_a ((p^[t]) a) ht_sc with ⟨h3, _⟩ | ⟨h4, _⟩
      · have h3' := hiff.mp h3; rw [h3', ← h3, iht (by omega) ht_sc]
      · have hne3 : Nat.card (G.neighborSet (p ((p^[t]) a)).fst) ≠ 3 := fun h => by
          have := hiff.mpr h; omega
        rcases h2types_a (p ((p^[t]) a)) (ht_sc.trans (Equiv.Perm.SameCycle.rfl.apply_right)) with ⟨h3', _⟩ | ⟨h4', _⟩
        · exact absurd h3' hne3
        · rw [h4', ← h4, iht (by omega) ht_sc]
  have hk_mp : Function.minimalPeriod p a = k := (faceSize_eq_minimalPeriod r a).symm
  have hm_mp : Function.minimalPeriod p b = m := (faceSize_eq_minimalPeriod r b).symm
  -- Split on whether all of Fa is [4,4,k] (Prism) or [3,3,3,k] (Antiprism)!
  rcases h2types_a a Equiv.Perm.SameCycle.rfl with ⟨ha3, _, _⟩ | ⟨ha4, _, _, _⟩
  · -- === PRISM CASE: every vertex on Fa is [4, 4, k] ===
    have hall44_a : ∀ d : G.Dart, p.SameCycle a d →
        Nat.card (G.neighborSet d.fst) = 3 ∧ faceSize r (r d) = 4 ∧ faceSize r (r (r d)) = 4 := by
      intro d hd
      have h3 := (hall_same d hd).trans ha3
      rcases h2types_a d hd with h | ⟨h4, _⟩
      · exact h
      · omega
    exact no_second_large_face_prism hPCC r hr hf hk ha hb hnd hall_mem htype_b hall44_a
  · -- === ANTIPRISM CASE: every vertex on Fa is [3, 3, 3, k] ===
    have hall333_a : ∀ d : G.Dart, p.SameCycle a d →
        Nat.card (G.neighborSet d.fst) = 4 ∧ faceSize r (r d) = 3 ∧
        faceSize r (r (r d)) = 3 ∧ faceSize r (r (r (r d))) = 3 := by
      intro d hd
      have h4 := (hall_same d hd).trans ha4
      rcases h2types_a d hd with ⟨h3, _⟩ | h
      · omega
      · exact h
    exact no_second_large_face_antiprism hPCC r hr hf hk ha hb hnd hall_mem htype_b hall333_a

end TwoLargeFaces

section Discharging

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- Discharging transfer weight across an edge whose two incident faces have sizes `s₁, s₂`. -/
private def edgeCharge (s₁ s₂ : ℕ) : ℚ :=
  if s₁ = 3 ∧ s₂ = 3 then 1 / 200
  else if (s₁ = 3 ∧ s₂ = 6) ∨ (s₁ = 6 ∧ s₂ = 3) then 1 / 105
  else if s₁ = 4 ∧ s₂ = 4 then 1 / 105
  else 0

private lemma edgeCharge_symm (s₁ s₂ : ℕ) : edgeCharge s₁ s₂ = edgeCharge s₂ s₁ := by
  unfold edgeCharge
  by_cases h1 : s₁ = 3 ∧ s₂ = 3
  · rcases h1 with ⟨rfl, rfl⟩; simp
  · by_cases h2 : (s₁ = 3 ∧ s₂ = 6) ∨ (s₁ = 6 ∧ s₂ = 3)
    · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · by_cases h3 : s₁ = 4 ∧ s₂ = 4
      · rcases h3 with ⟨rfl, rfl⟩; simp
      · have h1' : ¬ (s₂ = 3 ∧ s₁ = 3) := fun ⟨a, b⟩ => h1 ⟨b, a⟩
        have h2' : ¬ ((s₂ = 3 ∧ s₁ = 6) ∨ (s₂ = 6 ∧ s₁ = 3)) := by tauto
        have h3' : ¬ (s₂ = 4 ∧ s₁ = 4) := fun ⟨a, b⟩ => h3 ⟨b, a⟩
        simp [h1, h2, h3, h1', h2', h3']

private lemma edgeCharge_nonneg (s₁ s₂ : ℕ) : 0 ≤ edgeCharge s₁ s₂ := by
  unfold edgeCharge
  split_ifs <;> norm_num

private lemma edgeCharge_le_200_of_ne {s₁ s₂ : ℕ}
    (h36 : ¬ ((s₁ = 3 ∧ s₂ = 6) ∨ (s₁ = 6 ∧ s₂ = 3)))
    (h44 : ¬ (s₁ = 4 ∧ s₂ = 4)) : edgeCharge s₁ s₂ ≤ 1 / 200 := by
  unfold edgeCharge
  split_ifs <;> simp_all

private lemma edgeCharge_eq_zero_of_ne {s₁ s₂ : ℕ}
    (h33 : ¬ (s₁ = 3 ∧ s₂ = 3))
    (h36 : ¬ ((s₁ = 3 ∧ s₂ = 6) ∨ (s₁ = 6 ∧ s₂ = 3)))
    (h44 : ¬ (s₁ = 4 ∧ s₂ = 4)) : edgeCharge s₁ s₂ = 0 := by
  unfold edgeCharge
  simp [h33, h36, h44]

private lemma edgeCharge_sum3_sorted {a b c : ℕ}
    (ha : 3 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 41)
    (hpos : (0 : ℚ) < -1 / 2 + (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹) :
    edgeCharge a b + edgeCharge b c + edgeCharge c a ≤
      -1 / 2 + (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ := by
  have hc_inv : (1 : ℚ) / 41 ≤ (c : ℚ)⁻¹ := by
    rw [one_div]; exact inv_anti₀ (by exact_mod_cast (by omega : 0 < c)) (by exact_mod_cast hc)
  have hc_nn : (0 : ℚ) ≤ (c : ℚ)⁻¹ := by positivity
  have ha_le5 : a ≤ 5 := by
    by_contra! h6
    have ha' : (a : ℚ)⁻¹ ≤ 1 / 6 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast h6)
    have hb' : (b : ℚ)⁻¹ ≤ 1 / 6 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (by omega : 6 ≤ b))
    have hc' : (c : ℚ)⁻¹ ≤ 1 / 6 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (by omega : 6 ≤ c))
    linarith
  interval_cases a
  · by_cases hb7 : 7 ≤ b
    · have h1 : edgeCharge 3 b = 0 := edgeCharge_eq_zero_of_ne (by omega) (by omega) (by omega)
      have h2 : edgeCharge b c = 0 := edgeCharge_eq_zero_of_ne (by omega) (by omega) (by omega)
      have h3 : edgeCharge c 3 = 0 := edgeCharge_eq_zero_of_ne (by omega) (by omega) (by omega)
      rw [h1, h2, h3]; linarith
    · have hb_le6 : b ≤ 6 := by omega
      interval_cases b
      · by_cases hc3 : c = 3
        · subst hc3; unfold edgeCharge; norm_num
        · by_cases hc6 : c = 6
          · subst hc6; unfold edgeCharge; norm_num
          · have h1 : edgeCharge 3 3 = 1 / 200 := by unfold edgeCharge; norm_num
            have h2 : edgeCharge 3 c = 0 := edgeCharge_eq_zero_of_ne (by omega) (by omega) (by omega)
            have h3 : edgeCharge c 3 = 0 := edgeCharge_eq_zero_of_ne (by omega) (by omega) (by omega)
            rw [h1, h2, h3]; norm_num at *; linarith
      · by_cases hc4 : c = 4
        · subst hc4; unfold edgeCharge; norm_num
        · by_cases hc6 : c = 6
          · subst hc6; unfold edgeCharge; norm_num
          · have h1 : edgeCharge 3 4 = 0 := by unfold edgeCharge; norm_num
            have h2 : edgeCharge 4 c = 0 := edgeCharge_eq_zero_of_ne (by omega) (by omega) (by omega)
            have h3 : edgeCharge c 3 = 0 := edgeCharge_eq_zero_of_ne (by omega) (by omega) (by omega)
            rw [h1, h2, h3]; norm_num at *; linarith
      · by_cases hc6 : c = 6
        · subst hc6; unfold edgeCharge; norm_num
        · have h1 : edgeCharge 3 5 = 0 := by unfold edgeCharge; norm_num
          have h2 : edgeCharge 5 c = 0 := edgeCharge_eq_zero_of_ne (by omega) (by omega) (by omega)
          have h3 : edgeCharge c 3 = 0 := edgeCharge_eq_zero_of_ne (by omega) (by omega) (by omega)
          rw [h1, h2, h3]; norm_num at *; linarith
      · by_cases hc6 : c = 6
        · subst hc6; unfold edgeCharge; norm_num
        · have h1 : edgeCharge 3 6 = 1 / 105 := by unfold edgeCharge; norm_num
          have h2 : edgeCharge 6 c = 0 := edgeCharge_eq_zero_of_ne (by omega) (by omega) (by omega)
          have h3 : edgeCharge c 3 = 0 := edgeCharge_eq_zero_of_ne (by omega) (by omega) (by omega)
          rw [h1, h2, h3]; norm_num at *; linarith
  · by_cases hb4 : b = 4
    · subst hb4
      by_cases hc4 : c = 4
      · subst hc4; unfold edgeCharge; norm_num
      · have h1 : edgeCharge 4 4 = 1 / 105 := by unfold edgeCharge; norm_num
        have h2 : edgeCharge 4 c = 0 := edgeCharge_eq_zero_of_ne (by omega) (by omega) (by omega)
        have h3 : edgeCharge c 4 = 0 := edgeCharge_eq_zero_of_ne (by omega) (by omega) (by omega)
        rw [h1, h2, h3]; norm_num at *; linarith
    · have h1 : edgeCharge 4 b = 0 := edgeCharge_eq_zero_of_ne (by omega) (by omega) (by omega)
      have h2 : edgeCharge b c = 0 := edgeCharge_eq_zero_of_ne (by omega) (by omega) (by omega)
      have h3 : edgeCharge c 4 = 0 := edgeCharge_eq_zero_of_ne (by omega) (by omega) (by omega)
      rw [h1, h2, h3]; linarith
  · have h1 : edgeCharge 5 b = 0 := edgeCharge_eq_zero_of_ne (by omega) (by omega) (by omega)
    have h2 : edgeCharge b c = 0 := edgeCharge_eq_zero_of_ne (by omega) (by omega) (by omega)
    have h3 : edgeCharge c 5 = 0 := edgeCharge_eq_zero_of_ne (by omega) (by omega) (by omega)
    rw [h1, h2, h3]; linarith

private lemma edgeCharge_sum3 {a b c : ℕ}
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c)
    (ha' : a ≤ 41) (hb' : b ≤ 41) (hc' : c ≤ 41)
    (hpos : (0 : ℚ) < -1 / 2 + (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹) :
    edgeCharge a b + edgeCharge b c + edgeCharge c a ≤
      -1 / 2 + (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ := by
  have hswap12 : ∀ x y z, edgeCharge x y + edgeCharge y z + edgeCharge z x =
      edgeCharge y x + edgeCharge x z + edgeCharge z y := fun x y z => by
    rw [edgeCharge_symm x y, edgeCharge_symm y z, edgeCharge_symm z x]; ring
  have hrot : ∀ x y z, edgeCharge x y + edgeCharge y z + edgeCharge z x =
      edgeCharge y z + edgeCharge z x + edgeCharge x y := fun _ _ _ => by ring
  by_cases h1 : a ≤ b
  · by_cases h2 : b ≤ c
    · exact edgeCharge_sum3_sorted ha h1 h2 hc' hpos
    · by_cases h3 : a ≤ c
      · have := edgeCharge_sum3_sorted ha h3 (by omega) hb' (by linarith)
        rw [hrot a b c, hswap12 b c a]; linarith
      · have := edgeCharge_sum3_sorted hc (by omega) h1 hb' (by linarith)
        rw [hrot a b c, hrot b c a]; linarith
  · by_cases h2 : a ≤ c
    · have := edgeCharge_sum3_sorted hb (by omega) h2 hc' (by linarith)
      rw [hswap12 a b c]; linarith
    · by_cases h3 : b ≤ c
      · have := edgeCharge_sum3_sorted hb h3 (by omega) ha' (by linarith)
        rw [hrot a b c]; linarith
      · have := edgeCharge_sum3_sorted (a := c) (b := b) (c := a) hc (by omega) (by omega) ha' (by linarith)
        rw [hrot a b c, hrot b c a, hswap12 c a b]; linarith

private lemma edgeCharge_sum4_rot {a b c d : ℕ}
    (hb : 3 ≤ b) (hc : 3 ≤ c) (hd : 3 ≤ d)
    (h6 : a = 6)
    (hpos : (0 : ℚ) < -1 + (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ + (d : ℚ)⁻¹) :
    edgeCharge a b + edgeCharge b c + edgeCharge c d + edgeCharge d a ≤
      -1 + (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ + (d : ℚ)⁻¹ := by
  subst h6
  have hinv_le : ∀ x : ℕ, 4 ≤ x → (x : ℚ)⁻¹ ≤ 1 / 4 := fun x hx => by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hx)
  have hinv3 : ∀ x : ℕ, 3 ≤ x → (x : ℚ)⁻¹ ≤ 1 / 3 := fun x hx => by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hx)
  have htwo3 : (b = 3 ∧ c = 3) ∨ (c = 3 ∧ d = 3) ∨ (b = 3 ∧ d = 3) := by
    by_contra hnot
    push Not at hnot
    by_cases hb3 : b = 3
    · have hc4 : 4 ≤ c := by have := hnot.1 hb3; omega
      have hd4 : 4 ≤ d := by have := hnot.2.2 hb3; omega
      have := hinv_le c hc4; have := hinv_le d hd4
      rw [hb3] at hpos; norm_num at hpos; linarith
    · have hb4 : 4 ≤ b := by omega
      by_cases hc3 : c = 3
      · have hd4 : 4 ≤ d := by have := hnot.2.1 hc3; omega
        have := hinv_le b hb4; have := hinv_le d hd4
        rw [hc3] at hpos; norm_num at hpos; linarith
      · have hc4 : 4 ≤ c := by omega
        have := hinv_le b hb4; have := hinv_le c hc4; have := hinv3 d hd
        norm_num at hpos; linarith
  rcases htwo3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hd5 : d ≤ 5 := by
      by_contra! h6
      have : (d : ℚ)⁻¹ ≤ 1 / 6 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast h6)
      norm_num at hpos; linarith
    interval_cases d <;> unfold edgeCharge <;> norm_num
  · have hb5 : b ≤ 5 := by
      by_contra! h6
      have : (b : ℚ)⁻¹ ≤ 1 / 6 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast h6)
      norm_num at hpos; linarith
    interval_cases b <;> unfold edgeCharge <;> norm_num
  · have hc5 : c ≤ 5 := by
      by_contra! h6
      have : (c : ℚ)⁻¹ ≤ 1 / 6 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast h6)
      norm_num at hpos; linarith
    interval_cases c <;> unfold edgeCharge <;> norm_num

private lemma edgeCharge_sum4_44 {a b c d : ℕ}
    (hc : 3 ≤ c) (hd : 3 ≤ d)
    (ha : a = 4) (hb : b = 4)
    (hpos : (0 : ℚ) < -1 + (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ + (d : ℚ)⁻¹) :
    edgeCharge a b + edgeCharge b c + edgeCharge c d + edgeCharge d a ≤
      -1 + (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ + (d : ℚ)⁻¹ := by
  subst ha; subst hb
  have h1 : c = 3 ∨ d = 3 := by
    by_contra hnot; push Not at hnot
    have hc4 : (c : ℚ)⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (by omega : 4 ≤ c))
    have hd4 : (d : ℚ)⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (by omega : 4 ≤ d))
    norm_num at hpos; linarith
  rcases h1 with rfl | rfl
  · have hd5 : d ≤ 5 := by
      by_contra! h6
      have : (d : ℚ)⁻¹ ≤ 1 / 6 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast h6)
      norm_num at hpos; linarith
    interval_cases d <;> unfold edgeCharge <;> norm_num
  · have hc5 : c ≤ 5 := by
      by_contra! h6
      have : (c : ℚ)⁻¹ ≤ 1 / 6 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast h6)
      norm_num at hpos; linarith
    interval_cases c <;> unfold edgeCharge <;> norm_num

private lemma edgeCharge_sum4 {a b c d : ℕ}
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) (hd : 3 ≤ d)
    (ha' : a ≤ 41) (hb' : b ≤ 41) (hc' : c ≤ 41) (hd' : d ≤ 41)
    (hpos : (0 : ℚ) < -1 + (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ + (d : ℚ)⁻¹) :
    edgeCharge a b + edgeCharge b c + edgeCharge c d + edgeCharge d a ≤
      -1 + (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ + (d : ℚ)⁻¹ := by
  by_cases ha6 : a = 6
  · exact edgeCharge_sum4_rot hb hc hd ha6 hpos
  by_cases hb6 : b = 6
  · have := edgeCharge_sum4_rot hc hd ha hb6 (by linarith); linarith
  by_cases hc6 : c = 6
  · have := edgeCharge_sum4_rot hd ha hb hc6 (by linarith); linarith
  by_cases hd6 : d = 6
  · have := edgeCharge_sum4_rot ha hb hc hd6 (by linarith); linarith
  by_cases hab4 : a = 4 ∧ b = 4
  · exact edgeCharge_sum4_44 hc hd hab4.1 hab4.2 hpos
  by_cases hbc4 : b = 4 ∧ c = 4
  · have := edgeCharge_sum4_44 hd ha hbc4.1 hbc4.2 (by linarith); linarith
  by_cases hcd4 : c = 4 ∧ d = 4
  · have := edgeCharge_sum4_44 ha hb hcd4.1 hcd4.2 (by linarith); linarith
  by_cases hda4 : d = 4 ∧ a = 4
  · have := edgeCharge_sum4_44 hb hc hda4.1 hda4.2 (by linarith); linarith
  have hec : ∀ x y, x ≠ 6 → y ≠ 6 → ¬ (x = 4 ∧ y = 4) →
      edgeCharge x y = if x = 3 ∧ y = 3 then 1 / 200 else 0 := by
    intro x y hx hy h44
    unfold edgeCharge
    by_cases h33 : x = 3 ∧ y = 3
    · simp [h33]
    · have h36 : ¬ ((x = 3 ∧ y = 6) ∨ (x = 6 ∧ y = 3)) := by omega
      simp [h33, h36, h44]
  rw [hec a b ha6 hb6 hab4, hec b c hb6 hc6 hbc4, hec c d hc6 hd6 hcd4, hec d a hd6 ha6 hda4]
  have htwo_ge : ∀ x y : ℕ, 4 ≤ x → 4 ≤ y →
      (0 : ℚ) < -1 + (3 : ℚ)⁻¹ + (3 : ℚ)⁻¹ + (x : ℚ)⁻¹ + (y : ℚ)⁻¹ →
      (1 : ℚ) / 200 ≤ -1 + (3 : ℚ)⁻¹ + (3 : ℚ)⁻¹ + (x : ℚ)⁻¹ + (y : ℚ)⁻¹ := by
    intro x y hx hy hp
    have hmin : x ≤ 5 ∨ y ≤ 5 := by
      by_contra hnot; push Not at hnot
      have hx' : (x : ℚ)⁻¹ ≤ 1 / 6 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hnot.1)
      have hy' : (y : ℚ)⁻¹ ≤ 1 / 6 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hnot.2)
      norm_num at hp; linarith
    rcases hmin with hx5 | hy5
    · interval_cases x
      · have hy11 : y ≤ 11 := by
          by_contra! h12
          have : (y : ℚ)⁻¹ ≤ 1 / 12 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast h12)
          norm_num at hp; linarith
        have : (1 : ℚ) / 11 ≤ (y : ℚ)⁻¹ := by
          rw [one_div]; exact inv_anti₀ (by exact_mod_cast (by omega : 0 < y)) (by exact_mod_cast hy11)
        norm_num at *; linarith
      · have hy7 : y ≤ 7 := by
          by_contra! h8
          have : (y : ℚ)⁻¹ ≤ 1 / 8 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast h8)
          norm_num at hp; linarith
        have : (1 : ℚ) / 7 ≤ (y : ℚ)⁻¹ := by
          rw [one_div]; exact inv_anti₀ (by exact_mod_cast (by omega : 0 < y)) (by exact_mod_cast hy7)
        norm_num at *; linarith
    · interval_cases y
      · have hx11 : x ≤ 11 := by
          by_contra! h12
          have : (x : ℚ)⁻¹ ≤ 1 / 12 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast h12)
          norm_num at hp; linarith
        have : (1 : ℚ) / 11 ≤ (x : ℚ)⁻¹ := by
          rw [one_div]; exact inv_anti₀ (by exact_mod_cast (by omega : 0 < x)) (by exact_mod_cast hx11)
        norm_num at *; linarith
      · have hx7 : x ≤ 7 := by
          by_contra! h8
          have : (x : ℚ)⁻¹ ≤ 1 / 8 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast h8)
          norm_num at hp; linarith
        have : (1 : ℚ) / 7 ≤ (x : ℚ)⁻¹ := by
          rw [one_div]; exact inv_anti₀ (by exact_mod_cast (by omega : 0 < x)) (by exact_mod_cast hx7)
        norm_num at *; linarith
  have hinv41 : ∀ x : ℕ, 3 ≤ x → x ≤ 41 → (1 : ℚ) / 41 ≤ (x : ℚ)⁻¹ := fun x hx1 hx2 => by
    rw [one_div]; exact inv_anti₀ (by exact_mod_cast (by omega : 0 < x)) (by exact_mod_cast hx2)
  by_cases ha3 : a = 3 <;> by_cases hb3 : b = 3 <;> by_cases hc3 : c = 3 <;> by_cases hd3 : d = 3
  · subst ha3; subst hb3; subst hc3; subst hd3; norm_num
  · subst ha3; subst hb3; subst hc3; simp [hd3]; have := hinv41 d hd hd'; norm_num; linarith
  · subst ha3; subst hb3; subst hd3; simp [hc3]; have := hinv41 c hc hc'; norm_num; linarith
  · subst ha3; subst hb3; simp [hc3, hd3]
    have := htwo_ge c d (by omega) (by omega) hpos; linarith
  · subst ha3; subst hc3; subst hd3; simp [hb3]; have := hinv41 b hb hb'; norm_num; linarith
  · subst ha3; subst hc3; simp [hb3, hd3]; linarith
  · subst ha3; subst hd3; simp [hb3, hc3]
    have := htwo_ge b c (by omega) (by omega) (by linarith); linarith
  · subst ha3; simp [hb3, hc3, hd3]; linarith
  · subst hb3; subst hc3; subst hd3; simp [ha3]; have := hinv41 a ha ha'; norm_num; linarith
  · subst hb3; subst hc3; simp [ha3, hd3]
    have := htwo_ge a d (by omega) (by omega) (by linarith); linarith
  · subst hb3; subst hd3; simp [ha3, hc3]; linarith
  · subst hb3; simp [ha3, hc3, hd3]; linarith
  · subst hc3; subst hd3; simp [ha3, hb3]
    have := htwo_ge a b (by omega) (by omega) (by linarith); linarith
  · subst hc3; simp [ha3, hb3, hd3]; linarith
  · subst hd3; simp [ha3, hb3, hc3]; linarith
  · simp [ha3, hb3, hc3, hd3]; linarith

private lemma edgeCharge_sum5 {a b c d e : ℕ}
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) (hd : 3 ≤ d) (he : 3 ≤ e)
    (hpos : (0 : ℚ) < -3 / 2 + (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ + (d : ℚ)⁻¹ + (e : ℚ)⁻¹) :
    edgeCharge a b + edgeCharge b c + edgeCharge c d + edgeCharge d e + edgeCharge e a ≤
      -3 / 2 + (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ + (d : ℚ)⁻¹ + (e : ℚ)⁻¹ := by
  have hinv3 : ∀ x : ℕ, 3 ≤ x → (x : ℚ)⁻¹ ≤ 1 / 3 := fun x hx => by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hx)
  have hinv4 : ∀ x : ℕ, 4 ≤ x → (x : ℚ)⁻¹ ≤ 1 / 4 := fun x hx => by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hx)
  have hle5 : ∀ x : ℕ, (x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e) → x ≤ 5 := by
    intro x hx
    by_contra! h6
    have hx' : (x : ℚ)⁻¹ ≤ 1 / 6 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast h6)
    have h1 := hinv3 a ha; have h2 := hinv3 b hb; have h3 := hinv3 c hc
    have h4 := hinv3 d hd; have h5 := hinv3 e he
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> linarith
  have ha5 : a ≤ 5 := hle5 a (Or.inl rfl)
  have hb5 : b ≤ 5 := hle5 b (Or.inr (Or.inl rfl))
  have hc5 : c ≤ 5 := hle5 c (Or.inr (Or.inr (Or.inl rfl)))
  have hd5 : d ≤ 5 := hle5 d (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have he5 : e ≤ 5 := hle5 e (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hno2 : ∀ x y : ℕ, ¬ (4 ≤ x ∧ 4 ≤ y ∧
      ((x = a ∧ y = b) ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = d) ∨ (x = d ∧ y = e) ∨ (x = e ∧ y = a))) := by
    rintro x y ⟨hx, hy, hxy⟩
    have hx' := hinv4 x hx; have hy' := hinv4 y hy
    have h1 := hinv3 a ha; have h2 := hinv3 b hb; have h3 := hinv3 c hc
    have h4 := hinv3 d hd; have h5 := hinv3 e he
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  have h200 : ∀ x y, x ≤ 5 → y ≤ 5 → ¬ (x = 4 ∧ y = 4) → edgeCharge x y ≤ 1 / 200 :=
    fun x y hx hy h44 => edgeCharge_le_200_of_ne (by omega) h44
  have hab := h200 a b ha5 hb5 (fun ⟨h1, h2⟩ => hno2 a b ⟨by omega, by omega, Or.inl ⟨rfl, rfl⟩⟩)
  have hbc := h200 b c hb5 hc5 (fun ⟨h1, h2⟩ => hno2 b c ⟨by omega, by omega, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
  have hcd := h200 c d hc5 hd5 (fun ⟨h1, h2⟩ => hno2 c d ⟨by omega, by omega, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)
  have hde := h200 d e hd5 he5 (fun ⟨h1, h2⟩ => hno2 d e ⟨by omega, by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩)
  have hea := h200 e a he5 ha5 (fun ⟨h1, h2⟩ => hno2 e a ⟨by omega, by omega, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩)
  have hge30 : (1 : ℚ) / 30 ≤ -3 / 2 + (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ + (d : ℚ)⁻¹ + (e : ℚ)⁻¹ := by
    have hinv5 : ∀ x : ℕ, 3 ≤ x → x ≤ 5 → (1 : ℚ) / 5 ≤ (x : ℚ)⁻¹ := fun x hx1 hx2 => by
      rw [one_div]; exact inv_anti₀ (by exact_mod_cast (by omega : 0 < x)) (by exact_mod_cast hx2)
    by_cases ha3 : a = 3
    · by_cases hb3 : b = 3
      · by_cases hc3 : c = 3
        · by_cases hd3 : d = 3
          · subst ha3; subst hb3; subst hc3; subst hd3; have := hinv5 e he he5; norm_num; linarith
          · have he3 : e = 3 := by
              by_contra hne; have := hinv4 d (by omega); have := hinv4 e (by omega)
              subst ha3; subst hb3; subst hc3; norm_num at hpos; linarith
            subst ha3; subst hb3; subst hc3; subst he3; have := hinv5 d hd hd5; norm_num; linarith
        · have hd3 : d = 3 := by
            by_contra hne; have := hinv4 c (by omega); have := hinv4 d (by omega); have := hinv3 e he
            subst ha3; subst hb3; norm_num at hpos; linarith
          have he3 : e = 3 := by
            by_contra hne; have := hinv4 c (by omega); have := hinv4 e (by omega); have := hinv3 d hd
            subst ha3; subst hb3; norm_num at hpos; linarith
          subst ha3; subst hb3; subst hd3; subst he3; have := hinv5 c hc hc5; norm_num; linarith
      · have hc3 : c = 3 := by
          by_contra hne; have := hinv4 b (by omega); have := hinv4 c (by omega); have := hinv3 d hd; have := hinv3 e he
          subst ha3; norm_num at hpos; linarith
        have hd3 : d = 3 := by
          by_contra hne; have := hinv4 b (by omega); have := hinv4 d (by omega); have := hinv3 c hc; have := hinv3 e he
          subst ha3; norm_num at hpos; linarith
        have he3 : e = 3 := by
          by_contra hne; have := hinv4 b (by omega); have := hinv4 e (by omega); have := hinv3 c hc; have := hinv3 d hd
          subst ha3; norm_num at hpos; linarith
        subst ha3; subst hc3; subst hd3; subst he3; have := hinv5 b hb hb5; norm_num; linarith
    · have hb3 : b = 3 := by
        by_contra hne; have := hinv4 a (by omega); have := hinv4 b (by omega)
        have := hinv3 c hc; have := hinv3 d hd; have := hinv3 e he; linarith
      have hc3 : c = 3 := by
        by_contra hne; have := hinv4 a (by omega); have := hinv4 c (by omega)
        have := hinv3 b hb; have := hinv3 d hd; have := hinv3 e he; linarith
      have hd3 : d = 3 := by
        by_contra hne; have := hinv4 a (by omega); have := hinv4 d (by omega)
        have := hinv3 b hb; have := hinv3 c hc; have := hinv3 e he; linarith
      have he3 : e = 3 := by
        by_contra hne; have := hinv4 a (by omega); have := hinv4 e (by omega)
        have := hinv3 b hb; have := hinv3 c hc; have := hinv3 d hd; linarith
      subst hb3; subst hc3; subst hd3; subst he3; have := hinv5 a ha ha5; norm_num; linarith
  linarith

/-- At every vertex `w` whose incident faces all have size `≤ 41`, the total outgoing
    `edgeCharge` across darts leaving `w` is at most `curvature r w`. -/
private lemma sum_edgeCharge_le_curvature (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hdeg : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (w : Fin n) (hle41 : ∀ e : G.Dart, e.fst = w → faceSize r e ≤ 41) :
    ∑ e ∈ Finset.univ.filter (fun x : G.Dart => x.fst = w),
      edgeCharge (faceSize r e) (faceSize r e.symm) ≤ curvature r w := by
  classical
  have hne : (Finset.univ.filter (fun x : G.Dart => x.fst = w)).Nonempty := by
    have hcard : 0 < (Finset.univ.filter (fun x : G.Dart => x.fst = w)).card := by
      rw [darts_card_eq_deg]; have := hdeg w; omega
    exact Finset.card_pos.mp hcard
  obtain ⟨e₀, he₀⟩ := hne
  have he₀_fst : e₀.fst = w := (Finset.mem_filter.mp he₀).2
  set deg := Nat.card (G.neighborSet w) with hdeg_def
  have hdeg_ge : 3 ≤ deg := hdeg w
  have hdeg_le : deg ≤ 5 := by
    have := deg_le_five r hr hf hk e₀; rwa [he₀_fst] at this
  have horb := darts_at_eq_orbit r hr e₀
  rw [he₀_fst, ← hdeg_def] at horb
  have hcurv := curvature_eq_orbit_sum r hr e₀
  rw [he₀_fst, ← hdeg_def] at hcurv
  have hinj : Set.InjOn (fun i : ℕ => (r^[i]) e₀) (Finset.range deg) := by
    intro i hi j hj hij
    rw [Finset.coe_range, Set.mem_Iio] at hi hj
    have hmp := rot_minimalPeriod_eq_deg r hr e₀
    rw [he₀_fst, ← hdeg_def] at hmp
    exact Function.iterate_injOn_Iio_minimalPeriod (hmp.symm ▸ hi) (hmp.symm ▸ hj) hij
  rw [horb, Finset.sum_image hinj]
  have hper : (r^[deg]) e₀ = e₀ := by
    have hmp := rot_minimalPeriod_eq_deg r hr e₀
    rw [he₀_fst, ← hdeg_def] at hmp; rw [← hmp]; exact Function.iterate_minimalPeriod
  have hfst_i : ∀ i : ℕ, ((r^[i]) e₀).fst = w := by
    intro i
    induction i with
    | zero => simpa using he₀_fst
    | succ i ih => rw [Function.iterate_succ_apply', rot_fst r hr, ih]
  have hsymm_next : ∀ i : ℕ, faceSize r ((r^[i]) e₀).symm = faceSize r ((r^[i + 1]) e₀) := by
    intro i
    rw [Function.iterate_succ_apply', faceSize_rot_eq_symm]
  have hpos := hk w
  rw [hcurv] at hpos ⊢
  have hdeg_cases : deg = 3 ∨ deg = 4 ∨ deg = 5 := by omega
  rcases hdeg_cases with h3 | h4 | h5
  · rw [h3] at hper hpos ⊢
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Function.iterate_zero, id_eq, Function.iterate_one] at hpos ⊢
    rw [show faceSize r e₀.symm = faceSize r (r e₀) from (faceSize_rot_eq_symm r e₀).symm,
      show faceSize r (r e₀).symm = faceSize r ((r^[2]) e₀) from by
        have := hsymm_next 1; simpa using this,
      show faceSize r ((r^[2]) e₀).symm = faceSize r e₀ from by
        have := hsymm_next 2; simpa [hper] using this]
    have hsum := edgeCharge_sum3 (hf e₀) (hf (r e₀)) (hf ((r^[2]) e₀))
      (hle41 e₀ (hfst_i 0)) (hle41 (r e₀) (hfst_i 1)) (hle41 ((r^[2]) e₀) (hfst_i 2)) (by linarith)
    linarith
  · rw [h4] at hper hpos ⊢
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Function.iterate_zero, id_eq, Function.iterate_one] at hpos ⊢
    rw [show faceSize r e₀.symm = faceSize r (r e₀) from (faceSize_rot_eq_symm r e₀).symm,
      show faceSize r (r e₀).symm = faceSize r ((r^[2]) e₀) from by
        have := hsymm_next 1; simpa using this,
      show faceSize r ((r^[2]) e₀).symm = faceSize r ((r^[3]) e₀) from hsymm_next 2,
      show faceSize r ((r^[3]) e₀).symm = faceSize r e₀ from by
        have := hsymm_next 3; simpa [hper] using this]
    have hsum := edgeCharge_sum4 (hf e₀) (hf (r e₀)) (hf ((r^[2]) e₀)) (hf ((r^[3]) e₀))
      (hle41 e₀ (hfst_i 0)) (hle41 (r e₀) (hfst_i 1))
      (hle41 ((r^[2]) e₀) (hfst_i 2)) (hle41 ((r^[3]) e₀) (hfst_i 3)) (by linarith)
    linarith
  · rw [h5] at hper hpos ⊢
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Function.iterate_zero, id_eq, Function.iterate_one] at hpos ⊢
    rw [show faceSize r e₀.symm = faceSize r (r e₀) from (faceSize_rot_eq_symm r e₀).symm,
      show faceSize r (r e₀).symm = faceSize r ((r^[2]) e₀) from by
        have := hsymm_next 1; simpa using this,
      show faceSize r ((r^[2]) e₀).symm = faceSize r ((r^[3]) e₀) from hsymm_next 2,
      show faceSize r ((r^[3]) e₀).symm = faceSize r ((r^[4]) e₀) from hsymm_next 3,
      show faceSize r ((r^[4]) e₀).symm = faceSize r e₀ from by
        have := hsymm_next 4; simpa [hper] using this]
    have hsum := edgeCharge_sum5 (hf e₀) (hf (r e₀)) (hf ((r^[2]) e₀)) (hf ((r^[3]) e₀)) (hf ((r^[4]) e₀)) (by linarith)
    linarith

/-- Main theorem: no planar positive-curvature graph (excluding prisms and antiprisms)
    has a face of size `k ≥ 106`. -/
private theorem no_face_ge_106 (hPCC : IsPCC G) (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (a : G.Dart) (ha106 : 106 ≤ faceSize r a) : False := by
  classical
  have hdeg := hPCC.2.1
  have ha42 : 42 ≤ faceSize r a := by omega
  set p := faceSuccessor r
  set k := faceSize r a
  set F_darts := Finset.univ.filter fun d : G.Dart => p.SameCycle a d
  set Fa := F_darts.image (fun d : G.Dart => d.fst)
  have hother_le41 : ∀ b : G.Dart, ¬ p.SameCycle a b → faceSize r b ≤ 41 := by
    intro b hnd
    by_contra! h42
    exact no_second_large_face hPCC r hr he hf hk ha42 h42 hnd
  have hout_le41 : ∀ w : Fin n, w ∉ Fa → ∀ e : G.Dart, e.fst = w → faceSize r e ≤ 41 := by
    intro w hnw e hew
    apply hother_le41
    intro hsc
    exact hnw (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsc⟩, hew⟩)
  let wgt : G.Dart → ℚ := fun e => edgeCharge (faceSize r e) (faceSize r e.symm)
  have hout_sum : ∑ e ∈ Finset.univ.filter (fun x : G.Dart => x.fst ∉ Fa), wgt e ≤
      ∑ w ∈ Faᶜ, curvature r w := by
    have hfib : ∑ e ∈ Finset.univ.filter (fun x : G.Dart => x.fst ∉ Fa), wgt e =
        ∑ w ∈ Faᶜ, ∑ e ∈ Finset.univ.filter (fun x : G.Dart => x.fst = w), wgt e := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_compl]
        exact ⟨fun h => ⟨e.fst, h, rfl⟩, fun ⟨w, hw, hew⟩ => hew ▸ hw⟩
      · intro w₁ _ w₂ _ hne
        exact Finset.disjoint_left.mpr fun e he1 he2 =>
          hne ((Finset.mem_filter.mp he1).2.symm.trans (Finset.mem_filter.mp he2).2)
    rw [hfib]
    exact Finset.sum_le_sum fun w hw => sum_edgeCharge_le_curvature r hr hdeg hf hk w
      (hout_le41 w (Finset.mem_compl.mp hw))
  let S : G.Dart → Finset G.Dart := fun d =>
    if Nat.card (G.neighborSet d.fst) = 3 ∧
        ((faceSize r (r d) = 3 ∧ faceSize r (r (r d)) = 6) ∨
         (faceSize r (r d) = 6 ∧ faceSize r (r (r d)) = 3) ∨
         (faceSize r (r d) = 4 ∧ faceSize r (r (r d)) = 4)) then {(r d).symm}
    else if Nat.card (G.neighborSet d.fst) = 4 then {(r d).symm, (r (r d)).symm}
    else ∅
  have hS_snd : ∀ d e : G.Dart, e ∈ S d → e.snd = d.fst := by
    intro d e heS
    dsimp only [S] at heS
    split_ifs at heS
    · simp only [Finset.mem_singleton] at heS
      subst heS; exact rot_fst r hr d
    · simp only [Finset.mem_insert, Finset.mem_singleton] at heS
      rcases heS with rfl | rfl
      · exact rot_fst r hr d
      · exact (rot_fst r hr (r d)).trans (rot_fst r hr d)
    · simp at heS
  have hS_disj : Set.PairwiseDisjoint (F_darts : Set G.Dart) S := by
    intro d₁ hd₁ d₂ hd₂ hne
    refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
    have hfst : d₁.fst = d₂.fst := (hS_snd d₁ e he1).symm.trans (hS_snd d₂ e he2)
    exact hne (large_face_fst_inj r hr hdeg hf hk ha42
      (Finset.mem_filter.mp hd₁).2 (Finset.mem_filter.mp hd₂).2 hfst)
  have hS_out : ∀ d ∈ F_darts, ∀ e ∈ S d, e ∈ Finset.univ.filter (fun x : G.Dart => x.fst ∉ Fa) := by
    intro d hd e heS
    have hd_sc : p.SameCycle a d := (Finset.mem_filter.mp hd).2
    have hd_sz : 42 ≤ faceSize r d := by rwa [← faceSize_congr r hd_sc]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [S] at heS
    split_ifs at heS with h3 h4
    · simp only [Finset.mem_singleton] at heS; subst heS
      change (r d).snd ∉ Fa
      rcases h3.2 with h36 | h63 | h44
      · exact no_36_chord r hr hdeg hf hk ha42 hd_sc h3.1 (Or.inl h36)
      · exact no_36_chord r hr hdeg hf hk ha42 hd_sc h3.1 (Or.inr h63)
      · exact no_4face_chord r hr hdeg hf hk ha42 d hd_sc h3.1 h44.1
    · simp only [Finset.mem_insert, Finset.mem_singleton] at heS
      have h333 : faceSize r (r d) = 3 ∧ faceSize r (r (r d)) = 3 ∧ faceSize r (r (r (r d))) = 3 := by
        have hcls := (large_face_vert_class r hr hdeg hf hk d hd_sz).2.2
        rcases hcls with hbig | ⟨h3', _⟩ | ⟨_, h1, h2, h3'⟩
        · exfalso
          have hc := curvature_eq_orbit_sum r hr d
          rw [h4] at hc
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
            Function.iterate_zero, id_eq, Function.iterate_one] at hc
          have hf1 : (faceSize r (r d) : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
          have hf2 : (faceSize r ((r^[2]) d) : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
          have hf3 : (faceSize r ((r^[3]) d) : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hf _)
          rw [one_div] at hbig; linarith
        · omega
        · exact ⟨h1, h2, h3'⟩
      have hd_in_Fa : d.fst ∈ Fa := Finset.mem_image.mpr ⟨d, hd, rfl⟩
      rcases heS with rfl | rfl
      · change (r d).snd ∉ Fa
        intro hmem
        exact no_33_chord r hr hdeg hf hk ha42 (r d)
          (by rw [rot_fst r hr d]; exact hd_in_Fa) hmem
          h333.1 (by rw [← faceSize_rot_eq_symm]; exact h333.2.1)
      · change (r (r d)).snd ∉ Fa
        intro hmem
        exact no_33_chord r hr hdeg hf hk ha42 (r (r d))
          (by rw [rot_fst r hr (r d), rot_fst r hr d]; exact hd_in_Fa) hmem
          h333.2.1 (by rw [← faceSize_rot_eq_symm]; exact h333.2.2)
    · simp at heS
  have hper_vert : ∀ d ∈ F_darts,
      (1 : ℚ) / 105 ≤ (curvature r d.fst - 1 / (k : ℚ)) + ∑ e ∈ S d, wgt e := by
    intro d hd
    have hd_sc : p.SameCycle a d := (Finset.mem_filter.mp hd).2
    have hfs : faceSize r d = k := (faceSize_congr r hd_sc).symm
    have hcls := large_face_vert_class r hr hdeg hf hk d (hfs ▸ ha42)
    have hcurv_ge : 1 / (k : ℚ) ≤ curvature r d.fst := hfs ▸ hcls.2.1
    rcases hcls.2.2 with hbig | hflat3 | hflat4
    · rw [hfs] at hbig
      have hsum_nn : 0 ≤ ∑ e ∈ S d, wgt e := Finset.sum_nonneg fun e _ => edgeCharge_nonneg _ _
      linarith
    · have hcond : Nat.card (G.neighborSet d.fst) = 3 ∧
          ((faceSize r (r d) = 3 ∧ faceSize r (r (r d)) = 6) ∨
           (faceSize r (r d) = 6 ∧ faceSize r (r (r d)) = 3) ∨
           (faceSize r (r d) = 4 ∧ faceSize r (r (r d)) = 4)) := hflat3
      have hSd : S d = {(r d).symm} := by dsimp only [S]; rw [if_pos hcond]
      rw [hSd, Finset.sum_singleton]
      have hw : wgt (r d).symm = 1 / 105 := by
        dsimp only [wgt]
        rw [SimpleGraph.Dart.symm_symm, ← faceSize_rot_eq_symm r (r d)]
        rcases hflat3.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; unfold edgeCharge; norm_num
        · rw [h1, h2]; unfold edgeCharge; norm_num
        · rw [h1, h2]; unfold edgeCharge; norm_num
      linarith
    · have hnot3 : ¬ (Nat.card (G.neighborSet d.fst) = 3 ∧
          ((faceSize r (r d) = 3 ∧ faceSize r (r (r d)) = 6) ∨
           (faceSize r (r d) = 6 ∧ faceSize r (r (r d)) = 3) ∨
           (faceSize r (r d) = 4 ∧ faceSize r (r (r d)) = 4))) := by
        intro h; omega
      have hSd : S d = {(r d).symm, (r (r d)).symm} := by dsimp only [S]; rw [if_neg hnot3, if_pos hflat4.1]
      have hne_pair : (r d).symm ≠ (r (r d)).symm := fun h =>
        rot_ne_self r hr hdeg (r d) (SimpleGraph.Dart.symm_involutive.injective h).symm
      rw [hSd, Finset.sum_pair hne_pair]
      have hw1 : wgt (r d).symm = 1 / 200 := by
        dsimp only [wgt]
        rw [SimpleGraph.Dart.symm_symm, ← faceSize_rot_eq_symm r (r d), hflat4.2.1, hflat4.2.2.1]
        unfold edgeCharge; norm_num
      have hw2 : wgt (r (r d)).symm = 1 / 200 := by
        dsimp only [wgt]
        rw [SimpleGraph.Dart.symm_symm, ← faceSize_rot_eq_symm r (r (r d)), hflat4.2.2.1, hflat4.2.2.2]
        unfold edgeCharge; norm_num
      linarith
  have hF_card : F_darts.card = k := by
    change F_darts.card = faceSize r a
    rw [faceSize_eq_minimalPeriod, ← perm_orbit_card_eq_minimalPeriod]
  have hsum_step : (k : ℚ) * (1 / 105) ≤
      (∑ d ∈ F_darts, (curvature r d.fst - 1 / (k : ℚ))) + ∑ d ∈ F_darts, ∑ e ∈ S d, wgt e := by
    rw [← Finset.sum_add_distrib]
    calc (k : ℚ) * (1 / 105) = ∑ _d ∈ F_darts, ((1 : ℚ) / 105) := by
            rw [Finset.sum_const, hF_card, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hper_vert
  have hsum_curv_Fa : ∑ d ∈ F_darts, (curvature r d.fst - 1 / (k : ℚ)) =
      (∑ v ∈ Fa, curvature r v) - 1 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hF_card, nsmul_eq_mul]
    have h1 : ∑ d ∈ F_darts, curvature r d.fst = ∑ v ∈ Fa, curvature r v := by
      rw [Finset.sum_image]
      intro d₁ hd₁ d₂ hd₂ heq
      exact large_face_fst_inj r hr hdeg hf hk ha42
        (Finset.mem_filter.mp hd₁).2 (Finset.mem_filter.mp hd₂).2 heq
    rw [h1]
    have hkpos : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
    field_simp [hkpos.ne']
  have hsum_S_le : ∑ d ∈ F_darts, ∑ e ∈ S d, wgt e ≤
      ∑ e ∈ Finset.univ.filter (fun x : G.Dart => x.fst ∉ Fa), wgt e := by
    rw [← Finset.sum_biUnion hS_disj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => edgeCharge_nonneg _ _)
    intro e he
    obtain ⟨d, hd, heS⟩ := Finset.mem_biUnion.mp he
    exact hS_out d hd e heS
  have hgb : (∑ v ∈ Fa, curvature r v) + ∑ w ∈ Faᶜ, curvature r w = 2 := by
    rw [Finset.sum_add_sum_compl, gauss_bonnet r he]
  have hk106 : (106 : ℚ) ≤ k := by exact_mod_cast ha106
  linarith

end Discharging

end PCCLargeFace

/-- Proof of `opg-what-is-the-largest-graph-of-positive-curvature.R2.H3.R1.H2`. -/
theorem OMA.solution : OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R1.H2 := by
  intro n G hPCC _hn r hr he hf hk ⟨a, ha⟩
  classical
  exact PCCLargeFace.no_face_ge_106 hPCC r hr he hf hk a ha
