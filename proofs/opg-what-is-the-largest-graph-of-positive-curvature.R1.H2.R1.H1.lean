import OMAReductions.R_opg_what_is_the_largest_graph_of_positive_curvature_R1_H2_R1

/-!
# Foundation for `opg-what-is-the-largest-graph-of-positive-curvature.R1.H2`

Basic rotation-system lemmas, Gauss-Bonnet (`∑ v, curvature rot v = 2`),
degree bounds (`3 ≤ deg(v) ≤ 5`), complete Table 1 classification of admissible
positive-curvature vertex face-size signatures, and Ghidelli's Lemma 2.2 (`face_verts_distinct`).
-/

namespace PCCBound

open scoped BigOperators
open SimpleGraph OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

section BasicMap

variable {n : ℕ} {G : SimpleGraph (Fin n)}

instance {n : ℕ} {G : SimpleGraph (Fin n)} : Finite G.Dart :=
  Finite.of_injective SimpleGraph.Dart.toProd (fun _ _ h => SimpleGraph.Dart.ext _ _ h)

/-- The face-orbit quotient induced by a rotation system. -/
abbrev Face (rot : Equiv.Perm G.Dart) : Type :=
  Quot (faceSuccessor rot).SameCycle

/-- Project a dart to its face orbit. -/
def faceOf (rot : Equiv.Perm G.Dart) (d : G.Dart) : Face rot :=
  Quot.mk _ d

lemma faceSuccessor_apply (rot : Equiv.Perm G.Dart) (d : G.Dart) :
    faceSuccessor rot d = rot d.symm := rfl

lemma faceOf_eq_iff (rot : Equiv.Perm G.Dart) (d e : G.Dart) :
    faceOf rot d = faceOf rot e ↔ (faceSuccessor rot).SameCycle d e :=
  (Quot.eq (r := (faceSuccessor rot).SameCycle)).trans <| by
    constructor
    · intro h
      exact h.rec (fun _ _ hxy => hxy) (fun _ => Equiv.Perm.SameCycle.refl _ _)
        (fun _ _ _ h => h.symm) (fun _ _ _ _ _ h₁ h₂ => h₁.trans h₂)
    · exact Relation.EqvGen.rel _ _

lemma faceOf_faceSuccessor (rot : Equiv.Perm G.Dart) (d : G.Dart) :
    faceOf rot (faceSuccessor rot d) = faceOf rot d := by
  rw [faceOf_eq_iff]
  exact ⟨-1, by simp⟩

lemma faceOf_faceSuccessor_iterate (rot : Equiv.Perm G.Dart) (d : G.Dart) (k : ℕ) :
    faceOf rot ((faceSuccessor rot)^[k] d) = faceOf rot d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', faceOf_faceSuccessor, ih]

lemma faceOf_rot_eq_symm (rot : Equiv.Perm G.Dart) (d : G.Dart) :
    faceOf rot (rot d) = faceOf rot d.symm := by
  have h : rot d = faceSuccessor rot d.symm := by
    simp [faceSuccessor_apply]
  rw [h, faceOf_faceSuccessor]

lemma faceSize_congr (rot : Equiv.Perm G.Dart) {d e : G.Dart}
    (h : faceOf rot d = faceOf rot e) :
    faceSize rot d = faceSize rot e := by
  have hsc : (faceSuccessor rot).SameCycle d e := (faceOf_eq_iff rot d e).mp h
  unfold faceSize
  refine Nat.card_congr ?_
  exact
    { toFun := fun ⟨x, hx⟩ => ⟨x, hsc.symm.trans hx⟩
      invFun := fun ⟨x, hx⟩ => ⟨x, hsc.trans hx⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma faceSize_faceSuccessor (rot : Equiv.Perm G.Dart) (d : G.Dart) :
    faceSize rot (faceSuccessor rot d) = faceSize rot d :=
  faceSize_congr rot (faceOf_faceSuccessor rot d)

lemma faceSize_faceSuccessor_iterate (rot : Equiv.Perm G.Dart) (d : G.Dart) (k : ℕ) :
    faceSize rot ((faceSuccessor rot)^[k] d) = faceSize rot d :=
  faceSize_congr rot (faceOf_faceSuccessor_iterate rot d k)

lemma faceSize_rot_eq_symm (rot : Equiv.Perm G.Dart) (d : G.Dart) :
    faceSize rot (rot d) = faceSize rot d.symm :=
  faceSize_congr rot (faceOf_rot_eq_symm rot d)

lemma faceSize_pos (rot : Equiv.Perm G.Dart) (d : G.Dart) :
    0 < faceSize rot d := by
  unfold faceSize
  have : Nonempty {e : G.Dart // (faceSuccessor rot).SameCycle d e} :=
    ⟨⟨d, Equiv.Perm.SameCycle.refl _ d⟩⟩
  exact Nat.card_pos

lemma faceSize_eq_card_filter (rot : Equiv.Perm G.Dart) (d : G.Dart) :
    faceSize rot d = by
      classical
      exact (Finset.univ.filter (fun e : G.Dart => faceOf rot e = faceOf rot d)).card := by
  classical
  unfold faceSize
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [faceOf_eq_iff]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

lemma card_darts_fst_eq_card_neighborSet [DecidableRel G.Adj] (v : Fin n) :
    (Finset.univ.filter (fun d : G.Dart => d.fst = v)).card = Nat.card (G.neighborSet v) := by
  classical
  rw [Nat.card_eq_fintype_card]
  have h1 : (Finset.univ.filter (fun d : G.Dart => d.fst = v)).card =
      Fintype.card {d : G.Dart // d.fst = v} := (Fintype.card_subtype _).symm
  rw [h1]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun ⟨d, hd⟩ => ⟨d.snd, hd ▸ d.adj⟩
      invFun := fun ⟨w, hw⟩ => ⟨⟨(v, w), hw⟩, rfl⟩
      left_inv := fun ⟨⟨⟨a, b⟩, hab⟩, hd⟩ => by
        subst hd
        rfl
      right_inv := fun ⟨w, hw⟩ => rfl }

lemma sum_card_neighborSet_eq_two_mul_card_edgeSet :
    ∑ v : Fin n, Nat.card (G.neighborSet v) = 2 * Nat.card G.edgeSet := by
  classical
  have hdeg : ∀ v : Fin n, Nat.card (G.neighborSet v) = G.degree v := by
    intro v
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.card_neighborFinset_eq_degree]
    simp [SimpleGraph.neighborFinset]
  have hedge : Nat.card G.edgeSet = G.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card]
    simp [SimpleGraph.edgeFinset]
  simp_rw [hdeg, hedge]
  exact G.sum_degrees_eq_twice_card_edges

lemma sum_inv_faceSize_eq_card_faces (rot : Equiv.Perm G.Dart) :
    (by classical exact ∑ d : G.Dart, (faceSize rot d : ℚ)⁻¹) = (Nat.card (Face rot) : ℚ) := by
  classical
  let _ : Fintype (Face rot) := Fintype.ofFinite (Face rot)
  rw [Nat.card_eq_fintype_card]
  have hpart :
      ∑ d : G.Dart, (faceSize rot d : ℚ)⁻¹ =
      ∑ f : Face rot, ∑ d ∈ Finset.univ.filter (fun d : G.Dart => faceOf rot d = f),
        (faceSize rot d : ℚ)⁻¹ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := faceOf rot)
      (fun _ _ => Finset.mem_univ _)]
  rw [hpart]
  have hterm : ∀ f : Face rot,
      ∑ d ∈ Finset.univ.filter (fun d : G.Dart => faceOf rot d = f),
        (faceSize rot d : ℚ)⁻¹ = 1 := by
    intro f
    obtain ⟨d₀, rfl⟩ := Quot.exists_rep f
    change ∑ d ∈ Finset.univ.filter (fun d : G.Dart => faceOf rot d = faceOf rot d₀),
      (faceSize rot d : ℚ)⁻¹ = 1
    have hcard_pos :
        0 < (Finset.univ.filter (fun d : G.Dart => faceOf rot d = faceOf rot d₀)).card :=
      Finset.card_pos.mpr ⟨d₀, by simp⟩
    have hconst : ∀ d ∈ Finset.univ.filter (fun d : G.Dart => faceOf rot d = faceOf rot d₀),
        (faceSize rot d : ℚ)⁻¹ =
          ((Finset.univ.filter (fun e : G.Dart => faceOf rot e = faceOf rot d₀)).card : ℚ)⁻¹ := by
      intro d hd
      rw [Finset.mem_filter] at hd
      rw [faceSize_eq_card_filter, hd.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hne :
        ((Finset.univ.filter (fun e : G.Dart => faceOf rot e = faceOf rot d₀)).card : ℚ) ≠ 0 := by
      exact_mod_cast hcard_pos.ne'
    exact mul_inv_cancel₀ hne
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Gauss-Bonnet formula for a spherical rotation system: `∑ v, curvature rot v = 2`. -/
theorem sum_curvature_eq_two (rot : Equiv.Perm G.Dart)
    (heuler : n + Nat.card (Face rot) = Nat.card G.edgeSet + 2) :
    ∑ v : Fin n, curvature rot v = 2 := by
  classical
  have hcurv : ∀ v : Fin n, curvature rot v =
      1 - (Nat.card (G.neighborSet v) : ℚ) / 2 +
      ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), (faceSize rot d : ℚ)⁻¹ := by
    intro v
    simp only [curvature]
  simp_rw [hcurv, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hdeg_sum :
      ∑ v : Fin n, (Nat.card (G.neighborSet v) : ℚ) / 2 = (Nat.card G.edgeSet : ℚ) := by
    rw [← Finset.sum_div]
    have h2 := sum_card_neighborSet_eq_two_mul_card_edgeSet (G := G)
    have h2q : (∑ v : Fin n, (Nat.card (G.neighborSet v) : ℚ)) = 2 * (Nat.card G.edgeSet : ℚ) := by
      exact_mod_cast h2
    rw [h2q]
    ring
  have hdart_sum :
      ∑ v : Fin n, ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (faceSize rot d : ℚ)⁻¹ = (Nat.card (Face rot) : ℚ) := by
    rw [Finset.sum_fiberwise_of_maps_to (g := fun d : G.Dart => d.fst)
      (fun _ _ => Finset.mem_univ _)]
    exact sum_inv_faceSize_eq_card_faces rot
  rw [hdeg_sum, hdart_sum]
  have heq : (n : ℚ) + (Nat.card (Face rot) : ℚ) = (Nat.card G.edgeSet : ℚ) + 2 := by
    exact_mod_cast heuler
  linarith

/-- Every vertex of a positive-curvature map with face sizes `≥ 3` has degree at most `5`. -/
theorem deg_le_five (rot : Equiv.Perm G.Dart)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v) (v : Fin n) :
    Nat.card (G.neighborSet v) ≤ 5 := by
  classical
  have hv := hpos v
  simp only [curvature] at hv
  have hsum_le :
      ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), (faceSize rot d : ℚ)⁻¹ ≤
      (Nat.card (G.neighborSet v) : ℚ) / 3 := by
    have hterm : ∀ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (faceSize rot d : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := by
      intro d _
      have h3 : (3 : ℚ) ≤ (faceSize rot d : ℚ) := by exact_mod_cast hface d
      exact inv_anti₀ (by norm_num) h3
    calc ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), (faceSize rot d : ℚ)⁻¹
        ≤ ∑ _d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), (3 : ℚ)⁻¹ :=
          Finset.sum_le_sum hterm
      _ = ((Finset.univ.filter (fun d : G.Dart => d.fst = v)).card : ℚ) * (3 : ℚ)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Nat.card (G.neighborSet v) : ℚ) / 3 := by
          rw [card_darts_fst_eq_card_neighborSet, div_eq_mul_inv]
  have hlt : (Nat.card (G.neighborSet v) : ℚ) < 6 := by linarith
  have hnat : Nat.card (G.neighborSet v) < 6 := by exact_mod_cast hlt
  omega

/-- Rotation preserves `.fst` of a dart. -/
lemma rot_fst (rot : Equiv.Perm G.Dart)
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
    (rot d).fst = d.fst :=
  ((hrot d (rot d)).mp ⟨1, by simp⟩).symm

lemma rot_iterate_fst (rot : Equiv.Perm G.Dart)
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) (k : ℕ) :
    (rot^[k] d).fst = d.fst := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', rot_fst rot hrot, ih]

lemma faceSuccessor_fst (rot : Equiv.Perm G.Dart)
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
    (faceSuccessor rot d).fst = d.snd := by
  rw [faceSuccessor_apply, rot_fst rot hrot]
  rfl

lemma perm_mem_periodicPts {α : Type*} [Finite α] (σ : Equiv.Perm α) (x : α) :
    x ∈ Function.periodicPts σ := by
  obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => σ^[k] x)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨j - i, by omega, ?_⟩
    have h1 : σ^[i] (σ^[j - i] x) = σ^[i] x := by
      rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]
      exact hij.symm
    exact (σ.injective.iterate i) h1
  · refine ⟨i - j, by omega, ?_⟩
    have h1 : σ^[j] (σ^[i - j] x) = σ^[j] x := by
      rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]
      exact hij
    exact (σ.injective.iterate j) h1

/-- Cycle length of `σ` at `x` equals the cardinality of the `SameCycle` orbit of `x`. -/
lemma card_sameCycle_eq_minimalPeriod {α : Type*} [Finite α] (σ : Equiv.Perm α) (x : α) :
    Nat.card {y : α // σ.SameCycle x y} = Function.minimalPeriod σ x := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card]
  have hpos : 0 < Function.minimalPeriod σ x :=
    Function.minimalPeriod_pos_of_mem_periodicPts (perm_mem_periodicPts σ x)
  refine (Fintype.card_congr ?_).symm.trans (Fintype.card_fin _)
  refine Equiv.ofBijective (fun k : Fin (Function.minimalPeriod σ x) =>
    (⟨σ^[k.val] x, ⟨(k.val : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩⟩ :
      {y : α // σ.SameCycle x y})) ⟨?_, ?_⟩
  · intro i j hij
    have hval : σ^[i.val] x = σ^[j.val] x := congrArg Subtype.val hij
    have heq := Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt hval
    exact Fin.ext heq
  · rintro ⟨y, k, rfl⟩
    let p := Function.minimalPeriod σ x
    have hp : 0 < p := hpos
    have hmod : (k % (p : ℤ)).toNat < p := by
      have h1 : 0 ≤ k % (p : ℤ) := Int.emod_nonneg k (by exact_mod_cast hp.ne')
      have h2 : k % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos k (by exact_mod_cast hp)
      omega
    refine ⟨⟨(k % (p : ℤ)).toNat, hmod⟩, Subtype.ext ?_⟩
    have hper : (σ ^ (p : ℤ)) x = x := by
      rw [zpow_natCast, Equiv.Perm.coe_pow]
      exact Function.iterate_minimalPeriod
    have hdiv : k = k % (p : ℤ) + (p : ℤ) * (k / (p : ℤ)) := by
      linarith [Int.emod_add_mul_ediv k (p : ℤ)]
    have hnn : 0 ≤ k % (p : ℤ) := Int.emod_nonneg k (by exact_mod_cast hp.ne')
    have hcast : ((k % (p : ℤ)).toNat : ℤ) = k % (p : ℤ) := Int.toNat_of_nonneg hnn
    change σ^[(k % (p : ℤ)).toNat] x = (σ ^ k) x
    rw [← Equiv.Perm.coe_pow, ← zpow_natCast, hcast]
    have hq : ∀ m : ℤ, (σ ^ ((p : ℤ) * m)) x = x := by
      intro m
      rw [zpow_mul]
      have : ∀ (t : ℤ), ((σ ^ (p : ℤ)) ^ t) x = x := by
        intro t
        induction t using Int.induction_on with
        | zero => simp
        | succ n ih =>
          rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, hper, ih]
        | pred n ih =>
          rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply]
          have hinv : ((σ ^ (p : ℤ))⁻¹ : Equiv.Perm α) x = x := by
            have := congrArg (⇑((σ ^ (p : ℤ))⁻¹ : Equiv.Perm α)) hper
            simpa using this.symm
          rw [hinv, ih]
      exact this m
    conv_rhs => rw [hdiv, zpow_add, Equiv.Perm.mul_apply, hq]

lemma faceSize_eq_minimalPeriod (rot : Equiv.Perm G.Dart) (d : G.Dart) :
    faceSize rot d = Function.minimalPeriod (faceSuccessor rot) d :=
  card_sameCycle_eq_minimalPeriod (faceSuccessor rot) d

lemma rot_minimalPeriod_eq_deg (rot : Equiv.Perm G.Dart)
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
    Function.minimalPeriod rot d = Nat.card (G.neighborSet d.fst) := by
  classical
  rw [← card_sameCycle_eq_minimalPeriod rot d, ← card_darts_fst_eq_card_neighborSet d.fst,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hrot d e]
  exact eq_comm

end BasicMap

section AdmissibleArithmetic

/-- Complete arithmetic classification of positive-curvature degree-3 face-size triples
`3 ≤ a ≤ b ≤ c` with `1/a + 1/b + 1/c > 1/2`. -/
theorem admissible_deg3 {a b c : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hpos : (1 : ℚ) / 2 < (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹) :
    (a = 3 ∧ b ≤ 6) ∨
    (a = 3 ∧ b = 7 ∧ c ≤ 41) ∨
    (a = 3 ∧ b = 8 ∧ c ≤ 23) ∨
    (a = 3 ∧ b = 9 ∧ c ≤ 17) ∨
    (a = 3 ∧ b = 10 ∧ c ≤ 14) ∨
    (a = 3 ∧ b = 11 ∧ c ≤ 13) ∨
    (a = 4 ∧ b = 4) ∨
    (a = 4 ∧ b = 5 ∧ c ≤ 19) ∨
    (a = 4 ∧ b = 6 ∧ c ≤ 11) ∨
    (a = 4 ∧ b = 7 ∧ c ≤ 9) ∨
    (a = 5 ∧ b = 5 ∧ c ≤ 9) ∨
    (a = 5 ∧ b = 6 ∧ c ≤ 7) := by
  have ha0 : (0 : ℚ) < a := by exact_mod_cast (show 0 < a by omega)
  have hb0 : (0 : ℚ) < b := by exact_mod_cast (show 0 < b by omega)
  have hc0 : (0 : ℚ) < c := by exact_mod_cast (show 0 < c by omega)
  have hmul : (a : ℚ) * b * c < 2 * ((b : ℚ) * c + a * c + a * b) := by
    have h1 := mul_lt_mul_of_pos_right hpos (show (0 : ℚ) < 2 * a * b * c by positivity)
    have h2 : ((a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹) * (2 * a * b * c) =
        2 * (b * c + a * c + a * b) := by field_simp
    have h3 : ((1 : ℚ) / 2) * (2 * a * b * c) = a * b * c := by ring
    linarith
  have hnat : a * b * c < 2 * (b * c + a * c + a * b) := by exact_mod_cast hmul
  have ha_le : a ≤ 5 := by
    by_contra h
    have ha6 : 6 ≤ a := by omega
    have h1 : (a : ℚ)⁻¹ ≤ (6 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast ha6)
    have h2 : (b : ℚ)⁻¹ ≤ (6 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (by omega : 6 ≤ b))
    have h3 : (c : ℚ)⁻¹ ≤ (6 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (by omega : 6 ≤ c))
    linarith
  interval_cases a
  · have hb_le : b ≤ 11 := by
      by_contra h
      have hb12 : 12 ≤ b := by omega
      have h2 : (b : ℚ)⁻¹ ≤ (12 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hb12)
      have h3 : (c : ℚ)⁻¹ ≤ (12 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (by omega : 12 ≤ c))
      linarith
    interval_cases b
    · left; omega
    · left; omega
    · left; omega
    · left; omega
    · right; left; refine ⟨rfl, rfl, ?_⟩; omega
    · right; right; left; refine ⟨rfl, rfl, ?_⟩; omega
    · right; right; right; left; refine ⟨rfl, rfl, ?_⟩; omega
    · right; right; right; right; left; refine ⟨rfl, rfl, ?_⟩; omega
    · right; right; right; right; right; left; refine ⟨rfl, rfl, ?_⟩; omega
  · have hb_le : b ≤ 7 := by
      by_contra h
      have hb8 : 8 ≤ b := by omega
      have h2 : (b : ℚ)⁻¹ ≤ (8 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hb8)
      have h3 : (c : ℚ)⁻¹ ≤ (8 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (by omega : 8 ≤ c))
      linarith
    interval_cases b
    · right; right; right; right; right; right; left; exact ⟨rfl, rfl⟩
    · right; right; right; right; right; right; right; left; refine ⟨rfl, rfl, ?_⟩; omega
    · right; right; right; right; right; right; right; right; left; refine ⟨rfl, rfl, ?_⟩; omega
    · right; right; right; right; right; right; right; right; right; left; refine ⟨rfl, rfl, ?_⟩; omega
  · have hb_le : b ≤ 6 := by
      by_contra h
      have hb7 : 7 ≤ b := by omega
      have h2 : (b : ℚ)⁻¹ ≤ (7 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hb7)
      have h3 : (c : ℚ)⁻¹ ≤ (7 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (by omega : 7 ≤ c))
      linarith
    interval_cases b
    · right; right; right; right; right; right; right; right; right; right; left
      refine ⟨rfl, rfl, ?_⟩; omega
    · right; right; right; right; right; right; right; right; right; right; right
      refine ⟨rfl, rfl, ?_⟩; omega

/-- Complete arithmetic classification of positive-curvature degree-4 face-size quadruples
`3 ≤ a ≤ b ≤ c ≤ d` with `1/a + 1/b + 1/c + 1/d > 1`. -/
theorem admissible_deg4 {a b c d : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hpos : (1 : ℚ) < (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ + (d : ℚ)⁻¹) :
    (a = 3 ∧ b = 3 ∧ c = 3) ∨
    (a = 3 ∧ b = 3 ∧ c = 4 ∧ d ≤ 11) ∨
    (a = 3 ∧ b = 3 ∧ c = 5 ∧ d ≤ 7) ∨
    (a = 3 ∧ b = 4 ∧ c = 4 ∧ d ≤ 5) := by
  have ha_eq : a = 3 := by
    by_contra h
    have ha4 : 4 ≤ a := by omega
    have h1 : (a : ℚ)⁻¹ ≤ (4 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast ha4)
    have h2 : (b : ℚ)⁻¹ ≤ (4 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (by omega : 4 ≤ b))
    have h3 : (c : ℚ)⁻¹ ≤ (4 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (by omega : 4 ≤ c))
    have h4 : (d : ℚ)⁻¹ ≤ (4 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (by omega : 4 ≤ d))
    linarith
  subst ha_eq
  have hb_le : b ≤ 4 := by
    by_contra h
    have hb5 : 5 ≤ b := by omega
    have h2 : (b : ℚ)⁻¹ ≤ (5 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hb5)
    have h3 : (c : ℚ)⁻¹ ≤ (5 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (by omega : 5 ≤ c))
    have h4 : (d : ℚ)⁻¹ ≤ (5 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (by omega : 5 ≤ d))
    linarith
  interval_cases b
  · have hc_le : c ≤ 5 := by
      by_contra h
      have hc6 : 6 ≤ c := by omega
      have h3 : (c : ℚ)⁻¹ ≤ (6 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hc6)
      have h4 : (d : ℚ)⁻¹ ≤ (6 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (by omega : 6 ≤ d))
      linarith
    interval_cases c
    · left; exact ⟨rfl, rfl, rfl⟩
    · right; left; refine ⟨rfl, rfl, rfl, ?_⟩
      by_contra h
      have hd12 : 12 ≤ d := by omega
      have h4 : (d : ℚ)⁻¹ ≤ (12 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hd12)
      linarith
    · right; right; left; refine ⟨rfl, rfl, rfl, ?_⟩
      by_contra h
      have hd8 : 8 ≤ d := by omega
      have h4 : (d : ℚ)⁻¹ ≤ (8 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hd8)
      linarith
  · have hc_eq : c = 4 := by
      by_contra h
      have hc5 : 5 ≤ c := by omega
      have h3 : (c : ℚ)⁻¹ ≤ (5 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hc5)
      have h4 : (d : ℚ)⁻¹ ≤ (5 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (by omega : 5 ≤ d))
      linarith
    subst hc_eq
    right; right; right; refine ⟨rfl, rfl, rfl, ?_⟩
    by_contra h
    have hd6 : 6 ≤ d := by omega
    have h4 : (d : ℚ)⁻¹ ≤ (6 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hd6)
    linarith

/-- Complete arithmetic classification of positive-curvature degree-5 face-size quintuples
`3 ≤ a ≤ b ≤ c ≤ d ≤ e` with `1/a + 1/b + 1/c + 1/d + 1/e > 3/2`. -/
theorem admissible_deg5 {a b c d e : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hde : d ≤ e)
    (hpos : (3 : ℚ) / 2 < (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ + (d : ℚ)⁻¹ + (e : ℚ)⁻¹) :
    a = 3 ∧ b = 3 ∧ c = 3 ∧ d = 3 ∧ e ≤ 5 := by
  have hd_le : d ≤ 3 := by
    by_contra h
    have hd4 : 4 ≤ d := by omega
    have ha' : (a : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast ha)
    have hb' : (b : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (by omega : 3 ≤ b))
    have hc' : (c : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (by omega : 3 ≤ c))
    have hd' : (d : ℚ)⁻¹ ≤ (4 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hd4)
    have he' : (e : ℚ)⁻¹ ≤ (4 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (by omega : 4 ≤ e))
    linarith
  have ha3 : a = 3 := by omega
  have hb3 : b = 3 := by omega
  have hc3 : c = 3 := by omega
  have hd3 : d = 3 := by omega
  subst ha3 hb3 hc3 hd3
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  by_contra h
  have he6 : 6 ≤ e := by omega
  have he' : (e : ℚ)⁻¹ ≤ (6 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast he6)
  linarith

/-- No positive-curvature vertex can be incident to two distinct darts of face size `≥ 12`. -/
theorem no_two_large_faces {n : ℕ} {G : SimpleGraph (Fin n)} (rot : Equiv.Perm G.Dart)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    {d₁ d₂ : G.Dart} (hne : d₁ ≠ d₂) (hfst : d₁.fst = d₂.fst)
    (h1 : 12 ≤ faceSize rot d₁) (h2 : 12 ≤ faceSize rot d₂) : False := by
  classical
  set v := d₁.fst
  set S := Finset.univ.filter (fun d : G.Dart => d.fst = v)
  have hd1 : d₁ ∈ S := by simp [S, v]
  have hd2 : d₂ ∈ S := by simp [S, v, hfst]
  have hsub : ({d₁, d₂} : Finset G.Dart) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hS_card : S.card = Nat.card (G.neighborSet v) := card_darts_fst_eq_card_neighborSet v
  have hsplit : ∑ d ∈ S, (faceSize rot d : ℚ)⁻¹ =
      (faceSize rot d₁ : ℚ)⁻¹ + (faceSize rot d₂ : ℚ)⁻¹ +
      ∑ d ∈ S \ {d₁, d₂}, (faceSize rot d : ℚ)⁻¹ := by
    rw [← Finset.sum_sdiff hsub, Finset.sum_pair hne]
    ring
  have hrest : ∑ d ∈ S \ {d₁, d₂}, (faceSize rot d : ℚ)⁻¹ ≤
      ((S.card - 2 : ℕ) : ℚ) / 3 := by
    calc ∑ d ∈ S \ {d₁, d₂}, (faceSize rot d : ℚ)⁻¹
        ≤ ∑ _d ∈ S \ {d₁, d₂}, (3 : ℚ)⁻¹ := Finset.sum_le_sum fun d _ =>
            inv_anti₀ (by norm_num) (by exact_mod_cast hface d)
      _ = ((S \ {d₁, d₂}).card : ℚ) * (3 : ℚ)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((S.card - 2 : ℕ) : ℚ) / 3 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hne, div_eq_mul_inv]
  have h1' : (faceSize rot d₁ : ℚ)⁻¹ ≤ (12 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast h1)
  have h2' : (faceSize rot d₂ : ℚ)⁻¹ ≤ (12 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast h2)
  have hcard_ge : 3 ≤ S.card := by rw [hS_card]; exact hdeg3 v
  have hsub_cast : ((S.card - 2 : ℕ) : ℚ) = (S.card : ℚ) - 2 := by
    have : 2 ≤ S.card := by omega
    exact Nat.cast_sub this
  have hcurv := hpos v
  simp only [curvature] at hcurv
  have hsum_eq : ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), (faceSize rot d : ℚ)⁻¹ =
      ∑ d ∈ S, (faceSize rot d : ℚ)⁻¹ := rfl
  rw [hsum_eq, hsplit, ← hS_card] at hcurv
  rw [hsub_cast] at hrest
  have hS3 : (3 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hcard_ge
  linarith

/-- If a positive-curvature vertex has two distinct darts of face size `6`, its degree is `3`. -/
theorem deg_eq_three_of_two_six {n : ℕ} {G : SimpleGraph (Fin n)} (rot : Equiv.Perm G.Dart)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    {d₁ d₂ : G.Dart} (hne : d₁ ≠ d₂) (hfst : d₁.fst = d₂.fst)
    (h1 : 6 ≤ faceSize rot d₁) (h2 : 6 ≤ faceSize rot d₂) :
    Nat.card (G.neighborSet d₁.fst) = 3 := by
  classical
  set v := d₁.fst
  set S := Finset.univ.filter (fun d : G.Dart => d.fst = v)
  have hsub : ({d₁, d₂} : Finset G.Dart) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [S, v, hfst]
  have hS_card : S.card = Nat.card (G.neighborSet v) := card_darts_fst_eq_card_neighborSet v
  have hsplit : ∑ d ∈ S, (faceSize rot d : ℚ)⁻¹ =
      (faceSize rot d₁ : ℚ)⁻¹ + (faceSize rot d₂ : ℚ)⁻¹ +
      ∑ d ∈ S \ {d₁, d₂}, (faceSize rot d : ℚ)⁻¹ := by
    rw [← Finset.sum_sdiff hsub, Finset.sum_pair hne]
    ring
  have hrest : ∑ d ∈ S \ {d₁, d₂}, (faceSize rot d : ℚ)⁻¹ ≤
      ((S.card - 2 : ℕ) : ℚ) / 3 := by
    calc ∑ d ∈ S \ {d₁, d₂}, (faceSize rot d : ℚ)⁻¹
        ≤ ∑ _d ∈ S \ {d₁, d₂}, (3 : ℚ)⁻¹ := Finset.sum_le_sum fun d _ =>
            inv_anti₀ (by norm_num) (by exact_mod_cast hface d)
      _ = ((S \ {d₁, d₂}).card : ℚ) * (3 : ℚ)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((S.card - 2 : ℕ) : ℚ) / 3 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hne, div_eq_mul_inv]
  have h1' : (faceSize rot d₁ : ℚ)⁻¹ ≤ (6 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast h1)
  have h2' : (faceSize rot d₂ : ℚ)⁻¹ ≤ (6 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast h2)
  have hcard_ge : 3 ≤ S.card := by rw [hS_card]; exact hdeg3 v
  have hsub_cast : ((S.card - 2 : ℕ) : ℚ) = (S.card : ℚ) - 2 := by
    have : 2 ≤ S.card := by omega
    exact Nat.cast_sub this
  have hcurv := hpos v
  simp only [curvature] at hcurv
  change 0 < 1 - (Nat.card (G.neighborSet v) : ℚ) / 2 + ∑ d ∈ S, (faceSize rot d : ℚ)⁻¹ at hcurv
  rw [hsplit, ← hS_card] at hcurv
  rw [hsub_cast] at hrest
  have hlt : (S.card : ℚ) < 4 := by linarith
  have hnat : S.card < 4 := by exact_mod_cast hlt
  omega

/-- Ghidelli Lemma 2.2: if a face has size `≤ 6` or `≥ 12`, all darts along its boundary cycle
have pairwise distinct initial vertices (hence distinct edges too). -/
theorem face_verts_distinct {n : ℕ} {G : SimpleGraph (Fin n)} (rot : Equiv.Perm G.Dart)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    (d : G.Dart) (hsize : faceSize rot d ≤ 6 ∨ 12 ≤ faceSize rot d) :
    ∀ i j : ℕ, i < j → j < faceSize rot d →
      ((faceSuccessor rot)^[i] d).fst ≠ ((faceSuccessor rot)^[j] d).fst := by
  set f := faceSuccessor rot
  set N := faceSize rot d
  have hper : Function.minimalPeriod f d = N := (faceSize_eq_minimalPeriod rot d).symm
  -- Reduce to checking 0 < k ≤ N / 2 for any dart e in the same face
  suffices hred : ∀ e : G.Dart, faceSize rot e = N →
      ∀ k : ℕ, 0 < k → 2 * k ≤ N → (f^[k] e).fst ≠ e.fst by
    intro i j hij hj heq
    have hd_sz : ∀ t : ℕ, faceSize rot (f^[t] d) = N := fun t => faceSize_faceSuccessor_iterate rot d t
    by_cases hhalf : 2 * (j - i) ≤ N
    · apply hred (f^[i] d) (hd_sz i) (j - i) (by omega) hhalf
      rw [← Function.iterate_add_apply, show j - i + i = j by omega]
      exact heq.symm
    · apply hred (f^[j] d) (hd_sz j) (N - (j - i)) (by omega) (by omega)
      rw [← Function.iterate_add_apply, show N - (j - i) + j = i + N by omega,
        Function.iterate_add_apply, ← hper, Function.iterate_minimalPeriod]
      exact heq
  intro e heN k hk h2k hfst
  have hper_e : Function.minimalPeriod f e = N := by rw [← faceSize_eq_minimalPeriod, heN]
  have hk_lt : k < N := by omega
  have hne_dart : f^[k] e ≠ e := by
    intro heq
    have h0 := Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := e)
      (by show k < Function.minimalPeriod f e; rw [hper_e]; exact hk_lt)
      (by show 0 < Function.minimalPeriod f e; rw [hper_e]; omega)
      heq
    omega
  have hsz_fk : faceSize rot (f^[k] e) = N := by
    rw [faceSize_faceSuccessor_iterate, heN]
  -- Case N ≥ 12: immediately impossible by no_two_large_faces
  rcases hsize with hN6 | hN12
  · -- Case N ≤ 6, so k ∈ {1, 2, 3}
    have hk3 : k ≤ 3 := by omega
    interval_cases k
    · -- k = 1: (f e).fst = e.snd ≠ e.fst
      simp only [Function.iterate_one] at hfst
      rw [faceSuccessor_fst rot hrot] at hfst
      exact G.ne_of_adj e.adj hfst.symm
    · -- k = 2: (f (f e)).fst = (f e).snd = e.fst, so f e = e.symm, hence rot e.symm = e.symm => deg = 1
      simp only [Function.iterate_succ_apply'] at hfst
      rw [faceSuccessor_fst rot hrot] at hfst
      have hfe_fst : (f e).fst = e.snd := faceSuccessor_fst rot hrot e
      have hfe_eq : f e = e.symm := SimpleGraph.Dart.ext _ _ (Prod.ext hfe_fst hfst)
      have hrot_fix : rot e.symm = e.symm := hfe_eq
      have hper1 : Function.minimalPeriod rot e.symm = 1 :=
        Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hrot_fix
      rw [rot_minimalPeriod_eq_deg rot hrot] at hper1
      have h3 := hdeg3 e.symm.fst
      omega
    · -- k = 3: forces N = 6, deg(e.fst) = 3, so f^[3] e ∈ {rot e, rot^[2] e}
      have hN_eq6 : N = 6 := by omega
      have hdeg_e : Nat.card (G.neighborSet e.fst) = 3 :=
        deg_eq_three_of_two_six rot hdeg3 hface hpos hne_dart.symm hfst.symm (by omega) (by omega)
      have hrot_per : Function.minimalPeriod rot e = 3 := by
        rw [rot_minimalPeriod_eq_deg rot hrot, hdeg_e]
      have hsc_rot : rot.SameCycle e (f^[3] e) := (hrot e (f^[3] e)).mpr hfst.symm
      obtain ⟨m, hm⟩ := hsc_rot
      -- m mod 3 is 1 or 2 since f^[3] e ≠ e
      have hrot3 : rot^[3] e = e := by rw [← hrot_per]; exact Function.iterate_minimalPeriod
      have hmem : f^[3] e = rot e ∨ f^[3] e = rot (rot e) := by
        have h_orb : ∀ t : ℤ, (rot ^ t) e = e ∨ (rot ^ t) e = rot e ∨ (rot ^ t) e = rot (rot e) := by
          intro t
          have hper3 : (rot ^ (3 : ℤ)) e = e := by
            change (rot ^ (3 : ℕ)) e = e
            rw [Equiv.Perm.coe_pow]
            exact hrot3
          have hmod3 : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
          have hdiv : t = t % 3 + 3 * (t / 3) := by omega
          have hmul3 : ∀ q : ℤ, (rot ^ (3 * q)) e = e := by
            intro q
            rw [zpow_mul]
            induction q using Int.induction_on with
            | zero => simp
            | succ a ih => rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, hper3, ih]
            | pred a ih =>
              rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply]
              have hinv : ((rot ^ (3 : ℤ))⁻¹ : Equiv.Perm G.Dart) e = e := by
                have := congrArg (⇑((rot ^ (3 : ℤ))⁻¹ : Equiv.Perm G.Dart)) hper3
                simpa using this.symm
              rw [hinv, ih]
          have ht : (rot ^ t) e = (rot ^ (t % 3)) e := by
            conv_lhs => rw [hdiv, zpow_add, Equiv.Perm.mul_apply, hmul3]
          rw [ht]
          rcases hmod3 with h0 | h1 | h2
          · left; rw [h0]; simp
          · right; left; rw [h1]; simp
          · right; right; rw [h2]; change (rot ^ (2 : ℕ)) e = rot (rot e); rw [Equiv.Perm.coe_pow]; rfl
        rcases h_orb m with h0 | h1 | h2
        · exact (hne_dart (hm.symm.trans h0)).elim
        · left; exact hm.symm.trans h1
        · right; exact hm.symm.trans h2
      rcases hmem with h1 | h2
      · -- f^[3] e = rot e = f e.symm => f^[2] e = e.symm => (f e).snd = (f e).fst
        have hfe : f (f^[2] e) = f e.symm := by
          calc f (f^[2] e) = f^[3] e := rfl
            _ = rot e := h1
            _ = f e.symm := by simp [f, faceSuccessor_apply]
        have h2e : f^[2] e = e.symm := f.injective hfe
        have hbad : (f e).snd = (f e).fst := by
          have h1' : (f (f e)).fst = (f e).snd := faceSuccessor_fst rot hrot (f e)
          have h2' : f (f e) = e.symm := h2e
          rw [h2'] at h1'
          have h3' : (f e).fst = e.snd := faceSuccessor_fst rot hrot e
          exact h1'.symm.trans h3'.symm
        exact G.ne_of_adj (f e).adj hbad.symm
      · -- f^[3] e = rot (rot e) => rot (f^[3] e) = rot^[3] e = e = f (f^[5] e) => (f^[3] e).symm = f^[5] e
        have hfe : f (f^[3] e).symm = f (f^[5] e) := by
          have hL : f (f^[3] e).symm = rot (f^[3] e) := by simp [f, faceSuccessor_apply]
          have hR : f (f^[5] e) = e := by
            change f^[6] e = e
            rw [← hN_eq6, ← hper_e]
            exact Function.iterate_minimalPeriod
          rw [hL, h2, hR]
          exact hrot3
        have h5e : (f^[3] e).symm = f^[5] e := f.injective hfe
        have hbad : (f^[4] e).snd = (f^[4] e).fst := by
          have h1' : (f (f^[4] e)).fst = (f^[4] e).snd := faceSuccessor_fst rot hrot (f^[4] e)
          have h2' : f (f^[4] e) = (f^[3] e).symm := h5e.symm
          rw [h2'] at h1'
          have h3' : (f^[4] e).fst = (f^[3] e).snd := faceSuccessor_fst rot hrot (f^[3] e)
          exact h1'.symm.trans h3'.symm
        exact G.ne_of_adj (f^[4] e).adj hbad.symm
  · exact no_two_large_faces rot hdeg3 hface hpos hne_dart hfst (by omega) (by omega)

end AdmissibleArithmetic

section OrbitAndBigClose

variable {n : ℕ} {G : SimpleGraph (Fin n)}

lemma perm_apply_inv {α : Type*} (σ : Equiv.Perm α) (x : α) : σ (σ.symm x) = x := σ.apply_symm_apply x
lemma perm_inv_apply {α : Type*} (σ : Equiv.Perm α) (x : α) : σ.symm (σ x) = x := σ.symm_apply_apply x

lemma perm_apply_inv' {α : Type*} (σ : Equiv.Perm α) (x : α) : σ (σ⁻¹ x) = x := σ.apply_symm_apply x
lemma perm_inv_apply' {α : Type*} (σ : Equiv.Perm α) (x : α) : σ⁻¹ (σ x) = x := σ.symm_apply_apply x

lemma faceSuccessor_iterate_faceSize (rot : Equiv.Perm G.Dart) (d : G.Dart) :
    (faceSuccessor rot)^[faceSize rot d] d = d := by
  rw [faceSize_eq_minimalPeriod rot d]
  exact Function.iterate_minimalPeriod

/-- `rot^[k] d` stays in the same vertex's outgoing dart set and has period `deg(d.fst)`. -/
lemma rot_iterate_deg (rot : Equiv.Perm G.Dart)
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
    rot^[Nat.card (G.neighborSet d.fst)] d = d := by
  rw [← rot_minimalPeriod_eq_deg rot hrot d]
  exact Function.iterate_minimalPeriod

lemma rot_iterate_inj (rot : Equiv.Perm G.Dart)
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart)
    {i j : ℕ} (hi : i < Nat.card (G.neighborSet d.fst))
    (hj : j < Nat.card (G.neighborSet d.fst))
    (h : rot^[i] d = rot^[j] d) : i = j := by
  have hp := rot_minimalPeriod_eq_deg rot hrot d
  exact Function.iterate_injOn_Iio_minimalPeriod (by show i < _; rw [hp]; exact hi)
    (by show j < _; rw [hp]; exact hj) h

lemma darts_at_eq_image (rot : Equiv.Perm G.Dart)
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
    (by classical exact Finset.univ.filter (fun x : G.Dart => x.fst = d.fst)) =
      (Finset.range (Nat.card (G.neighborSet d.fst))).image (fun i => rot^[i] d) := by
  classical
  set m := Nat.card (G.neighborSet d.fst)
  have hsub : (Finset.range m).image (fun i => rot^[i] d) ⊆
      Finset.univ.filter (fun x : G.Dart => x.fst = d.fst) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    simp [rot_iterate_fst rot hrot]
  have hcard : ((Finset.range m).image (fun i => rot^[i] d)).card =
      (Finset.univ.filter (fun x : G.Dart => x.fst = d.fst)).card := by
    rw [Finset.card_image_of_injOn, Finset.card_range, card_darts_fst_eq_card_neighborSet]
    intro i hi j hj hij
    exact rot_iterate_inj rot hrot d (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
  exact (Finset.eq_of_subset_of_card_le hsub hcard.ge).symm

lemma sum_darts_at_eq_range (rot : Equiv.Perm G.Dart)
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) (g : G.Dart → ℚ) :
    (by classical exact ∑ x ∈ Finset.univ.filter (fun x : G.Dart => x.fst = d.fst), g x) =
      ∑ i ∈ Finset.range (Nat.card (G.neighborSet d.fst)), g (rot^[i] d) := by
  classical
  rw [darts_at_eq_image rot hrot d, Finset.sum_image]
  intro i hi j hj hij
  exact rot_iterate_inj rot hrot d (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij

lemma curvature_eq_sum_range (rot : Equiv.Perm G.Dart)
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
    curvature rot d.fst =
      1 - (Nat.card (G.neighborSet d.fst) : ℚ) / 2 +
      ∑ i ∈ Finset.range (Nat.card (G.neighborSet d.fst)), (faceSize rot (rot^[i] d) : ℚ)⁻¹ := by
  classical
  simp only [curvature]
  congr 1
  exact sum_darts_at_eq_range rot hrot d (fun x => (faceSize rot x : ℚ)⁻¹)

lemma exists_rot_iterate_of_fst_eq (rot : Equiv.Perm G.Dart)
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    {d e : G.Dart} (hfst : e.fst = d.fst) :
    ∃ i < Nat.card (G.neighborSet d.fst), rot^[i] d = e := by
  classical
  have hmem : e ∈ Finset.univ.filter (fun x : G.Dart => x.fst = d.fst) := by simp [hfst]
  rw [darts_at_eq_image rot hrot d, Finset.mem_image] at hmem
  rcases hmem with ⟨i, hi, he⟩
  exact ⟨i, Finset.mem_range.mp hi, he⟩

lemma rot_inv_eq_iterate_pred (rot : Equiv.Perm G.Dart)
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart)
    (hpos : 0 < Nat.card (G.neighborSet d.fst)) :
    rot⁻¹ d = rot^[Nat.card (G.neighborSet d.fst) - 1] d := by
  apply rot.injective
  rw [perm_apply_inv', ← Function.iterate_succ_apply' (f := rot),
    show (Nat.card (G.neighborSet d.fst) - 1).succ = Nat.card (G.neighborSet d.fst) by omega]
  exact (rot_iterate_deg rot hrot d).symm

/-- Curvature formula at a degree-3 vertex starting from dart `d`. -/
lemma curvature_deg3 (rot : Equiv.Perm G.Dart)
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart)
    (h3 : Nat.card (G.neighborSet d.fst) = 3) :
    curvature rot d.fst =
      (faceSize rot d : ℚ)⁻¹ + (faceSize rot (rot d) : ℚ)⁻¹ +
        (faceSize rot (rot (rot d)) : ℚ)⁻¹ - 1 / 2 := by
  rw [curvature_eq_sum_range rot hrot d, h3]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Function.iterate_zero, Function.iterate_succ_apply', id_eq]
  push_cast
  ring

/-- Curvature formula at a degree-4 vertex starting from dart `d`. -/
lemma curvature_deg4 (rot : Equiv.Perm G.Dart)
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart)
    (h4 : Nat.card (G.neighborSet d.fst) = 4) :
    curvature rot d.fst =
      (faceSize rot d : ℚ)⁻¹ + (faceSize rot (rot d) : ℚ)⁻¹ +
        (faceSize rot (rot (rot d)) : ℚ)⁻¹ + (faceSize rot (rot (rot (rot d))) : ℚ)⁻¹ - 1 := by
  rw [curvature_eq_sum_range rot hrot d, h4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Function.iterate_zero, Function.iterate_succ_apply', id_eq]
  push_cast
  ring

/-- Curvature formula at a degree-5 vertex starting from dart `d`. -/
lemma curvature_deg5 (rot : Equiv.Perm G.Dart)
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart)
    (h5 : Nat.card (G.neighborSet d.fst) = 5) :
    curvature rot d.fst =
      (faceSize rot d : ℚ)⁻¹ + (faceSize rot (rot d) : ℚ)⁻¹ +
        (faceSize rot (rot (rot d)) : ℚ)⁻¹ + (faceSize rot (rot (rot (rot d))) : ℚ)⁻¹ +
        (faceSize rot (rot (rot (rot (rot d)))) : ℚ)⁻¹ - 3 / 2 := by
  rw [curvature_eq_sum_range rot hrot d, h5]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Function.iterate_zero, Function.iterate_succ_apply', id_eq]
  push_cast
  ring

/-- Helper: if `3 ≤ a, b, c` and `20 ≤ c` and `1/a + 1/b + 1/c > 1/2`, then either
`{a, b}` contains `3` and the other is `≤ 8`, or `a = 4 ∧ b = 4`. -/
lemma deg3_with_large {a b c : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 20 ≤ c)
    (hpos : (1 : ℚ) / 2 < (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹) :
    (a = 3 ∧ b ≤ 8) ∨ (b = 3 ∧ a ≤ 8) ∨ (a = 4 ∧ b = 4) := by
  have hc' : (c : ℚ)⁻¹ ≤ (20 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hc)
  have hab : (9 : ℚ) / 20 < (a : ℚ)⁻¹ + (b : ℚ)⁻¹ := by linarith
  by_cases ha3 : a = 3
  · left; refine ⟨ha3, ?_⟩
    by_contra h
    have hb9 : 9 ≤ b := by omega
    have hb' : (b : ℚ)⁻¹ ≤ (9 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hb9)
    rw [ha3] at hab
    norm_num at hab
    linarith
  · by_cases hb3 : b = 3
    · right; left; refine ⟨hb3, ?_⟩
      by_contra h
      have ha9 : 9 ≤ a := by omega
      have ha' : (a : ℚ)⁻¹ ≤ (9 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast ha9)
      rw [hb3] at hab
      norm_num at hab
      linarith
    · right; right
      have ha4 : 4 ≤ a := by omega
      have hb4 : 4 ≤ b := by omega
      constructor
      · by_contra h
        have ha5 : 5 ≤ a := by omega
        have ha' : (a : ℚ)⁻¹ ≤ (5 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast ha5)
        have hb' : (b : ℚ)⁻¹ ≤ (4 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hb4)
        linarith
      · by_contra h
        have hb5 : 5 ≤ b := by omega
        have ha' : (a : ℚ)⁻¹ ≤ (4 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast ha4)
        have hb' : (b : ℚ)⁻¹ ≤ (5 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hb5)
        linarith

/-- Helper: if `3 ≤ a, b, c` and `20 ≤ d` and `1/a + 1/b + 1/c + 1/d > 1`, then `a = b = c = 3`. -/
lemma deg4_with_large {a b c d : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) (hd : 20 ≤ d)
    (hpos : (1 : ℚ) < (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ + (d : ℚ)⁻¹) :
    a = 3 ∧ b = 3 ∧ c = 3 := by
  have hd' : (d : ℚ)⁻¹ ≤ (20 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hd)
  have ha' : (a : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast ha)
  have hb' : (b : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hb)
  have hc' : (c : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hc)
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    have ha4 : (a : ℚ)⁻¹ ≤ (4 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ a by omega))
    linarith
  · by_contra h
    have hb4 : (b : ℚ)⁻¹ ≤ (4 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ b by omega))
    linarith
  · by_contra h
    have hc4 : (c : ℚ)⁻¹ ≤ (4 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ c by omega))
    linarith

/-- Classification of any vertex incident to a face of size `≥ 20`. -/
theorem classify_large_vertex (rot : Equiv.Perm G.Dart)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    (d : G.Dart) (hd : 20 ≤ faceSize rot d) :
    (Nat.card (G.neighborSet d.fst) = 3 ∧
      ((faceSize rot (rot d) = 3 ∧ faceSize rot (rot (rot d)) ≤ 8) ∨
       (faceSize rot (rot (rot d)) = 3 ∧ faceSize rot (rot d) ≤ 8) ∨
       (faceSize rot (rot d) = 4 ∧ faceSize rot (rot (rot d)) = 4))) ∨
    (Nat.card (G.neighborSet d.fst) = 4 ∧
      faceSize rot (rot d) = 3 ∧ faceSize rot (rot (rot d)) = 3 ∧
      faceSize rot (rot (rot (rot d))) = 3) := by
  have hge := hdeg3 d.fst
  have hle := deg_le_five rot hface hpos d.fst
  have hcurv := hpos d.fst
  have hdeg_cases : Nat.card (G.neighborSet d.fst) = 3 ∨
      Nat.card (G.neighborSet d.fst) = 4 ∨ Nat.card (G.neighborSet d.fst) = 5 := by omega
  rcases hdeg_cases with h3 | h4 | h5
  · left
    refine ⟨h3, ?_⟩
    rw [curvature_deg3 rot hrot d h3] at hcurv
    exact deg3_with_large (hface (rot d)) (hface (rot (rot d))) hd (by linarith)
  · right
    refine ⟨h4, ?_⟩
    rw [curvature_deg4 rot hrot d h4] at hcurv
    exact deg4_with_large (hface (rot d)) (hface (rot (rot d))) (hface (rot (rot (rot d)))) hd (by linarith)
  · exfalso
    rw [curvature_deg5 rot hrot d h5] at hcurv
    have h0 : (faceSize rot d : ℚ)⁻¹ ≤ (20 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hd)
    have h1 : (faceSize rot (rot d) : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hface _)
    have h2 : (faceSize rot (rot (rot d)) : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hface _)
    have h3' : (faceSize rot (rot (rot (rot d))) : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hface _)
    have h4' : (faceSize rot (rot (rot (rot (rot d)))) : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hface _)
    linarith

/-- In a triangle `e, f e, f² e`, the two non-triangle darts at the third vertex `w = (f e).snd`
cannot collide, because `deg(w) ≥ 3`. -/
lemma tri_third_darts_ne (rot : Equiv.Perm G.Dart)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (e : G.Dart) :
    rot ((faceSuccessor rot)^[2] e) ≠ (faceSuccessor rot e).symm := by
  intro heq
  set f := faceSuccessor rot
  have h1 : rot (f e).symm = f^[2] e := rfl
  have h2 : rot^[2] (f^[2] e) = f^[2] e := by
    change rot (rot (f^[2] e)) = f^[2] e
    rw [heq]
    exact h1
  have hdvd : Function.minimalPeriod rot (f^[2] e) ∣ 2 :=
    Function.isPeriodicPt_iff_minimalPeriod_dvd.mp h2
  have hpos : 0 < Function.minimalPeriod rot (f^[2] e) := by
    rw [rot_minimalPeriod_eq_deg rot hrot]
    have := hdeg3 (f^[2] e).fst
    omega
  have hle2 : Function.minimalPeriod rot (f^[2] e) ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  rw [rot_minimalPeriod_eq_deg rot hrot] at hle2
  have := hdeg3 (f^[2] e).fst
  omega

/-- Auxiliary contradiction: if a triangle dart `e` has `rot^[2] e` on a `≥ 20`-gon
and `rot^[2] e.symm` on a `≥ 20`-gon (with `deg(e.fst) = 3` or `rot^[3] e = d₁`...), specifically
if `faceSize rot (rot⁻¹ e) ≥ 20` and `faceSize rot (rot (f e)) ≥ 20`, contradiction! -/
lemma no_tri_between_large (rot : Equiv.Perm G.Dart)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    (e : G.Dart) (htri : faceSize rot e = 3)
    (hL : 12 ≤ faceSize rot (rot⁻¹ e))
    (hR : 12 ≤ faceSize rot (rot (faceSuccessor rot e))) : False := by
  set f := faceSuccessor rot
  have hf3 : f^[3] e = e := by
    rw [← htri, faceSize_eq_minimalPeriod rot e]
    exact Function.iterate_minimalPeriod
  -- f (f^[2] e) = e => rot (f^[2] e).symm = e => (f^[2] e).symm = rot⁻¹ e
  have hsymm : (f^[2] e).symm = rot⁻¹ e := by
    apply rot.injective
    rw [perm_apply_inv']
    exact hf3
  -- At vertex w = (f^[2] e).fst = (f e).snd:
  -- dart 1: rot (f^[2] e), face = faceOf (f^[2] e).symm = faceOf (rot⁻¹ e)
  -- dart 2: (f e).symm, face = faceOf (rot (f e))
  have hsz1 : faceSize rot (rot (f^[2] e)) = faceSize rot (rot⁻¹ e) := by
    rw [faceSize_rot_eq_symm, hsymm]
  have hsz2 : faceSize rot (f e).symm = faceSize rot (rot (f e)) :=
    (faceSize_rot_eq_symm rot (f e)).symm
  have hfst : (rot (f^[2] e)).fst = (f e).symm.fst := by
    rw [rot_fst rot hrot]
    change (f (f e)).fst = (f e).snd
    exact faceSuccessor_fst rot hrot (f e)
  exact no_two_large_faces rot hdeg3 hface hpos
    (tri_third_darts_ne rot hdeg3 hrot e) hfst (hsz1 ▸ hL) (hsz2 ▸ hR)

/-- If `e` connects two `≥ 20`-gons and is NOT on the first `≥ 20`-gon, then `e` cannot have
one side of size `3` and the other side `≥ 4`. -/
lemma big_close_no_3_ge4 (rot : Equiv.Perm G.Dart)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    {d₁ d₂ e : G.Dart}
    (hd₁ : 20 ≤ faceSize rot d₁) (hd₂ : 20 ≤ faceSize rot d₂)
    (hfst1 : e.fst = d₁.fst) (hfst2 : e.snd = d₂.fst)
    (hne1 : faceOf rot e ≠ faceOf rot d₁) (hne1' : faceOf rot e.symm ≠ faceOf rot d₁)
    (htri : faceSize rot e = 3) (hb : 4 ≤ faceSize rot e.symm) : False := by
  -- At e.fst: e (3), rot e (≥ 4), d₁ (≥ 20) => deg = 3 and rot⁻¹ e = d₁
  have h1 := classify_large_vertex rot hdeg3 hrot hface hpos d₁ hd₁
  have hdeg1 : Nat.card (G.neighborSet d₁.fst) = 3 := by
    rcases h1 with ⟨h3, _⟩ | ⟨h4, h41, h42, h43⟩
    · exact h3
    · exfalso
      obtain ⟨i, hi, heq⟩ := exists_rot_iterate_of_fst_eq rot hrot (show (rot e).fst = d₁.fst by
        rw [rot_fst rot hrot, hfst1])
      rw [h4] at hi
      have hsz : faceSize rot (rot e) = faceSize rot e.symm := faceSize_rot_eq_symm rot e
      interval_cases i
      · simp only [Function.iterate_zero, id_eq] at heq
        exact hne1' ((faceOf_rot_eq_symm rot e).symm.trans (congrArg (faceOf rot) heq.symm))
      · simp only [Function.iterate_one] at heq; rw [← heq] at hsz; omega
      · change rot (rot d₁) = rot e at heq; rw [← heq] at hsz; omega
      · change rot (rot (rot d₁)) = rot e at heq; rw [← heq] at hsz; omega
  have hrot_inv_e : rot⁻¹ e = d₁ := by
    obtain ⟨i, hi, heq⟩ := exists_rot_iterate_of_fst_eq rot hrot hfst1
    rw [hdeg1] at hi
    have hrot3 : ∀ x : G.Dart, x.fst = d₁.fst → rot^[3] x = x := fun x hx => by
      have := rot_iterate_deg rot hrot x
      rw [hx, hdeg1] at this; exact this
    interval_cases i
    · simp only [Function.iterate_zero, id_eq] at heq
      exact (hne1 (congrArg (faceOf rot) heq.symm)).elim
    · simp only [Function.iterate_one] at heq
      rw [← heq, perm_inv_apply']
    · exfalso
      change rot (rot d₁) = e at heq
      have hre : rot e = d₁ := by rw [← heq]; exact hrot3 d₁ rfl
      exact hne1' ((faceOf_rot_eq_symm rot e).symm.trans (congrArg (faceOf rot) hre))
  -- At e.snd = d₂.fst: e.symm (≥ 4), rot e.symm = f e (3), d₂ (≥ 20) => deg = 3 and rot (f e) = d₂
  have hne2 : faceOf rot e.symm ≠ faceOf rot d₂ := by
    intro heq
    have : faceSize rot e.symm = faceSize rot d₂ := faceSize_congr rot heq
    have hre_fst : (rot e).fst = d₁.fst := by rw [rot_fst rot hrot, hfst1]
    have hre_ne : rot e ≠ d₁ := fun h => hne1' ((faceOf_rot_eq_symm rot e).symm.trans (congrArg (faceOf rot) h))
    have hsz : faceSize rot (rot e) = faceSize rot e.symm := faceSize_rot_eq_symm rot e
    exact no_two_large_faces rot hdeg3 hface hpos hre_ne hre_fst (by omega) (by omega)
  have hne2' : faceOf rot (faceSuccessor rot e) ≠ faceOf rot d₂ := by
    intro heq
    have := faceSize_congr rot heq
    rw [faceSize_faceSuccessor, htri] at this
    omega
  have h2 := classify_large_vertex rot hdeg3 hrot hface hpos d₂ hd₂
  have hdeg2 : Nat.card (G.neighborSet d₂.fst) = 3 := by
    rcases h2 with ⟨h3, _⟩ | ⟨h4, h41, h42, h43⟩
    · exact h3
    · exfalso
      obtain ⟨i, hi, heq⟩ := exists_rot_iterate_of_fst_eq rot hrot (show e.symm.fst = d₂.fst from hfst2)
      rw [h4] at hi
      interval_cases i
      · simp only [Function.iterate_zero, id_eq] at heq
        exact hne2 (congrArg (faceOf rot) heq.symm)
      · simp only [Function.iterate_one] at heq; rw [← heq] at hb; omega
      · change rot (rot d₂) = e.symm at heq; rw [← heq] at hb; omega
      · change rot (rot (rot d₂)) = e.symm at heq; rw [← heq] at hb; omega
  have hrot_fe : rot (faceSuccessor rot e) = d₂ := by
    obtain ⟨i, hi, heq⟩ := exists_rot_iterate_of_fst_eq rot hrot (show e.symm.fst = d₂.fst from hfst2)
    rw [hdeg2] at hi
    have hrot3 : rot^[3] d₂ = d₂ := by
      have := rot_iterate_deg rot hrot d₂; rw [hdeg2] at this; exact this
    interval_cases i
    · simp only [Function.iterate_zero, id_eq] at heq
      exact (hne2 (congrArg (faceOf rot) heq.symm)).elim
    · simp only [Function.iterate_one] at heq
      change rot (rot e.symm) = d₂
      rw [← heq]
      exact hrot3
    · exfalso
      change rot (rot d₂) = e.symm at heq
      have hfe_eq : faceSuccessor rot e = d₂ := by
        change rot e.symm = d₂; rw [← heq]; exact hrot3
      exact hne2' (congrArg (faceOf rot) hfe_eq)
  exact no_tri_between_large rot hdeg3 hrot hface hpos e htri
    (by rw [hrot_inv_e]; omega) (by rw [hrot_fe]; omega)

/-- Case 2 of Lemma 2.4: if `e` has triangles on both sides and connects two `≥ 20`-gons
(not on the first), neither endpoint can have degree `3`. -/
lemma big_close_no_33_deg3 (rot : Equiv.Perm G.Dart)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    {d₁ d₂ e : G.Dart}
    (hd₁ : 20 ≤ faceSize rot d₁) (hd₂ : 20 ≤ faceSize rot d₂)
    (hfst1 : e.fst = d₁.fst) (hfst2 : e.snd = d₂.fst)
    (htri1 : faceSize rot e = 3) (htri2 : faceSize rot e.symm = 3)
    (hdeg1 : Nat.card (G.neighborSet d₁.fst) = 3) : False := by
  -- At d₁.fst (deg 3): e (size 3), rot e (size 3), so d₁ = rot⁻¹ e = rot (rot e)
  have hrot3_1 : rot^[3] d₁ = d₁ := by
    have := rot_iterate_deg rot hrot d₁; rw [hdeg1] at this; exact this
  have hd1_eq : rot⁻¹ e = d₁ ∧ rot (rot e) = d₁ := by
    obtain ⟨i, hi, heq⟩ := exists_rot_iterate_of_fst_eq rot hrot hfst1
    rw [hdeg1] at hi
    interval_cases i
    · simp only [Function.iterate_zero, id_eq] at heq
      rw [heq] at hd₁; omega
    · simp only [Function.iterate_one] at heq
      refine ⟨by rw [← heq, perm_inv_apply'], by rw [← heq]; exact hrot3_1⟩
    · exfalso
      change rot (rot d₁) = e at heq
      have hre : rot e = d₁ := by rw [← heq]; exact hrot3_1
      have := faceSize_rot_eq_symm rot e
      rw [hre] at this; omega
  -- At d₂.fst: deg is 3 or 4
  have h2 := classify_large_vertex rot hdeg3 hrot hface hpos d₂ hd₂
  rcases h2 with ⟨hdeg2, _⟩ | ⟨hdeg2, _, _, _⟩
  · -- deg(d₂.fst) = 3: rot (rot e.symm) = d₂, use triangle e
    have hrot3_2 : rot^[3] d₂ = d₂ := by
      have := rot_iterate_deg rot hrot d₂; rw [hdeg2] at this; exact this
    have hR : rot (faceSuccessor rot e) = d₂ := by
      obtain ⟨i, hi, heq⟩ := exists_rot_iterate_of_fst_eq rot hrot (show e.symm.fst = d₂.fst from hfst2)
      rw [hdeg2] at hi
      interval_cases i
      · simp only [Function.iterate_zero, id_eq] at heq; rw [heq] at hd₂; omega
      · simp only [Function.iterate_one] at heq; change rot (rot e.symm) = d₂; rw [← heq]; exact hrot3_2
      · exfalso
        change rot (rot d₂) = e.symm at heq
        have : rot e.symm = d₂ := by rw [← heq]; exact hrot3_2
        have hsz : faceSize rot (rot e.symm) = faceSize rot e := by
          simpa using faceSize_rot_eq_symm rot e.symm
        rw [this] at hsz; omega
    exact no_tri_between_large rot hdeg3 hrot hface hpos e htri1
      (by rw [hd1_eq.1]; omega) (by rw [hR]; omega)
  · -- deg(d₂.fst) = 4: either rot (f e) = d₂ (use triangle e) or rot⁻¹ e.symm = d₂ (use triangle e.symm)
    have hrot4_2 : rot^[4] d₂ = d₂ := by
      have := rot_iterate_deg rot hrot d₂; rw [hdeg2] at this; exact this
    obtain ⟨i, hi, heq⟩ := exists_rot_iterate_of_fst_eq rot hrot (show e.symm.fst = d₂.fst from hfst2)
    rw [hdeg2] at hi
    interval_cases i
    · simp only [Function.iterate_zero, id_eq] at heq; rw [heq] at hd₂; omega
    · -- e.symm = rot d₂ => rot⁻¹ e.symm = d₂, use triangle e.symm!
      simp only [Function.iterate_one] at heq
      have hL' : rot⁻¹ e.symm = d₂ := by rw [← heq, perm_inv_apply']
      have hR' : rot (faceSuccessor rot e.symm) = d₁ := by
        change rot (rot e.symm.symm) = d₁; simpa using hd1_eq.2
      exact no_tri_between_large rot hdeg3 hrot hface hpos e.symm htri2
        (by rw [hL']; omega) (by rw [hR']; omega)
    · -- e.symm = rot^[2] d₂ => rot (f e) = rot^[4] d₂ = d₂, use triangle e!
      change rot (rot d₂) = e.symm at heq
      have hR : rot (faceSuccessor rot e) = d₂ := by
        change rot (rot e.symm) = d₂; rw [← heq]; exact hrot4_2
      exact no_tri_between_large rot hdeg3 hrot hface hpos e htri1
        (by rw [hd1_eq.1]; omega) (by rw [hR]; omega)
    · -- e.symm = rot^[3] d₂ => rot e.symm = d₂, impossible since faceSize (rot e.symm) = 3
      change rot (rot (rot d₂)) = e.symm at heq
      have : rot e.symm = d₂ := by rw [← heq]; exact hrot4_2
      have hsz : faceSize rot (rot e.symm) = faceSize rot e := by
        simpa using faceSize_rot_eq_symm rot e.symm
      rw [this] at hsz; omega

/-- Helper: if a nonempty set `S ⊆ Fin n` is closed under `G.Adj` and `G.Connected`, then `S = univ`. -/
lemma eq_univ_of_adj_closed {S : Set (Fin n)} (hconn : G.Connected)
    (hne : S.Nonempty) (hclosed : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S) :
    ∀ v : Fin n, v ∈ S := by
  obtain ⟨u₀, hu₀⟩ := hne
  intro v
  obtain ⟨p⟩ := hconn u₀ v
  induction p with
  | nil => exact hu₀
  | @cons a b c hab p ih =>
    exact ih (hclosed a hu₀ b hab)

lemma cycleGraph_adj_of_ge2 {k : ℕ} [NeZero k] (hk : 2 ≤ k) (a b : Fin k) :
    (SimpleGraph.cycleGraph k).Adj a b ↔ a - b = 1 ∨ b - a = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  exact SimpleGraph.cycleGraph_adj

/-- Helper: build a graph isomorphism from a bijection `φ : α ≃ Fin n` when `H` is `k`-regular,
`φ` preserves adjacency, and every `φ a` has degree `k` in `G`. -/
noncomputable def iso_of_bij_regular {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (φ : α ≃ Fin n) (k : ℕ)
    (hHdeg : ∀ a : α, (Finset.univ.filter (H.Adj a)).card = k)
    (hGdeg : ∀ a : α, Nat.card (G.neighborSet (φ a)) = k)
    (hmap : ∀ a b : α, H.Adj a b → G.Adj (φ a) (φ b)) :
    G ≃g H := by
  classical
  refine (RelIso.mk φ ?_).symm
  intro a b
  constructor
  · intro hadj
    set NH := Finset.univ.filter (H.Adj a)
    set NG := Finset.univ.filter (G.Adj (φ a))
    have hsub : NH.image φ ⊆ NG := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmap a x (Finset.mem_filter.mp hx).2⟩
    have hNG_card : NG.card = k := by
      have : NG.card = Nat.card (G.neighborSet (φ a)) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        rfl
      rw [this, hGdeg a]
    have hcard_eq : (NH.image φ).card = NG.card := by
      rw [Finset.card_image_of_injective _ φ.injective, hHdeg a, hNG_card]
    have heq : NH.image φ = NG := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
    have hmem : φ b ∈ NH.image φ := by
      rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
    rcases Finset.mem_image.mp hmem with ⟨x, hx, hfx⟩
    have hxb : x = b := φ.injective hfx
    exact hxb ▸ (Finset.mem_filter.mp hx).2
  · exact hmap a b

/-- Helper: distinctness of `u i = (f^[i] d).fst` modulo `N = faceSize rot d` for `N ≥ 12`. -/
lemma face_verts_mod_inj (rot : Equiv.Perm G.Dart)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    (d : G.Dart) (hd : 12 ≤ faceSize rot d) :
    Function.Injective (fun i : Fin (faceSize rot d) => ((faceSuccessor rot)^[i.val] d).fst) := by
  intro i j hij
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · exact (face_verts_distinct rot hdeg3 hrot hface hpos d (Or.inr hd) i.val j.val hlt j.isLt hij).elim
  · exact Fin.ext heq
  · exact (face_verts_distinct rot hdeg3 hrot hface hpos d (Or.inr hd) j.val i.val hgt i.isLt hij.symm).elim

lemma faceSuccessor_inv_iterate_fst_eq (rot : Equiv.Perm G.Dart) (d : G.Dart) (k : ℕ) :
    (faceSuccessor rot).symm^[k] d =
      (faceSuccessor rot)^[(faceSize rot d - k % faceSize rot d) % faceSize rot d] d := by
  set f := faceSuccessor rot
  set N := faceSize rot d
  have hN : 0 < N := faceSize_pos rot d
  have hper : f^[N] d = d := faceSuccessor_iterate_faceSize rot d
  apply (f.injective.iterate k)
  have hL : f^[k] (f.symm^[k] d) = d := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply' (f := f.symm), Function.iterate_succ_apply (f := f),
        perm_apply_inv]
      exact ih
  rw [hL, ← Function.iterate_add_apply]
  have hmul : ∃ q : ℕ, k + (N - k % N) % N = N * q := by
    by_cases h0 : k % N = 0
    · refine ⟨k / N, ?_⟩
      rw [h0, Nat.sub_zero, Nat.mod_self, add_zero]
      have hdm := Nat.div_add_mod k N
      omega
    · refine ⟨k / N + 1, ?_⟩
      have hmod : k % N < N := Nat.mod_lt k hN
      have hlt : N - k % N < N := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hdm := Nat.div_add_mod k N
      rw [Nat.mul_succ]
      omega
  rcases hmul with ⟨q, hq⟩
  rw [hq]
  clear hq
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, hper]
    exact ih

/-- Case 3 of Lemma 2.4: a `(4, 4)` cross-edge between two `≥ 20`-gons forces `G` to be a prism. -/
lemma big_close_no_44 (rot : Equiv.Perm G.Dart)
    (hconn : G.Connected)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hnoprism : ∀ k ≥ 3, ¬ Nonempty (G ≃g (SimpleGraph.cycleGraph k).boxProd (⊤ : SimpleGraph (Fin 2))))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (heuler : n + Nat.card (Face rot) = Nat.card G.edgeSet + 2)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    {d₁ d₂ e : G.Dart}
    (hd₁ : 20 ≤ faceSize rot d₁) (hd₂ : 20 ≤ faceSize rot d₂)
    (hfst1 : e.fst = d₁.fst) (hfst2 : e.snd = d₂.fst)
    (hne1 : faceOf rot e ≠ faceOf rot d₁) (hne1' : faceOf rot e.symm ≠ faceOf rot d₁)
    (h4a : faceSize rot e = 4) (h4b : faceSize rot e.symm = 4) : False := by
  set f := faceSuccessor rot
  set N₁ := faceSize rot d₁
  set N₂ := faceSize rot d₂
  let P (x₁ x₂ ex : G.Dart) : Prop :=
    faceSize rot x₁ = N₁ ∧ faceSize rot x₂ = N₂ ∧
    ex.fst = x₁.fst ∧ ex.snd = x₂.fst ∧
    faceOf rot ex ≠ faceOf rot x₁ ∧ faceOf rot ex.symm ≠ faceOf rot x₁ ∧
    faceSize rot ex = 4 ∧ faceSize rot ex.symm = 4
  have hstep : ∀ x₁ x₂ ex : G.Dart, P x₁ x₂ ex →
      Nat.card (G.neighborSet x₁.fst) = 3 ∧ Nat.card (G.neighborSet x₂.fst) = 3 ∧
      ex = rot x₁ ∧ ex.symm = rot x₂ ∧
      curvature rot x₁.fst = (N₁ : ℚ)⁻¹ ∧ curvature rot x₂.fst = (N₂ : ℚ)⁻¹ ∧
      P (f x₁) (f.symm x₂) (f^[2] ex).symm := by
    intro x₁ x₂ ex ⟨hx1N, hx2N, hxf1, hxf2, hne, hne', hx4a, hx4b⟩
    have hx1_20 : 20 ≤ faceSize rot x₁ := by omega
    have hx2_20 : 20 ≤ faceSize rot x₂ := by omega
    -- Degree of x₁.fst is 3 and ex = rot x₁
    have h1 := classify_large_vertex rot hdeg3 hrot hface hpos x₁ hx1_20
    have hdeg1 : Nat.card (G.neighborSet x₁.fst) = 3 := by
      rcases h1 with ⟨h3, _⟩ | ⟨h4, h41, h42, h43⟩
      · exact h3
      · exfalso
        obtain ⟨i, hi, heq⟩ := exists_rot_iterate_of_fst_eq rot hrot hxf1
        rw [h4] at hi
        interval_cases i
        · simp only [Function.iterate_zero, id_eq] at heq; rw [heq] at hx1_20; omega
        · simp only [Function.iterate_one] at heq; rw [← heq] at hx4a; omega
        · change rot (rot x₁) = ex at heq; rw [← heq] at hx4a; omega
        · change rot (rot (rot x₁)) = ex at heq; rw [← heq] at hx4a; omega
    have hrot3_1 : rot^[3] x₁ = x₁ := by
      have := rot_iterate_deg rot hrot x₁; rw [hdeg1] at this; exact this
    have hex1 : ex = rot x₁ := by
      obtain ⟨i, hi, heq⟩ := exists_rot_iterate_of_fst_eq rot hrot hxf1
      rw [hdeg1] at hi
      interval_cases i
      · simp only [Function.iterate_zero, id_eq] at heq; rw [heq] at hx1_20; omega
      · simp only [Function.iterate_one] at heq; exact heq.symm
      · exfalso
        change rot (rot x₁) = ex at heq
        have : rot ex = x₁ := by rw [← heq]; exact hrot3_1
        have hsz := faceSize_rot_eq_symm rot ex
        rw [this] at hsz; omega
    -- Degree of x₂.fst is 3 and ex.symm = rot x₂
    have h2 := classify_large_vertex rot hdeg3 hrot hface hpos x₂ hx2_20
    have hdeg2 : Nat.card (G.neighborSet x₂.fst) = 3 := by
      rcases h2 with ⟨h3, _⟩ | ⟨h4, h41, h42, h43⟩
      · exact h3
      · exfalso
        obtain ⟨i, hi, heq⟩ := exists_rot_iterate_of_fst_eq rot hrot (show ex.symm.fst = x₂.fst from hxf2)
        rw [h4] at hi
        interval_cases i
        · simp only [Function.iterate_zero, id_eq] at heq; rw [heq] at hx2_20; omega
        · simp only [Function.iterate_one] at heq; rw [← heq] at hx4b; omega
        · change rot (rot x₂) = ex.symm at heq; rw [← heq] at hx4b; omega
        · change rot (rot (rot x₂)) = ex.symm at heq; rw [← heq] at hx4b; omega
    have hrot3_2 : rot^[3] x₂ = x₂ := by
      have := rot_iterate_deg rot hrot x₂; rw [hdeg2] at this; exact this
    have hex2 : ex.symm = rot x₂ := by
      obtain ⟨i, hi, heq⟩ := exists_rot_iterate_of_fst_eq rot hrot (show ex.symm.fst = x₂.fst from hxf2)
      rw [hdeg2] at hi
      interval_cases i
      · simp only [Function.iterate_zero, id_eq] at heq; rw [heq] at hx2_20; omega
      · simp only [Function.iterate_one] at heq; exact heq.symm
      · exfalso
        change rot (rot x₂) = ex.symm at heq
        have : rot ex.symm = x₂ := by rw [← heq]; exact hrot3_2
        have hsz : faceSize rot (rot ex.symm) = faceSize rot ex := by
          simpa using faceSize_rot_eq_symm rot ex.symm
        rw [this] at hsz; omega
    -- Curvatures at x₁.fst and x₂.fst
    have hcurv1 : curvature rot x₁.fst = (N₁ : ℚ)⁻¹ := by
      rw [curvature_deg3 rot hrot x₁ hdeg1, hx1N, ← hex1, hx4a, faceSize_rot_eq_symm, hx4b]
      push_cast; ring
    have hcurv2 : curvature rot x₂.fst = (N₂ : ℚ)⁻¹ := by
      rw [curvature_deg3 rot hrot x₂ hdeg2, hx2N, ← hex2, hx4b, faceSize_rot_eq_symm,
        SimpleGraph.Dart.symm_symm, hx4a]
      push_cast; ring
    -- Analyze the 4-gon ex, e₁ = f ex, e₂ = f^[2] ex, e₃ = f^[3] ex
    set e₁ := f ex
    set e₂ := f^[2] ex
    set e₃ := f^[3] ex
    have hf4 : f e₃ = ex := by
      change f^[4] ex = ex
      rw [← hx4a]
      exact faceSuccessor_iterate_faceSize rot ex
    have he3_symm : e₃.symm = x₁ := by
      apply rot.injective
      change f e₃ = rot x₁
      rw [hf4, hex1]
    have he1_symm : e₁.symm = f.symm x₂ := by
      apply f.injective
      rw [perm_apply_inv]
      change rot e₁ = x₂
      have : rot e₁ = rot (rot ex.symm) := rfl
      rw [this, hex2]
      exact hrot3_2
    have he2_fst : e₂.symm.fst = (f x₁).fst := by
      have h1' : e₂.symm.fst = e₂.snd := rfl
      have h2' : e₂.snd = e₃.fst := (faceSuccessor_fst rot hrot e₂).symm
      have h3' : e₃.fst = e₃.symm.snd := rfl
      rw [h1', h2', h3', he3_symm]
      exact (faceSuccessor_fst rot hrot x₁).symm
    have he2_snd : e₂.symm.snd = (f.symm x₂).fst := by
      have h1' : e₂.symm.snd = e₂.fst := rfl
      have h2' : e₂.fst = e₁.snd := faceSuccessor_fst rot hrot e₁
      have h3' : e₁.snd = e₁.symm.fst := rfl
      rw [h1', h2', h3', he1_symm]
    have he2_sz_symm : faceSize rot e₂.symm.symm = 4 := by
      rw [SimpleGraph.Dart.symm_symm]
      exact (faceSize_faceSuccessor_iterate rot ex 2).trans hx4a
    have hfx1_sz : faceSize rot (f x₁) = N₁ := (faceSize_faceSuccessor rot x₁).trans hx1N
    have hfx2_sz : faceSize rot (f.symm x₂) = N₂ := by
      have := faceSize_faceSuccessor rot (f.symm x₂)
      rw [perm_apply_inv] at this
      exact this.symm.trans hx2N
    have he2_ne_symm : faceOf rot e₂.symm.symm ≠ faceOf rot (f x₁) := by
      intro h; have := faceSize_congr rot h; rw [he2_sz_symm, hfx1_sz] at this; omega
    have he2_ne : faceOf rot e₂.symm ≠ faceOf rot (f x₁) := by
      intro h
      have heq_dart : e₂.symm = f x₁ := by
        by_contra hne_d
        have hsz := faceSize_congr rot h
        exact no_two_large_faces rot hdeg3 hface hpos hne_d he2_fst (by omega) (by omega)
      -- f x₁ = rot x₁.symm = rot e₃, and rot e₂.symm = f e₂ = e₃ => rot^[2] e₃ = e₃ => deg ≤ 2!
      have hfx1_eq : f x₁ = rot e₃ := by
        change rot x₁.symm = rot e₃; rw [← he3_symm, SimpleGraph.Dart.symm_symm]
      have hrot2 : rot^[2] e₃ = e₃ := by
        change rot (rot e₃) = e₃
        rw [← hfx1_eq, ← heq_dart]
        rfl
      have hdvd : Function.minimalPeriod rot e₃ ∣ 2 :=
        Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hrot2
      have hle2 : Function.minimalPeriod rot e₃ ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      rw [rot_minimalPeriod_eq_deg rot hrot] at hle2
      have := hdeg3 e₃.fst
      omega
    -- Finally faceSize rot e₂.symm must be 4 (since faceSize rot e₂.symm.symm = 4, only 3 or 4 allowed, and (3,4) is impossible!)
    have he2_sz : faceSize rot e₂.symm = 4 := by
      have hcl := classify_large_vertex rot hdeg3 hrot hface hpos (f x₁) (by omega)
      -- e₂.symm and rot e₂.symm (size 4) are the other two darts at (f x₁).fst
      have hre2_sz : faceSize rot (rot e₂.symm) = 4 := (faceSize_rot_eq_symm rot e₂.symm).trans he2_sz_symm
      have hdeg_fx1 : Nat.card (G.neighborSet (f x₁).fst) = 3 := by
        rcases hcl with ⟨h3, _⟩ | ⟨h4, h41, h42, h43⟩
        · exact h3
        · exfalso
          obtain ⟨i, hi, heq⟩ := exists_rot_iterate_of_fst_eq rot hrot (show (rot e₂.symm).fst = (f x₁).fst by
            rw [rot_fst rot hrot, he2_fst])
          rw [h4] at hi
          interval_cases i
          · simp only [Function.iterate_zero, id_eq] at heq; rw [heq] at hfx1_sz; omega
          · simp only [Function.iterate_one] at heq; rw [← heq] at hre2_sz; omega
          · change rot (rot (f x₁)) = rot e₂.symm at heq; rw [← heq] at hre2_sz; omega
          · change rot (rot (rot (f x₁))) = rot e₂.symm at heq; rw [← heq] at hre2_sz; omega
      have h34 : faceSize rot e₂.symm = 3 ∨ faceSize rot e₂.symm = 4 := by
        rcases hcl with ⟨_, hcases⟩ | ⟨h4, _⟩
        · have hrot3_fx : rot^[3] (f x₁) = f x₁ := by
            have := rot_iterate_deg rot hrot (f x₁); rw [hdeg_fx1] at this; exact this
          obtain ⟨i, hi, heq⟩ := exists_rot_iterate_of_fst_eq rot hrot he2_fst
          rw [hdeg_fx1] at hi
          interval_cases i
          · simp only [Function.iterate_zero, id_eq] at heq
            exact (he2_ne (congrArg (faceOf rot) heq.symm)).elim
          · simp only [Function.iterate_one] at heq
            rw [← heq] at hre2_sz ⊢
            rcases hcases with ⟨h3a, _⟩ | ⟨h3b, _⟩ | ⟨h4a', h4b'⟩
            · left; exact h3a
            · omega
            · right; exact h4a'
          · exfalso
            change rot (rot (f x₁)) = e₂.symm at heq
            have : rot e₂.symm = f x₁ := by rw [← heq]; exact hrot3_fx
            rw [this] at hre2_sz; omega
        · omega
      rcases h34 with h3 | h4
      · exact (big_close_no_3_ge4 rot hdeg3 hrot hface hpos (by omega) (by omega)
          he2_fst he2_snd he2_ne he2_ne_symm h3 (by omega)).elim
      · exact h4
    exact ⟨hdeg1, hdeg2, hex1, hex2, hcurv1, hcurv2,
      hfx1_sz, hfx2_sz, he2_fst, he2_snd, he2_ne, he2_ne_symm, he2_sz, he2_sz_symm⟩
  -- Iterate hstep for all k : ℕ
  have hP0 : P d₁ d₂ e := ⟨rfl, rfl, hfst1, hfst2, hne1, hne1', h4a, h4b⟩
  have hiter : ∀ k : ℕ, ∃ ek : G.Dart, P (f^[k] d₁) (f.symm^[k] d₂) ek := by
    intro k
    induction k with
    | zero => exact ⟨e, hP0⟩
    | succ k ih =>
      rcases ih with ⟨ek, hk⟩
      refine ⟨(f^[2] ek).symm, ?_⟩
      rw [Function.iterate_succ_apply' (f := f), Function.iterate_succ_apply' (f := f.symm)]
      exact (hstep _ _ _ hk).2.2.2.2.2.2
  -- Extract properties at every step k
  let u (k : ℕ) : Fin n := (f^[k] d₁).fst
  let w (k : ℕ) : Fin n := (f.symm^[k] d₂).fst
  have hu_prop : ∀ k : ℕ, Nat.card (G.neighborSet (u k)) = 3 ∧
      curvature rot (u k) = (N₁ : ℚ)⁻¹ ∧
      (rot (f^[k] d₁)).snd = w k ∧
      G.Adj (u k) (w k) ∧ G.Adj (u k) (u (k + 1)) := by
    intro k
    rcases hiter k with ⟨ek, hk⟩
    obtain ⟨hd1', _, hex1, _, hc1, _, _⟩ := hstep _ _ _ hk
    refine ⟨hd1', hc1, ?_, ?_, ?_⟩
    · rw [← hex1]; exact hk.2.2.2.1
    · have := ek.adj; rw [hk.2.2.1, hk.2.2.2.1] at this; exact this
    · have := (f^[k] d₁).adj
      have hnext : (f^[k] d₁).snd = u (k + 1) := by
        show (f^[k] d₁).snd = (f^[k + 1] d₁).fst
        rw [Function.iterate_succ_apply' (f := f)]
        exact (faceSuccessor_fst rot hrot _).symm
      rw [← hnext]; exact this
  have hw_prop : ∀ k : ℕ, Nat.card (G.neighborSet (w k)) = 3 ∧
      curvature rot (w k) = (N₂ : ℚ)⁻¹ ∧
      (rot (f.symm^[k] d₂)).snd = u k ∧
      G.Adj (w k) (u k) ∧ G.Adj (w (k + 1)) (w k) := by
    intro k
    rcases hiter k with ⟨ek, hk⟩
    obtain ⟨_, hd2', _, hex2, _, hc2, _⟩ := hstep _ _ _ hk
    refine ⟨hd2', hc2, ?_, ?_, ?_⟩
    · rw [← hex2]; exact hk.2.2.1
    · have := ek.symm.adj; rw [show ek.symm.fst = w k from hk.2.2.2.1,
        show ek.symm.snd = u k from hk.2.2.1] at this; exact this
    · have := (f.symm^[k + 1] d₂).adj
      have hnext : (f.symm^[k + 1] d₂).snd = w k := by
        change (f.symm^[k + 1] d₂).snd = (f.symm^[k] d₂).fst
        have h1' : (f (f.symm^[k + 1] d₂)).fst = (f.symm^[k + 1] d₂).snd := faceSuccessor_fst rot hrot _
        rw [← h1', Function.iterate_succ_apply' (f := f.symm), perm_apply_inv]
      rw [← hnext]; exact this
  -- Every neighbor of u k or w k stays in S = range u ∪ range w
  have hfN1 : f^[N₁] d₁ = d₁ := faceSuccessor_iterate_faceSize rot d₁
  have hfN2 : f.symm^[N₂] d₂ = d₂ := by
    rw [faceSuccessor_inv_iterate_fst_eq]; simp [N₂]
  have hu_per : ∀ k : ℕ, u (k + N₁) = u k := by
    intro k
    change (f^[k + N₁] d₁).fst = (f^[k] d₁).fst
    rw [Function.iterate_add_apply, hfN1]
  have hw_per : ∀ k : ℕ, w (k + N₂) = w k := by
    intro k
    change (f.symm^[k + N₂] d₂).fst = (f.symm^[k] d₂).fst
    rw [Function.iterate_add_apply, hfN2]
  have hu_nbrs : ∀ k : ℕ, ∀ v : Fin n, G.Adj (u k) v →
      v = u (k + 1) ∨ v = u (k + N₁ - 1) ∨ v = w k := by
    intro k v hadj
    let dv : G.Dart := ⟨(u k, v), hadj⟩
    have hdegk := (hu_prop k).1
    obtain ⟨i, hi, heq⟩ := exists_rot_iterate_of_fst_eq rot hrot (d := f^[k] d₁) (e := dv) rfl
    rw [hdegk] at hi
    interval_cases i
    · left
      simp only [Function.iterate_zero, id_eq] at heq
      have hsnd := congrArg (fun x : G.Dart => x.snd) heq
      have hnext : (f^[k] d₁).snd = u (k + 1) := by
        show (f^[k] d₁).snd = (f^[k + 1] d₁).fst
        rw [Function.iterate_succ_apply' (f := f)]
        exact (faceSuccessor_fst rot hrot _).symm
      exact hsnd.symm.trans hnext
    · right; right
      simp only [Function.iterate_one] at heq
      have hsnd := congrArg (fun x : G.Dart => x.snd) heq
      exact hsnd.symm.trans (hu_prop k).2.2.1
    · right; left
      have hprev : (f^[k + N₁ - 1] d₁).symm = rot^[2] (f^[k] d₁) := by
        have hrot3 : rot^[3] (f^[k] d₁) = f^[k] d₁ := by
          have := rot_iterate_deg rot hrot (f^[k] d₁); rw [hdegk] at this; exact this
        apply rot.injective
        change f (f^[k + N₁ - 1] d₁) = rot^[3] (f^[k] d₁)
        rw [hrot3, ← Function.iterate_succ_apply' (f := f),
          show (k + N₁ - 1).succ = k + N₁ by omega, Function.iterate_add_apply, hfN1]
      have hsnd := congrArg (fun x : G.Dart => x.snd) (hprev.trans heq)
      exact hsnd.symm
  have hw_nbrs : ∀ k : ℕ, ∀ v : Fin n, G.Adj (w k) v →
      v = w (k + 1) ∨ v = w (k + N₂ - 1) ∨ v = u k := by
    intro k v hadj
    let dv : G.Dart := ⟨(w k, v), hadj⟩
    have hdegk := (hw_prop k).1
    obtain ⟨i, hi, heq⟩ := exists_rot_iterate_of_fst_eq rot hrot (d := f.symm^[k] d₂) (e := dv) rfl
    rw [hdegk] at hi
    interval_cases i
    · right; left
      simp only [Function.iterate_zero, id_eq] at heq
      have hsnd := congrArg (fun x : G.Dart => x.snd) heq
      have h1' : (f.symm^[k] d₂).snd = (f (f.symm^[k] d₂)).fst := (faceSuccessor_fst rot hrot _).symm
      have h2' : f (f.symm^[k] d₂) = f.symm^[k + N₂ - 1] d₂ := by
        apply f.symm.injective
        rw [perm_inv_apply, ← Function.iterate_succ_apply' (f := f.symm),
          show (k + N₂ - 1).succ = k + N₂ by omega, Function.iterate_add_apply, hfN2]
      exact hsnd.symm.trans (h1'.trans (congrArg (fun x : G.Dart => x.fst) h2'))
    · right; right
      simp only [Function.iterate_one] at heq
      have hsnd := congrArg (fun x : G.Dart => x.snd) heq
      exact hsnd.symm.trans (hw_prop k).2.2.1
    · left
      have hnext : (f.symm^[k + 1] d₂).symm = rot^[2] (f.symm^[k] d₂) := by
        have hrot3 : rot^[3] (f.symm^[k] d₂) = f.symm^[k] d₂ := by
          have := rot_iterate_deg rot hrot (f.symm^[k] d₂); rw [hdegk] at this; exact this
        apply rot.injective
        change f (f.symm^[k + 1] d₂) = rot^[3] (f.symm^[k] d₂)
        rw [hrot3, Function.iterate_succ_apply' (f := f.symm), perm_apply_inv]
      have hsnd := congrArg (fun x : G.Dart => x.snd) (hnext.trans heq)
      exact hsnd.symm
  -- By connectedness, every vertex is in range u ∪ range w
  have hcover : ∀ v : Fin n, (∃ k : ℕ, u k = v) ∨ (∃ k : ℕ, w k = v) := by
    apply eq_univ_of_adj_closed hconn ⟨u 0, Or.inl ⟨0, rfl⟩⟩
    intro x hx y hxy
    rcases hx with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rcases hu_nbrs k y hxy with rfl | rfl | rfl
      · exact Or.inl ⟨k + 1, rfl⟩
      · exact Or.inl ⟨k + N₁ - 1, rfl⟩
      · exact Or.inr ⟨k, rfl⟩
    · rcases hw_nbrs k y hxy with rfl | rfl | rfl
      · exact Or.inr ⟨k + 1, rfl⟩
      · exact Or.inr ⟨k + N₂ - 1, rfl⟩
      · exact Or.inl ⟨k, rfl⟩
  -- f₁ ≠ f₂ by Gauss-Bonnet (otherwise every vertex is in range u, so ∑ curvature = 1 ≠ 2!)
  have hfaces_ne : faceOf rot d₁ ≠ faceOf rot d₂ := by
    intro hfeq
    have hcov_u : ∀ v : Fin n, ∃ i : Fin N₁, u i.val = v := by
      intro v
      have h_in_u : ∀ d' : G.Dart, faceOf rot d' = faceOf rot d₁ → ∃ i : Fin N₁, u i.val = d'.fst := by
        intro d' hd'
        have hsc : f.SameCycle d₁ d' := (faceOf_eq_iff rot d₁ d').mp hd'.symm
        obtain ⟨t, ht⟩ := hsc
        have hN1 : 0 < N₁ := faceSize_pos rot d₁
        let r := (t % (N₁ : ℤ)).toNat
        have hr : r < N₁ := by
          have h1 : 0 ≤ t % (N₁ : ℤ) := Int.emod_nonneg t (by exact_mod_cast hN1.ne')
          have h2 : t % (N₁ : ℤ) < (N₁ : ℤ) := Int.emod_lt_of_pos t (by exact_mod_cast hN1)
          omega
        refine ⟨⟨r, hr⟩, ?_⟩
        have hper1 : (f ^ (N₁ : ℤ)) d₁ = d₁ := by
          rw [zpow_natCast, Equiv.Perm.coe_pow]
          exact hfN1
        have hq : ∀ m : ℤ, (f ^ ((N₁ : ℤ) * m)) d₁ = d₁ := by
          intro m; rw [zpow_mul]
          induction m using Int.induction_on with
          | zero => simp
          | succ a ih => rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, hper1, ih]
          | pred a ih =>
            rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply]
            have hinv : ((f ^ (N₁ : ℤ))⁻¹ : Equiv.Perm G.Dart) d₁ = d₁ := by
              have := congrArg (⇑((f ^ (N₁ : ℤ))⁻¹ : Equiv.Perm G.Dart)) hper1
              simpa using this.symm
            rw [hinv, ih]
        have hdiv : t = t % (N₁ : ℤ) + (N₁ : ℤ) * (t / (N₁ : ℤ)) := by
          linarith [Int.emod_add_mul_ediv t (N₁ : ℤ)]
        have hnn : 0 ≤ t % (N₁ : ℤ) := Int.emod_nonneg t (by exact_mod_cast hN1.ne')
        have hcast : (r : ℤ) = t % (N₁ : ℤ) := Int.toNat_of_nonneg hnn
        have hfd : f^[r] d₁ = d' := by
          rw [← Equiv.Perm.coe_pow, ← zpow_natCast, hcast, ← ht]
          conv_rhs => rw [hdiv, zpow_add, Equiv.Perm.mul_apply, hq]
        exact congrArg (fun x : G.Dart => x.fst) hfd
      rcases hcover v with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact h_in_u (f^[k] d₁) (faceOf_faceSuccessor_iterate rot d₁ k)
      · have : faceOf rot (f.symm^[k] d₂) = faceOf rot d₁ := by
          rw [faceSuccessor_inv_iterate_fst_eq, faceOf_faceSuccessor_iterate, hfeq]
        exact h_in_u (f.symm^[k] d₂) this
    -- Now u : Fin N₁ → Fin n is bijective, so n = N₁ and ∑ curvature = N₁ * (1/N₁) = 1 ≠ 2!
    have hu_inj : Function.Injective (fun i : Fin N₁ => u i.val) :=
      face_verts_mod_inj rot hdeg3 hrot hface hpos d₁ (by omega)
    have hu_bij : Function.Bijective (fun i : Fin N₁ => u i.val) := ⟨hu_inj, hcov_u⟩
    have hn_eq : n = N₁ := by
      have := Fintype.card_of_bijective hu_bij
      simpa using this.symm
    have hsum := sum_curvature_eq_two rot heuler
    have hconst : ∀ v : Fin n, curvature rot v = (N₁ : ℚ)⁻¹ := by
      intro v; obtain ⟨i, rfl⟩ := hcov_u v; exact (hu_prop i.val).2.1
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hn_eq] at hsum
    have hN1_ne : (N₁ : ℚ) ≠ 0 := by exact_mod_cast (by omega : N₁ ≠ 0)
    rw [mul_inv_cancel₀ hN1_ne] at hsum
    norm_num at hsum
  -- Since f₁ ≠ f₂, range u and range w are disjoint!
  have hdisj : ∀ i j : ℕ, u i ≠ w j := by
    intro i j heq
    set x := f^[i] d₁
    set y := f.symm^[j] d₂
    have hfx : faceOf rot x = faceOf rot d₁ := faceOf_faceSuccessor_iterate rot d₁ i
    have hfy : faceOf rot y = faceOf rot d₂ := by
      change faceOf rot (f.symm^[j] d₂) = faceOf rot d₂
      rw [faceSuccessor_inv_iterate_fst_eq]; exact faceOf_faceSuccessor_iterate rot d₂ _
    have hne_xy : x ≠ y := fun h => hfaces_ne (hfx.symm.trans ((congrArg (faceOf rot) h).trans hfy))
    have hszx : faceSize rot x = N₁ := faceSize_congr rot hfx
    have hszy : faceSize rot y = N₂ := faceSize_congr rot hfy
    exact no_two_large_faces rot hdeg3 hface hpos hne_xy heq (by omega) (by omega)
  -- N₁ = N₂ since w(k) is uniquely determined by f^[k] d₁ (period N₁) and u(k) by (f⁻¹)^[k] d₂ (period N₂)!
  have hN_eq : N₁ = N₂ := by
    have hw_N1 : w N₁ = w 0 := by
      have h1 := (hu_prop N₁).2.2.1
      have h2 := (hu_prop 0).2.2.1
      rw [hfN1] at h1
      exact h1.symm.trans h2
    have hu_N2 : u N₂ = u 0 := by
      have h1 := (hw_prop N₂).2.2.1
      have h2 := (hw_prop 0).2.2.1
      rw [hfN2] at h1
      exact h1.symm.trans h2
    have h12 : N₁ % N₂ = 0 := by
      have hmod : w (N₁ % N₂) = w 0 := by
        have : w N₁ = w (N₁ % N₂) := by
          change (f.symm^[N₁] d₂).fst = (f.symm^[N₁ % N₂] d₂).fst
          rw [faceSuccessor_inv_iterate_fst_eq, faceSuccessor_inv_iterate_fst_eq, Nat.mod_mod]
        exact this.symm.trans hw_N1
      have hsub : w (N₁ % N₂) = (f^[(N₂ - N₁ % N₂) % N₂] d₂).fst := by
        change (f.symm^[N₁ % N₂] d₂).fst = _
        rw [faceSuccessor_inv_iterate_fst_eq, Nat.mod_mod]
      have hN2pos : 0 < N₂ := faceSize_pos rot d₂
      have hinj := face_verts_mod_inj rot hdeg3 hrot hface hpos d₂ (by omega)
      have heq := hinj (a₁ := ⟨(N₂ - N₁ % N₂) % N₂, Nat.mod_lt _ hN2pos⟩) (a₂ := ⟨0, hN2pos⟩)
        (hsub.symm.trans hmod)
      have hval : (N₂ - N₁ % N₂) % N₂ = 0 := congrArg Fin.val heq
      have hlt : N₁ % N₂ < N₂ := Nat.mod_lt N₁ hN2pos
      by_contra hne0
      have hlt2 : N₂ - N₁ % N₂ < N₂ := by omega
      rw [Nat.mod_eq_of_lt hlt2] at hval
      omega
    have h21 : N₂ % N₁ = 0 := by
      have hmod : u (N₂ % N₁) = u 0 := by
        have hq : u N₂ = u (N₂ % N₁) := by
          have hper' : ∀ q r : ℕ, u (r + N₁ * q) = u r := by
            intro q r; induction q with
            | zero => simp
            | succ q ih => rw [Nat.mul_succ, ← add_assoc, hu_per, ih]
          have hdm : N₂ = N₂ % N₁ + N₁ * (N₂ / N₁) := by
            linarith [Nat.div_add_mod N₂ N₁]
          conv_lhs => rw [hdm, hper']
        exact hq.symm.trans hu_N2
      have hN1pos : 0 < N₁ := faceSize_pos rot d₁
      have hinj := face_verts_mod_inj rot hdeg3 hrot hface hpos d₁ (by omega)
      have heq := hinj (a₁ := ⟨N₂ % N₁, Nat.mod_lt _ hN1pos⟩) (a₂ := ⟨0, hN1pos⟩) hmod
      exact congrArg Fin.val heq
    exact Nat.dvd_antisymm (Nat.dvd_of_mod_eq_zero h21) (Nat.dvd_of_mod_eq_zero h12)
  -- Build the prism isomorphism G ≃g (cycleGraph N₁).boxProd (⊤ : SimpleGraph (Fin 2))!
  have hN1_ge3 : 3 ≤ N₁ := by omega
  have _ : NeZero N₁ := ⟨by omega⟩
  classical
  have hcyc_iff : ∀ a b : Fin N₁, (SimpleGraph.cycleGraph N₁).Adj a b ↔ a - b = 1 ∨ b - a = 1 :=
    cycleGraph_adj_of_ge2 (k := N₁) (by omega)
  let φfun : Fin N₁ × Fin 2 → Fin n := fun p => if p.2 = 0 then u p.1.val else w p.1.val
  have hu_inj : Function.Injective (fun i : Fin N₁ => u i.val) :=
    face_verts_mod_inj rot hdeg3 hrot hface hpos d₁ (by omega)
  have hw_inj : Function.Injective (fun i : Fin N₁ => w i.val) := by
    intro i j hij
    have hi2 : i.val < N₂ := hN_eq ▸ i.isLt
    have hj2 : j.val < N₂ := hN_eq ▸ j.isLt
    have hN2pos : 0 < N₂ := faceSize_pos rot d₂
    have hsub : ∀ k : ℕ, w k = (f^[(N₂ - k % N₂) % N₂] d₂).fst := fun k => by
      change (f.symm^[k] d₂).fst = _; rw [faceSuccessor_inv_iterate_fst_eq]
    have hij' : (f^[(N₂ - i.val % N₂) % N₂] d₂).fst = (f^[(N₂ - j.val % N₂) % N₂] d₂).fst :=
      (hsub i.val).symm.trans (hij.trans (hsub j.val))
    have hinj := face_verts_mod_inj rot hdeg3 hrot hface hpos d₂ (by omega)
    have hval : (N₂ - i.val % N₂) % N₂ = (N₂ - j.val % N₂) % N₂ :=
      congrArg Fin.val (hinj (a₁ := ⟨(N₂ - i.val % N₂) % N₂, Nat.mod_lt _ hN2pos⟩)
        (a₂ := ⟨(N₂ - j.val % N₂) % N₂, Nat.mod_lt _ hN2pos⟩) hij')
    have hval' : (N₂ - i.val) % N₂ = (N₂ - j.val) % N₂ := by
      rwa [Nat.mod_eq_of_lt hi2, Nat.mod_eq_of_lt hj2] at hval
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · exact Fin.ext (hi0.trans hj0.symm)
    · rw [hi0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval'; omega
    · rw [hj0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval'; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval'
      exact Fin.ext (by omega)
  have hφ_inj : Function.Injective φfun := by
    rintro ⟨i, b⟩ ⟨j, c⟩ hij
    fin_cases b <;> fin_cases c
    · change u i.val = u j.val at hij; exact Prod.ext (hu_inj hij) rfl
    · change u i.val = w j.val at hij; exact (hdisj i.val j.val hij).elim
    · change w i.val = u j.val at hij; exact (hdisj j.val i.val hij.symm).elim
    · change w i.val = w j.val at hij; exact Prod.ext (hw_inj hij) rfl
  have hφ_surj : Function.Surjective φfun := by
    intro v
    rcases hcover v with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨(⟨k % N₁, Nat.mod_lt _ (by omega)⟩, 0), ?_⟩
      change u (k % N₁) = u k
      have hper' : ∀ q r : ℕ, u (r + N₁ * q) = u r := by
        intro q r; induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, ← add_assoc, hu_per, ih]
      have hdm : k = k % N₁ + N₁ * (k / N₁) := by linarith [Nat.div_add_mod k N₁]
      conv_rhs => rw [hdm, hper']
    · refine ⟨(⟨k % N₁, Nat.mod_lt _ (by omega)⟩, 1), ?_⟩
      change w (k % N₁) = w k
      have hper' : ∀ q r : ℕ, w (r + N₂ * q) = w r := by
        intro q r; induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, ← add_assoc, hw_per, ih]
      have hdm : k = k % N₂ + N₂ * (k / N₂) := by linarith [Nat.div_add_mod k N₂]
      conv_rhs => rw [hdm, hper']
      rw [hN_eq]
  let φ : Fin N₁ × Fin 2 ≃ Fin n := Equiv.ofBijective φfun ⟨hφ_inj, hφ_surj⟩
  let H : SimpleGraph (Fin N₁ × Fin 2) := (SimpleGraph.cycleGraph N₁).boxProd (⊤ : SimpleGraph (Fin 2))
  have hH_adj : ∀ a b : Fin N₁ × Fin 2, H.Adj a b → G.Adj (φ a) (φ b) := by
    rintro ⟨i, b⟩ ⟨j, c⟩ hadj
    rcases hadj with ⟨hcyc, rfl⟩ | ⟨htop, rfl⟩
    · have hstep_cyc : (i + 1 = j) ∨ (j + 1 = i) := by
        change (SimpleGraph.cycleGraph N₁).Adj i j at hcyc
        rw [hcyc_iff] at hcyc
        rcases hcyc with h1 | h2
        · right; have h1' := eq_add_of_sub_eq h1; rw [h1']; abel
        · left; have h2' := eq_add_of_sub_eq h2; rw [h2']; abel
      have h1val : (1 : Fin N₁).val = 1 := by
        show 1 % N₁ = 1; exact Nat.mod_eq_of_lt (by omega)
      have hu_step : ∀ t : Fin N₁, G.Adj (u t.val) (u (t + 1).val) := by
        intro t
        have hval : (t + 1).val = (t.val + 1) % N₁ := by
          rw [Fin.val_add, h1val]
        have hu_mod : u ((t.val + 1) % N₁) = u (t.val + 1) := by
          by_cases hlt : t.val + 1 < N₁
          · rw [Nat.mod_eq_of_lt hlt]
          · have heq : t.val + 1 = N₁ := by omega
            rw [heq, Nat.mod_self]; simpa using (hu_per 0).symm
        rw [hval, hu_mod]
        exact (hu_prop t.val).2.2.2.2
      have hw_step : ∀ t : Fin N₁, G.Adj (w (t + 1).val) (w t.val) := by
        intro t
        have hval : (t + 1).val = (t.val + 1) % N₁ := by
          rw [Fin.val_add, h1val]
        have hw_mod : w ((t.val + 1) % N₁) = w (t.val + 1) := by
          by_cases hlt : t.val + 1 < N₁
          · rw [Nat.mod_eq_of_lt hlt]
          · have heq : t.val + 1 = N₁ := by omega
            rw [heq, Nat.mod_self, hN_eq]; simpa using (hw_per 0).symm
        rw [hval, hw_mod]
        exact (hw_prop t.val).2.2.2.2
      fin_cases b
      · change G.Adj (u i.val) (u j.val)
        rcases hstep_cyc with rfl | rfl
        · exact hu_step i
        · exact (hu_step j).symm
      · change G.Adj (w i.val) (w j.val)
        rcases hstep_cyc with rfl | rfl
        · exact (hw_step i).symm
        · exact hw_step j
    · fin_cases b <;> fin_cases c
      · exact (htop rfl).elim
      · exact (hu_prop i.val).2.2.2.1
      · exact (hw_prop i.val).2.2.2.1
      · exact (htop rfl).elim
  have hHdeg : ∀ a : Fin N₁ × Fin 2, (Finset.univ.filter (H.Adj a)).card = 3 := by
    rintro ⟨i, b⟩
    have hset : Finset.univ.filter (H.Adj (i, b)) = {(i + 1, b), (i - 1, b), (i, 1 - b)} := by
      ext ⟨j, c⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro hadj
        rcases hadj with ⟨hcyc, rfl⟩ | ⟨htop, rfl⟩
        · change (SimpleGraph.cycleGraph N₁).Adj i j at hcyc
          rw [hcyc_iff] at hcyc
          rcases hcyc with h1 | h2
          · right; left; exact ⟨by have h1' := eq_add_of_sub_eq h1; rw [h1']; abel, rfl⟩
          · left; exact ⟨by have h2' := eq_add_of_sub_eq h2; rw [h2']; abel, rfl⟩
        · right; right; refine ⟨rfl, ?_⟩; fin_cases b <;> fin_cases c <;> simp_all
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · left; refine ⟨?_, rfl⟩; change (SimpleGraph.cycleGraph N₁).Adj i (i + 1); rw [hcyc_iff]; right; abel
        · left; refine ⟨?_, rfl⟩; change (SimpleGraph.cycleGraph N₁).Adj i (i - 1); rw [hcyc_iff]; left; abel
        · right; refine ⟨?_, rfl⟩; fin_cases b
          · exact (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 (1 - 0))
          · exact (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 1 (1 - 1))
    rw [hset]
    have hne12 : (i + 1, b) ≠ (i - 1, b) := by
      intro h
      have h1 : i + 1 = i - 1 := congrArg Prod.fst h
      have h2 : (1 : Fin N₁) + 1 = 0 := by
        have := congrArg (fun x => x - i + 1) h1
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
      have h1val : (1 : Fin N₁).val = 1 := by show 1 % N₁ = 1; exact Nat.mod_eq_of_lt (by omega)
      have h3 : ((1 : Fin N₁) + 1).val = 0 := congrArg Fin.val h2
      rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)] at h3
      omega
    have hne13 : (i + 1, b) ≠ (i, 1 - b) := by
      intro h; have hb := congrArg Prod.snd h; fin_cases b <;> simp at hb
    have hne23 : (i - 1, b) ≠ (i, 1 - b) := by
      intro h; have hb := congrArg Prod.snd h; fin_cases b <;> simp at hb
    rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
      Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]
  have hGdeg : ∀ a : Fin N₁ × Fin 2, Nat.card (G.neighborSet (φ a)) = 3 := by
    rintro ⟨i, b⟩
    fin_cases b
    · exact (hu_prop i.val).1
    · exact (hw_prop i.val).1
  exact hnoprism N₁ hN1_ge3 ⟨iso_of_bij_regular H φ 3 hHdeg hGdeg hH_adj⟩

/-- Case 4 of Lemma 2.4: a `(3, 3)` cross-edge between two degree-4 vertices on `≥ 20`-gons
forces `G` to be an antiprism. -/
lemma big_close_no_33_deg4 (rot : Equiv.Perm G.Dart)
    (hconn : G.Connected)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hnoanti : ∀ k ≥ 3, ¬ Nonempty (G ≃g antiprismGraph k))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (heuler : n + Nat.card (Face rot) = Nat.card G.edgeSet + 2)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    {d₁ d₂ e : G.Dart}
    (hd₁ : 20 ≤ faceSize rot d₁) (hd₂ : 20 ≤ faceSize rot d₂)
    (hfst1 : e.fst = d₁.fst) (hfst2 : e.snd = d₂.fst)
    (htri1 : faceSize rot e = 3) (htri2 : faceSize rot e.symm = 3)
    (hdeg1 : Nat.card (G.neighborSet d₁.fst) = 4)
    (hdeg2 : Nat.card (G.neighborSet d₂.fst) = 4) : False := by
  set f := faceSuccessor rot
  -- Orientation A predicate: ex = rot x₁ and ex.symm = rot x₂, both deg 4, sizes ≥ 20, triangles on both sides
  let Q (x₁ x₂ ex : G.Dart) : Prop :=
    20 ≤ faceSize rot x₁ ∧ 20 ≤ faceSize rot x₂ ∧
    ex = rot x₁ ∧ ex.symm = rot x₂ ∧
    faceSize rot ex = 3 ∧ faceSize rot ex.symm = 3 ∧
    Nat.card (G.neighborSet x₁.fst) = 4 ∧ Nat.card (G.neighborSet x₂.fst) = 4
  -- Orientation B predicate: ex = rot^[2] x₁ and ex.symm = rot^[2] x₂
  let QB (x₁ x₂ ex : G.Dart) : Prop :=
    20 ≤ faceSize rot x₁ ∧ 20 ≤ faceSize rot x₂ ∧
    ex = rot (rot x₁) ∧ ex.symm = rot (rot x₂) ∧
    faceSize rot ex = 3 ∧ faceSize rot ex.symm = 3 ∧
    Nat.card (G.neighborSet x₁.fst) = 4 ∧ Nat.card (G.neighborSet x₂.fst) = 4
  have hB_to_A : ∀ x₁ x₂ ex : G.Dart, QB x₁ x₂ ex → Q (f.symm x₁) x₂ (f^[2] ex.symm) := by
    intro x₁ x₂ ex ⟨hx1, hx2, hex1, hex2, h3a, h3b, hd1', hd2'⟩
    have hrot4_1 : rot^[4] x₁ = x₁ := by
      have := rot_iterate_deg rot hrot x₁; rw [hd1'] at this; exact this
    have hrot4_2 : rot^[4] x₂ = x₂ := by
      have := rot_iterate_deg rot hrot x₂; rw [hd2'] at this; exact this
    set e' := f^[2] ex.symm
    have hfe : f ex.symm = rot ex := by simp [f, faceSuccessor_apply]
    -- (f ex.symm).symm = f.symm x₁ because f (f ex.symm).symm = rot (f ex.symm) = rot (rot ex) = rot^[4] x₁ = x₁
    have hfe_symm : (f ex.symm).symm = f.symm x₁ := by
      apply f.injective
      rw [perm_apply_inv]
      change rot (f ex.symm) = x₁
      rw [hfe, hex1]
      exact hrot4_1
    have he'_eq1 : e' = rot (f.symm x₁) := by
      rw [← hfe_symm]; rfl
    -- f e' = f^[3] ex.symm = ex.symm => rot e'.symm = rot (rot x₂) => e'.symm = rot x₂
    have hf3 : f e' = ex.symm := by
      change f^[3] ex.symm = ex.symm
      rw [← h3b]
      exact faceSuccessor_iterate_faceSize rot ex.symm
    have he'_eq2 : e'.symm = rot x₂ := by
      apply rot.injective
      change f e' = rot (rot x₂)
      rw [hf3, hex2]
    have hfx1_sz : faceSize rot (f.symm x₁) = faceSize rot x₁ := by
      have := faceSize_faceSuccessor rot (f.symm x₁)
      rw [perm_apply_inv] at this; exact this.symm
    have he'_sz1 : faceSize rot e' = 3 := (faceSize_faceSuccessor_iterate rot ex.symm 2).trans h3b
    have hcl2 := classify_large_vertex rot hdeg3 hrot hface hpos x₂ hx2
    have he'_sz2 : faceSize rot e'.symm = 3 := by
      rw [he'_eq2]
      rcases hcl2 with ⟨h3', _⟩ | ⟨_, h31, _, _⟩
      · omega
      · exact h31
    have hdeg_fx1 : Nat.card (G.neighborSet (f.symm x₁).fst) = 4 := by
      have hcl1 := classify_large_vertex rot hdeg3 hrot hface hpos (f.symm x₁) (by omega)
      rcases hcl1 with ⟨h3', _⟩ | ⟨h4', _⟩
      · exfalso
        have he'_fst : e'.fst = (f.symm x₁).fst := by rw [he'_eq1, rot_fst rot hrot]
        have he'_snd : e'.snd = x₂.fst := by
          change e'.symm.fst = x₂.fst; rw [he'_eq2, rot_fst rot hrot]
        exact big_close_no_33_deg3 rot hdeg3 hrot hface hpos (by omega) hx2 he'_fst he'_snd
          he'_sz1 he'_sz2 h3'
      · exact h4'
    exact ⟨by omega, hx2, he'_eq1, he'_eq2, he'_sz1, he'_sz2, hdeg_fx1, hd2'⟩
  -- Step from Q x₁ x₂ ex to QB x₂ (f x₁) (f ex), hence Q (f x₁) (f.symm x₂) (f^[2] (f ex).symm).symm!
  have hQ_step : ∀ x₁ x₂ ex : G.Dart, Q x₁ x₂ ex →
      curvature rot x₁.fst = (faceSize rot x₁ : ℚ)⁻¹ ∧
      curvature rot x₂.fst = (faceSize rot x₂ : ℚ)⁻¹ ∧
      (f ex).fst = x₂.fst ∧ (f ex).snd = (f x₁).fst ∧
      Q (f x₁) (f.symm x₂) (f^[2] (f ex).symm).symm := by
    intro x₁ x₂ ex ⟨hx1, hx2, hex1, hex2, h3a, h3b, hd1', hd2'⟩
    have hcl1 := classify_large_vertex rot hdeg3 hrot hface hpos x₁ hx1
    have hcl2 := classify_large_vertex rot hdeg3 hrot hface hpos x₂ hx2
    have hc1 : curvature rot x₁.fst = (faceSize rot x₁ : ℚ)⁻¹ := by
      rcases hcl1 with ⟨h3', _⟩ | ⟨_, h31, h32, h33⟩
      · omega
      · rw [curvature_deg4 rot hrot x₁ hd1', h31, h32, h33]; push_cast; ring
    have hc2 : curvature rot x₂.fst = (faceSize rot x₂ : ℚ)⁻¹ := by
      rcases hcl2 with ⟨h3', _⟩ | ⟨_, h31, h32, h33⟩
      · omega
      · rw [curvature_deg4 rot hrot x₂ hd2', h31, h32, h33]; push_cast; ring
    set e₁ := f ex
    have he1_eq1 : e₁ = rot (rot x₂) := by
      change rot ex.symm = rot (rot x₂); rw [hex2]
    have he1_fst : e₁.fst = x₂.fst := by
      rw [he1_eq1, rot_fst rot hrot, rot_fst rot hrot]
    -- (f^[2] ex).symm = x₁ because f (f^[2] ex) = ex = rot x₁
    have hf3 : f (f^[2] ex) = ex := by
      change f^[3] ex = ex; rw [← h3a]; exact faceSuccessor_iterate_faceSize rot ex
    have hf2_symm : (f^[2] ex).symm = x₁ := by
      apply rot.injective; change f (f^[2] ex) = rot x₁; rw [hf3, hex1]
    have he1_snd : e₁.snd = (f x₁).fst := by
      have h1' : e₁.snd = (f^[2] ex).fst := (faceSuccessor_fst rot hrot e₁).symm
      have h2' : (f^[2] ex).fst = (f^[2] ex).symm.snd := rfl
      rw [h1', h2', hf2_symm]
      exact (faceSuccessor_fst rot hrot x₁).symm
    have hfx1_sz : faceSize rot (f x₁) = faceSize rot x₁ := faceSize_faceSuccessor rot x₁
    have he1_sz1 : faceSize rot e₁ = 3 := (faceSize_faceSuccessor rot ex).trans h3a
    have he1_sz2 : faceSize rot e₁.symm = 3 := by
      rw [← faceSize_rot_eq_symm, he1_eq1]
      rcases hcl2 with ⟨h3', _⟩ | ⟨_, _, _, h33⟩
      · omega
      · exact h33
    have hdeg_fx1 : Nat.card (G.neighborSet (f x₁).fst) = 4 := by
      have hcl := classify_large_vertex rot hdeg3 hrot hface hpos (f x₁) (by omega)
      rcases hcl with ⟨h3', _⟩ | ⟨h4', _⟩
      · exfalso
        exact big_close_no_33_deg3 rot hdeg3 hrot hface hpos (by omega) hx2 he1_snd he1_fst
          he1_sz2 (by simpa using he1_sz1) h3'
      · exact h4'
    -- f x₁ = rot x₁.symm = rot (f^[2] ex) = rot (rot e₁.symm) => e₁.symm = rot^[2] (f x₁) since deg = 4!
    have he1_eq2 : e₁.symm = rot (rot (f x₁)) := by
      have hfx1_eq : f x₁ = rot (rot e₁.symm) := by
        change rot x₁.symm = rot (f e₁)
        rw [← hf2_symm, SimpleGraph.Dart.symm_symm]
        rfl
      have hrot4 : rot^[4] e₁.symm = e₁.symm := by
        have := rot_iterate_deg rot hrot e₁.symm
        rw [show e₁.symm.fst = (f x₁).fst from he1_snd, hdeg_fx1] at this
        exact this
      rw [hfx1_eq]
      exact hrot4.symm
    have hQB : QB x₂ (f x₁) e₁ :=
      ⟨hx2, by omega, he1_eq1, he1_eq2, he1_sz1, he1_sz2, hd2', hdeg_fx1⟩
    have hQA := hB_to_A x₂ (f x₁) e₁ hQB
    -- Swap Q (f.symm x₂) (f x₁) (f^[2] e₁.symm) to Q (f x₁) (f.symm x₂) (f^[2] e₁.symm).symm!
    refine ⟨hc1, hc2, he1_fst, he1_snd, ?_⟩
    exact ⟨hQA.2.1, hQA.1, hQA.2.2.2.1, by simpa using hQA.2.2.1,
      hQA.2.2.2.2.2.1, by simpa using hQA.2.2.2.2.1, hQA.2.2.2.2.2.2.2, hQA.2.2.2.2.2.2.1⟩
  -- Produce initial Q witness (either directly from (d₁, d₂, e) or via hB_to_A from Orientation B!)
  have hinit : ∃ x₁ x₂ ex : G.Dart, Q x₁ x₂ ex := by
    have hrot4_1 : rot^[4] d₁ = d₁ := by
      have := rot_iterate_deg rot hrot d₁; rw [hdeg1] at this; exact this
    have hrot4_2 : rot^[4] d₂ = d₂ := by
      have := rot_iterate_deg rot hrot d₂; rw [hdeg2] at this; exact this
    have he1_cases : e = rot d₁ ∨ e = rot (rot d₁) := by
      obtain ⟨i, hi, heq⟩ := exists_rot_iterate_of_fst_eq rot hrot hfst1
      rw [hdeg1] at hi
      interval_cases i
      · simp only [Function.iterate_zero, id_eq] at heq; rw [heq] at hd₁; omega
      · left; exact heq.symm
      · right; exact heq.symm
      · exfalso
        change rot (rot (rot d₁)) = e at heq
        have : rot e = d₁ := by rw [← heq]; exact hrot4_1
        have hsz := faceSize_rot_eq_symm rot e
        rw [this] at hsz; omega
    have he2_cases : e.symm = rot d₂ ∨ e.symm = rot (rot d₂) := by
      obtain ⟨i, hi, heq⟩ := exists_rot_iterate_of_fst_eq rot hrot (show e.symm.fst = d₂.fst from hfst2)
      rw [hdeg2] at hi
      interval_cases i
      · simp only [Function.iterate_zero, id_eq] at heq; rw [heq] at hd₂; omega
      · left; exact heq.symm
      · right; exact heq.symm
      · exfalso
        change rot (rot (rot d₂)) = e.symm at heq
        have : rot e.symm = d₂ := by rw [← heq]; exact hrot4_2
        have hsz : faceSize rot (rot e.symm) = faceSize rot e := by
          simpa using faceSize_rot_eq_symm rot e.symm
        rw [this] at hsz; omega
    rcases he1_cases with h1a | h1b <;> rcases he2_cases with h2a | h2b
    · exact ⟨d₁, d₂, e, hd₁, hd₂, h1a, h2a, htri1, htri2, hdeg1, hdeg2⟩
    · exfalso
      have hL : rot⁻¹ e = d₁ := by rw [h1a, perm_inv_apply']
      have hR : rot (f e) = d₂ := by change rot (rot e.symm) = d₂; rw [h2b]; exact hrot4_2
      exact no_tri_between_large rot hdeg3 hrot hface hpos e htri1
        (by rw [hL]; omega) (by rw [hR]; omega)
    · exfalso
      have hL : rot⁻¹ e.symm = d₂ := by rw [h2a, perm_inv_apply']
      have hR : rot (f e.symm) = d₁ := by change rot (rot e.symm.symm) = d₁; simp only [SimpleGraph.Dart.symm_symm]; rw [h1b]; exact hrot4_1
      exact no_tri_between_large rot hdeg3 hrot hface hpos e.symm htri2
        (by rw [hL]; omega) (by rw [hR]; omega)
    · exact ⟨f.symm d₁, d₂, f^[2] e.symm, hB_to_A d₁ d₂ e ⟨hd₁, hd₂, h1b, h2b, htri1, htri2, hdeg1, hdeg2⟩⟩
  -- Unpack initial Q witness and iterate!
  obtain ⟨x₁, x₂, ex₀, hQ0⟩ := hinit
  set N₁ := faceSize rot x₁
  set N₂ := faceSize rot x₂
  have hN1_20 : 20 ≤ N₁ := hQ0.1
  have hN2_20 : 20 ≤ N₂ := hQ0.2.1
  have hiter : ∀ k : ℕ, ∃ ek : G.Dart, Q (f^[k] x₁) (f.symm^[k] x₂) ek := by
    intro k
    induction k with
    | zero => exact ⟨ex₀, hQ0⟩
    | succ k ih =>
      rcases ih with ⟨ek, hk⟩
      refine ⟨(f^[2] (f ek).symm).symm, ?_⟩
      rw [Function.iterate_succ_apply' (f := f), Function.iterate_succ_apply' (f := f.symm)]
      exact (hQ_step _ _ _ hk).2.2.2.2
  let u (k : ℕ) : Fin n := (f^[k] x₁).fst
  let w (k : ℕ) : Fin n := (f.symm^[k] x₂).fst
  have hfN1 : f^[N₁] x₁ = x₁ := faceSuccessor_iterate_faceSize rot x₁
  have hfN2 : f.symm^[N₂] x₂ = x₂ := by rw [faceSuccessor_inv_iterate_fst_eq]; simp [N₂]
  have hu_per : ∀ k : ℕ, u (k + N₁) = u k := fun k => by
    change (f^[k + N₁] x₁).fst = (f^[k] x₁).fst; rw [Function.iterate_add_apply, hfN1]
  have hw_per : ∀ k : ℕ, w (k + N₂) = w k := fun k => by
    change (f.symm^[k + N₂] x₂).fst = (f.symm^[k] x₂).fst; rw [Function.iterate_add_apply, hfN2]
  have hu_prop : ∀ k : ℕ, Nat.card (G.neighborSet (u k)) = 4 ∧
      curvature rot (u k) = (N₁ : ℚ)⁻¹ ∧
      (rot (f^[k] x₁)).snd = w k ∧
      G.Adj (u k) (w k) ∧ G.Adj (u k) (u (k + 1)) ∧ G.Adj (w k) (u (k + 1)) := by
    intro k
    rcases hiter k with ⟨ek, hk⟩
    obtain ⟨hc1, _, hfe1, hfe2, _⟩ := hQ_step _ _ _ hk
    have hsz1 : faceSize rot (f^[k] x₁) = N₁ := faceSize_faceSuccessor_iterate rot x₁ k
    refine ⟨hk.2.2.2.2.2.2.1, hsz1 ▸ hc1, ?_, ?_, ?_, ?_⟩
    · rw [← hk.2.2.1]; change ek.symm.fst = w k; rw [hk.2.2.2.1, rot_fst rot hrot]
    · have hadj := ek.adj
      have h1' : ek.fst = u k := by rw [hk.2.2.1, rot_fst rot hrot]
      have h2' : ek.snd = w k := by change ek.symm.fst = w k; rw [hk.2.2.2.1, rot_fst rot hrot]
      rwa [h1', h2'] at hadj
    · have hadj := (f^[k] x₁).adj
      have hnext : (f^[k] x₁).snd = u (k + 1) := by
        show (f^[k] x₁).snd = (f^[k + 1] x₁).fst
        rw [Function.iterate_succ_apply' (f := f)]
        exact (faceSuccessor_fst rot hrot _).symm
      rwa [hnext] at hadj
    · have hadj := (f ek).adj
      have h2' : (f (f^[k] x₁)).fst = u (k + 1) := by
        show (f (f^[k] x₁)).fst = (f^[k + 1] x₁).fst
        rw [Function.iterate_succ_apply' (f := f)]
      rwa [hfe1, hfe2, h2'] at hadj
  have hw_prop : ∀ k : ℕ, Nat.card (G.neighborSet (w k)) = 4 ∧
      curvature rot (w k) = (N₂ : ℚ)⁻¹ ∧
      (rot (f.symm^[k] x₂)).snd = u k ∧
      G.Adj (w (k + 1)) (w k) := by
    intro k
    rcases hiter k with ⟨ek, hk⟩
    obtain ⟨_, hc2, _, _, _⟩ := hQ_step _ _ _ hk
    have hsz2 : faceSize rot (f.symm^[k] x₂) = N₂ := by
      rw [faceSuccessor_inv_iterate_fst_eq]; exact faceSize_faceSuccessor_iterate rot x₂ _
    refine ⟨hk.2.2.2.2.2.2.2, hsz2 ▸ hc2, ?_, ?_⟩
    · rw [← hk.2.2.2.1]; change ek.fst = u k; rw [hk.2.2.1, rot_fst rot hrot]
    · have hadj := (f.symm^[k + 1] x₂).adj
      have hnext : (f.symm^[k + 1] x₂).snd = w k := by
        change (f.symm^[k + 1] x₂).snd = (f.symm^[k] x₂).fst
        have h1' : (f (f.symm^[k + 1] x₂)).fst = (f.symm^[k + 1] x₂).snd := faceSuccessor_fst rot hrot _
        rw [← h1', Function.iterate_succ_apply' (f := f.symm), perm_apply_inv]
      rwa [hnext] at hadj
  -- Show every neighbor of u k or w k stays in range u ∪ range w!
  have hu_nbrs : ∀ k : ℕ, ∀ v : Fin n, G.Adj (u k) v →
      (∃ m : ℕ, u m = v) ∨ (∃ m : ℕ, w m = v) := by
    intro k v hadj
    let dv : G.Dart := ⟨(u k, v), hadj⟩
    have hdegk := (hu_prop k).1
    obtain ⟨i, hi, heq⟩ := exists_rot_iterate_of_fst_eq rot hrot (d := f^[k] x₁) (e := dv) rfl
    rw [hdegk] at hi
    interval_cases i
    · left
      simp only [Function.iterate_zero, id_eq] at heq
      have hsnd := congrArg (fun x : G.Dart => x.snd) heq
      have hnext : (f^[k] x₁).snd = u (k + 1) := by
        show (f^[k] x₁).snd = (f^[k + 1] x₁).fst
        rw [Function.iterate_succ_apply' (f := f)]
        exact (faceSuccessor_fst rot hrot _).symm
      exact ⟨k + 1, (hsnd.symm.trans hnext).symm⟩
    · right
      simp only [Function.iterate_one] at heq
      exact ⟨k, ((congrArg (fun x : G.Dart => x.snd) heq).symm.trans (hu_prop k).2.2.1).symm⟩
    · right
      -- Use step k' = k + N₁ - 1: f (f^[k'] x₁) = f^[k] x₁, and (f ek').symm = rot^[2] (f^[k] x₁)!
      set k' := k + N₁ - 1
      obtain ⟨ek', hk'⟩ := hiter k'
      have hfk' : f (f^[k'] x₁) = f^[k] x₁ := by
        rw [← Function.iterate_succ_apply' (f := f),
          show k'.succ = k + N₁ by omega, Function.iterate_add_apply, hfN1]
      have hf3' : f (f^[2] ek') = ek' := by
        change f^[3] ek' = ek'; rw [← hk'.2.2.2.2.1]; exact faceSuccessor_iterate_faceSize rot ek'
      have hf2_symm' : (f^[2] ek').symm = f^[k'] x₁ := by
        apply rot.injective; change f (f^[2] ek') = rot (f^[k'] x₁); rw [hf3', hk'.2.2.1]
      have hfx : f^[k] x₁ = rot (rot (f ek').symm) := by
        rw [← hfk']; change rot (f^[k'] x₁).symm = rot (f (f ek'))
        rw [← hf2_symm', SimpleGraph.Dart.symm_symm]; rfl
      have hrot4 : rot^[4] (f ek').symm = (f ek').symm := by
        have hfst' : (f ek').symm.fst = u k := by
          change (f ek').snd = u k
          rw [(hQ_step _ _ _ hk').2.2.2.1, hfk']
        have := rot_iterate_deg rot hrot (f ek').symm
        rw [hfst', hdegk] at this; exact this
      have hrot2_eq : rot^[2] (f^[k] x₁) = (f ek').symm := by
        change rot (rot (f^[k] x₁)) = (f ek').symm
        rw [hfx]; exact hrot4
      have hsnd := congrArg (fun x : G.Dart => x.snd) (hrot2_eq.symm.trans heq)
      have hfst_w : (f ek').symm.snd = w k' := (hQ_step _ _ _ hk').2.2.1
      exact ⟨k', hfst_w.symm.trans hsnd⟩
    · left
      have hprev : (f^[k + N₁ - 1] x₁).symm = rot^[3] (f^[k] x₁) := by
        have hrot4 : rot^[4] (f^[k] x₁) = f^[k] x₁ := by
          have := rot_iterate_deg rot hrot (f^[k] x₁); rw [hdegk] at this; exact this
        apply rot.injective
        change f (f^[k + N₁ - 1] x₁) = rot^[4] (f^[k] x₁)
        rw [hrot4, ← Function.iterate_succ_apply' (f := f),
          show (k + N₁ - 1).succ = k + N₁ by omega, Function.iterate_add_apply, hfN1]
      exact ⟨k + N₁ - 1, (congrArg (fun x : G.Dart => x.snd) (hprev.trans heq))⟩
  have hw_nbrs : ∀ k : ℕ, ∀ v : Fin n, G.Adj (w k) v →
      (∃ m : ℕ, u m = v) ∨ (∃ m : ℕ, w m = v) := by
    intro k v hadj
    let dv : G.Dart := ⟨(w k, v), hadj⟩
    have hdegk := (hw_prop k).1
    obtain ⟨i, hi, heq⟩ := exists_rot_iterate_of_fst_eq rot hrot (d := f.symm^[k] x₂) (e := dv) rfl
    rw [hdegk] at hi
    interval_cases i
    · right
      simp only [Function.iterate_zero, id_eq] at heq
      have hsnd := congrArg (fun x : G.Dart => x.snd) heq
      have h1' : (f.symm^[k] x₂).snd = (f (f.symm^[k] x₂)).fst := (faceSuccessor_fst rot hrot _).symm
      have h2' : f (f.symm^[k] x₂) = f.symm^[k + N₂ - 1] x₂ := by
        apply f.symm.injective
        rw [perm_inv_apply, ← Function.iterate_succ_apply' (f := f.symm),
          show (k + N₂ - 1).succ = k + N₂ by omega, Function.iterate_add_apply, hfN2]
      exact ⟨k + N₂ - 1, (hsnd.symm.trans (h1'.trans (congrArg (fun x : G.Dart => x.fst) h2'))).symm⟩
    · left
      simp only [Function.iterate_one] at heq
      exact ⟨k, ((congrArg (fun x : G.Dart => x.snd) heq).symm.trans (hw_prop k).2.2.1).symm⟩
    · left
      -- rot^[2] (f.symm^[k] x₂) = f ek, whose .snd is u (k + 1)!
      obtain ⟨ek, hk⟩ := hiter k
      have hfe_eq : f ek = rot^[2] (f.symm^[k] x₂) := by
        change rot ek.symm = rot (rot (f.symm^[k] x₂)); rw [hk.2.2.2.1]
      have hsnd := congrArg (fun x : G.Dart => x.snd) (hfe_eq.trans heq)
      have hu1 : (f ek).snd = u (k + 1) := by
        rw [(hQ_step _ _ _ hk).2.2.2.1]
        show (f (f^[k] x₁)).fst = (f^[k + 1] x₁).fst
        rw [Function.iterate_succ_apply' (f := f)]
      exact ⟨k + 1, hu1.symm.trans hsnd⟩
    · right
      have hnext : (f.symm^[k + 1] x₂).symm = rot^[3] (f.symm^[k] x₂) := by
        have hrot4 : rot^[4] (f.symm^[k] x₂) = f.symm^[k] x₂ := by
          have := rot_iterate_deg rot hrot (f.symm^[k] x₂); rw [hdegk] at this; exact this
        apply rot.injective
        change f (f.symm^[k + 1] x₂) = rot^[4] (f.symm^[k] x₂)
        rw [hrot4, Function.iterate_succ_apply' (f := f.symm), perm_apply_inv]
      exact ⟨k + 1, (congrArg (fun x : G.Dart => x.snd) (hnext.trans heq))⟩
  -- Connectedness covers every vertex
  have hcover : ∀ v : Fin n, (∃ k : ℕ, u k = v) ∨ (∃ k : ℕ, w k = v) := by
    apply eq_univ_of_adj_closed hconn ⟨u 0, Or.inl ⟨0, rfl⟩⟩
    intro x hx y hxy
    rcases hx with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact hu_nbrs k y hxy
    · exact hw_nbrs k y hxy
  -- Gauss-Bonnet forces faceOf rot x₁ ≠ faceOf rot x₂
  have hfaces_ne : faceOf rot x₁ ≠ faceOf rot x₂ := by
    intro hfeq
    have hcov_u : ∀ v : Fin n, ∃ i : Fin N₁, u i.val = v := by
      intro v
      have h_in_u : ∀ d' : G.Dart, faceOf rot d' = faceOf rot x₁ → ∃ i : Fin N₁, u i.val = d'.fst := by
        intro d' hd'
        have hsc : f.SameCycle x₁ d' := (faceOf_eq_iff rot x₁ d').mp hd'.symm
        obtain ⟨t, ht⟩ := hsc
        have hN1 : 0 < N₁ := faceSize_pos rot x₁
        let r := (t % (N₁ : ℤ)).toNat
        have hr : r < N₁ := by
          have h1 : 0 ≤ t % (N₁ : ℤ) := Int.emod_nonneg t (by exact_mod_cast hN1.ne')
          have h2 : t % (N₁ : ℤ) < (N₁ : ℤ) := Int.emod_lt_of_pos t (by exact_mod_cast hN1)
          omega
        refine ⟨⟨r, hr⟩, ?_⟩
        have hper1 : (f ^ (N₁ : ℤ)) x₁ = x₁ := by
          rw [zpow_natCast, Equiv.Perm.coe_pow]; exact hfN1
        have hq : ∀ m : ℤ, (f ^ ((N₁ : ℤ) * m)) x₁ = x₁ := by
          intro m; rw [zpow_mul]
          induction m using Int.induction_on with
          | zero => simp
          | succ a ih => rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, hper1, ih]
          | pred a ih =>
            rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply]
            have hinv : ((f ^ (N₁ : ℤ))⁻¹ : Equiv.Perm G.Dart) x₁ = x₁ := by
              have := congrArg (⇑((f ^ (N₁ : ℤ))⁻¹ : Equiv.Perm G.Dart)) hper1
              simpa using this.symm
            rw [hinv, ih]
        have hdiv : t = t % (N₁ : ℤ) + (N₁ : ℤ) * (t / (N₁ : ℤ)) := by
          linarith [Int.emod_add_mul_ediv t (N₁ : ℤ)]
        have hnn : 0 ≤ t % (N₁ : ℤ) := Int.emod_nonneg t (by exact_mod_cast hN1.ne')
        have hcast : (r : ℤ) = t % (N₁ : ℤ) := Int.toNat_of_nonneg hnn
        have hfd : f^[r] x₁ = d' := by
          rw [← Equiv.Perm.coe_pow, ← zpow_natCast, hcast, ← ht]
          conv_rhs => rw [hdiv, zpow_add, Equiv.Perm.mul_apply, hq]
        exact congrArg (fun x : G.Dart => x.fst) hfd
      rcases hcover v with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact h_in_u (f^[k] x₁) (faceOf_faceSuccessor_iterate rot x₁ k)
      · have : faceOf rot (f.symm^[k] x₂) = faceOf rot x₁ := by
          rw [faceSuccessor_inv_iterate_fst_eq, faceOf_faceSuccessor_iterate, hfeq]
        exact h_in_u (f.symm^[k] x₂) this
    have hu_inj : Function.Injective (fun i : Fin N₁ => u i.val) :=
      face_verts_mod_inj rot hdeg3 hrot hface hpos x₁ (by omega)
    have hn_eq : n = N₁ := by
      have := Fintype.card_of_bijective ⟨hu_inj, hcov_u⟩
      simpa using this.symm
    have hsum := sum_curvature_eq_two rot heuler
    have hconst : ∀ v : Fin n, curvature rot v = (N₁ : ℚ)⁻¹ := by
      intro v; obtain ⟨i, rfl⟩ := hcov_u v; exact (hu_prop i.val).2.1
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hn_eq] at hsum
    have hN1_ne : (N₁ : ℚ) ≠ 0 := by exact_mod_cast (by omega : N₁ ≠ 0)
    rw [mul_inv_cancel₀ hN1_ne] at hsum
    norm_num at hsum
  -- Disjointness of range u and range w
  have hdisj : ∀ i j : ℕ, u i ≠ w j := by
    intro i j heq
    set a := f^[i] x₁
    set b := f.symm^[j] x₂
    have hfa : faceOf rot a = faceOf rot x₁ := faceOf_faceSuccessor_iterate rot x₁ i
    have hfb : faceOf rot b = faceOf rot x₂ := by
      change faceOf rot (f.symm^[j] x₂) = faceOf rot x₂
      rw [faceSuccessor_inv_iterate_fst_eq]; exact faceOf_faceSuccessor_iterate rot x₂ _
    have hne_ab : a ≠ b := fun h => hfaces_ne (hfa.symm.trans ((congrArg (faceOf rot) h).trans hfb))
    have hsza : faceSize rot a = N₁ := faceSize_congr rot hfa
    have hszb : faceSize rot b = N₂ := faceSize_congr rot hfb
    exact no_two_large_faces rot hdeg3 hface hpos hne_ab heq (by omega) (by omega)
  -- N₁ = N₂
  have hN_eq : N₁ = N₂ := by
    have hw_N1 : w N₁ = w 0 := by
      have h1 := (hu_prop N₁).2.2.1
      have h2 := (hu_prop 0).2.2.1
      rw [hfN1] at h1; exact h1.symm.trans h2
    have hu_N2 : u N₂ = u 0 := by
      have h1 := (hw_prop N₂).2.2.1
      have h2 := (hw_prop 0).2.2.1
      rw [hfN2] at h1; exact h1.symm.trans h2
    have h12 : N₁ % N₂ = 0 := by
      have hmod : w (N₁ % N₂) = w 0 := by
        have : w N₁ = w (N₁ % N₂) := by
          change (f.symm^[N₁] x₂).fst = (f.symm^[N₁ % N₂] x₂).fst
          rw [faceSuccessor_inv_iterate_fst_eq, faceSuccessor_inv_iterate_fst_eq, Nat.mod_mod]
        exact this.symm.trans hw_N1
      have hsub : w (N₁ % N₂) = (f^[(N₂ - N₁ % N₂) % N₂] x₂).fst := by
        change (f.symm^[N₁ % N₂] x₂).fst = _; rw [faceSuccessor_inv_iterate_fst_eq, Nat.mod_mod]
      have hN2pos : 0 < N₂ := faceSize_pos rot x₂
      have hinj := face_verts_mod_inj rot hdeg3 hrot hface hpos x₂ (by omega)
      have hval : (N₂ - N₁ % N₂) % N₂ = 0 :=
        congrArg Fin.val (hinj (a₁ := ⟨(N₂ - N₁ % N₂) % N₂, Nat.mod_lt _ hN2pos⟩)
          (a₂ := ⟨0, hN2pos⟩) (hsub.symm.trans hmod))
      have hlt : N₁ % N₂ < N₂ := Nat.mod_lt N₁ hN2pos
      by_contra hne0
      rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
    have h21 : N₂ % N₁ = 0 := by
      have hmod : u (N₂ % N₁) = u 0 := by
        have hper' : ∀ q r : ℕ, u (r + N₁ * q) = u r := by
          intro q r; induction q with
          | zero => simp
          | succ q ih => rw [Nat.mul_succ, ← add_assoc, hu_per, ih]
        have hdm : N₂ = N₂ % N₁ + N₁ * (N₂ / N₁) := by linarith [Nat.div_add_mod N₂ N₁]
        have hq : u N₂ = u (N₂ % N₁) := by conv_lhs => rw [hdm, hper']
        exact hq.symm.trans hu_N2
      have hN1pos : 0 < N₁ := faceSize_pos rot x₁
      have hinj := face_verts_mod_inj rot hdeg3 hrot hface hpos x₁ (by omega)
      exact congrArg Fin.val (hinj (a₁ := ⟨N₂ % N₁, Nat.mod_lt _ hN1pos⟩) (a₂ := ⟨0, hN1pos⟩) hmod)
    exact Nat.dvd_antisymm (Nat.dvd_of_mod_eq_zero h21) (Nat.dvd_of_mod_eq_zero h12)
  -- Build the antiprism isomorphism G ≃g antiprismGraph N₁!
  have hN1_ge3 : 3 ≤ N₁ := by omega
  have _ : NeZero (2 * N₁) := ⟨by omega⟩
  classical
  have hu_inj : Function.Injective (fun i : Fin N₁ => u i.val) :=
    face_verts_mod_inj rot hdeg3 hrot hface hpos x₁ (by omega)
  have hw_inj : Function.Injective (fun i : Fin N₁ => w i.val) := by
    intro i j hij
    have hi2 : i.val < N₂ := hN_eq ▸ i.isLt
    have hj2 : j.val < N₂ := hN_eq ▸ j.isLt
    have hN2pos : 0 < N₂ := faceSize_pos rot x₂
    have hsub : ∀ k : ℕ, w k = (f^[(N₂ - k % N₂) % N₂] x₂).fst := fun k => by
      change (f.symm^[k] x₂).fst = _; rw [faceSuccessor_inv_iterate_fst_eq]
    have hij' : (f^[(N₂ - i.val % N₂) % N₂] x₂).fst = (f^[(N₂ - j.val % N₂) % N₂] x₂).fst :=
      (hsub i.val).symm.trans (hij.trans (hsub j.val))
    have hinj := face_verts_mod_inj rot hdeg3 hrot hface hpos x₂ (by omega)
    have hval : (N₂ - i.val % N₂) % N₂ = (N₂ - j.val % N₂) % N₂ :=
      congrArg Fin.val (hinj (a₁ := ⟨(N₂ - i.val % N₂) % N₂, Nat.mod_lt _ hN2pos⟩)
        (a₂ := ⟨(N₂ - j.val % N₂) % N₂, Nat.mod_lt _ hN2pos⟩) hij')
    have hval' : (N₂ - i.val) % N₂ = (N₂ - j.val) % N₂ := by
      rwa [Nat.mod_eq_of_lt hi2, Nat.mod_eq_of_lt hj2] at hval
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · exact Fin.ext (hi0.trans hj0.symm)
    · rw [hi0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval'; omega
    · rw [hj0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval'; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval'
      exact Fin.ext (by omega)
  let ψfun : Fin (2 * N₁) → Fin n := fun m => if m.val % 2 = 0 then u (m.val / 2) else w (m.val / 2)
  have hψ_inj : Function.Injective ψfun := by
    intro a b hab
    by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0
    · simp only [ψfun, ha, hb, ↓reduceIte] at hab
      have heq : a.val / 2 = b.val / 2 :=
        congrArg Fin.val (hu_inj (a₁ := ⟨a.val / 2, by omega⟩) (a₂ := ⟨b.val / 2, by omega⟩) hab)
      exact Fin.ext (by omega)
    · simp only [ψfun, ha, hb, ↓reduceIte] at hab; exact (hdisj _ _ hab).elim
    · simp only [ψfun, ha, hb, ↓reduceIte] at hab; exact (hdisj _ _ hab.symm).elim
    · simp only [ψfun, ha, hb, ↓reduceIte] at hab
      have heq : a.val / 2 = b.val / 2 :=
        congrArg Fin.val (hw_inj (a₁ := ⟨a.val / 2, by omega⟩) (a₂ := ⟨b.val / 2, by omega⟩) hab)
      exact Fin.ext (by omega)
  have hψ_surj : Function.Surjective ψfun := by
    intro v
    rcases hcover v with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨⟨2 * (k % N₁), by have := Nat.mod_lt k (show 0 < N₁ by omega); omega⟩, ?_⟩
      have heven : (2 * (k % N₁)) % 2 = 0 := by omega
      have hdiv2 : (2 * (k % N₁)) / 2 = k % N₁ := by omega
      simp only [ψfun, heven, hdiv2, ↓reduceIte]
      have hper' : ∀ q r : ℕ, u (r + N₁ * q) = u r := by
        intro q r; induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, ← add_assoc, hu_per, ih]
      have hdm : k = k % N₁ + N₁ * (k / N₁) := by linarith [Nat.div_add_mod k N₁]
      conv_rhs => rw [hdm, hper']
    · refine ⟨⟨2 * (k % N₁) + 1, by have := Nat.mod_lt k (show 0 < N₁ by omega); omega⟩, ?_⟩
      have hodd : (2 * (k % N₁) + 1) % 2 ≠ 0 := by omega
      have hdiv2 : (2 * (k % N₁) + 1) / 2 = k % N₁ := by omega
      simp only [ψfun, hodd, hdiv2, ↓reduceIte]
      have hper' : ∀ q r : ℕ, w (r + N₂ * q) = w r := by
        intro q r; induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, ← add_assoc, hw_per, ih]
      have hdm : k = k % N₂ + N₂ * (k / N₂) := by linarith [Nat.div_add_mod k N₂]
      conv_rhs => rw [hdm, hper']
      rw [hN_eq]
  let ψ : Fin (2 * N₁) ≃ Fin n := Equiv.ofBijective ψfun ⟨hψ_inj, hψ_surj⟩
  let H : SimpleGraph (Fin (2 * N₁)) := antiprismGraph N₁
  have hstep_adj : ∀ a : Fin (2 * N₁), G.Adj (ψ a) (ψ (a + 1)) ∧ G.Adj (ψ a) (ψ (a + 2)) := by
    intro a
    have h1v : (1 : Fin (2 * N₁)).val = 1 := by show 1 % (2 * N₁) = 1; exact Nat.mod_eq_of_lt (by omega)
    have h2v : (2 : Fin (2 * N₁)).val = 2 := by show 2 % (2 * N₁) = 2; exact Nat.mod_eq_of_lt (by omega)
    have hu_mod : ∀ t : ℕ, u (t % N₁) = u t := by
      intro t
      have hper' : ∀ q r : ℕ, u (r + N₁ * q) = u r := by
        intro q r; induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, ← add_assoc, hu_per, ih]
      have hdm : t = t % N₁ + N₁ * (t / N₁) := by linarith [Nat.div_add_mod t N₁]
      conv_rhs => rw [hdm, hper']
    have hw_mod : ∀ t : ℕ, w (t % N₁) = w t := by
      intro t
      have hper' : ∀ q r : ℕ, w (r + N₂ * q) = w r := by
        intro q r; induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, ← add_assoc, hw_per, ih]
      have hdm : t = t % N₂ + N₂ * (t / N₂) := by linarith [Nat.div_add_mod t N₂]
      conv_rhs => rw [hdm, hper']
      rw [hN_eq]
    have ha1 : (a + 1).val = (a.val + 1) % (2 * N₁) := by rw [Fin.val_add, h1v]
    have ha2 : (a + 2).val = (a.val + 2) % (2 * N₁) := by rw [Fin.val_add, h2v]
    set q := a.val / 2
    by_cases hev : a.val % 2 = 0
    · -- a = 2*q, a+1 = 2*q+1, a+2 = (2*q+2) % (2*N₁)
      have ha_eq : a.val = 2 * q := by omega
      have h1_lt : a.val + 1 < 2 * N₁ := by omega
      have ha1_val : (a + 1).val = 2 * q + 1 := by rw [ha1, Nat.mod_eq_of_lt h1_lt]; omega
      have hψa : ψ a = u q := by change ψfun a = u q; simp [ψfun, hev, q]
      have hψa1 : ψ (a + 1) = w q := by
        change ψfun (a + 1) = w q
        have hodd : (a + 1).val % 2 ≠ 0 := by omega
        have hd : (a + 1).val / 2 = q := by omega
        simp [ψfun, hodd, hd]
      have hψa2 : ψ (a + 2) = u (q + 1) := by
        change ψfun (a + 2) = u (q + 1)
        by_cases hlt : a.val + 2 < 2 * N₁
        · have hv : (a + 2).val = 2 * (q + 1) := by rw [ha2, Nat.mod_eq_of_lt hlt]; omega
          have hev2 : (a + 2).val % 2 = 0 := by omega
          have hd : (a + 2).val / 2 = q + 1 := by omega
          simp [ψfun, hev2, hd]
        · have hv : (a + 2).val = 0 := by rw [ha2, show a.val + 2 = 2 * N₁ by omega, Nat.mod_self]
          have hq1 : q + 1 = N₁ := by omega
          simp only [ψfun, hv, Nat.zero_mod, Nat.zero_div, ↓reduceIte]
          rw [hq1]; simpa using (hu_per 0).symm
      rw [hψa, hψa1, hψa2]
      exact ⟨(hu_prop q).2.2.2.1, (hu_prop q).2.2.2.2.1⟩
    · -- a = 2*q + 1, a+1 = (2*q+2) % (2*N₁), a+2 = (2*q+3) % (2*N₁)
      have ha_eq : a.val = 2 * q + 1 := by omega
      have hψa : ψ a = w q := by change ψfun a = w q; simp [ψfun, hev, q]
      have hψa1 : ψ (a + 1) = u (q + 1) := by
        change ψfun (a + 1) = u (q + 1)
        by_cases hlt : a.val + 1 < 2 * N₁
        · have hv : (a + 1).val = 2 * (q + 1) := by rw [ha1, Nat.mod_eq_of_lt hlt]; omega
          have hev1 : (a + 1).val % 2 = 0 := by omega
          have hd : (a + 1).val / 2 = q + 1 := by omega
          simp [ψfun, hev1, hd]
        · have hv : (a + 1).val = 0 := by rw [ha1, show a.val + 1 = 2 * N₁ by omega, Nat.mod_self]
          have hq1 : q + 1 = N₁ := by omega
          simp only [ψfun, hv, Nat.zero_mod, Nat.zero_div, ↓reduceIte]
          rw [hq1]; simpa using (hu_per 0).symm
      have hψa2 : ψ (a + 2) = w (q + 1) := by
        change ψfun (a + 2) = w (q + 1)
        by_cases hlt : a.val + 2 < 2 * N₁
        · have hv : (a + 2).val = 2 * (q + 1) + 1 := by rw [ha2, Nat.mod_eq_of_lt hlt]; omega
          have hodd2 : (a + 2).val % 2 ≠ 0 := by omega
          have hd : (a + 2).val / 2 = q + 1 := by omega
          simp [ψfun, hodd2, hd]
        · have hv : (a + 2).val = 1 := by
            rw [ha2, show a.val + 2 = 2 * N₁ + 1 by omega]
            rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
          have hq1 : q + 1 = N₁ := by omega
          simp only [ψfun, hv, show (1 : ℕ) % 2 ≠ 0 by omega, show (1 : ℕ) / 2 = 0 by omega, ↓reduceIte]
          rw [hq1, hN_eq]; simpa using (hw_per 0).symm
      rw [hψa, hψa1, hψa2]
      exact ⟨(hu_prop q).2.2.2.2.2, (hw_prop q).2.2.2.symm⟩
  have hH_iff : ∀ a b : Fin (2 * N₁), H.Adj a b ↔
      b = a + 1 ∨ b = a + 2 ∨ b = a - 1 ∨ b = a - 2 := by
    intro a b
    have h1v : (1 : Fin (2 * N₁)).val = 1 := by show 1 % (2 * N₁) = 1; exact Nat.mod_eq_of_lt (by omega)
    have h2v : (2 : Fin (2 * N₁)).val = 2 := by show 2 % (2 * N₁) = 2; exact Nat.mod_eq_of_lt (by omega)
    simp only [H, antiprismGraph, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨hne, hle | hle⟩
      · have hpos_ba : 0 < (b - a).val := by
          by_contra h0
          have hv : (b - a).val = 0 := by omega
          have hba : b - a = 0 := Fin.ext hv
          exact hne (sub_eq_zero.mp hba).symm
        have hba12 : (b - a).val = 1 ∨ (b - a).val = 2 := by omega
        rcases hba12 with h1 | h2
        · left; have : b - a = 1 := Fin.ext (h1.trans h1v.symm); exact eq_add_of_sub_eq this |>.trans (add_comm _ _)
        · right; left; have : b - a = 2 := Fin.ext (h2.trans h2v.symm); exact eq_add_of_sub_eq this |>.trans (add_comm _ _)
      · have hpos_ab : 0 < (a - b).val := by
          by_contra h0
          have hv : (a - b).val = 0 := by omega
          have hab : a - b = 0 := Fin.ext hv
          exact hne (sub_eq_zero.mp hab)
        have hab12 : (a - b).val = 1 ∨ (a - b).val = 2 := by omega
        rcases hab12 with h1 | h2
        · right; right; left; have h1' := eq_add_of_sub_eq (Fin.ext (h1.trans h1v.symm)); rw [h1']; abel
        · right; right; right; have h2' := eq_add_of_sub_eq (Fin.ext (h2.trans h2v.symm)); rw [h2']; abel
    · rintro (rfl | rfl | rfl | rfl)
      · refine ⟨?_, Or.inl (by rw [add_sub_cancel_left, h1v]; omega)⟩
        intro h; have h0 : (1 : Fin (2 * N₁)) = 0 := by
          have := congrArg (fun x => x - a) h; simpa using this.symm
        have hv : (1 : Fin (2 * N₁)).val = 0 := congrArg Fin.val h0
        omega
      · refine ⟨?_, Or.inl (by rw [add_sub_cancel_left, h2v])⟩
        intro h; have h0 : (2 : Fin (2 * N₁)) = 0 := by
          have := congrArg (fun x => x - a) h; simpa using this.symm
        have hv : (2 : Fin (2 * N₁)).val = 0 := congrArg Fin.val h0
        omega
      · refine ⟨?_, Or.inr (by rw [sub_sub_cancel, h1v]; omega)⟩
        intro h; have := congrArg (fun x => a - x) h; simp at this
      · refine ⟨?_, Or.inr (by rw [sub_sub_cancel, h2v])⟩
        intro h; have h0 : (2 : Fin (2 * N₁)) = 0 := by
          have := congrArg (fun x => a - x) h; simp at this; exact this.symm
        have hv : (2 : Fin (2 * N₁)).val = 0 := congrArg Fin.val h0
        omega
  have hH_adj : ∀ a b : Fin (2 * N₁), H.Adj a b → G.Adj (ψ a) (ψ b) := by
    intro a b hadj
    rw [hH_iff] at hadj
    rcases hadj with rfl | rfl | rfl | rfl
    · exact (hstep_adj a).1
    · exact (hstep_adj a).2
    · have h := (hstep_adj (a - 1)).1; simp only [sub_add_cancel] at h; exact h.symm
    · have h := (hstep_adj (a - 2)).2; simp only [sub_add_cancel] at h; exact h.symm
  have hHdeg : ∀ a : Fin (2 * N₁), (Finset.univ.filter (H.Adj a)).card = 4 := by
    intro a
    have hset : Finset.univ.filter (H.Adj a) = {a + 1, a + 2, a - 1, a - 2} := by
      ext b; simp [hH_iff]
    rw [hset]
    have hne_of_val : ∀ k : ℕ, 0 < k → k < 2 * N₁ → ∀ x : Fin (2 * N₁), x + Fin.ofNat (2 * N₁) k ≠ x := by
      intro k hk hlt x h
      have h0 : Fin.ofNat (2 * N₁) k = 0 := by
        have := congrArg (fun y => y - x) h; simpa using this
      have hv : k % (2 * N₁) = 0 := congrArg Fin.val h0
      rw [Nat.mod_eq_of_lt hlt] at hv; omega
    have h1v : (1 : Fin (2 * N₁)).val = 1 := by show 1 % (2 * N₁) = 1; exact Nat.mod_eq_of_lt (by omega)
    have h2v : (2 : Fin (2 * N₁)).val = 2 := by show 2 % (2 * N₁) = 2; exact Nat.mod_eq_of_lt (by omega)
    have h1eq : (1 : Fin (2 * N₁)) = Fin.ofNat (2 * N₁) 1 := rfl
    have h2eq : (2 : Fin (2 * N₁)) = Fin.ofNat (2 * N₁) 2 := rfl
    have h11 : (1 : Fin (2 * N₁)) + 1 = 2 := by
      apply Fin.ext; rw [Fin.val_add, h1v, h2v]; exact Nat.mod_eq_of_lt (by omega)
    have h3eq : (1 : Fin (2 * N₁)) + 2 = Fin.ofNat (2 * N₁) 3 := by
      apply Fin.ext; rw [Fin.val_add, h1v, h2v]; rfl
    have h4eq : (2 : Fin (2 * N₁)) + 2 = Fin.ofNat (2 * N₁) 4 := by
      apply Fin.ext; rw [Fin.val_add, h2v]; rfl
    have h12 : a + 1 ≠ a + 2 := fun h => hne_of_val 1 (by omega) (by omega) (a + 1) (by
      rw [← h1eq]; have : a + 1 + 1 = a + 2 := by rw [add_assoc, h11]
      rw [this]; exact h.symm)
    have h13 : a + 1 ≠ a - 1 := fun h => hne_of_val 2 (by omega) (by omega) (a - 1) (by
      rw [← h2eq, ← h11]; have : a - 1 + (1 + 1) = a + 1 := by abel
      rw [this]; exact h)
    have h14 : a + 1 ≠ a - 2 := fun h => hne_of_val 3 (by omega) (by omega) (a - 2) (by
      rw [← h3eq]; have : a - 2 + (1 + 2) = a + 1 := by abel
      rw [this]; exact h)
    have h23 : a + 2 ≠ a - 1 := fun h => hne_of_val 3 (by omega) (by omega) (a - 1) (by
      rw [← h3eq]; have : a - 1 + (1 + 2) = a + 2 := by abel
      rw [this]; exact h)
    have h24 : a + 2 ≠ a - 2 := fun h => hne_of_val 4 (by omega) (by omega) (a - 2) (by
      rw [← h4eq]; have : a - 2 + (2 + 2) = a + 2 := by abel
      rw [this]; exact h)
    have h34 : a - 1 ≠ a - 2 := fun h => hne_of_val 1 (by omega) (by omega) (a - 2) (by
      rw [← h1eq]; have : a - 2 + 1 = a - 1 := by rw [← h11]; abel
      rw [this]; exact h)
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]),
      Finset.card_insert_of_notMem (by simp [h34]),
      Finset.card_singleton]
  have hGdeg : ∀ a : Fin (2 * N₁), Nat.card (G.neighborSet (ψ a)) = 4 := by
    intro a
    change Nat.card (G.neighborSet (ψfun a)) = 4
    by_cases ha : a.val % 2 = 0
    · simp only [ψfun, ha, ↓reduceIte]; exact (hu_prop (a.val / 2)).1
    · simp only [ψfun, ha, ↓reduceIte]; exact (hw_prop (a.val / 2)).1
  exact hnoanti N₁ hN1_ge3 ⟨iso_of_bij_regular H ψ 4 hHdeg hGdeg hH_adj⟩

/-- Ghidelli Lemma 2.4 (`lemma:big:close`): if two `≥ 20`-gons have adjacent vertices
connected by dart `e`, then they are the same face and `e` (or `e.symm`) lies on it. -/
theorem lemma_big_close (rot : Equiv.Perm G.Dart)
    (hconn : G.Connected)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hnoprism : ∀ k ≥ 3, ¬ Nonempty (G ≃g (SimpleGraph.cycleGraph k).boxProd (⊤ : SimpleGraph (Fin 2))))
    (hnoanti : ∀ k ≥ 3, ¬ Nonempty (G ≃g antiprismGraph k))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (heuler : n + Nat.card (Face rot) = Nat.card G.edgeSet + 2)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    {d₁ d₂ e : G.Dart}
    (hd₁ : 20 ≤ faceSize rot d₁) (hd₂ : 20 ≤ faceSize rot d₂)
    (hfst1 : e.fst = d₁.fst) (hfst2 : e.snd = d₂.fst) :
    faceOf rot d₁ = faceOf rot d₂ ∧
      (faceOf rot e = faceOf rot d₁ ∨ faceOf rot e.symm = faceOf rot d₁) := by
  -- First show e or e.symm lies on faceOf rot d₁
  have hon1 : faceOf rot e = faceOf rot d₁ ∨ faceOf rot e.symm = faceOf rot d₁ := by
    by_contra hnot
    push Not at hnot
    obtain ⟨hne1, hne1'⟩ := hnot
    -- Classify the two face sizes a = faceSize rot e, b = faceSize rot e.symm via classify_large_vertex at d₁.fst
    have hcl1 := classify_large_vertex rot hdeg3 hrot hface hpos d₁ hd₁
    have hre_sz : faceSize rot (rot e) = faceSize rot e.symm := faceSize_rot_eq_symm rot e
    have hab : (faceSize rot e = 3 ∧ 4 ≤ faceSize rot e.symm) ∨
        (faceSize rot e.symm = 3 ∧ 4 ≤ faceSize rot e) ∨
        (faceSize rot e = 4 ∧ faceSize rot e.symm = 4) ∨
        (faceSize rot e = 3 ∧ faceSize rot e.symm = 3) := by
      rcases hcl1 with ⟨h3, hcases⟩ | ⟨h4, h41, h42, h43⟩
      · have hrot3 : rot^[3] d₁ = d₁ := by
          have := rot_iterate_deg rot hrot d₁; rw [h3] at this; exact this
        obtain ⟨i, hi, heq⟩ := exists_rot_iterate_of_fst_eq rot hrot hfst1
        rw [h3] at hi
        interval_cases i
        · simp only [Function.iterate_zero, id_eq] at heq
          exact (hne1 (congrArg (faceOf rot) heq.symm)).elim
        · simp only [Function.iterate_one] at heq
          rw [← heq] at hre_sz ⊢
          have hge1 := hface (rot d₁)
          have hge2 := hface (rot (rot d₁))
          rcases hcases with ⟨ha3, _⟩ | ⟨hb3, _⟩ | ⟨ha4, hb4⟩
          · by_cases hb3' : faceSize rot (rot (rot d₁)) = 3
            · right; right; right; exact ⟨ha3, hre_sz ▸ hb3'⟩
            · left; exact ⟨ha3, by omega⟩
          · by_cases ha3' : faceSize rot (rot d₁) = 3
            · right; right; right; exact ⟨ha3', hre_sz ▸ hb3⟩
            · right; left; exact ⟨hre_sz ▸ hb3, by omega⟩
          · right; right; left; exact ⟨ha4, hre_sz ▸ hb4⟩
        · exfalso
          change rot (rot d₁) = e at heq
          have : rot e = d₁ := by rw [← heq]; exact hrot3
          exact hne1' ((faceOf_rot_eq_symm rot e).symm.trans (congrArg (faceOf rot) this))
      · obtain ⟨i, hi, heq⟩ := exists_rot_iterate_of_fst_eq rot hrot hfst1
        rw [h4] at hi
        have hrot4 : rot^[4] d₁ = d₁ := by
          have := rot_iterate_deg rot hrot d₁; rw [h4] at this; exact this
        interval_cases i
        · simp only [Function.iterate_zero, id_eq] at heq
          exact (hne1 (congrArg (faceOf rot) heq.symm)).elim
        · simp only [Function.iterate_one] at heq
          right; right; right; rw [← heq] at hre_sz ⊢; exact ⟨h41, hre_sz ▸ h42⟩
        · change rot (rot d₁) = e at heq
          right; right; right; rw [← heq] at hre_sz ⊢; exact ⟨h42, hre_sz ▸ h43⟩
        · exfalso
          change rot (rot (rot d₁)) = e at heq
          have : rot e = d₁ := by rw [← heq]; exact hrot4
          exact hne1' ((faceOf_rot_eq_symm rot e).symm.trans (congrArg (faceOf rot) this))
    rcases hab with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h4a, h4b⟩ | ⟨h3a, h3b⟩
    · exact big_close_no_3_ge4 rot hdeg3 hrot hface hpos hd₁ hd₂ hfst1 hfst2 hne1 hne1' h3 h4
    · -- Swap e ↔ e.symm! First note e.symm and e are not on faceOf rot d₂ either:
      have hne2 : faceOf rot e.symm ≠ faceOf rot d₂ := by
        intro h; have := faceSize_congr rot h; omega
      have hne2' : faceOf rot e.symm.symm ≠ faceOf rot d₂ := by
        intro h
        have hsz : faceSize rot e = faceSize rot d₂ := by simpa using faceSize_congr rot h
        have he_ne : e ≠ d₁ := fun heq => hne1 (congrArg (faceOf rot) heq)
        exact no_two_large_faces rot hdeg3 hface hpos he_ne hfst1 (by omega) (by omega)
      exact big_close_no_3_ge4 rot hdeg3 hrot hface hpos hd₂ hd₁ hfst2
        (by simpa using hfst1) hne2 hne2' h3 (by simpa using h4)
    · exact big_close_no_44 rot hconn hdeg3 hnoprism hrot heuler hface hpos hd₁ hd₂
        hfst1 hfst2 hne1 hne1' h4a h4b
    · have hcl1' := classify_large_vertex rot hdeg3 hrot hface hpos d₁ hd₁
      have hcl2' := classify_large_vertex rot hdeg3 hrot hface hpos d₂ hd₂
      rcases hcl1' with ⟨hdeg1, _⟩ | ⟨hdeg1, _⟩
      · exact big_close_no_33_deg3 rot hdeg3 hrot hface hpos hd₁ hd₂ hfst1 hfst2 h3a h3b hdeg1
      · rcases hcl2' with ⟨hdeg2, _⟩ | ⟨hdeg2, _⟩
        · exact big_close_no_33_deg3 rot hdeg3 hrot hface hpos hd₂ hd₁ hfst2
            (by simpa using hfst1) h3b (by simpa using h3a) hdeg2
        · exact big_close_no_33_deg4 rot hconn hdeg3 hnoanti hrot heuler hface hpos hd₁ hd₂
            hfst1 hfst2 h3a h3b hdeg1 hdeg2
  refine ⟨?_, hon1⟩
  -- Deduce faceOf rot d₁ = faceOf rot d₂ since d₂.fst = e.snd now lies on faceOf rot d₁!
  rcases hon1 with he1 | he1'
  · -- faceSuccessor rot e has .fst = e.snd = d₂.fst and faceOf = faceOf rot d₁
    set d' := faceSuccessor rot e
    have hfd' : faceOf rot d' = faceOf rot d₁ := (faceOf_faceSuccessor rot e).trans he1
    have hfst' : d'.fst = d₂.fst := (faceSuccessor_fst rot hrot e).trans hfst2
    by_contra hne_f
    have hne_d : d' ≠ d₂ := fun h => hne_f (hfd'.symm.trans (congrArg (faceOf rot) h))
    have hsz' : faceSize rot d' = faceSize rot d₁ := faceSize_congr rot hfd'
    exact no_two_large_faces rot hdeg3 hface hpos hne_d hfst' (by omega) (by omega)
  · -- e.symm has .fst = e.snd = d₂.fst and faceOf = faceOf rot d₁
    by_contra hne_f
    have hne_d : e.symm ≠ d₂ := fun h => hne_f (he1'.symm.trans (congrArg (faceOf rot) h))
    have hsz' : faceSize rot e.symm = faceSize rot d₁ := faceSize_congr rot he1'
    exact no_two_large_faces rot hdeg3 hface hpos hne_d hfst2 (by omega) (by omega)

/-- Cases `j = 1` and `j = 2` of Ghidelli Lemma 2.5: on any face of size `≤ 6`,
two darts at distance 1 or 2 along the boundary cannot both border `≥ 20`-gons. -/
lemma two_edges_no_dist12 (rot : Equiv.Perm G.Dart)
    (hconn : G.Connected)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hnoprism : ∀ k ≥ 3, ¬ Nonempty (G ≃g (SimpleGraph.cycleGraph k).boxProd (⊤ : SimpleGraph (Fin 2))))
    (hnoanti : ∀ k ≥ 3, ¬ Nonempty (G ≃g antiprismGraph k))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (heuler : n + Nat.card (Face rot) = Nat.card G.edgeSet + 2)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    (e : G.Dart) (hK : faceSize rot e ≤ 6) (j : ℕ) (hj : j = 1 ∨ j = 2)
    (h1 : 20 ≤ faceSize rot e.symm)
    (h2 : 20 ≤ faceSize rot ((faceSuccessor rot)^[j] e).symm) : False := by
  set f := faceSuccessor rot
  -- Note: for any dart x, rot (f x) ≠ x.symm since deg ≥ 3!
  have hne_rot_f : ∀ x : G.Dart, rot (f x) ≠ x.symm := by
    intro x h
    have h2' : rot^[2] (f x) = f x := by
      change rot (rot (f x)) = f x; rw [h]; rfl
    have hdvd : Function.minimalPeriod rot (f x) ∣ 2 :=
      Function.isPeriodicPt_iff_minimalPeriod_dvd.mp h2'
    have hle2 : Function.minimalPeriod rot (f x) ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    rw [rot_minimalPeriod_eq_deg rot hrot] at hle2
    have := hdeg3 (f x).fst; omega
  rcases hj with rfl | rfl
  · -- j = 1: at (f e).fst, e.symm and rot (f e) are distinct darts of size ≥ 20!
    simp only [Function.iterate_one] at h2
    have hfst : (rot (f e)).fst = e.symm.fst := by
      rw [rot_fst rot hrot]; exact faceSuccessor_fst rot hrot e
    have hsz : faceSize rot (rot (f e)) = faceSize rot (f e).symm := faceSize_rot_eq_symm rot (f e)
    exact no_two_large_faces rot hdeg3 hface hpos (hne_rot_f e) hfst (by omega) (by omega)
  · -- j = 2: apply lemma_big_close to d₁ = e.symm, d₂ = rot (f^[2] e), and edge f e!
    have hfst1 : (f e).fst = e.symm.fst := faceSuccessor_fst rot hrot e
    have hfst2 : (f e).snd = (rot (f^[2] e)).fst := by
      rw [rot_fst rot hrot]; exact (faceSuccessor_fst rot hrot (f e)).symm
    have hsz2 : faceSize rot (rot (f^[2] e)) = faceSize rot (f^[2] e).symm :=
      faceSize_rot_eq_symm rot (f^[2] e)
    have hbc := lemma_big_close rot hconn hdeg3 hnoprism hnoanti hrot heuler hface hpos
      h1 (by omega : 20 ≤ faceSize rot (rot (f^[2] e))) hfst1 hfst2
    rcases hbc.2 with hfe | hfe'
    · have := faceSize_congr rot hfe
      rw [faceSize_faceSuccessor] at this; omega
    · have hsz : faceSize rot (rot (f e)) = faceSize rot e.symm :=
        (faceSize_rot_eq_symm rot (f e)).trans (faceSize_congr rot hfe')
      exact no_two_large_faces rot hdeg3 hface hpos (hne_rot_f e)
        ((rot_fst rot hrot (f e)).trans hfst1) (by omega) (by omega)

/-- Half-step for the `j = 3` hexagon case of Ghidelli Lemma 2.5: if opposite darts `e` and
`f^[3] e` of a hexagon both border `≥ 20`-gons, then `f^[3] (f^[3] e).symm = e.symm`
or `f^[4] (f^[3] e).symm = e.symm`. -/
lemma two_edges_hex_step (rot : Equiv.Perm G.Dart)
    (hconn : G.Connected)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hnoprism : ∀ k ≥ 3, ¬ Nonempty (G ≃g (SimpleGraph.cycleGraph k).boxProd (⊤ : SimpleGraph (Fin 2))))
    (hnoanti : ∀ k ≥ 3, ¬ Nonempty (G ≃g antiprismGraph k))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (heuler : n + Nat.card (Face rot) = Nat.card G.edgeSet + 2)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    (e : G.Dart) (hK : faceSize rot e = 6)
    (h1 : 20 ≤ faceSize rot e.symm)
    (h2 : 20 ≤ faceSize rot ((faceSuccessor rot)^[3] e).symm) :
    (faceSuccessor rot)^[3] ((faceSuccessor rot)^[3] e).symm = e.symm ∨
    (faceSuccessor rot)^[4] ((faceSuccessor rot)^[3] e).symm = e.symm := by
  set f := faceSuccessor rot
  set d₃ := f^[2] e
  -- 1. At v₂ = (f e).fst = e.symm.fst: e.symm (≥ 20) and rot e.symm = f e (6) => deg(v₂) = 3, rot (f e) has size 3
  have hfe_sz : faceSize rot (f e) = 6 := (faceSize_faceSuccessor rot e).trans hK
  have hcl2 := classify_large_vertex rot hdeg3 hrot hface hpos e.symm h1
  have hdeg2 : Nat.card (G.neighborSet e.symm.fst) = 3 ∧ faceSize rot (rot (f e)) = 3 := by
    rcases hcl2 with ⟨h3, hcases⟩ | ⟨h4, h41, _, _⟩
    · refine ⟨h3, ?_⟩
      change faceSize rot (rot (rot e.symm)) = 3
      have hre : faceSize rot (rot e.symm) = 6 := hfe_sz
      rcases hcases with ⟨ha, _⟩ | ⟨hb, _⟩ | ⟨ha, _⟩ <;> omega
    · exfalso; change faceSize rot (f e) = 3 at h41; omega
  have hrot3_v2 : rot^[3] e.symm = e.symm := by
    have := rot_iterate_deg rot hrot e.symm; rw [hdeg2.1] at this; exact this
  have htau1_sz : faceSize rot (f e).symm = 3 := (faceSize_rot_eq_symm rot (f e)).symm.trans hdeg2.2
  -- 2. At v₄ = (f^[3] e).fst: rot (f^[3] e) (≥ 20) and f^[3] e (6) => deg(v₄) = 3, (f^[2] e).symm has size 3
  set e3 := f^[3] e
  have he3_sz : faceSize rot e3 = 6 := (faceSize_faceSuccessor_iterate rot e 3).trans hK
  have hre3_20 : 20 ≤ faceSize rot (rot e3) := (faceSize_rot_eq_symm rot e3).symm ▸ h2
  have hcl4 := classify_large_vertex rot hdeg3 hrot hface hpos (rot e3) hre3_20
  have hdeg4 : Nat.card (G.neighborSet (rot e3).fst) = 3 ∧
      faceSize rot (rot (rot e3)) = 3 ∧ rot (rot (rot e3)) = e3 := by
    rcases hcl4 with ⟨h3, hcases⟩ | ⟨h4, h41, h42, h43⟩
    · have hrot3_v4 : rot^[3] (rot e3) = rot e3 := by
        have := rot_iterate_deg rot hrot (rot e3); rw [h3] at this; exact this
      have hrot_e3 : rot (rot (rot e3)) = e3 := rot.injective hrot3_v4
      have hsz_rr : faceSize rot (rot (rot (rot e3))) = 6 := by rw [hrot_e3]; exact he3_sz
      refine ⟨h3, ?_, hrot_e3⟩
      rcases hcases with ⟨ha, _⟩ | ⟨hb, _⟩ | ⟨_, hb⟩ <;> omega
    · exfalso
      have hrot4_v4 : rot^[4] (rot e3) = rot e3 := by
        have := rot_iterate_deg rot hrot (rot e3); rw [h4] at this; exact this
      have hrot_e3 : rot (rot (rot (rot e3))) = e3 := rot.injective hrot4_v4
      rw [hrot_e3] at h43; omega
  have hd3_symm_eq : d₃.symm = rot (rot e3) := by
    apply rot.injective
    change e3 = rot (rot (rot e3))
    exact hdeg4.2.2.symm
  have htau2_sz : faceSize rot d₃.symm = 3 := by rw [hd3_symm_eq]; exact hdeg4.2.1
  -- 3. At v₃ = d₃.fst: d₃ (6), rot d₃ (τ', size 3), rot⁻¹ d₃ = (f e).symm (τ, size 3)!
  have hrot_inv_d3 : rot⁻¹ d₃ = (f e).symm := by
    apply rot.injective; rw [perm_apply_inv']; rfl
  have hrd3_sz : faceSize rot (rot d₃) = 3 := (faceSize_rot_eq_symm rot d₃).trans htau2_sz
  -- Trace triangle τ = faceOf (f e).symm:
  -- a₁ := (f (f e).symm).symm = (rot (f e)).symm; note f a₁ = rot (rot (f e)) = e.symm!
  set a₁ := (rot (f e)).symm
  have hfa1 : f a₁ = e.symm := by
    change rot (rot (f e)) = e.symm
    exact hrot3_v2
  have ha1_20 : 20 ≤ faceSize rot a₁ := by
    have := faceSize_faceSuccessor rot a₁; rw [hfa1] at this; omega
  -- Trace triangle τ' = faceOf (rot d₃):
  -- t' := rot d₃ = f d₃.symm; (f t').symm = rot e3 (since f (f t') = d₃.symm = rot (rot e3))!
  set t' := rot d₃
  have ht'_sz : faceSize rot t' = 3 := hrd3_sz
  have hft'_symm : (f t').symm = rot e3 := by
    have hf3 : f (f t') = d₃.symm := by
      have : f^[3] d₃.symm = d₃.symm := by rw [← htau2_sz]; exact faceSuccessor_iterate_faceSize rot d₃.symm
      exact this
    apply rot.injective
    change f (f t') = rot (rot e3)
    rw [hf3, hd3_symm_eq]
  -- So a₂ := f (rot e3) = rot (f t') has faceOf = faceOf e3.symm (size ≥ 20)!
  set a₂ := f (rot e3)
  have ha2_eq : a₂ = rot (f t') := by change rot (rot e3).symm = rot (f t'); rw [← hft'_symm, SimpleGraph.Dart.symm_symm]
  have ha2_20 : 20 ≤ faceSize rot a₂ := by
    have := faceSize_faceSuccessor rot (rot e3); rw [this]; exact hre3_20
  have hfe3_symm : f e3.symm = rot e3 := by simp [f, faceSuccessor_apply]
  -- Also note v₂₃ = a₁.fst = (f^[2] (f e).symm).fst, and f^[2] (f e).symm goes v₂₃ → v₃!
  set g1 := f^[2] (f e).symm
  have hg1_fst : g1.fst = a₁.fst := by
    change (f (rot (f e))).fst = (rot (f e)).snd
    exact faceSuccessor_fst rot hrot (rot (f e))
  have hg1_rot_symm : rot g1.symm = (f e).symm := by
    change f^[3] (f e).symm = (f e).symm
    rw [← htau1_sz]; exact faceSuccessor_iterate_faceSize rot (f e).symm
  -- Classify deg(v₃) ∈ {3, 4} (deg 5 impossible since faceSize d₃ = 6!)
  have hdeg3_v3 := hdeg3 d₃.fst
  have hdeg5_v3 := deg_le_five rot hface hpos d₃.fst
  have hcurv_v3 := hpos d₃.fst
  have hdeg_v3_cases : Nat.card (G.neighborSet d₃.fst) = 3 ∨ Nat.card (G.neighborSet d₃.fst) = 4 := by
    have h5 : Nat.card (G.neighborSet d₃.fst) ≠ 5 := by
      intro h5
      rw [curvature_deg5 rot hrot d₃ h5] at hcurv_v3
      have h0 : (faceSize rot d₃ : ℚ)⁻¹ = (6 : ℚ)⁻¹ := by
        rw [(faceSize_faceSuccessor_iterate rot e 2).trans hK]; norm_num
      have h1' : (faceSize rot (rot d₃) : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hface _)
      have h2' : (faceSize rot (rot (rot d₃)) : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hface _)
      have h3' : (faceSize rot (rot (rot (rot d₃))) : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hface _)
      have h4' : (faceSize rot (rot (rot (rot (rot d₃)))) : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hface _)
      linarith
    omega
  rcases hdeg_v3_cases with hv3_3 | hv3_4
  · -- Subcase deg(v₃) = 3: (3, 3, 6) => t' = g1.symm => a₁.fst = a₂.fst => a₁ = a₂ => f^[3] e3.symm = e.symm!
    left
    have hrot3_v3 : rot^[3] d₃ = d₃ := by
      have := rot_iterate_deg rot hrot d₃; rw [hv3_3] at this; exact this
    have hrr_d3 : rot t' = (f e).symm := by
      apply rot.injective; rw [← hrot_inv_d3, perm_apply_inv']; exact hrot3_v3
    have hg1_eq : g1.symm = t' := by
      apply rot.injective; rw [hg1_rot_symm, hrr_d3]
    have hfst_a : a₁.fst = a₂.fst := by
      rw [← hg1_fst]
      have h1' : g1.fst = g1.symm.snd := rfl
      rw [h1', hg1_eq]
      have h2' : t'.snd = (f t').fst := (faceSuccessor_fst rot hrot t').symm
      rw [h2', ha2_eq, rot_fst rot hrot]
    have ha_eq : a₁ = a₂ := by
      by_contra hne
      exact no_two_large_faces rot hdeg3 hface hpos hne hfst_a (by omega) (by omega)
    -- f^[3] e3.symm = f (f (f e3.symm)) = f (f (rot e3)) = f a₂ = f a₁ = e.symm!
    change f (f (f e3.symm)) = e.symm
    rw [hfe3_symm]
    change f a₂ = e.symm
    rw [← ha_eq, hfa1]
  · -- Subcase deg(v₃) = 4: third face size c = faceSize rot (rot t') ∈ {3, 4, 5}!
    have hrot4_v3 : rot^[4] d₃ = d₃ := by
      have := rot_iterate_deg rot hrot d₃; rw [hv3_4] at this; exact this
    have hrrr_d3 : rot (rot t') = (f e).symm := by
      apply rot.injective; rw [← hrot_inv_d3, perm_apply_inv']; exact hrot4_v3
    have hc_le5 : faceSize rot (rot t') ≤ 5 := by
      rw [curvature_deg4 rot hrot d₃ hv3_4] at hcurv_v3
      have h0 : faceSize rot d₃ = 6 := (faceSize_faceSuccessor_iterate rot e 2).trans hK
      have h3' : faceSize rot (rot (rot (rot d₃))) = 3 := by
        change faceSize rot (rot (rot t')) = 3; rw [hrrr_d3]; exact htau1_sz
      rw [h0, hrd3_sz, h3'] at hcurv_v3
      by_contra hc6
      have hc' : (faceSize rot (rot t') : ℚ)⁻¹ ≤ (6 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (show 6 ≤ faceSize rot (rot t') by omega))
      change (6 : ℚ)⁻¹ + (3 : ℚ)⁻¹ + (faceSize rot (rot t') : ℚ)⁻¹ + (3 : ℚ)⁻¹ - 1 > 0 at hcurv_v3
      linarith
    have hc_ge3 := hface (rot t')
    by_cases hc3 : faceSize rot (rot t') = 3
    · -- Subcase (3, 3, 3, 6): f^[4] e3.symm = e.symm!
      right
      -- Triangle τ₃ = faceOf (rot t') has darts t'.symm, rot t' = f t'.symm, e34 = f (rot t')!
      have hts_sz : faceSize rot t'.symm = 3 := (faceSize_rot_eq_symm rot t').symm.trans hc3
      have hrt_eq_g1 : rot t' = g1.symm := by
        apply rot.injective; rw [hrrr_d3, hg1_rot_symm]
      set e34 := f (rot t')
      have hf3_t : f e34 = t'.symm := by
        have : f^[3] t'.symm = t'.symm := by rw [← hts_sz]; exact faceSuccessor_iterate_faceSize rot t'.symm
        exact this
      -- e34 goes from v₂₃ = a₁.fst to v₃₄ = a₂.fst!
      have he34_fst : e34.fst = a₁.fst := by
        rw [← hg1_fst]; change (f (rot t')).fst = g1.fst
        rw [hrt_eq_g1]; exact faceSuccessor_fst rot hrot g1.symm
      have he34_snd : e34.snd = a₂.fst := by
        have h1' : e34.snd = (f e34).fst := (faceSuccessor_fst rot hrot e34).symm
        rw [h1', hf3_t]; change t'.snd = a₂.fst
        rw [(faceSuccessor_fst rot hrot t').symm, ha2_eq, rot_fst rot hrot]
      have hbc := lemma_big_close rot hconn hdeg3 hnoprism hnoanti hrot heuler hface hpos
        ha1_20 ha2_20 he34_fst he34_snd
      have he34_sz : faceSize rot e34 = 3 := (faceSize_faceSuccessor rot (rot t')).trans hc3
      have he34_symm_f : faceOf rot e34.symm = faceOf rot a₁ := by
        rcases hbc.2 with hL | hR
        · exfalso; have := faceSize_congr rot hL; omega
        · exact hR
      -- At v₃₄ = a₂.fst: e34.symm and a₂ both have faceOf = faceOf a₁ (≥ 20) => e34.symm = a₂!
      have he34s_eq : e34.symm = a₂ := by
        by_contra hne
        have hsz1 : faceSize rot e34.symm = faceSize rot a₁ := faceSize_congr rot he34_symm_f
        exact no_two_large_faces rot hdeg3 hface hpos hne he34_snd (by omega) (by omega)
      -- At v₂₃ = a₁.fst: f a₂ = f e34.symm = rot e34 and a₁ both have faceOf = faceOf a₁ (≥ 20) => f a₂ = a₁!
      have hfa2_eq : f a₂ = a₁ := by
        rw [← he34s_eq]
        have hfst' : (f e34.symm).fst = a₁.fst := by
          rw [faceSuccessor_fst rot hrot]; exact he34_fst
        have hsz' : faceSize rot (f e34.symm) = faceSize rot a₁ :=
          (faceSize_faceSuccessor rot e34.symm).trans (faceSize_congr rot he34_symm_f)
        by_contra hne
        exact no_two_large_faces rot hdeg3 hface hpos hne hfst' (by omega) (by omega)
      -- f^[4] e3.symm = f (f (f (f e3.symm))) = f (f (f (rot e3))) = f (f a₂) = f a₁ = e.symm!
      change f (f (f (f e3.symm))) = e.symm
      rw [hfe3_symm]
      change f (f a₂) = e.symm
      rw [hfa2_eq, hfa1]
    · -- Subcase c ∈ {4, 5}: face κ' = faceOf (rot t') has size 4 or 5 and shares two darts at distance 2 with ≥ 20-gons!
      exfalso
      have hts_sz : faceSize rot t'.symm = faceSize rot (rot t') := (faceSize_rot_eq_symm rot t').symm
      have hc45 : 4 ≤ faceSize rot t'.symm ∧ faceSize rot t'.symm ≤ 5 := by omega
      -- First dart on κ': dk1 := f.symm t'.symm. Show faceSize rot dk1.symm ≥ 20!
      -- At v₃₄ = (f t').fst = t'.symm.fst: a₂ = rot (f t') (≥ 20), f t' (size 3), t'.symm (size c ∈ {4,5})
      -- => deg(v₃₄) = 3, and rot t'.symm = f t' (wait: rot (f t') = a₂, rot a₂ = t'.symm!)
      have hdeg_v34 : Nat.card (G.neighborSet a₂.fst) = 3 ∧ rot a₂ = t'.symm := by
        have hcl := classify_large_vertex rot hdeg3 hrot hface hpos a₂ ha2_20
        have hts_fst : t'.symm.fst = a₂.fst := by
          change t'.snd = a₂.fst; rw [(faceSuccessor_fst rot hrot t').symm, ha2_eq, rot_fst rot hrot]
        rcases hcl with ⟨h3, _⟩ | ⟨h4, h41, h42, h43⟩
        · have hrot3 : rot^[3] a₂ = a₂ := by
            have := rot_iterate_deg rot hrot a₂; rw [h3] at this; exact this
          refine ⟨h3, ?_⟩
          obtain ⟨i, hi, heq⟩ := exists_rot_iterate_of_fst_eq rot hrot hts_fst
          rw [h3] at hi
          interval_cases i
          · simp only [Function.iterate_zero, id_eq] at heq; rw [heq] at ha2_20; omega
          · simp only [Function.iterate_one] at heq; exact heq
          · exfalso
            change rot (rot a₂) = t'.symm at heq
            have h1' : rot t'.symm = a₂ := by rw [← heq]; exact hrot3
            have h2' : rot t'.symm = rot (f t') := h1'.trans ha2_eq
            have h3' : t'.symm = f t' := rot.injective h2'
            have hsz := congrArg (faceSize rot) h3'
            rw [faceSize_faceSuccessor, ht'_sz] at hsz; omega
        · exfalso
          obtain ⟨i, hi, heq⟩ := exists_rot_iterate_of_fst_eq rot hrot hts_fst
          rw [h4] at hi
          interval_cases i
          · simp only [Function.iterate_zero, id_eq] at heq; rw [heq] at ha2_20; omega
          · simp only [Function.iterate_one] at heq; rw [← heq] at hc45; omega
          · change rot (rot a₂) = t'.symm at heq; rw [← heq] at hc45; omega
          · change rot (rot (rot a₂)) = t'.symm at heq; rw [← heq] at hc45; omega
      set dk1 := f.symm t'.symm
      have hdk1_symm : dk1.symm = a₂ := by
        apply rot.injective
        change f dk1 = rot a₂
        rw [perm_apply_inv, hdeg_v34.2]
      -- Second dart on κ': f^[2] dk1 = f (f (f.symm t'.symm)) = f t'.symm = rot t' = g1.symm?
      -- Wait: f^[2] dk1 = f t'.symm = rot t'! Wait: f^[3] dk1 = f (rot t')!
      -- Check: f dk1 = t'.symm (v₃₄ → v₃); f^[2] dk1 = rot t' = g1.symm (v₃ → v₂₃); f^[3] dk1 = f g1.symm (v₂₃ → ...)!
      -- Wait: dk1 and f^[3] dk1 are at distance 3 on a 4- or 5-gon, so distance 1 or 2 the OTHER way!
      -- Even better: f^[2] (f^[3] dk1) = f^[5] dk1 = dk1 (if c=5) or f (f^[3] dk1) = dk1 (if c=4)!
      -- Check that (f^[3] dk1).symm has faceSize ≥ 20!
      have hrt_eq_g1 : rot t' = g1.symm := by
        apply rot.injective; rw [hrrr_d3, hg1_rot_symm]
      set dk2 := f (rot t')
      have hdk2_eq : dk2 = f^[3] dk1 := by
        change f (rot t') = f (f (f (f.symm t'.symm)))
        rw [perm_apply_inv]; rfl
      have hdk2_fst : dk2.fst = a₁.fst := by
        rw [← hg1_fst]; change (f (rot t')).fst = g1.fst
        rw [hrt_eq_g1]; exact faceSuccessor_fst rot hrot g1.symm
      have hdk1_sz : faceSize rot dk1 = faceSize rot t'.symm := by
        have := faceSize_faceSuccessor rot dk1
        change faceSize rot (f (f.symm t'.symm)) = faceSize rot dk1 at this
        rw [perm_apply_inv] at this
        exact this.symm
      have hdk2_sz : faceSize rot dk2 = faceSize rot t'.symm := by
        rw [hdk2_eq, faceSize_faceSuccessor_iterate, hdk1_sz]
      have hdk2_symm_20 : 20 ≤ faceSize rot dk2.symm := by
        -- At v₂₃ = a₁.fst: a₁ (≥ 20), g1 (size 3), dk2 (size c ∈ {4,5}) => deg(v₂₃) = 3 and rot dk2 = a₁!
        have hcl := classify_large_vertex rot hdeg3 hrot hface hpos a₁ ha1_20
        rcases hcl with ⟨h3, _⟩ | ⟨h4, h41, h42, h43⟩
        · have hrot3 : rot^[3] a₁ = a₁ := by
            have := rot_iterate_deg rot hrot a₁; rw [h3] at this; exact this
          obtain ⟨i, hi, heq⟩ := exists_rot_iterate_of_fst_eq rot hrot hdk2_fst
          rw [h3] at hi
          interval_cases i
          · simp only [Function.iterate_zero, id_eq] at heq; rw [heq] at ha1_20; omega
          · exfalso
            -- If dk2 = rot a₁, then faceOf dk2 = faceOf a₁.symm = faceOf (rot (f e)) = τ (size 3), contradicting hc45!
            simp only [Function.iterate_one] at heq
            have hsz := faceSize_rot_eq_symm rot a₁
            rw [heq] at hsz
            have ha1s : a₁.symm = rot (f e) := SimpleGraph.Dart.symm_symm _
            rw [ha1s, hdeg2.2] at hsz; omega
          · change rot (rot a₁) = dk2 at heq
            have hrot_dk2 : rot dk2 = a₁ := by rw [← heq]; exact hrot3
            rw [← faceSize_rot_eq_symm, hrot_dk2]; exact ha1_20
        · exfalso
          obtain ⟨i, hi, heq⟩ := exists_rot_iterate_of_fst_eq rot hrot hdk2_fst
          rw [h4] at hi
          interval_cases i
          · simp only [Function.iterate_zero, id_eq] at heq; rw [heq] at ha1_20; omega
          · simp only [Function.iterate_one] at heq; rw [← heq] at hdk2_sz; omega
          · change rot (rot a₁) = dk2 at heq; rw [← heq] at hdk2_sz; omega
          · change rot (rot (rot a₁)) = dk2 at heq; rw [← heq] at hdk2_sz; omega
      -- Now dk2 and dk1 = f^[c - 3] dk2 (c - 3 ∈ {1, 2}) are on κ' (size c ∈ {4, 5} ≤ 6) with both .symm ≥ 20!
      have hc_cases : faceSize rot t'.symm = 4 ∨ faceSize rot t'.symm = 5 := by omega
      rcases hc_cases with hc4 | hc5
      · -- c = 4: f^[1] dk2 = f^[4] dk1 = dk1!
        have hback : f^[1] dk2 = dk1 := by
          rw [hdk2_eq, ← Function.iterate_add_apply, show 1 + 3 = faceSize rot dk1 by omega]
          exact faceSuccessor_iterate_faceSize rot dk1
        exact two_edges_no_dist12 rot hconn hdeg3 hnoprism hnoanti hrot heuler hface hpos
          dk2 (by omega) 1 (Or.inl rfl) hdk2_symm_20 (by rw [hback, hdk1_symm]; exact ha2_20)
      · -- c = 5: f^[2] dk2 = f^[5] dk1 = dk1!
        have hback : f^[2] dk2 = dk1 := by
          rw [hdk2_eq, ← Function.iterate_add_apply, show 2 + 3 = faceSize rot dk1 by omega]
          exact faceSuccessor_iterate_faceSize rot dk1
        exact two_edges_no_dist12 rot hconn hdeg3 hnoprism hnoanti hrot heuler hface hpos
          dk2 (by omega) 2 (Or.inr rfl) hdk2_symm_20 (by rw [hback, hdk1_symm]; exact ha2_20)

/-- Ghidelli Lemma 2.5 (`lemma:two:edges`): on any face of size `≤ 6`, at most one dart can
border a face of size `≥ 20`. -/
theorem lemma_two_edges (rot : Equiv.Perm G.Dart)
    (hconn : G.Connected)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hnoprism : ∀ k ≥ 3, ¬ Nonempty (G ≃g (SimpleGraph.cycleGraph k).boxProd (⊤ : SimpleGraph (Fin 2))))
    (hnoanti : ∀ k ≥ 3, ¬ Nonempty (G ≃g antiprismGraph k))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (heuler : n + Nat.card (Face rot) = Nat.card G.edgeSet + 2)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    {e₁ e₂ : G.Dart} (hsame : faceOf rot e₁ = faceOf rot e₂)
    (hK : faceSize rot e₁ ≤ 6)
    (h1 : 20 ≤ faceSize rot e₁.symm) (h2 : 20 ≤ faceSize rot e₂.symm) :
    e₁ = e₂ := by
  by_contra hne
  set f := faceSuccessor rot
  set K := faceSize rot e₁
  -- Express e₂ = f^[j] e₁ for some 0 < j < K
  have hsc : f.SameCycle e₁ e₂ := (faceOf_eq_iff rot e₁ e₂).mp hsame
  obtain ⟨t, ht⟩ := hsc
  have hKpos : 0 < K := faceSize_pos rot e₁
  set j := (t % (K : ℤ)).toNat
  have hj_lt : j < K := by
    have h1' : 0 ≤ t % (K : ℤ) := Int.emod_nonneg t (by exact_mod_cast hKpos.ne')
    have h2' : t % (K : ℤ) < (K : ℤ) := Int.emod_lt_of_pos t (by exact_mod_cast hKpos)
    omega
  have he2_eq : f^[j] e₁ = e₂ := by
    have hper : (f ^ (K : ℤ)) e₁ = e₁ := by
      rw [zpow_natCast, Equiv.Perm.coe_pow]; exact faceSuccessor_iterate_faceSize rot e₁
    have hq : ∀ m : ℤ, (f ^ ((K : ℤ) * m)) e₁ = e₁ := by
      intro m; rw [zpow_mul]
      induction m using Int.induction_on with
      | zero => simp
      | succ a ih => rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, hper, ih]
      | pred a ih =>
        rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply]
        have hinv : ((f ^ (K : ℤ))⁻¹ : Equiv.Perm G.Dart) e₁ = e₁ := by
          have := congrArg (⇑((f ^ (K : ℤ))⁻¹ : Equiv.Perm G.Dart)) hper
          simpa using this.symm
        rw [hinv, ih]
    have hdiv : t = t % (K : ℤ) + (K : ℤ) * (t / (K : ℤ)) := by
      linarith [Int.emod_add_mul_ediv t (K : ℤ)]
    have hnn : 0 ≤ t % (K : ℤ) := Int.emod_nonneg t (by exact_mod_cast hKpos.ne')
    have hcast : (j : ℤ) = t % (K : ℤ) := Int.toNat_of_nonneg hnn
    rw [← Equiv.Perm.coe_pow, ← zpow_natCast, hcast, ← ht]
    conv_rhs => rw [hdiv, zpow_add, Equiv.Perm.mul_apply, hq]
  have hj_pos : 0 < j := by
    by_contra hj0
    have : j = 0 := by omega
    rw [this] at he2_eq; exact hne he2_eq
  -- Reduce to 0 < k ≤ K / 2 (so k ∈ {1, 2, 3})
  have hred : ∀ e : G.Dart, faceSize rot e = K →
      ∀ k : ℕ, 0 < k → 2 * k ≤ K →
      20 ≤ faceSize rot e.symm → 20 ≤ faceSize rot (f^[k] e).symm → False := by
    intro e heK k hk h2k ha hb
    have hk3 : k ≤ 3 := by omega
    interval_cases k
    · exact two_edges_no_dist12 rot hconn hdeg3 hnoprism hnoanti hrot heuler hface hpos
        e (by omega) 1 (Or.inl rfl) ha hb
    · exact two_edges_no_dist12 rot hconn hdeg3 hnoprism hnoanti hrot heuler hface hpos
        e (by omega) 2 (Or.inr rfl) ha hb
    · -- k = 3 => K = 6; apply two_edges_hex_step to both e and f^[3] e!
      have hK6 : faceSize rot e = 6 := by omega
      have hstep1 := two_edges_hex_step rot hconn hdeg3 hnoprism hnoanti hrot heuler hface hpos
        e hK6 ha hb
      have he3_sz : faceSize rot (f^[3] e) = 6 := (faceSize_faceSuccessor_iterate rot e 3).trans hK6
      have hf6 : f^[3] (f^[3] e) = e := by
        rw [← Function.iterate_add_apply, show 3 + 3 = faceSize rot e by omega]
        exact faceSuccessor_iterate_faceSize rot e
      have hstep2 := two_edges_hex_step rot hconn hdeg3 hnoprism hnoanti hrot heuler hface hpos
        (f^[3] e) he3_sz hb (by rw [hf6]; exact ha)
      rw [hf6] at hstep2
      -- Composing hstep1 and hstep2 gives f^[r] e.symm = e.symm for r ∈ {6, 7, 8} => faceSize e.symm ≤ 8!
      have hper_le : ∃ r : ℕ, 0 < r ∧ r ≤ 8 ∧ f^[r] e.symm = e.symm := by
        rcases hstep1 with h3a | h4a <;> rcases hstep2 with h3b | h4b
        · exact ⟨6, by decide, by decide, by rw [show 6 = 3 + 3 by rfl, Function.iterate_add_apply, h3b, h3a]⟩
        · exact ⟨7, by decide, by decide, by rw [show 7 = 3 + 4 by rfl, Function.iterate_add_apply, h4b, h3a]⟩
        · exact ⟨7, by decide, by decide, by rw [show 7 = 4 + 3 by rfl, Function.iterate_add_apply, h3b, h4a]⟩
        · exact ⟨8, by decide, by decide, by rw [show 8 = 4 + 4 by rfl, Function.iterate_add_apply, h4b, h4a]⟩
      rcases hper_le with ⟨r, hrpos, hrle, hfr⟩
      have hdvd : Function.minimalPeriod f e.symm ∣ r :=
        Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hfr
      have hle : Function.minimalPeriod f e.symm ≤ r := Nat.le_of_dvd hrpos hdvd
      rw [← faceSize_eq_minimalPeriod rot e.symm] at hle
      omega
  by_cases hhalf : 2 * j ≤ K
  · exact hred e₁ rfl j hj_pos hhalf h1 (by rw [he2_eq]; exact h2)
  · have he2K : faceSize rot e₂ = K := (faceSize_congr rot hsame).symm
    have hback : f^[K - j] e₂ = e₁ := by
      rw [← he2_eq, ← Function.iterate_add_apply, show K - j + j = K by omega]
      exact faceSuccessor_iterate_faceSize rot e₁
    exact hred e₂ he2K (K - j) (by omega) (by omega) h2 (by rw [hback]; exact h1)

end OrbitAndBigClose

section NoFaceGe42

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Helper: if `3 ≤ a, b` and `42 ≤ c` and `1/a + 1/b + 1/c > 1/2`, then either
`{a, b}` contains `3` and the other is `≤ 6`, or `a = 4 ∧ b = 4`. -/
lemma deg3_with_ge42 {a b c : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 42 ≤ c)
    (hpos : (1 : ℚ) / 2 < (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹) :
    (a = 3 ∧ b ≤ 6) ∨ (b = 3 ∧ a ≤ 6) ∨ (a = 4 ∧ b = 4) := by
  have hc' : (c : ℚ)⁻¹ ≤ (42 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hc)
  rcases deg3_with_large ha hb (by omega) hpos with ⟨rfl, hb8⟩ | ⟨rfl, ha8⟩ | h44
  · left; refine ⟨rfl, ?_⟩
    by_contra h
    have hb' : (b : ℚ)⁻¹ ≤ (7 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (show 7 ≤ b by omega))
    norm_num at hpos; linarith
  · right; left; refine ⟨rfl, ?_⟩
    by_contra h
    have ha' : (a : ℚ)⁻¹ ≤ (7 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (show 7 ≤ a by omega))
    norm_num at hpos; linarith
  · exact Or.inr (Or.inr h44)

/-- Classification of any vertex incident to a face of size `≥ 42` into Ghidelli's `A₁..A₆`. -/
theorem classify_ge42_vertex (rot : Equiv.Perm G.Dart)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    (d : G.Dart) (hd : 42 ≤ faceSize rot d) :
    (Nat.card (G.neighborSet d.fst) = 4 ∧
      faceSize rot (rot d) = 3 ∧ faceSize rot (rot (rot d)) = 3 ∧
      faceSize rot (rot (rot (rot d))) = 3) ∨
    (Nat.card (G.neighborSet d.fst) = 3 ∧
      ((faceSize rot (rot d) = 4 ∧ faceSize rot (rot (rot d)) = 4) ∨
       (faceSize rot (rot d) = 3 ∧ faceSize rot (rot (rot d)) ≤ 6) ∨
       (faceSize rot (rot (rot d)) = 3 ∧ faceSize rot (rot d) ≤ 6))) := by
  rcases classify_large_vertex rot hdeg3 hrot hface hpos d (by omega) with ⟨h3, _⟩ | h4
  · right
    refine ⟨h3, ?_⟩
    have hcurv := hpos d.fst
    rw [curvature_deg3 rot hrot d h3] at hcurv
    rcases deg3_with_ge42 (hface (rot d)) (hface (rot (rot d))) hd (by linarith) with h1 | h2 | h3'
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
    · exact Or.inl h3'
  · exact Or.inl h4

/-- Vertex class `1..6` on a face of size `≥ 42`, indexed by its boundary dart `d`. -/
noncomputable def bigClass (rot : Equiv.Perm G.Dart) (d : G.Dart) : ℕ := by
  classical
  exact
    if Nat.card (G.neighborSet d.fst) = 4 then 1
    else if faceSize rot (rot d) = 4 ∧ faceSize rot (rot (rot d)) = 4 then 2
    else if faceSize rot (rot d) = 3 ∧ faceSize rot (rot (rot d)) = 3 then 3
    else if (faceSize rot (rot d) = 3 ∧ faceSize rot (rot (rot d)) = 4) ∨
            (faceSize rot (rot d) = 4 ∧ faceSize rot (rot (rot d)) = 3) then 4
    else if (faceSize rot (rot d) = 3 ∧ faceSize rot (rot (rot d)) = 5) ∨
            (faceSize rot (rot d) = 5 ∧ faceSize rot (rot (rot d)) = 3) then 5
    else 6

/-- Exact characterization and curvature of each `bigClass` for a dart `d` with `faceSize rot d ≥ 42`. -/
lemma bigClass_spec (rot : Equiv.Perm G.Dart)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    (d : G.Dart) (hd : 42 ≤ faceSize rot d) :
    (bigClass rot d = 1 ∧ Nat.card (G.neighborSet d.fst) = 4 ∧
      faceSize rot (rot d) = 3 ∧ faceSize rot (rot (rot d)) = 3 ∧
      faceSize rot (rot (rot (rot d))) = 3 ∧
      curvature rot d.fst = (faceSize rot d : ℚ)⁻¹) ∨
    (bigClass rot d = 2 ∧ Nat.card (G.neighborSet d.fst) = 3 ∧
      faceSize rot (rot d) = 4 ∧ faceSize rot (rot (rot d)) = 4 ∧
      curvature rot d.fst = (faceSize rot d : ℚ)⁻¹) ∨
    (bigClass rot d = 3 ∧ Nat.card (G.neighborSet d.fst) = 3 ∧
      faceSize rot (rot d) = 3 ∧ faceSize rot (rot (rot d)) = 3 ∧
      curvature rot d.fst = (faceSize rot d : ℚ)⁻¹ + 1 / 6) ∨
    (bigClass rot d = 4 ∧ Nat.card (G.neighborSet d.fst) = 3 ∧
      ((faceSize rot (rot d) = 3 ∧ faceSize rot (rot (rot d)) = 4) ∨
       (faceSize rot (rot d) = 4 ∧ faceSize rot (rot (rot d)) = 3)) ∧
      curvature rot d.fst = (faceSize rot d : ℚ)⁻¹ + 1 / 12) ∨
    (bigClass rot d = 5 ∧ Nat.card (G.neighborSet d.fst) = 3 ∧
      ((faceSize rot (rot d) = 3 ∧ faceSize rot (rot (rot d)) = 5) ∨
       (faceSize rot (rot d) = 5 ∧ faceSize rot (rot (rot d)) = 3)) ∧
      curvature rot d.fst = (faceSize rot d : ℚ)⁻¹ + 1 / 30) ∨
    (bigClass rot d = 6 ∧ Nat.card (G.neighborSet d.fst) = 3 ∧
      ((faceSize rot (rot d) = 3 ∧ faceSize rot (rot (rot d)) = 6) ∨
       (faceSize rot (rot d) = 6 ∧ faceSize rot (rot (rot d)) = 3)) ∧
      curvature rot d.fst = (faceSize rot d : ℚ)⁻¹) := by
  have hcl := classify_ge42_vertex rot hdeg3 hrot hface hpos d hd
  have h1 := hface (rot d)
  have h2 := hface (rot (rot d))
  rcases hcl with ⟨h4, h41, h42, h43⟩ | ⟨h3, hcases⟩
  · left
    have hbc : bigClass rot d = 1 := by simp [bigClass, h4]
    refine ⟨hbc, h4, h41, h42, h43, ?_⟩
    rw [curvature_deg4 rot hrot d h4, h41, h42, h43]; push_cast; ring
  · have hcurv3 := curvature_deg3 rot hrot d h3
    rcases hcases with ⟨ha4, hb4⟩ | ⟨ha3, hb6⟩ | ⟨hb3, ha6⟩
    · right; left
      have hbc : bigClass rot d = 2 := by simp [bigClass, h3, ha4, hb4]
      refine ⟨hbc, h3, ha4, hb4, ?_⟩
      rw [hcurv3, ha4, hb4]; push_cast; ring
    · have hb_cases : faceSize rot (rot (rot d)) = 3 ∨ faceSize rot (rot (rot d)) = 4 ∨
          faceSize rot (rot (rot d)) = 5 ∨ faceSize rot (rot (rot d)) = 6 := by omega
      rcases hb_cases with hb3 | hb4 | hb5 | hb6'
      · right; right; left
        have hbc : bigClass rot d = 3 := by simp [bigClass, h3, ha3, hb3]
        refine ⟨hbc, h3, ha3, hb3, ?_⟩
        rw [hcurv3, ha3, hb3]; push_cast; ring
      · right; right; right; left
        have hbc : bigClass rot d = 4 := by simp [bigClass, h3, ha3, hb4]
        refine ⟨hbc, h3, Or.inl ⟨ha3, hb4⟩, ?_⟩
        rw [hcurv3, ha3, hb4]; push_cast; ring
      · right; right; right; right; left
        have hbc : bigClass rot d = 5 := by simp [bigClass, h3, ha3, hb5]
        refine ⟨hbc, h3, Or.inl ⟨ha3, hb5⟩, ?_⟩
        rw [hcurv3, ha3, hb5]; push_cast; ring
      · right; right; right; right; right
        have hbc : bigClass rot d = 6 := by simp [bigClass, h3, ha3, hb6']
        refine ⟨hbc, h3, Or.inl ⟨ha3, hb6'⟩, ?_⟩
        rw [hcurv3, ha3, hb6']; push_cast; ring
    · have ha_cases : faceSize rot (rot d) = 3 ∨ faceSize rot (rot d) = 4 ∨
          faceSize rot (rot d) = 5 ∨ faceSize rot (rot d) = 6 := by omega
      rcases ha_cases with ha3 | ha4 | ha5 | ha6'
      · right; right; left
        have hbc : bigClass rot d = 3 := by simp [bigClass, h3, ha3, hb3]
        refine ⟨hbc, h3, ha3, hb3, ?_⟩
        rw [hcurv3, ha3, hb3]; push_cast; ring
      · right; right; right; left
        have hbc : bigClass rot d = 4 := by simp [bigClass, h3, ha4, hb3]
        refine ⟨hbc, h3, Or.inr ⟨ha4, hb3⟩, ?_⟩
        rw [hcurv3, ha4, hb3]; push_cast; ring
      · right; right; right; right; left
        have hbc : bigClass rot d = 5 := by simp [bigClass, h3, ha5, hb3]
        refine ⟨hbc, h3, Or.inr ⟨ha5, hb3⟩, ?_⟩
        rw [hcurv3, ha5, hb3]; push_cast; ring
      · right; right; right; right; right
        have hbc : bigClass rot d = 6 := by simp [bigClass, h3, ha6', hb3]
        refine ⟨hbc, h3, Or.inr ⟨ha6', hb3⟩, ?_⟩
        rw [hcurv3, ha6', hb3]; push_cast; ring

/-- The other face size on the incoming boundary dart `(f.symm d).symm` equals `faceSize rot (rot⁻¹ d)`. -/
lemma faceSize_prev_symm (rot : Equiv.Perm G.Dart) (d : G.Dart) :
    faceSize rot ((faceSuccessor rot).symm d).symm = faceSize rot (rot⁻¹ d) := by
  have h : ((faceSuccessor rot).symm d).symm = rot⁻¹ d := by
    apply rot.injective
    rw [perm_apply_inv']
    exact perm_apply_inv (faceSuccessor rot) d
  rw [h]

/-- Curvature lower bound for any vertex with two `4`-gons and no `≥ 20`-gon (`v ∈ C₂`): `K(v) ≥ 1/30`. -/
lemma curvature_ge_1_30_of_two_fours (rot : Equiv.Perm G.Dart)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    (e : G.Dart) (h4a : faceSize rot e = 4) (h4b : faceSize rot (rot e) = 4)
    (hnobig : ∀ d : G.Dart, d.fst = e.fst → faceSize rot d ≤ 19) :
    (1 : ℚ) / 30 ≤ curvature rot e.fst := by
  have hge := hdeg3 e.fst
  have hle := deg_le_five rot hface hpos e.fst
  have hcurv := hpos e.fst
  have hcases : Nat.card (G.neighborSet e.fst) = 3 ∨
      Nat.card (G.neighborSet e.fst) = 4 ∨ Nat.card (G.neighborSet e.fst) = 5 := by omega
  rcases hcases with h3 | h4 | h5
  · rw [curvature_deg3 rot hrot e h3, h4a, h4b]
    have h19 : faceSize rot (rot (rot e)) ≤ 19 := hnobig _ (by rw [rot_fst rot hrot, rot_fst rot hrot])
    have h19pos : 0 < faceSize rot (rot (rot e)) := faceSize_pos rot _
    have hinv : (19 : ℚ)⁻¹ ≤ (faceSize rot (rot (rot e)) : ℚ)⁻¹ :=
      inv_anti₀ (by exact_mod_cast h19pos) (by exact_mod_cast h19)
    push_cast; linarith
  · rw [curvature_deg4 rot hrot e h4, h4a, h4b] at hcurv ⊢
    set c := faceSize rot (rot (rot e))
    set d' := faceSize rot (rot (rot (rot e)))
    have hc3 : 3 ≤ c := hface _
    have hd3 : 3 ≤ d' := hface _
    -- 1/4 + 1/4 + 1/c + 1/d' > 1 => 1/c + 1/d' > 1/2 => min(c, d') = 3 and max(c, d') ≤ 5
    have hcd : (1 : ℚ) / 2 < (c : ℚ)⁻¹ + (d' : ℚ)⁻¹ := by push_cast at hcurv; linarith
    have hmin3 : c = 3 ∨ d' = 3 := by
      by_contra h; push Not at h
      have hc4 : (c : ℚ)⁻¹ ≤ (4 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ c by omega))
      have hd4 : (d' : ℚ)⁻¹ ≤ (4 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ d' by omega))
      linarith
    rcases hmin3 with hc3' | hd3'
    · rw [hc3'] at hcd ⊢
      have hd5 : d' ≤ 5 := by
        by_contra h
        have hd6 : (d' : ℚ)⁻¹ ≤ (6 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (show 6 ≤ d' by omega))
        norm_num at hcd; linarith
      have hdinv : (5 : ℚ)⁻¹ ≤ (d' : ℚ)⁻¹ := inv_anti₀ (by exact_mod_cast (show 0 < d' by omega)) (by exact_mod_cast hd5)
      push_cast; linarith
    · rw [hd3'] at hcd ⊢
      have hc5 : c ≤ 5 := by
        by_contra h
        have hc6 : (c : ℚ)⁻¹ ≤ (6 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (show 6 ≤ c by omega))
        norm_num at hcd; linarith
      have hcinv : (5 : ℚ)⁻¹ ≤ (c : ℚ)⁻¹ := inv_anti₀ (by exact_mod_cast (show 0 < c by omega)) (by exact_mod_cast hc5)
      push_cast; linarith
  · exfalso
    rw [curvature_deg5 rot hrot e h5, h4a, h4b] at hcurv
    have h1' : (faceSize rot (rot (rot e)) : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hface _)
    have h2' : (faceSize rot (rot (rot (rot e))) : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hface _)
    have h3' : (faceSize rot (rot (rot (rot (rot e)))) : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hface _)
    push_cast at hcurv; linarith

/-- Curvature lower bound when a vertex has three triangles and no `≥ 20`-gon (`A₁-A₁` apex): `K(v) ≥ 1/30`. -/
lemma curvature_ge_1_30_of_three_tris (rot : Equiv.Perm G.Dart)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    (e : G.Dart)
    (h3a : faceSize rot e = 3) (h3b : faceSize rot (rot e) = 3)
    (h3c : faceSize rot (rot (rot e)) = 3)
    (hnobig : ∀ d : G.Dart, d.fst = e.fst → faceSize rot d ≤ 19) :
    (1 : ℚ) / 30 ≤ curvature rot e.fst := by
  have hge := hdeg3 e.fst
  have hle := deg_le_five rot hface hpos e.fst
  have hcurv := hpos e.fst
  have hcases : Nat.card (G.neighborSet e.fst) = 3 ∨
      Nat.card (G.neighborSet e.fst) = 4 ∨ Nat.card (G.neighborSet e.fst) = 5 := by omega
  rcases hcases with h3 | h4 | h5
  · rw [curvature_deg3 rot hrot e h3, h3a, h3b, h3c]; push_cast; linarith
  · rw [curvature_deg4 rot hrot e h4, h3a, h3b, h3c]
    have h19 : faceSize rot (rot (rot (rot e))) ≤ 19 :=
      hnobig _ (by rw [rot_fst rot hrot, rot_fst rot hrot, rot_fst rot hrot])
    have hinv : (19 : ℚ)⁻¹ ≤ (faceSize rot (rot (rot (rot e))) : ℚ)⁻¹ :=
      inv_anti₀ (by exact_mod_cast faceSize_pos rot _) (by exact_mod_cast h19)
    push_cast; linarith
  · rw [curvature_deg5 rot hrot e h5, h3a, h3b, h3c] at hcurv ⊢
    set d1 := faceSize rot (rot (rot (rot e)))
    set d2 := faceSize rot (rot (rot (rot (rot e))))
    have hd1 : 3 ≤ d1 := hface _
    have hd2 : 3 ≤ d2 := hface _
    have hsum : (1 : ℚ) / 2 < (d1 : ℚ)⁻¹ + (d2 : ℚ)⁻¹ := by push_cast at hcurv; linarith
    have hmin3 : d1 = 3 ∨ d2 = 3 := by
      by_contra h; push Not at h
      have h1' : (d1 : ℚ)⁻¹ ≤ (4 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ d1 by omega))
      have h2' : (d2 : ℚ)⁻¹ ≤ (4 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ d2 by omega))
      linarith
    rcases hmin3 with hd1' | hd2'
    · rw [hd1'] at hsum ⊢
      have h5' : d2 ≤ 5 := by
        by_contra h
        have h6' : (d2 : ℚ)⁻¹ ≤ (6 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (show 6 ≤ d2 by omega))
        norm_num at hsum; linarith
      have hinv : (5 : ℚ)⁻¹ ≤ (d2 : ℚ)⁻¹ := inv_anti₀ (by exact_mod_cast (show 0 < d2 by omega)) (by exact_mod_cast h5')
      push_cast; linarith
    · rw [hd2'] at hsum ⊢
      have h5' : d1 ≤ 5 := by
        by_contra h
        have h6' : (d1 : ℚ)⁻¹ ≤ (6 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (show 6 ≤ d1 by omega))
        norm_num at hsum; linarith
      have hinv : (5 : ℚ)⁻¹ ≤ (d1 : ℚ)⁻¹ := inv_anti₀ (by exact_mod_cast (show 0 < d1 by omega)) (by exact_mod_cast h5')
      push_cast; linarith

/-- Curvature lower bounds for vertices containing `(3, 3, 5)`, `(3, 5, 6)`, `(3, 3, 6)`, `(5, 6)`. -/
lemma curvature_ge_of_335 (rot : Equiv.Perm G.Dart)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    (e : G.Dart)
    (h3a : faceSize rot e = 3) (h3b : faceSize rot (rot e) = 3)
    (h5 : faceSize rot (rot (rot e)) = 5 ∨ faceSize rot (rot⁻¹ e) = 5) :
    (1 : ℚ) / 210 ≤ curvature rot e.fst := by
  have hge := hdeg3 e.fst
  have hle := deg_le_five rot hface hpos e.fst
  have hcurv := hpos e.fst
  have hcases : Nat.card (G.neighborSet e.fst) = 3 ∨
      Nat.card (G.neighborSet e.fst) = 4 ∨ Nat.card (G.neighborSet e.fst) = 5 := by omega
  rcases hcases with h3 | h4 | h5'
  · have hrot3 : rot^[3] e = e := by have := rot_iterate_deg rot hrot e; rw [h3] at this; exact this
    have hinv : rot⁻¹ e = rot (rot e) := by apply rot.injective; rw [perm_apply_inv']; exact hrot3.symm
    rw [hinv] at h5
    have h5e : faceSize rot (rot (rot e)) = 5 := by rcases h5 with h | h <;> exact h
    rw [curvature_deg3 rot hrot e h3, h3a, h3b, h5e]; push_cast; linarith
  · have hrot4 : rot^[4] e = e := by have := rot_iterate_deg rot hrot e; rw [h4] at this; exact this
    have hinv : rot⁻¹ e = rot (rot (rot e)) := by apply rot.injective; rw [perm_apply_inv']; exact hrot4.symm
    rw [hinv] at h5
    rw [curvature_deg4 rot hrot e h4, h3a, h3b] at hcurv ⊢
    rcases h5 with h5a | h5b
    · rw [h5a] at hcurv ⊢
      set d' := faceSize rot (rot (rot (rot e)))
      have hd7 : d' ≤ 7 := by
        by_contra h
        have h8 : (d' : ℚ)⁻¹ ≤ (8 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (show 8 ≤ d' by omega))
        push_cast at hcurv; linarith
      have hinv' : (7 : ℚ)⁻¹ ≤ (d' : ℚ)⁻¹ := inv_anti₀ (by exact_mod_cast faceSize_pos rot _) (by exact_mod_cast hd7)
      push_cast; linarith
    · rw [h5b] at hcurv ⊢
      set d' := faceSize rot (rot (rot e))
      have hd7 : d' ≤ 7 := by
        by_contra h
        have h8 : (d' : ℚ)⁻¹ ≤ (8 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (show 8 ≤ d' by omega))
        push_cast at hcurv; linarith
      have hinv' : (7 : ℚ)⁻¹ ≤ (d' : ℚ)⁻¹ := inv_anti₀ (by exact_mod_cast faceSize_pos rot _) (by exact_mod_cast hd7)
      push_cast; linarith
  · have hrot5 : rot^[5] e = e := by have := rot_iterate_deg rot hrot e; rw [h5'] at this; exact this
    have hinv : rot⁻¹ e = rot (rot (rot (rot e))) := by apply rot.injective; rw [perm_apply_inv']; exact hrot5.symm
    rw [hinv] at h5
    rw [curvature_deg5 rot hrot e h5', h3a, h3b] at hcurv ⊢
    rcases h5 with h5a | h5b
    · rw [h5a] at hcurv ⊢
      set d1 := faceSize rot (rot (rot (rot e)))
      set d2 := faceSize rot (rot (rot (rot (rot e))))
      have hd1 : 3 ≤ d1 := hface _; have hd2 : 3 ≤ d2 := hface _
      have h1' : (d1 : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hd1)
      have h2' : (d2 : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hd2)
      have hd1_3 : d1 = 3 := by
        by_contra h
        have h4' : (d1 : ℚ)⁻¹ ≤ (4 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ d1 by omega))
        push_cast at hcurv; linarith
      have hd2_3 : d2 = 3 := by
        by_contra h
        have h4' : (d2 : ℚ)⁻¹ ≤ (4 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ d2 by omega))
        push_cast at hcurv; linarith
      rw [hd1_3, hd2_3]; push_cast; linarith
    · rw [h5b] at hcurv ⊢
      set d1 := faceSize rot (rot (rot e))
      set d2 := faceSize rot (rot (rot (rot e)))
      have hd1 : 3 ≤ d1 := hface _; have hd2 : 3 ≤ d2 := hface _
      have h1' : (d1 : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hd1)
      have h2' : (d2 : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hd2)
      have hd1_3 : d1 = 3 := by
        by_contra h
        have h4' : (d1 : ℚ)⁻¹ ≤ (4 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ d1 by omega))
        push_cast at hcurv; linarith
      have hd2_3 : d2 = 3 := by
        by_contra h
        have h4' : (d2 : ℚ)⁻¹ ≤ (4 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ d2 by omega))
        push_cast at hcurv; linarith
      rw [hd1_3, hd2_3]; push_cast; linarith

lemma curvature_ge_of_356 (rot : Equiv.Perm G.Dart)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    (e : G.Dart)
    (ha : faceSize rot e = 3)
    (hb : (faceSize rot (rot e) = 5 ∧ faceSize rot (rot (rot e)) = 6) ∨
          (faceSize rot (rot e) = 6 ∧ faceSize rot (rot (rot e)) = 5) ∨
          (faceSize rot (rot e) = 5 ∧ faceSize rot (rot⁻¹ e) = 6) ∨
          (faceSize rot (rot e) = 6 ∧ faceSize rot (rot⁻¹ e) = 5)) :
    (1 : ℚ) / 30 ≤ curvature rot e.fst := by
  have hge := hdeg3 e.fst
  have hle := deg_le_five rot hface hpos e.fst
  have hcurv := hpos e.fst
  have hcases : Nat.card (G.neighborSet e.fst) = 3 ∨
      Nat.card (G.neighborSet e.fst) = 4 ∨ Nat.card (G.neighborSet e.fst) = 5 := by omega
  rcases hcases with h3 | h4 | h5
  · have hrot3 : rot^[3] e = e := by have := rot_iterate_deg rot hrot e; rw [h3] at this; exact this
    have hinv : rot⁻¹ e = rot (rot e) := by apply rot.injective; rw [perm_apply_inv']; exact hrot3.symm
    rw [curvature_deg3 rot hrot e h3, ha]
    rw [hinv] at hb
    rcases hb with ⟨h5', h6'⟩ | ⟨h6', h5'⟩ | ⟨h5', h6'⟩ | ⟨h6', h5'⟩ <;>
      · rw [h5', h6']; push_cast; linarith
  · have hrot4 : rot^[4] e = e := by have := rot_iterate_deg rot hrot e; rw [h4] at this; exact this
    have hinv : rot⁻¹ e = rot (rot (rot e)) := by apply rot.injective; rw [perm_apply_inv']; exact hrot4.symm
    rw [curvature_deg4 rot hrot e h4, ha] at hcurv ⊢
    rw [hinv] at hb
    -- In all 4 cases, the 4th dart must have faceSize 3 (since 1/3 + 1/5 + 1/6 + 1/4 = 19/20 < 1!)
    rcases hb with ⟨h5', h6'⟩ | ⟨h6', h5'⟩ | ⟨h5', h6'⟩ | ⟨h6', h5'⟩
    · rw [h5', h6'] at hcurv ⊢
      have h3d : faceSize rot (rot (rot (rot e))) = 3 := by
        have := hface (rot (rot (rot e))); by_contra h
        have h4' : (faceSize rot (rot (rot (rot e))) : ℚ)⁻¹ ≤ (4 : ℚ)⁻¹ :=
          inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ faceSize rot (rot (rot (rot e))) by omega))
        push_cast at hcurv; linarith
      rw [h3d]; push_cast; linarith
    · rw [h6', h5'] at hcurv ⊢
      have h3d : faceSize rot (rot (rot (rot e))) = 3 := by
        have := hface (rot (rot (rot e))); by_contra h
        have h4' : (faceSize rot (rot (rot (rot e))) : ℚ)⁻¹ ≤ (4 : ℚ)⁻¹ :=
          inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ faceSize rot (rot (rot (rot e))) by omega))
        push_cast at hcurv; linarith
      rw [h3d]; push_cast; linarith
    · rw [h5', h6'] at hcurv ⊢
      have h3d : faceSize rot (rot (rot e)) = 3 := by
        have := hface (rot (rot e)); by_contra h
        have h4' : (faceSize rot (rot (rot e)) : ℚ)⁻¹ ≤ (4 : ℚ)⁻¹ :=
          inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ faceSize rot (rot (rot e)) by omega))
        push_cast at hcurv; linarith
      rw [h3d]; push_cast; linarith
    · rw [h6', h5'] at hcurv ⊢
      have h3d : faceSize rot (rot (rot e)) = 3 := by
        have := hface (rot (rot e)); by_contra h
        have h4' : (faceSize rot (rot (rot e)) : ℚ)⁻¹ ≤ (4 : ℚ)⁻¹ :=
          inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ faceSize rot (rot (rot e)) by omega))
        push_cast at hcurv; linarith
      rw [h3d]; push_cast; linarith
  · exfalso
    have hrot5 : rot^[5] e = e := by have := rot_iterate_deg rot hrot e; rw [h5] at this; exact this
    have hinv : rot⁻¹ e = rot (rot (rot (rot e))) := by apply rot.injective; rw [perm_apply_inv']; exact hrot5.symm
    rw [curvature_deg5 rot hrot e h5, ha] at hcurv
    rw [hinv] at hb
    have hle3 : ∀ d : G.Dart, (faceSize rot d : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := fun d =>
      inv_anti₀ (by norm_num) (by exact_mod_cast hface d)
    rcases hb with ⟨h5', h6'⟩ | ⟨h6', h5'⟩ | ⟨h5', h6'⟩ | ⟨h6', h5'⟩ <;>
      · rw [h5', h6'] at hcurv
        have := hle3 (rot (rot e))
        have := hle3 (rot (rot (rot e)))
        have := hle3 (rot (rot (rot (rot e))))
        push_cast at hcurv; linarith

lemma curvature_ge_of_336_ne_3356 (rot : Equiv.Perm G.Dart)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    (e : G.Dart)
    (h3a : faceSize rot e = 3)
    (h3b : faceSize rot (rot e) = 3)
    (h6 : faceSize rot (rot (rot e)) = 6 ∨ faceSize rot (rot⁻¹ e) = 6) :
    (Nat.card (G.neighborSet e.fst) = 4 ∧
      (faceSize rot (rot (rot e)) = 5 ∨ faceSize rot (rot (rot (rot e))) = 5) ∧
      curvature rot e.fst = 1 / 30) ∨
    (1 : ℚ) / 12 ≤ curvature rot e.fst := by
  have hge := hdeg3 e.fst
  have hle := deg_le_five rot hface hpos e.fst
  have hcurv := hpos e.fst
  have hcases : Nat.card (G.neighborSet e.fst) = 3 ∨
      Nat.card (G.neighborSet e.fst) = 4 ∨ Nat.card (G.neighborSet e.fst) = 5 := by omega
  rcases hcases with h3 | h4 | h5
  · right
    have hrot3 : rot^[3] e = e := by have := rot_iterate_deg rot hrot e; rw [h3] at this; exact this
    have hinv : rot⁻¹ e = rot (rot e) := by apply rot.injective; rw [perm_apply_inv']; exact hrot3.symm
    rw [hinv] at h6
    have h6' : faceSize rot (rot (rot e)) = 6 := by rcases h6 with h | h <;> exact h
    rw [curvature_deg3 rot hrot e h3, h3a, h3b, h6']; push_cast; linarith
  · have hrot4 : rot^[4] e = e := by have := rot_iterate_deg rot hrot e; rw [h4] at this; exact this
    have hinv : rot⁻¹ e = rot (rot (rot e)) := by apply rot.injective; rw [perm_apply_inv']; exact hrot4.symm
    rw [hinv] at h6
    rw [curvature_deg4 rot hrot e h4, h3a, h3b] at hcurv ⊢
    rcases h6 with h6a | h6b
    · rw [h6a] at hcurv ⊢
      set d' := faceSize rot (rot (rot (rot e)))
      have hd3 : 3 ≤ d' := hface _
      have hd5 : d' ≤ 5 := by
        by_contra h
        have h6' : (d' : ℚ)⁻¹ ≤ (6 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (show 6 ≤ d' by omega))
        push_cast at hcurv; linarith
      have hdc : d' = 3 ∨ d' = 4 ∨ d' = 5 := by omega
      rcases hdc with h | h | h
      · right; rw [h]; push_cast; linarith
      · right; rw [h]; push_cast; linarith
      · left; refine ⟨h4, Or.inr h, ?_⟩; rw [h]; push_cast; ring
    · rw [h6b] at hcurv ⊢
      set d' := faceSize rot (rot (rot e))
      have hd3 : 3 ≤ d' := hface _
      have hd5 : d' ≤ 5 := by
        by_contra h
        have h6' : (d' : ℚ)⁻¹ ≤ (6 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (show 6 ≤ d' by omega))
        push_cast at hcurv; linarith
      have hdc : d' = 3 ∨ d' = 4 ∨ d' = 5 := by omega
      rcases hdc with h | h | h
      · right; rw [h]; push_cast; linarith
      · right; rw [h]; push_cast; linarith
      · left; refine ⟨h4, Or.inl h, ?_⟩; rw [h]; push_cast; ring
  · exfalso
    have hrot5 : rot^[5] e = e := by have := rot_iterate_deg rot hrot e; rw [h5] at this; exact this
    have hinv : rot⁻¹ e = rot (rot (rot (rot e))) := by apply rot.injective; rw [perm_apply_inv']; exact hrot5.symm
    rw [hinv] at h6
    rw [curvature_deg5 rot hrot e h5, h3a, h3b] at hcurv
    have hle3 : ∀ d : G.Dart, (faceSize rot d : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := fun d =>
      inv_anti₀ (by norm_num) (by exact_mod_cast hface d)
    rcases h6 with h6a | h6b
    · rw [h6a] at hcurv
      have := hle3 (rot (rot (rot e))); have := hle3 (rot (rot (rot (rot e))))
      push_cast at hcurv; linarith
    · rw [h6b] at hcurv
      have := hle3 (rot (rot e)); have := hle3 (rot (rot (rot e)))
      push_cast at hcurv; linarith

lemma curvature_ge_of_56 (rot : Equiv.Perm G.Dart)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    (e : G.Dart)
    (h56 : (faceSize rot e = 5 ∧ faceSize rot (rot e) = 6) ∨
           (faceSize rot e = 6 ∧ faceSize rot (rot e) = 5)) :
    (1 : ℚ) / 210 ≤ curvature rot e.fst ∧
    (∀ e' : G.Dart, e'.fst = e.fst → e' ≠ e →
      ((faceSize rot e' = 5 ∧ faceSize rot (rot e') = 6) ∨
       (faceSize rot e' = 6 ∧ faceSize rot (rot e') = 5)) →
      (1 : ℚ) / 30 ≤ curvature rot e.fst) ∧
    (∀ e1 e2 : G.Dart, e1.fst = e.fst → e2.fst = e.fst → e1 ≠ e → e2 ≠ e → e1 ≠ e2 →
      ((faceSize rot e1 = 5 ∧ faceSize rot (rot e1) = 6) ∨
       (faceSize rot e1 = 6 ∧ faceSize rot (rot e1) = 5)) →
      ((faceSize rot e2 = 5 ∧ faceSize rot (rot e2) = 6) ∨
       (faceSize rot e2 = 6 ∧ faceSize rot (rot e2) = 5)) → False) := by
  have hge := hdeg3 e.fst
  have hle := deg_le_five rot hface hpos e.fst
  have hcurv := hpos e.fst
  have hcases : Nat.card (G.neighborSet e.fst) = 3 ∨
      Nat.card (G.neighborSet e.fst) = 4 ∨ Nat.card (G.neighborSet e.fst) = 5 := by omega
  rcases hcases with h3 | h4 | h5
  · have hrot3 : rot^[3] e = e := by have := rot_iterate_deg rot hrot e; rw [h3] at this; exact this
    rw [curvature_deg3 rot hrot e h3] at hcurv
    set c := faceSize rot (rot (rot e))
    have hc7 : c ≤ 7 := by
      by_contra h
      have h8 : (c : ℚ)⁻¹ ≤ (8 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (show 8 ≤ c by omega))
      rcases h56 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> (rw [ha, hb] at hcurv; push_cast at hcurv; linarith)
    have hbase : (1 : ℚ) / 210 ≤ curvature rot e.fst := by
      have hinv : (7 : ℚ)⁻¹ ≤ (c : ℚ)⁻¹ := inv_anti₀ (by exact_mod_cast faceSize_pos rot _) (by exact_mod_cast hc7)
      rw [curvature_deg3 rot hrot e h3]
      rcases h56 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> (rw [ha, hb]; push_cast; linarith)
    refine ⟨hbase, ?_, ?_⟩
    · intro e' hfst' hne' h56'
      obtain ⟨i, hi, heq⟩ := exists_rot_iterate_of_fst_eq rot hrot hfst'
      rw [h3] at hi
      have hc6 : c ≤ 6 := by
        interval_cases i
        · simp only [Function.iterate_zero, id_eq] at heq; exact (hne' heq.symm).elim
        · simp only [Function.iterate_one] at heq; rw [← heq] at h56'
          rcases h56 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h56' with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ <;> omega
        · change rot (rot e) = e' at heq; rw [← heq] at h56'
          have hr : rot (rot (rot e)) = e := hrot3
          rw [hr] at h56'
          rcases h56 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h56' with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ <;> omega
      have hinv : (6 : ℚ)⁻¹ ≤ (c : ℚ)⁻¹ := inv_anti₀ (by exact_mod_cast faceSize_pos rot _) (by exact_mod_cast hc6)
      rw [curvature_deg3 rot hrot e h3]
      rcases h56 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> (rw [ha, hb]; push_cast; linarith)
    · intro e1 e2 hf1 hf2 hn1 hn2 h12 h56_1 h56_2
      obtain ⟨i1, hi1, heq1⟩ := exists_rot_iterate_of_fst_eq rot hrot hf1
      obtain ⟨i2, hi2, heq2⟩ := exists_rot_iterate_of_fst_eq rot hrot hf2
      rw [h3] at hi1 hi2
      have hr : rot (rot (rot e)) = e := hrot3
      interval_cases i1 <;> interval_cases i2
      · simp only [Function.iterate_zero, id_eq] at heq1; exact hn1 heq1.symm
      · simp only [Function.iterate_zero, id_eq] at heq1; exact hn1 heq1.symm
      · simp only [Function.iterate_zero, id_eq] at heq1; exact hn1 heq1.symm
      · simp only [Function.iterate_zero, id_eq] at heq2; exact hn2 heq2.symm
      · simp only [Function.iterate_one] at heq1 heq2; exact h12 (heq1.symm.trans heq2)
      · simp only [Function.iterate_one] at heq1; change rot (rot e) = e2 at heq2
        rw [← heq1] at h56_1; rw [← heq2, hr] at h56_2
        rcases h56 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h56_1 with ⟨_, _⟩ | ⟨_, _⟩ <;>
          rcases h56_2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · simp only [Function.iterate_zero, id_eq] at heq2; exact hn2 heq2.symm
      · change rot (rot e) = e1 at heq1; simp only [Function.iterate_one] at heq2
        rw [← heq1, hr] at h56_1; rw [← heq2] at h56_2
        rcases h56 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h56_1 with ⟨_, _⟩ | ⟨_, _⟩ <;>
          rcases h56_2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · exact h12 (heq1.symm.trans heq2)
  · have hrot4 : rot^[4] e = e := by have := rot_iterate_deg rot hrot e; rw [h4] at this; exact this
    rw [curvature_deg4 rot hrot e h4] at hcurv
    have hc3 : faceSize rot (rot (rot e)) = 3 ∧ faceSize rot (rot (rot (rot e))) = 3 := by
      have ha3 := hface (rot (rot e)); have hb3 := hface (rot (rot (rot e)))
      have ha' : (faceSize rot (rot (rot e)) : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast ha3)
      have hb' : (faceSize rot (rot (rot (rot e))) : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hb3)
      constructor
      · by_contra h
        have h4' : (faceSize rot (rot (rot e)) : ℚ)⁻¹ ≤ (4 : ℚ)⁻¹ :=
          inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ faceSize rot (rot (rot e)) by omega))
        rcases h56 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> (rw [ha, hb] at hcurv; push_cast at hcurv; linarith)
      · by_contra h
        have h4' : (faceSize rot (rot (rot (rot e))) : ℚ)⁻¹ ≤ (4 : ℚ)⁻¹ :=
          inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ faceSize rot (rot (rot (rot e))) by omega))
        rcases h56 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> (rw [ha, hb] at hcurv; push_cast at hcurv; linarith)
    have hcurv_eq : curvature rot e.fst = 1 / 30 := by
      rw [curvature_deg4 rot hrot e h4, hc3.1, hc3.2]
      rcases h56 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> (rw [ha, hb]; push_cast; ring)
    refine ⟨by linarith, fun _ _ _ _ => by linarith, ?_⟩
    -- At (3, 3, 5, 6), e is the UNIQUE {5, 6} dart!
    intro e1 _ hf1 _ hn1 _ _ h56_1 _
    obtain ⟨i1, hi1, heq1⟩ := exists_rot_iterate_of_fst_eq rot hrot hf1
    rw [h4] at hi1
    interval_cases i1
    · simp only [Function.iterate_zero, id_eq] at heq1; exact hn1 heq1.symm
    · simp only [Function.iterate_one] at heq1; rw [← heq1, hc3.1] at h56_1; omega
    · change rot (rot e) = e1 at heq1; rw [← heq1, hc3.1] at h56_1; omega
    · change rot (rot (rot e)) = e1 at heq1; rw [← heq1, hc3.2] at h56_1; omega
  · exfalso
    rw [curvature_deg5 rot hrot e h5] at hcurv
    have hle3 : ∀ d : G.Dart, (faceSize rot d : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := fun d =>
      inv_anti₀ (by norm_num) (by exact_mod_cast hface d)
    have := hle3 (rot (rot e)); have := hle3 (rot (rot (rot e)))
    have := hle3 (rot (rot (rot (rot e))))
    rcases h56 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> (rw [ha, hb] at hcurv; push_cast at hcurv; linarith)

/-- Helper: darts on the same face of size `≥ 12` with the same `.fst` are equal. -/
lemma dart_eq_of_same_large_face_fst (rot : Equiv.Perm G.Dart)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    {d₁ d₂ : G.Dart} (hsame : faceOf rot d₁ = faceOf rot d₂)
    (h12 : 12 ≤ faceSize rot d₁) (hfst : d₁.fst = d₂.fst) : d₁ = d₂ := by
  by_contra hne
  have h12' : 12 ≤ faceSize rot d₂ := by rw [← faceSize_congr rot hsame]; exact h12
  exact no_two_large_faces rot hdeg3 hface hpos hne hfst h12 h12'

/-- Predicate for Ghidelli's triangle-class edges `T` along a `≥ 42`-gon `F₀`. -/
def IsBigT (rot : Equiv.Perm G.Dart) (d₀ x : G.Dart) : Prop :=
  faceOf rot x = faceOf rot d₀ ∧
  faceSize rot x.symm = 3 ∧
  (bigClass rot x = 1 ∨ bigClass rot x = 5 ∨ bigClass rot x = 6) ∧
  (bigClass rot (faceSuccessor rot x) = 1 ∨
   bigClass rot (faceSuccessor rot x) = 5 ∨
   bigClass rot (faceSuccessor rot x) = 6)

/-- For `x` with `IsBigT rot d₀ x`, the two non-triangle faces flanking `τ_x` at its apex `w = (rot x).snd`:
- `faceOf rot (rot (f^[2] x.symm))` (to the `x.snd` side of `τ_x`) has size `3` (if `A₁`), `5` (if `A₅`), `6` (if `A₆`),
  and borders `F₀` at `f x` when `A₅/A₆`!
- `faceOf rot (rot x).symm` (to the `x.fst` side of `τ_x`) has size `3` (if `A₁`), `5` (if `A₅`), `6` (if `A₆`),
  and borders `F₀` at `f.symm x` when `A₅/A₆`! -/
lemma bigT_flank_right (rot : Equiv.Perm G.Dart)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    {d₀ x : G.Dart} (h42 : 42 ≤ faceSize rot d₀) (hT : IsBigT rot d₀ x) :
    let f := faceSuccessor rot
    let d1 := f^[2] x.symm
    d1.fst = (rot x).snd ∧
    (bigClass rot (f x) = 1 →
      faceSize rot (rot d1) = 3 ∧ d1.symm = rot (rot (f x)) ∧ faceSize rot (rot (f x)) = 3) ∧
    (bigClass rot (f x) = 5 →
      faceSize rot (rot d1) = 5 ∧ d1.symm = rot (f x) ∧ faceOf rot (rot d1) = faceOf rot (f x).symm) ∧
    (bigClass rot (f x) = 6 →
      faceSize rot (rot d1) = 6 ∧ d1.symm = rot (f x) ∧ faceOf rot (rot d1) = faceOf rot (f x).symm) := by
  set f := faceSuccessor rot
  set d1 := f^[2] x.symm
  have hfx_sz : faceSize rot (f x) = faceSize rot d₀ :=
    (faceSize_faceSuccessor rot x).trans (faceSize_congr rot hT.1)
  have hfx_42 : 42 ≤ faceSize rot (f x) := by omega
  have hd1_fst : d1.fst = (rot x).snd := faceSuccessor_fst rot hrot (rot x)
  have hf3 : f d1 = x.symm := by
    change f^[3] x.symm = x.symm; rw [← hT.2.1]; exact faceSuccessor_iterate_faceSize rot x.symm
  -- rot d1.symm = x.symm, and rot x.symm = f x!
  have hrot_d1s : rot d1.symm = x.symm := hf3
  have hrot_xs : rot x.symm = f x := rfl
  have hspec := bigClass_spec rot hdeg3 hrot hface hpos (f x) hfx_42
  refine ⟨hd1_fst, ?_, ?_, ?_⟩
  · intro hc1
    rcases hspec with ⟨_, h4, h41, h42', h43, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4', _⟩ | ⟨h5, _⟩ | ⟨h6, _⟩
    · have hrot4 : rot^[4] (f x) = f x := by have := rot_iterate_deg rot hrot (f x); rw [h4] at this; exact this
      have hd1s_eq : d1.symm = rot (rot (f x)) := by
        apply rot.injective; apply rot.injective
        rw [hrot_d1s, hrot_xs]; exact hrot4.symm
      have hsz : faceSize rot (rot d1) = 3 := by
        rw [faceSize_rot_eq_symm, hd1s_eq]; exact h42'
      exact ⟨hsz, hd1s_eq, h41⟩
    all_goals omega
  · intro hc5
    rcases hspec with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨_, h3, h35, _⟩ | ⟨h6, _⟩
    · omega
    · omega
    · omega
    · omega
    · have hrot3 : rot^[3] (f x) = f x := by have := rot_iterate_deg rot hrot (f x); rw [h3] at this; exact this
      have hd1s_eq : d1.symm = rot (f x) := by
        apply rot.injective; apply rot.injective
        rw [hrot_d1s, hrot_xs]; exact hrot3.symm
      have hxs_eq : x.symm = rot (rot (f x)) := by rw [← hrot_d1s, hd1s_eq]
      have hsz_rr : faceSize rot (rot (rot (f x))) = 3 := by rw [← hxs_eq]; exact hT.2.1
      have hsz_r : faceSize rot (rot (f x)) = 5 := by rcases h35 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      have hf_eq : faceOf rot (rot d1) = faceOf rot (f x).symm := by
        rw [faceOf_rot_eq_symm, hd1s_eq, faceOf_rot_eq_symm]
      exact ⟨by rw [faceSize_rot_eq_symm, hd1s_eq]; exact hsz_r, hd1s_eq, hf_eq⟩
    · omega
  · intro hc6
    rcases hspec with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ | ⟨_, h3, h36, _⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · have hrot3 : rot^[3] (f x) = f x := by have := rot_iterate_deg rot hrot (f x); rw [h3] at this; exact this
      have hd1s_eq : d1.symm = rot (f x) := by
        apply rot.injective; apply rot.injective
        rw [hrot_d1s, hrot_xs]; exact hrot3.symm
      have hxs_eq : x.symm = rot (rot (f x)) := by rw [← hrot_d1s, hd1s_eq]
      have hsz_rr : faceSize rot (rot (rot (f x))) = 3 := by rw [← hxs_eq]; exact hT.2.1
      have hsz_r : faceSize rot (rot (f x)) = 6 := by rcases h36 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      have hf_eq : faceOf rot (rot d1) = faceOf rot (f x).symm := by
        rw [faceOf_rot_eq_symm, hd1s_eq, faceOf_rot_eq_symm]
      exact ⟨by rw [faceSize_rot_eq_symm, hd1s_eq]; exact hsz_r, hd1s_eq, hf_eq⟩

lemma bigT_flank_left (rot : Equiv.Perm G.Dart)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    {d₀ x : G.Dart} (h42 : 42 ≤ faceSize rot d₀) (hT : IsBigT rot d₀ x) :
    let f := faceSuccessor rot
    (bigClass rot x = 1 →
      faceSize rot (rot x).symm = 3 ∧ rot (rot x) = rot (rot x) ∧
      faceSize rot (rot (rot (rot x))) = 3) ∧
    (bigClass rot x = 5 →
      faceSize rot (rot x).symm = 5 ∧ faceOf rot (rot x).symm = faceOf rot (f.symm x).symm) ∧
    (bigClass rot x = 6 →
      faceSize rot (rot x).symm = 6 ∧ faceOf rot (rot x).symm = faceOf rot (f.symm x).symm) := by
  set f := faceSuccessor rot
  have hx_sz : faceSize rot x = faceSize rot d₀ := faceSize_congr rot hT.1
  have hx_42 : 42 ≤ faceSize rot x := by omega
  have hrx_3 : faceSize rot (rot x) = 3 := (faceSize_rot_eq_symm rot x).trans hT.2.1
  have hspec := bigClass_spec rot hdeg3 hrot hface hpos x hx_42
  have hprev : (f.symm x).symm = rot⁻¹ x := by
    apply rot.injective; rw [perm_apply_inv']; exact perm_apply_inv f x
  refine ⟨?_, ?_, ?_⟩
  · intro hc1
    rcases hspec with ⟨_, h4, _, h42', h43, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4', _⟩ | ⟨h5, _⟩ | ⟨h6, _⟩
    · exact ⟨(faceSize_rot_eq_symm rot (rot x)).symm.trans h42', rfl, h43⟩
    all_goals omega
  · intro hc5
    rcases hspec with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨_, h3, h35, _⟩ | ⟨h6, _⟩
    · omega
    · omega
    · omega
    · omega
    · have hrot3 : rot^[3] x = x := by have := rot_iterate_deg rot hrot x; rw [h3] at this; exact this
      have hrr : rot (rot x) = (f.symm x).symm := by
        rw [hprev]; apply rot.injective; rw [perm_apply_inv']; exact hrot3
      have hsz5 : faceSize rot (rot (rot x)) = 5 := by rcases h35 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      exact ⟨(faceSize_rot_eq_symm rot (rot x)).symm.trans hsz5,
        (faceOf_rot_eq_symm rot (rot x)).symm.trans (congrArg (faceOf rot) hrr)⟩
    · omega
  · intro hc6
    rcases hspec with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ | ⟨_, h3, h36, _⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · have hrot3 : rot^[3] x = x := by have := rot_iterate_deg rot hrot x; rw [h3] at this; exact this
      have hrr : rot (rot x) = (f.symm x).symm := by
        rw [hprev]; apply rot.injective; rw [perm_apply_inv']; exact hrot3
      have hsz6 : faceSize rot (rot (rot x)) = 6 := by rcases h36 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      exact ⟨(faceSize_rot_eq_symm rot (rot x)).symm.trans hsz6,
        (faceOf_rot_eq_symm rot (rot x)).symm.trans (congrArg (faceOf rot) hrr)⟩

/-- Apex vertex of a `T`-triangle does not lie on `F₀`. -/
lemma bigT_apex_not_onF0 (rot : Equiv.Perm G.Dart)
    (hconn : G.Connected)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hnoprism : ∀ k ≥ 3, ¬ Nonempty (G ≃g (SimpleGraph.cycleGraph k).boxProd (⊤ : SimpleGraph (Fin 2))))
    (hnoanti : ∀ k ≥ 3, ¬ Nonempty (G ≃g antiprismGraph k))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (heuler : n + Nat.card (Face rot) = Nat.card G.edgeSet + 2)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    {d₀ x d : G.Dart} (h42 : 42 ≤ faceSize rot d₀) (hT : IsBigT rot d₀ x)
    (hd : faceOf rot d = faceOf rot d₀) (hfst : d.fst = (rot x).snd) : False := by
  have hx_sz : faceSize rot x = faceSize rot d₀ := faceSize_congr rot hT.1
  have hd_sz : faceSize rot d = faceSize rot d₀ := faceSize_congr rot hd
  have hbc := lemma_big_close rot hconn hdeg3 hnoprism hnoanti hrot heuler hface hpos
    (by omega : 20 ≤ faceSize rot x) (by omega : 20 ≤ faceSize rot d)
    (rot_fst rot hrot x) hfst.symm
  rcases hbc.2 with hL | hR
  · have := faceSize_congr rot hL
    rw [faceSize_rot_eq_symm, hT.2.1] at this; omega
  · -- x.symm and rot x are distinct darts on the triangle τ = faceOf x.symm, both with .symm on F₀!
    have hsame : faceOf rot x.symm = faceOf rot (rot x) := (faceOf_rot_eq_symm rot x).symm
    have h1 : 20 ≤ faceSize rot x.symm.symm := by rw [SimpleGraph.Dart.symm_symm]; omega
    have h2 : 20 ≤ faceSize rot (rot x).symm := by rw [faceSize_congr rot hR]; omega
    have heq := lemma_two_edges rot hconn hdeg3 hnoprism hnoanti hrot heuler hface hpos
      hsame (by rw [hT.2.1]; omega) h1 h2
    -- x.symm = rot x = f x.symm => minimalPeriod f x.symm = 1, contradicting faceSize x.symm = 3!
    have hper1 : Function.minimalPeriod (faceSuccessor rot) x.symm = 1 :=
      Function.minimalPeriod_eq_one_iff_isFixedPt.mpr heq.symm
    rw [← faceSize_eq_minimalPeriod, hT.2.1] at hper1
    omega

/-- Ghidelli Lemma 13.2 (`big:c1`): the apex map `x ↦ (rot x).snd` is injective on `IsBigT rot d₀`. -/
lemma big_c1_inj (rot : Equiv.Perm G.Dart)
    (hconn : G.Connected)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hnoprism : ∀ k ≥ 3, ¬ Nonempty (G ≃g (SimpleGraph.cycleGraph k).boxProd (⊤ : SimpleGraph (Fin 2))))
    (hnoanti : ∀ k ≥ 3, ¬ Nonempty (G ≃g antiprismGraph k))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (heuler : n + Nat.card (Face rot) = Nat.card G.edgeSet + 2)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    {d₀ x₁ x₂ : G.Dart} (h42 : 42 ≤ faceSize rot d₀)
    (hT1 : IsBigT rot d₀ x₁) (hT2 : IsBigT rot d₀ x₂)
    (hap : (rot x₁).snd = (rot x₂).snd) : x₁ = x₂ := by
  by_contra hne
  set f := faceSuccessor rot
  set d1 := f^[2] x₁.symm
  set d2 := f^[2] x₂.symm
  have hd1_fst : d1.fst = (rot x₁).snd := faceSuccessor_fst rot hrot (rot x₁)
  have hd2_fst : d2.fst = (rot x₂).snd := faceSuccessor_fst rot hrot (rot x₂)
  have hfst : d2.fst = d1.fst := hd2_fst.trans (hap.symm.trans hd1_fst.symm)
  -- The two triangles τ₁ = faceOf d1 and τ₂ = faceOf d2 are distinct by lemma_two_edges!
  have htau_ne : faceOf rot d1 ≠ faceOf rot d2 := by
    intro hsame
    have hsame' : faceOf rot x₁.symm = faceOf rot x₂.symm := by
      have h1 := faceOf_faceSuccessor_iterate rot x₁.symm 2
      have h2 := faceOf_faceSuccessor_iterate rot x₂.symm 2
      exact h1.symm.trans (hsame.trans h2)
    have h1' : 20 ≤ faceSize rot x₁.symm.symm := by
      rw [SimpleGraph.Dart.symm_symm, faceSize_congr rot hT1.1]; omega
    have h2' : 20 ≤ faceSize rot x₂.symm.symm := by
      rw [SimpleGraph.Dart.symm_symm, faceSize_congr rot hT2.1]; omega
    have heq := lemma_two_edges rot hconn hdeg3 hnoprism hnoanti hrot heuler hface hpos
      hsame' (by rw [hT1.2.1]; omega) h1' h2'
    exact hne (by simpa using congrArg SimpleGraph.Dart.symm heq)
  -- Helper: rot d_a ≠ d_b for any two distinct T-triangles!
  have hno_adj : ∀ a b : G.Dart, IsBigT rot d₀ a → IsBigT rot d₀ b → a ≠ b →
      rot (f^[2] a.symm) ≠ f^[2] b.symm := by
    intro a b hTa hTb hab hrot_eq
    set da := f^[2] a.symm
    set db := f^[2] b.symm
    -- faceOf da.symm = faceOf (rot da) = faceOf db = faceOf b.symm (size 3)
    -- AND rot (f^[2] b.symm) ... wait: f (rot b) = db => (rot b).symm = rot⁻¹ db = da!
    -- So (rot b).symm = da => da.symm = rot b!!
    -- That means a.snd = da.snd = (rot b).fst = b.fst!
    -- Wait: da.symm = rot b AND da.symm has faceOf = faceOf (rot da) = faceOf db = τ_b!
    -- Look at bigT_flank_right on a:
    --   - if bigClass (f a) = 5 or 6, faceSize (rot da) = 5 or 6 ≠ 3 = faceSize db! Contradiction!
    --   - if bigClass (f a) = 1, da.symm = rot (rot (f a)), AND rot b = da.symm!
    --     So (f a).fst = a.snd = da.symm.fst = (rot b).fst = b.fst => f a = b (by dart_eq_of_same_large_face_fst)!
    --     Then rot (rot b) = rot (rot (f a)) = da.symm = rot b => rot b = b, contradicting deg ≥ 3!!
    have hfl := bigT_flank_right rot hdeg3 hrot hface hpos h42 hTa
    have hdb_sz : faceSize rot db = 3 := (faceSize_faceSuccessor_iterate rot b.symm 2).trans hTb.2.1
    have hrda_sz : faceSize rot (rot da) = 3 := hrot_eq ▸ hdb_sz
    rcases hTa.2.2.2 with h1 | h5 | h6
    · have hfl1 := hfl.2.1 h1
      have hrb_eq : (rot b).symm = da := by
        apply rot.injective
        change f (rot b) = rot da
        exact hrot_eq.symm
      have hda_symm : da.symm = rot b := by simpa using congrArg SimpleGraph.Dart.symm hrb_eq.symm
      have hfst_ab : (f a).fst = b.fst := by
        have h1' : da.symm.fst = (f a).fst := by rw [hfl1.2.1, rot_fst rot hrot, rot_fst rot hrot]
        rw [← h1', hda_symm, rot_fst rot hrot]
      have hfa_b : f a = b := dart_eq_of_same_large_face_fst rot hdeg3 hface hpos
        ((faceOf_faceSuccessor rot a).trans (hTa.1.trans hTb.1.symm))
        (by rw [faceSize_faceSuccessor, faceSize_congr rot hTa.1]; omega) hfst_ab
      have hfix : rot b = b := by
        apply rot.injective
        rw [← hfa_b, ← hfl1.2.1, hda_symm, hfa_b]
      have hper1 : Function.minimalPeriod rot b = 1 :=
        Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
      rw [rot_minimalPeriod_eq_deg rot hrot] at hper1
      have := hdeg3 b.fst; omega
    · have h5sz := (hfl.2.2.1 h5).1; change faceSize rot (rot da) = 5 at h5sz; omega
    · have h6sz := (hfl.2.2.2 h6).1; change faceSize rot (rot da) = 6 at h6sz; omega
  -- Helper: rot (rot da) ≠ db for any two distinct T-triangles!
  have hno_dist2 : ∀ a b : G.Dart, IsBigT rot d₀ a → IsBigT rot d₀ b → a ≠ b →
      rot (rot (f^[2] a.symm)) ≠ f^[2] b.symm := by
    intro a b hTa hTb hab hrot2
    set da := f^[2] a.symm
    set db := f^[2] b.symm
    -- κ := faceOf (rot da) lies between da (τ_a) and db (τ_b) at w!
    -- Since f (rot b) = db, rot (rot b).symm = db = rot (rot da), so (rot b).symm = rot da!
    have hrb_symm : (rot b).symm = rot da := by
      apply rot.injective; exact hrot2.symm
    have hflR := bigT_flank_right rot hdeg3 hrot hface hpos h42 hTa
    have hflL := bigT_flank_left rot hdeg3 hrot hface hpos h42 hTb
    -- faceOf (rot da) = faceOf (rot b).symm, so sizes match!
    have hsz_eq : faceSize rot (rot da) = faceSize rot (rot b).symm := congrArg (faceSize rot) hrb_symm.symm
    rcases hTa.2.2.2 with ha1 | ha5 | ha6
    · -- |κ| = 3: f (rot da) = f (rot b).symm = rot (rot b) connects b.fst ∈ F₀ to (f a).fst ∈ F₀!
      -- Check: da.symm = rot (rot (f a)), f da.symm = rot da = (rot b).symm, and |κ| = 3 =>
      -- f (rot da) has .fst = (rot b).symm.snd = b.fst, and .snd = da.symm.fst = (f a).fst!
      -- AND (f (rot da)).symm = rot⁻¹ da.symm = rot (f a) (size 3)!
      have hfl1 := hflR.2.1 ha1
      have hfa_sz : faceSize rot (f a) = faceSize rot d₀ :=
        (faceSize_faceSuccessor rot a).trans (faceSize_congr rot hTa.1)
      have hb_sz : faceSize rot b = faceSize rot d₀ := faceSize_congr rot hTb.1
      set edge := f (rot da)
      have hedge_sz : faceSize rot edge = 3 := (faceSize_faceSuccessor rot (rot da)).trans hfl1.1
      have hedge_fst : edge.fst = b.fst := by
        change (f (rot da)).fst = b.fst
        rw [← hrb_symm, faceSuccessor_fst rot hrot]; exact rot_fst rot hrot b
      have hf3_k : f edge = da.symm := by
        -- da.symm is on κ (faceOf da.symm = faceOf (rot da)), and f da.symm = rot da, so f^[3] da.symm = da.symm!
        have hsz_das : faceSize rot da.symm = 3 := (faceSize_rot_eq_symm rot da).symm.trans hfl1.1
        change f^[3] da.symm = da.symm
        rw [← hsz_das]; exact faceSuccessor_iterate_faceSize rot da.symm
      have hedge_snd : edge.snd = (f a).fst := by
        have h1' : edge.snd = (f edge).fst := (faceSuccessor_fst rot hrot edge).symm
        rw [h1', hf3_k, hfl1.2.1, rot_fst rot hrot, rot_fst rot hrot]
      have hbc := lemma_big_close rot hconn hdeg3 hnoprism hnoanti hrot heuler hface hpos
        (by omega : 20 ≤ faceSize rot b) (by omega : 20 ≤ faceSize rot (f a)) hedge_fst hedge_snd
      rcases hbc.2 with hL | hR
      · have := faceSize_congr rot hL; omega
      · -- faceSize rot edge.symm = faceSize rot b ≥ 42, BUT rot edge.symm = f edge = da.symm = rot (rot (f a)) => edge.symm = rot (f a) (size 3)!
        have hedge_symm : edge.symm = rot (f a) := by
          apply rot.injective; change f edge = rot (rot (f a)); rw [hf3_k, hfl1.2.1]
        have hsz_s := faceSize_congr rot hR
        rw [hedge_symm, hfl1.2.2] at hsz_s; omega
    · -- |κ| = 5: κ borders F₀ at BOTH (f a).symm and (f.symm b).symm!
      have hfl5 := hflR.2.2.1 ha5
      have h5sz : faceSize rot (rot da) = 5 := hfl5.1
      have hb5 : bigClass rot b = 5 := by
        rcases hTb.2.2.1 with h1 | h5 | h6
        · have h1sz : faceSize rot (rot b).symm = 3 := (hflL.1 h1).1; omega
        · exact h5
        · have h6sz : faceSize rot (rot b).symm = 6 := (hflL.2.2 h6).1; omega
      have hflL5 := hflL.2.1 hb5
      have hsame_k : faceOf rot (f a).symm = faceOf rot (f.symm b).symm :=
        hfl5.2.2.symm.trans ((congrArg (faceOf rot) hrb_symm.symm).trans hflL5.2)
      have hsz_fa : faceSize rot (f a).symm = 5 := (faceSize_congr rot hfl5.2.2).symm.trans hfl5.1
      have hfa_20 : 20 ≤ faceSize rot (f a).symm.symm := by
        rw [SimpleGraph.Dart.symm_symm, faceSize_faceSuccessor, faceSize_congr rot hTa.1]; omega
      have hfb_20 : 20 ≤ faceSize rot (f.symm b).symm.symm := by
        rw [SimpleGraph.Dart.symm_symm]
        have := faceSize_faceSuccessor rot (f.symm b)
        rw [perm_apply_inv] at this; rw [← this, faceSize_congr rot hTb.1]; omega
      have heq_dart := lemma_two_edges rot hconn hdeg3 hnoprism hnoanti hrot heuler hface hpos
        hsame_k (by omega) hfa_20 hfb_20
      -- (f a).symm = (f.symm b).symm => f a = f.symm b => f^[2] a = b!
      -- Wait: on κ (size 5), (f a).symm goes to (f a).fst; f (f a).symm = rot (f a) = da.symm;
      -- f^[2] (f a).symm = rot da = (rot b).symm; f^[3] (f a).symm = rot (rot b) = (f.symm b).symm!
      -- So f^[3] (f a).symm = (f.symm b).symm = (f a).symm => faceSize (f a).symm ∣ 3, contradicting size 5!
      have hf3_k : f^[3] (f a).symm = (f.symm b).symm := by
        have hstep1 : f (f a).symm = da.symm := by
          change rot (f a) = da.symm; exact hfl5.2.1.symm
        have hstep2 : f da.symm = (rot b).symm := by
          change rot da = (rot b).symm; exact hrb_symm.symm
        have hstep3 : f (rot b).symm = (f.symm b).symm := by
          change rot (rot b) = (f.symm b).symm
          have hspecb := bigClass_spec rot hdeg3 hrot hface hpos b (by rw [faceSize_congr rot hTb.1]; omega)
          have hdegb : Nat.card (G.neighborSet b.fst) = 3 := by
            rcases hspecb with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨_, h3, _⟩ | ⟨h6, _⟩ <;> omega
          have hrot3b : rot^[3] b = b := by have := rot_iterate_deg rot hrot b; rw [hdegb] at this; exact this
          apply rot.injective; change rot^[3] b = f (f.symm b); rw [hrot3b, perm_apply_inv]
        change f (f (f (f a).symm)) = (f.symm b).symm
        rw [hstep1, hstep2, hstep3]
      rw [← heq_dart] at hf3_k
      have hdvd : Function.minimalPeriod f (f a).symm ∣ 3 :=
        Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hf3_k
      have hle3 : Function.minimalPeriod f (f a).symm ≤ 3 := Nat.le_of_dvd (by decide) hdvd
      rw [← faceSize_eq_minimalPeriod, hsz_fa] at hle3; omega
    · -- |κ| = 6: identical 3-step contradiction!
      have hfl6 := hflR.2.2.2 ha6
      have h6sz : faceSize rot (rot da) = 6 := hfl6.1
      have hb6 : bigClass rot b = 6 := by
        rcases hTb.2.2.1 with h1 | h5 | h6
        · have h1sz : faceSize rot (rot b).symm = 3 := (hflL.1 h1).1; omega
        · have h5sz : faceSize rot (rot b).symm = 5 := (hflL.2.1 h5).1; omega
        · exact h6
      have hflL6 := hflL.2.2 hb6
      have hsame_k : faceOf rot (f a).symm = faceOf rot (f.symm b).symm :=
        hfl6.2.2.symm.trans ((congrArg (faceOf rot) hrb_symm.symm).trans hflL6.2)
      have hsz_fa : faceSize rot (f a).symm = 6 := (faceSize_congr rot hfl6.2.2).symm.trans hfl6.1
      have hfa_20 : 20 ≤ faceSize rot (f a).symm.symm := by
        rw [SimpleGraph.Dart.symm_symm, faceSize_faceSuccessor, faceSize_congr rot hTa.1]; omega
      have hfb_20 : 20 ≤ faceSize rot (f.symm b).symm.symm := by
        rw [SimpleGraph.Dart.symm_symm]
        have := faceSize_faceSuccessor rot (f.symm b)
        rw [perm_apply_inv] at this; rw [← this, faceSize_congr rot hTb.1]; omega
      have heq_dart := lemma_two_edges rot hconn hdeg3 hnoprism hnoanti hrot heuler hface hpos
        hsame_k (by omega) hfa_20 hfb_20
      have hf3_k : f^[3] (f a).symm = (f.symm b).symm := by
        have hstep1 : f (f a).symm = da.symm := by
          change rot (f a) = da.symm; exact hfl6.2.1.symm
        have hstep2 : f da.symm = (rot b).symm := by
          change rot da = (rot b).symm; exact hrb_symm.symm
        have hstep3 : f (rot b).symm = (f.symm b).symm := by
          change rot (rot b) = (f.symm b).symm
          have hspecb := bigClass_spec rot hdeg3 hrot hface hpos b (by rw [faceSize_congr rot hTb.1]; omega)
          have hdegb : Nat.card (G.neighborSet b.fst) = 3 := by
            rcases hspecb with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ | ⟨_, h3, _⟩ <;> omega
          have hrot3b : rot^[3] b = b := by have := rot_iterate_deg rot hrot b; rw [hdegb] at this; exact this
          apply rot.injective; change rot^[3] b = f (f.symm b); rw [hrot3b, perm_apply_inv]
        change f (f (f (f a).symm)) = (f.symm b).symm
        rw [hstep1, hstep2, hstep3]
      rw [← heq_dart] at hf3_k
      have hdvd : Function.minimalPeriod f (f a).symm ∣ 3 :=
        Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hf3_k
      have hle3 : Function.minimalPeriod f (f a).symm ≤ 3 := Nat.le_of_dvd (by decide) hdvd
      rw [← faceSize_eq_minimalPeriod, hsz_fa] at hle3; omega
  -- Now finish: d2 = rot^[i] d1 with 0 < i < deg(w) ≤ 5, so i ∈ {1, 2, deg-2, deg-1}!
  have hdeg_le5 := deg_le_five rot hface hpos d1.fst
  have hdeg_ge3 := hdeg3 d1.fst
  obtain ⟨i, hi, heq⟩ := exists_rot_iterate_of_fst_eq rot hrot hfst
  have hper : rot^[Nat.card (G.neighborSet d1.fst)] d1 = d1 := rot_iterate_deg rot hrot d1
  have hdeg_cases : Nat.card (G.neighborSet d1.fst) = 3 ∨
      Nat.card (G.neighborSet d1.fst) = 4 ∨ Nat.card (G.neighborSet d1.fst) = 5 := by omega
  rcases hdeg_cases with h3 | h4 | h5
  · rw [h3] at hi hper
    interval_cases i
    · simp only [Function.iterate_zero, id_eq] at heq; exact htau_ne (congrArg (faceOf rot) heq)
    · exact hno_adj x₁ x₂ hT1 hT2 hne heq
    · have : rot d2 = d1 := by rw [← heq]; exact hper
      exact hno_adj x₂ x₁ hT2 hT1 (Ne.symm hne) this
  · rw [h4] at hi hper
    interval_cases i
    · simp only [Function.iterate_zero, id_eq] at heq; exact htau_ne (congrArg (faceOf rot) heq)
    · exact hno_adj x₁ x₂ hT1 hT2 hne heq
    · exact hno_dist2 x₁ x₂ hT1 hT2 hne heq
    · have : rot d2 = d1 := by rw [← heq]; exact hper
      exact hno_adj x₂ x₁ hT2 hT1 (Ne.symm hne) this
  · rw [h5] at hi hper
    interval_cases i
    · simp only [Function.iterate_zero, id_eq] at heq; exact htau_ne (congrArg (faceOf rot) heq)
    · exact hno_adj x₁ x₂ hT1 hT2 hne heq
    · exact hno_dist2 x₁ x₂ hT1 hT2 hne heq
    · have : rot (rot d2) = d1 := by rw [← heq]; exact hper
      exact hno_dist2 x₂ x₁ hT2 hT1 (Ne.symm hne) this
    · have : rot d2 = d1 := by rw [← heq]; exact hper
      exact hno_adj x₂ x₁ hT2 hT1 (Ne.symm hne) this

/-- Ghidelli Lemma 13.3 (`big:c2`): for `x₁, x₂` on `F₀` in class `A₂`, their outer neighbors
`(rot x).snd` are outside `F₀` and pairwise distinct. -/
lemma big_c2_props (rot : Equiv.Perm G.Dart)
    (hconn : G.Connected)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hnoprism : ∀ k ≥ 3, ¬ Nonempty (G ≃g (SimpleGraph.cycleGraph k).boxProd (⊤ : SimpleGraph (Fin 2))))
    (hnoanti : ∀ k ≥ 3, ¬ Nonempty (G ≃g antiprismGraph k))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (heuler : n + Nat.card (Face rot) = Nat.card G.edgeSet + 2)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    {d₀ : G.Dart} (h42 : 42 ≤ faceSize rot d₀) :
    (∀ x d : G.Dart, faceOf rot x = faceOf rot d₀ → bigClass rot x = 2 →
      faceOf rot d = faceOf rot d₀ → d.fst ≠ (rot x).snd) ∧
    (∀ x₁ x₂ : G.Dart, faceOf rot x₁ = faceOf rot d₀ → bigClass rot x₁ = 2 →
      faceOf rot x₂ = faceOf rot d₀ → bigClass rot x₂ = 2 →
      (rot x₁).snd = (rot x₂).snd → x₁ = x₂) ∧
    (∀ x : G.Dart, faceOf rot x = faceOf rot d₀ → bigClass rot x = 2 →
      (1 : ℚ) / 30 ≤ curvature rot (rot x).snd) := by
  set f := faceSuccessor rot
  -- Helper for an A₂ dart: deg = 3, faceSize (rot x) = 4, faceSize (rot x).symm = 4
  have hA2_info : ∀ x : G.Dart, faceOf rot x = faceOf rot d₀ → bigClass rot x = 2 →
      Nat.card (G.neighborSet x.fst) = 3 ∧
      faceSize rot (rot x) = 4 ∧ faceSize rot (rot x).symm = 4 ∧
      rot (rot x) = (f.symm x).symm := by
    intro x hx hc2
    have hsp := bigClass_spec rot hdeg3 hrot hface hpos x (by rw [faceSize_congr rot hx]; omega)
    rcases hsp with ⟨h1, _⟩ | ⟨_, h3, h4a, h4b, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ | ⟨h6, _⟩
    · omega
    · have hrot3 : rot^[3] x = x := by have := rot_iterate_deg rot hrot x; rw [h3] at this; exact this
      refine ⟨h3, h4a, (faceSize_rot_eq_symm rot (rot x)).symm.trans h4b, ?_⟩
      apply rot.injective; change rot^[3] x = f (f.symm x); rw [hrot3, perm_apply_inv]
    all_goals omega
  refine ⟨?_, ?_, ?_⟩
  · -- Not on F₀
    intro x d hx hc2 hd hfst
    obtain ⟨_, h4a, h4b, _⟩ := hA2_info x hx hc2
    have hbc := lemma_big_close rot hconn hdeg3 hnoprism hnoanti hrot heuler hface hpos
      (by rw [faceSize_congr rot hx]; omega) (by rw [faceSize_congr rot hd]; omega)
      (rot_fst rot hrot x) hfst.symm
    rcases hbc.2 with hL | hR
    · have := faceSize_congr rot hL; rw [h4a, faceSize_congr rot hx] at this; omega
    · have := faceSize_congr rot hR; rw [h4b, faceSize_congr rot hx] at this; omega
  · -- Injectivity on X_A2
    intro x₁ x₂ hx1 hc1 hx2 hc2 heq_v
    by_contra hne
    obtain ⟨_, h4a1, h4b1, hrr1⟩ := hA2_info x₁ hx1 hc1
    obtain ⟨_, h4a2, h4b2, hrr2⟩ := hA2_info x₂ hx2 hc2
    set e1 := (rot x₁).symm
    set e2 := (rot x₂).symm
    have hfst_e : e2.fst = e1.fst := heq_v.symm
    have hne_e : e1 ≠ e2 := by
      intro h
      have hsnd : x₁.fst = x₂.fst := by
        have h1' : e1.snd = x₁.fst := rot_fst rot hrot x₁
        have h2' : e2.snd = x₂.fst := rot_fst rot hrot x₂
        rw [← h1', ← h2', h]
      exact hne (dart_eq_of_same_large_face_fst rot hdeg3 hface hpos
        (hx1.trans hx2.symm) (by rw [faceSize_congr rot hx1]; omega) hsnd)
    -- Helper: rot e_a = e_b gives a 4-gon sharing two distinct darts with F₀!
    have hno_rot : ∀ a b : G.Dart, faceOf rot a = faceOf rot d₀ → bigClass rot a = 2 →
        faceOf rot b = faceOf rot d₀ → bigClass rot b = 2 →
        rot (rot a).symm ≠ (rot b).symm := by
      intro a b ha hca hb hcb hrot_eq
      obtain ⟨_, h4aa, _, _⟩ := hA2_info a ha hca
      obtain ⟨_, _, _, hrrb⟩ := hA2_info b hb hcb
      -- On 4-gon κ = faceOf a.symm: f a.symm = rot a; f (rot a) = rot (rot a).symm = (rot b).symm;
      -- f (rot b).symm = rot (rot b) = (f.symm b).symm!
      -- So f^[3] a.symm = (f.symm b).symm, both on κ (size 4) and both .symm on F₀!
      have hf3 : f^[3] a.symm = (f.symm b).symm := by
        change f (f (f a.symm)) = (f.symm b).symm
        have h1' : f a.symm = rot a := by simp [f, faceSuccessor_apply]
        have h2' : f (rot a) = (rot b).symm := hrot_eq
        have h3' : f (rot b).symm = (f.symm b).symm := by
          change rot (rot b) = (f.symm b).symm; exact hrrb
        rw [h1', h2', h3']
      have hsame_k : faceOf rot a.symm = faceOf rot (f.symm b).symm := by
        rw [← hf3]; exact (faceOf_faceSuccessor_iterate rot a.symm 3).symm
      have hsz_as : faceSize rot a.symm = 4 := (faceSize_rot_eq_symm rot a).symm.trans h4aa
      have ha20 : 20 ≤ faceSize rot a.symm.symm := by
        rw [SimpleGraph.Dart.symm_symm, faceSize_congr rot ha]; omega
      have hb20 : 20 ≤ faceSize rot (f.symm b).symm.symm := by
        rw [SimpleGraph.Dart.symm_symm]
        have := faceSize_faceSuccessor rot (f.symm b)
        rw [perm_apply_inv] at this; rw [← this, faceSize_congr rot hb]; omega
      have heq_d := lemma_two_edges rot hconn hdeg3 hnoprism hnoanti hrot heuler hface hpos
        hsame_k (by omega) ha20 hb20
      rw [← heq_d] at hf3
      have hdvd : Function.minimalPeriod f a.symm ∣ 3 :=
        Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hf3
      have hle3 : Function.minimalPeriod f a.symm ≤ 3 := Nat.le_of_dvd (by decide) hdvd
      rw [← faceSize_eq_minimalPeriod, hsz_as] at hle3; omega
    -- Now check deg(e1.fst) ∈ {3, 4} (deg 5 impossible with two 4-gons; deg 4 forbids rot^[2] e1 = e2 since (4,4,4,4) has K=0!)
    have hdeg_ge := hdeg3 e1.fst
    have hdeg_le := deg_le_five rot hface hpos e1.fst
    have hcurv := hpos e1.fst
    have hre1_4 : faceSize rot (rot e1) = 4 := by
      rw [faceSize_rot_eq_symm]; dsimp only [e1]; rw [SimpleGraph.Dart.symm_symm]; exact h4a1
    have hre2_4 : faceSize rot (rot e2) = 4 := by
      rw [faceSize_rot_eq_symm]; dsimp only [e2]; rw [SimpleGraph.Dart.symm_symm]; exact h4a2
    have hdeg5_no : Nat.card (G.neighborSet e1.fst) ≠ 5 := by
      intro h5
      rw [curvature_deg5 rot hrot e1 h5, h4b1, hre1_4] at hcurv
      have hle3 : ∀ d : G.Dart, (faceSize rot d : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := fun d =>
        inv_anti₀ (by norm_num) (by exact_mod_cast hface d)
      have := hle3 (rot (rot e1)); have := hle3 (rot (rot (rot e1)))
      have := hle3 (rot (rot (rot (rot e1))))
      push_cast at hcurv; linarith
    obtain ⟨i, hi, heq⟩ := exists_rot_iterate_of_fst_eq rot hrot hfst_e
    have hper := rot_iterate_deg rot hrot e1
    have h34 : Nat.card (G.neighborSet e1.fst) = 3 ∨ Nat.card (G.neighborSet e1.fst) = 4 := by omega
    rcases h34 with h3 | h4
    · rw [h3] at hi hper
      interval_cases i
      · simp only [Function.iterate_zero, id_eq] at heq; exact hne_e heq
      · exact hno_rot x₁ x₂ hx1 hc1 hx2 hc2 heq
      · have : rot e2 = e1 := by rw [← heq]; exact hper
        exact hno_rot x₂ x₁ hx2 hc2 hx1 hc1 this
    · rw [h4] at hi hper
      interval_cases i
      · simp only [Function.iterate_zero, id_eq] at heq; exact hne_e heq
      · exact hno_rot x₁ x₂ hx1 hc1 hx2 hc2 heq
      · -- e2 = rot^[2] e1 => all 4 faces at e1.fst have size 4 => K = 0, contradicting K > 0!
        change rot (rot e1) = e2 at heq
        rw [curvature_deg4 rot hrot e1 h4, h4b1, hre1_4, heq, h4b2, hre2_4] at hcurv
        norm_num at hcurv
      · have : rot e2 = e1 := by rw [← heq]; exact hper
        exact hno_rot x₂ x₁ hx2 hc2 hx1 hc1 this
  · -- Curvature ≥ 1/30 at (rot x).snd
    intro x hx hc2
    obtain ⟨_, h4a, h4b, _⟩ := hA2_info x hx hc2
    set e1 := (rot x).symm
    have hnobig : ∀ d : G.Dart, d.fst = e1.fst → faceSize rot d ≤ 19 := by
      intro d hd_fst
      by_contra h20
      have hbc := lemma_big_close rot hconn hdeg3 hnoprism hnoanti hrot heuler hface hpos
        (by rw [faceSize_congr rot hx]; omega : 20 ≤ faceSize rot x)
        (by omega : 20 ≤ faceSize rot d) (rot_fst rot hrot x) hd_fst.symm
      rcases hbc.2 with hL | hR
      · have := faceSize_congr rot hL; rw [h4a, faceSize_congr rot hx] at this; omega
      · have := faceSize_congr rot hR; rw [h4b, faceSize_congr rot hx] at this; omega
    exact curvature_ge_1_30_of_two_fours rot hdeg3 hrot hface hpos e1 h4b
      (by rw [faceSize_rot_eq_symm]; dsimp only [e1]; rw [SimpleGraph.Dart.symm_symm]; exact h4a) hnobig

/-- No face of size `≥ 20` is incident to the apex of a `T`-triangle. -/
lemma bigT_apex_no_big_face (rot : Equiv.Perm G.Dart)
    (hconn : G.Connected)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hnoprism : ∀ k ≥ 3, ¬ Nonempty (G ≃g (SimpleGraph.cycleGraph k).boxProd (⊤ : SimpleGraph (Fin 2))))
    (hnoanti : ∀ k ≥ 3, ¬ Nonempty (G ≃g antiprismGraph k))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (heuler : n + Nat.card (Face rot) = Nat.card G.edgeSet + 2)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    {d₀ x d : G.Dart} (h42 : 42 ≤ faceSize rot d₀) (hT : IsBigT rot d₀ x)
    (hd : d.fst = (rot x).snd) : faceSize rot d ≤ 19 := by
  by_contra h20
  have hx_sz : faceSize rot x = faceSize rot d₀ := faceSize_congr rot hT.1
  have hbc := lemma_big_close rot hconn hdeg3 hnoprism hnoanti hrot heuler hface hpos
    (by omega : 20 ≤ faceSize rot x) (by omega : 20 ≤ faceSize rot d)
    (rot_fst rot hrot x) hd.symm
  have hflL := bigT_flank_left rot hdeg3 hrot hface hpos h42 hT
  have hfl_sz : faceSize rot (rot x).symm ≤ 6 := by
    rcases hT.2.2.1 with h1 | h5 | h6
    · have := (hflL.1 h1).1; omega
    · have := (hflL.2.1 h5).1; omega
    · have := (hflL.2.2 h6).1; omega
  rcases hbc.2 with hL | hR
  · have := faceSize_congr rot hL; rw [faceSize_rot_eq_symm, hT.2.1] at this; omega
  · have := faceSize_congr rot hR; omega

/-- `C₁` and `C₂` are disjoint: an apex of a `T`-triangle has 3 distinct faces of sizes in `{3, 5, 6}`,
whereas a `C₂`-vertex has degree `3` or `4` with two `4`-gons. -/
lemma big_c1_disjoint_c2 (rot : Equiv.Perm G.Dart)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    {d₀ x y : G.Dart} (h42 : 42 ≤ faceSize rot d₀)
    (hT : IsBigT rot d₀ x) (hy : faceOf rot y = faceOf rot d₀) (hc2 : bigClass rot y = 2)
    (heq : (rot x).snd = (rot y).snd) : False := by
  set f := faceSuccessor rot
  set d1 := f^[2] x.symm
  set e2 := (rot y).symm
  have hsp2 := bigClass_spec rot hdeg3 hrot hface hpos y (by rw [faceSize_congr rot hy]; omega)
  have h4a : faceSize rot (rot y) = 4 := by
    rcases hsp2 with ⟨h1, _⟩ | ⟨_, _, h4a, _, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ | ⟨h6, _⟩ <;> omega
  have h4b : faceSize rot e2 = 4 := by
    rcases hsp2 with ⟨h1, _⟩ | ⟨_, _, _, h4b, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ | ⟨h6, _⟩
    · omega
    · exact (faceSize_rot_eq_symm rot (rot y)).symm.trans h4b
    all_goals omega
  have hre2_4 : faceSize rot (rot e2) = 4 := by
    rw [faceSize_rot_eq_symm]; dsimp only [e2]; rw [SimpleGraph.Dart.symm_symm]; exact h4a
  -- At v = e2.fst = d1.fst: deg ≤ 4 (two 4-gons forbid deg = 5)
  have hdeg_ge := hdeg3 e2.fst
  have hdeg_le := deg_le_five rot hface hpos e2.fst
  have hcurv := hpos e2.fst
  have hdeg5_no : Nat.card (G.neighborSet e2.fst) ≠ 5 := by
    intro h5
    rw [curvature_deg5 rot hrot e2 h5, h4b, hre2_4] at hcurv
    have hle3 : ∀ d : G.Dart, (faceSize rot d : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := fun d =>
      inv_anti₀ (by norm_num) (by exact_mod_cast hface d)
    have := hle3 (rot (rot e2)); have := hle3 (rot (rot (rot e2)))
    have := hle3 (rot (rot (rot (rot e2))))
    push_cast at hcurv; linarith
  -- At v: d1, rot d1, (rot x).symm are 3 distinct darts whose face sizes are all ≠ 4!
  have hflR := bigT_flank_right rot hdeg3 hrot hface hpos h42 hT
  have hflL := bigT_flank_left rot hdeg3 hrot hface hpos h42 hT
  have hd1_3 : faceSize rot d1 = 3 := (faceSize_faceSuccessor_iterate rot x.symm 2).trans hT.2.1
  have hrd1_ne4 : faceSize rot (rot d1) ≠ 4 := by
    rcases hT.2.2.2 with h1 | h5 | h6
    · have := (hflR.2.1 h1).1; change faceSize rot (rot d1) = 3 at this; omega
    · have := (hflR.2.2.1 h5).1; change faceSize rot (rot d1) = 5 at this; omega
    · have := (hflR.2.2.2 h6).1; change faceSize rot (rot d1) = 6 at this; omega
  have hrxs_ne4 : faceSize rot (rot x).symm ≠ 4 := by
    rcases hT.2.2.1 with h1 | h5 | h6
    · have := (hflL.1 h1).1; omega
    · have := (hflL.2.1 h5).1; omega
    · have := (hflL.2.2 h6).1; omega
  have hrot_rxs : rot (rot x).symm = d1 := rfl
  have hfst : d1.fst = e2.fst := (faceSuccessor_fst rot hrot (rot x)).trans heq
  obtain ⟨i, hi, heqi⟩ := exists_rot_iterate_of_fst_eq rot hrot hfst
  have hper := rot_iterate_deg rot hrot e2
  have h34 : Nat.card (G.neighborSet e2.fst) = 3 ∨ Nat.card (G.neighborSet e2.fst) = 4 := by omega
  rcases h34 with h3 | h4
  · rw [h3] at hi hper
    interval_cases i
    · simp only [Function.iterate_zero, id_eq] at heqi; rw [← heqi] at hd1_3; omega
    · simp only [Function.iterate_one] at heqi; rw [← heqi] at hd1_3; omega
    · change rot (rot e2) = d1 at heqi
      have : rot d1 = e2 := by rw [← heqi]; exact hper
      rw [this] at hrd1_ne4; omega
  · rw [h4] at hi hper
    interval_cases i
    · simp only [Function.iterate_zero, id_eq] at heqi; rw [← heqi] at hd1_3; omega
    · simp only [Function.iterate_one] at heqi; rw [← heqi] at hd1_3; omega
    · change rot (rot e2) = d1 at heqi
      have : (rot x).symm = rot e2 := by apply rot.injective; rw [hrot_rxs, ← heqi]
      rw [this] at hrxs_ne4; omega
    · change rot (rot (rot e2)) = d1 at heqi
      have : rot d1 = e2 := by rw [← heqi]; exact hper
      rw [this] at hrd1_ne4; omega

/-- Helper predicate for a `(5, 6)` edge dart. -/
def Is56Dart (rot : Equiv.Perm G.Dart) (e : G.Dart) : Prop :=
  (faceSize rot e = 5 ∧ faceSize rot (rot e) = 6) ∨
  (faceSize rot e = 6 ∧ faceSize rot (rot e) = 5)

lemma is56Dart_symm (rot : Equiv.Perm G.Dart) {e : G.Dart} (h : Is56Dart rot e) :
    Is56Dart rot e.symm := by
  have h1 : faceSize rot (rot e) = faceSize rot e.symm := faceSize_rot_eq_symm rot e
  have h2 : faceSize rot (rot e.symm) = faceSize rot e := by
    rw [faceSize_rot_eq_symm, SimpleGraph.Dart.symm_symm]
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · right; exact ⟨h1.symm.trans hb, h2.trans ha⟩
  · left; exact ⟨h1.symm.trans hb, h2.trans ha⟩

/-- Any vertex incident to a `(5, 6)` edge lies outside `F₀` and outside `C₂`. -/
lemma big_56_disjoint_F0_c2 (rot : Equiv.Perm G.Dart)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    {d₀ e : G.Dart} (h42 : 42 ≤ faceSize rot d₀) (h56 : Is56Dart rot e) :
    (∀ y : G.Dart, faceOf rot y = faceOf rot d₀ → y.fst ≠ e.fst) ∧
    (∀ y : G.Dart, faceOf rot y = faceOf rot d₀ → bigClass rot y = 2 → (rot y).snd ≠ e.fst) := by
  constructor
  · intro y hy hfst
    have hsp := bigClass_spec rot hdeg3 hrot hface hpos y (by rw [faceSize_congr rot hy]; omega)
    have hy42 : 42 ≤ faceSize rot y := by rw [faceSize_congr rot hy]; omega
    obtain ⟨i, hi, heqi⟩ := exists_rot_iterate_of_fst_eq rot hrot hfst.symm
    have hper := rot_iterate_deg rot hrot y
    rcases hsp with ⟨_, h4, h3a, h3b, h3c, _⟩ | ⟨_, h3, h4a, h4b, _⟩ |
        ⟨_, h3, h3a, h3b, _⟩ | ⟨_, h3, h34, _⟩ | ⟨_, h3, h35, _⟩ | ⟨_, h3, h36, _⟩
    · rw [h4] at hi hper
      interval_cases i
      · simp only [Function.iterate_zero, id_eq] at heqi; rw [← heqi] at h56; rcases h56 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · simp only [Function.iterate_one] at heqi; rw [← heqi] at h56; rcases h56 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · change rot (rot y) = e at heqi; rw [← heqi] at h56; rcases h56 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · change rot (rot (rot y)) = e at heqi; rw [← heqi] at h56; rcases h56 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rw [h3] at hi hper
      interval_cases i
      · simp only [Function.iterate_zero, id_eq] at heqi; rw [← heqi] at h56; rcases h56 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · simp only [Function.iterate_one] at heqi; rw [← heqi] at h56; rcases h56 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · change rot (rot y) = e at heqi; rw [← heqi] at h56; rcases h56 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rw [h3] at hi hper
      interval_cases i
      · simp only [Function.iterate_zero, id_eq] at heqi; rw [← heqi] at h56; rcases h56 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · simp only [Function.iterate_one] at heqi; rw [← heqi] at h56; rcases h56 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · change rot (rot y) = e at heqi; rw [← heqi] at h56; rcases h56 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rw [h3] at hi hper
      interval_cases i
      · simp only [Function.iterate_zero, id_eq] at heqi; rw [← heqi] at h56
        rcases h34 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h56 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · simp only [Function.iterate_one] at heqi; rw [← heqi] at h56
        rcases h34 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h56 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · change rot (rot y) = e at heqi; rw [← heqi] at h56
        rcases h34 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h56 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rw [h3] at hi hper
      interval_cases i
      · simp only [Function.iterate_zero, id_eq] at heqi; rw [← heqi] at h56
        rcases h35 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h56 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · simp only [Function.iterate_one] at heqi; rw [← heqi] at h56
        rcases h35 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h56 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · change rot (rot y) = e at heqi; rw [← heqi] at h56
        have hr : rot (rot (rot y)) = y := hper
        dsimp only [Is56Dart] at h56; rw [hr] at h56
        rcases h35 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h56 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rw [h3] at hi hper
      interval_cases i
      · simp only [Function.iterate_zero, id_eq] at heqi; rw [← heqi] at h56
        rcases h36 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h56 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · simp only [Function.iterate_one] at heqi; rw [← heqi] at h56
        rcases h36 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h56 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · change rot (rot y) = e at heqi; rw [← heqi] at h56
        have hr : rot (rot (rot y)) = y := hper
        dsimp only [Is56Dart] at h56; rw [hr] at h56
        rcases h36 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h56 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · intro y hy hc2 hfst
    set e2 := (rot y).symm
    have hsp := bigClass_spec rot hdeg3 hrot hface hpos y (by rw [faceSize_congr rot hy]; omega)
    have h4a : faceSize rot (rot y) = 4 := by
      rcases hsp with ⟨h1, _⟩ | ⟨_, _, h4a, _, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ | ⟨h6, _⟩ <;> omega
    have h4b : faceSize rot e2 = 4 := by
      rcases hsp with ⟨h1, _⟩ | ⟨_, _, _, h4b, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ | ⟨h6, _⟩
      · omega
      · exact (faceSize_rot_eq_symm rot (rot y)).symm.trans h4b
      all_goals omega
    have hre2_4 : faceSize rot (rot e2) = 4 := by
      rw [faceSize_rot_eq_symm]; dsimp only [e2]; rw [SimpleGraph.Dart.symm_symm]; exact h4a
    have hdeg_ge := hdeg3 e2.fst
    have hdeg_le := deg_le_five rot hface hpos e2.fst
    have hcurv := hpos e2.fst
    have hdeg5_no : Nat.card (G.neighborSet e2.fst) ≠ 5 := by
      intro h5
      rw [curvature_deg5 rot hrot e2 h5, h4b, hre2_4] at hcurv
      have hle3 : ∀ d : G.Dart, (faceSize rot d : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := fun d =>
        inv_anti₀ (by norm_num) (by exact_mod_cast hface d)
      have := hle3 (rot (rot e2)); have := hle3 (rot (rot (rot e2)))
      have := hle3 (rot (rot (rot (rot e2))))
      push_cast at hcurv; linarith
    have hfst_e : e.fst = e2.fst := hfst.symm
    obtain ⟨i, hi, heqi⟩ := exists_rot_iterate_of_fst_eq rot hrot hfst_e
    have hper := rot_iterate_deg rot hrot e2
    have h34 : Nat.card (G.neighborSet e2.fst) = 3 ∨ Nat.card (G.neighborSet e2.fst) = 4 := by omega
    rcases h34 with h3 | h4
    · rw [h3] at hi hper
      interval_cases i
      · simp only [Function.iterate_zero, id_eq] at heqi; rw [← heqi] at h56; rcases h56 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · simp only [Function.iterate_one] at heqi; rw [← heqi] at h56; rcases h56 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · change rot (rot e2) = e at heqi; rw [← heqi] at h56
        have : rot (rot (rot e2)) = e2 := hper
        dsimp only [Is56Dart] at h56; rw [this] at h56; rcases h56 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rw [h4] at hi hper
      interval_cases i
      · simp only [Function.iterate_zero, id_eq] at heqi; rw [← heqi] at h56; rcases h56 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · simp only [Function.iterate_one] at heqi; rw [← heqi] at h56; rcases h56 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · change rot (rot e2) = e at heqi
        rw [curvature_deg4 rot hrot e2 h4, h4b, hre2_4] at hcurv
        rw [← heqi] at h56
        rcases h56 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> (rw [ha, hb] at hcurv; push_cast at hcurv; linarith)
      · change rot (rot (rot e2)) = e at heqi; rw [← heqi] at h56
        have : rot (rot (rot (rot e2))) = e2 := hper
        dsimp only [Is56Dart] at h56; rw [this] at h56; rcases h56 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- Predicates for `C₁₅` and `C₁₆` base darts on `F₀`. -/
def IsBig15 (rot : Equiv.Perm G.Dart) (d₀ x : G.Dart) : Prop :=
  IsBigT rot d₀ x ∧
  ((bigClass rot x = 1 ∧ bigClass rot (faceSuccessor rot x) = 5) ∨
   (bigClass rot x = 5 ∧ bigClass rot (faceSuccessor rot x) = 1))

def IsBig16 (rot : Equiv.Perm G.Dart) (d₀ y : G.Dart) : Prop :=
  IsBigT rot d₀ y ∧
  ((bigClass rot y = 1 ∧ bigClass rot (faceSuccessor rot y) = 6) ∨
   (bigClass rot y = 6 ∧ bigClass rot (faceSuccessor rot y) = 1))

/-- Ghidelli Lemma 13.4 (`big:cd`): if a `C₁`-vertex `w = (rot x).snd` is joined by a `(5, 6)` edge `e`
to a `C₁₆`-vertex `v' = (rot y).snd`, then `x` is in `IsBig15`, `deg(w) = 4`, `curvature rot w = 1/30`,
and `e` is the unique `(5, 6)` dart starting at `w`. -/
lemma big_cd (rot : Equiv.Perm G.Dart)
    (hconn : G.Connected)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hnoprism : ∀ k ≥ 3, ¬ Nonempty (G ≃g (SimpleGraph.cycleGraph k).boxProd (⊤ : SimpleGraph (Fin 2))))
    (hnoanti : ∀ k ≥ 3, ¬ Nonempty (G ≃g antiprismGraph k))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (heuler : n + Nat.card (Face rot) = Nat.card G.edgeSet + 2)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    {d₀ x y e : G.Dart} (h42 : 42 ≤ faceSize rot d₀)
    (hTx : IsBigT rot d₀ x) (h16 : IsBig16 rot d₀ y)
    (h56 : Is56Dart rot e) (hfst : e.fst = (rot x).snd) (hsnd : e.snd = (rot y).snd) :
    IsBig15 rot d₀ x ∧
    Nat.card (G.neighborSet e.fst) = 4 ∧
    curvature rot e.fst = 1 / 30 ∧
    (∀ e' : G.Dart, e'.fst = e.fst → Is56Dart rot e' → e' = e) := by
  set f := faceSuccessor rot
  set d1x := f^[2] x.symm
  set d1y := f^[2] y.symm
  have hd1x_fst : d1x.fst = e.fst := (faceSuccessor_fst rot hrot (rot x)).trans hfst.symm
  have hd1y_fst : d1y.fst = e.symm.fst := (faceSuccessor_fst rot hrot (rot y)).trans hsnd.symm
  have hd1x_3 : faceSize rot d1x = 3 := (faceSize_faceSuccessor_iterate rot x.symm 2).trans hTx.2.1
  have hd1y_3 : faceSize rot d1y = 3 := (faceSize_faceSuccessor_iterate rot y.symm 2).trans h16.1.2.1
  have h56s : Is56Dart rot e.symm := is56Dart_symm rot h56
  -- First prove deg(e.symm.fst) = 4 and deg(e.fst) ∈ {3, 4} (from Is56Dart + triangle).
  have hdeg_le_4 : ∀ d : G.Dart, Is56Dart rot d →
      Nat.card (G.neighborSet d.fst) = 3 ∨ Nat.card (G.neighborSet d.fst) = 4 := by
    intro d hd56
    have hge := hdeg3 d.fst
    have hle := deg_le_five rot hface hpos d.fst
    have h5no : Nat.card (G.neighborSet d.fst) ≠ 5 := by
      intro h5
      have hcurv := hpos d.fst
      rw [curvature_deg5 rot hrot d h5] at hcurv
      have hle3 : ∀ u : G.Dart, (faceSize rot u : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := fun u =>
        inv_anti₀ (by norm_num) (by exact_mod_cast hface u)
      have := hle3 (rot (rot d)); have := hle3 (rot (rot (rot d)))
      have := hle3 (rot (rot (rot (rot d))))
      rcases hd56 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> (rw [ha, hb] at hcurv; push_cast at hcurv; linarith)
    omega
  -- Helper: at deg 4 with Is56Dart e, curvature = 1/30 and e is unique Is56Dart at e.fst, and rot^2 e, rot^3 e have size 3!
  have hdeg4_info : Nat.card (G.neighborSet e.fst) = 4 →
      faceSize rot (rot (rot e)) = 3 ∧ faceSize rot (rot (rot (rot e))) = 3 ∧
      curvature rot e.fst = 1 / 30 ∧
      (∀ e' : G.Dart, e'.fst = e.fst → Is56Dart rot e' → e' = e) := by
    intro h4
    have hcurv := hpos e.fst
    rw [curvature_deg4 rot hrot e h4] at hcurv
    have hc3 : faceSize rot (rot (rot e)) = 3 ∧ faceSize rot (rot (rot (rot e))) = 3 := by
      have ha3 := hface (rot (rot e)); have hb3 := hface (rot (rot (rot e)))
      have ha' : (faceSize rot (rot (rot e)) : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast ha3)
      have hb' : (faceSize rot (rot (rot (rot e))) : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hb3)
      constructor
      · by_contra h
        have h4' : (faceSize rot (rot (rot e)) : ℚ)⁻¹ ≤ (4 : ℚ)⁻¹ :=
          inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ faceSize rot (rot (rot e)) by omega))
        rcases h56 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> (rw [ha, hb] at hcurv; push_cast at hcurv; linarith)
      · by_contra h
        have h4' : (faceSize rot (rot (rot (rot e))) : ℚ)⁻¹ ≤ (4 : ℚ)⁻¹ :=
          inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ faceSize rot (rot (rot (rot e))) by omega))
        rcases h56 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> (rw [ha, hb] at hcurv; push_cast at hcurv; linarith)
    refine ⟨hc3.1, hc3.2, ?_, ?_⟩
    · rw [curvature_deg4 rot hrot e h4, hc3.1, hc3.2]
      rcases h56 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> (rw [ha, hb]; push_cast; ring)
    · intro e' hfe' h56'
      obtain ⟨i, hi, heqi⟩ := exists_rot_iterate_of_fst_eq rot hrot hfe'
      rw [h4] at hi
      interval_cases i
      · simp only [Function.iterate_zero, id_eq] at heqi; exact heqi.symm
      · simp only [Function.iterate_one] at heqi; dsimp only [Is56Dart] at h56'; rw [← heqi, hc3.1] at h56'; rcases h56' with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · change rot (rot e) = e' at heqi; dsimp only [Is56Dart] at h56'; rw [← heqi, hc3.1] at h56'; rcases h56' with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · change rot (rot (rot e)) = e' at heqi; dsimp only [Is56Dart] at h56'; rw [← heqi, hc3.2] at h56'; rcases h56' with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hflRy := bigT_flank_right rot hdeg3 hrot hface hpos h42 h16.1
  have hflLy := bigT_flank_left rot hdeg3 hrot hface hpos h42 h16.1
  have hflRx := bigT_flank_right rot hdeg3 hrot hface hpos h42 hTx
  have hflLx := bigT_flank_left rot hdeg3 hrot hface hpos h42 hTx
  rcases h16.2 with ⟨hy1, hy6⟩ | ⟨hy6, hy1⟩
  · -- Subcase Y1: bigClass y = 1, bigClass (f y) = 6
    have hrys_3 : faceSize rot (rot y).symm = 3 := (hflLy.1 hy1).1
    have hrdy_6 : faceSize rot (rot d1y) = 6 := (hflRy.2.2.2 hy6).1
    have hdy_symm : d1y.symm = rot (f y) := (hflRy.2.2.2 hy6).2.1
    have hkappa_y : faceOf rot (rot d1y) = faceOf rot (f y).symm := (hflRy.2.2.2 hy6).2.2
    have hdeg_v' : Nat.card (G.neighborSet e.symm.fst) = 4 := by
      rcases hdeg_le_4 e.symm h56s with h3 | h4
      · exfalso
        have hrot3 : rot^[3] (rot y).symm = (rot y).symm := by
          have := rot_iterate_deg rot hrot (rot y).symm
          have hfst' : (rot y).symm.fst = e.symm.fst := hsnd.symm
          rw [hfst', h3] at this; exact this
        have hfst_es : e.symm.fst = (rot y).symm.fst := hsnd
        obtain ⟨i, hi, heqi⟩ := exists_rot_iterate_of_fst_eq rot hrot hfst_es
        rw [← hfst_es, h3] at hi
        have hd1y_eq : rot (rot y).symm = d1y := rfl
        interval_cases i
        · simp only [Function.iterate_zero, id_eq] at heqi; dsimp only [Is56Dart] at h56s; rw [← heqi, hd1y_eq] at h56s; rcases h56s with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        · simp only [Function.iterate_one] at heqi; dsimp only [Is56Dart] at h56s; rw [← heqi, hd1y_eq] at h56s; rcases h56s with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        · change rot (rot (rot y).symm) = e.symm at heqi
          dsimp only [Is56Dart] at h56s; rw [← heqi, hd1y_eq] at h56s
          have : rot (rot d1y) = (rot y).symm := by rw [← hd1y_eq]; exact hrot3
          rw [this] at h56s; rcases h56s with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · exact h4
    -- At v' = d1y.fst (deg 4): rot^3 d1y = (rot y).symm (3), d1y (3), rot d1y (6), rot^2 d1y (5), so e.symm = rot d1y!
    have hrot4_y : rot^[4] d1y = d1y := by
      have := rot_iterate_deg rot hrot d1y; rw [hd1y_fst, hdeg_v'] at this; exact this
    have hrot3_y : rot (rot (rot d1y)) = (rot y).symm := by
      apply rot.injective; change rot^[4] d1y = d1y; exact hrot4_y
    have hes_eq : e.symm = rot d1y := by
      obtain ⟨i, hi, heqi⟩ := exists_rot_iterate_of_fst_eq rot hrot hd1y_fst.symm
      rw [hd1y_fst, hdeg_v'] at hi
      interval_cases i
      · simp only [Function.iterate_zero, id_eq] at heqi; dsimp only [Is56Dart] at h56s; rw [← heqi] at h56s; rcases h56s with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · simp only [Function.iterate_one] at heqi; exact heqi.symm
      · change rot (rot d1y) = e.symm at heqi; dsimp only [Is56Dart] at h56s; rw [← heqi, hrot3_y] at h56s; rcases h56s with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · change rot (rot (rot d1y)) = e.symm at heqi; dsimp only [Is56Dart] at h56s; rw [← heqi, hrot3_y] at h56s; rcases h56s with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hre_6 : faceSize rot (rot e) = 6 := by rw [faceSize_rot_eq_symm, hes_eq]; exact hrdy_6
    have he_5 : faceSize rot e = 5 := by rcases h56 with ⟨ha, _⟩ | ⟨_, hb⟩ <;> omega
    -- Compute f^[3] (f y).symm = rot e!
    have hf3_y : f^[3] (f y).symm = rot e := by
      change f (f (f (f y).symm)) = rot e
      have h1' : f (f y).symm = d1y.symm := by change rot (f y) = d1y.symm; exact hdy_symm.symm
      have h2' : f d1y.symm = e.symm := by change rot d1y = e.symm; exact hes_eq.symm
      have h3' : f e.symm = rot e := by simp [f, faceSuccessor_apply]
      rw [h1', h2', h3']
    -- Now show d1x ≠ rot (rot e) (else f^[4] (f y).symm = (f.symm x).symm, contradicting lemma_two_edges on κ₆)!
    have hd1x_ne_rr : d1x ≠ rot (rot e) := by
      intro hrr
      have hrxs_eq : (rot x).symm = rot e := by apply rot.injective; exact hrr
      have hrxs_6 : faceSize rot (rot x).symm = 6 := by rw [hrxs_eq]; exact hre_6
      have hx6 : bigClass rot x = 6 := by
        rcases hTx.2.2.1 with h1 | h5 | h6
        · have := (hflLx.1 h1).1; omega
        · have := (hflLx.2.1 h5).1; omega
        · exact h6
      have hsp_x := bigClass_spec rot hdeg3 hrot hface hpos x (by rw [faceSize_congr rot hTx.1]; omega)
      have hdegx : Nat.card (G.neighborSet x.fst) = 3 := by
        rcases hsp_x with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ | ⟨_, h3, _⟩ <;> omega
      have hrot3x : rot^[3] x = x := by have := rot_iterate_deg rot hrot x; rw [hdegx] at this; exact this
      have hf_rxs : f (rot x).symm = (f.symm x).symm := by
        change rot (rot x) = (f.symm x).symm
        apply rot.injective; change rot^[3] x = f (f.symm x); rw [hrot3x, perm_apply_inv]
      have hf4 : f^[4] (f y).symm = (f.symm x).symm := by
        rw [Function.iterate_succ_apply' (f := f) 3, hf3_y, ← hrxs_eq, hf_rxs]
      have hsame_k : faceOf rot (f y).symm = faceOf rot (f.symm x).symm := by
        rw [← hf4]; exact (faceOf_faceSuccessor_iterate rot (f y).symm 4).symm
      have hsz_k : faceSize rot (f y).symm = 6 := (faceSize_congr rot hkappa_y).symm.trans hrdy_6
      have hy20 : 20 ≤ faceSize rot (f y).symm.symm := by
        rw [SimpleGraph.Dart.symm_symm, faceSize_faceSuccessor, faceSize_congr rot h16.1.1]; omega
      have hx20 : 20 ≤ faceSize rot (f.symm x).symm.symm := by
        rw [SimpleGraph.Dart.symm_symm]
        have := faceSize_faceSuccessor rot (f.symm x)
        rw [perm_apply_inv] at this; rw [← this, faceSize_congr rot hTx.1]; omega
      have heq_d := lemma_two_edges rot hconn hdeg3 hnoprism hnoanti hrot heuler hface hpos
        hsame_k (by omega) hy20 hx20
      rw [← heq_d] at hf4
      have hdvd : Function.minimalPeriod f (f y).symm ∣ 4 :=
        Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hf4
      rw [← faceSize_eq_minimalPeriod, hsz_k] at hdvd
      omega
    -- Therefore deg(e.fst) = 4 and d1x = rot^[3] e!
    have hdeg_w : Nat.card (G.neighborSet e.fst) = 4 := by
      rcases hdeg_le_4 e h56 with h3 | h4
      · exfalso
        obtain ⟨i, hi, heqi⟩ := exists_rot_iterate_of_fst_eq rot hrot hd1x_fst
        rw [h3] at hi
        interval_cases i
        · simp only [Function.iterate_zero, id_eq] at heqi; rw [← heqi] at hd1x_3; omega
        · simp only [Function.iterate_one] at heqi; rw [← heqi] at hd1x_3; omega
        · exact hd1x_ne_rr heqi.symm
      · exact h4
    obtain ⟨hrr_3, hrrr_3, hcurv_eq, huniq⟩ := hdeg4_info hdeg_w
    have hrot4_w : rot^[4] e = e := by have := rot_iterate_deg rot hrot e; rw [hdeg_w] at this; exact this
    have hd1x_eq : d1x = rot (rot (rot e)) := by
      obtain ⟨i, hi, heqi⟩ := exists_rot_iterate_of_fst_eq rot hrot hd1x_fst
      rw [hdeg_w] at hi
      interval_cases i
      · simp only [Function.iterate_zero, id_eq] at heqi; rw [← heqi] at hd1x_3; omega
      · simp only [Function.iterate_one] at heqi; rw [← heqi] at hd1x_3; omega
      · exact (hd1x_ne_rr heqi.symm).elim
      · exact heqi.symm
    have hfx5 : bigClass rot (f x) = 5 := by
      have hsz : faceSize rot (rot d1x) = 5 := by rw [hd1x_eq]; exact (congrArg (faceSize rot) hrot4_w).trans he_5
      rcases hTx.2.2.2 with h1 | h5 | h6
      · have := (hflRx.2.1 h1).1; change faceSize rot (rot d1x) = 3 at this; omega
      · exact h5
      · have := (hflRx.2.2.2 h6).1; change faceSize rot (rot d1x) = 6 at this; omega
    have hx1 : bigClass rot x = 1 := by
      have hrxs : (rot x).symm = rot (rot e) := by apply rot.injective; exact hd1x_eq
      have hsz : faceSize rot (rot x).symm = 3 := by rw [hrxs]; exact hrr_3
      rcases hTx.2.2.1 with h1 | h5 | h6
      · exact h1
      · have := (hflLx.2.1 h5).1; omega
      · have := (hflLx.2.2 h6).1; omega
    exact ⟨⟨hTx, Or.inl ⟨hx1, hfx5⟩⟩, hdeg_w, hcurv_eq, huniq⟩
  · -- Subcase Y2: bigClass y = 6, bigClass (f y) = 1
    have hrys_6 : faceSize rot (rot y).symm = 6 := (hflLy.2.2 hy6).1
    have hkappa_y : faceOf rot (rot y).symm = faceOf rot (f.symm y).symm := (hflLy.2.2 hy6).2
    have hrdy_3 : faceSize rot (rot d1y) = 3 := (hflRy.2.1 hy1).1
    have hsp_y := bigClass_spec rot hdeg3 hrot hface hpos y (by rw [faceSize_congr rot h16.1.1]; omega)
    have hdegy : Nat.card (G.neighborSet y.fst) = 3 := by
      rcases hsp_y with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ | ⟨_, h3, _⟩ <;> omega
    have hrot3y : rot^[3] y = y := by have := rot_iterate_deg rot hrot y; rw [hdegy] at this; exact this
    have hf_rys : f (rot y).symm = (f.symm y).symm := by
      change rot (rot y) = (f.symm y).symm
      apply rot.injective; change rot^[3] y = f (f.symm y); rw [hrot3y, perm_apply_inv]
    have hdeg_v' : Nat.card (G.neighborSet e.symm.fst) = 4 := by
      rcases hdeg_le_4 e.symm h56s with h3 | h4
      · exfalso
        have hrot3 : rot^[3] (rot y).symm = (rot y).symm := by
          have := rot_iterate_deg rot hrot (rot y).symm
          have hfst' : (rot y).symm.fst = e.symm.fst := hsnd.symm
          rw [hfst', h3] at this; exact this
        have hfst_es : e.symm.fst = (rot y).symm.fst := hsnd
        obtain ⟨i, hi, heqi⟩ := exists_rot_iterate_of_fst_eq rot hrot hfst_es
        rw [← hfst_es, h3] at hi
        have hd1y_eq : rot (rot y).symm = d1y := rfl
        interval_cases i
        · simp only [Function.iterate_zero, id_eq] at heqi; dsimp only [Is56Dart] at h56s; rw [← heqi, hd1y_eq] at h56s; rcases h56s with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        · simp only [Function.iterate_one] at heqi; dsimp only [Is56Dart] at h56s; rw [← heqi, hd1y_eq] at h56s; rcases h56s with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        · change rot (rot (rot y).symm) = e.symm at heqi
          dsimp only [Is56Dart] at h56s; rw [← heqi, hd1y_eq] at h56s
          have : rot (rot d1y) = (rot y).symm := by rw [← hd1y_eq]; exact hrot3
          rw [this] at h56s; rcases h56s with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · exact h4
    have hrot4_y : rot^[4] d1y = d1y := by
      have := rot_iterate_deg rot hrot d1y; rw [hd1y_fst, hdeg_v'] at this; exact this
    have hrot3_y : rot (rot (rot d1y)) = (rot y).symm := by
      apply rot.injective; change rot^[4] d1y = d1y; exact hrot4_y
    have hes_eq : e.symm = rot (rot d1y) := by
      obtain ⟨i, hi, heqi⟩ := exists_rot_iterate_of_fst_eq rot hrot hd1y_fst.symm
      rw [hd1y_fst, hdeg_v'] at hi
      interval_cases i
      · simp only [Function.iterate_zero, id_eq] at heqi; dsimp only [Is56Dart] at h56s; rw [← heqi] at h56s; rcases h56s with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · simp only [Function.iterate_one] at heqi; dsimp only [Is56Dart] at h56s; rw [← heqi] at h56s; rcases h56s with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · exact heqi.symm
      · change rot (rot (rot d1y)) = e.symm at heqi; dsimp only [Is56Dart] at h56s; rw [← heqi, hrot3_y] at h56s
        have : rot (rot y).symm = d1y := rfl
        rw [this] at h56s; rcases h56s with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hf_e : f e = (rot y).symm := by
      change rot e.symm = (rot y).symm; rw [hes_eq]; exact hrot3_y
    have he_6 : faceSize rot e = 6 := by
      rw [← faceSize_faceSuccessor, hf_e]; exact hrys_6
    have hre_5 : faceSize rot (rot e) = 5 := by rcases h56 with ⟨_, _⟩ | ⟨_, hb⟩ <;> omega
    -- Show rot d1x ≠ e (else f^[4] (f x).symm = (f.symm y).symm, contradicting lemma_two_edges)!
    have hrd1x_ne_e : rot d1x ≠ e := by
      intro hrd
      have hrd_6 : faceSize rot (rot d1x) = 6 := by rw [hrd]; exact he_6
      have hfx6 : bigClass rot (f x) = 6 := by
        rcases hTx.2.2.2 with h1 | h5 | h6
        · have := (hflRx.2.1 h1).1; change faceSize rot (rot d1x) = 3 at this; omega
        · have := (hflRx.2.2.1 h5).1; change faceSize rot (rot d1x) = 5 at this; omega
        · exact h6
      have hd1xs : d1x.symm = rot (f x) := (hflRx.2.2.2 hfx6).2.1
      have hf4 : f^[4] (f x).symm = (f.symm y).symm := by
        change f (f (f (f (f x).symm))) = (f.symm y).symm
        have h1' : f (f x).symm = d1x.symm := by change rot (f x) = d1x.symm; exact hd1xs.symm
        have h2' : f d1x.symm = e := by change rot d1x = e; exact hrd
        rw [h1', h2', hf_e, hf_rys]
      have hsame_k : faceOf rot (f x).symm = faceOf rot (f.symm y).symm := by
        rw [← hf4]; exact (faceOf_faceSuccessor_iterate rot (f x).symm 4).symm
      have hsz_k : faceSize rot (f x).symm = 6 := by
        have := faceSize_congr rot hsame_k
        rw [this, ← faceSize_congr rot hkappa_y]; exact hrys_6
      have hx20 : 20 ≤ faceSize rot (f x).symm.symm := by
        rw [SimpleGraph.Dart.symm_symm, faceSize_faceSuccessor, faceSize_congr rot hTx.1]; omega
      have hy20 : 20 ≤ faceSize rot (f.symm y).symm.symm := by
        rw [SimpleGraph.Dart.symm_symm]
        have := faceSize_faceSuccessor rot (f.symm y)
        rw [perm_apply_inv] at this; rw [← this, faceSize_congr rot h16.1.1]; omega
      have heq_d := lemma_two_edges rot hconn hdeg3 hnoprism hnoanti hrot heuler hface hpos
        hsame_k (by omega) hx20 hy20
      rw [← heq_d] at hf4
      have hdvd : Function.minimalPeriod f (f x).symm ∣ 4 :=
        Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hf4
      rw [← faceSize_eq_minimalPeriod, hsz_k] at hdvd
      omega
    have hdeg_w : Nat.card (G.neighborSet e.fst) = 4 := by
      rcases hdeg_le_4 e h56 with h3 | h4
      · exfalso
        have hrot3w : rot^[3] e = e := by have := rot_iterate_deg rot hrot e; rw [h3] at this; exact this
        obtain ⟨i, hi, heqi⟩ := exists_rot_iterate_of_fst_eq rot hrot hd1x_fst
        rw [h3] at hi
        interval_cases i
        · simp only [Function.iterate_zero, id_eq] at heqi; rw [← heqi] at hd1x_3; omega
        · simp only [Function.iterate_one] at heqi; rw [← heqi] at hd1x_3; omega
        · change rot (rot e) = d1x at heqi
          exact hrd1x_ne_e (by rw [← heqi]; exact hrot3w)
      · exact h4
    obtain ⟨hrr_3, hrrr_3, hcurv_eq, huniq⟩ := hdeg4_info hdeg_w
    have hrot4_w : rot^[4] e = e := by have := rot_iterate_deg rot hrot e; rw [hdeg_w] at this; exact this
    have hd1x_eq : d1x = rot (rot e) := by
      obtain ⟨i, hi, heqi⟩ := exists_rot_iterate_of_fst_eq rot hrot hd1x_fst
      rw [hdeg_w] at hi
      interval_cases i
      · simp only [Function.iterate_zero, id_eq] at heqi; rw [← heqi] at hd1x_3; omega
      · simp only [Function.iterate_one] at heqi; rw [← heqi] at hd1x_3; omega
      · exact heqi.symm
      · change rot (rot (rot e)) = d1x at heqi
        exact (hrd1x_ne_e (by rw [← heqi]; exact hrot4_w)).elim
    have hx5 : bigClass rot x = 5 := by
      have hrxs : (rot x).symm = rot e := by apply rot.injective; exact hd1x_eq
      have hsz : faceSize rot (rot x).symm = 5 := by rw [hrxs]; exact hre_5
      rcases hTx.2.2.1 with h1 | h5 | h6
      · have := (hflLx.1 h1).1; omega
      · exact h5
      · have := (hflLx.2.2 h6).1; omega
    have hfx1 : bigClass rot (f x) = 1 := by
      have hsz : faceSize rot (rot d1x) = 3 := by rw [hd1x_eq]; exact hrrr_3
      rcases hTx.2.2.2 with h1 | h5 | h6
      · exact h1
      · have := (hflRx.2.2.1 h5).1; change faceSize rot (rot d1x) = 5 at this; omega
      · have := (hflRx.2.2.2 h6).1; change faceSize rot (rot d1x) = 6 at this; omega
    exact ⟨⟨hTx, Or.inr ⟨hx5, hfx1⟩⟩, hdeg_w, hcurv_eq, huniq⟩

section BigDischarging

open Classical

noncomputable def bigF0 (rot : Equiv.Perm G.Dart) (d₀ : G.Dart) : Finset G.Dart :=
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  Finset.univ.filter (fun x : G.Dart => faceOf rot x = faceOf rot d₀)

noncomputable def bigFF (rot : Equiv.Perm G.Dart) (d₀ : G.Dart) : Finset G.Dart :=
  (bigF0 rot d₀).filter (fun x : G.Dart => bigClass rot x = 2 ∨ faceSize rot x.symm = 3)

noncomputable def bigVF0 (rot : Equiv.Perm G.Dart) (d₀ : G.Dart) : Finset (Fin n) :=
  (bigF0 rot d₀).image (fun x : G.Dart => x.fst)

noncomputable def bigDTargets (rot : Equiv.Perm G.Dart) (d₀ : G.Dart) (v : Fin n) : Finset G.Dart :=
  (bigFF rot d₀).filter (fun y : G.Dart => IsBig16 rot d₀ y ∧
    ∃ e : G.Dart, e.fst = v ∧ e.snd = (rot y).snd ∧ Is56Dart rot e)

noncomputable def pbig (rot : Equiv.Perm G.Dart) (d₀ : G.Dart) (v : Fin n) (x : G.Dart) : ℚ :=
  let f := faceSuccessor rot
  if hv0 : ∃ y ∈ bigF0 rot d₀, y.fst = v then
    let y := Classical.choose hv0
    if bigClass rot y = 2 then (if x = y then 1 else 0)
    else if bigClass rot y = 1 ∨ bigClass rot y = 3 then
      (if x = y ∨ x = f.symm y then 1 / 2 else 0)
    else
      (if faceSize rot y.symm = 3 then (if x = y then 1 else 0)
       else (if x = f.symm y then 1 else 0))
  else if hc2 : ∃ x₀ ∈ bigF0 rot d₀, bigClass rot x₀ = 2 ∧ (rot x₀).snd = v then
    if x = Classical.choose hc2 then 1 else 0
  else if hc1 : ∃ x₀ : G.Dart, IsBigT rot d₀ x₀ ∧ (rot x₀).snd = v then
    let S := insert (Classical.choose hc1) (bigDTargets rot d₀ v)
    if x ∈ S then (1 : ℚ) / (S.card : ℚ) else 0
  else
    let D := bigDTargets rot d₀ v
    if D.Nonempty then (if x ∈ D then (1 : ℚ) / (D.card : ℚ) else 0) else 0

noncomputable def cbig (rot : Equiv.Perm G.Dart) (d₀ : G.Dart) (x : G.Dart) : ℚ :=
  ∑ v : Fin n, pbig rot d₀ v x * curvature rot v

noncomputable def wbig (rot : Equiv.Perm G.Dart) (d₀ : G.Dart) (x : G.Dart) : ℚ :=
  ∑ v ∈ bigVF0 rot d₀, pbig rot d₀ v x

lemma mem_bigF0_iff (rot : Equiv.Perm G.Dart) (d₀ x : G.Dart) :
    x ∈ bigF0 rot d₀ ↔ faceOf rot x = faceOf rot d₀ := by
  unfold bigF0; simp

lemma mem_bigFF_iff (rot : Equiv.Perm G.Dart) (d₀ x : G.Dart) :
    x ∈ bigFF rot d₀ ↔ x ∈ bigF0 rot d₀ ∧ (bigClass rot x = 2 ∨ faceSize rot x.symm = 3) := by
  unfold bigFF; simp

lemma mem_bigDTargets_iff (rot : Equiv.Perm G.Dart) (d₀ : G.Dart) (v : Fin n) (y : G.Dart) :
    y ∈ bigDTargets rot d₀ v ↔ y ∈ bigFF rot d₀ ∧ IsBig16 rot d₀ y ∧
      ∃ e : G.Dart, e.fst = v ∧ e.snd = (rot y).snd ∧ Is56Dart rot e := by
  unfold bigDTargets; simp

lemma bigDTargets_subset_bigFF (rot : Equiv.Perm G.Dart) (d₀ : G.Dart) (v : Fin n) :
    bigDTargets rot d₀ v ⊆ bigFF rot d₀ := by
  intro y hy; exact ((mem_bigDTargets_iff rot d₀ v y).mp hy).1

/-- Helper: contribution of a `(5, 6)` neighbor `w` of a `(3,3,5,6)` `C₁₆`-apex to `pbig rot d₀ w x * curvature rot w`. -/
lemma big_D_neighbor_contrib (rot : Equiv.Perm G.Dart)
    (hconn : G.Connected)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hnoprism : ∀ k ≥ 3, ¬ Nonempty (G ≃g (SimpleGraph.cycleGraph k).boxProd (⊤ : SimpleGraph (Fin 2))))
    (hnoanti : ∀ k ≥ 3, ¬ Nonempty (G ≃g antiprismGraph k))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (heuler : n + Nat.card (Face rot) = Nat.card G.edgeSet + 2)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    {d₀ x ev : G.Dart} (h42 : 42 ≤ faceSize rot d₀)
    (hxFF : x ∈ bigFF rot d₀) (h16x : IsBig16 rot d₀ x)
    (hev_fst : ev.fst = (rot x).snd) (hev_56 : Is56Dart rot ev) :
    (1 : ℚ) / 210 ≤ pbig rot d₀ ev.snd x * curvature rot ev.snd := by
  set w := ev.snd
  have hevs_snd : ev.symm.snd = (rot x).snd := hev_fst
  have hevs_56 : Is56Dart rot ev.symm := is56Dart_symm rot hev_56
  have hdisj := big_56_disjoint_F0_c2 rot hdeg3 hrot hface hpos h42 hevs_56
  have hw_not_F0 : ¬ ∃ y ∈ bigF0 rot d₀, y.fst = w :=
    fun ⟨y, hy, hf⟩ => hdisj.1 y ((mem_bigF0_iff rot d₀ y).mp hy) hf
  have hw_not_C2 : ¬ ∃ x₀ ∈ bigF0 rot d₀, bigClass rot x₀ = 2 ∧ (rot x₀).snd = w :=
    fun ⟨x₀, hx₀, hc2₀, hf⟩ => hdisj.2 x₀ ((mem_bigF0_iff rot d₀ x₀).mp hx₀) hc2₀ hf
  have hx_in_Dw : x ∈ bigDTargets rot d₀ w :=
    (mem_bigDTargets_iff rot d₀ w x).mpr ⟨hxFF, h16x, ev.symm, rfl, hevs_snd, hevs_56⟩
  by_cases hc1w : ∃ x₀ : G.Dart, IsBigT rot d₀ x₀ ∧ (rot x₀).snd = w
  · set x₀ := Classical.choose hc1w
    have hx₀_sp := Classical.choose_spec hc1w
    obtain ⟨_, _, hKw, huniq_w⟩ := big_cd rot hconn hdeg3 hnoprism hnoanti hrot heuler hface hpos h42
      hx₀_sp.1 h16x hevs_56 hx₀_sp.2.symm hevs_snd
    have hDw_le1 : (bigDTargets rot d₀ w).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro y1 hy1 y2 hy2
      obtain ⟨_, h16_1, e1, h1f, h1s, h56_1⟩ := (mem_bigDTargets_iff rot d₀ w y1).mp hy1
      obtain ⟨_, h16_2, e2, h2f, h2s, h56_2⟩ := (mem_bigDTargets_iff rot d₀ w y2).mp hy2
      have he1 : e1 = ev.symm := huniq_w e1 h1f h56_1
      have he2 : e2 = ev.symm := huniq_w e2 h2f h56_2
      exact big_c1_inj rot hconn hdeg3 hnoprism hnoanti hrot heuler hface hpos h42
        h16_1.1 h16_2.1 (h1s.symm.trans (by rw [he1, ← he2]; exact h2s))
    have hpw_eq : pbig rot d₀ w x = (1 : ℚ) / ((insert x₀ (bigDTargets rot d₀ w)).card : ℚ) := by
      unfold pbig
      rw [dif_neg hw_not_F0, dif_neg hw_not_C2, dif_pos hc1w]
      dsimp only
      exact if_pos (Finset.mem_insert_of_mem hx_in_Dw)
    have hScard : (insert x₀ (bigDTargets rot d₀ w)).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by omega)
    have hSpos : (0 : ℚ) < ((insert x₀ (bigDTargets rot d₀ w)).card : ℚ) := by
      exact_mod_cast Finset.card_pos.mpr (Finset.insert_nonempty _ _)
    have hge_half : (1 : ℚ) / 2 ≤ pbig rot d₀ w x := by
      rw [hpw_eq]; exact one_div_le_one_div_of_le hSpos (by exact_mod_cast hScard)
    change curvature rot w = 1 / 30 at hKw
    rw [hKw]; linarith
  · have hpw_eq : pbig rot d₀ w x = (1 : ℚ) / ((bigDTargets rot d₀ w).card : ℚ) := by
      unfold pbig
      rw [dif_neg hw_not_F0, dif_neg hw_not_C2, dif_neg hc1w]
      dsimp only
      rw [if_pos ⟨x, hx_in_Dw⟩, if_pos hx_in_Dw]
    have hc56 := curvature_ge_of_56 rot hdeg3 hrot hface hpos ev.symm hevs_56
    have hDw_le2 : (bigDTargets rot d₀ w).card ≤ 2 := by
      by_contra hgt2
      obtain ⟨y1, hy1, y2, hy2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < (bigDTargets rot d₀ w).card)
      have hsub_ne : ((bigDTargets rot d₀ w).erase y1 |>.erase y2).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        have : (bigDTargets rot d₀ w).card ≤ 2 := by
          have h1' := Finset.card_erase_of_mem hy1
          have hy2' : y2 ∈ (bigDTargets rot d₀ w).erase y1 := Finset.mem_erase.mpr ⟨h12.symm, hy2⟩
          have h2' := Finset.card_erase_of_mem hy2'
          rw [hemp, Finset.card_empty] at h2'; omega
        omega
      obtain ⟨y3, hy3'⟩ := hsub_ne
      have h32 : y3 ≠ y2 := (Finset.mem_erase.mp hy3').1
      have h31 : y3 ≠ y1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy3').2).1
      have hy3 : y3 ∈ bigDTargets rot d₀ w := (Finset.mem_erase.mp (Finset.mem_erase.mp hy3').2).2
      obtain ⟨_, h16_1, e1, hf1, hs1, h56_1⟩ := (mem_bigDTargets_iff rot d₀ w y1).mp hy1
      obtain ⟨_, h16_2, e2, hf2, hs2, h56_2⟩ := (mem_bigDTargets_iff rot d₀ w y2).mp hy2
      obtain ⟨_, h16_3, e3, hf3, hs3, h56_3⟩ := (mem_bigDTargets_iff rot d₀ w y3).mp hy3
      have hne_e : ∀ (a b ea eb : G.Dart), IsBigT rot d₀ a → IsBigT rot d₀ b → a ≠ b →
          ea.snd = (rot a).snd → eb.snd = (rot b).snd → ea ≠ eb := by
        intro a b ea eb hTa hTb hab hsa hsb heq
        exact hab (big_c1_inj rot hconn hdeg3 hnoprism hnoanti hrot heuler hface hpos h42
          hTa hTb (hsa.symm.trans (heq ▸ hsb)))
      have he12 : e1 ≠ e2 := hne_e y1 y2 e1 e2 h16_1.1 h16_2.1 h12 hs1 hs2
      have he13 : e1 ≠ e3 := hne_e y1 y3 e1 e3 h16_1.1 h16_3.1 h31.symm hs1 hs3
      have he23 : e2 ≠ e3 := hne_e y2 y3 e2 e3 h16_2.1 h16_3.1 h32.symm hs2 hs3
      exact (curvature_ge_of_56 rot hdeg3 hrot hface hpos e1 h56_1).2.2 e2 e3
        (hf2.trans hf1.symm) (hf3.trans hf1.symm) he12.symm he13.symm he23 h56_2 h56_3
    have hcard_pos : 1 ≤ (bigDTargets rot d₀ w).card := Finset.card_pos.mpr ⟨x, hx_in_Dw⟩
    have h12_cases : (bigDTargets rot d₀ w).card = 1 ∨ (bigDTargets rot d₀ w).card = 2 := by omega
    rcases h12_cases with hcard1 | hcard2
    · rw [hpw_eq, hcard1]; norm_num; exact hc56.1
    · obtain ⟨y', hy', hy'_ne⟩ : ∃ y' ∈ bigDTargets rot d₀ w, y' ≠ x := by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (bigDTargets rot d₀ w).card)
        by_cases hax : a = x
        · exact ⟨b, hb, fun h => hab (hax.trans h.symm)⟩
        · exact ⟨a, ha, hax⟩
      obtain ⟨_, h16', e', hf', hs', h56'⟩ := (mem_bigDTargets_iff rot d₀ w y').mp hy'
      have he'_ne : e' ≠ ev.symm := fun heq => hy'_ne
        (big_c1_inj rot hconn hdeg3 hnoprism hnoanti hrot heuler hface hpos h42
          h16'.1 h16x.1 (hs'.symm.trans (heq ▸ hevs_snd)))
      have hKw30 : (1 : ℚ) / 30 ≤ curvature rot w := hc56.2.1 e' hf' he'_ne h56'
      rw [hpw_eq, hcard2]; norm_num; linarith

/-- Helper: basic global sums and boundary weight/curvature formulas for `pbig`. -/
lemma big_pairing_basics (rot : Equiv.Perm G.Dart)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (heuler : n + Nat.card (Face rot) = Nat.card G.edgeSet + 2)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    {d₀ : G.Dart} (h42 : 42 ≤ faceSize rot d₀) :
    let f := faceSuccessor rot
    let N := faceSize rot d₀
    (∑ x ∈ bigFF rot d₀, cbig rot d₀ x ≤ 2) ∧
    (∑ x ∈ bigFF rot d₀, wbig rot d₀ x = (N : ℚ)) ∧
    (∀ x ∈ bigFF rot d₀, bigClass rot x = 2 →
      wbig rot d₀ x = 1 ∧ pbig rot d₀ x.fst x = 1) ∧
    (∀ x ∈ bigFF rot d₀, faceSize rot x.symm = 3 →
      bigClass rot x ≠ 2 ∧ bigClass rot (f x) ≠ 2 ∧
      pbig rot d₀ x.fst x = (if bigClass rot x = 1 ∨ bigClass rot x = 3 then 1 / 2 else 1) ∧
      pbig rot d₀ (f x).fst x = (if bigClass rot (f x) = 1 ∨ bigClass rot (f x) = 3 then 1 / 2 else 1) ∧
      wbig rot d₀ x = pbig rot d₀ x.fst x + pbig rot d₀ (f x).fst x) ∧
    (∀ y ∈ bigF0 rot d₀,
      (1 : ℚ) / (N : ℚ) ≤ curvature rot y.fst ∧
      (bigClass rot y = 3 → curvature rot y.fst = (1 : ℚ) / (N : ℚ) + 1 / 6) ∧
      (bigClass rot y = 4 → curvature rot y.fst = (1 : ℚ) / (N : ℚ) + 1 / 12) ∧
      (bigClass rot y = 5 → curvature rot y.fst = (1 : ℚ) / (N : ℚ) + 1 / 30)) ∧
    (∀ x (S : Finset (Fin n)), ∑ v ∈ S, pbig rot d₀ v x * curvature rot v ≤ cbig rot d₀ x) := by
  set f := faceSuccessor rot
  set N : ℕ := faceSize rot d₀
  have hF0_sz : ∀ x ∈ bigF0 rot d₀, faceSize rot x = N := fun x hx =>
    faceSize_congr rot ((mem_bigF0_iff rot d₀ x).mp hx)
  have hF0_card : (bigF0 rot d₀).card = N := by
    unfold bigF0
    have := (faceSize_eq_card_filter rot d₀).symm
    convert this
  have hVF0_card : (bigVF0 rot d₀).card = N := by
    unfold bigVF0
    rw [Finset.card_image_of_injOn]
    · exact hF0_card
    · intro x hx y hy hfst
      exact dart_eq_of_same_large_face_fst rot hdeg3 hface hpos
        (((mem_bigF0_iff rot d₀ x).mp hx).trans ((mem_bigF0_iff rot d₀ y).mp hy).symm)
        (by rw [hF0_sz x hx]; omega) hfst
  have hF0_succ : ∀ x ∈ bigF0 rot d₀, f x ∈ bigF0 rot d₀ := fun x hx => by
    rw [mem_bigF0_iff] at hx ⊢; exact (faceOf_faceSuccessor rot x).trans hx
  have hF0_pred : ∀ x ∈ bigF0 rot d₀, f.symm x ∈ bigF0 rot d₀ := fun x hx => by
    rw [mem_bigF0_iff] at hx ⊢
    have := faceOf_faceSuccessor rot (f.symm x); rw [perm_apply_inv] at this; exact this.symm.trans hx
  have hpred_ne : ∀ x ∈ bigF0 rot d₀, f.symm x ≠ x := by
    intro x hx heq
    have hfix : f x = x := by conv_lhs => rw [← heq]; exact perm_apply_inv f x
    have hper1 : Function.minimalPeriod f x = 1 :=
      Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
    rw [← faceSize_eq_minimalPeriod, hF0_sz x hx] at hper1; omega
  have hF0_targets : ∀ y ∈ bigF0 rot d₀,
      (bigClass rot y = 2 → y ∈ bigFF rot d₀ ∧ faceSize rot y.symm ≠ 3 ∧ faceSize rot (f.symm y).symm ≠ 3) ∧
      ((bigClass rot y = 1 ∨ bigClass rot y = 3) →
        y ∈ bigFF rot d₀ ∧ f.symm y ∈ bigFF rot d₀ ∧ faceSize rot y.symm = 3 ∧ faceSize rot (f.symm y).symm = 3) ∧
      ((bigClass rot y = 4 ∨ bigClass rot y = 5 ∨ bigClass rot y = 6) →
        (faceSize rot y.symm = 3 ∧ faceSize rot (f.symm y).symm ≠ 3 ∧ y ∈ bigFF rot d₀) ∨
        (faceSize rot y.symm ≠ 3 ∧ faceSize rot (f.symm y).symm = 3 ∧ f.symm y ∈ bigFF rot d₀)) := by
    intro y hy
    have hsp := bigClass_spec rot hdeg3 hrot hface hpos y (by rw [hF0_sz y hy]; omega)
    have hprev_sz : ∀ k, Nat.card (G.neighborSet y.fst) = k →
        faceSize rot (f.symm y).symm = faceSize rot (rot^[k - 1] y) := by
      intro k hk
      have hrotk : rot^[k] y = y := by have := rot_iterate_deg rot hrot y; rw [hk] at this; exact this
      have hk1 : k ≥ 1 := by have := hdeg3 y.fst; omega
      have hprev_eq : (f.symm y).symm = rot^[k - 1] y := by
        apply rot.injective
        change f (f.symm y) = rot (rot^[k - 1] y)
        rw [perm_apply_inv, ← Function.iterate_succ_apply' (f := rot) (k - 1) y,
          Nat.succ_eq_add_one, Nat.sub_add_cancel hk1, hrotk]
      exact congrArg (faceSize rot) hprev_eq
    have hys_eq : faceSize rot y.symm = faceSize rot (rot y) := (faceSize_rot_eq_symm rot y).symm
    refine ⟨?_, ?_, ?_⟩
    · intro hc2
      rcases hsp with ⟨h1, _⟩ | ⟨_, h3, h4a, h4b, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ | ⟨h6, _⟩
      · omega
      · have hp := hprev_sz 3 h3
        refine ⟨(mem_bigFF_iff rot d₀ y).mpr ⟨hy, Or.inl hc2⟩, by omega, by rw [hp]; change faceSize rot (rot (rot y)) ≠ 3; omega⟩
      all_goals omega
    · intro h13
      rcases h13 with hc1 | hc3
      · rcases hsp with ⟨_, h4, h3a, _, h3c, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ | ⟨h6, _⟩
        · have hp := hprev_sz 4 h4
          have hys3 : faceSize rot y.symm = 3 := by omega
          have hps3 : faceSize rot (f.symm y).symm = 3 := by rw [hp]; exact h3c
          exact ⟨(mem_bigFF_iff rot d₀ y).mpr ⟨hy, Or.inr hys3⟩,
            (mem_bigFF_iff rot d₀ _).mpr ⟨hF0_pred y hy, Or.inr hps3⟩, hys3, hps3⟩
        all_goals omega
      · rcases hsp with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, h3, h3a, h3b, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ | ⟨h6, _⟩
        · omega
        · omega
        · have hp := hprev_sz 3 h3
          have hys3 : faceSize rot y.symm = 3 := by omega
          have hps3 : faceSize rot (f.symm y).symm = 3 := by rw [hp]; exact h3b
          exact ⟨(mem_bigFF_iff rot d₀ y).mpr ⟨hy, Or.inr hys3⟩,
            (mem_bigFF_iff rot d₀ _).mpr ⟨hF0_pred y hy, Or.inr hps3⟩, hys3, hps3⟩
        all_goals omega
    · intro h456
      rcases h456 with hc4 | hc5 | hc6
      · rcases hsp with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨_, h3, h34, _⟩ | ⟨h5, _⟩ | ⟨h6, _⟩
        · omega
        · omega
        · omega
        · have hp := hprev_sz 3 h3
          rcases h34 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · left; exact ⟨by omega, by rw [hp]; change faceSize rot (rot (rot y)) ≠ 3; omega,
              (mem_bigFF_iff rot d₀ y).mpr ⟨hy, Or.inr (by omega)⟩⟩
          · right; exact ⟨by omega, by rw [hp]; exact hb,
              (mem_bigFF_iff rot d₀ _).mpr ⟨hF0_pred y hy, Or.inr (by rw [hp]; exact hb)⟩⟩
        all_goals omega
      · rcases hsp with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨_, h3, h35, _⟩ | ⟨h6, _⟩
        · omega
        · omega
        · omega
        · omega
        · have hp := hprev_sz 3 h3
          rcases h35 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · left; exact ⟨by omega, by rw [hp]; change faceSize rot (rot (rot y)) ≠ 3; omega,
              (mem_bigFF_iff rot d₀ y).mpr ⟨hy, Or.inr (by omega)⟩⟩
          · right; exact ⟨by omega, by rw [hp]; exact hb,
              (mem_bigFF_iff rot d₀ _).mpr ⟨hF0_pred y hy, Or.inr (by rw [hp]; exact hb)⟩⟩
        · omega
      · rcases hsp with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ | ⟨_, h3, h36, _⟩
        · omega
        · omega
        · omega
        · omega
        · omega
        · have hp := hprev_sz 3 h3
          rcases h36 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · left; exact ⟨by omega, by rw [hp]; change faceSize rot (rot (rot y)) ≠ 3; omega,
              (mem_bigFF_iff rot d₀ y).mpr ⟨hy, Or.inr (by omega)⟩⟩
          · right; exact ⟨by omega, by rw [hp]; exact hb,
              (mem_bigFF_iff rot d₀ _).mpr ⟨hF0_pred y hy, Or.inr (by rw [hp]; exact hb)⟩⟩
  have hpbig_nonneg : ∀ v x, 0 ≤ pbig rot d₀ v x := by
    intro v x; unfold pbig; split_ifs <;> positivity
  have hpbig_onF0 : ∀ y ∈ bigF0 rot d₀, ∀ x : G.Dart, pbig rot d₀ y.fst x =
      if bigClass rot y = 2 then (if x = y then 1 else 0)
      else if bigClass rot y = 1 ∨ bigClass rot y = 3 then
        (if x = y ∨ x = f.symm y then 1 / 2 else 0)
      else
        (if faceSize rot y.symm = 3 then (if x = y then 1 else 0)
         else (if x = f.symm y then 1 else 0)) := by
    intro y hy x
    have hv0 : ∃ y' ∈ bigF0 rot d₀, y'.fst = y.fst := ⟨y, hy, rfl⟩
    unfold pbig; rw [dif_pos hv0]; dsimp only
    have hch_mem : (Classical.choose hv0) ∈ bigF0 rot d₀ := (Classical.choose_spec hv0).1
    have hch_fst : (Classical.choose hv0).fst = y.fst := (Classical.choose_spec hv0).2
    have hch_eq : Classical.choose hv0 = y :=
      dart_eq_of_same_large_face_fst rot hdeg3 hface hpos
        (((mem_bigF0_iff rot d₀ _).mp hch_mem).trans ((mem_bigF0_iff rot d₀ y).mp hy).symm)
        (by rw [hF0_sz _ hch_mem]; omega) hch_fst
    rw [hch_eq]
  have hpbig_sum_F0 : ∀ v ∈ bigVF0 rot d₀, ∑ x ∈ bigFF rot d₀, pbig rot d₀ v x = 1 := by
    intro v hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    simp_rw [hpbig_onF0 y hy]
    have ht := hF0_targets y hy
    have hsp := bigClass_spec rot hdeg3 hrot hface hpos y (by rw [hF0_sz y hy]; omega)
    have hbc_cases : bigClass rot y = 2 ∨ (bigClass rot y = 1 ∨ bigClass rot y = 3) ∨
        (bigClass rot y = 4 ∨ bigClass rot y = 5 ∨ bigClass rot y = 6) := by
      rcases hsp with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    rcases hbc_cases with hc2 | h13 | h456
    · simp only [hc2, ↓reduceIte, Finset.sum_ite_eq', (ht.1 hc2).1]
    · have hne2 : bigClass rot y ≠ 2 := by omega
      simp only [hne2, h13, ↓reduceIte]
      have hmem1 := (ht.2.1 h13).1
      have hmem2 := (ht.2.1 h13).2.1
      have hne := hpred_ne y hy
      have hfilt : (bigFF rot d₀).filter (fun x => x = y ∨ x = f.symm y) = {y, f.symm y} := by
        ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro (rfl | rfl); exact ⟨hmem1, Or.inl rfl⟩; exact ⟨hmem2, Or.inr rfl⟩
      rw [← Finset.sum_filter, hfilt, Finset.sum_pair hne.symm]; norm_num
    · have hne2 : bigClass rot y ≠ 2 := by omega
      have hne13 : ¬ (bigClass rot y = 1 ∨ bigClass rot y = 3) := by omega
      simp only [hne2, hne13, ↓reduceIte]
      rcases ht.2.2 h456 with ⟨h3, _, hmem⟩ | ⟨hn3, _, hmem⟩
      · simp only [h3, ↓reduceIte, Finset.sum_ite_eq', hmem]
      · simp only [hn3, ↓reduceIte, Finset.sum_ite_eq', hmem]
  have hpbig_sum_le : ∀ v : Fin n, ∑ x ∈ bigFF rot d₀, pbig rot d₀ v x ≤ 1 := by
    intro v
    by_cases hv0 : ∃ y ∈ bigF0 rot d₀, y.fst = v
    · obtain ⟨y, hy, rfl⟩ := hv0
      exact le_of_eq (hpbig_sum_F0 y.fst (Finset.mem_image.mpr ⟨y, hy, rfl⟩))
    · simp_rw [pbig, dif_neg hv0]
      by_cases hc2 : ∃ x₀ ∈ bigF0 rot d₀, bigClass rot x₀ = 2 ∧ (rot x₀).snd = v
      · simp_rw [dif_pos hc2]
        have hmem : Classical.choose hc2 ∈ bigFF rot d₀ :=
          (mem_bigFF_iff rot d₀ _).mpr ⟨(Classical.choose_spec hc2).1, Or.inl (Classical.choose_spec hc2).2.1⟩
        rw [Finset.sum_ite_eq', if_pos hmem]
      · simp_rw [dif_neg hc2]
        by_cases hc1 : ∃ x₀ : G.Dart, IsBigT rot d₀ x₀ ∧ (rot x₀).snd = v
        · simp_rw [dif_pos hc1]
          set x₀ := Classical.choose hc1
          set S := insert x₀ (bigDTargets rot d₀ v)
          have hx₀_FF : x₀ ∈ bigFF rot d₀ := by
            have hT := (Classical.choose_spec hc1).1
            exact (mem_bigFF_iff rot d₀ x₀).mpr ⟨(mem_bigF0_iff rot d₀ x₀).mpr hT.1, Or.inr hT.2.1⟩
          have hS_sub : S ⊆ bigFF rot d₀ := Finset.insert_subset hx₀_FF (bigDTargets_subset_bigFF rot d₀ v)
          have hS_pos : (0 : ℚ) < (S.card : ℚ) := by
            exact_mod_cast Finset.card_pos.mpr (Finset.insert_nonempty x₀ (bigDTargets rot d₀ v))
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS_sub,
            Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self (ne_of_gt hS_pos)]
        · simp_rw [dif_neg hc1]
          by_cases hD : (bigDTargets rot d₀ v).Nonempty
          · simp_rw [if_pos hD]
            set D := bigDTargets rot d₀ v
            have hD_sub : D ⊆ bigFF rot d₀ := bigDTargets_subset_bigFF rot d₀ v
            have hD_pos : (0 : ℚ) < (D.card : ℚ) := by exact_mod_cast Finset.card_pos.mpr hD
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hD_sub,
              Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self (ne_of_gt hD_pos)]
          · simp_rw [if_neg hD]; simp
  have hsum_cbig : ∑ x ∈ bigFF rot d₀, cbig rot d₀ x ≤ 2 := by
    calc ∑ x ∈ bigFF rot d₀, cbig rot d₀ x
        = ∑ v : Fin n, (∑ x ∈ bigFF rot d₀, pbig rot d₀ v x) * curvature rot v := by
            simp only [cbig, Finset.sum_mul]; exact Finset.sum_comm
      _ ≤ ∑ v : Fin n, 1 * curvature rot v := by
            apply Finset.sum_le_sum; intro v _
            exact mul_le_mul_of_nonneg_right (hpbig_sum_le v) (le_of_lt (hpos v))
      _ = 2 := by simp only [one_mul]; exact sum_curvature_eq_two rot heuler
  have hsum_wbig : ∑ x ∈ bigFF rot d₀, wbig rot d₀ x = (N : ℚ) := by
    calc ∑ x ∈ bigFF rot d₀, wbig rot d₀ x
        = ∑ v ∈ bigVF0 rot d₀, ∑ x ∈ bigFF rot d₀, pbig rot d₀ v x := Finset.sum_comm
      _ = ∑ _v ∈ bigVF0 rot d₀, (1 : ℚ) := Finset.sum_congr rfl (fun v hv => hpbig_sum_F0 v hv)
      _ = (N : ℚ) := by simp [hVF0_card]
  have hwbig_A2 : ∀ x ∈ bigFF rot d₀, bigClass rot x = 2 →
      wbig rot d₀ x = 1 ∧ pbig rot d₀ x.fst x = 1 := by
    intro x hx hc2
    have hxF0 : x ∈ bigF0 rot d₀ := ((mem_bigFF_iff rot d₀ x).mp hx).1
    have hpx : pbig rot d₀ x.fst x = 1 := by
      rw [hpbig_onF0 x hxF0 x]; simp [hc2]
    refine ⟨?_, hpx⟩
    have hsum1 : ∑ v ∈ bigVF0 rot d₀, pbig rot d₀ v x = pbig rot d₀ x.fst x := by
      apply Finset.sum_eq_single x.fst
      · intro v hv hne
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
        rw [hpbig_onF0 y hy x]
        have hxy : x ≠ y := fun h => hne (congrArg (fun d : G.Dart => d.fst) h.symm)
        have hsp_y := bigClass_spec rot hdeg3 hrot hface hpos y (by rw [hF0_sz y hy]; omega)
        have hht := hF0_targets y hy
        have hxs_ne3 : faceSize rot x.symm ≠ 3 := (hF0_targets x hxF0).1 hc2 |>.2.1
        by_cases hc2y : bigClass rot y = 2
        · simp [hc2y, hxy]
        · by_cases h13y : bigClass rot y = 1 ∨ bigClass rot y = 3
          · have hxfy : x ≠ f.symm y := fun h_eq => by
              have hps3 := (hht.2.1 h13y).2.2.2; rw [← h_eq] at hps3; exact hxs_ne3 hps3
            simp [hc2y, h13y, hxy, hxfy]
          · have h456 : bigClass rot y = 4 ∨ bigClass rot y = 5 ∨ bigClass rot y = 6 := by
              rcases hsp_y with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
            by_cases h3y : faceSize rot y.symm = 3
            · simp [hc2y, h13y, h3y, hxy]
            · have hxfy : x ≠ f.symm y := fun h_eq => by
                rcases hht.2.2 h456 with ⟨h3', _, _⟩ | ⟨_, hps3, _⟩
                · exact h3y h3'
                · rw [← h_eq] at hps3; exact hxs_ne3 hps3
              simp [hc2y, h13y, h3y, hxfy]
      · intro hnot; exact (hnot (Finset.mem_image.mpr ⟨x, hxF0, rfl⟩)).elim
    exact hsum1.trans hpx
  have hwbig_B : ∀ x ∈ bigFF rot d₀, faceSize rot x.symm = 3 →
      bigClass rot x ≠ 2 ∧ bigClass rot (f x) ≠ 2 ∧
      pbig rot d₀ x.fst x = (if bigClass rot x = 1 ∨ bigClass rot x = 3 then 1 / 2 else 1) ∧
      pbig rot d₀ (f x).fst x = (if bigClass rot (f x) = 1 ∨ bigClass rot (f x) = 3 then 1 / 2 else 1) ∧
      wbig rot d₀ x = pbig rot d₀ x.fst x + pbig rot d₀ (f x).fst x := by
    intro x hx h3
    have hxF0 : x ∈ bigF0 rot d₀ := ((mem_bigFF_iff rot d₀ x).mp hx).1
    have hfxF0 : f x ∈ bigF0 rot d₀ := hF0_succ x hxF0
    have hne2_x : bigClass rot x ≠ 2 := fun h => (hF0_targets x hxF0).1 h |>.2.1 h3
    have hne2_fx : bigClass rot (f x) ≠ 2 := fun h => by
      have := (hF0_targets (f x) hfxF0).1 h |>.2.2
      rw [perm_inv_apply] at this; exact this h3
    have hpx : pbig rot d₀ x.fst x = (if bigClass rot x = 1 ∨ bigClass rot x = 3 then 1 / 2 else 1) := by
      rw [hpbig_onF0 x hxF0 x]; simp [hne2_x, h3]
    have hpfx : pbig rot d₀ (f x).fst x = (if bigClass rot (f x) = 1 ∨ bigClass rot (f x) = 3 then 1 / 2 else 1) := by
      rw [hpbig_onF0 (f x) hfxF0 x]
      have hne_fx : x ≠ f x := fun h => hpred_ne (f x) hfxF0 (by rw [perm_inv_apply]; exact h)
      have hfs : f.symm (f x) = x := perm_inv_apply f x
      have hsp_fx := bigClass_spec rot hdeg3 hrot hface hpos (f x) (by rw [hF0_sz (f x) hfxF0]; omega)
      by_cases h13 : bigClass rot (f x) = 1 ∨ bigClass rot (f x) = 3
      · simp [hne2_fx, h13, hfs]
      · have h456 : bigClass rot (f x) = 4 ∨ bigClass rot (f x) = 5 ∨ bigClass rot (f x) = 6 := by
          rcases hsp_fx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        have hfx_ne3 : faceSize rot (f x).symm ≠ 3 := by
          rcases (hF0_targets (f x) hfxF0).2.2 h456 with ⟨_, hp_ne3, _⟩ | ⟨hn3, _, _⟩
          · rw [hfs] at hp_ne3; exact (hp_ne3 h3).elim
          · exact hn3
        simp [hne2_fx, h13, hfx_ne3, hfs]
    have hfst_ne : x.fst ≠ (f x).fst := by
      rw [faceSuccessor_fst rot hrot x]; exact G.ne_of_adj x.adj
    have hsum2 : wbig rot d₀ x = pbig rot d₀ x.fst x + pbig rot d₀ (f x).fst x := by
      have hsub : ({x.fst, (f x).fst} : Finset (Fin n)) ⊆ bigVF0 rot d₀ := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_image.mpr ⟨x, hxF0, rfl⟩
        · exact Finset.mem_image.mpr ⟨f x, hfxF0, rfl⟩
      rw [show wbig rot d₀ x = ∑ v ∈ bigVF0 rot d₀, pbig rot d₀ v x from rfl,
        ← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hfst_ne]
      · intro v hv hnot
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
        have hne_y1 : y.fst ≠ x.fst := fun h => hnot (by rw [h]; exact Finset.mem_insert_self _ _)
        have hne_y2 : y.fst ≠ (f x).fst := fun h => hnot (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hxy : x ≠ y := fun h => hne_y1 (congrArg (fun d : G.Dart => d.fst) h.symm)
        have hxfy : x ≠ f.symm y := fun h => by
          have : f x = y := by rw [h, perm_apply_inv]
          exact hne_y2 (congrArg (fun d : G.Dart => d.fst) this.symm)
        rw [hpbig_onF0 y hy x]
        split_ifs <;> simp_all
    exact ⟨hne2_x, hne2_fx, hpx, hpfx, hsum2⟩
  have hcurv_F0 : ∀ y ∈ bigF0 rot d₀,
      (1 : ℚ) / (N : ℚ) ≤ curvature rot y.fst ∧
      (bigClass rot y = 3 → curvature rot y.fst = (1 : ℚ) / (N : ℚ) + 1 / 6) ∧
      (bigClass rot y = 4 → curvature rot y.fst = (1 : ℚ) / (N : ℚ) + 1 / 12) ∧
      (bigClass rot y = 5 → curvature rot y.fst = (1 : ℚ) / (N : ℚ) + 1 / 30) := by
    intro y hy
    have hsp := bigClass_spec rot hdeg3 hrot hface hpos y (by rw [hF0_sz y hy]; omega)
    rw [hF0_sz y hy] at hsp
    simp only [one_div]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases hsp with ⟨_, _, _, _, _, hK⟩ | ⟨_, _, _, _, hK⟩ | ⟨_, _, _, _, hK⟩ |
          ⟨_, _, _, hK⟩ | ⟨_, _, _, hK⟩ | ⟨_, _, _, hK⟩ <;> linarith
    · intro h3; rcases hsp with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, _, hK⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · omega
      · omega
      · rw [hK]; ring
      all_goals omega
    · intro h4; rcases hsp with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, hK⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · omega
      · omega
      · omega
      · rw [hK]; ring
      all_goals omega
    · intro h5; rcases hsp with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, hK⟩ | ⟨h, _⟩
      · omega
      · omega
      · omega
      · omega
      · rw [hK]; ring
      · omega
  have hcbig_ge : ∀ x (S : Finset (Fin n)),
      ∑ v ∈ S, pbig rot d₀ v x * curvature rot v ≤ cbig rot d₀ x := fun x S =>
    Finset.sum_le_univ_sum_of_nonneg (fun v => mul_nonneg (hpbig_nonneg v x) (le_of_lt (hpos v)))
  exact ⟨hsum_cbig, hsum_wbig, hwbig_A2, hwbig_B, hcurv_F0, hcbig_ge⟩

/-- **Ghidelli Theorem 13.1 (`thm:big`)**: No face of a PCC graph has size `≥ 42`. -/
theorem thm_faceSize_le_41 (rot : Equiv.Perm G.Dart)
    (hconn : G.Connected)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hnoprism : ∀ k ≥ 3, ¬ Nonempty (G ≃g (SimpleGraph.cycleGraph k).boxProd (⊤ : SimpleGraph (Fin 2))))
    (hnoanti : ∀ k ≥ 3, ¬ Nonempty (G ≃g antiprismGraph k))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (heuler : n + Nat.card (Face rot) = Nat.card G.edgeSet + 2)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    (d₀ : G.Dart) : faceSize rot d₀ ≤ 41 := by
  by_contra h41
  have h42 : 42 ≤ faceSize rot d₀ := by omega
  set f := faceSuccessor rot
  set N : ℕ := faceSize rot d₀
  have hN_pos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (show 0 < N by omega)
  have hF0_sz : ∀ x ∈ bigF0 rot d₀, faceSize rot x = N := fun x hx =>
    faceSize_congr rot ((mem_bigF0_iff rot d₀ x).mp hx)
  have hF0_succ : ∀ x ∈ bigF0 rot d₀, f x ∈ bigF0 rot d₀ := fun x hx => by
    rw [mem_bigF0_iff] at hx ⊢; exact (faceOf_faceSuccessor rot x).trans hx
  obtain ⟨hsum_cbig, hsum_wbig, hwbig_A2, hwbig_B, hcurv_F0, hcbig_ge⟩ :=
    big_pairing_basics rot hdeg3 hrot heuler hface hpos h42
  -- **Ghidelli Lemma 13.5 (`big:main`)**: for every x ∈ bigFF, cbig x > wbig x * (1 / N + 1 / 42)!
  have hbig_main : ∀ x ∈ bigFF rot d₀, wbig rot d₀ x * ((1 : ℚ) / (N : ℚ) + 1 / 42) < cbig rot d₀ x := by
    intro x hx
    have hxF0 : x ∈ bigF0 rot d₀ := ((mem_bigFF_iff rot d₀ x).mp hx).1
    rcases ((mem_bigFF_iff rot d₀ x).mp hx).2 with hc2 | h3
    · -- Case 1: x ∈ A₂
      obtain ⟨hw1, hpx1⟩ := hwbig_A2 x hx hc2
      set v := (rot x).snd
      have hc2p := big_c2_props rot hconn hdeg3 hnoprism hnoanti hrot heuler hface hpos h42
      have hv_not_F0 : ¬ ∃ y ∈ bigF0 rot d₀, y.fst = v := by
        rintro ⟨y, hy, hfst⟩
        exact hc2p.1 x y ((mem_bigF0_iff rot d₀ x).mp hxF0) hc2 ((mem_bigF0_iff rot d₀ y).mp hy) hfst
      have hv_ne_x : x.fst ≠ v := fun h => hv_not_F0 ⟨x, hxF0, h⟩
      have hpv1 : pbig rot d₀ v x = 1 := by
        have hc2_ex : ∃ x₀ ∈ bigF0 rot d₀, bigClass rot x₀ = 2 ∧ (rot x₀).snd = v := ⟨x, hxF0, hc2, rfl⟩
        unfold pbig
        rw [dif_neg hv_not_F0, dif_pos hc2_ex]
        have hch := Classical.choose_spec hc2_ex
        have hch_eq : Classical.choose hc2_ex = x :=
          hc2p.2.1 _ x ((mem_bigF0_iff rot d₀ _).mp hch.1) hch.2.1 ((mem_bigF0_iff rot d₀ x).mp hxF0) hc2 hch.2.2
        rw [hch_eq, if_pos rfl]
      have hKv : (1 : ℚ) / 30 ≤ curvature rot v := hc2p.2.2 x ((mem_bigF0_iff rot d₀ x).mp hxF0) hc2
      have hKx : (1 : ℚ) / (N : ℚ) ≤ curvature rot x.fst := (hcurv_F0 x hxF0).1
      have hge := hcbig_ge x {x.fst, v}
      rw [Finset.sum_pair hv_ne_x, hpx1, hpv1, one_mul, one_mul] at hge
      rw [hw1]; linarith
    · -- Case 2: x ∈ B (faceSize x.symm = 3)
      have hfxF0 : f x ∈ bigF0 rot d₀ := hF0_succ x hxF0
      obtain ⟨hne2_x, hne2_fx, hpx, hpfx, hw_eq⟩ := hwbig_B x hx h3
      change bigClass rot (f x) ≠ 2 at hne2_fx
      change pbig rot d₀ (f x).fst x = (if bigClass rot (f x) = 1 ∨ bigClass rot (f x) = 3 then 1 / 2 else 1) at hpfx
      change wbig rot d₀ x = pbig rot d₀ x.fst x + pbig rot d₀ (f x).fst x at hw_eq
      have hfst_ne : x.fst ≠ (f x).fst := by
        rw [faceSuccessor_fst rot hrot x]; exact G.ne_of_adj x.adj
      have hKx_base := (hcurv_F0 x hxF0).1
      have hKfx_base := (hcurv_F0 (f x) hfxF0).1
      have hge2 := hcbig_ge x {x.fst, (f x).fst}
      rw [Finset.sum_pair hfst_ne] at hge2
      have hsp_x := bigClass_spec rot hdeg3 hrot hface hpos x (by rw [hF0_sz x hxF0]; omega)
      have hsp_fx := bigClass_spec rot hdeg3 hrot hface hpos (f x) (by rw [hF0_sz (f x) hfxF0]; omega)
      have hcx_range : bigClass rot x = 1 ∨ bigClass rot x = 3 ∨ bigClass rot x = 4 ∨
          bigClass rot x = 5 ∨ bigClass rot x = 6 := by
        rcases hsp_x with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      have hcfx_range : bigClass rot (f x) = 1 ∨ bigClass rot (f x) = 3 ∨ bigClass rot (f x) = 4 ∨
          bigClass rot (f x) = 5 ∨ bigClass rot (f x) = 6 := by
        rcases hsp_fx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      by_cases h34 : bigClass rot x = 3 ∨ bigClass rot x = 4 ∨
          bigClass rot (f x) = 3 ∨ bigClass rot (f x) = 4
      · rcases h34 with h3x | h4x | h3fx | h4fx
        · have hK3 := (hcurv_F0 x hxF0).2.1 h3x
          rw [if_pos (Or.inr h3x)] at hpx
          by_cases h13 : bigClass rot (f x) = 1 ∨ bigClass rot (f x) = 3
          · rw [if_pos h13] at hpfx; rw [hpx, hpfx] at hw_eq hge2; rw [hw_eq]; linarith
          · rw [if_neg h13] at hpfx; rw [hpx, hpfx] at hw_eq hge2; rw [hw_eq]; linarith
        · have hK4 := (hcurv_F0 x hxF0).2.2.1 h4x
          rw [if_neg (show ¬ (bigClass rot x = 1 ∨ bigClass rot x = 3) by omega)] at hpx
          by_cases h13 : bigClass rot (f x) = 1 ∨ bigClass rot (f x) = 3
          · rw [if_pos h13] at hpfx; rw [hpx, hpfx] at hw_eq hge2; rw [hw_eq]; linarith
          · rw [if_neg h13] at hpfx; rw [hpx, hpfx] at hw_eq hge2; rw [hw_eq]; linarith
        · have hK3 := (hcurv_F0 (f x) hfxF0).2.1 h3fx
          rw [if_pos (Or.inr h3fx)] at hpfx
          by_cases h13 : bigClass rot x = 1 ∨ bigClass rot x = 3
          · rw [if_pos h13] at hpx; rw [hpx, hpfx] at hw_eq hge2; rw [hw_eq]; linarith
          · rw [if_neg h13] at hpx; rw [hpx, hpfx] at hw_eq hge2; rw [hw_eq]; linarith
        · have hK4 := (hcurv_F0 (f x) hfxF0).2.2.1 h4fx
          rw [if_neg (show ¬ (bigClass rot (f x) = 1 ∨ bigClass rot (f x) = 3) by omega)] at hpfx
          by_cases h13 : bigClass rot x = 1 ∨ bigClass rot x = 3
          · rw [if_pos h13] at hpx; rw [hpx, hpfx] at hw_eq hge2; rw [hw_eq]; linarith
          · rw [if_neg h13] at hpx; rw [hpx, hpfx] at hw_eq hge2; rw [hw_eq]; linarith
      · have hcfx_156 : bigClass rot (f x) = 1 ∨ bigClass rot (f x) = 5 ∨ bigClass rot (f x) = 6 := by omega
        have hTx : IsBigT rot d₀ x :=
          ⟨(mem_bigF0_iff rot d₀ x).mp hxF0, h3, by omega, hcfx_156⟩
        set v := (rot x).snd
        set d1 := f^[2] x.symm
        have hd1_fst : d1.fst = v := faceSuccessor_fst rot hrot (rot x)
        have hd1_3 : faceSize rot d1 = 3 := (faceSize_faceSuccessor_iterate rot x.symm 2).trans h3
        have hv_not_F0 : ¬ ∃ y ∈ bigF0 rot d₀, y.fst = v := by
          rintro ⟨y, hy, hfst⟩
          exact bigT_apex_not_onF0 rot hconn hdeg3 hnoprism hnoanti hrot heuler hface hpos h42 hTx
            ((mem_bigF0_iff rot d₀ y).mp hy) hfst
        have hv_not_C2 : ¬ ∃ x₀ ∈ bigF0 rot d₀, bigClass rot x₀ = 2 ∧ (rot x₀).snd = v := by
          rintro ⟨x₀, hx₀, hc2₀, heq₀⟩
          exact big_c1_disjoint_c2 rot hdeg3 hrot hface hpos h42 hTx
            ((mem_bigF0_iff rot d₀ x₀).mp hx₀) hc2₀ heq₀.symm
        have hv_ne1 : v ≠ x.fst := fun h => hv_not_F0 ⟨x, hxF0, h.symm⟩
        have hv_ne2 : v ≠ (f x).fst := fun h => hv_not_F0 ⟨f x, hfxF0, h.symm⟩
        have hpv_eq : pbig rot d₀ v x = (1 : ℚ) / ((insert x (bigDTargets rot d₀ v)).card : ℚ) := by
          have hc1_ex : ∃ x₀ : G.Dart, IsBigT rot d₀ x₀ ∧ (rot x₀).snd = v := ⟨x, hTx, rfl⟩
          unfold pbig
          rw [dif_neg hv_not_F0, dif_neg hv_not_C2, dif_pos hc1_ex]
          dsimp only
          have hch := Classical.choose_spec hc1_ex
          have hch_eq : Classical.choose hc1_ex = x :=
            big_c1_inj rot hconn hdeg3 hnoprism hnoanti hrot heuler hface hpos h42 hch.1 hTx hch.2
          rw [hch_eq, if_pos (Finset.mem_insert_self x (bigDTargets rot d₀ v))]
        have hpv_one_of_empty : bigDTargets rot d₀ v = ∅ → pbig rot d₀ v x = 1 := fun h => by
          rw [hpv_eq, h]; norm_num
        have hD_empty_of_not15 : ¬ IsBig15 rot d₀ x → bigDTargets rot d₀ v = ∅ := by
          intro hnot15
          rw [Finset.eq_empty_iff_forall_notMem]
          intro y hy
          obtain ⟨_, h16y, e, he_fst, he_snd, h56⟩ := (mem_bigDTargets_iff rot d₀ v y).mp hy
          exact hnot15 (big_cd rot hconn hdeg3 hnoprism hnoanti hrot heuler hface hpos h42
            hTx h16y h56 he_fst he_snd).1
        have hD_nonempty_info : (bigDTargets rot d₀ v).Nonempty →
            (bigDTargets rot d₀ v).card ≤ 1 ∧ curvature rot v = 1 / 30 := by
          rintro ⟨y, hy⟩
          obtain ⟨_, h16y, e, he_fst, he_snd, h56⟩ := (mem_bigDTargets_iff rot d₀ v y).mp hy
          obtain ⟨_, _, hKv, huniq⟩ := big_cd rot hconn hdeg3 hnoprism hnoanti hrot heuler hface hpos h42
            hTx h16y h56 he_fst he_snd
          rw [he_fst] at hKv
          refine ⟨?_, hKv⟩
          rw [Finset.card_le_one]
          intro y1 hy1 y2 hy2
          obtain ⟨_, h16_1, e1, h1f, h1s, h56_1⟩ := (mem_bigDTargets_iff rot d₀ v y1).mp hy1
          obtain ⟨_, h16_2, e2, h2f, h2s, h56_2⟩ := (mem_bigDTargets_iff rot d₀ v y2).mp hy2
          have he1 : e1 = e := huniq e1 (h1f.trans he_fst.symm) h56_1
          have he2 : e2 = e := huniq e2 (h2f.trans he_fst.symm) h56_2
          have hap : (rot y1).snd = (rot y2).snd := h1s.symm.trans (by rw [he1, ← he2]; exact h2s)
          exact big_c1_inj rot hconn hdeg3 hnoprism hnoanti hrot heuler hface hpos h42 h16_1.1 h16_2.1 hap
        have hge3 : pbig rot d₀ x.fst x * curvature rot x.fst +
            pbig rot d₀ (f x).fst x * curvature rot (f x).fst +
            pbig rot d₀ v x * curvature rot v ≤ cbig rot d₀ x := by
          have h3' := hcbig_ge x {v, x.fst, (f x).fst}
          rw [Finset.sum_insert (by simp [hv_ne1, hv_ne2]), Finset.sum_pair hfst_ne] at h3'
          linarith
        have hflR := bigT_flank_right rot hdeg3 hrot hface hpos h42 hTx
        have hflL := bigT_flank_left rot hdeg3 hrot hface hpos h42 hTx
        rcases hTx.2.2.1 with hx1 | hx5 | hx6 <;> rcases hcfx_156 with hfx1 | hfx5 | hfx6
        · -- (1, 1)
          have hnot15 : ¬ IsBig15 rot d₀ x := by
            rintro ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩; (change bigClass rot (f x) = 5 at h; omega); omega
          have hpv1 := hpv_one_of_empty (hD_empty_of_not15 hnot15)
          have h3a : faceSize rot (rot x).symm = 3 := (hflL.1 hx1).1
          have h3b : faceSize rot (rot (rot x).symm) = 3 := hd1_3
          have h3c : faceSize rot (rot (rot (rot x).symm)) = 3 := (hflR.2.1 hfx1).1
          have hKv : (1 : ℚ) / 30 ≤ curvature rot v :=
            curvature_ge_1_30_of_three_tris rot hdeg3 hrot hface hpos (rot x).symm h3a h3b h3c
              (fun d hd => bigT_apex_no_big_face rot hconn hdeg3 hnoprism hnoanti hrot heuler hface hpos h42 hTx hd)
          rw [if_pos (Or.inl hx1)] at hpx; rw [if_pos (Or.inl hfx1)] at hpfx
          rw [hpx, hpfx] at hw_eq hge3; rw [hpv1] at hge3; rw [hw_eq]; linarith
        · -- (1, 5)
          have hK5 := (hcurv_F0 (f x) hfxF0).2.2.2 hfx5
          rw [if_pos (Or.inl hx1)] at hpx
          rw [if_neg (show ¬ (bigClass rot (f x) = 1 ∨ bigClass rot (f x) = 3) by omega)] at hpfx
          have hpvK : (1 : ℚ) / 210 ≤ pbig rot d₀ v x * curvature rot v := by
            by_cases hDne : (bigDTargets rot d₀ v).Nonempty
            · obtain ⟨hcard1, hKv⟩ := hD_nonempty_info hDne
              have hScard : (insert x (bigDTargets rot d₀ v)).card ≤ 2 :=
                (Finset.card_insert_le x (bigDTargets rot d₀ v)).trans (by omega)
              have hSpos : (0 : ℚ) < ((insert x (bigDTargets rot d₀ v)).card : ℚ) := by
                exact_mod_cast Finset.card_pos.mpr (Finset.insert_nonempty _ _)
              have hge_half : (1 : ℚ) / 2 ≤ pbig rot d₀ v x := by
                rw [hpv_eq]; exact one_div_le_one_div_of_le hSpos (by exact_mod_cast hScard)
              rw [hKv]; linarith
            · rw [Finset.not_nonempty_iff_eq_empty] at hDne
              rw [hpv_one_of_empty hDne, one_mul]
              have h3a : faceSize rot (rot x).symm = 3 := (hflL.1 hx1).1
              have h3b : faceSize rot (rot (rot x).symm) = 3 := hd1_3
              have h5c : faceSize rot (rot (rot (rot x).symm)) = 5 := (hflR.2.2.1 hfx5).1
              exact curvature_ge_of_335 rot hdeg3 hrot hface hpos (rot x).symm h3a h3b (Or.inl h5c)
          rw [hpx, hpfx] at hw_eq hge3; rw [hw_eq]; linarith
        · -- (1, 6)
          have hnot15 : ¬ IsBig15 rot d₀ x := by
            rintro ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩; (change bigClass rot (f x) = 5 at h; omega); omega
          have hpv1 := hpv_one_of_empty (hD_empty_of_not15 hnot15)
          rw [if_pos (Or.inl hx1)] at hpx
          rw [if_neg (show ¬ (bigClass rot (f x) = 1 ∨ bigClass rot (f x) = 3) by omega)] at hpfx
          have h3a : faceSize rot (rot x).symm = 3 := (hflL.1 hx1).1
          have h3b : faceSize rot (rot (rot x).symm) = 3 := hd1_3
          have h6c : faceSize rot (rot (rot (rot x).symm)) = 6 := (hflR.2.2.2 hfx6).1
          rcases curvature_ge_of_336_ne_3356 rot hdeg3 hrot hface hpos (rot x).symm h3a h3b (Or.inl h6c) with
              ⟨_, h5_case, hKv30⟩ | hKv12
          · have h5_loc : faceSize rot (rot (rot (rot (rot x).symm))) = 5 := by
              rcases h5_case with h5a | h5b; omega; exact h5b
            set ev := rot (rot (rot x).symm)
            have hev_fst : ev.fst = v := by
              change (rot (rot (rot x).symm)).fst = (rot x).snd
              rw [rot_fst rot hrot, rot_fst rot hrot]; rfl
            have hev_56 : Is56Dart rot ev := Or.inr ⟨h6c, h5_loc⟩
            have hpwK := big_D_neighbor_contrib rot hconn hdeg3 hnoprism hnoanti hrot heuler hface hpos h42
              hx ⟨hTx, Or.inl ⟨hx1, hfx6⟩⟩ hev_fst hev_56
            have hdisj := big_56_disjoint_F0_c2 rot hdeg3 hrot hface hpos h42 (is56Dart_symm rot hev_56)
            have hw_ne_v : ev.snd ≠ v := by rw [← hev_fst]; exact (G.ne_of_adj ev.adj).symm
            have hw_ne1 : ev.snd ≠ x.fst := (hdisj.1 x ((mem_bigF0_iff rot d₀ x).mp hxF0)).symm
            have hw_ne2 : ev.snd ≠ (f x).fst := (hdisj.1 (f x) ((mem_bigF0_iff rot d₀ (f x)).mp hfxF0)).symm
            have hge4 : pbig rot d₀ x.fst x * curvature rot x.fst +
                pbig rot d₀ (f x).fst x * curvature rot (f x).fst +
                pbig rot d₀ v x * curvature rot v +
                pbig rot d₀ ev.snd x * curvature rot ev.snd ≤ cbig rot d₀ x := by
              have h4' := hcbig_ge x {ev.snd, v, x.fst, (f x).fst}
              rw [Finset.sum_insert (by simp [hw_ne_v, hw_ne1, hw_ne2]),
                Finset.sum_insert (by simp [hv_ne1, hv_ne2]), Finset.sum_pair hfst_ne] at h4'
              linarith
            change curvature rot v = 1 / 30 at hKv30
            rw [hpx, hpfx] at hw_eq hge4; rw [hpv1, hKv30] at hge4; rw [hw_eq]; linarith
          · change (1 : ℚ) / 12 ≤ curvature rot v at hKv12
            rw [hpx, hpfx] at hw_eq hge3; rw [hpv1] at hge3; rw [hw_eq]; linarith
        · -- (5, 1)
          have hK5 := (hcurv_F0 x hxF0).2.2.2 hx5
          rw [if_neg (show ¬ (bigClass rot x = 1 ∨ bigClass rot x = 3) by omega)] at hpx
          rw [if_pos (Or.inl hfx1)] at hpfx
          have hpvK : (1 : ℚ) / 210 ≤ pbig rot d₀ v x * curvature rot v := by
            by_cases hDne : (bigDTargets rot d₀ v).Nonempty
            · obtain ⟨hcard1, hKv⟩ := hD_nonempty_info hDne
              have hScard : (insert x (bigDTargets rot d₀ v)).card ≤ 2 :=
                (Finset.card_insert_le x (bigDTargets rot d₀ v)).trans (by omega)
              have hSpos : (0 : ℚ) < ((insert x (bigDTargets rot d₀ v)).card : ℚ) := by
                exact_mod_cast Finset.card_pos.mpr (Finset.insert_nonempty _ _)
              have hge_half : (1 : ℚ) / 2 ≤ pbig rot d₀ v x := by
                rw [hpv_eq]; exact one_div_le_one_div_of_le hSpos (by exact_mod_cast hScard)
              rw [hKv]; linarith
            · rw [Finset.not_nonempty_iff_eq_empty] at hDne
              rw [hpv_one_of_empty hDne, one_mul]
              have h5a : faceSize rot (rot x).symm = 5 := (hflL.2.1 hx5).1
              have h3b : faceSize rot d1 = 3 := hd1_3
              have h3c : faceSize rot (rot d1) = 3 := (hflR.2.1 hfx1).1
              have hinv_d1 : rot⁻¹ d1 = (rot x).symm := by apply rot.injective; rw [perm_apply_inv']; rfl
              have h5inv : faceSize rot (rot⁻¹ d1) = 5 := by rw [hinv_d1]; exact h5a
              rw [← hd1_fst]
              exact curvature_ge_of_335 rot hdeg3 hrot hface hpos d1 h3b h3c (Or.inr h5inv)
          rw [hpx, hpfx] at hw_eq hge3; rw [hw_eq]; linarith
        · -- (5, 5)
          have hK5x := (hcurv_F0 x hxF0).2.2.2 hx5
          have hK5fx := (hcurv_F0 (f x) hfxF0).2.2.2 hfx5
          rw [if_neg (show ¬ (bigClass rot x = 1 ∨ bigClass rot x = 3) by omega)] at hpx
          rw [if_neg (show ¬ (bigClass rot (f x) = 1 ∨ bigClass rot (f x) = 3) by omega)] at hpfx
          rw [hpx, hpfx] at hw_eq hge2; rw [hw_eq]; linarith
        · -- (5, 6)
          have hnot15 : ¬ IsBig15 rot d₀ x := by
            rintro ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩; omega; (change bigClass rot (f x) = 1 at h; omega)
          have hpv1 := hpv_one_of_empty (hD_empty_of_not15 hnot15)
          have hK5x := (hcurv_F0 x hxF0).2.2.2 hx5
          rw [if_neg (show ¬ (bigClass rot x = 1 ∨ bigClass rot x = 3) by omega)] at hpx
          rw [if_neg (show ¬ (bigClass rot (f x) = 1 ∨ bigClass rot (f x) = 3) by omega)] at hpfx
          have h5a : faceSize rot (rot x).symm = 5 := (hflL.2.1 hx5).1
          have h6c : faceSize rot (rot d1) = 6 := (hflR.2.2.2 hfx6).1
          have hinv_d1 : rot⁻¹ d1 = (rot x).symm := by apply rot.injective; rw [perm_apply_inv']; rfl
          have hKv : (1 : ℚ) / 30 ≤ curvature rot v := by
            rw [← hd1_fst]
            exact curvature_ge_of_356 rot hdeg3 hrot hface hpos d1 hd1_3
              (Or.inr (Or.inr (Or.inr ⟨h6c, by rw [hinv_d1]; exact h5a⟩)))
          rw [hpx, hpfx] at hw_eq hge3; rw [hpv1] at hge3; rw [hw_eq]; linarith
        · -- (6, 1)
          have hnot15 : ¬ IsBig15 rot d₀ x := by rintro ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> omega
          have hpv1 := hpv_one_of_empty (hD_empty_of_not15 hnot15)
          rw [if_neg (show ¬ (bigClass rot x = 1 ∨ bigClass rot x = 3) by omega)] at hpx
          rw [if_pos (Or.inl hfx1)] at hpfx
          have h6a : faceSize rot (rot x).symm = 6 := (hflL.2.2 hx6).1
          have h3c : faceSize rot (rot d1) = 3 := (hflR.2.1 hfx1).1
          have hinv_d1 : rot⁻¹ d1 = (rot x).symm := by apply rot.injective; rw [perm_apply_inv']; rfl
          have h6inv : faceSize rot (rot⁻¹ d1) = 6 := by rw [hinv_d1]; exact h6a
          rcases curvature_ge_of_336_ne_3356 rot hdeg3 hrot hface hpos d1 hd1_3 h3c (Or.inr h6inv) with
              ⟨hdegv4, h5_case, hKv30⟩ | hKv12
          · rw [hd1_fst] at hKv30
            have hrot4v : rot^[4] d1 = d1 := by have := rot_iterate_deg rot hrot d1; rw [hdegv4] at this; exact this
            have h3eq : rot (rot (rot d1)) = (rot x).symm := by
              apply rot.injective; change rot^[4] d1 = d1; exact hrot4v
            have h5_loc : faceSize rot (rot (rot d1)) = 5 := by
              rcases h5_case with h5a | h5b; exact h5a; rw [h3eq] at h5b; omega
            set ev := rot (rot d1)
            have hev_fst : ev.fst = v := by
              change (rot (rot d1)).fst = v; rw [rot_fst rot hrot, rot_fst rot hrot]; exact hd1_fst
            have hev_56 : Is56Dart rot ev := Or.inl ⟨h5_loc, by change faceSize rot (rot (rot (rot d1))) = 6; rw [h3eq]; exact h6a⟩
            have hpwK := big_D_neighbor_contrib rot hconn hdeg3 hnoprism hnoanti hrot heuler hface hpos h42
              hx ⟨hTx, Or.inr ⟨hx6, hfx1⟩⟩ hev_fst hev_56
            have hdisj := big_56_disjoint_F0_c2 rot hdeg3 hrot hface hpos h42 (is56Dart_symm rot hev_56)
            have hw_ne_v : ev.snd ≠ v := by rw [← hev_fst]; exact (G.ne_of_adj ev.adj).symm
            have hw_ne1 : ev.snd ≠ x.fst := (hdisj.1 x ((mem_bigF0_iff rot d₀ x).mp hxF0)).symm
            have hw_ne2 : ev.snd ≠ (f x).fst := (hdisj.1 (f x) ((mem_bigF0_iff rot d₀ (f x)).mp hfxF0)).symm
            have hge4 : pbig rot d₀ x.fst x * curvature rot x.fst +
                pbig rot d₀ (f x).fst x * curvature rot (f x).fst +
                pbig rot d₀ v x * curvature rot v +
                pbig rot d₀ ev.snd x * curvature rot ev.snd ≤ cbig rot d₀ x := by
              have h4' := hcbig_ge x {ev.snd, v, x.fst, (f x).fst}
              rw [Finset.sum_insert (by simp [hw_ne_v, hw_ne1, hw_ne2]),
                Finset.sum_insert (by simp [hv_ne1, hv_ne2]), Finset.sum_pair hfst_ne] at h4'
              linarith
            rw [hpx, hpfx] at hw_eq hge4; rw [hpv1, hKv30] at hge4; rw [hw_eq]; linarith
          · rw [hd1_fst] at hKv12; rw [hpx, hpfx] at hw_eq hge3; rw [hpv1] at hge3; rw [hw_eq]; linarith
        · -- (6, 5)
          have hnot15 : ¬ IsBig15 rot d₀ x := by rintro ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> omega
          have hpv1 := hpv_one_of_empty (hD_empty_of_not15 hnot15)
          have hK5fx := (hcurv_F0 (f x) hfxF0).2.2.2 hfx5
          rw [if_neg (show ¬ (bigClass rot x = 1 ∨ bigClass rot x = 3) by omega)] at hpx
          rw [if_neg (show ¬ (bigClass rot (f x) = 1 ∨ bigClass rot (f x) = 3) by omega)] at hpfx
          have h6a : faceSize rot (rot x).symm = 6 := (hflL.2.2 hx6).1
          have h5c : faceSize rot (rot d1) = 5 := (hflR.2.2.1 hfx5).1
          have hinv_d1 : rot⁻¹ d1 = (rot x).symm := by apply rot.injective; rw [perm_apply_inv']; rfl
          have hKv : (1 : ℚ) / 30 ≤ curvature rot v := by
            rw [← hd1_fst]
            exact curvature_ge_of_356 rot hdeg3 hrot hface hpos d1 hd1_3
              (Or.inr (Or.inr (Or.inl ⟨h5c, by rw [hinv_d1]; exact h6a⟩)))
          rw [hpx, hpfx] at hw_eq hge3; rw [hpv1] at hge3; rw [hw_eq]; linarith
        · -- (6, 6)
          have hnot15 : ¬ IsBig15 rot d₀ x := by rintro ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> omega
          have hpv1 := hpv_one_of_empty (hD_empty_of_not15 hnot15)
          rw [if_neg (show ¬ (bigClass rot x = 1 ∨ bigClass rot x = 3) by omega)] at hpx
          rw [if_neg (show ¬ (bigClass rot (f x) = 1 ∨ bigClass rot (f x) = 3) by omega)] at hpfx
          have h6a : faceSize rot (rot x).symm = 6 := (hflL.2.2 hx6).1
          have h6c : faceSize rot (rot d1) = 6 := (hflR.2.2.2 hfx6).1
          have hKv : curvature rot v = 1 / 6 := by
            change curvature rot (rot x).symm.fst = 1 / 6
            have hge := hdeg3 (rot x).symm.fst
            have hle := deg_le_five rot hface hpos (rot x).symm.fst
            have hcurv := hpos (rot x).symm.fst
            have h345 : Nat.card (G.neighborSet (rot x).symm.fst) = 3 ∨
                Nat.card (G.neighborSet (rot x).symm.fst) = 4 ∨
                Nat.card (G.neighborSet (rot x).symm.fst) = 5 := by omega
            have hrot_rxs : rot (rot x).symm = d1 := rfl
            rcases h345 with h3v | h4v | h5v
            · rw [curvature_deg3 rot hrot (rot x).symm h3v, h6a, hrot_rxs, hd1_3, h6c]; norm_num
            · exfalso
              rw [curvature_deg4 rot hrot (rot x).symm h4v, h6a, hrot_rxs, hd1_3, h6c] at hcurv
              have hle3 : (faceSize rot (rot (rot d1)) : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ :=
                inv_anti₀ (by norm_num) (by exact_mod_cast hface _)
              push_cast at hcurv; linarith
            · exfalso
              rw [curvature_deg5 rot hrot (rot x).symm h5v, h6a, hrot_rxs, hd1_3, h6c] at hcurv
              have hle3 : ∀ u : G.Dart, (faceSize rot u : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := fun u =>
                inv_anti₀ (by norm_num) (by exact_mod_cast hface u)
              have := hle3 (rot (rot d1)); have := hle3 (rot (rot (rot d1)))
              push_cast at hcurv; linarith
          rw [hpx, hpfx] at hw_eq hge3; rw [hpv1, hKv] at hge3; rw [hw_eq]; linarith
  have hFF_ne : (bigFF rot d₀).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum_wbig
    linarith
  have hstrict : ∑ x ∈ bigFF rot d₀, wbig rot d₀ x * ((1 : ℚ) / (N : ℚ) + 1 / 42) < ∑ x ∈ bigFF rot d₀, cbig rot d₀ x :=
    Finset.sum_lt_sum_of_nonempty hFF_ne hbig_main
  rw [← Finset.sum_mul, hsum_wbig] at hstrict
  have hN_ge42 : (42 : ℚ) ≤ (N : ℚ) := by exact_mod_cast h42
  have hmul : (N : ℚ) * ((1 : ℚ) / (N : ℚ) + 1 / 42) = 1 + (N : ℚ) / 42 := by
    field_simp
  linarith

end BigDischarging

end NoFaceGe42

end PCCBound

theorem OMA.solution :
    OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R1_H2_R1.H1 := by
  intro n G rot hconn hdeg3 hnp hrot heuler hface hpos d
  exact PCCBound.thm_faceSize_le_41 rot hconn hdeg3 (fun k hk => (hnp k hk).1)
    (fun k hk => (hnp k hk).2) hrot heuler hface hpos d
