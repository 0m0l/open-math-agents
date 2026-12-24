import OMAReductions.R_opg_what_is_the_largest_graph_of_positive_curvature_R1_H2_R1
import Mathlib

open scoped Classical
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

namespace PCCBound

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
end OrbitAndBigClose

section PureComputable
/-- Exact integer curvature numerator for a face-size list (all entries > 0). -/
def curvNum : List ℕ → ℤ
  | [a, b, c] => 2 * ((b : ℤ) * c + a * c + a * b) - (a : ℤ) * b * c
  | [a, b, c, d] =>
      (b : ℤ) * c * d + a * c * d + a * b * d + a * b * c - (a : ℤ) * b * c * d
  | [a, b, c, d, e] =>
      2 * ((b : ℤ) * c * d * e + a * c * d * e + a * b * d * e + a * b * c * e + a * b * c * d) -
        3 * (a : ℤ) * b * c * d * e
  | _ => 0

def curvDen : List ℕ → ℤ
  | [a, b, c] => 2 * (a : ℤ) * b * c
  | [a, b, c, d] => (a : ℤ) * b * c * d
  | [a, b, c, d, e] => 2 * (a : ℤ) * b * c * d * e
  | _ => 1

/-- Rational curvature of a face-size list. -/
def curvOfList (L : List ℕ) : ℚ :=
  1 - (L.length : ℚ) / 2 + (L.map (fun k : ℕ => (k : ℚ)⁻¹)).sum

lemma curvOfList_eq_div (L : List ℕ) (hlen : L.length = 3 ∨ L.length = 4 ∨ L.length = 5)
    (hpos : ∀ k ∈ L, 0 < k) :
    curvOfList L = (curvNum L : ℚ) / (curvDen L : ℚ) := by
  rcases hlen with h3 | h4 | h5
  · rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at h3 <;> try omega
    have ha : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos a (by simp)).ne'
    have hb : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos b (by simp)).ne'
    have hc : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos c (by simp)).ne'
    simp only [curvOfList, curvNum, curvDen, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    push_cast; field_simp; ring
  · rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at h4 <;> try omega
    have ha : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos a (by simp)).ne'
    have hb : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos b (by simp)).ne'
    have hc : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos c (by simp)).ne'
    have hd : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos d (by simp)).ne'
    simp only [curvOfList, curvNum, curvDen, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    push_cast; field_simp; ring
  · rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | _⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at h5 <;> try omega
    have ha : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos a (by simp)).ne'
    have hb : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos b (by simp)).ne'
    have hc : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos c (by simp)).ne'
    have hd : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos d (by simp)).ne'
    have he : (e : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos e (by simp)).ne'
    simp only [curvOfList, curvNum, curvDen, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    push_cast; field_simp; ring

lemma curvDen_pos (L : List ℕ) (hlen : L.length = 3 ∨ L.length = 4 ∨ L.length = 5)
    (hpos : ∀ k ∈ L, 0 < k) : (0 : ℤ) < curvDen L := by
  rcases hlen with h3 | h4 | h5
  · rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at h3 <;> try omega
    have ha : (0 : ℤ) < a := Nat.cast_pos.mpr (hpos a (by simp))
    have hb : (0 : ℤ) < b := Nat.cast_pos.mpr (hpos b (by simp))
    have hc : (0 : ℤ) < c := Nat.cast_pos.mpr (hpos c (by simp))
    simp only [curvDen]; positivity
  · rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at h4 <;> try omega
    have ha : (0 : ℤ) < a := Nat.cast_pos.mpr (hpos a (by simp))
    have hb : (0 : ℤ) < b := Nat.cast_pos.mpr (hpos b (by simp))
    have hc : (0 : ℤ) < c := Nat.cast_pos.mpr (hpos c (by simp))
    have hd : (0 : ℤ) < d := Nat.cast_pos.mpr (hpos d (by simp))
    simp only [curvDen]; positivity
  · rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | _⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at h5 <;> try omega
    have ha : (0 : ℤ) < a := Nat.cast_pos.mpr (hpos a (by simp))
    have hb : (0 : ℤ) < b := Nat.cast_pos.mpr (hpos b (by simp))
    have hc : (0 : ℤ) < c := Nat.cast_pos.mpr (hpos c (by simp))
    have hd : (0 : ℤ) < d := Nat.cast_pos.mpr (hpos d (by simp))
    have he : (0 : ℤ) < e := Nat.cast_pos.mpr (hpos e (by simp))
    simp only [curvDen]; positivity

def adm_3_3 : List (List ℕ) := (List.range' 3 39).map (fun c => [3, 3, c])
def adm_3_4 : List (List ℕ) := (List.range' 4 38).map (fun c => [3, 4, c])
def adm_3_5 : List (List ℕ) := (List.range' 5 37).map (fun c => [3, 5, c])
def adm_3_6 : List (List ℕ) := (List.range' 6 36).map (fun c => [3, 6, c])
def adm_3_7 : List (List ℕ) := (List.range' 7 35).map (fun c => [3, 7, c])
def adm_3_8 : List (List ℕ) := (List.range' 8 16).map (fun c => [3, 8, c])
def adm_3_9 : List (List ℕ) := (List.range' 9 9).map (fun c => [3, 9, c])
def adm_3_10 : List (List ℕ) := (List.range' 10 5).map (fun c => [3, 10, c])
def adm_3_11 : List (List ℕ) := [[3, 11, 11], [3, 11, 12], [3, 11, 13]]
def adm_4_4 : List (List ℕ) := (List.range' 4 38).map (fun c => [4, 4, c])
def adm_4_5 : List (List ℕ) := (List.range' 5 15).map (fun c => [4, 5, c])
def adm_4_67 : List (List ℕ) :=
  [[4, 6, 6], [4, 6, 7], [4, 6, 8], [4, 6, 9], [4, 6, 10], [4, 6, 11],
   [4, 7, 7], [4, 7, 8], [4, 7, 9],
   [5, 5, 5], [5, 5, 6], [5, 5, 7], [5, 5, 8], [5, 5, 9],
   [5, 6, 6], [5, 6, 7]]
def adm_d4_33 : List (List ℕ) := (List.range' 3 39).map (fun d => [3, 3, 3, d])
def adm_d4_345 : List (List ℕ) :=
  (List.range' 4 8).map (fun d => [3, 3, 4, d]) ++
  [[3, 3, 5, 5], [3, 3, 5, 6], [3, 3, 5, 7], [3, 4, 4, 4], [3, 4, 4, 5]]
def adm_d5 : List (List ℕ) := [[3, 3, 3, 3, 3], [3, 3, 3, 3, 4], [3, 3, 3, 3, 5]]

def admissibleChunks : List (List (List ℕ)) :=
  [adm_3_3, adm_3_4, adm_3_5, adm_3_6, adm_3_7, adm_3_8, adm_3_9, adm_3_10, adm_3_11,
   adm_4_4, adm_4_5, adm_4_67, adm_d4_33, adm_d4_345, adm_d5]

def admissible342 : List (List ℕ) := admissibleChunks.flatten

/-- Chunked universal Boolean test over `admissible342` (max recursion depth < 60). -/
def allAdm (p : List ℕ → Bool) : Bool :=
  admissibleChunks.all (fun ch => ch.all p)

lemma allAdm_sound {p : List ℕ → Bool} (h : allAdm p = true) {L : List ℕ}
    (hL : L ∈ admissible342) : p L = true := by
  unfold admissible342 at hL
  rw [List.mem_flatten] at hL
  obtain ⟨ch, hch, hLch⟩ := hL
  unfold allAdm at h
  rw [List.all_eq_true] at h
  have hch' := h ch hch
  rw [List.all_eq_true] at hch'
  exact hch' L hLch

lemma admissible342_len : (admissibleChunks.map List.length).sum = 342 := by decide

lemma admissible342_props :
    allAdm (fun L =>
      decide (L.length = 3 ∨ L.length = 4 ∨ L.length = 5) &&
      L.all (fun k => decide (3 ≤ k ∧ k ≤ 41)) &&
      decide (0 < curvNum L)) = true := by decide

private lemma mem_admissible342_of_chunk {ch : List (List ℕ)} {L : List ℕ}
    (hch : ch ∈ admissibleChunks) (hL : L ∈ ch) : L ∈ admissible342 :=
  List.mem_flatten.mpr ⟨ch, hch, hL⟩

private lemma mem_map_range' {f : ℕ → List ℕ} {s len x : ℕ}
    (h1 : s ≤ x) (h2 : x < s + len) : f x ∈ (List.range' s len).map f := by
  rw [List.mem_map]
  refine ⟨x, ?_, rfl⟩
  rw [List.mem_range']
  exact ⟨x - s, by omega, by omega⟩

private lemma inv_le_of_le {a b : ℕ} (hb : 0 < b) (h : b ≤ a) : (a : ℚ)⁻¹ ≤ (b : ℚ)⁻¹ :=
  inv_anti₀ (by exact_mod_cast hb) (by exact_mod_cast h)

/-- Any sorted list of length 3, 4, or 5 with entries in `[3, 41]` and positive curvature
belongs to `admissible342`. -/
lemma mem_admissible342_of_props (L : List ℕ)
    (hlen : L.length = 3 ∨ L.length = 4 ∨ L.length = 5)
    (hsort : L.Pairwise (· ≤ ·))
    (hbound : ∀ k ∈ L, 3 ≤ k ∧ k ≤ 41)
    (hpos : 0 < curvOfList L) : L ∈ admissible342 := by
  have hpos_k : ∀ k ∈ L, 0 < k := fun k hk => by have := (hbound k hk).1; omega
  have hnum_pos : (0 : ℤ) < curvNum L := by
    have heq := curvOfList_eq_div L hlen hpos_k
    have hden : (0 : ℚ) < (curvDen L : ℚ) := by exact_mod_cast curvDen_pos L hlen hpos_k
    rw [heq, div_pos_iff_of_pos_right hden] at hpos
    exact_mod_cast hpos
  rcases hlen with h3 | h4 | h5
  · rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at h3 <;> try omega
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hsort
    obtain ⟨⟨hab, _⟩, ⟨hbc, _⟩⟩ := hsort
    obtain ⟨ha1, ha2⟩ := hbound a (by simp)
    obtain ⟨hb1, hb2⟩ := hbound b (by simp)
    obtain ⟨hc1, hc2⟩ := hbound c (by simp)
    simp only [curvOfList, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero] at hpos
    simp only [curvNum] at hnum_pos
    have ha5 : a ≤ 5 := by
      by_contra h
      have h1 := inv_le_of_le (by omega : 0 < 6) (by omega : 6 ≤ a)
      have h2 := inv_le_of_le (by omega : 0 < 6) (by omega : 6 ≤ b)
      have h3' := inv_le_of_le (by omega : 0 < 6) (by omega : 6 ≤ c)
      push_cast at hpos; linarith
    have hb11 : b ≤ 11 := by
      by_contra h
      have h1 := inv_le_of_le (by omega : 0 < 3) ha1
      have h2 := inv_le_of_le (by omega : 0 < 12) (by omega : 12 ≤ b)
      have h3' := inv_le_of_le (by omega : 0 < 12) (by omega : 12 ≤ c)
      push_cast at hpos; linarith
    interval_cases a
    · interval_cases b
      · exact mem_admissible342_of_chunk (ch := adm_3_3) (by simp [admissibleChunks]) (mem_map_range' (by omega) (by omega))
      · exact mem_admissible342_of_chunk (ch := adm_3_4) (by simp [admissibleChunks]) (mem_map_range' (by omega) (by omega))
      · exact mem_admissible342_of_chunk (ch := adm_3_5) (by simp [admissibleChunks]) (mem_map_range' (by omega) (by omega))
      · exact mem_admissible342_of_chunk (ch := adm_3_6) (by simp [admissibleChunks]) (mem_map_range' (by omega) (by omega))
      · exact mem_admissible342_of_chunk (ch := adm_3_7) (by simp [admissibleChunks]) (mem_map_range' (by omega) (by omega))
      · have hc23 : c ≤ 23 := by omega
        exact mem_admissible342_of_chunk (ch := adm_3_8) (by simp [admissibleChunks]) (mem_map_range' (by omega) (by omega))
      · have hc17 : c ≤ 17 := by omega
        exact mem_admissible342_of_chunk (ch := adm_3_9) (by simp [admissibleChunks]) (mem_map_range' (by omega) (by omega))
      · have hc14 : c ≤ 14 := by omega
        exact mem_admissible342_of_chunk (ch := adm_3_10) (by simp [admissibleChunks]) (mem_map_range' (by omega) (by omega))
      · have hc13 : c ≤ 13 := by omega
        apply mem_admissible342_of_chunk (ch := adm_3_11) (by simp [admissibleChunks])
        interval_cases c <;> simp [adm_3_11]
    · have hb7 : b ≤ 7 := by
        by_contra h
        have h2 := inv_le_of_le (by omega : 0 < 8) (by omega : 8 ≤ b)
        have h3' := inv_le_of_le (by omega : 0 < 8) (by omega : 8 ≤ c)
        push_cast at hpos; linarith
      interval_cases b
      · exact mem_admissible342_of_chunk (ch := adm_4_4) (by simp [admissibleChunks]) (mem_map_range' (by omega) (by omega))
      · have hc19 : c ≤ 19 := by omega
        exact mem_admissible342_of_chunk (ch := adm_4_5) (by simp [admissibleChunks]) (mem_map_range' (by omega) (by omega))
      · have hc11 : c ≤ 11 := by omega
        apply mem_admissible342_of_chunk (ch := adm_4_67) (by simp [admissibleChunks])
        interval_cases c <;> simp [adm_4_67]
      · have hc9 : c ≤ 9 := by omega
        apply mem_admissible342_of_chunk (ch := adm_4_67) (by simp [admissibleChunks])
        interval_cases c <;> simp [adm_4_67]
    · have hb6 : b ≤ 6 := by
        by_contra h
        have h2 := inv_le_of_le (by omega : 0 < 7) (by omega : 7 ≤ b)
        have h3' := inv_le_of_le (by omega : 0 < 7) (by omega : 7 ≤ c)
        push_cast at hpos; linarith
      interval_cases b
      · have hc9 : c ≤ 9 := by omega
        apply mem_admissible342_of_chunk (ch := adm_4_67) (by simp [admissibleChunks])
        interval_cases c <;> simp [adm_4_67]
      · have hc7 : c ≤ 7 := by omega
        apply mem_admissible342_of_chunk (ch := adm_4_67) (by simp [admissibleChunks])
        interval_cases c <;> simp [adm_4_67]
  · rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at h4 <;> try omega
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hsort
    obtain ⟨⟨hab, _, _⟩, ⟨hbc, _⟩, ⟨hcd, _⟩⟩ := hsort
    obtain ⟨ha1, ha2⟩ := hbound a (by simp)
    obtain ⟨hb1, hb2⟩ := hbound b (by simp)
    obtain ⟨hc1, hc2⟩ := hbound c (by simp)
    obtain ⟨hd1, hd2⟩ := hbound d (by simp)
    simp only [curvOfList, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero] at hpos
    simp only [curvNum] at hnum_pos
    have ha3 : a = 3 := by
      by_contra h
      have h1 := inv_le_of_le (by omega : 0 < 4) (by omega : 4 ≤ a)
      have h2 := inv_le_of_le (by omega : 0 < 4) (by omega : 4 ≤ b)
      have h3' := inv_le_of_le (by omega : 0 < 4) (by omega : 4 ≤ c)
      have h4' := inv_le_of_le (by omega : 0 < 4) (by omega : 4 ≤ d)
      push_cast at hpos; linarith
    subst ha3
    have hb4 : b ≤ 4 := by
      by_contra h
      have h2 := inv_le_of_le (by omega : 0 < 5) (by omega : 5 ≤ b)
      have h3' := inv_le_of_le (by omega : 0 < 5) (by omega : 5 ≤ c)
      have h4' := inv_le_of_le (by omega : 0 < 5) (by omega : 5 ≤ d)
      push_cast at hpos; linarith
    have hc5 : c ≤ 5 := by
      by_contra h
      have h2 := inv_le_of_le (by omega : 0 < 3) hb1
      have h3' := inv_le_of_le (by omega : 0 < 6) (by omega : 6 ≤ c)
      have h4' := inv_le_of_le (by omega : 0 < 6) (by omega : 6 ≤ d)
      push_cast at hpos; linarith
    interval_cases b
    · interval_cases c
      · exact mem_admissible342_of_chunk (ch := adm_d4_33) (by simp [admissibleChunks]) (mem_map_range' (by omega) (by omega))
      · have hd11 : d ≤ 11 := by omega
        apply mem_admissible342_of_chunk (ch := adm_d4_345) (by simp [admissibleChunks])
        exact List.mem_append_left _ (mem_map_range' (by omega) (by omega))
      · have hd7 : d ≤ 7 := by omega
        apply mem_admissible342_of_chunk (ch := adm_d4_345) (by simp [admissibleChunks])
        apply List.mem_append_right
        interval_cases d <;> simp
    · have hc4 : c = 4 := by
        by_contra h
        have h3' := inv_le_of_le (by omega : 0 < 5) (by omega : 5 ≤ c)
        have h4' := inv_le_of_le (by omega : 0 < 5) (by omega : 5 ≤ d)
        push_cast at hpos; linarith
      subst hc4
      have hd5 : d ≤ 5 := by omega
      apply mem_admissible342_of_chunk (ch := adm_d4_345) (by simp [admissibleChunks])
      apply List.mem_append_right
      interval_cases d <;> simp
  · rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | _⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at h5 <;> try omega
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hsort
    obtain ⟨⟨hab, _, _, _⟩, ⟨hbc, _, _⟩, ⟨hcd, _⟩, ⟨hde, _⟩⟩ := hsort
    obtain ⟨ha1, ha2⟩ := hbound a (by simp)
    obtain ⟨hb1, hb2⟩ := hbound b (by simp)
    obtain ⟨hc1, hc2⟩ := hbound c (by simp)
    obtain ⟨hd1, hd2⟩ := hbound d (by simp)
    obtain ⟨he1, he2⟩ := hbound e (by simp)
    simp only [curvOfList, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero] at hpos
    simp only [curvNum] at hnum_pos
    have hd3 : d = 3 := by
      by_contra h
      have h1 := inv_le_of_le (by omega : 0 < 3) ha1
      have h2 := inv_le_of_le (by omega : 0 < 3) hb1
      have h3' := inv_le_of_le (by omega : 0 < 3) hc1
      have h4' := inv_le_of_le (by omega : 0 < 4) (by omega : 4 ≤ d)
      have h5' := inv_le_of_le (by omega : 0 < 4) (by omega : 4 ≤ e)
      push_cast at hpos; linarith
    have ha3 : a = 3 := by omega
    have hb3 : b = 3 := by omega
    have hc3 : c = 3 := by omega
    subst ha3 hb3 hc3 hd3
    have he5 : e ≤ 5 := by omega
    apply mem_admissible342_of_chunk (ch := adm_d5) (by simp [admissibleChunks])
    interval_cases e <;> simp [adm_d5]

def isDfaceType (L : List ℕ) : Bool :=
  L == [5, 6, 7] || L == [3, 3, 5, 7]

def isA5Type (L : List ℕ) : Bool :=
  match L with
  | [4, 5, a] => decide (14 ≤ a ∧ a ≤ 19)
  | _ => false

def isS5Type (L : List ℕ) : Bool :=
  L == [4, 4, 5] || L == [3, 4, 4, 5] || isA5Type L

private lemma allAdm_curv105_iff :
    allAdm (fun L =>
      decide ((curvNum L * 105 = curvDen L ∧ 5 ∈ L) ↔ isDfaceType L = true) &&
      decide ((curvNum L * 105 = curvDen L ∧ L.length = 4) ↔ L = [3, 3, 5, 7])) = true := by
  decide
end PureComputable


section OnGraph

open Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Finset of all darts starting at vertex `v`. -/
noncomputable def dartsAt (G : SimpleGraph (Fin n)) (v : Fin n) : Finset G.Dart :=
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  Finset.univ.filter (fun d : G.Dart => d.fst = v)

/-- Finset of all darts lying on face `F`. -/
noncomputable def dartsOfFace (rot : Equiv.Perm G.Dart) (F : Face rot) : Finset G.Dart :=
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  Finset.univ.filter (fun d : G.Dart => faceOf rot d = F)

/-- Canonical face size on the quotient type `Face rot`. -/
noncomputable def faceSizeOf (rot : Equiv.Perm G.Dart) : Face rot → ℕ :=
  Quot.lift (faceSize rot) (fun _ _ h => faceSize_congr rot ((faceOf_eq_iff rot _ _).mpr h))

lemma faceSizeOf_faceOf (rot : Equiv.Perm G.Dart) (d : G.Dart) :
    faceSizeOf rot (faceOf rot d) = faceSize rot d := rfl

/-- Sorted face-size vector `vtype(v)` of a vertex `v`. -/
noncomputable def vtype (rot : Equiv.Perm G.Dart) (v : Fin n) : List ℕ :=
  ((dartsAt G v).val.map (faceSize rot)).sort (· ≤ ·)

lemma mem_dartsAt_iff (v : Fin n) (d : G.Dart) : d ∈ dartsAt G v ↔ d.fst = v := by
  unfold dartsAt; simp

lemma mem_dartsOfFace_iff (rot : Equiv.Perm G.Dart) (F : Face rot) (d : G.Dart) :
    d ∈ dartsOfFace rot F ↔ faceOf rot d = F := by
  unfold dartsOfFace; simp

lemma card_dartsAt (v : Fin n) : (dartsAt G v).card = Nat.card (G.neighborSet v) := by
  unfold dartsAt
  convert card_darts_fst_eq_card_neighborSet (G := G) v

lemma vtype_length (rot : Equiv.Perm G.Dart) (v : Fin n) :
    (vtype rot v).length = Nat.card (G.neighborSet v) := by
  unfold vtype
  rw [Multiset.length_sort, Multiset.card_map]
  exact card_dartsAt v

lemma vtype_sorted (rot : Equiv.Perm G.Dart) (v : Fin n) :
    (vtype rot v).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort _ _

lemma mem_vtype_iff (rot : Equiv.Perm G.Dart) (v : Fin n) (k : ℕ) :
    k ∈ vtype rot v ↔ ∃ d : G.Dart, d.fst = v ∧ faceSize rot d = k := by
  unfold vtype
  rw [Multiset.mem_sort, Multiset.mem_map]
  simp only [Finset.mem_val, mem_dartsAt_iff]

lemma count_vtype (rot : Equiv.Perm G.Dart) (v : Fin n) (k : ℕ) :
    (vtype rot v).count k = ((dartsAt G v).filter (fun d => faceSize rot d = k)).card := by
  unfold vtype
  have h1 : ((((dartsAt G v).val.map (faceSize rot)).sort (· ≤ ·)) : Multiset ℕ) =
      (dartsAt G v).val.map (faceSize rot) := Multiset.sort_eq _ _
  have h2 : (((dartsAt G v).val.map (faceSize rot)).sort (· ≤ ·)).count k =
      Multiset.count k ((dartsAt G v).val.map (faceSize rot)) := by
    rw [← Multiset.coe_count, h1]
  rw [h2, Multiset.count_eq_card_filter_eq]
  have h3 : Multiset.filter (fun x => k = x) (Multiset.map (faceSize rot) (dartsAt G v).val) =
      Multiset.map (faceSize rot) (Multiset.filter (fun d => faceSize rot d = k) (dartsAt G v).val) := by
    rw [Multiset.filter_map]
    congr 1
    exact Multiset.filter_congr (fun d _ => eq_comm)
  rw [h3, Multiset.card_map]
  rfl

lemma sum_dartsAt_of_faceSize (rot : Equiv.Perm G.Dart) (v : Fin n) (g : ℕ → ℚ) :
    ∑ d ∈ dartsAt G v, g (faceSize rot d) = ((vtype rot v).map g).sum := by
  unfold vtype
  have hcoe : ((((dartsAt G v).val.map (faceSize rot)).sort (· ≤ ·)) : Multiset ℕ) =
      (dartsAt G v).val.map (faceSize rot) := Multiset.sort_eq _ _
  calc ∑ d ∈ dartsAt G v, g (faceSize rot d)
      = (((dartsAt G v).val.map (faceSize rot)).map g).sum := by
          rw [Finset.sum_eq_multiset_sum, Multiset.map_map]; rfl
    _ = (((((dartsAt G v).val.map (faceSize rot)).sort (· ≤ ·)) : Multiset ℕ).map g).sum := by
          rw [hcoe]
    _ = ((((dartsAt G v).val.map (faceSize rot)).sort (· ≤ ·)).map g).sum := by
          rw [Multiset.map_coe, Multiset.sum_coe]

lemma curvature_eq_curvOfList (rot : Equiv.Perm G.Dart) (v : Fin n) :
    curvature rot v = curvOfList (vtype rot v) := by
  unfold curvature curvOfList
  rw [vtype_length]
  congr 1
  have h1 : ∑ d ∈ dartsAt G v, (faceSize rot d : ℚ)⁻¹ =
      ((vtype rot v).map (fun k : ℕ => (k : ℚ)⁻¹)).sum :=
    sum_dartsAt_of_faceSize rot v (fun k => (k : ℚ)⁻¹)
  rw [← h1]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext d; simp [dartsAt]

theorem vtype_mem_admissible342 (rot : Equiv.Perm G.Dart)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (h41 : ∀ d : G.Dart, faceSize rot d ≤ 41)
    (hpos : ∀ v : Fin n, 0 < curvature rot v) (v : Fin n) :
    vtype rot v ∈ admissible342 := by
  apply mem_admissible342_of_props
  · rw [vtype_length]
    have h1 := hdeg3 v; have h2 := deg_le_five rot hface hpos v; omega
  · exact vtype_sorted rot v
  · intro k hk
    obtain ⟨d, _, rfl⟩ := (mem_vtype_iff rot v k).mp hk
    exact ⟨hface d, h41 d⟩
  · rw [← curvature_eq_curvOfList]; exact hpos v

noncomputable instance instFiniteFace (rot : Equiv.Perm G.Dart) : Finite (Face rot) :=
  Finite.of_surjective (faceOf rot) Quot.mk_surjective

noncomputable instance instFintypeFace (rot : Equiv.Perm G.Dart) : Fintype (Face rot) :=
  Fintype.ofFinite (Face rot)

noncomputable def oppf (rot : Equiv.Perm G.Dart) (t : G.Dart) : Face rot :=
  faceOf rot (faceSuccessor rot t).symm

lemma rot_ne_self (rot : Equiv.Perm G.Dart)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (d : G.Dart) : rot d ≠ d := by
  intro heq
  have h1 : rot^[1] d = rot^[0] d := by simpa using heq
  have hd3 := hdeg3 d.fst
  have := rot_iterate_inj rot hrot d (by omega) (by omega) h1
  omega

lemma rot_two_ne_self (rot : Equiv.Perm G.Dart)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (d : G.Dart) : rot (rot d) ≠ d := by
  intro heq
  have h1 : rot^[2] d = rot^[0] d := by simpa using heq
  have hd3 := hdeg3 d.fst
  have := rot_iterate_inj rot hrot d (by omega) (by omega) h1
  omega

/-- `rot.symm (faceSuccessor rot d) = d.symm` for every dart `d`. -/
lemma rot_symm_faceSuccessor (rot : Equiv.Perm G.Dart) (d : G.Dart) :
    rot.symm (faceSuccessor rot d) = d.symm :=
  perm_inv_apply rot d.symm

lemma faceSize_rot_symm_faceSuccessor (rot : Equiv.Perm G.Dart) (d : G.Dart) :
    faceSize rot (rot.symm (faceSuccessor rot d)) = faceSize rot (rot d) := by
  rw [rot_symm_faceSuccessor, faceSize_rot_eq_symm]

lemma rot_symm_eq_symm_faceSuccessor_symm (rot : Equiv.Perm G.Dart) (d : G.Dart) :
    ((faceSuccessor rot).symm d).symm = rot.symm d := by
  have h1 : rot ((faceSuccessor rot).symm d).symm = d := perm_apply_inv (faceSuccessor rot) d
  calc ((faceSuccessor rot).symm d).symm
      = rot.symm (rot ((faceSuccessor rot).symm d).symm) := (perm_inv_apply rot _).symm
    _ = rot.symm d := congrArg rot.symm h1

lemma faceSize_rot_faceSuccessor_symm (rot : Equiv.Perm G.Dart) (d : G.Dart) :
    faceSize rot (rot ((faceSuccessor rot).symm d)) = faceSize rot (rot.symm d) := by
  rw [faceSize_rot_eq_symm, rot_symm_eq_symm_faceSuccessor_symm]

lemma faceSuccessor_symm_fst (rot : Equiv.Perm G.Dart) (d : G.Dart) :
    ((faceSuccessor rot).symm d).fst = (rot.symm d).snd := by
  have h := congrArg (fun x : G.Dart => x.snd) (rot_symm_eq_symm_faceSuccessor_symm rot d)
  simpa using h

lemma rot_symm_fst (rot : Equiv.Perm G.Dart)
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
    (rot.symm d).fst = d.fst := by
  have := rot_fst rot hrot (rot.symm d)
  rw [perm_apply_inv] at this; exact this.symm

lemma rot_ne_rot_symm (rot : Equiv.Perm G.Dart)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
    rot d ≠ rot.symm d := by
  intro h; apply rot_two_ne_self rot hdeg3 hrot (rot.symm d)
  rw [perm_apply_inv, h]

lemma rot_symm_ne_self (rot : Equiv.Perm G.Dart)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
    rot.symm d ≠ d := by
  intro h; apply rot_ne_self rot hdeg3 hrot d
  calc rot d = rot (rot.symm d) := by rw [h]
    _ = d := perm_apply_inv rot d

lemma mem_vtype_rot (rot : Equiv.Perm G.Dart)
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
    faceSize rot (rot d) ∈ vtype rot d.fst :=
  (mem_vtype_iff rot d.fst _).mpr ⟨rot d, rot_fst rot hrot d, rfl⟩

lemma mem_vtype_rot_symm (rot : Equiv.Perm G.Dart)
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
    faceSize rot (rot.symm d) ∈ vtype rot d.fst :=
  (mem_vtype_iff rot d.fst _).mpr ⟨rot.symm d, rot_symm_fst rot hrot d, rfl⟩

lemma count_vtype_ge_two_of_rot_and_rot_symm (rot : Equiv.Perm G.Dart)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) {k : ℕ}
    (h1 : faceSize rot (rot d) = k) (h2 : faceSize rot (rot.symm d) = k) :
    2 ≤ (vtype rot d.fst).count k := by
  rw [count_vtype]
  have hsub : ({rot d, rot.symm d} : Finset G.Dart) ⊆
      (dartsAt G d.fst).filter (fun e => faceSize rot e = k) := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨(mem_dartsAt_iff _ _).mpr (rot_fst rot hrot d), h1⟩
    · exact Finset.mem_filter.mpr ⟨(mem_dartsAt_iff _ _).mpr (rot_symm_fst rot hrot d), h2⟩
  have hcard : ({rot d, rot.symm d} : Finset G.Dart).card = 2 :=
    Finset.card_pair (rot_ne_rot_symm rot hdeg3 hrot d)
  linarith [Finset.card_le_card hsub]

private lemma list_perm_two {x y a b : ℕ} (h : [x, y].Perm [a, b]) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have hx : x ∈ [a, b] := h.subset (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · left; refine ⟨rfl, ?_⟩
    have h1 : [y].Perm [b] := (List.perm_cons x).mp h
    simpa using h1.subset (by simp : y ∈ [y])
  · right; refine ⟨rfl, ?_⟩
    have h1 : [x, y].Perm [x, a] := h.trans (List.Perm.swap x a [])
    have h2 : [y].Perm [a] := (List.perm_cons x).mp h1
    simpa using h2.subset (by simp : y ∈ [y])

private lemma list_perm_three {x y z a b c : ℕ} (h : [x, y, z].Perm [a, b, c]) :
    (x = a ∧ ((y = b ∧ z = c) ∨ (y = c ∧ z = b))) ∨
    (x = b ∧ ((y = a ∧ z = c) ∨ (y = c ∧ z = a))) ∨
    (x = c ∧ ((y = a ∧ z = b) ∨ (y = b ∧ z = a))) := by
  have hx : x ∈ [a, b, c] := h.subset (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · left; exact ⟨rfl, list_perm_two ((List.perm_cons x).mp h)⟩
  · right; left
    have h1 : [x, y, z].Perm [x, a, c] := h.trans (List.Perm.swap x a [c])
    exact ⟨rfl, list_perm_two ((List.perm_cons x).mp h1)⟩
  · right; right
    have h1 : [a, b, x].Perm [x, a, b] :=
      (List.Perm.cons a (List.Perm.swap x b [])).trans (List.Perm.swap x a [b])
    exact ⟨rfl, list_perm_two ((List.perm_cons x).mp (h.trans h1))⟩

/-- At a degree-3 vertex `vtype d.fst = [a, b, N]` (with `d` of size `N`),
the adjacent face sizes `{faceSize (rot d), faceSize (rot.symm d)}` are `{a, b}`. -/
lemma rot_and_rot_symm_of_deg3 (rot : Equiv.Perm G.Dart)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    {d : G.Dart} {a b c : ℕ} (hL : vtype rot d.fst = [a, b, c]) :
    (faceSize rot d = a ∧ ((faceSize rot (rot d) = b ∧ faceSize rot (rot.symm d) = c) ∨
      (faceSize rot (rot d) = c ∧ faceSize rot (rot.symm d) = b))) ∨
    (faceSize rot d = b ∧ ((faceSize rot (rot d) = a ∧ faceSize rot (rot.symm d) = c) ∨
      (faceSize rot (rot d) = c ∧ faceSize rot (rot.symm d) = a))) ∨
    (faceSize rot d = c ∧ ((faceSize rot (rot d) = a ∧ faceSize rot (rot.symm d) = b) ∨
      (faceSize rot (rot d) = b ∧ faceSize rot (rot.symm d) = a))) := by
  have hdeg : (dartsAt G d.fst).card = 3 := by
    rw [card_dartsAt, ← vtype_length rot d.fst, hL]; rfl
  have hsub : ({d, rot d, rot.symm d} : Finset G.Dart) ⊆ dartsAt G d.fst := by
    intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact (mem_dartsAt_iff _ _).mpr rfl
    · exact (mem_dartsAt_iff _ _).mpr (rot_fst rot hrot d)
    · exact (mem_dartsAt_iff _ _).mpr (rot_symm_fst rot hrot d)
  have hne1 : d ≠ rot d := (rot_ne_self rot hdeg3 hrot d).symm
  have hne2 : d ≠ rot.symm d := (rot_symm_ne_self rot hdeg3 hrot d).symm
  have hne3 : rot d ≠ rot.symm d := rot_ne_rot_symm rot hdeg3 hrot d
  have hcard3 : ({d, rot d, rot.symm d} : Finset G.Dart).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne3]
  have heq : dartsAt G d.fst = {d, rot d, rot.symm d} :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hms : (dartsAt G d.fst).val.map (faceSize rot) =
      ({faceSize rot d, faceSize rot (rot d), faceSize rot (rot.symm d)} : Multiset ℕ) := by
    rw [heq]; simp [hne1, hne2, hne3]
  have hms2 : (dartsAt G d.fst).val.map (faceSize rot) = ([a, b, c] : Multiset ℕ) := by
    have hsort : (((dartsAt G d.fst).val.map (faceSize rot)).sort (· ≤ ·) : Multiset ℕ) =
        (dartsAt G d.fst).val.map (faceSize rot) := Multiset.sort_eq _ _
    change ((vtype rot d.fst : Multiset ℕ)) = _ at hsort
    rw [hL] at hsort; exact hsort.symm
  have hperm : [faceSize rot d, faceSize rot (rot d), faceSize rot (rot.symm d)].Perm [a, b, c] := by
    rw [← Multiset.coe_eq_coe]
    have hcoe : (([faceSize rot d, faceSize rot (rot d), faceSize rot (rot.symm d)] : List ℕ) : Multiset ℕ) =
        ({faceSize rot d, faceSize rot (rot d), faceSize rot (rot.symm d)} : Multiset ℕ) := rfl
    rw [hcoe, ← hms, hms2]
  exact list_perm_three hperm

/-- Cardinality of `dartsOfFace rot F` equals `faceSizeOf rot F`. -/
lemma card_dartsOfFace (rot : Equiv.Perm G.Dart) (F : Face rot) :
    (dartsOfFace rot F).card = faceSizeOf rot F := by
  induction F using Quot.ind with
  | _ d₀ =>
    change (dartsOfFace rot (faceOf rot d₀)).card = faceSize rot d₀
    rw [faceSize_eq_card_filter rot d₀]
    unfold dartsOfFace
    congr 1; ext d; simp

lemma faceOf_faceSuccessor_symm (rot : Equiv.Perm G.Dart) (d : G.Dart) :
    faceOf rot ((faceSuccessor rot).symm d) = faceOf rot d := by
  have h := faceOf_faceSuccessor rot ((faceSuccessor rot).symm d)
  rw [perm_apply_inv] at h; exact h.symm

lemma mem_dartsOfFace_faceSuccessor (rot : Equiv.Perm G.Dart) (F : Face rot) {d : G.Dart}
    (hd : d ∈ dartsOfFace rot F) : faceSuccessor rot d ∈ dartsOfFace rot F := by
  rw [mem_dartsOfFace_iff] at hd ⊢
  rw [faceOf_faceSuccessor, hd]

lemma mem_dartsOfFace_faceSuccessor_symm (rot : Equiv.Perm G.Dart) (F : Face rot) {d : G.Dart}
    (hd : d ∈ dartsOfFace rot F) : (faceSuccessor rot).symm d ∈ dartsOfFace rot F := by
  rw [mem_dartsOfFace_iff] at hd ⊢
  rw [faceOf_faceSuccessor_symm, hd]

lemma faceSuccessor_iterate_inj (rot : Equiv.Perm G.Dart) (d₀ : G.Dart) {i j : ℕ}
    (hi : i < faceSize rot d₀) (hj : j < faceSize rot d₀)
    (heq : (faceSuccessor rot)^[i] d₀ = (faceSuccessor rot)^[j] d₀) : i = j := by
  rw [faceSize_eq_minimalPeriod] at hi hj
  exact (Function.iterate_injOn_Iio_minimalPeriod (f := faceSuccessor rot) (x := d₀))
    hi hj heq

/-- Universal edge-pairing parity lemma on any face `F`. -/
lemma card_endpoints_eq_two_mul_edges (rot : Equiv.Perm G.Dart) (F : Face rot) (P : ℕ → Prop)
    [DecidablePred (fun d => P (faceSize rot (rot d)) ∨ P (faceSize rot (rot.symm d)))]
    (hdisj : ∀ d ∈ dartsOfFace rot F, ¬(P (faceSize rot (rot d)) ∧ P (faceSize rot (rot.symm d)))) :
    ((dartsOfFace rot F).filter (fun d => P (faceSize rot (rot d)) ∨ P (faceSize rot (rot.symm d)))).card =
      2 * ((dartsOfFace rot F).filter (fun d => P (faceSize rot (rot d)))).card := by
  set L := (dartsOfFace rot F).filter (fun d => P (faceSize rot (rot d)))
  set V := (dartsOfFace rot F).filter (fun d => P (faceSize rot (rot d)) ∨ P (faceSize rot (rot.symm d)))
  have himg_eq : L.image (faceSuccessor rot) =
      (dartsOfFace rot F).filter (fun d => P (faceSize rot (rot.symm d))) := by
    ext d; simp only [Finset.mem_image, Finset.mem_filter, L]
    constructor
    · rintro ⟨e, ⟨heF, heP⟩, rfl⟩
      refine ⟨mem_dartsOfFace_faceSuccessor rot F heF, ?_⟩
      rwa [faceSize_rot_symm_faceSuccessor]
    · rintro ⟨hdF, hdP⟩
      refine ⟨(faceSuccessor rot).symm d, ⟨mem_dartsOfFace_faceSuccessor_symm rot F hdF, ?_⟩,
        perm_apply_inv (faceSuccessor rot) d⟩
      rwa [faceSize_rot_faceSuccessor_symm]
  have hV_eq : V = L ∪ L.image (faceSuccessor rot) := by
    rw [himg_eq]; ext d; simp [V, L, and_or_left]
  have hdisj_sets : Disjoint L (L.image (faceSuccessor rot)) := by
    rw [himg_eq, Finset.disjoint_left]
    intro d hd1 hd2
    obtain ⟨hdF, h1⟩ := Finset.mem_filter.mp hd1
    obtain ⟨_, h2⟩ := Finset.mem_filter.mp hd2
    exact hdisj d hdF ⟨h1, h2⟩
  rw [hV_eq, Finset.card_union_of_disjoint hdisj_sets,
    Finset.card_image_of_injective L (faceSuccessor rot).injective]
  omega

lemma deg4_rot_props (rot : Equiv.Perm G.Dart)
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    {d : G.Dart} (hdeg4 : (vtype rot d.fst).length = 4) :
    rot (rot (rot d)) = rot.symm d ∧
    rot.symm (rot.symm d) = rot (rot d) ∧
    rot (rot d) ≠ d ∧ rot (rot d) ≠ rot d ∧ rot (rot d) ≠ rot.symm d ∧
    [faceSize rot d, faceSize rot (rot d), faceSize rot (rot (rot d)), faceSize rot (rot.symm d)].Perm
      (vtype rot d.fst) := by
  have hd4 : Nat.card (G.neighborSet d.fst) = 4 := by rw [← vtype_length, hdeg4]
  have hcyc : rot^[4] d = d := by have h := rot_iterate_deg rot hrot d; rw [hd4] at h; exact h
  have h3 : rot (rot (rot d)) = rot.symm d := by
    calc rot (rot (rot d)) = rot.symm (rot (rot (rot (rot d)))) := (perm_inv_apply rot _).symm
      _ = rot.symm d := congrArg rot.symm hcyc
  have h2s : rot.symm (rot.symm d) = rot (rot d) := by
    calc rot.symm (rot.symm d) = rot.symm (rot (rot (rot d))) := by rw [← h3]
      _ = rot (rot d) := perm_inv_apply rot _
  have hinj : ∀ {i j : ℕ}, i < 4 → j < 4 → rot^[i] d = rot^[j] d → i = j := fun hi hj h =>
    rot_iterate_inj rot hrot d (by omega) (by omega) h
  have h20 : rot (rot d) ≠ d := fun h => by have := hinj (i := 2) (j := 0) (by omega) (by omega) h; omega
  have h21 : rot (rot d) ≠ rot d := fun h => by have := hinj (i := 2) (j := 1) (by omega) (by omega) h; omega
  have h23 : rot (rot d) ≠ rot.symm d := fun h => by
    rw [← h3] at h; have := hinj (i := 2) (j := 3) (by omega) (by omega) h; omega
  have h01 : d ≠ rot d := fun h => by have := hinj (i := 0) (j := 1) (by omega) (by omega) h; omega
  have h03 : d ≠ rot.symm d := fun h => by
    rw [← h3] at h; have := hinj (i := 0) (j := 3) (by omega) (by omega) h; omega
  have h13 : rot d ≠ rot.symm d := fun h => by
    rw [← h3] at h; have := hinj (i := 1) (j := 3) (by omega) (by omega) h; omega
  have hsub : ({d, rot d, rot (rot d), rot.symm d} : Finset G.Dart) ⊆ dartsAt G d.fst := by
    intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact (mem_dartsAt_iff _ _).mpr rfl
    · exact (mem_dartsAt_iff _ _).mpr (rot_fst rot hrot d)
    · exact (mem_dartsAt_iff _ _).mpr (by rw [rot_fst rot hrot, rot_fst rot hrot])
    · exact (mem_dartsAt_iff _ _).mpr (rot_symm_fst rot hrot d)
  have hcard : ({d, rot d, rot (rot d), rot.symm d} : Finset G.Dart).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h20.symm, h03]),
      Finset.card_insert_of_notMem (by simp [h21.symm, h13]), Finset.card_pair h23]
  have heq : dartsAt G d.fst = {d, rot d, rot (rot d), rot.symm d} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [card_dartsAt, hd4, hcard])).symm
  have hms : (dartsAt G d.fst).val.map (faceSize rot) =
      ({faceSize rot d, faceSize rot (rot d), faceSize rot (rot (rot d)), faceSize rot (rot.symm d)} : Multiset ℕ) := by
    rw [heq]; simp [h01, h20.symm, h03, h21.symm, h13, h23]
  have hsort : ((vtype rot d.fst : Multiset ℕ)) = (dartsAt G d.fst).val.map (faceSize rot) :=
    Multiset.sort_eq _ _
  have hperm : [faceSize rot d, faceSize rot (rot d), faceSize rot (rot (rot d)), faceSize rot (rot.symm d)].Perm
      (vtype rot d.fst) := by
    rw [← Multiset.coe_eq_coe, hsort, hms]; rfl
  exact ⟨h3, h2s, h20, h21, h23, hperm⟩

/-- Triangle apex dart `t = f (rot d)` across an outgoing `(3, |F|)` edge `d` on face `F`. -/
lemma triApex11 (rot : Equiv.Perm G.Dart) {F : Face rot} {d : G.Dart}
    (hdF : d ∈ dartsOfFace rot F) (h3 : faceSize rot (rot d) = 3) :
    let t := faceSuccessor rot (rot d)
    faceSize rot t = 3 ∧
    oppf rot t = F ∧
    faceSuccessor rot t = d.symm ∧
    rot.symm t = (rot d).symm ∧
    faceOf rot (rot.symm t) = faceOf rot (rot (rot d)) ∧
    faceSize rot (rot.symm t) = faceSize rot (rot (rot d)) ∧
    t.symm = rot.symm (rot.symm (faceSuccessor rot d)) ∧
    faceOf rot (rot t) = faceOf rot (rot.symm (rot.symm (faceSuccessor rot d))) ∧
    faceSize rot (rot t) = faceSize rot (rot.symm (rot.symm (faceSuccessor rot d))) := by
  intro t
  have ht3 : faceSize rot t = 3 := by rw [faceSize_faceSuccessor, h3]
  have hft : faceSuccessor rot t = d.symm := by
    have hcyc := faceSuccessor_iterate_faceSize rot d.symm
    have hsz : faceSize rot d.symm = 3 := by rw [← faceSize_rot_eq_symm, h3]
    have hfs : faceSuccessor rot d.symm = rot d := by
      change rot d.symm.symm = rot d; rw [SimpleGraph.Dart.symm_symm]
    rw [hsz, Function.iterate_succ_apply, hfs, Function.iterate_succ_apply'] at hcyc
    simpa [t] using hcyc
  have hopp : oppf rot t = F := by
    unfold oppf; rw [hft, SimpleGraph.Dart.symm_symm]
    exact (mem_dartsOfFace_iff rot F d).mp hdF
  have hrs : rot.symm t = (rot d).symm := rot_symm_faceSuccessor rot (rot d)
  have hfrs : faceOf rot (rot.symm t) = faceOf rot (rot (rot d)) := by
    rw [hrs, ← faceOf_rot_eq_symm]
  have hsrs : faceSize rot (rot.symm t) = faceSize rot (rot (rot d)) := by
    rw [hrs, ← faceSize_rot_eq_symm]
  have hts : t.symm = rot.symm (rot.symm (faceSuccessor rot d)) := by
    have h1 : rot t.symm = rot.symm (faceSuccessor rot d) := by
      rw [rot_symm_faceSuccessor]; exact hft
    calc t.symm = rot.symm (rot t.symm) := (perm_inv_apply rot _).symm
      _ = rot.symm (rot.symm (faceSuccessor rot d)) := congrArg rot.symm h1
  have hfr : faceOf rot (rot t) = faceOf rot (rot.symm (rot.symm (faceSuccessor rot d))) := by
    rw [faceOf_rot_eq_symm, hts]
  have hsr : faceSize rot (rot t) = faceSize rot (rot.symm (rot.symm (faceSuccessor rot d))) := by
    rw [faceSize_rot_eq_symm, hts]
  exact ⟨ht3, hopp, hft, hrs, hfrs, hsrs, hts, hfr, hsr⟩

private lemma curv_eq_105_iff (rot : Equiv.Perm G.Dart)
    (hadm : ∀ v : Fin n, vtype rot v ∈ admissible342) (v : Fin n) :
    curvature rot v = 1 / 105 ↔ curvNum (vtype rot v) * 105 = curvDen (vtype rot v) := by
  have hp := allAdm_sound admissible342_props (hadm v)
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hp
  have hpos_k : ∀ k ∈ vtype rot v, 0 < k := fun k hk => by have := hp.1.2 k hk; omega
  have hden_pos : (0 : ℤ) < curvDen (vtype rot v) := curvDen_pos _ hp.1.1 hpos_k
  have hdenQ : (curvDen (vtype rot v) : ℚ) ≠ 0 := by exact_mod_cast hden_pos.ne'
  rw [curvature_eq_curvOfList, curvOfList_eq_div _ hp.1.1 hpos_k]
  constructor
  · intro h
    have hQ : (curvNum (vtype rot v) : ℚ) * 105 = (curvDen (vtype rot v) : ℚ) := by
      field_simp at h; linarith
    exact_mod_cast hQ
  · intro h
    have hQ : (curvNum (vtype rot v) : ℚ) * 105 = (curvDen (vtype rot v) : ℚ) := by exact_mod_cast h
    field_simp; linarith

private lemma dface_iff_curv105_and_5 (rot : Equiv.Perm G.Dart)
    (hadm : ∀ v : Fin n, vtype rot v ∈ admissible342) (v : Fin n) :
    (curvature rot v = 1 / 105 ∧ ∃ d : G.Dart, d.fst = v ∧ faceSize rot d = 5) ↔
      isDfaceType (vtype rot v) = true := by
  have h := allAdm_sound allAdm_curv105_iff (hadm v)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [curv_eq_105_iff rot hadm v, ← h.1]
  constructor
  · rintro ⟨hc, d, hdv, hd5⟩
    exact ⟨hc, (mem_vtype_iff rot v 5).mpr ⟨d, hdv, hd5⟩⟩
  · rintro ⟨hc, h5⟩
    obtain ⟨d, hdv, hd5⟩ := (mem_vtype_iff rot v 5).mp h5
    exact ⟨hc, d, hdv, hd5⟩

private lemma vtype_3357_iff_curv105_deg4 (rot : Equiv.Perm G.Dart)
    (hadm : ∀ v : Fin n, vtype rot v ∈ admissible342) (v : Fin n) :
    (curvature rot v = 1 / 105 ∧ Nat.card (G.neighborSet v) = 4) ↔
      vtype rot v = [3, 3, 5, 7] := by
  have h := allAdm_sound allAdm_curv105_iff (hadm v)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [curv_eq_105_iff rot hadm v, ← vtype_length rot v]
  exact h.2

end OnGraph



private abbrev DischUnivProp : Prop :=
  ∀ (m : ℕ) (H : SimpleGraph (Fin m)) (r : Equiv.Perm H.Dart),
    (∀ v, 3 ≤ Nat.card (H.neighborSet v)) →
    (∀ d e, r.SameCycle d e ↔ d.fst = e.fst) →
    m + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card H.edgeSet + 2 →
    (∀ d, 3 ≤ faceSize r d ∧ faceSize r d ≤ 41) → (∀ v, 0 < curvature r v) →
    m ≤ 210 ∧ (m = 210 → ∀ v, curvature r v = 1 / 105 ∧ ∃ d : H.Dart, d.fst = v ∧ faceSize r d = 5)

private abbrev Red209Prop {n : ℕ} {G : SimpleGraph (Fin n)} (rot : Equiv.Perm G.Dart) : Prop :=
  ∀ {d : G.Dart}, vtype rot d.fst = [3, 3, 5, 7] →
    faceSize rot d = 3 →
    ((faceSize rot (rot d) = 5 ∧ faceSize rot (rot.symm d) = 7) ∨
     (faceSize rot (rot d) = 7 ∧ faceSize rot (rot.symm d) = 5)) →
    let d₁ := faceSuccessor rot d
    let d₂ := faceSuccessor rot d₁
    let t' := faceSuccessor rot (rot d₁)
    vtype rot d₁.fst = [3, 3, 5, 7] ∧
    faceSize rot (rot d₁) = 3 ∧
    vtype rot d₂.fst = [3, 3, 5, 7] ∧
    vtype rot t'.fst = [3, 3, 5, 7]

private abbrev Pent209Prop {n : ℕ} {G : SimpleGraph (Fin n)} (rot : Equiv.Perm G.Dart) : Prop :=
  ∀ d e : G.Dart, faceSize rot d = 5 → (faceSuccessor rot).SameCycle d e →
    isDfaceType (vtype rot d.fst) = true → isDfaceType (vtype rot e.fst) = true




section Step5Endgame

open Classical

/-! ### Part 5A: Ruling out `n = 210` (`sec:209`) -/

section RuleOut210

variable {n : ℕ} {G : SimpleGraph (Fin n)}

private lemma vtype_eq_3357_of_mem_3 (rot : Equiv.Perm G.Dart)
    (hdf : ∀ v : Fin n, isDfaceType (vtype rot v) = true)
    {d : G.Dart} (h3 : faceSize rot d = 3) :
    vtype rot d.fst = [3, 3, 5, 7] := by
  have h := hdf d.fst
  simp only [isDfaceType, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h567 | h3357
  · exfalso
    have hm : 3 ∈ vtype rot d.fst := (mem_vtype_iff rot d.fst 3).mpr ⟨d, rfl, h3⟩
    rw [h567] at hm; simp at hm
  · exact h3357

private lemma vtype_eq_567_of_mem_6 (rot : Equiv.Perm G.Dart)
    (hdf : ∀ v : Fin n, isDfaceType (vtype rot v) = true)
    {d : G.Dart} (h6 : faceSize rot d = 6) :
    vtype rot d.fst = [5, 6, 7] := by
  have h := hdf d.fst
  simp only [isDfaceType, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h567 | h3357
  · exact h567
  · exfalso
    have hm : 6 ∈ vtype rot d.fst := (mem_vtype_iff rot d.fst 6).mpr ⟨d, rfl, h6⟩
    rw [h3357] at hm; simp at hm

/-- If every vertex is `dface` (`[5,6,7]` or `[3,3,5,7]`), the three outer faces of any triangle
are a permutation of `[3, 5, 7]`. -/
private lemma tri_outer_perm_210 (rot : Equiv.Perm G.Dart)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (hdf : ∀ v : Fin n, isDfaceType (vtype rot v) = true)
    {d : G.Dart} (hd3 : faceSize rot d = 3) :
    [faceSize rot (rot d), faceSize rot (rot (faceSuccessor rot d)),
      faceSize rot (rot (faceSuccessor rot (faceSuccessor rot d)))].Perm [3, 5, 7] := by
  set d₁ := faceSuccessor rot d
  set d₂ := faceSuccessor rot d₁
  have hd1_3 : faceSize rot d₁ = 3 := by rw [faceSize_faceSuccessor, hd3]
  have hd2_3 : faceSize rot d₂ = 3 := by rw [faceSize_faceSuccessor, hd1_3]
  have hfd2 : faceSuccessor rot d₂ = d := by
    have hcyc := faceSuccessor_iterate_faceSize rot d; rw [hd3] at hcyc
    simpa [d₁, d₂, Function.iterate_succ_apply'] using hcyc
  have hL0 := vtype_eq_3357_of_mem_3 rot hdf hd3
  have hL1 := vtype_eq_3357_of_mem_3 rot hdf hd1_3
  have hL2 := vtype_eq_3357_of_mem_3 rot hdf hd2_3
  have hmem : ∀ {x : G.Dart}, vtype rot x.fst = [3, 3, 5, 7] →
      faceSize rot (rot x) = 3 ∨ faceSize rot (rot x) = 5 ∨ faceSize rot (rot x) = 7 := by
    intro x hLx
    have hm := mem_vtype_rot rot hrot x
    rw [hLx] at hm; simp at hm; rcases hm with h | h | h <;> omega
  have hne_adj : ∀ {x : G.Dart}, faceSize rot x = 3 → vtype rot x.fst = [3, 3, 5, 7] →
      faceSize rot (rot x) ≠ faceSize rot (rot.symm x) := by
    intro x hx3 hLx heq
    have hm := hmem hLx
    rcases hm with h3 | h5 | h7
    · have hc3 : 3 ≤ (vtype rot x.fst).count 3 := by
        rw [count_vtype]
        have hsub : ({x, rot x, rot.symm x} : Finset G.Dart) ⊆
            (dartsAt G x.fst).filter (fun e => faceSize rot e = 3) := by
          intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨(mem_dartsAt_iff _ _).mpr rfl, hx3⟩
          · exact Finset.mem_filter.mpr ⟨(mem_dartsAt_iff _ _).mpr (rot_fst rot hrot x), h3⟩
          · exact Finset.mem_filter.mpr ⟨(mem_dartsAt_iff _ _).mpr (rot_symm_fst rot hrot x), heq.symm.trans h3⟩
        have hcard : ({x, rot x, rot.symm x} : Finset G.Dart).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [(rot_ne_self rot hdeg3 hrot x).symm, (rot_symm_ne_self rot hdeg3 hrot x).symm]),
            Finset.card_pair (rot_ne_rot_symm rot hdeg3 hrot x)]
        linarith [Finset.card_le_card hsub]
      rw [hLx] at hc3; simp at hc3
    · have hc5 := count_vtype_ge_two_of_rot_and_rot_symm rot hdeg3 hrot x h5 (heq.symm.trans h5)
      rw [hLx] at hc5; simp at hc5
    · have hc7 := count_vtype_ge_two_of_rot_and_rot_symm rot hdeg3 hrot x h7 (heq.symm.trans h7)
      rw [hLx] at hc7; simp at hc7
  have hs0 := hmem hL0; have hs1 := hmem hL1; have hs2 := hmem hL2
  have h01 : faceSize rot (rot d) ≠ faceSize rot (rot d₁) := by
    have h := hne_adj hd1_3 hL1; rw [faceSize_rot_symm_faceSuccessor] at h; exact h.symm
  have h12 : faceSize rot (rot d₁) ≠ faceSize rot (rot d₂) := by
    have h := hne_adj hd2_3 hL2; rw [faceSize_rot_symm_faceSuccessor] at h; exact h.symm
  have h20 : faceSize rot (rot d₂) ≠ faceSize rot (rot d) := by
    have h := hne_adj hd3 hL0
    have hl : faceSize rot (rot.symm d) = faceSize rot (rot d₂) := by
      rw [← hfd2, faceSize_rot_symm_faceSuccessor]
    rw [hl] at h; exact h.symm
  rcases hs0 with h0 | h0 | h0 <;> rcases hs1 with h1 | h1 | h1 <;> rcases hs2 with h2 | h2 | h2
  all_goals first | omega | (rw [h0, h1, h2]; done) | (rw [h0, h1, h2]; decide)

/-- Every hexagon in a 210-vertex `dface`-graph has 3 `(5, 6)` edges and 3 `(6, 7)` edges. -/
private lemma hex_counts_210 (rot : Equiv.Perm G.Dart)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (hdf : ∀ v : Fin n, isDfaceType (vtype rot v) = true)
    {F : Face rot} (hF6 : faceSizeOf rot F = 6) :
    ((dartsOfFace rot F).filter (fun d => faceSize rot (rot d) = 5)).card = 3 ∧
    ((dartsOfFace rot F).filter (fun d => faceSize rot (rot d) = 7)).card = 3 := by
  have hall567 : ∀ d ∈ dartsOfFace rot F, vtype rot d.fst = [5, 6, 7] := fun d hd =>
    vtype_eq_567_of_mem_6 rot hdf (by rw [← faceSizeOf_faceOf, (mem_dartsOfFace_iff rot F d).mp hd, hF6])
  have hflanks : ∀ d ∈ dartsOfFace rot F,
      (faceSize rot (rot d) = 5 ∧ faceSize rot (rot.symm d) = 7) ∨
      (faceSize rot (rot d) = 7 ∧ faceSize rot (rot.symm d) = 5) := by
    intro d hd
    have hd6 : faceSize rot d = 6 := by rw [← faceSizeOf_faceOf, (mem_dartsOfFace_iff rot F d).mp hd, hF6]
    have hr := rot_and_rot_symm_of_deg3 rot hdeg3 hrot (hall567 d hd)
    rcases hr with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> [omega; exact h; omega]
  have h5 : ((dartsOfFace rot F).filter (fun d => faceSize rot (rot d) = 5)).card = 3 := by
    let P5 : ℕ → Prop := fun k => k = 5
    have hdisj : ∀ d ∈ dartsOfFace rot F, ¬(P5 (faceSize rot (rot d)) ∧ P5 (faceSize rot (rot.symm d))) := by
      intro d hd ⟨h1, h2⟩; rcases hflanks d hd with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
    have hfilt : (dartsOfFace rot F).filter (fun d => P5 (faceSize rot (rot d)) ∨ P5 (faceSize rot (rot.symm d))) =
        dartsOfFace rot F := by
      refine Finset.filter_true_of_mem fun d hd => ?_
      rcases hflanks d hd with ⟨h, _⟩ | ⟨_, h⟩ <;> [left; right] <;> exact h
    have he := card_endpoints_eq_two_mul_edges rot F P5 hdisj
    rw [hfilt, card_dartsOfFace, hF6] at he
    have he' : 6 = 2 * ((dartsOfFace rot F).filter (fun d => faceSize rot (rot d) = 5)).card := by
      convert he using 3; ext d; simp [P5]
    omega
  have h7 : ((dartsOfFace rot F).filter (fun d => faceSize rot (rot d) = 7)).card = 3 := by
    let P7 : ℕ → Prop := fun k => k = 7
    have hdisj : ∀ d ∈ dartsOfFace rot F, ¬(P7 (faceSize rot (rot d)) ∧ P7 (faceSize rot (rot.symm d))) := by
      intro d hd ⟨h1, h2⟩; rcases hflanks d hd with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
    have hfilt : (dartsOfFace rot F).filter (fun d => P7 (faceSize rot (rot d)) ∨ P7 (faceSize rot (rot.symm d))) =
        dartsOfFace rot F := by
      refine Finset.filter_true_of_mem fun d hd => ?_
      rcases hflanks d hd with ⟨_, h⟩ | ⟨h, _⟩ <;> [right; left] <;> exact h
    have he := card_endpoints_eq_two_mul_edges rot F P7 hdisj
    rw [hfilt, card_dartsOfFace, hF6] at he
    have he' : 6 = 2 * ((dartsOfFace rot F).filter (fun d => faceSize rot (rot d) = 7)).card := by
      convert he using 3; ext d; simp [P7]
    omega
  exact ⟨h5, h7⟩

/-- Every pentagon in a 210-vertex `dface`-graph has 1 `(5, 6)` edge, 2 `(5, 7)` edges,
and every `(5, 7)` edge has one `[3, 3, 5, 7]` endpoint and one `[5, 6, 7]` endpoint. -/
private lemma pent_struct_210 (rot : Equiv.Perm G.Dart)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (hdf : ∀ v : Fin n, isDfaceType (vtype rot v) = true)
    {F : Face rot} (hF5 : faceSizeOf rot F = 5) :
    ((dartsOfFace rot F).filter (fun d => faceSize rot (rot d) = 6)).card = 1 ∧
    ((dartsOfFace rot F).filter (fun d => faceSize rot (rot d) = 7)).card = 2 ∧
    (∀ d ∈ dartsOfFace rot F, faceSize rot (rot d) = 7 →
      (vtype rot d.fst = [3, 3, 5, 7] ∧ vtype rot (faceSuccessor rot d).fst = [5, 6, 7]) ∨
      (vtype rot d.fst = [5, 6, 7] ∧ vtype rot (faceSuccessor rot d).fst = [3, 3, 5, 7])) := by
  -- Step 1: `P7` parity gives a pinch dart `d₀` on `F` with `rot d₀ = 3` and `rot.symm d₀ = 3`!
  have hex_d0 : ∃ d₀ ∈ dartsOfFace rot F,
      faceSize rot (rot d₀) = 3 ∧ faceSize rot (rot.symm d₀) = 3 := by
    let P7 : ℕ → Prop := fun k => k = 7
    have hdisj : ∀ d ∈ dartsOfFace rot F, ¬(P7 (faceSize rot (rot d)) ∧ P7 (faceSize rot (rot.symm d))) := by
      intro d _ ⟨h1, h2⟩
      have hc := count_vtype_ge_two_of_rot_and_rot_symm rot hdeg3 hrot d h1 h2
      have h := hdf d.fst; simp only [isDfaceType, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h | h <;> (rw [h] at hc; simp at hc)
    have he := card_endpoints_eq_two_mul_edges rot F P7 hdisj
    by_contra hnone; push Not at hnone
    have hfilt : (dartsOfFace rot F).filter (fun d => P7 (faceSize rot (rot d)) ∨ P7 (faceSize rot (rot.symm d))) =
        dartsOfFace rot F := by
      refine Finset.filter_true_of_mem fun d hd => ?_
      have hd5 : faceSize rot d = 5 := by rw [← faceSizeOf_faceOf, (mem_dartsOfFace_iff rot F d).mp hd, hF5]
      have h := hdf d.fst; simp only [isDfaceType, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h567 | h3357
      · have hr := rot_and_rot_symm_of_deg3 rot hdeg3 hrot h567
        rcases hr with ⟨_, ⟨_, h2⟩ | ⟨h1, _⟩⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · right; exact h2
        · left; exact h1
        · omega
        · omega
      · have hp := (deg4_rot_props rot hrot (by rw [h3357]; rfl)).2.2.2.2.2
        rw [h3357, hd5] at hp
        have hne33 := hnone d hd
        have hs := hp.sum_eq; simp at hs
        have h1m : faceSize rot (rot d) ∈ [3, 3, 5, 7] := hp.subset (by simp)
        have h2m : faceSize rot (rot (rot d)) ∈ [3, 3, 5, 7] := hp.subset (by simp)
        have h3m : faceSize rot (rot.symm d) ∈ [3, 3, 5, 7] := hp.subset (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1m h2m h3m
        have hc5 : (vtype rot d.fst).count 5 = 1 := by rw [h3357]; rfl
        have hr_ne5 : faceSize rot (rot d) ≠ 5 := fun h5 => by
          have : 2 ≤ (vtype rot d.fst).count 5 := by
            rw [count_vtype]
            have hsub : ({d, rot d} : Finset G.Dart) ⊆ (dartsAt G d.fst).filter (fun e => faceSize rot e = 5) := by
              intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨(mem_dartsAt_iff _ _).mpr rfl, hd5⟩
              · exact Finset.mem_filter.mpr ⟨(mem_dartsAt_iff _ _).mpr (rot_fst rot hrot d), h5⟩
            linarith [Finset.card_le_card hsub, Finset.card_pair (rot_ne_self rot hdeg3 hrot d).symm]
          omega
        have hl_ne5 : faceSize rot (rot.symm d) ≠ 5 := fun h5 => by
          have : 2 ≤ (vtype rot d.fst).count 5 := by
            rw [count_vtype]
            have hsub : ({d, rot.symm d} : Finset G.Dart) ⊆ (dartsAt G d.fst).filter (fun e => faceSize rot e = 5) := by
              intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨(mem_dartsAt_iff _ _).mpr rfl, hd5⟩
              · exact Finset.mem_filter.mpr ⟨(mem_dartsAt_iff _ _).mpr (rot_symm_fst rot hrot d), h5⟩
            linarith [Finset.card_le_card hsub, Finset.card_pair (rot_symm_ne_self rot hdeg3 hrot d).symm]
          omega
        rcases h1m with h1 | h1 | h1 | h1 <;> rcases h3m with h3 | h3 | h3 | h3
        all_goals (try exact absurd h1 hr_ne5)
        all_goals (try exact absurd h3 hl_ne5)
        all_goals (try exact absurd h3 (hne33 h1))
        · right; exact h3
        · right; exact h3
        · left; exact h1
        · left; exact h1
        · left; exact h1
    rw [hfilt, card_dartsOfFace, hF5] at he; omega
  obtain ⟨d₀, hd0F, hr0_3, hl0_3⟩ := hex_d0
  set d₁ := faceSuccessor rot d₀
  set d₂ := faceSuccessor rot d₁
  set d₃ := faceSuccessor rot d₂
  set d₄ := faceSuccessor rot d₃
  have hd0_5 : faceSize rot d₀ = 5 := by rw [← faceSizeOf_faceOf, (mem_dartsOfFace_iff rot F d₀).mp hd0F, hF5]
  have hd1F : d₁ ∈ dartsOfFace rot F := mem_dartsOfFace_faceSuccessor rot F hd0F
  have hd2F : d₂ ∈ dartsOfFace rot F := mem_dartsOfFace_faceSuccessor rot F hd1F
  have hd3F : d₃ ∈ dartsOfFace rot F := mem_dartsOfFace_faceSuccessor rot F hd2F
  have hd4F : d₄ ∈ dartsOfFace rot F := mem_dartsOfFace_faceSuccessor rot F hd3F
  have hd1_5 : faceSize rot d₁ = 5 := by rw [faceSize_faceSuccessor, hd0_5]
  have hd2_5 : faceSize rot d₂ = 5 := by rw [faceSize_faceSuccessor, hd1_5]
  have hd3_5 : faceSize rot d₃ = 5 := by rw [faceSize_faceSuccessor, hd2_5]
  have hd4_5 : faceSize rot d₄ = 5 := by rw [faceSize_faceSuccessor, hd3_5]
  have hfd4 : faceSuccessor rot d₄ = d₀ := by
    have hcyc := faceSuccessor_iterate_faceSize rot d₀; rw [hd0_5] at hcyc
    simpa [d₁, d₂, d₃, d₄, Function.iterate_succ_apply'] using hcyc
  -- Exact outer face sizes around `F`: `(3, 7, 6, 7, 3)`!
  have hL0 : vtype rot d₀.fst = [3, 3, 5, 7] := by
    have h := vtype_eq_3357_of_mem_3 rot hdf hr0_3; rwa [rot_fst rot hrot] at h
  have hrr0_7 : faceSize rot (rot (rot d₀)) = 7 := by
    have hp := (deg4_rot_props rot hrot (by rw [hL0]; rfl)).2.2.2.2.2
    rw [hL0, hd0_5, hr0_3, hl0_3] at hp; have hs := hp.sum_eq; simp at hs; omega
  have hl1_3 : faceSize rot (rot.symm d₁) = 3 := by rw [faceSize_rot_symm_faceSuccessor, hr0_3]
  have hL1 : vtype rot d₁.fst = [3, 3, 5, 7] := by
    have h := vtype_eq_3357_of_mem_3 rot hdf hl1_3; rwa [rot_symm_fst rot hrot] at h
  have hrr1_3 : faceSize rot (rot (rot d₁)) = 3 := by
    have htri := triApex11 rot hd0F hr0_3
    have hperm := tri_outer_perm_210 rot hdeg3 hrot hdf hr0_3
    have hfd_t : faceSuccessor rot (faceSuccessor rot (rot d₀)) = d₀.symm := htri.2.2.1
    have hrt_d0s : faceSize rot (rot d₀.symm) = 5 := hd1_5
    rw [hfd_t, hrt_d0s, hrr0_7] at hperm
    have hs := hperm.sum_eq; simp at hs
    have hrt1 : faceSize rot (rot (faceSuccessor rot (rot d₀))) = 3 := by omega
    rw [htri.2.2.2.2.2.2.2.2, (deg4_rot_props rot hrot (by rw [hL1]; rfl)).2.1] at hrt1
    exact hrt1
  have hr1_7 : faceSize rot (rot d₁) = 7 := by
    have hp := (deg4_rot_props rot hrot (by rw [hL1]; rfl)).2.2.2.2.2
    rw [hL1, hd1_5, hrr1_3, hl1_3] at hp; have hs := hp.sum_eq; simp at hs; omega
  have hr4_3 : faceSize rot (rot d₄) = 3 := by
    rw [← faceSize_rot_symm_faceSuccessor, hfd4]; exact hl0_3
  have hL4 : vtype rot d₄.fst = [3, 3, 5, 7] := by
    have h := vtype_eq_3357_of_mem_3 rot hdf hr4_3; rwa [rot_fst rot hrot] at h
  have hrr4_3 : faceSize rot (rot (rot d₄)) = 3 := by
    have htri := triApex11 rot hd4F hr4_3
    have hperm := tri_outer_perm_210 rot hdeg3 hrot hdf hr4_3
    have hfd_t : faceSuccessor rot (faceSuccessor rot (rot d₄)) = d₄.symm := htri.2.2.1
    have hrt_d4s : faceSize rot (rot d₄.symm) = 5 := by change faceSize rot (faceSuccessor rot d₄) = 5; rw [hfd4]; exact hd0_5
    have hrt4 : faceSize rot (rot (faceSuccessor rot (rot d₄))) = 7 := by
      rw [htri.2.2.2.2.2.2.2.2, hfd4, (deg4_rot_props rot hrot (by rw [hL0]; rfl)).2.1, hrr0_7]
    rw [hfd_t, hrt_d4s, hrt4] at hperm
    have hs := hperm.sum_eq; simp at hs; omega
  have hl4_7 : faceSize rot (rot.symm d₄) = 7 := by
    have hp := (deg4_rot_props rot hrot (by rw [hL4]; rfl)).2.2.2.2.2
    rw [hL4, hd4_5, hr4_3, hrr4_3] at hp; have hs := hp.sum_eq; simp at hs; omega
  have hr3_7 : faceSize rot (rot d₃) = 7 := by rw [← faceSize_rot_symm_faceSuccessor]; exact hl4_7
  have hl2_7 : faceSize rot (rot.symm d₂) = 7 := by rw [faceSize_rot_symm_faceSuccessor, hr1_7]
  -- Now prove `faceSize rot (rot d₂) = 6`!
  have hr2_6 : faceSize rot (rot d₂) = 6 := by
    have hm : faceSize rot (rot d₂) = 3 ∨ faceSize rot (rot d₂) = 5 ∨ faceSize rot (rot d₂) = 6 ∨ faceSize rot (rot d₂) = 7 := by
      have hm' := mem_vtype_rot rot hrot d₂
      have h := hdf d₂.fst; simp only [isDfaceType, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h | h <;> (rw [h] at hm'; simp at hm'; omega)
    rcases hm with h3 | h5 | h6 | h7
    · exfalso
      have hL2 : vtype rot d₂.fst = [3, 3, 5, 7] := by
        have h := vtype_eq_3357_of_mem_3 rot hdf h3; rwa [rot_fst rot hrot] at h
      have hrr2_3 : faceSize rot (rot (rot d₂)) = 3 := by
        have hp := (deg4_rot_props rot hrot (by rw [hL2]; rfl)).2.2.2.2.2
        rw [hL2, hd2_5, h3, hl2_7] at hp; have hs := hp.sum_eq; simp at hs; omega
      have hl3_3 : faceSize rot (rot.symm d₃) = 3 := by rw [faceSize_rot_symm_faceSuccessor, h3]
      have hL3 : vtype rot d₃.fst = [3, 3, 5, 7] := by
        have h := vtype_eq_3357_of_mem_3 rot hdf hl3_3; rwa [rot_symm_fst rot hrot] at h
      have hrr3_3 : faceSize rot (rot (rot d₃)) = 3 := by
        have hp := (deg4_rot_props rot hrot (by rw [hL3]; rfl)).2.2.2.2.2
        rw [hL3, hd3_5, hr3_7, hl3_3] at hp; have hs := hp.sum_eq; simp at hs; omega
      have htri := triApex11 rot hd2F h3
      have hperm := tri_outer_perm_210 rot hdeg3 hrot hdf h3
      have hrt2 : faceSize rot (rot (faceSuccessor rot (rot d₂))) = 3 := by
        rw [htri.2.2.2.2.2.2.2.2, (deg4_rot_props rot hrot (by rw [hL3]; rfl)).2.1, hrr3_3]
      rw [hrr2_3, hrt2] at hperm
      have hc3 := hperm.count_eq (a := 3); simp at hc3
    · exfalso
      have h5c : 2 ≤ (vtype rot d₂.fst).count 5 := by
        rw [count_vtype]
        have hsub : ({d₂, rot d₂} : Finset G.Dart) ⊆ (dartsAt G d₂.fst).filter (fun e => faceSize rot e = 5) := by
          intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨(mem_dartsAt_iff _ _).mpr rfl, hd2_5⟩
          · exact Finset.mem_filter.mpr ⟨(mem_dartsAt_iff _ _).mpr (rot_fst rot hrot d₂), h5⟩
        linarith [Finset.card_le_card hsub, Finset.card_pair (rot_ne_self rot hdeg3 hrot d₂).symm]
      have h := hdf d₂.fst; simp only [isDfaceType, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h | h <;> (rw [h] at h5c; simp at h5c)
    · exact h6
    · exfalso
      have hc7 := count_vtype_ge_two_of_rot_and_rot_symm rot hdeg3 hrot d₂ h7 hl2_7
      have h := hdf d₂.fst; simp only [isDfaceType, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h | h <;> (rw [h] at hc7; simp at hc7)
  have hL2 : vtype rot d₂.fst = [5, 6, 7] := by
    have h := vtype_eq_567_of_mem_6 rot hdf hr2_6; rwa [rot_fst rot hrot] at h
  have hL3 : vtype rot d₃.fst = [5, 6, 7] := by
    have h := vtype_eq_567_of_mem_6 rot hdf (by rw [faceSize_rot_symm_faceSuccessor]; exact hr2_6)
    rwa [rot_symm_fst rot hrot] at h
  -- Enumerate `dartsOfFace rot F = {d₀, d₁, d₂, d₃, d₄}`!
  have hinj : ∀ {i j : ℕ}, i < 5 → j < 5 → (faceSuccessor rot)^[i] d₀ = (faceSuccessor rot)^[j] d₀ → i = j :=
    fun hi hj h => faceSuccessor_iterate_inj rot d₀ (by omega) (by omega) h
  have hne01 : d₀ ≠ d₁ := fun h => by have := hinj (i := 0) (j := 1) (by omega) (by omega) h; omega
  have hne02 : d₀ ≠ d₂ := fun h => by have := hinj (i := 0) (j := 2) (by omega) (by omega) h; omega
  have hne03 : d₀ ≠ d₃ := fun h => by have := hinj (i := 0) (j := 3) (by omega) (by omega) h; omega
  have hne04 : d₀ ≠ d₄ := fun h => by have := hinj (i := 0) (j := 4) (by omega) (by omega) h; omega
  have hne12 : d₁ ≠ d₂ := fun h => by have := hinj (i := 1) (j := 2) (by omega) (by omega) h; omega
  have hne13 : d₁ ≠ d₃ := fun h => by have := hinj (i := 1) (j := 3) (by omega) (by omega) h; omega
  have hne14 : d₁ ≠ d₄ := fun h => by have := hinj (i := 1) (j := 4) (by omega) (by omega) h; omega
  have hne23 : d₂ ≠ d₃ := fun h => by have := hinj (i := 2) (j := 3) (by omega) (by omega) h; omega
  have hne24 : d₂ ≠ d₄ := fun h => by have := hinj (i := 2) (j := 4) (by omega) (by omega) h; omega
  have hne34 : d₃ ≠ d₄ := fun h => by have := hinj (i := 3) (j := 4) (by omega) (by omega) h; omega
  have hF_eq : dartsOfFace rot F = {d₀, d₁, d₂, d₃, d₄} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    · rw [card_dartsOfFace, hF5,
        Finset.card_insert_of_notMem (by simp [hne01, hne02, hne03, hne04]),
        Finset.card_insert_of_notMem (by simp [hne12, hne13, hne14]),
        Finset.card_insert_of_notMem (by simp [hne23, hne24]),
        Finset.card_pair hne34]
  have hf6 : (dartsOfFace rot F).filter (fun d => faceSize rot (rot d) = 6) = {d₂} := by
    rw [hF_eq]; ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, h6⟩ <;> try omega
      rfl
    · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inl rfl)), hr2_6⟩
  have hf7 : (dartsOfFace rot F).filter (fun d => faceSize rot (rot d) = 7) = {d₁, d₃} := by
    rw [hF_eq]; ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, h7⟩ <;> try omega
      · left; rfl
      · right; rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), hr1_7⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), hr3_7⟩
  refine ⟨by rw [hf6, Finset.card_singleton], by rw [hf7, Finset.card_pair hne13], ?_⟩
  intro d hdF hd7
  have hdm : d ∈ ({d₁, d₃} : Finset G.Dart) := by
    rw [← hf7]; exact Finset.mem_filter.mpr ⟨hdF, hd7⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdm
  rcases hdm with rfl | rfl
  · left; exact ⟨hL1, hL2⟩
  · right; exact ⟨hL3, hL4⟩

/-- Every heptagon in a 210-vertex `dface`-graph has 3 `(5, 7)` edges and 2 `(6, 7)` edges. -/
private lemma hept_counts_210 (rot : Equiv.Perm G.Dart)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (hdf : ∀ v : Fin n, isDfaceType (vtype rot v) = true)
    {F : Face rot} (hF7 : faceSizeOf rot F = 7) :
    ((dartsOfFace rot F).filter (fun d => faceSize rot (rot d) = 5)).card = 3 ∧
    ((dartsOfFace rot F).filter (fun d => faceSize rot (rot d) = 6)).card = 2 := by
  -- Step 1: `P5` parity gives a pinch dart `d₀` on `F` with `rot d₀ = 3` and `rot.symm d₀ = 3`!
  have hex_d0 : ∃ d₀ ∈ dartsOfFace rot F,
      faceSize rot (rot d₀) = 3 ∧ faceSize rot (rot.symm d₀) = 3 := by
    let P5 : ℕ → Prop := fun k => k = 5
    have hdisj : ∀ d ∈ dartsOfFace rot F, ¬(P5 (faceSize rot (rot d)) ∧ P5 (faceSize rot (rot.symm d))) := by
      intro d _ ⟨h1, h2⟩
      have hc := count_vtype_ge_two_of_rot_and_rot_symm rot hdeg3 hrot d h1 h2
      have h := hdf d.fst; simp only [isDfaceType, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h | h <;> (rw [h] at hc; simp at hc)
    have he := card_endpoints_eq_two_mul_edges rot F P5 hdisj
    by_contra hnone; push Not at hnone
    have hfilt : (dartsOfFace rot F).filter (fun d => P5 (faceSize rot (rot d)) ∨ P5 (faceSize rot (rot.symm d))) =
        dartsOfFace rot F := by
      refine Finset.filter_true_of_mem fun d hd => ?_
      have hd7 : faceSize rot d = 7 := by rw [← faceSizeOf_faceOf, (mem_dartsOfFace_iff rot F d).mp hd, hF7]
      have h := hdf d.fst; simp only [isDfaceType, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h567 | h3357
      · have hr := rot_and_rot_symm_of_deg3 rot hdeg3 hrot h567
        rcases hr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, ⟨h1, _⟩ | ⟨_, h2⟩⟩
        · omega
        · omega
        · left; exact h1
        · right; exact h2
      · have hp := (deg4_rot_props rot hrot (by rw [h3357]; rfl)).2.2.2.2.2
        rw [h3357, hd7] at hp
        have hne33 := hnone d hd
        have h1m : faceSize rot (rot d) ∈ [3, 3, 5, 7] := hp.subset (by simp)
        have h3m : faceSize rot (rot.symm d) ∈ [3, 3, 5, 7] := hp.subset (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1m h3m
        have hc7 : (vtype rot d.fst).count 7 = 1 := by rw [h3357]; rfl
        have hr_ne7 : faceSize rot (rot d) ≠ 7 := fun h7 => by
          have : 2 ≤ (vtype rot d.fst).count 7 := by
            rw [count_vtype]
            have hsub : ({d, rot d} : Finset G.Dart) ⊆ (dartsAt G d.fst).filter (fun e => faceSize rot e = 7) := by
              intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨(mem_dartsAt_iff _ _).mpr rfl, hd7⟩
              · exact Finset.mem_filter.mpr ⟨(mem_dartsAt_iff _ _).mpr (rot_fst rot hrot d), h7⟩
            linarith [Finset.card_le_card hsub, Finset.card_pair (rot_ne_self rot hdeg3 hrot d).symm]
          omega
        have hl_ne7 : faceSize rot (rot.symm d) ≠ 7 := fun h7 => by
          have : 2 ≤ (vtype rot d.fst).count 7 := by
            rw [count_vtype]
            have hsub : ({d, rot.symm d} : Finset G.Dart) ⊆ (dartsAt G d.fst).filter (fun e => faceSize rot e = 7) := by
              intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨(mem_dartsAt_iff _ _).mpr rfl, hd7⟩
              · exact Finset.mem_filter.mpr ⟨(mem_dartsAt_iff _ _).mpr (rot_symm_fst rot hrot d), h7⟩
            linarith [Finset.card_le_card hsub, Finset.card_pair (rot_symm_ne_self rot hdeg3 hrot d).symm]
          omega
        rcases h1m with h1 | h1 | h1 | h1 <;> rcases h3m with h3 | h3 | h3 | h3
        all_goals (try exact absurd h1 hr_ne7)
        all_goals (try exact absurd h3 hl_ne7)
        all_goals (try exact absurd h3 (hne33 h1))
        · right; exact h3
        · right; exact h3
        · left; exact h1
        · left; exact h1
        · left; exact h1
    rw [hfilt, card_dartsOfFace, hF7] at he; omega
  obtain ⟨d₀, hd0F, hr0_3, hl0_3⟩ := hex_d0
  set d₁ := faceSuccessor rot d₀
  set d₂ := faceSuccessor rot d₁
  set d₃ := faceSuccessor rot d₂
  set d₄ := faceSuccessor rot d₃
  set d₅ := faceSuccessor rot d₄
  set d₆ := faceSuccessor rot d₅
  have hd0_7 : faceSize rot d₀ = 7 := by rw [← faceSizeOf_faceOf, (mem_dartsOfFace_iff rot F d₀).mp hd0F, hF7]
  have hd1F : d₁ ∈ dartsOfFace rot F := mem_dartsOfFace_faceSuccessor rot F hd0F
  have hd2F : d₂ ∈ dartsOfFace rot F := mem_dartsOfFace_faceSuccessor rot F hd1F
  have hd3F : d₃ ∈ dartsOfFace rot F := mem_dartsOfFace_faceSuccessor rot F hd2F
  have hd4F : d₄ ∈ dartsOfFace rot F := mem_dartsOfFace_faceSuccessor rot F hd3F
  have hd5F : d₅ ∈ dartsOfFace rot F := mem_dartsOfFace_faceSuccessor rot F hd4F
  have hd6F : d₆ ∈ dartsOfFace rot F := mem_dartsOfFace_faceSuccessor rot F hd5F
  have hd1_7 : faceSize rot d₁ = 7 := by rw [faceSize_faceSuccessor, hd0_7]
  have hd2_7 : faceSize rot d₂ = 7 := by rw [faceSize_faceSuccessor, hd1_7]
  have hd3_7 : faceSize rot d₃ = 7 := by rw [faceSize_faceSuccessor, hd2_7]
  have hd4_7 : faceSize rot d₄ = 7 := by rw [faceSize_faceSuccessor, hd3_7]
  have hd5_7 : faceSize rot d₅ = 7 := by rw [faceSize_faceSuccessor, hd4_7]
  have hd6_7 : faceSize rot d₆ = 7 := by rw [faceSize_faceSuccessor, hd5_7]
  have hfd6 : faceSuccessor rot d₆ = d₀ := by
    have hcyc := faceSuccessor_iterate_faceSize rot d₀; rw [hd0_7] at hcyc
    simpa [d₁, d₂, d₃, d₄, d₅, d₆, Function.iterate_succ_apply'] using hcyc
  -- Outer faces at `d₀, d₁, d₅, d₆` are `(3, 5, ..., 5, 3)`!
  have hL0 : vtype rot d₀.fst = [3, 3, 5, 7] := by
    have h := vtype_eq_3357_of_mem_3 rot hdf hr0_3; rwa [rot_fst rot hrot] at h
  have hrr0_5 : faceSize rot (rot (rot d₀)) = 5 := by
    have hp := (deg4_rot_props rot hrot (by rw [hL0]; rfl)).2.2.2.2.2
    rw [hL0, hd0_7, hr0_3, hl0_3] at hp; have hs := hp.sum_eq; simp at hs; omega
  have hl1_3 : faceSize rot (rot.symm d₁) = 3 := by rw [faceSize_rot_symm_faceSuccessor, hr0_3]
  have hL1 : vtype rot d₁.fst = [3, 3, 5, 7] := by
    have h := vtype_eq_3357_of_mem_3 rot hdf hl1_3; rwa [rot_symm_fst rot hrot] at h
  have hrr1_3 : faceSize rot (rot (rot d₁)) = 3 := by
    have htri := triApex11 rot hd0F hr0_3
    have hperm := tri_outer_perm_210 rot hdeg3 hrot hdf hr0_3
    have hfd_t : faceSuccessor rot (faceSuccessor rot (rot d₀)) = d₀.symm := htri.2.2.1
    have hrt_d0s : faceSize rot (rot d₀.symm) = 7 := hd1_7
    rw [hfd_t, hrt_d0s, hrr0_5] at hperm
    have hs := hperm.sum_eq; simp at hs
    have hrt1 : faceSize rot (rot (faceSuccessor rot (rot d₀))) = 3 := by omega
    rw [htri.2.2.2.2.2.2.2.2, (deg4_rot_props rot hrot (by rw [hL1]; rfl)).2.1] at hrt1
    exact hrt1
  have hr1_5 : faceSize rot (rot d₁) = 5 := by
    have hp := (deg4_rot_props rot hrot (by rw [hL1]; rfl)).2.2.2.2.2
    rw [hL1, hd1_7, hrr1_3, hl1_3] at hp; have hs := hp.sum_eq; simp at hs; omega
  have hr6_3 : faceSize rot (rot d₆) = 3 := by rw [← faceSize_rot_symm_faceSuccessor, hfd6]; exact hl0_3
  have hL6 : vtype rot d₆.fst = [3, 3, 5, 7] := by
    have h := vtype_eq_3357_of_mem_3 rot hdf hr6_3; rwa [rot_fst rot hrot] at h
  have hrr6_3 : faceSize rot (rot (rot d₆)) = 3 := by
    have htri := triApex11 rot hd6F hr6_3
    have hperm := tri_outer_perm_210 rot hdeg3 hrot hdf hr6_3
    have hfd_t : faceSuccessor rot (faceSuccessor rot (rot d₆)) = d₆.symm := htri.2.2.1
    have hrt_d6s : faceSize rot (rot d₆.symm) = 7 := by change faceSize rot (faceSuccessor rot d₆) = 7; rw [hfd6]; exact hd0_7
    have hrt6 : faceSize rot (rot (faceSuccessor rot (rot d₆))) = 5 := by
      rw [htri.2.2.2.2.2.2.2.2, hfd6, (deg4_rot_props rot hrot (by rw [hL0]; rfl)).2.1, hrr0_5]
    rw [hfd_t, hrt_d6s, hrt6] at hperm
    have hs := hperm.sum_eq; simp at hs; omega
  have hl6_5 : faceSize rot (rot.symm d₆) = 5 := by
    have hp := (deg4_rot_props rot hrot (by rw [hL6]; rfl)).2.2.2.2.2
    rw [hL6, hd6_7, hr6_3, hrr6_3] at hp; have hs := hp.sum_eq; simp at hs; omega
  have hr5_5 : faceSize rot (rot d₅) = 5 := by rw [← faceSize_rot_symm_faceSuccessor]; exact hl6_5
  -- Use `pent_struct_210` on the `(5, 7)` edges `d₁.symm` and `d₅.symm` to force `d₂.fst = [5,6,7]` and `d₅.fst = [5,6,7]`!
  have hL2 : vtype rot d₂.fst = [5, 6, 7] := by
    have hp5 : faceSizeOf rot (faceOf rot d₁.symm) = 5 := by rw [faceSizeOf_faceOf, ← faceSize_rot_eq_symm, hr1_5]
    have hps := (pent_struct_210 rot hdeg3 hrot hdf hp5).2.2 d₁.symm ((mem_dartsOfFace_iff rot _ _).mpr rfl)
      (by change faceSize rot (faceSuccessor rot d₁) = 7; exact hd2_7)
    have hfst_s : d₁.symm.fst = d₂.fst := (faceSuccessor_fst rot hrot d₁).symm
    have hfst_fs : (faceSuccessor rot d₁.symm).fst = d₁.fst := by
      rw [faceSuccessor_fst rot hrot]; rfl
    rw [hfst_s, hfst_fs] at hps
    rcases hps with ⟨_, h⟩ | ⟨h, _⟩
    · exfalso; rw [hL1] at h; simp at h
    · exact h
  have hL5 : vtype rot d₅.fst = [5, 6, 7] := by
    have hp5 : faceSizeOf rot (faceOf rot d₅.symm) = 5 := by rw [faceSizeOf_faceOf, ← faceSize_rot_eq_symm, hr5_5]
    have hps := (pent_struct_210 rot hdeg3 hrot hdf hp5).2.2 d₅.symm ((mem_dartsOfFace_iff rot _ _).mpr rfl)
      (by change faceSize rot (faceSuccessor rot d₅) = 7; exact hd6_7)
    have hfst_s : d₅.symm.fst = d₆.fst := (faceSuccessor_fst rot hrot d₅).symm
    have hfst_fs : (faceSuccessor rot d₅.symm).fst = d₅.fst := by
      rw [faceSuccessor_fst rot hrot]; rfl
    rw [hfst_s, hfst_fs] at hps
    rcases hps with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exfalso; rw [hL6] at h; simp at h
  -- Now deduce `rot d₂ = 6`, `rot d₄ = 6`, and `rot d₃ = 5`!
  have hl2_5 : faceSize rot (rot.symm d₂) = 5 := by rw [faceSize_rot_symm_faceSuccessor, hr1_5]
  have hr2_6 : faceSize rot (rot d₂) = 6 := by
    have hr := rot_and_rot_symm_of_deg3 rot hdeg3 hrot hL2
    rcases hr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> omega
  have hr4_6 : faceSize rot (rot d₄) = 6 := by
    have hr := rot_and_rot_symm_of_deg3 rot hdeg3 hrot hL5
    have hl5_6 : faceSize rot (rot.symm d₅) = 6 := by
      rcases hr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> omega
    rw [← faceSize_rot_symm_faceSuccessor]; exact hl5_6
  have hl3_6 : faceSize rot (rot.symm d₃) = 6 := by rw [faceSize_rot_symm_faceSuccessor, hr2_6]
  have hL3 : vtype rot d₃.fst = [5, 6, 7] := by
    have h := vtype_eq_567_of_mem_6 rot hdf hl3_6; rwa [rot_symm_fst rot hrot] at h
  have hr3_5 : faceSize rot (rot d₃) = 5 := by
    have hr := rot_and_rot_symm_of_deg3 rot hdeg3 hrot hL3
    rcases hr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> omega
  -- Enumerate `dartsOfFace rot F = {d₀, d₁, d₂, d₃, d₄, d₅, d₆}`!
  have himg7 : (Finset.range 7).image (fun i => (faceSuccessor rot)^[i] d₀) = dartsOfFace rot F := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      rw [mem_dartsOfFace_iff]
      exact (faceOf_faceSuccessor_iterate rot d₀ i).trans ((mem_dartsOfFace_iff rot F d₀).mp hd0F)) ?_
    rw [Finset.card_image_of_injOn (fun i hi j hj hij =>
      faceSuccessor_iterate_inj rot d₀ (by rw [hd0_7]; exact Finset.mem_range.mp hi)
        (by rw [hd0_7]; exact Finset.mem_range.mp hj) hij),
      Finset.card_range, card_dartsOfFace, hF7]
  have hF_eq : dartsOfFace rot F = {d₀, d₁, d₂, d₃, d₄, d₅, d₆} := by
    rw [← himg7]; ext x; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi, rfl⟩; interval_cases i <;> simp [d₁, d₂, d₃, d₄, d₅, d₆]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
      · exact ⟨3, by omega, rfl⟩
      · exact ⟨4, by omega, rfl⟩
      · exact ⟨5, by omega, rfl⟩
      · exact ⟨6, by omega, rfl⟩
  have hne : ∀ {i j : ℕ}, i < 7 → j < 7 → i ≠ j →
      (faceSuccessor rot)^[i] d₀ ≠ (faceSuccessor rot)^[j] d₀ := fun hi hj hij h =>
    hij (faceSuccessor_iterate_inj rot d₀ (by omega) (by omega) h)
  have hne13 : d₁ ≠ d₃ := hne (i := 1) (j := 3) (by omega) (by omega) (by omega)
  have hne15 : d₁ ≠ d₅ := hne (i := 1) (j := 5) (by omega) (by omega) (by omega)
  have hne35 : d₃ ≠ d₅ := hne (i := 3) (j := 5) (by omega) (by omega) (by omega)
  have hne24 : d₂ ≠ d₄ := hne (i := 2) (j := 4) (by omega) (by omega) (by omega)
  have hf5 : (dartsOfFace rot F).filter (fun d => faceSize rot (rot d) = 5) = {d₁, d₃, d₅} := by
    rw [hF_eq]; ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h5⟩ <;> try omega
      · left; rfl
      · right; left; rfl
      · right; right; rfl
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), hr1_5⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), hr3_5⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), hr5_5⟩
  have hf6 : (dartsOfFace rot F).filter (fun d => faceSize rot (rot d) = 6) = {d₂, d₄} := by
    rw [hF_eq]; ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h6⟩ <;> try omega
      · left; rfl
      · right; rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hr2_6⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hr4_6⟩
  refine ⟨?_, ?_⟩
  · rw [hf5, Finset.card_insert_of_notMem (by simp [hne13, hne15]), Finset.card_pair hne35]
  · rw [hf6, Finset.card_pair hne24]

/-- Double-counting `(a, b)`-darts across faces via `d ↦ d.symm`. -/
private lemma sum_ab_faces_eq_symm (rot : Equiv.Perm G.Dart) (a b : ℕ) :
    ∑ F ∈ Finset.univ.filter (fun F : Face rot => faceSizeOf rot F = a),
        ((dartsOfFace rot F).filter (fun d => faceSize rot (rot d) = b)).card =
      ∑ F ∈ Finset.univ.filter (fun F : Face rot => faceSizeOf rot F = b),
        ((dartsOfFace rot F).filter (fun d => faceSize rot (rot d) = a)).card := by
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  have hpart : ∀ x y : ℕ,
      (Finset.univ.filter (fun d : G.Dart => faceSize rot d = x ∧ faceSize rot (rot d) = y)).card =
        ∑ F ∈ Finset.univ.filter (fun F : Face rot => faceSizeOf rot F = x),
          ((dartsOfFace rot F).filter (fun d => faceSize rot (rot d) = y)).card := by
    intro x y
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter (fun d : G.Dart => faceSize rot d = x ∧ faceSize rot (rot d) = y))
      (t := Finset.univ.filter (fun F : Face rot => faceSizeOf rot F = x))
      (f := faceOf rot)
      (fun d hd => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2.1⟩)
    rw [h1]
    refine Finset.sum_congr rfl fun F hF => ?_
    have hFx : faceSizeOf rot F = x := (Finset.mem_filter.mp hF).2
    congr 1; ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_dartsOfFace_iff]
    constructor
    · rintro ⟨⟨_, hdy⟩, hFd⟩; exact ⟨hFd, hdy⟩
    · rintro ⟨hFd, hdy⟩; exact ⟨⟨by rw [← faceSizeOf_faceOf, hFd, hFx], hdy⟩, hFd⟩
  rw [← hpart a b, ← hpart b a]
  refine Finset.card_bij (fun d _ => d.symm) ?_ ?_ ?_
  · intro d hd
    obtain ⟨_, hda, hdb⟩ := Finset.mem_filter.mp hd
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [← faceSize_rot_eq_symm]; exact hdb
    · change faceSize rot (faceSuccessor rot d) = a; rw [faceSize_faceSuccessor]; exact hda
  · intro d₁ _ d₂ _ h
    have := congrArg SimpleGraph.Dart.symm h; simpa using this
  · intro e he
    obtain ⟨_, heb, hea⟩ := Finset.mem_filter.mp he
    refine ⟨e.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, SimpleGraph.Dart.symm_symm e⟩
    · rw [← faceSize_rot_eq_symm]; exact hea
    · change faceSize rot (faceSuccessor rot e) = b; rw [faceSize_faceSuccessor]; exact heb

/-- Main theorem of Step 5A (`sec:209`): no spherical rotation system with admissible vertex types
has `n = 210` vertices! (Notice this does NOT require `G.Connected`, `hnoprism`, or `hnoanti`.) -/
theorem thm_n_ne_210 (rot : Equiv.Perm G.Dart)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (heuler : n + Nat.card (Face rot) = Nat.card G.edgeSet + 2)
    (_hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (_hpos : ∀ v : Fin n, 0 < curvature rot v)
    (_hadm : ∀ v : Fin n, vtype rot v ∈ admissible342)
    (hdf210 : n = 210 → ∀ v : Fin n, isDfaceType (vtype rot v) = true) :
    n ≠ 210 := by
  intro hn
  have hdf := hdf210 hn
  set A := (Finset.univ.filter (fun F : Face rot => faceSizeOf rot F = 5)).card
  set B := (Finset.univ.filter (fun F : Face rot => faceSizeOf rot F = 6)).card
  set C := (Finset.univ.filter (fun F : Face rot => faceSizeOf rot F = 7)).card
  have h56 : A = 3 * B := by
    have h := sum_ab_faces_eq_symm rot 5 6
    have hL : ∑ F ∈ Finset.univ.filter (fun F : Face rot => faceSizeOf rot F = 5),
        ((dartsOfFace rot F).filter (fun d => faceSize rot (rot d) = 6)).card = A := by
      rw [Finset.sum_congr rfl (fun F hF =>
        (pent_struct_210 rot hdeg3 hrot hdf (Finset.mem_filter.mp hF).2).1),
        Finset.sum_const, smul_eq_mul, mul_one]
    have hR : ∑ F ∈ Finset.univ.filter (fun F : Face rot => faceSizeOf rot F = 6),
        ((dartsOfFace rot F).filter (fun d => faceSize rot (rot d) = 5)).card = 3 * B := by
      rw [Finset.sum_congr rfl (fun F hF =>
        (hex_counts_210 rot hdeg3 hrot hdf (Finset.mem_filter.mp hF).2).1),
        Finset.sum_const, smul_eq_mul]; ring
    omega
  have h57 : 2 * A = 3 * C := by
    have h := sum_ab_faces_eq_symm rot 5 7
    have hL : ∑ F ∈ Finset.univ.filter (fun F : Face rot => faceSizeOf rot F = 5),
        ((dartsOfFace rot F).filter (fun d => faceSize rot (rot d) = 7)).card = 2 * A := by
      rw [Finset.sum_congr rfl (fun F hF =>
        (pent_struct_210 rot hdeg3 hrot hdf (Finset.mem_filter.mp hF).2).2.1),
        Finset.sum_const, smul_eq_mul]; ring
    have hR : ∑ F ∈ Finset.univ.filter (fun F : Face rot => faceSizeOf rot F = 7),
        ((dartsOfFace rot F).filter (fun d => faceSize rot (rot d) = 5)).card = 3 * C := by
      rw [Finset.sum_congr rfl (fun F hF =>
        (hept_counts_210 rot hdeg3 hrot hdf (Finset.mem_filter.mp hF).2).1),
        Finset.sum_const, smul_eq_mul]; ring
    omega
  have h67 : 3 * B = 2 * C := by
    have h := sum_ab_faces_eq_symm rot 6 7
    have hL : ∑ F ∈ Finset.univ.filter (fun F : Face rot => faceSizeOf rot F = 6),
        ((dartsOfFace rot F).filter (fun d => faceSize rot (rot d) = 7)).card = 3 * B := by
      rw [Finset.sum_congr rfl (fun F hF =>
        (hex_counts_210 rot hdeg3 hrot hdf (Finset.mem_filter.mp hF).2).2),
        Finset.sum_const, smul_eq_mul]; ring
    have hR : ∑ F ∈ Finset.univ.filter (fun F : Face rot => faceSizeOf rot F = 7),
        ((dartsOfFace rot F).filter (fun d => faceSize rot (rot d) = 6)).card = 2 * C := by
      rw [Finset.sum_congr rfl (fun F hF =>
        (hept_counts_210 rot hdeg3 hrot hdf (Finset.mem_filter.mp hF).2).2),
        Finset.sum_const, smul_eq_mul]; ring
    omega
  have hA_pos : 0 < A := by
    let v₀ : Fin n := ⟨0, by omega⟩
    have h5m : 5 ∈ vtype rot v₀ := by
      have h := hdf v₀; simp only [isDfaceType, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h | h <;> rw [h] <;> simp
    obtain ⟨d, _, hd5⟩ := (mem_vtype_iff rot v₀ 5).mp h5m
    exact Finset.card_pos.mpr ⟨faceOf rot d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd5⟩⟩
  omega

end RuleOut210

/-! ### Part 5B.1: Purely Combinatorial Euler Bound for Any Finite Rotation System -/

section CombinatorialEuler

/-- Face successor permutation on a general `SimpleGraph α` with rotation `rotH`. -/
def genFaceSucc {α : Type*} {H : SimpleGraph α} (rotH : Equiv.Perm H.Dart) : Equiv.Perm H.Dart :=
  (Function.Involutive.toPerm SimpleGraph.Dart.symm SimpleGraph.Dart.symm_symm).trans rotH

lemma genFaceSucc_apply {α : Type*} {H : SimpleGraph α} (rotH : Equiv.Perm H.Dart) (d : H.Dart) :
    genFaceSucc rotH d = rotH d.symm := rfl

/-- Faces of a general rotation system `(H, rotH)` as cycles of `genFaceSucc rotH`. -/
abbrev GenFace {α : Type*} {H : SimpleGraph α} (rotH : Equiv.Perm H.Dart) : Type _ :=
  Quot (genFaceSucc rotH).SameCycle

private lemma perm_minimalPeriod_pos {β : Type*} [Finite β] (σ : Equiv.Perm β) (a : β) :
    0 < Function.minimalPeriod σ a := by
  have hper : a ∈ Function.periodicPts σ := by
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => σ^[k] a)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine ⟨j - i, by omega, ?_⟩
      change σ^[j - i] a = a
      apply σ.injective.iterate i
      rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]
      exact heq.symm
    · refine ⟨i - j, by omega, ?_⟩
      change σ^[i - j] a = a
      apply σ.injective.iterate j
      rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]
      exact heq
  exact Function.minimalPeriod_pos_of_mem_periodicPts hper

private lemma quot_sameCycle_exact {β : Type*} (σ : Equiv.Perm β) {a b : β}
    (h : Quot.mk σ.SameCycle a = Quot.mk σ.SameCycle b) : σ.SameCycle a b := by
  have hgen := Quot.eq.mp h
  clear h
  induction hgen with
  | rel _ _ hr => exact hr
  | refl _ => exact Equiv.Perm.SameCycle.refl σ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Helper: `Equiv.Perm.SameCycle` is equivalent to reachability by a `ℕ`-iterate on a `Finite` type. -/
private lemma sameCycle_iff_exists_nat_iterate {β : Type*} [Finite β] (σ : Equiv.Perm β) (a b : β) :
    σ.SameCycle a b ↔ ∃ k : ℕ, σ^[k] a = b := by
  constructor
  · intro h
    obtain ⟨m, rfl⟩ := h
    induction m using Int.induction_on with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨r, hr⟩ := ih
      refine ⟨r + 1, ?_⟩
      rw [Function.iterate_succ_apply', hr, add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    | pred k ih =>
      obtain ⟨r, hr⟩ := ih
      set x := (σ ^ (-k : ℤ)) a
      have hp : 0 < Function.minimalPeriod σ x := perm_minimalPeriod_pos σ x
      have hper : σ^[Function.minimalPeriod σ x] x = x := Function.iterate_minimalPeriod
      have hstep : σ^[Function.minimalPeriod σ x - 1] x = σ⁻¹ x := by
        apply σ.injective
        rw [← Function.iterate_succ_apply' σ,
          show (Function.minimalPeriod σ x - 1).succ = Function.minimalPeriod σ x by omega,
          hper]; exact (Equiv.apply_symm_apply σ x).symm
      refine ⟨(Function.minimalPeriod σ x - 1) + r, ?_⟩
      rw [Function.iterate_add_apply, hr, hstep, sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
  · rintro ⟨k, rfl⟩
    exact ⟨(k : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩

/-- First-return cycle bijection: if `τ` returns to `P` within at most 3 steps from any point,
the induced first-return permutation on `{z // P z}` has the exact same number of cycles as `τ`. -/
private lemma card_cycles_first_return {β : Type*} [Fintype β] [DecidableEq β]
    (τ : Equiv.Perm β) (P : β → Prop) [DecidablePred P]
    (hret : ∀ z : β, ¬ P z → P (τ z) ∨ P (τ (τ z))) :
    let next : {z // P z} → {z // P z} := fun z =>
      if h1 : P (τ z.1) then ⟨τ z.1, h1⟩
      else if h2 : P (τ (τ z.1)) then ⟨τ (τ z.1), h2⟩
      else ⟨τ (τ (τ z.1)), (hret (τ z.1) h1).resolve_left h2⟩
    ∀ (τ' : Equiv.Perm {z // P z}), (∀ z, τ' z = next z) →
      Nat.card (Quot τ'.SameCycle) = Nat.card (Quot τ.SameCycle) := by
  intro next τ' hτ'
  have hstep_sc : ∀ z : {z // P z}, τ.SameCycle z.1 (τ' z).1 := by
    intro z; rw [hτ']; dsimp only [next]
    split_ifs with h1 h2
    · exact (sameCycle_iff_exists_nat_iterate τ _ _).mpr ⟨1, rfl⟩
    · exact (sameCycle_iff_exists_nat_iterate τ _ _).mpr ⟨2, rfl⟩
    · exact (sameCycle_iff_exists_nat_iterate τ _ _).mpr ⟨3, rfl⟩
  have hwd : ∀ a b : {z // P z}, τ'.SameCycle a b → τ.SameCycle a.1 b.1 := by
    intro a b hab
    obtain ⟨k, rfl⟩ := (sameCycle_iff_exists_nat_iterate τ' a b).mp hab
    clear hab
    induction k with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (hstep_sc _)
  have hback : ∀ (k : ℕ) (a : {z // P z}) (hP : P (τ^[k] a.1)),
      τ'.SameCycle a ⟨τ^[k] a.1, hP⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro a hP
      cases k with
      | zero => exact Equiv.Perm.SameCycle.refl _ _
      | succ k₁ =>
        by_cases h1 : P (τ a.1)
        · have hnext : τ' a = ⟨τ a.1, h1⟩ := by rw [hτ']; dsimp only [next]; rw [dif_pos h1]
          have hsc1 : τ'.SameCycle a ⟨τ a.1, h1⟩ := by
            rw [← hnext]; exact (sameCycle_iff_exists_nat_iterate τ' _ _).mpr ⟨1, rfl⟩
          have hP' : P (τ^[k₁] (⟨τ a.1, h1⟩ : {z // P z}).1) := by
            simpa [Function.iterate_succ_apply] using hP
          have hsc2 := ih k₁ (by omega) ⟨τ a.1, h1⟩ hP'
          refine hsc1.trans ?_
          convert hsc2 using 1; apply Subtype.ext; simp [Function.iterate_succ_apply]
        · cases k₁ with
          | zero => exact absurd hP h1
          | succ k₂ =>
            by_cases h2 : P (τ (τ a.1))
            · have hnext : τ' a = ⟨τ (τ a.1), h2⟩ := by
                rw [hτ']; dsimp only [next]; rw [dif_neg h1, dif_pos h2]
              have hsc1 : τ'.SameCycle a ⟨τ (τ a.1), h2⟩ := by
                rw [← hnext]; exact (sameCycle_iff_exists_nat_iterate τ' _ _).mpr ⟨1, rfl⟩
              have hP' : P (τ^[k₂] (⟨τ (τ a.1), h2⟩ : {z // P z}).1) := by
                simpa [Function.iterate_succ_apply] using hP
              have hsc2 := ih k₂ (by omega) ⟨τ (τ a.1), h2⟩ hP'
              refine hsc1.trans ?_
              convert hsc2 using 1; apply Subtype.ext; simp [Function.iterate_succ_apply]
            · cases k₂ with
              | zero => exact absurd hP h2
              | succ k₃ =>
                have h3 : P (τ (τ (τ a.1))) := (hret (τ a.1) h1).resolve_left h2
                have hnext : τ' a = ⟨τ (τ (τ a.1)), h3⟩ := by
                  rw [hτ']; dsimp only [next]; rw [dif_neg h1, dif_neg h2]
                have hsc1 : τ'.SameCycle a ⟨τ (τ (τ a.1)), h3⟩ := by
                  rw [← hnext]; exact (sameCycle_iff_exists_nat_iterate τ' _ _).mpr ⟨1, rfl⟩
                have hP' : P (τ^[k₃] (⟨τ (τ (τ a.1)), h3⟩ : {z // P z}).1) := by
                  simpa [Function.iterate_succ_apply] using hP
                have hsc2 := ih k₃ (by omega) ⟨τ (τ (τ a.1)), h3⟩ hP'
                refine hsc1.trans ?_
                convert hsc2 using 1; apply Subtype.ext; simp [Function.iterate_succ_apply]
  refine Nat.card_congr (Equiv.ofBijective
    (Quot.lift (fun a : {z // P z} => Quot.mk τ.SameCycle a.1)
      (fun a b h => Quot.sound (hwd a b h))) ⟨?_, ?_⟩)
  · intro q₁ q₂ hq
    induction q₁ using Quot.ind with | _ a =>
    induction q₂ using Quot.ind with | _ b =>
      have hsc : τ.SameCycle a.1 b.1 := quot_sameCycle_exact τ hq
      obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_iterate τ a.1 b.1).mp hsc
      have hsc' := hback k a (by rw [hk]; exact b.2)
      have heq : (⟨τ^[k] a.1, by rw [hk]; exact b.2⟩ : {z // P z}) = b := Subtype.ext hk
      rw [heq] at hsc'
      exact Quot.sound hsc'
  · intro q
    induction q using Quot.ind with | _ z =>
      by_cases hP : P z
      · exact ⟨Quot.mk _ ⟨z, hP⟩, rfl⟩
      · rcases hret z hP with h1 | h2
        · refine ⟨Quot.mk _ ⟨τ z, h1⟩, Quot.sound ?_⟩
          exact ((sameCycle_iff_exists_nat_iterate τ _ _).mpr ⟨1, rfl⟩).symm
        · refine ⟨Quot.mk _ ⟨τ (τ z), h2⟩, Quot.sound ?_⟩
          exact ((sameCycle_iff_exists_nat_iterate τ _ _).mpr ⟨2, rfl⟩).symm

/-- Multiplying a permutation `f` by a transposition `(x y)` on two elements in DISTINCT cycles
merges their two cycles into one, reducing the cycle count by 1. -/
private lemma card_cycles_swap_disjoint {β : Type*} [Fintype β] [DecidableEq β]
    (f : Equiv.Perm β) {x y : β} (hdisj : ¬ f.SameCycle x y) :
    Nat.card (Quot (f * Equiv.swap x y).SameCycle) + 1 = Nat.card (Quot f.SameCycle) := by
  set τ : Equiv.Perm β := f * Equiv.swap x y
  have hxy : x ≠ y := fun h => hdisj (h ▸ Equiv.Perm.SameCycle.refl f x)
  have hτ_apply : ∀ z : β, τ z = if z = x then f y else if z = y then f x else f z := by
    intro z; dsimp only [τ]; rw [Equiv.Perm.mul_apply]
    by_cases hzx : z = x
    · subst hzx; simp [Equiv.swap_apply_left]
    · by_cases hzy : z = y
      · subst hzy; simp [hzx, Equiv.swap_apply_right]
      · simp [hzx, hzy, Equiv.swap_apply_of_ne_of_ne hzx hzy]
  have hpx_pos : 0 < Function.minimalPeriod f x := perm_minimalPeriod_pos f x
  have hpy_pos : 0 < Function.minimalPeriod f y := perm_minimalPeriod_pos f y
  have hτ_x : ∀ k : ℕ, 1 ≤ k → k ≤ Function.minimalPeriod f y → τ^[k] x = f^[k] y := by
    intro k hk1 hkle
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp [hτ_apply]
      | succ k' =>
        have hk'1 : 1 ≤ k' + 1 := by omega
        have hk'lt : k' + 1 < Function.minimalPeriod f y := by omega
        rw [Function.iterate_succ_apply', ih hk'1 (by omega)]
        have hne_y : f^[k' + 1] y ≠ y := fun heq => by
          have := Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := y) hk'lt hpy_pos
            (by simpa using heq)
          omega
        have hne_x : f^[k' + 1] y ≠ x := fun heq =>
          hdisj (((sameCycle_iff_exists_nat_iterate f y x).mpr ⟨k' + 1, heq⟩).symm)
        rw [hτ_apply, if_neg hne_x, if_neg hne_y, ← Function.iterate_succ_apply' f]
  have hτ_y : ∀ k : ℕ, 1 ≤ k → k ≤ Function.minimalPeriod f x → τ^[k] y = f^[k] x := by
    intro k hk1 hkle
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp [hτ_apply, hxy.symm]
      | succ k' =>
        have hk'1 : 1 ≤ k' + 1 := by omega
        have hk'lt : k' + 1 < Function.minimalPeriod f x := by omega
        rw [Function.iterate_succ_apply', ih hk'1 (by omega)]
        have hne_x : f^[k' + 1] x ≠ x := fun heq => by
          have := Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := x) hk'lt hpx_pos
            (by simpa using heq)
          omega
        have hne_y : f^[k' + 1] x ≠ y := fun heq =>
          hdisj ((sameCycle_iff_exists_nat_iterate f x y).mpr ⟨k' + 1, heq⟩)
        rw [hτ_apply, if_neg hne_x, if_neg hne_y, ← Function.iterate_succ_apply' f]
  have hsc_xy : τ.SameCycle x y := by
    rw [sameCycle_iff_exists_nat_iterate]
    exact ⟨Function.minimalPeriod f y, (hτ_x _ hpy_pos le_rfl).trans (Function.iterate_minimalPeriod)⟩
  have hsc_in_x : ∀ z, f.SameCycle x z → τ.SameCycle x z := by
    intro z hz
    obtain ⟨k, rfl⟩ := (sameCycle_iff_exists_nat_iterate f x z).mp hz
    have hmod : f^[k] x = f^[k % Function.minimalPeriod f x] x :=
      (Function.iterate_mod_minimalPeriod_eq (f := f) (x := x) (n := k)).symm
    rw [hmod]
    by_cases h0 : k % Function.minimalPeriod f x = 0
    · rw [h0]; exact Equiv.Perm.SameCycle.refl τ x
    · refine hsc_xy.trans ((sameCycle_iff_exists_nat_iterate τ y _).mpr ⟨k % Function.minimalPeriod f x, ?_⟩)
      exact hτ_y _ (by omega) (le_of_lt (Nat.mod_lt k hpx_pos))
  have hsc_in_y : ∀ z, f.SameCycle y z → τ.SameCycle x z := by
    intro z hz
    obtain ⟨k, rfl⟩ := (sameCycle_iff_exists_nat_iterate f y z).mp hz
    have hmod : f^[k] y = f^[k % Function.minimalPeriod f y] y :=
      (Function.iterate_mod_minimalPeriod_eq (f := f) (x := y) (n := k)).symm
    rw [hmod]
    by_cases h0 : k % Function.minimalPeriod f y = 0
    · rw [h0]; exact hsc_xy
    · exact (sameCycle_iff_exists_nat_iterate τ x _).mpr ⟨k % Function.minimalPeriod f y,
        hτ_x _ (by omega) (le_of_lt (Nat.mod_lt k hpy_pos))⟩
  have hout : ∀ z, ¬ f.SameCycle x z → ¬ f.SameCycle y z → ∀ k : ℕ, τ^[k] z = f^[k] z := by
    intro z hnx hny k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      have hne_x : f^[k] z ≠ x := fun heq => hnx (((sameCycle_iff_exists_nat_iterate f z x).mpr ⟨k, heq⟩).symm)
      have hne_y : f^[k] z ≠ y := fun heq => hny (((sameCycle_iff_exists_nat_iterate f z y).mpr ⟨k, heq⟩).symm)
      rw [hτ_apply, if_neg hne_x, if_neg hne_y, ← Function.iterate_succ_apply' f]
  have hwd : ∀ a b, f.SameCycle a b → τ.SameCycle a b := by
    intro a b hab
    by_cases hax : f.SameCycle x a
    · exact (hsc_in_x a hax).symm.trans (hsc_in_x b (hax.trans hab))
    · by_cases hay : f.SameCycle y a
      · exact (hsc_in_y a hay).symm.trans (hsc_in_y b (hay.trans hab))
      · obtain ⟨k, rfl⟩ := (sameCycle_iff_exists_nat_iterate f a b).mp hab
        exact (sameCycle_iff_exists_nat_iterate τ a _).mpr ⟨k, hout a hax hay k⟩
  let φ : Quot f.SameCycle → Quot τ.SameCycle :=
    Quot.lift (fun a => Quot.mk τ.SameCycle a) (fun a b h => Quot.sound (hwd a b h))
  let ψ : Quot f.SameCycle → Option (Quot τ.SameCycle) := fun q =>
    if q = Quot.mk f.SameCycle y then none else some (φ q)
  have hbij : Function.Bijective ψ := by
    constructor
    · intro q₁ q₂ hq
      dsimp only [ψ] at hq
      by_cases h1 : q₁ = Quot.mk f.SameCycle y <;> by_cases h2 : q₂ = Quot.mk f.SameCycle y
      · rw [h1, h2]
      · simp [h1, h2] at hq
      · simp [h1, h2] at hq
      · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hq
        induction q₁ using Quot.ind with | _ a =>
        induction q₂ using Quot.ind with | _ b =>
          have hτab : τ.SameCycle a b := quot_sameCycle_exact τ hq
          have hnay : ¬ f.SameCycle y a := fun h => h1 (Quot.sound h.symm)
          have hnby : ¬ f.SameCycle y b := fun h => h2 (Quot.sound h.symm)
          by_cases hax : f.SameCycle x a
          · by_cases hbx : f.SameCycle x b
            · exact Quot.sound (hax.symm.trans hbx)
            · exfalso
              obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_iterate τ b a).mp hτab.symm
              rw [hout b hbx hnby k] at hk
              exact hbx (hax.trans (((sameCycle_iff_exists_nat_iterate f b a).mpr ⟨k, hk⟩).symm))
          · obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_iterate τ a b).mp hτab
            rw [hout a hax hnay k] at hk
            exact Quot.sound ((sameCycle_iff_exists_nat_iterate f a b).mpr ⟨k, hk⟩)
    · intro o
      cases o with
      | none => exact ⟨Quot.mk f.SameCycle y, by simp [ψ]⟩
      | some qt =>
        induction qt using Quot.ind with | _ z =>
          by_cases hzy : f.SameCycle y z
          · refine ⟨Quot.mk f.SameCycle x, ?_⟩
            have hne : Quot.mk f.SameCycle x ≠ Quot.mk f.SameCycle y := fun h => hdisj (quot_sameCycle_exact f h)
            simp only [ψ, if_neg hne, φ]
            congr 1; exact Quot.sound (hsc_in_y z hzy)
          · refine ⟨Quot.mk f.SameCycle z, ?_⟩
            have hne : Quot.mk f.SameCycle z ≠ Quot.mk f.SameCycle y := fun h => hzy (quot_sameCycle_exact f h).symm
            simp only [ψ, if_neg hne, φ]
  have : Finite (Quot f.SameCycle) := Finite.of_surjective (Quot.mk _) Quot.mk_surjective
  have : Finite (Quot τ.SameCycle) := Finite.of_surjective (Quot.mk _) Quot.mk_surjective
  let _ : Fintype (Quot f.SameCycle) := Fintype.ofFinite _
  let _ : Fintype (Quot τ.SameCycle) := Fintype.ofFinite _
  have hcard := Nat.card_congr (Equiv.ofBijective ψ hbij)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard ⊢
  simp only [Fintype.card_option] at hcard
  omega

/-- Multiplying a permutation `f` by a transposition `(x y)` on two distinct elements in the SAME
cycle splits that cycle into two, increasing the cycle count by 1. -/
private lemma card_cycles_swap_same {β : Type*} [Fintype β] [DecidableEq β]
    (f : Equiv.Perm β) {x y : β} (hxy : x ≠ y) (hsame : f.SameCycle x y) :
    Nat.card (Quot (f * Equiv.swap x y).SameCycle) = Nat.card (Quot f.SameCycle) + 1 := by
  set τ : Equiv.Perm β := f * Equiv.swap x y
  have hback : τ * Equiv.swap x y = f := by
    dsimp only [τ]; rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  have hdisj_τ : ¬ τ.SameCycle x y := by
    have hp_pos : 0 < Function.minimalPeriod f x := perm_minimalPeriod_pos f x
    obtain ⟨k0, hk0⟩ := (sameCycle_iff_exists_nat_iterate f x y).mp hsame
    set a := k0 % Function.minimalPeriod f x
    have ha_lt : a < Function.minimalPeriod f x := Nat.mod_lt k0 hp_pos
    have hfa : f^[a] x = y := by
      have := Function.iterate_mod_minimalPeriod_eq (f := f) (x := x) (n := k0)
      rw [this, hk0]
    have ha_pos : 0 < a := by
      by_contra h0; have : a = 0 := by omega
      rw [this] at hfa; exact hxy hfa
    have hτ_apply : ∀ z : β, τ z = if z = x then f y else if z = y then f x else f z := by
      intro z; dsimp only [τ]; rw [Equiv.Perm.mul_apply]
      by_cases hzx : z = x
      · subst hzx; simp [Equiv.swap_apply_left]
      · by_cases hzy : z = y
        · subst hzy; simp [hzx, Equiv.swap_apply_right]
        · simp [hzx, hzy, Equiv.swap_apply_of_ne_of_ne hzx hzy]
    have hτ_y : ∀ i : ℕ, 1 ≤ i → i ≤ a → τ^[i] y = f^[i] x := by
      intro i hi1 hile
      induction i with
      | zero => omega
      | succ i ih =>
        cases i with
        | zero => simp [hτ_apply, hxy.symm]
        | succ i' =>
          have hi'lt : i' + 1 < a := by omega
          rw [Function.iterate_succ_apply', ih (by omega) (by omega)]
          have hne_x : f^[i' + 1] x ≠ x := fun heq => by
            have h1 : i' + 1 < Function.minimalPeriod f x := by omega
            have := Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := x) h1 hp_pos
              (by simpa using heq)
            omega
          have hne_y : f^[i' + 1] x ≠ y := fun heq => by
            have h1 : i' + 1 < Function.minimalPeriod f x := by omega
            have := Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := x) h1 ha_lt
              (heq.trans hfa.symm)
            omega
          rw [hτ_apply, if_neg hne_x, if_neg hne_y, ← Function.iterate_succ_apply' f]
    have hτ_per : τ^[a] y = y := (hτ_y a ha_pos le_rfl).trans hfa
    intro hsc
    obtain ⟨m, hm⟩ := (sameCycle_iff_exists_nat_iterate τ y x).mp hsc.symm
    have hm_mod : τ^[m] y = τ^[m % a] y := by
      have hdiv : m = a * (m / a) + m % a := (Nat.div_add_mod m a).symm
      conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply]
      congr 1
      have hmul : ∀ q : ℕ, τ^[a * q] y = y := by
        intro q; induction q with
        | zero => rfl
        | succ q ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hτ_per]
      exact hmul (m / a)
    rw [hm_mod] at hm
    have hmlt : m % a < a := Nat.mod_lt m ha_pos
    by_cases hm0 : m % a = 0
    · rw [hm0] at hm; exact hxy hm.symm
    · rw [hτ_y (m % a) (by omega) (le_of_lt hmlt)] at hm
      have h1 : m % a < Function.minimalPeriod f x := by omega
      have := Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := x) h1 hp_pos
        (by simpa using hm)
      omega
  have h := card_cycles_swap_disjoint τ hdisj_τ
  rw [hback] at h; omega

/-- Reachability dichotomy when deleting a single edge `{u, v}` from a simple graph `H`. -/
private lemma reachable_deleteEdge_dichotomy {α : Type*} (H : SimpleGraph α) {u v : α}
    {w₁ w₂ : α} (hreach : H.Reachable w₁ w₂) :
    let H' := H.deleteEdges {s(u, v)}
    H'.Reachable w₁ w₂ ∨
    (H'.Reachable w₁ u ∧ H'.Reachable v w₂) ∨
    (H'.Reachable w₁ v ∧ H'.Reachable u w₂) := by
  intro H'
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => left; exact SimpleGraph.Reachable.refl _
  | @cons a b c hab p ih =>
    by_cases he : s(a, b) = s(u, v)
    · have hab_eq : (a = u ∧ b = v) ∨ (a = v ∧ b = u) := Sym2.eq_iff.mp he
      rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with h | ⟨_, h2⟩ | ⟨h1, h2⟩
        · right; left; exact ⟨SimpleGraph.Reachable.refl _, h⟩
        · right; left; exact ⟨SimpleGraph.Reachable.refl _, h2⟩
        · left; exact h2
      · rcases ih with h | ⟨h1, h2⟩ | ⟨_, h2⟩
        · right; right; exact ⟨SimpleGraph.Reachable.refl _, h⟩
        · left; exact h2
        · right; right; exact ⟨SimpleGraph.Reachable.refl _, h2⟩
    · have hab' : H'.Adj a b := SimpleGraph.deleteEdges_adj.mpr ⟨hab, by simpa using he⟩
      have hstep : H'.Reachable a b := hab'.reachable
      rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact hstep.trans h
      · right; left; exact ⟨hstep.trans h1, h2⟩
      · right; right; exact ⟨hstep.trans h1, h2⟩

/-- Deleting one edge increases `#ConnectedComponent` by at most 1, and leaves it unchanged if
the two endpoints remain reachable in `H \ {e}`. -/
private lemma card_connectedComponent_deleteEdge {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) {u v : α} :
    let H' := H.deleteEdges {s(u, v)}
    Nat.card H'.ConnectedComponent ≤ Nat.card H.ConnectedComponent + 1 ∧
    (H'.Reachable u v → Nat.card H'.ConnectedComponent = Nat.card H.ConnectedComponent) := by
  intro H'
  have hle : H' ≤ H := SimpleGraph.deleteEdges_le _
  let φ : H'.ConnectedComponent → H.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)
  have hφ_surj : Function.Surjective φ := fun c => by
    induction c using SimpleGraph.ConnectedComponent.ind with | _ w =>
      exact ⟨H'.connectedComponentMk w, rfl⟩
  constructor
  · by_cases huv : H'.Reachable u v
    · have hinj : Function.Injective φ := by
        intro c₁ c₂ hEq
        induction c₁ using SimpleGraph.ConnectedComponent.ind with | _ w₁ =>
        induction c₂ using SimpleGraph.ConnectedComponent.ind with | _ w₂ =>
          have hr : H.Reachable w₁ w₂ := SimpleGraph.ConnectedComponent.exact hEq
          rcases reachable_deleteEdge_dichotomy H (u := u) (v := v) hr with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact SimpleGraph.ConnectedComponent.sound h
          · exact SimpleGraph.ConnectedComponent.sound (h1.trans (huv.trans h2))
          · exact SimpleGraph.ConnectedComponent.sound (h1.trans (huv.symm.trans h2))
      have hcard := Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hφ_surj⟩)
      omega
    · let ψ : H'.ConnectedComponent → Option H.ConnectedComponent := fun c =>
        if c = H'.connectedComponentMk v then none else some (φ c)
      have hinj : Function.Injective ψ := by
        intro c₁ c₂ hEq
        dsimp only [ψ] at hEq
        by_cases h1 : c₁ = H'.connectedComponentMk v <;> by_cases h2 : c₂ = H'.connectedComponentMk v
        · rw [h1, h2]
        · simp [h1, h2] at hEq
        · simp [h1, h2] at hEq
        · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hEq
          induction c₁ using SimpleGraph.ConnectedComponent.ind with | _ w₁ =>
          induction c₂ using SimpleGraph.ConnectedComponent.ind with | _ w₂ =>
            have hr : H.Reachable w₁ w₂ := SimpleGraph.ConnectedComponent.exact hEq
            rcases reachable_deleteEdge_dichotomy H (u := u) (v := v) hr with h | ⟨_, h2'⟩ | ⟨h1', _⟩
            · exact SimpleGraph.ConnectedComponent.sound h
            · exact absurd (SimpleGraph.ConnectedComponent.sound h2'.symm) h2
            · exact absurd (SimpleGraph.ConnectedComponent.sound h1') h1
      have hle_card := Nat.card_le_card_of_injective ψ hinj
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hle_card ⊢
      simp only [Fintype.card_option] at hle_card
      omega
  · intro huv
    have hinj : Function.Injective φ := by
      intro c₁ c₂ hEq
      induction c₁ using SimpleGraph.ConnectedComponent.ind with | _ w₁ =>
      induction c₂ using SimpleGraph.ConnectedComponent.ind with | _ w₂ =>
        have hr : H.Reachable w₁ w₂ := SimpleGraph.ConnectedComponent.exact hEq
        rcases reachable_deleteEdge_dichotomy H (u := u) (v := v) hr with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact SimpleGraph.ConnectedComponent.sound h
        · exact SimpleGraph.ConnectedComponent.sound (h1.trans (huv.trans h2))
        · exact SimpleGraph.ConnectedComponent.sound (h1.trans (huv.symm.trans h2))
    exact Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hφ_surj⟩)

/-- **Purely Combinatorial Euler Bound**: for ANY finite simple graph `H` on `α` with ANY
rotation system `rotH`,
`V + F + I ≤ E + 2 * C`,
where `I` is the number of isolated vertices and `C` is the number of connected components.
(Zero topology, zero Jordan curve theorem — proved by induction on `E`!) -/
theorem euler_le_two_comp_sub_isolated {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (m : ℕ) (H : SimpleGraph α) (rotH : Equiv.Perm H.Dart),
      Nat.card H.edgeSet = m →
      (∀ d e : H.Dart, rotH.SameCycle d e ↔ d.fst = e.fst) →
      Fintype.card α + Nat.card (GenFace rotH) +
          (Finset.univ.filter (fun v : α => ∀ w : α, ¬ H.Adj v w)).card ≤
        m + 2 * Nat.card H.ConnectedComponent := by
  intro m
  induction m with
  | zero =>
    intro H rotH hm0 _
    have hno_adj : ∀ u v : α, ¬ H.Adj u v := by
      intro u v huv
      have hpos : 0 < Nat.card H.edgeSet := by
        rw [Nat.card_pos_iff]
        exact ⟨⟨⟨s(u, v), huv⟩⟩, inferInstance⟩
      omega
    have hno_dart : IsEmpty H.Dart := ⟨fun d => hno_adj d.fst d.snd d.adj⟩
    have hF0 : Nat.card (GenFace rotH) = 0 := by
      have : IsEmpty (GenFace rotH) :=
        ⟨fun q => Quot.liftOn q (fun d => hno_dart.false d) (fun _ _ _ => Subsingleton.elim _ _)⟩
      exact Nat.card_of_isEmpty
    have hI : (Finset.univ.filter (fun v : α => ∀ w : α, ¬ H.Adj v w)).card = Fintype.card α := by
      rw [Finset.filter_true_of_mem (fun v _ w => hno_adj v w), Finset.card_univ]
    have hC : Nat.card H.ConnectedComponent = Fintype.card α := by
      have hbij : Function.Bijective H.connectedComponentMk := by
        refine ⟨?_, fun c => c.ind fun w => ⟨w, rfl⟩⟩
        intro a b hab
        obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hab
        cases p with
        | nil => rfl
        | cons huv _ => exact absurd huv (hno_adj _ _)
      rw [← Nat.card_congr (Equiv.ofBijective H.connectedComponentMk hbij), Nat.card_eq_fintype_card]
    omega
  | succ m ih =>
    intro H rotH hm hrotH
    have hne_edge : H.edgeSet.Nonempty := by
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty] at hem
      rw [hem] at hm; simp at hm
    obtain ⟨e, he⟩ := hne_edge
    induction e using Sym2.ind with | _ u v =>
    have huv : H.Adj u v := he
    have huv_ne : u ≠ v := huv.ne
    let d₀ : H.Dart := ⟨(u, v), huv⟩
    let d₁ : H.Dart := d₀.symm
    have hd01 : d₀ ≠ d₁ := fun h => huv_ne (congrArg (fun d : H.Dart => d.fst) h)
    have hrot_fst : ∀ d : H.Dart, (rotH d).fst = d.fst := fun d =>
      ((hrotH d (rotH d)).mp ((sameCycle_iff_exists_nat_iterate rotH d (rotH d)).mpr ⟨1, rfl⟩)).symm
    have hrot_symm_fst : ∀ d : H.Dart, (rotH.symm d).fst = d.fst := fun d => by
      have := hrot_fst (rotH.symm d); simpa using this.symm
    let H' : SimpleGraph α := H.deleteEdges {s(u, v)}
    have hE' : Nat.card H'.edgeSet = m := by
      have hc : H.edgeFinset.card = H'.edgeFinset.card + 1 := by
        have hfe : H.edgeFinset = insert (s(u, v)) H'.edgeFinset := by
          ext x; simp only [Finset.mem_insert, SimpleGraph.mem_edgeFinset, H', SimpleGraph.edgeSet_deleteEdges,
            Set.mem_sdiff, Set.mem_singleton_iff]
          by_cases hx : x = s(u, v)
          · subst hx; simp [he]
          · simp [hx]
        have hnf : s(u, v) ∉ H'.edgeFinset := by
          simp [H', SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges]
        rw [hfe, Finset.card_insert_of_notMem hnf]
      have hNat1 : Nat.card H.edgeSet = H.edgeFinset.card := by
        rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      have hNat2 : Nat.card H'.edgeSet = H'.edgeFinset.card := by
        rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      omega
    let P : H.Dart → Prop := fun d => d ≠ d₀ ∧ d ≠ d₁
    have hP_iff : ∀ d : H.Dart, P d ↔ s(d.fst, d.snd) ≠ s(u, v) := by
      intro d; constructor
      · intro ⟨h0, h1⟩ hs
        rcases Sym2.eq_iff.mp hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact h0 (SimpleGraph.Dart.ext _ _ (Prod.ext ha hb))
        · exact h1 (SimpleGraph.Dart.ext _ _ (Prod.ext ha hb))
      · intro hs
        refine ⟨fun h0 => hs (by rw [h0]), fun h1 => hs (by rw [h1]; exact Sym2.eq_swap)⟩
    let dartEquiv : H'.Dart ≃ {d : H.Dart // P d} :=
      { toFun := fun d =>
          ⟨⟨d.toProd, (SimpleGraph.deleteEdges_adj.mp d.adj).1⟩,
            (hP_iff _).mpr (by simpa using (SimpleGraph.deleteEdges_adj.mp d.adj).2)⟩
        invFun := fun d =>
          ⟨d.1.toProd, SimpleGraph.deleteEdges_adj.mpr ⟨d.1.adj, by simpa using (hP_iff d.1).mp d.2⟩⟩
        left_inv := fun d => SimpleGraph.Dart.ext _ _ rfl
        right_inv := fun d => Subtype.ext (SimpleGraph.Dart.ext _ _ rfl) }
    have hrot_ret : ∀ z : H.Dart, ¬ P z → (rotH z = z ∨ P (rotH z)) := by
      intro z hz
      have hz01 : z = d₀ ∨ z = d₁ := by by_contra h; push Not at h; exact hz h
      rcases hz01 with rfl | rfl
      · by_cases hfix : rotH d₀ = d₀
        · left; exact hfix
        · right; exact ⟨hfix, fun h => huv_ne ((hrot_fst d₀).symm.trans (congrArg (fun d : H.Dart => d.fst) h))⟩
      · by_cases hfix : rotH d₁ = d₁
        · left; exact hfix
        · right; exact ⟨fun h => huv_ne.symm ((hrot_fst d₁).symm.trans (congrArg (fun d : H.Dart => d.fst) h)), hfix⟩
    have hrot_skip_P : ∀ z : {d : H.Dart // P d},
        P (if P (rotH z.1) then rotH z.1 else rotH (rotH z.1)) := by
      intro z
      by_cases h1 : P (rotH z.1)
      · rwa [if_pos h1]
      · rw [if_neg h1]
        rcases hrot_ret (rotH z.1) h1 with hfix | hP2
        · exfalso
          have hz_eq : rotH z.1 = z.1 := rotH.injective hfix
          rw [hz_eq] at h1; exact h1 z.2
        · exact hP2
    have hrot_symm_skip_P : ∀ z : {d : H.Dart // P d},
        P (if P (rotH.symm z.1) then rotH.symm z.1 else rotH.symm (rotH.symm z.1)) := by
      intro z
      by_cases h1 : P (rotH.symm z.1)
      · rwa [if_pos h1]
      · rw [if_neg h1]
        have h01 : rotH.symm z.1 = d₀ ∨ rotH.symm z.1 = d₁ := by
          by_contra h; push Not at h; exact h1 h
        rcases h01 with heq | heq
        · refine ⟨fun h => ?_, fun h => huv_ne (by
            have hf : (rotH.symm (rotH.symm z.1)).fst = u := by rw [hrot_symm_fst, heq]
            rw [← hf, h]; rfl)⟩
          have hz_eq : rotH.symm z.1 = z.1 := rotH.symm.injective (h.trans heq.symm)
          rw [hz_eq] at h1; exact h1 z.2
        · refine ⟨fun h => huv_ne.symm (by
            have hf : (rotH.symm (rotH.symm z.1)).fst = v := by rw [hrot_symm_fst, heq]; rfl
            rw [← hf, h]), fun h => ?_⟩
          have hz_eq : rotH.symm z.1 = z.1 := rotH.symm.injective (h.trans heq.symm)
          rw [hz_eq] at h1; exact h1 z.2
    let rotSub : Equiv.Perm {d : H.Dart // P d} :=
      { toFun := fun z => ⟨if P (rotH z.1) then rotH z.1 else rotH (rotH z.1), hrot_skip_P z⟩
        invFun := fun z => ⟨if P (rotH.symm z.1) then rotH.symm z.1 else rotH.symm (rotH.symm z.1), hrot_symm_skip_P z⟩
        left_inv := fun z => by
          apply Subtype.ext
          change (if P (rotH.symm (if P (rotH z.1) then rotH z.1 else rotH (rotH z.1)))
            then rotH.symm (if P (rotH z.1) then rotH z.1 else rotH (rotH z.1))
            else rotH.symm (rotH.symm (if P (rotH z.1) then rotH z.1 else rotH (rotH z.1)))) = z.1
          by_cases h1 : P (rotH z.1)
          · simp [h1, z.2]
          · simp [h1]
        right_inv := fun z => by
          apply Subtype.ext
          change (if P (rotH (if P (rotH.symm z.1) then rotH.symm z.1 else rotH.symm (rotH.symm z.1)))
            then rotH (if P (rotH.symm z.1) then rotH.symm z.1 else rotH.symm (rotH.symm z.1))
            else rotH (rotH (if P (rotH.symm z.1) then rotH.symm z.1 else rotH.symm (rotH.symm z.1)))) = z.1
          by_cases h1 : P (rotH.symm z.1)
          · simp [h1, z.2]
          · simp [h1] }
    let rotH' : Equiv.Perm H'.Dart := (dartEquiv.trans rotSub).trans dartEquiv.symm
    have hrotH'_apply : ∀ x : H'.Dart, rotH' x = dartEquiv.symm (rotSub (dartEquiv x)) := fun _ => rfl
    have hrotH'_fst : ∀ x : H'.Dart, (rotH' x).fst = x.fst := fun x => by
      change (if P (rotH (dartEquiv x).1) then rotH (dartEquiv x).1 else rotH (rotH (dartEquiv x).1)).fst =
        (dartEquiv x).1.fst
      split_ifs <;> simp [hrot_fst]
    have hrotH'_cond : ∀ x y : H'.Dart, rotH'.SameCycle x y ↔ x.fst = y.fst := by
      intro x y; constructor
      · intro hsc
        obtain ⟨k, rfl⟩ := (sameCycle_iff_exists_nat_iterate rotH' x y).mp hsc
        clear hsc
        induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply', hrotH'_fst, ihk]
      · intro hfst
        have hscH : rotH.SameCycle (dartEquiv x).1 (dartEquiv y).1 := (hrotH _ _).mpr hfst
        obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_iterate rotH _ _).mp hscH
        have hstep_sub : ∀ (t : ℕ) (a : {d : H.Dart // P d}) (hPm : P (rotH^[t] a.1)),
            rotSub.SameCycle a ⟨rotH^[t] a.1, hPm⟩ := by
          intro t; induction t using Nat.strong_induction_on with | _ t iht =>
            intro a hPm
            cases t with
            | zero => exact Equiv.Perm.SameCycle.refl _ _
            | succ t₁ =>
              by_cases h1 : P (rotH a.1)
              · have hnext : rotSub a = ⟨rotH a.1, h1⟩ := Subtype.ext (by change (if P _ then _ else _) = _; rw [if_pos h1])
                have hsc1 : rotSub.SameCycle a ⟨rotH a.1, h1⟩ := by
                  rw [← hnext]; exact (sameCycle_iff_exists_nat_iterate rotSub _ _).mpr ⟨1, rfl⟩
                have hPm' : P (rotH^[t₁] (⟨rotH a.1, h1⟩ : {d : H.Dart // P d}).1) := by
                  simpa [Function.iterate_succ_apply] using hPm
                refine hsc1.trans ?_
                convert iht t₁ (by omega) ⟨rotH a.1, h1⟩ hPm' using 1
                apply Subtype.ext; simp [Function.iterate_succ_apply]
              · cases t₁ with
                | zero => exact absurd hPm h1
                | succ t₂ =>
                  have h2 : P (rotH (rotH a.1)) := by
                    have := hrot_skip_P a; rwa [if_neg h1] at this
                  have hnext : rotSub a = ⟨rotH (rotH a.1), h2⟩ := Subtype.ext (by change (if P _ then _ else _) = _; rw [if_neg h1])
                  have hsc1 : rotSub.SameCycle a ⟨rotH (rotH a.1), h2⟩ := by
                    rw [← hnext]; exact (sameCycle_iff_exists_nat_iterate rotSub _ _).mpr ⟨1, rfl⟩
                  have hPm' : P (rotH^[t₂] (⟨rotH (rotH a.1), h2⟩ : {d : H.Dart // P d}).1) := by
                    simpa [Function.iterate_succ_apply] using hPm
                  refine hsc1.trans ?_
                  convert iht t₂ (by omega) ⟨rotH (rotH a.1), h2⟩ hPm' using 1
                  apply Subtype.ext; simp [Function.iterate_succ_apply]
        have hscSub := hstep_sub k (dartEquiv x) (by rw [hk]; exact (dartEquiv y).2)
        have heq : (⟨rotH^[k] (dartEquiv x).1, by rw [hk]; exact (dartEquiv y).2⟩ : {d : H.Dart // P d}) = dartEquiv y :=
          Subtype.ext hk
        rw [heq] at hscSub
        obtain ⟨j, hj⟩ := (sameCycle_iff_exists_nat_iterate rotSub _ _).mp hscSub
        refine (sameCycle_iff_exists_nat_iterate rotH' x y).mpr ⟨j, ?_⟩
        have hconj : ∀ t : ℕ, rotH'^[t] x = dartEquiv.symm (rotSub^[t] (dartEquiv x)) := by
          intro t; induction t with
          | zero => simp
          | succ t iht =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hrotH'_apply, iht, Equiv.apply_symm_apply]
        rw [hconj, hj, Equiv.symm_apply_apply]
    have hIH := ih H' rotH' hE' hrotH'_cond
    set fH := genFaceSucc rotH
    set fH' := genFaceSucc rotH'
    let fSub : Equiv.Perm {d : H.Dart // P d} := (dartEquiv.symm.trans fH').trans dartEquiv
    have hfSub_def : ∀ z : {d : H.Dart // P d}, fSub z = dartEquiv (fH' (dartEquiv.symm z)) := fun _ => rfl
    have hF'_eq : Nat.card (GenFace rotH') = Nat.card (Quot fSub.SameCycle) := by
      refine Nat.card_congr (Equiv.ofBijective
        (Quot.lift (fun x : H'.Dart => Quot.mk fSub.SameCycle (dartEquiv x)) (fun a b hab => Quot.sound ?_)) ⟨?_, ?_⟩)
      · obtain ⟨k, rfl⟩ := (sameCycle_iff_exists_nat_iterate fH' a b).mp hab
        clear hab
        refine (sameCycle_iff_exists_nat_iterate fSub _ _).mpr ⟨k, ?_⟩
        induction k with
        | zero => rfl
        | succ k ihk =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hfSub_def, ihk, Equiv.symm_apply_apply]
      · intro q₁ q₂ hq
        induction q₁ using Quot.ind with | _ a =>
        induction q₂ using Quot.ind with | _ b =>
          obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_iterate fSub _ _).mp (quot_sameCycle_exact fSub hq)
          have hiter : ∀ t : ℕ, fSub^[t] (dartEquiv a) = dartEquiv (fH'^[t] a) := by
            intro t; induction t with
            | zero => rfl
            | succ t iht =>
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hfSub_def, iht, Equiv.symm_apply_apply]
          rw [hiter] at hk
          exact Quot.sound ((sameCycle_iff_exists_nat_iterate fH' a b).mpr ⟨k, dartEquiv.injective hk⟩)
      · intro q
        induction q using Quot.ind with | _ z =>
          exact ⟨Quot.mk _ (dartEquiv.symm z), by simp⟩
    have hfSub_apply : ∀ z : {d : H.Dart // P d},
        (fSub z).1 = if P (fH z.1) then fH z.1 else rotH (fH z.1) := by
      intro z
      change (rotSub (dartEquiv (dartEquiv.symm z).symm)).1 = _
      have hsymm : (dartEquiv (dartEquiv.symm z).symm).1 = z.1.symm := rfl
      change (if P (rotH (dartEquiv (dartEquiv.symm z).symm).1)
        then rotH (dartEquiv (dartEquiv.symm z).symm).1
        else rotH (rotH (dartEquiv (dartEquiv.symm z).symm).1)) = _
      rw [hsymm]; rfl
    have hiso_u : (∀ w : α, ¬ H'.Adj u w) ↔ rotH d₀ = d₀ := by
      constructor
      · intro hno
        by_contra hne
        have hP : P (rotH d₀) := (hrot_ret d₀ (fun h => h.1 rfl)).resolve_left hne
        have hadj' : H'.Adj (rotH d₀).fst (rotH d₀).snd :=
          SimpleGraph.deleteEdges_adj.mpr ⟨(rotH d₀).adj, by simpa using (hP_iff _).mp hP⟩
        rw [hrot_fst] at hadj'
        exact hno _ hadj'
      · intro hfix w hw
        have hw' := SimpleGraph.deleteEdges_adj.mp hw
        let e' : H.Dart := ⟨(u, w), hw'.1⟩
        have hsc : rotH.SameCycle d₀ e' := (hrotH d₀ e').mpr rfl
        obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_iterate rotH d₀ e').mp hsc
        have hfixk : ∀ t : ℕ, rotH^[t] d₀ = d₀ := fun t => by
          induction t with | zero => rfl | succ t iht => rw [Function.iterate_succ_apply', iht, hfix]
        rw [hfixk] at hk
        have hP : P e' := (hP_iff e').mpr (fun hs => hw'.2 (Set.mem_singleton_iff.mpr hs))
        exact hP.1 hk.symm
    have hiso_v : (∀ w : α, ¬ H'.Adj v w) ↔ rotH d₁ = d₁ := by
      constructor
      · intro hno
        by_contra hne
        have hP : P (rotH d₁) := (hrot_ret d₁ (fun h => h.2 rfl)).resolve_left hne
        have hadj' : H'.Adj (rotH d₁).fst (rotH d₁).snd :=
          SimpleGraph.deleteEdges_adj.mpr ⟨(rotH d₁).adj, by simpa using (hP_iff _).mp hP⟩
        rw [hrot_fst] at hadj'
        exact hno _ hadj'
      · intro hfix w hw
        have hw' := SimpleGraph.deleteEdges_adj.mp hw
        let e' : H.Dart := ⟨(v, w), hw'.1⟩
        have hsc : rotH.SameCycle d₁ e' := (hrotH d₁ e').mpr rfl
        obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_iterate rotH d₁ e').mp hsc
        have hfixk : ∀ t : ℕ, rotH^[t] d₁ = d₁ := fun t => by
          induction t with | zero => rfl | succ t iht => rw [Function.iterate_succ_apply', iht, hfix]
        rw [hfixk] at hk
        have hP : P e' := (hP_iff e').mpr (fun hs => hw'.2 (Set.mem_singleton_iff.mpr hs))
        exact hP.2 hk.symm
    have hiso_other : ∀ w : α, w ≠ u → w ≠ v → ((∀ z, ¬ H'.Adj w z) ↔ (∀ z, ¬ H.Adj w z)) := by
      intro w hwu hwv; constructor
      · intro hno z hz
        apply hno z; refine SimpleGraph.deleteEdges_adj.mpr ⟨hz, ?_⟩
        simp only [Set.mem_singleton_iff]
        intro hs; rcases Sym2.eq_iff.mp hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hwu rfl; exact hwv rfl]
      · intro hno z hz; exact hno z (SimpleGraph.deleteEdges_adj.mp hz).1
    set I := (Finset.univ.filter (fun w : α => ∀ z : α, ¬ H.Adj w z)).card
    set I' := (Finset.univ.filter (fun w : α => ∀ z : α, ¬ H'.Adj w z)).card
    have hI_diff : I' = I + (if rotH d₀ = d₀ then 1 else 0) + (if rotH d₁ = d₁ then 1 else 0) := by
      set S0 := Finset.univ.filter (fun w : α => ∀ z : α, ¬ H.Adj w z)
      set S' := Finset.univ.filter (fun w : α => ∀ z : α, ¬ H'.Adj w z)
      have hsub : S0 ⊆ S' := fun w hw =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz => (Finset.mem_filter.mp hw).2 z (SimpleGraph.deleteEdges_adj.mp hz).1⟩
      have hsdiff : S' \ S0 = (if rotH d₀ = d₀ then {u} else ∅) ∪ (if rotH d₁ = d₁ then {v} else ∅) := by
        ext w; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, S0, S', Finset.mem_union]
        by_cases hwu : w = u
        · rw [hwu, hiso_u]
          have hnot_u : ¬ ∀ z : α, ¬ H.Adj u z := fun h => h v huv
          by_cases h0 : rotH d₀ = d₀ <;> by_cases h1 : rotH d₁ = d₁ <;> simp [h0, h1, huv_ne, hnot_u]
        · by_cases hwv : w = v
          · rw [hwv, hiso_v]
            have hnot_v : ¬ ∀ z : α, ¬ H.Adj v z := fun h => h u huv.symm
            by_cases h0 : rotH d₀ = d₀ <;> by_cases h1 : rotH d₁ = d₁ <;> simp [h0, h1, huv_ne.symm, hnot_v]
          · rw [hiso_other w hwu hwv]; split_ifs <;> simp [hwu, hwv]
      have hdisj_uv : Disjoint (if rotH d₀ = d₀ then ({u} : Finset α) else ∅)
          (if rotH d₁ = d₁ then ({v} : Finset α) else ∅) := by
        split_ifs <;> simp [huv_ne]
      have hcard_sd := Finset.card_sdiff_add_card_eq_card hsub
      rw [hsdiff, Finset.card_union_of_disjoint hdisj_uv] at hcard_sd
      have hc0 : (if rotH d₀ = d₀ then ({u} : Finset α) else ∅).card = if rotH d₀ = d₀ then 1 else 0 := by
        split_ifs <;> simp
      have hc1 : (if rotH d₁ = d₁ then ({v} : Finset α) else ∅).card = if rotH d₁ = d₁ then 1 else 0 := by
        split_ifs <;> simp
      change S'.card = S0.card + _ + _
      omega
    have hC_bound := card_connectedComponent_deleteEdge H (u := u) (v := v)
    have hC1 : Nat.card H'.ConnectedComponent ≤ Nat.card H.ConnectedComponent + 1 := hC_bound.1
    have hIH' : Fintype.card α + Nat.card (GenFace rotH') + I' ≤ m + 2 * Nat.card H'.ConnectedComponent := by
      convert hIH using 2; dsimp only [I']; congr 1; ext w; simp
    clear hIH
    have hIH := hIH'
    suffices hgoal : Fintype.card α + Nat.card (GenFace rotH) + I ≤ m + 1 + 2 * Nat.card H.ConnectedComponent by
      convert hgoal using 2
    by_cases hu1 : rotH d₀ = d₀
    · by_cases hv1 : rotH d₁ = d₁
      · -- Case 1: `deg u = 1` and `deg v = 1`
        have hF_rel : Nat.card (GenFace rotH') + 1 = Nat.card (GenFace rotH) := by
          rw [hF'_eq]
          have hf0 : fH d₀ = d₁ := hv1
          have hf1 : fH d₁ = d₀ := by change rotH d₁.symm = d₀; rw [SimpleGraph.Dart.symm_symm]; exact hu1
          have hP_inv : ∀ z : H.Dart, P z → P (fH z) := fun z hz =>
            ⟨fun h => hz.2 (fH.injective (h.trans hf1.symm)), fun h => hz.1 (fH.injective (h.trans hf0.symm))⟩
          have hfSub_eq : ∀ z : {d : H.Dart // P d}, (fSub z).1 = fH z.1 := fun z => by
            rw [hfSub_apply, if_pos (hP_inv z.1 z.2)]
          let ψ : Option (Quot fSub.SameCycle) → Quot fH.SameCycle
            | none => Quot.mk fH.SameCycle d₀
            | some q => Quot.lift (fun z : {d : H.Dart // P d} => Quot.mk fH.SameCycle z.1)
                (fun a b hab => Quot.sound (by
                  obtain ⟨k, rfl⟩ := (sameCycle_iff_exists_nat_iterate fSub a b).mp hab
                  clear hab
                  refine (sameCycle_iff_exists_nat_iterate fH a.1 _).mpr ⟨k, ?_⟩
                  induction k with
                  | zero => rfl
                  | succ k ihk => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hfSub_eq, ihk])) q
          have hf_orb0 : ∀ k : ℕ, fH^[k] d₀ = d₀ ∨ fH^[k] d₀ = d₁ := fun k => by
            induction k with
            | zero => left; rfl
            | succ k ihk => rcases ihk with h | h <;> rw [Function.iterate_succ_apply', h]
                            · right; exact hf0
                            · left; exact hf1
          have hbij : Function.Bijective ψ := by
            constructor
            · intro x y hxy
              cases x with
              | none =>
                cases y with
                | none => rfl
                | some q =>
                  exfalso; induction q using Quot.ind with | _ z =>
                    obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_iterate fH d₀ z.1).mp (quot_sameCycle_exact fH hxy)
                    rcases hf_orb0 k with h | h <;> [exact z.2.1 (hk.symm.trans h); exact z.2.2 (hk.symm.trans h)]
              | some q₁ =>
                cases y with
                | none =>
                  exfalso; induction q₁ using Quot.ind with | _ z =>
                    obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_iterate fH d₀ z.1).mp (quot_sameCycle_exact fH hxy).symm
                    rcases hf_orb0 k with h | h <;> [exact z.2.1 (hk.symm.trans h); exact z.2.2 (hk.symm.trans h)]
                | some q₂ =>
                  congr 1; induction q₁ using Quot.ind with | _ a =>
                  induction q₂ using Quot.ind with | _ b =>
                    obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_iterate fH a.1 b.1).mp (quot_sameCycle_exact fH hxy)
                    have hiter : ∀ t : ℕ, (fSub^[t] a).1 = fH^[t] a.1 := fun t => by
                      induction t with
                      | zero => rfl
                      | succ t iht => rw [Function.iterate_succ_apply', hfSub_eq, iht, ← Function.iterate_succ_apply' fH]
                    exact Quot.sound ((sameCycle_iff_exists_nat_iterate fSub a b).mpr ⟨k, Subtype.ext ((hiter k).trans hk)⟩)
            · intro q; induction q using Quot.ind with | _ z =>
              by_cases hPz : P z
              · exact ⟨some (Quot.mk _ ⟨z, hPz⟩), rfl⟩
              · have hz01 : z = d₀ ∨ z = d₁ := by by_contra h; push Not at h; exact hPz h
                rcases hz01 with rfl | rfl
                · exact ⟨none, rfl⟩
                · exact ⟨none, Quot.sound ((sameCycle_iff_exists_nat_iterate fH d₀ d₁).mpr ⟨1, hf0⟩)⟩
          have : Finite (Quot fSub.SameCycle) := Finite.of_surjective (Quot.mk _) Quot.mk_surjective
          have : Finite (Quot fH.SameCycle) := Finite.of_surjective (Quot.mk _) Quot.mk_surjective
          let _ : Fintype (Quot fSub.SameCycle) := Fintype.ofFinite _
          let _ : Fintype (Quot fH.SameCycle) := Fintype.ofFinite _
          have hc := Nat.card_congr (Equiv.ofBijective ψ hbij)
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc ⊢
          simp only [Fintype.card_option] at hc; omega
        simp only [hu1, hv1, ↓reduceIte] at hI_diff
        omega
      · -- Case 2a: `deg u = 1` and `deg v ≥ 2`
        have hF_rel : Nat.card (GenFace rotH') = Nat.card (GenFace rotH) := by
          rw [hF'_eq]
          have hf1 : fH d₁ = d₀ := by change rotH d₁.symm = d₀; rw [SimpleGraph.Dart.symm_symm]; exact hu1
          have hf0P : P (fH d₀) := (hrot_ret d₁ (fun h => h.2 rfl)).resolve_left hv1
          have hret : ∀ z : H.Dart, ¬ P z → P (fH z) ∨ P (fH (fH z)) := by
            intro z hz
            have hz01 : z = d₀ ∨ z = d₁ := by by_contra h; push Not at h; exact hz h
            rcases hz01 with rfl | rfl
            · left; exact hf0P
            · right; rw [hf1]; exact hf0P
          refine card_cycles_first_return fH P hret fSub fun z => Subtype.ext ?_
          rw [hfSub_apply]; dsimp only
          by_cases h1 : P (fH z.1)
          · simp [h1]
          · simp only [h1, ↓reduceIte, ↓reduceDIte]
            have hfz01 : fH z.1 = d₀ ∨ fH z.1 = d₁ := by by_contra h; push Not at h; exact h1 h
            rcases hfz01 with heq | heq
            · exfalso
              have hzs : z.1.symm = d₀ := rotH.injective (heq.trans hu1.symm)
              have hzz : z.1 = d₁ := by have := congrArg SimpleGraph.Dart.symm hzs; simpa using this
              exact z.2.2 hzz
            · have h2 : ¬ P (fH (fH z.1)) := by rw [heq, hf1]; exact fun h => h.1 rfl
              rw [dif_neg h2]; dsimp only; rw [heq, hf1]; rfl
        simp only [hu1, hv1, ↓reduceIte] at hI_diff
        omega
    · by_cases hv1 : rotH d₁ = d₁
      · -- Case 2b: `deg u ≥ 2` and `deg v = 1`
        have hF_rel : Nat.card (GenFace rotH') = Nat.card (GenFace rotH) := by
          rw [hF'_eq]
          have hf0 : fH d₀ = d₁ := hv1
          have hf1P : P (fH d₁) := by
            change P (rotH d₁.symm); rw [SimpleGraph.Dart.symm_symm]
            exact (hrot_ret d₀ (fun h => h.1 rfl)).resolve_left hu1
          have hret : ∀ z : H.Dart, ¬ P z → P (fH z) ∨ P (fH (fH z)) := by
            intro z hz
            have hz01 : z = d₀ ∨ z = d₁ := by by_contra h; push Not at h; exact hz h
            rcases hz01 with rfl | rfl
            · right; rw [hf0]; exact hf1P
            · left; exact hf1P
          refine card_cycles_first_return fH P hret fSub fun z => Subtype.ext ?_
          rw [hfSub_apply]; dsimp only
          by_cases h1 : P (fH z.1)
          · simp [h1]
          · simp only [h1, ↓reduceIte, ↓reduceDIte]
            have hfz01 : fH z.1 = d₀ ∨ fH z.1 = d₁ := by by_contra h; push Not at h; exact h1 h
            rcases hfz01 with heq | heq
            · have h2 : ¬ P (fH (fH z.1)) := by rw [heq, hf0]; exact fun h => h.2 rfl
              rw [dif_neg h2]; dsimp only; rw [heq, hf0]
              change rotH d₀ = rotH d₁.symm; rw [SimpleGraph.Dart.symm_symm]
            · exfalso
              have hzs : z.1.symm = d₁ := rotH.injective (heq.trans hv1.symm)
              have hzz : z.1 = d₀ := by have := congrArg SimpleGraph.Dart.symm hzs; simpa [d₁] using this
              exact z.2.1 hzz
        simp only [hu1, hv1, ↓reduceIte] at hI_diff
        omega
      · -- Cases 3 & 4: `deg u ≥ 2` and `deg v ≥ 2`!
        set τ : Equiv.Perm H.Dart := fH * Equiv.swap d₀ d₁
        have hτ0P : P (τ d₀) := by
          change P (fH (Equiv.swap d₀ d₁ d₀)); rw [Equiv.swap_apply_left]
          change P (rotH d₁.symm); rw [SimpleGraph.Dart.symm_symm]
          exact (hrot_ret d₀ (fun h => h.1 rfl)).resolve_left hu1
        have hτ1P : P (τ d₁) := by
          change P (fH (Equiv.swap d₀ d₁ d₁)); rw [Equiv.swap_apply_right]
          exact (hrot_ret d₁ (fun h => h.2 rfl)).resolve_left hv1
        have hF'_τ : Nat.card (GenFace rotH') = Nat.card (Quot τ.SameCycle) := by
          rw [hF'_eq]
          have hret : ∀ z : H.Dart, ¬ P z → P (τ z) ∨ P (τ (τ z)) := by
            intro z hz
            have hz01 : z = d₀ ∨ z = d₁ := by by_contra h; push Not at h; exact hz h
            rcases hz01 with rfl | rfl <;> left <;> assumption
          refine card_cycles_first_return τ P hret fSub fun z => Subtype.ext ?_
          rw [hfSub_apply]; dsimp only
          have hτz : τ z.1 = fH z.1 := by
            dsimp only [τ]; rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne z.2.1 z.2.2]
          by_cases h1 : P (fH z.1)
          · rw [if_pos h1, dif_pos (by rwa [hτz])]
            exact hτz.symm
          · rw [if_neg h1, dif_neg (by rwa [hτz])]
            have hfz01 : fH z.1 = d₀ ∨ fH z.1 = d₁ := by by_contra h; push Not at h; exact h1 h
            rcases hfz01 with heq | heq
            · have hP2 : P (τ (τ z.1)) := by rw [hτz, heq]; exact hτ0P
              rw [dif_pos hP2]; dsimp only; rw [hτz, heq]
              change rotH d₀ = fH (Equiv.swap d₀ d₁ d₀)
              rw [Equiv.swap_apply_left]; change rotH d₀ = rotH d₁.symm; rw [SimpleGraph.Dart.symm_symm]
            · have hP2 : P (τ (τ z.1)) := by rw [hτz, heq]; exact hτ1P
              rw [dif_pos hP2]; dsimp only; rw [hτz, heq]
              change rotH d₁ = fH (Equiv.swap d₀ d₁ d₁)
              rw [Equiv.swap_apply_right]; rfl
        simp only [hu1, hv1, ↓reduceIte] at hI_diff
        have hF_eq_fH : Nat.card (GenFace rotH) = Nat.card (Quot fH.SameCycle) := rfl
        by_cases hsc : fH.SameCycle d₀ d₁
        · have hF_rel := card_cycles_swap_same fH hd01 hsc
          change Nat.card (Quot τ.SameCycle) = Nat.card (Quot fH.SameCycle) + 1 at hF_rel
          rw [hF'_τ, hF_rel] at hIH
          rw [hF_eq_fH]
          omega
        · have hF_rel := card_cycles_swap_disjoint fH hsc
          change Nat.card (Quot τ.SameCycle) + 1 = Nat.card (Quot fH.SameCycle) at hF_rel
          have huv_reach : H'.Reachable u v := by
            set L := Function.minimalPeriod fH d₀
            have hL_pos : 0 < L := perm_minimalPeriod_pos fH d₀
            have hstep_walk : ∀ k : ℕ, 1 ≤ k → k ≤ L → H'.Reachable v (fH^[k] d₀).fst := by
              intro k hk1 hkle
              induction k with
              | zero => omega
              | succ k ihk =>
                cases k with
                | zero =>
                  have h1 : (fH d₀).fst = v := by change (rotH d₁).fst = v; rw [hrot_fst]; rfl
                  simp [h1]
                | succ k' =>
                  have hk'lt : k' + 1 < L := by omega
                  have hne0 : fH^[k' + 1] d₀ ≠ d₀ := fun heq => by
                    have := Function.iterate_injOn_Iio_minimalPeriod (f := fH) (x := d₀) hk'lt hL_pos (by simpa using heq)
                    omega
                  have hne1 : fH^[k' + 1] d₀ ≠ d₁ := fun heq =>
                    hsc ((sameCycle_iff_exists_nat_iterate fH d₀ d₁).mpr ⟨k' + 1, heq⟩)
                  have hP' : P (fH^[k' + 1] d₀) := ⟨hne0, hne1⟩
                  have hadj' : H'.Adj (fH^[k' + 1] d₀).fst (fH^[k' + 1] d₀).snd :=
                    SimpleGraph.deleteEdges_adj.mpr ⟨(fH^[k' + 1] d₀).adj, by simpa using (hP_iff _).mp hP'⟩
                  have hfst_next : (fH^[k' + 2] d₀).fst = (fH^[k' + 1] d₀).snd := by
                    rw [Function.iterate_succ_apply']; change (rotH (fH^[k' + 1] d₀).symm).fst = _
                    rw [hrot_fst]; rfl
                  rw [hfst_next]
                  exact (ihk (by omega) (by omega)).trans hadj'.reachable
            have hL := hstep_walk L hL_pos le_rfl
            have hper : fH^[L] d₀ = d₀ := Function.iterate_minimalPeriod
            rw [hper] at hL
            exact hL.symm
          have hC_eq : Nat.card H'.ConnectedComponent = Nat.card H.ConnectedComponent := hC_bound.2 huv_reach
          rw [hF'_τ, hC_eq] at hIH
          rw [hF_eq_fH]
          omega

end CombinatorialEuler

/-! ### Part 5B.2: Closed Chain of `4m` Red Triangles when `n = 209` -/

section RedChain

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Pinch dart oriented `(3, 5, 3, 7)` (`rot d = 5`, `rot.symm d = 7`). -/
def IsPinch57 (rot : Equiv.Perm G.Dart) (d : G.Dart) : Prop :=
  vtype rot d.fst = [3, 3, 5, 7] ∧ faceSize rot d = 3 ∧
  faceSize rot (rot d) = 5 ∧ faceSize rot (rot.symm d) = 7

/-- Pinch dart oriented `(3, 7, 3, 5)` (`rot d = 7`, `rot.symm d = 5`). -/
def IsPinch75 (rot : Equiv.Perm G.Dart) (d : G.Dart) : Prop :=
  vtype rot d.fst = [3, 3, 5, 7] ∧ faceSize rot d = 3 ∧
  faceSize rot (rot d) = 7 ∧ faceSize rot (rot.symm d) = 5

/-- Either orientation of a pinch dart. -/
def IsPinch (rot : Equiv.Perm G.Dart) (d : G.Dart) : Prop :=
  IsPinch57 rot d ∨ IsPinch75 rot d

/-- Chain-step bijection `T d = rot (rot (f (rot (f d))))`. -/
def chainStep (rot : Equiv.Perm G.Dart) : Equiv.Perm G.Dart :=
  rot * rot * faceSuccessor rot * rot * faceSuccessor rot

lemma chainStep_apply (rot : Equiv.Perm G.Dart) (d : G.Dart) :
    chainStep rot d = rot (rot (faceSuccessor rot (rot (faceSuccessor rot d)))) := rfl

/-- Existence of an `IsPinch57` dart when `n = 209`. -/
private lemma exists_pinch57_of_n_eq_209 (rot : Equiv.Perm G.Dart)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (_heuler : n + Nat.card (Face rot) = Nat.card G.edgeSet + 2)
    (_hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (_hpos : ∀ v : Fin n, 0 < curvature rot v)
    (_hadm : ∀ v : Fin n, vtype rot v ∈ admissible342) (_hn : n = 209)
    (hex_df : ∃ v : Fin n, isDfaceType (vtype rot v) = true)
    (h5prop : Pent209Prop rot) :
    ∃ r₀ : G.Dart, IsPinch57 rot r₀ := by
  obtain ⟨v₀, hv0⟩ := hex_df
  have h5m : 5 ∈ vtype rot v₀ := by
    simp only [isDfaceType, Bool.or_eq_true, beq_iff_eq] at hv0
    rcases hv0 with h | h <;> rw [h] <;> simp
  obtain ⟨d₅, hd5_fst, hd5_sz⟩ := (mem_vtype_iff rot v₀ 5).mp h5m
  set F := faceOf rot d₅
  have hF5 : faceSizeOf rot F = 5 := hd5_sz
  have hdf_F : ∀ d ∈ dartsOfFace rot F, isDfaceType (vtype rot d.fst) = true := by
    intro d hd
    have hsc : (faceSuccessor rot).SameCycle d₅ d :=
      (faceOf_eq_iff rot d₅ d).mp ((mem_dartsOfFace_iff rot F d).mp hd).symm
    exact h5prop d₅ d hd5_sz hsc (by rw [hd5_fst]; exact hv0)
  -- `P7` parity on `F` produces a pinch vertex `d₀` on `F` with `rot d₀ = 3` and `rot.symm d₀ = 3`!
  let P7 : ℕ → Prop := fun k => k = 7
  have hdisj : ∀ d ∈ dartsOfFace rot F, ¬(P7 (faceSize rot (rot d)) ∧ P7 (faceSize rot (rot.symm d))) := by
    intro d hd ⟨h1, h2⟩
    have hc := count_vtype_ge_two_of_rot_and_rot_symm rot hdeg3 hrot d h1 h2
    have h := hdf_F d hd; simp only [isDfaceType, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h <;> (rw [h] at hc; simp at hc)
  have he := card_endpoints_eq_two_mul_edges rot F P7 hdisj
  have hex_d0 : ∃ d₀ ∈ dartsOfFace rot F, faceSize rot (rot d₀) = 3 ∧ faceSize rot (rot.symm d₀) = 3 := by
    by_contra hnone; push Not at hnone
    have hfilt : (dartsOfFace rot F).filter (fun d => P7 (faceSize rot (rot d)) ∨ P7 (faceSize rot (rot.symm d))) =
        dartsOfFace rot F := by
      refine Finset.filter_true_of_mem fun d hd => ?_
      have hd5 : faceSize rot d = 5 := by rw [← faceSizeOf_faceOf, (mem_dartsOfFace_iff rot F d).mp hd, hF5]
      have h := hdf_F d hd; simp only [isDfaceType, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h567 | h3357
      · have hr := rot_and_rot_symm_of_deg3 rot hdeg3 hrot h567
        rcases hr with ⟨_, ⟨_, h2⟩ | ⟨h1, _⟩⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · right; exact h2
        · left; exact h1
        · omega
        · omega
      · have hp := (deg4_rot_props rot hrot (by rw [h3357]; rfl)).2.2.2.2.2
        rw [h3357, hd5] at hp
        have h1m : faceSize rot (rot d) ∈ [3, 3, 5, 7] := hp.subset (by simp)
        have h3m : faceSize rot (rot.symm d) ∈ [3, 3, 5, 7] := hp.subset (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1m h3m
        have hc5 : (vtype rot d.fst).count 5 = 1 := by rw [h3357]; rfl
        have hr_ne5 : faceSize rot (rot d) ≠ 5 := fun h5 => by
          have : 2 ≤ (vtype rot d.fst).count 5 := by
            rw [count_vtype]
            have hsub : ({d, rot d} : Finset G.Dart) ⊆ (dartsAt G d.fst).filter (fun e => faceSize rot e = 5) := by
              intro e he'; simp only [Finset.mem_insert, Finset.mem_singleton] at he'
              rcases he' with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨(mem_dartsAt_iff _ _).mpr rfl, hd5⟩
              · exact Finset.mem_filter.mpr ⟨(mem_dartsAt_iff _ _).mpr (rot_fst rot hrot d), h5⟩
            linarith [Finset.card_le_card hsub, Finset.card_pair (rot_ne_self rot hdeg3 hrot d).symm]
          omega
        have hl_ne5 : faceSize rot (rot.symm d) ≠ 5 := fun h5 => by
          have : 2 ≤ (vtype rot d.fst).count 5 := by
            rw [count_vtype]
            have hsub : ({d, rot.symm d} : Finset G.Dart) ⊆ (dartsAt G d.fst).filter (fun e => faceSize rot e = 5) := by
              intro e he'; simp only [Finset.mem_insert, Finset.mem_singleton] at he'
              rcases he' with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨(mem_dartsAt_iff _ _).mpr rfl, hd5⟩
              · exact Finset.mem_filter.mpr ⟨(mem_dartsAt_iff _ _).mpr (rot_symm_fst rot hrot d), h5⟩
            linarith [Finset.card_le_card hsub, Finset.card_pair (rot_symm_ne_self rot hdeg3 hrot d).symm]
          omega
        rcases h1m with h1 | h1 | h1 | h1 <;> rcases h3m with h3 | h3 | h3 | h3
        all_goals (try exact absurd h1 hr_ne5)
        all_goals (try exact absurd h3 hl_ne5)
        all_goals (try exact absurd h3 (hnone d hd h1))
        · right; exact h3
        · right; exact h3
        · left; exact h1
        · left; exact h1
        · left; exact h1
    rw [hfilt, card_dartsOfFace, hF5] at he; omega
  obtain ⟨d₀, hd0F, hr0_3, hl0_3⟩ := hex_d0
  have hd0_5 : faceSize rot d₀ = 5 := by rw [← faceSizeOf_faceOf, (mem_dartsOfFace_iff rot F d₀).mp hd0F, hF5]
  have hL0 : vtype rot d₀.fst = [3, 3, 5, 7] := by
    have h := hdf_F d₀ hd0F; simp only [isDfaceType, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h567 | h3357
    · exfalso; have hm := mem_vtype_rot rot hrot d₀; rw [h567, hr0_3] at hm; simp at hm
    · exact h3357
  have hrr0_7 : faceSize rot (rot (rot d₀)) = 7 := by
    have hp := (deg4_rot_props rot hrot (by rw [hL0]; rfl)).2.2.2.2.2
    rw [hL0, hd0_5, hr0_3, hl0_3] at hp; have hs := hp.sum_eq; simp at hs; omega
  refine ⟨rot.symm d₀, ?_, hl0_3, ?_, ?_⟩
  · rw [rot_symm_fst rot hrot]; exact hL0
  · rw [perm_apply_inv]; exact hd0_5
  · rw [(deg4_rot_props rot hrot (by rw [hL0]; rfl)).2.1]; exact hrr0_7

/-- Local step properties of `chainStep` on an `IsPinch` dart when `n = 209`. -/
private lemma chainStep_pinch_props (rot : Equiv.Perm G.Dart)
    (_hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (_heuler : n + Nat.card (Face rot) = Nat.card G.edgeSet + 2)
    (_hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (_hpos : ∀ v : Fin n, 0 < curvature rot v)
    (_hadm : ∀ v : Fin n, vtype rot v ∈ admissible342) (_hn : n = 209)
    (hred209 : Red209Prop rot)
    {d : G.Dart} (hp : IsPinch rot d) :
    let d₁ := faceSuccessor rot d
    let d₂ := faceSuccessor rot d₁
    let t' := faceSuccessor rot (rot d₁)
    (IsPinch57 rot d → IsPinch75 rot (chainStep rot d)) ∧
    (IsPinch75 rot d → IsPinch57 rot (chainStep rot d)) ∧
    vtype rot d₁.fst = [3, 3, 5, 7] ∧
    faceSize rot (rot d₁) = 3 ∧
    vtype rot d₂.fst = [3, 3, 5, 7] ∧
    vtype rot t'.fst = [3, 3, 5, 7] ∧
    faceSize rot t' = 3 ∧
    rot (rot (chainStep rot d)) = t' ∧
    rot (chainStep rot d) = (rot d₁).symm ∧
    faceSuccessor rot d₂ = d ∧
    faceSuccessor rot t' = d₁.symm ∧
    t'.symm = rot (rot d₂) ∧
    chainStep rot (rot (rot (chainStep rot d))) = rot (rot d) := by
  intro d₁ d₂ t'
  have hL0 : vtype rot d.fst = [3, 3, 5, 7] := by rcases hp with h | h <;> exact h.1
  have hd3 : faceSize rot d = 3 := by rcases hp with h | h <;> exact h.2.1
  have hside : (faceSize rot (rot d) = 5 ∧ faceSize rot (rot.symm d) = 7) ∨
      (faceSize rot (rot d) = 7 ∧ faceSize rot (rot.symm d) = 5) := by
    rcases hp with h | h
    · left; exact ⟨h.2.2.1, h.2.2.2⟩
    · right; exact ⟨h.2.2.1, h.2.2.2⟩
  have hred := hred209 hL0 hd3 hside
  have hL1 : vtype rot d₁.fst = [3, 3, 5, 7] := hred.1
  have hd1_r3 : faceSize rot (rot d₁) = 3 := hred.2.1
  have hL2 : vtype rot d₂.fst = [3, 3, 5, 7] := hred.2.2.1
  have hLt' : vtype rot t'.fst = [3, 3, 5, 7] := hred.2.2.2
  have hd1_3 : faceSize rot d₁ = 3 := by rw [faceSize_faceSuccessor, hd3]
  have hd2_3 : faceSize rot d₂ = 3 := by rw [faceSize_faceSuccessor, hd1_3]
  have hfd2 : faceSuccessor rot d₂ = d := by
    have hcyc := faceSuccessor_iterate_faceSize rot d; rw [hd3] at hcyc
    simpa [d₁, d₂, Function.iterate_succ_apply'] using hcyc
  have htri := triApex11 rot (F := faceOf rot d) ((mem_dartsOfFace_iff rot _ d₁).mpr (faceOf_faceSuccessor rot d)) hd1_r3
  have ht'_3 : faceSize rot t' = 3 := htri.1
  have hft' : faceSuccessor rot t' = d₁.symm := htri.2.2.1
  have hts : t'.symm = rot (rot d₂) := by
    rw [htri.2.2.2.2.2.2.1, (deg4_rot_props rot hrot (by rw [hL2]; rfl)).2.1]
  have hrot4_t' : rot (rot (rot (rot t'))) = t' := by
    have h := (deg4_rot_props rot hrot (by rw [hLt']; rfl)).1
    rw [h, perm_apply_inv]
  have hrr_T : rot (rot (chainStep rot d)) = t' := hrot4_t'
  have hr_T : rot (chainStep rot d) = (rot d₁).symm := by
    change rot (rot (rot t')) = (rot d₁).symm
    rw [(deg4_rot_props rot hrot (by rw [hLt']; rfl)).1, htri.2.2.2.1]
  have hTd_fst : (chainStep rot d).fst = t'.fst := by
    change (rot (rot t')).fst = t'.fst; rw [rot_fst rot hrot, rot_fst rot hrot]
  have hTd_L : vtype rot (chainStep rot d).fst = [3, 3, 5, 7] := by rw [hTd_fst]; exact hLt'
  have hTd_l : rot.symm (chainStep rot d) = rot t' := by
    change rot.symm (rot (rot t')) = rot t'; rw [perm_inv_apply]
  have hTd_r : rot (chainStep rot d) = rot.symm t' := by
    change rot (rot (rot t')) = rot.symm t'; exact (deg4_rot_props rot hrot (by rw [hLt']; rfl)).1
  have hrev : chainStep rot (rot (rot (chainStep rot d))) = rot (rot d) := by
    rw [hrr_T]; change rot (rot (faceSuccessor rot (rot (faceSuccessor rot t')))) = rot (rot d)
    rw [hft']
    have hrot_d1s : rot d₁.symm = d₂ := rfl
    rw [hrot_d1s, hfd2]
  have hp57 : IsPinch57 rot d → IsPinch75 rot (chainStep rot d) := by
    rintro ⟨_, _, hr5, hl7⟩
    have hd1_l5 : faceSize rot (rot.symm d₁) = 5 := by rw [faceSize_rot_symm_faceSuccessor, hr5]
    have hd1_rr7 : faceSize rot (rot (rot d₁)) = 7 := by
      have hp' := (deg4_rot_props rot hrot (by rw [hL1]; rfl)).2.2.2.2.2
      rw [hL1, hd1_3, hd1_r3, hd1_l5] at hp'; have hs := hp'.sum_eq; simp at hs; omega
    have hd2_l3 : faceSize rot (rot.symm d₂) = 3 := by rw [faceSize_rot_symm_faceSuccessor, hd1_r3]
    have hd2_r7 : faceSize rot (rot d₂) = 7 := by rw [← faceSize_rot_symm_faceSuccessor, hfd2]; exact hl7
    have hd2_rr5 : faceSize rot (rot (rot d₂)) = 5 := by
      have hp' := (deg4_rot_props rot hrot (by rw [hL2]; rfl)).2.2.2.2.2
      rw [hL2, hd2_3, hd2_r7, hd2_l3] at hp'; have hs := hp'.sum_eq; simp at hs; omega
    have ht'_r5 : faceSize rot (rot t') = 5 := by
      rw [htri.2.2.2.2.2.2.2.2, (deg4_rot_props rot hrot (by rw [hL2]; rfl)).2.1, hd2_rr5]
    have ht'_l7 : faceSize rot (rot.symm t') = 7 := by rw [htri.2.2.2.2.2.1, hd1_rr7]
    have hTd_3 : faceSize rot (chainStep rot d) = 3 := by
      have hp' := (deg4_rot_props rot hrot (by rw [hLt']; rfl)).2.2.2.2.2
      rw [hLt', ht'_3, ht'_r5, ht'_l7] at hp'; have hs := hp'.sum_eq; simp at hs
      change faceSize rot (rot (rot t')) = 3; omega
    exact ⟨hTd_L, hTd_3, by rw [hTd_r, ht'_l7], by rw [hTd_l, ht'_r5]⟩
  have hp75 : IsPinch75 rot d → IsPinch57 rot (chainStep rot d) := by
    rintro ⟨_, _, hr7, hl5⟩
    have hd1_l7 : faceSize rot (rot.symm d₁) = 7 := by rw [faceSize_rot_symm_faceSuccessor, hr7]
    have hd1_rr5 : faceSize rot (rot (rot d₁)) = 5 := by
      have hp' := (deg4_rot_props rot hrot (by rw [hL1]; rfl)).2.2.2.2.2
      rw [hL1, hd1_3, hd1_r3, hd1_l7] at hp'; have hs := hp'.sum_eq; simp at hs; omega
    have hd2_l3 : faceSize rot (rot.symm d₂) = 3 := by rw [faceSize_rot_symm_faceSuccessor, hd1_r3]
    have hd2_r5 : faceSize rot (rot d₂) = 5 := by rw [← faceSize_rot_symm_faceSuccessor, hfd2]; exact hl5
    have hd2_rr7 : faceSize rot (rot (rot d₂)) = 7 := by
      have hp' := (deg4_rot_props rot hrot (by rw [hL2]; rfl)).2.2.2.2.2
      rw [hL2, hd2_3, hd2_r5, hd2_l3] at hp'; have hs := hp'.sum_eq; simp at hs; omega
    have ht'_r7 : faceSize rot (rot t') = 7 := by
      rw [htri.2.2.2.2.2.2.2.2, (deg4_rot_props rot hrot (by rw [hL2]; rfl)).2.1, hd2_rr7]
    have ht'_l5 : faceSize rot (rot.symm t') = 5 := by rw [htri.2.2.2.2.2.1, hd1_rr5]
    have hTd_3 : faceSize rot (chainStep rot d) = 3 := by
      have hp' := (deg4_rot_props rot hrot (by rw [hLt']; rfl)).2.2.2.2.2
      rw [hLt', ht'_3, ht'_r7, ht'_l5] at hp'; have hs := hp'.sum_eq; simp at hs
      change faceSize rot (rot (rot t')) = 3; omega
    exact ⟨hTd_L, hTd_3, by rw [hTd_r, ht'_l5], by rw [hTd_l, ht'_r7]⟩
  exact ⟨hp57, hp75, hL1, hd1_r3, hL2, hLt', ht'_3, hrr_T, hr_T, hfd2, hft', hts, hrev⟩

/-- Structure of a closed red-triangle chain generated by an `IsPinch57` dart `r₀` when `n = 209`.
Gives period `2 * m` (`m ≥ 1`), pairwise distinctness of all `6 * m` vertices `p, a, b`,
pairwise distinctness of all `4 * m` triangles `τ, τ'`, and the reversed starting dart `r₀'` that
swaps the `a`- and `b`-sides! -/
private lemma red_chain_structure (rot : Equiv.Perm G.Dart)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (heuler : n + Nat.card (Face rot) = Nat.card G.edgeSet + 2)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    (hadm : ∀ v : Fin n, vtype rot v ∈ admissible342) (hn : n = 209)
    (hred209 : Red209Prop rot)
    {r₀ : G.Dart} (hr₀ : IsPinch57 rot r₀) :
    let T := chainStep rot
    let L := Function.minimalPeriod T r₀
    ∃ m : ℕ, 1 ≤ m ∧ L = 2 * m ∧
      (∀ k : ℕ, (Even k → IsPinch57 rot (T^[k] r₀)) ∧ (Odd k → IsPinch75 rot (T^[k] r₀))) ∧
      (∀ i j : Fin (2 * m), T^[i.1] r₀ ≠ rot (rot (T^[j.1] r₀))) ∧
      (∀ i j : Fin (2 * m), (T^[i.1] r₀).fst = (T^[j.1] r₀).fst → i = j) ∧
      (∀ i j : Fin (2 * m), (faceSuccessor rot (T^[i.1] r₀)).fst = (faceSuccessor rot (T^[j.1] r₀)).fst → i = j) ∧
      (∀ i j : Fin (2 * m), (faceSuccessor rot (faceSuccessor rot (T^[i.1] r₀))).fst =
        (faceSuccessor rot (faceSuccessor rot (T^[j.1] r₀))).fst → i = j) ∧
      (∀ i j : Fin (2 * m), (T^[i.1] r₀).fst ≠ (faceSuccessor rot (T^[j.1] r₀)).fst) ∧
      (∀ i j : Fin (2 * m), (T^[i.1] r₀).fst ≠ (faceSuccessor rot (faceSuccessor rot (T^[j.1] r₀))).fst) ∧
      (∀ i j : Fin (2 * m), (faceSuccessor rot (T^[i.1] r₀)).fst ≠
        (faceSuccessor rot (faceSuccessor rot (T^[j.1] r₀))).fst) ∧
      (∀ i j : Fin (2 * m), faceOf rot (T^[i.1] r₀) = faceOf rot (T^[j.1] r₀) → i = j) ∧
      (∀ i j : Fin (2 * m), faceOf rot (rot (faceSuccessor rot (T^[i.1] r₀))) =
        faceOf rot (rot (faceSuccessor rot (T^[j.1] r₀))) → i = j) ∧
      (∀ i j : Fin (2 * m), faceOf rot (T^[i.1] r₀) ≠ faceOf rot (rot (faceSuccessor rot (T^[j.1] r₀)))) ∧
      (IsPinch57 rot (rot (rot (T.symm r₀))) ∧
        ∀ k : ℕ, T^[k] (rot (rot (T.symm r₀))) = rot (rot (T^[2 * m - 1 - k % (2 * m)] r₀))) := by
  intro T L
  have hstep := fun {d} hp => chainStep_pinch_props rot hdeg3 hrot heuler hface hpos hadm hn hred209 (d := d) hp
  have hpar : ∀ k : ℕ, (Even k → IsPinch57 rot (T^[k] r₀)) ∧ (Odd k → IsPinch75 rot (T^[k] r₀)) := by
    intro k; induction k with
    | zero => exact ⟨fun _ => hr₀, fun h => by obtain ⟨t, ht⟩ := h; omega⟩
    | succ k ih =>
      constructor
      · intro hev
        have hodd : Odd k := by obtain ⟨t, ht⟩ := hev; exact ⟨t - 1, by omega⟩
        rw [Function.iterate_succ_apply']
        exact (hstep (Or.inr (ih.2 hodd))).2.1 (ih.2 hodd)
      · intro hodd
        have hev : Even k := by obtain ⟨t, ht⟩ := hodd; exact ⟨t, by omega⟩
        rw [Function.iterate_succ_apply']
        exact (hstep (Or.inl (ih.1 hev))).1 (ih.1 hev)
  have hpinch : ∀ k : ℕ, IsPinch rot (T^[k] r₀) := fun k => by
    rcases Nat.even_or_odd k with hev | hodd
    · exact Or.inl ((hpar k).1 hev)
    · exact Or.inr ((hpar k).2 hodd)
  have hL_pos : 0 < L := perm_minimalPeriod_pos T r₀
  have hTL : T^[L] r₀ = r₀ := Function.iterate_minimalPeriod
  have hL_even : Even L := by
    by_contra hnot
    have hodd : Odd L := Nat.not_even_iff_odd.mp hnot
    have h75 := (hpar L).2 hodd
    rw [hTL] at h75
    have h1 := hr₀.2.2.1; have h2 := h75.2.2.1; omega
  obtain ⟨m, hm⟩ := hL_even
  have hm_eq : L = 2 * m := by omega
  have hm_pos : 1 ≤ m := by omega
  have hT_mod : ∀ k : ℕ, T^[k] r₀ = T^[k % (2 * m)] r₀ := fun k => by
    rw [← hm_eq]; exact (Function.iterate_mod_minimalPeriod_eq (f := T) (x := r₀) (n := k)).symm
  have hT_inj : ∀ {i j : ℕ}, i < 2 * m → j < 2 * m → T^[i] r₀ = T^[j] r₀ → i = j := fun {i j} hi hj h =>
    Function.iterate_injOn_Iio_minimalPeriod (f := T) (x := r₀) (show i < L by omega) (show j < L by omega) h
  have hT_2m : T^[2 * m] r₀ = r₀ := by rw [← hm_eq]; exact hTL
  have hT_rev_step : ∀ k : ℕ, T (rot (rot (T^[k + 1] r₀))) = rot (rot (T^[k] r₀)) := fun k => by
    rw [Function.iterate_succ_apply']
    exact (hstep (hpinch k)).2.2.2.2.2.2.2.2.2.2.2.2
  have hT_rev_iter : ∀ s t : ℕ, T^[s] (rot (rot (T^[t + s] r₀))) = rot (rot (T^[t] r₀)) := by
    intro s
    induction s with
    | zero => intro t; rfl
    | succ s ih =>
      intro t
      rw [Function.iterate_succ_apply, show t + (s + 1) = (t + s) + 1 by omega, hT_rev_step, ih t]
  -- Helper: `T x ≠ rot (rot x)` for any pinch dart `x` (else `τ' = τ` on a triangle, impossible!)
  have hno_half_turn : ∀ {x : G.Dart}, IsPinch rot x → T x ≠ rot (rot x) := by
    intro x hx hEq
    have hs := hstep hx
    have hL : vtype rot x.fst = [3, 3, 5, 7] := by rcases hx with h | h <;> exact h.1
    have hrot4x : rot (rot (rot (rot x))) = x := by
      have h := (deg4_rot_props rot hrot (by rw [hL]; rfl)).1; rw [h, perm_apply_inv]
    have ht'_eq : faceSuccessor rot (rot (faceSuccessor rot x)) = x := by
      have h1 := congrArg (fun z => rot (rot z)) hEq
      rw [hs.2.2.2.2.2.2.2.1, hrot4x] at h1; exact h1
    have hsymm_eq : (faceSuccessor rot x).symm = faceSuccessor rot x := by
      have h1 := hs.2.2.2.2.2.2.2.2.2.2.1
      rw [ht'_eq] at h1; exact h1.symm
    exact (faceSuccessor rot x).adj.ne (congrArg (fun z : G.Dart => z.fst) hsymm_eq).symm
  -- 1. No `q i = rot (rot (q j))`!
  have hno_rot2 : ∀ i j : Fin (2 * m), T^[i.1] r₀ ≠ rot (rot (T^[j.1] r₀)) := by
    intro i j hij
    have hrot2_par : ∀ k : ℕ, (Even k → IsPinch75 rot (rot (rot (T^[k] r₀)))) ∧
        (Odd k → IsPinch57 rot (rot (rot (T^[k] r₀)))) := by
      intro k
      have hL : vtype rot (T^[k] r₀).fst = [3, 3, 5, 7] := by rcases hpinch k with h | h <;> exact h.1
      have hdp := deg4_rot_props rot hrot (by rw [hL]; rfl)
      have hfst : (rot (rot (T^[k] r₀))).fst = (T^[k] r₀).fst := by rw [rot_fst rot hrot, rot_fst rot hrot]
      constructor
      · intro hev
        have h57 := (hpar k).1 hev
        have h3 : faceSize rot (rot (rot (T^[k] r₀))) = 3 := by
          have hp' := hdp.2.2.2.2.2; rw [hL, h57.2.1, h57.2.2.1, h57.2.2.2] at hp'
          have hs := hp'.sum_eq; simp at hs; omega
        exact ⟨by rw [hfst]; exact hL, h3, by rw [hdp.1, h57.2.2.2], by rw [perm_inv_apply, h57.2.2.1]⟩
      · intro hodd
        have h75 := (hpar k).2 hodd
        have h3 : faceSize rot (rot (rot (T^[k] r₀))) = 3 := by
          have hp' := hdp.2.2.2.2.2; rw [hL, h75.2.1, h75.2.2.1, h75.2.2.2] at hp'
          have hs := hp'.sum_eq; simp at hs; omega
        exact ⟨by rw [hfst]; exact hL, h3, by rw [hdp.1, h75.2.2.2], by rw [perm_inv_apply, h75.2.2.1]⟩
    set s := if j.1 ≤ i.1 then i.1 - j.1 else i.1 + 2 * m - j.1
    have hTs : T^[s] (T^[j.1] r₀) = rot (rot (T^[j.1] r₀)) := by
      rw [← Function.iterate_add_apply]
      dsimp only [s]; split_ifs with hji
      · rw [show i.1 - j.1 + j.1 = i.1 by omega]; exact hij
      · rw [show i.1 + 2 * m - j.1 + j.1 = i.1 + 2 * m by omega, Function.iterate_add_apply, hT_2m]; exact hij
    have hs_odd : Odd s := by
      by_contra hnot
      have hev : Even s := Nat.not_odd_iff_even.mp hnot
      rcases Nat.even_or_odd j.1 with hj | hj
      · have h57 := (hpar (s + j.1)).1 (hev.add hj)
        have h75 := (hrot2_par j.1).1 hj
        rw [Function.iterate_add_apply, hTs] at h57
        have := h57.2.2.1; have := h75.2.2.1; omega
      · have h75 := (hpar (s + j.1)).2 (hev.add_odd hj)
        have h57 := (hrot2_par j.1).2 hj
        rw [Function.iterate_add_apply, hTs] at h75
        have := h57.2.2.1; have := h75.2.2.1; omega
    obtain ⟨r, hr⟩ := hs_odd
    have hmid : T (T^[j.1 + r] r₀) = rot (rot (T^[j.1 + r] r₀)) := by
      have h1 : T^[r] (T (T^[j.1 + r] r₀)) = T^[s] (T^[j.1] r₀) := by
        rw [← Function.iterate_succ_apply, ← Function.iterate_add_apply, ← Function.iterate_add_apply]
        congr 1; omega
      have h2 : T^[r] (rot (rot (T^[j.1 + r] r₀))) = rot (rot (T^[j.1] r₀)) := hT_rev_iter r j.1
      exact (T.injective.iterate r) (by rw [h1, hTs, ← h2])
    exact hno_half_turn (hpinch (j.1 + r)) hmid
  -- Helper: characterize pinch vertices vs side vertices!
  have hpinch_tri_darts : ∀ {k : ℕ} {x : G.Dart}, x.fst = (T^[k] r₀).fst → faceSize rot x = 3 →
      x = T^[k] r₀ ∨ x = rot (rot (T^[k] r₀)) := by
    intro k x hxf hx3
    have hL : vtype rot (T^[k] r₀).fst = [3, 3, 5, 7] := by rcases hpinch k with h | h <;> exact h.1
    have hdp := deg4_rot_props rot hrot (by rw [hL]; rfl)
    have hdeg4 : Nat.card (G.neighborSet (T^[k] r₀).fst) = 4 := by rw [← vtype_length, hL]; rfl
    have hsc : rot.SameCycle (T^[k] r₀) x := (hrot _ _).mpr hxf.symm
    obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate rot _ _).mp hsc
    have hmod : rot^[t] (T^[k] r₀) = rot^[t % 4] (T^[k] r₀) := by
      have hcyc : rot^[4] (T^[k] r₀) = T^[k] r₀ := by have h := rot_iterate_deg rot hrot (T^[k] r₀); rwa [hdeg4] at h
      have hdiv : t = 4 * (t / 4) + t % 4 := (Nat.div_add_mod t 4).symm
      conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply]
      congr 1
      have hm4 : ∀ q, rot^[4 * q] (T^[k] r₀) = T^[k] r₀ := fun q => by
        induction q with | zero => rfl | succ q ihq => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ihq, hcyc]
      exact hm4 (t / 4)
    rw [hmod] at ht
    have hside_ne3 : faceSize rot (rot (T^[k] r₀)) ≠ 3 ∧ faceSize rot (rot.symm (T^[k] r₀)) ≠ 3 := by
      rcases hpinch k with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩ <;> exact ⟨by omega, by omega⟩
    have ht4 : t % 4 < 4 := Nat.mod_lt t (by omega)
    interval_cases (t % 4)
    · left; exact ht.symm
    · exfalso; rw [← ht] at hx3; exact hside_ne3.1 (by simpa using hx3)
    · right; exact ht.symm
    · exfalso; rw [← ht] at hx3
      have h3 : rot^[3] (T^[k] r₀) = rot.symm (T^[k] r₀) := hdp.1
      rw [h3] at hx3; exact hside_ne3.2 hx3
  -- Helper: uniqueness of the `(3, 3)` dart at any side vertex (`vtype = [3,3,5,7]` with adjacent 3s)!
  have hside_unique_33 : ∀ {u v : G.Dart},
      vtype rot u.fst = [3, 3, 5, 7] → faceSize rot u = 3 → faceSize rot (rot u) = 3 →
      v.fst = u.fst → faceSize rot v = 3 → faceSize rot (rot v) = 3 → v = u := by
    intro u v hLu hu3 hur3 hvf hv3 hvr3
    have hdp := deg4_rot_props rot hrot (by rw [hLu]; rfl)
    have hdeg4 : Nat.card (G.neighborSet u.fst) = 4 := by rw [← vtype_length, hLu]; rfl
    have hsc : rot.SameCycle u v := (hrot _ _).mpr hvf.symm
    obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate rot u v).mp hsc
    have hmod : rot^[t] u = rot^[t % 4] u := by
      have hcyc : rot^[4] u = u := by have h := rot_iterate_deg rot hrot u; rwa [hdeg4] at h
      have hdiv : t = 4 * (t / 4) + t % 4 := (Nat.div_add_mod t 4).symm
      conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply]
      congr 1
      have hm4 : ∀ q, rot^[4 * q] u = u := fun q => by
        induction q with | zero => rfl | succ q ihq => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ihq, hcyc]
      exact hm4 (t / 4)
    rw [hmod] at ht
    have hnon3 : faceSize rot (rot (rot u)) ≠ 3 ∧ faceSize rot (rot.symm u) ≠ 3 := by
      have hp' := hdp.2.2.2.2.2; rw [hLu, hu3, hur3] at hp'
      have h1 : faceSize rot (rot (rot u)) ∈ [5, 7] := by
        have h' := (List.perm_cons 3).mp ((List.perm_cons 3).mp hp')
        exact h'.subset (by simp)
      have h2 : faceSize rot (rot.symm u) ∈ [5, 7] := by
        have h' := (List.perm_cons 3).mp ((List.perm_cons 3).mp hp')
        exact h'.subset (by simp)
      simp at h1 h2; omega
    have ht4 : t % 4 < 4 := Nat.mod_lt t (by omega)
    interval_cases (t % 4)
    · exact ht.symm
    · exfalso; rw [← ht] at hvr3; exact hnon3.1 (by simpa using hvr3)
    · exfalso; rw [← ht] at hv3; exact hnon3.1 (by simpa using hv3)
    · exfalso; rw [← ht] at hv3; have h3 : rot^[3] u = rot.symm u := hdp.1; rw [h3] at hv3; exact hnon3.2 hv3
  -- 2. All `p i` distinct!
  have hp_inj : ∀ i j : Fin (2 * m), (T^[i.1] r₀).fst = (T^[j.1] r₀).fst → i = j := by
    intro i j hij
    have hd3 : faceSize rot (T^[i.1] r₀) = 3 := by rcases hpinch i.1 with h | h <;> exact h.2.1
    rcases hpinch_tri_darts hij hd3 with h | h
    · exact Fin.ext (hT_inj i.2 j.2 h)
    · exact absurd h (hno_rot2 i j)
  -- 3. `p i ≠ a j` and `p i ≠ b j`!
  have hp_ne_a : ∀ i j : Fin (2 * m), (T^[i.1] r₀).fst ≠ (faceSuccessor rot (T^[j.1] r₀)).fst := by
    intro i j hij
    have hs := hstep (hpinch j.1)
    have hd1_3 : faceSize rot (faceSuccessor rot (T^[j.1] r₀)) = 3 := by
      rw [faceSize_faceSuccessor]; rcases hpinch j.1 with h | h <;> exact h.2.1
    have hd1_r3 : faceSize rot (rot (faceSuccessor rot (T^[j.1] r₀))) = 3 := hs.2.2.2.1
    rcases hpinch_tri_darts hij.symm hd1_3 with h | h
    · rw [h] at hd1_r3; rcases hpinch i.1 with ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ <;> omega
    · rw [h] at hd1_r3
      have hL : vtype rot (T^[i.1] r₀).fst = [3, 3, 5, 7] := by rcases hpinch i.1 with h' | h' <;> exact h'.1
      rw [(deg4_rot_props rot hrot (by rw [hL]; rfl)).1] at hd1_r3
      rcases hpinch i.1 with ⟨_, _, _, h2⟩ | ⟨_, _, _, h2⟩ <;> omega
  have hp_ne_b : ∀ i j : Fin (2 * m), (T^[i.1] r₀).fst ≠ (faceSuccessor rot (faceSuccessor rot (T^[j.1] r₀))).fst := by
    intro i j hij
    have hs := hstep (hpinch j.1)
    have hd1s_fst : (faceSuccessor rot (T^[j.1] r₀)).symm.fst = (faceSuccessor rot (faceSuccessor rot (T^[j.1] r₀))).fst :=
      (faceSuccessor_fst rot hrot _).symm
    have hd1s_3 : faceSize rot (faceSuccessor rot (T^[j.1] r₀)).symm = 3 := by
      rw [← faceSize_rot_eq_symm]; exact hs.2.2.2.1
    have hd1s_r3 : faceSize rot (rot (faceSuccessor rot (T^[j.1] r₀)).symm) = 3 := by
      change faceSize rot (faceSuccessor rot (faceSuccessor rot (T^[j.1] r₀))) = 3
      rw [faceSize_faceSuccessor, faceSize_faceSuccessor]; rcases hpinch j.1 with h | h <;> exact h.2.1
    rcases hpinch_tri_darts (hd1s_fst.trans hij.symm) hd1s_3 with h | h
    · rw [h] at hd1s_r3; rcases hpinch i.1 with ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ <;> omega
    · rw [h] at hd1s_r3
      have hL : vtype rot (T^[i.1] r₀).fst = [3, 3, 5, 7] := by rcases hpinch i.1 with h' | h' <;> exact h'.1
      rw [(deg4_rot_props rot hrot (by rw [hL]; rfl)).1] at hd1s_r3
      rcases hpinch i.1 with ⟨_, _, _, h2⟩ | ⟨_, _, _, h2⟩ <;> omega
  -- 4. All `a i` distinct, all `b i` distinct, and `a i ≠ b j`!
  have ha_inj : ∀ i j : Fin (2 * m),
      (faceSuccessor rot (T^[i.1] r₀)).fst = (faceSuccessor rot (T^[j.1] r₀)).fst → i = j := by
    intro i j hij
    have hsi := hstep (hpinch i.1); have hsj := hstep (hpinch j.1)
    have hi3 : faceSize rot (faceSuccessor rot (T^[i.1] r₀)) = 3 := by
      rw [faceSize_faceSuccessor]; rcases hpinch i.1 with h | h <;> exact h.2.1
    have hj3 : faceSize rot (faceSuccessor rot (T^[j.1] r₀)) = 3 := by
      rw [faceSize_faceSuccessor]; rcases hpinch j.1 with h | h <;> exact h.2.1
    have heq := hside_unique_33 hsj.2.2.1 hj3 hsj.2.2.2.1 hij hi3 hsi.2.2.2.1
    exact Fin.ext (hT_inj i.2 j.2 ((faceSuccessor rot).injective heq))
  have hb_inj : ∀ i j : Fin (2 * m),
      (faceSuccessor rot (faceSuccessor rot (T^[i.1] r₀))).fst =
        (faceSuccessor rot (faceSuccessor rot (T^[j.1] r₀))).fst → i = j := by
    intro i j hij
    have hsi := hstep (hpinch i.1); have hsj := hstep (hpinch j.1)
    have hfst_i : (faceSuccessor rot (T^[i.1] r₀)).symm.fst = (faceSuccessor rot (faceSuccessor rot (T^[i.1] r₀))).fst :=
      (faceSuccessor_fst rot hrot _).symm
    have hfst_j : (faceSuccessor rot (T^[j.1] r₀)).symm.fst = (faceSuccessor rot (faceSuccessor rot (T^[j.1] r₀))).fst :=
      (faceSuccessor_fst rot hrot _).symm
    have hi3 : faceSize rot (faceSuccessor rot (T^[i.1] r₀)).symm = 3 := by rw [← faceSize_rot_eq_symm]; exact hsi.2.2.2.1
    have hj3 : faceSize rot (faceSuccessor rot (T^[j.1] r₀)).symm = 3 := by rw [← faceSize_rot_eq_symm]; exact hsj.2.2.2.1
    have hir3 : faceSize rot (rot (faceSuccessor rot (T^[i.1] r₀)).symm) = 3 := by
      change faceSize rot (faceSuccessor rot (faceSuccessor rot (T^[i.1] r₀))) = 3
      rw [faceSize_faceSuccessor, faceSize_faceSuccessor]; rcases hpinch i.1 with h | h <;> exact h.2.1
    have hjr3 : faceSize rot (rot (faceSuccessor rot (T^[j.1] r₀)).symm) = 3 := by
      change faceSize rot (faceSuccessor rot (faceSuccessor rot (T^[j.1] r₀))) = 3
      rw [faceSize_faceSuccessor, faceSize_faceSuccessor]; rcases hpinch j.1 with h | h <;> exact h.2.1
    have heq := hside_unique_33 (by rw [hfst_j]; exact hsj.2.2.2.2.1) hj3 hjr3
      (hfst_i.trans (hij.trans hfst_j.symm)) hi3 hir3
    have hd1_eq : faceSuccessor rot (T^[i.1] r₀) = faceSuccessor rot (T^[j.1] r₀) := by
      have := congrArg SimpleGraph.Dart.symm heq; simpa using this
    exact Fin.ext (hT_inj i.2 j.2 ((faceSuccessor rot).injective hd1_eq))
  have ha_ne_b : ∀ i j : Fin (2 * m),
      (faceSuccessor rot (T^[i.1] r₀)).fst ≠ (faceSuccessor rot (faceSuccessor rot (T^[j.1] r₀))).fst := by
    intro i j hij
    have hsi := hstep (hpinch i.1); have hsj := hstep (hpinch j.1)
    have hfst_j : (faceSuccessor rot (T^[j.1] r₀)).symm.fst = (faceSuccessor rot (faceSuccessor rot (T^[j.1] r₀))).fst :=
      (faceSuccessor_fst rot hrot _).symm
    have hi3 : faceSize rot (faceSuccessor rot (T^[i.1] r₀)) = 3 := by
      rw [faceSize_faceSuccessor]; rcases hpinch i.1 with h | h <;> exact h.2.1
    have hj3 : faceSize rot (faceSuccessor rot (T^[j.1] r₀)).symm = 3 := by rw [← faceSize_rot_eq_symm]; exact hsj.2.2.2.1
    have hjr3 : faceSize rot (rot (faceSuccessor rot (T^[j.1] r₀)).symm) = 3 := by
      change faceSize rot (faceSuccessor rot (faceSuccessor rot (T^[j.1] r₀))) = 3
      rw [faceSize_faceSuccessor, faceSize_faceSuccessor]; rcases hpinch j.1 with h | h <;> exact h.2.1
    have heq := hside_unique_33 (by rw [hfst_j]; exact hsj.2.2.2.2.1) hj3 hjr3
      (hij.trans hfst_j.symm) hi3 hsi.2.2.2.1
    -- `d₁ i = (d₁ j).symm` ⇒ `t' i = q j` ⇒ `rot² (q (i + 1)) = q j`, contradicting `hno_rot2`!
    have ht'_eq : faceSuccessor rot (rot (faceSuccessor rot (T^[i.1] r₀))) = T^[j.1] r₀ := by
      rw [heq]; change faceSuccessor rot (faceSuccessor rot (faceSuccessor rot (T^[j.1] r₀))) = _
      exact hsj.2.2.2.2.2.2.2.2.2.1
    have hnext : rot (rot (T^[(i.1 + 1) % (2 * m)] r₀)) = T^[j.1] r₀ := by
      rw [← hT_mod (i.1 + 1), Function.iterate_succ_apply', hsi.2.2.2.2.2.2.2.1, ht'_eq]
    exact hno_rot2 j ⟨(i.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ hnext.symm
  -- 5. All `4 * m` triangles `τ i = faceOf (q i)` and `τ' i = faceOf (rot (f (q i)))` are pairwise distinct!
  have htri_unique_pinch : ∀ {d e : G.Dart}, faceOf rot d = faceOf rot e → faceSize rot d = 3 →
      (∃ k : Fin (2 * m), d.fst = (T^[k.1] r₀).fst) →
      (∃ k' : Fin (2 * m), e.fst = (T^[k'.1] r₀).fst) →
      (∀ t : ℕ, t = 1 ∨ t = 2 → ∀ k : Fin (2 * m), ((faceSuccessor rot)^[t] d).fst ≠ (T^[k.1] r₀).fst) →
      d = e := by
    intro d e hfe hd3 _ ⟨k', hk'⟩ hnot12
    have hsc : (faceSuccessor rot).SameCycle d e := (faceOf_eq_iff rot d e).mp hfe
    obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate (faceSuccessor rot) d e).mp hsc
    have hmod : (faceSuccessor rot)^[t] d = (faceSuccessor rot)^[t % 3] d := by
      have hcyc : (faceSuccessor rot)^[3] d = d := by rw [← hd3]; exact faceSuccessor_iterate_faceSize rot d
      have hdiv : t = 3 * (t / 3) + t % 3 := (Nat.div_add_mod t 3).symm
      conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply]
      congr 1
      have hm3 : ∀ q, (faceSuccessor rot)^[3 * q] d = d := fun q => by
        induction q with | zero => rfl | succ q ihq => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ihq, hcyc]
      exact hm3 (t / 3)
    rw [hmod] at ht
    have ht3 : t % 3 < 3 := Nat.mod_lt t (by omega)
    interval_cases (t % 3)
    · exact ht
    · exfalso; exact hnot12 1 (Or.inl rfl) k' (by rw [ht, hk'])
    · exfalso; exact hnot12 2 (Or.inr rfl) k' (by rw [ht, hk'])
  have htau_inj : ∀ i j : Fin (2 * m), faceOf rot (T^[i.1] r₀) = faceOf rot (T^[j.1] r₀) → i = j := by
    intro i j hij
    have hd3 : faceSize rot (T^[i.1] r₀) = 3 := by rcases hpinch i.1 with h | h <;> exact h.2.1
    have heq := htri_unique_pinch hij hd3 ⟨i, rfl⟩ ⟨j, rfl⟩ (fun t ht k => by
      rcases ht with rfl | rfl
      · exact (hp_ne_a k i).symm
      · exact (hp_ne_b k i).symm)
    exact Fin.ext (hT_inj i.2 j.2 heq)
  have htau'_eq_t' : ∀ i : Fin (2 * m),
      faceOf rot (rot (faceSuccessor rot (T^[i.1] r₀))) = faceOf rot (rot (rot (T^[(i.1 + 1) % (2 * m)] r₀))) := by
    intro i
    have hsi := hstep (hpinch i.1)
    rw [← hT_mod (i.1 + 1), Function.iterate_succ_apply', hsi.2.2.2.2.2.2.2.1, faceOf_faceSuccessor]
  have ht'_nonpinch : ∀ i : Fin (2 * m), ∀ t : ℕ, t = 1 ∨ t = 2 → ∀ k : Fin (2 * m),
      ((faceSuccessor rot)^[t] (faceSuccessor rot (rot (faceSuccessor rot (T^[i.1] r₀))))).fst ≠ (T^[k.1] r₀).fst := by
    intro i t ht k
    have hsi := hstep (hpinch i.1)
    rcases ht with rfl | rfl
    · simp only [Function.iterate_one, hsi.2.2.2.2.2.2.2.2.2.2.1]
      change (faceSuccessor rot (T^[i.1] r₀)).snd ≠ (T^[k.1] r₀).fst
      rw [← faceSuccessor_fst rot hrot]; exact (hp_ne_b k i).symm
    · have h2 : (faceSuccessor rot)^[2] (faceSuccessor rot (rot (faceSuccessor rot (T^[i.1] r₀)))) =
          rot (faceSuccessor rot (T^[i.1] r₀)) := by
        rw [Function.iterate_succ_apply', Function.iterate_one, hsi.2.2.2.2.2.2.2.2.2.2.1]
        change rot (faceSuccessor rot (T^[i.1] r₀)).symm.symm = _; rw [SimpleGraph.Dart.symm_symm]
      rw [h2, rot_fst rot hrot]; exact (hp_ne_a k i).symm
  have htau'_inj : ∀ i j : Fin (2 * m),
      faceOf rot (rot (faceSuccessor rot (T^[i.1] r₀))) = faceOf rot (rot (faceSuccessor rot (T^[j.1] r₀))) → i = j := by
    intro i j hij
    have hsi := hstep (hpinch i.1); have hsj := hstep (hpinch j.1)
    let i1 : Fin (2 * m) := ⟨(i.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
    let j1 : Fin (2 * m) := ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
    have hfi : faceOf rot (faceSuccessor rot (rot (faceSuccessor rot (T^[i.1] r₀)))) =
        faceOf rot (faceSuccessor rot (rot (faceSuccessor rot (T^[j.1] r₀)))) := by
      rw [faceOf_faceSuccessor, faceOf_faceSuccessor]; exact hij
    have hfst_ti : (faceSuccessor rot (rot (faceSuccessor rot (T^[i.1] r₀)))).fst = (T^[i1.1] r₀).fst := by
      rw [← hsi.2.2.2.2.2.2.2.1, rot_fst rot hrot, rot_fst rot hrot, ← Function.iterate_succ_apply' T, hT_mod]
    have hfst_tj : (faceSuccessor rot (rot (faceSuccessor rot (T^[j.1] r₀)))).fst = (T^[j1.1] r₀).fst := by
      rw [← hsj.2.2.2.2.2.2.2.1, rot_fst rot hrot, rot_fst rot hrot, ← Function.iterate_succ_apply' T, hT_mod]
    have heq := htri_unique_pinch hfi hsi.2.2.2.2.2.2.1 ⟨i1, hfst_ti⟩ ⟨j1, hfst_tj⟩ (ht'_nonpinch i)
    have hT_eq : T^[i.1 + 1] r₀ = T^[j.1 + 1] r₀ := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg (fun z => rot (rot z)) heq
    have hi1j1 : (i.1 + 1) % (2 * m) = (j.1 + 1) % (2 * m) :=
      hT_inj (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (by rw [← hT_mod, ← hT_mod]; exact hT_eq)
    apply Fin.ext
    by_cases hi1 : i.1 + 1 < 2 * m <;> by_cases hj1 : j.1 + 1 < 2 * m
    · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hi1j1; omega
    · have : j.1 + 1 = 2 * m := by omega
      rw [Nat.mod_eq_of_lt hi1, this, Nat.mod_self] at hi1j1; omega
    · have : i.1 + 1 = 2 * m := by omega
      rw [this, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hi1j1; omega
    · omega
  have htau_ne_tau' : ∀ i j : Fin (2 * m),
      faceOf rot (T^[i.1] r₀) ≠ faceOf rot (rot (faceSuccessor rot (T^[j.1] r₀))) := by
    intro i j hij
    have hsj := hstep (hpinch j.1)
    let j1 : Fin (2 * m) := ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
    have hfi : faceOf rot (T^[i.1] r₀) = faceOf rot (faceSuccessor rot (rot (faceSuccessor rot (T^[j.1] r₀)))) := by
      rw [faceOf_faceSuccessor]; exact hij
    have hd3 : faceSize rot (T^[i.1] r₀) = 3 := by rcases hpinch i.1 with h | h <;> exact h.2.1
    have hfst_tj : (faceSuccessor rot (rot (faceSuccessor rot (T^[j.1] r₀)))).fst = (T^[j1.1] r₀).fst := by
      rw [← hsj.2.2.2.2.2.2.2.1, rot_fst rot hrot, rot_fst rot hrot, ← Function.iterate_succ_apply' T, hT_mod]
    have heq := htri_unique_pinch hfi hd3 ⟨i, rfl⟩ ⟨j1, hfst_tj⟩ (fun t ht k => by
      rcases ht with rfl | rfl
      · exact (hp_ne_a k i).symm
      · exact (hp_ne_b k i).symm)
    rw [← hsj.2.2.2.2.2.2.2.1, ← Function.iterate_succ_apply' T, hT_mod (j.1 + 1)] at heq
    exact hno_rot2 i j1 heq
  -- 6. Reversed starting dart `r₀' = rot (rot (T.symm r₀))` is `IsPinch57` with reversed orbit!
  have hTsymm_eq : T.symm r₀ = T^[2 * m - 1] r₀ := by
    apply T.injective
    rw [perm_apply_inv, ← Function.iterate_succ_apply' T, show (2 * m - 1).succ = 2 * m by omega, hT_2m]
  have hr₀'_57 : IsPinch57 rot (rot (rot (T.symm r₀))) := by
    rw [hTsymm_eq]
    have hodd : Odd (2 * m - 1) := ⟨m - 1, by omega⟩
    have h75 := (hpar (2 * m - 1)).2 hodd
    have hdp := deg4_rot_props rot hrot (by rw [h75.1]; rfl)
    have hfst : (rot (rot (T^[2 * m - 1] r₀))).fst = (T^[2 * m - 1] r₀).fst := by rw [rot_fst rot hrot, rot_fst rot hrot]
    have h3 : faceSize rot (rot (rot (T^[2 * m - 1] r₀))) = 3 := by
      have hp' := hdp.2.2.2.2.2; rw [h75.1, h75.2.1, h75.2.2.1, h75.2.2.2] at hp'
      have hs := hp'.sum_eq; simp at hs; omega
    exact ⟨by rw [hfst]; exact h75.1, h3, by rw [hdp.1, h75.2.2.2], by rw [perm_inv_apply, h75.2.2.1]⟩
  have hr₀'_2m : T^[2 * m] (rot (rot (T.symm r₀))) = rot (rot (T.symm r₀)) := by
    rw [hTsymm_eq]
    have h1 : T^[2 * m - 1] (rot (rot (T^[2 * m - 1] r₀))) = rot (rot r₀) := by
      simpa using hT_rev_iter (2 * m - 1) 0
    have h2 : T (rot (rot r₀)) = rot (rot (T^[2 * m - 1] r₀)) := by
      have h := hT_rev_step (2 * m - 1)
      rw [show 2 * m - 1 + 1 = 2 * m by omega, hT_2m] at h; exact h
    calc T^[2 * m] (rot (rot (T^[2 * m - 1] r₀)))
        = T^[(2 * m - 1) + 1] (rot (rot (T^[2 * m - 1] r₀))) := by congr 1; omega
      _ = T (T^[2 * m - 1] (rot (rot (T^[2 * m - 1] r₀)))) := Function.iterate_succ_apply' T _ _
      _ = rot (rot (T^[2 * m - 1] r₀)) := by rw [h1, h2]
  have hr₀'_orb : ∀ k : ℕ, T^[k] (rot (rot (T.symm r₀))) = rot (rot (T^[2 * m - 1 - k % (2 * m)] r₀)) := by
    intro k
    have hmod_r : T^[k] (rot (rot (T.symm r₀))) = T^[k % (2 * m)] (rot (rot (T.symm r₀))) := by
      have hdiv : k = 2 * m * (k / (2 * m)) + k % (2 * m) := (Nat.div_add_mod k (2 * m)).symm
      conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply]
      congr 1
      have hm2 : ∀ q, T^[2 * m * q] (rot (rot (T.symm r₀))) = rot (rot (T.symm r₀)) := fun q => by
        induction q with | zero => rfl | succ q ihq => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ihq, hr₀'_2m]
      exact hm2 (k / (2 * m))
    rw [hmod_r, hTsymm_eq]
    have hklt : k % (2 * m) < 2 * m := Nat.mod_lt k (by omega)
    have hsum : (2 * m - 1 - k % (2 * m)) + k % (2 * m) = 2 * m - 1 := by omega
    have h := hT_rev_iter (k % (2 * m)) (2 * m - 1 - k % (2 * m))
    rw [hsum] at h; exact h
  exact ⟨m, hm_pos, hm_eq, hpar, hno_rot2, hp_inj, ha_inj, hb_inj, hp_ne_a, hp_ne_b, ha_ne_b,
    htau_inj, htau'_inj, htau_ne_tau', hr₀'_57, hr₀'_orb⟩

end RedChain

/-! ### Part 5B.3: Cut Graph `G_cut` and Spherical Component Split (`K_a ⊔ K_b`) -/

section CutGraphSplit

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Standard handshaking identity `2 * |E(H)| = |H.Dart|` for any finite simple graph `H`. -/
private lemma two_mul_card_edgeSet_eq_card_dart {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) : 2 * Nat.card H.edgeSet = Nat.card H.Dart := by
  have : Finite H.Dart := Finite.of_injective SimpleGraph.Dart.toProd (fun _ _ h => SimpleGraph.Dart.ext _ _ h)
  let _ : Fintype H.Dart := Fintype.ofFinite H.Dart
  have h1 : Nat.card H.Dart = (Finset.univ : Finset H.Dart).card := Nat.card_eq_fintype_card
  have h2 : Nat.card H.edgeSet = H.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [h1, h2]
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset H.Dart)) (t := H.edgeFinset) (f := SimpleGraph.Dart.edge)
    (fun d _ => SimpleGraph.mem_edgeFinset.mpr d.adj)
  rw [hfib]
  have htwo : ∀ e ∈ H.edgeFinset, ((Finset.univ : Finset H.Dart).filter (fun d => d.edge = e)).card = 2 := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    have huv : H.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    let d₀ : H.Dart := ⟨(u, v), huv⟩
    have hne : d₀ ≠ d₀.symm := fun h => huv.ne (congrArg (fun d : H.Dart => d.fst) h)
    have heq : (Finset.univ : Finset H.Dart).filter (fun d => d.edge = s(u, v)) = {d₀, d₀.symm} := by
      ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h
        rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)
        · right; exact SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)
      · rintro (rfl | rfl)
        · rfl
        · exact Sym2.eq_swap
    rw [heq, Finset.card_pair hne]
  rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul]; ring

/-- Bundled witness of a closed red-triangle chain of period `2 * m` (`m ≥ 1`). -/
private structure ChainWitness (rot : Equiv.Perm G.Dart) where
  m : ℕ
  hm_pos : 1 ≤ m
  r₀ : G.Dart
  hr₀ : IsPinch57 rot r₀
  hper : Function.minimalPeriod (chainStep rot) r₀ = 2 * m
  hpar : ∀ k : ℕ, (Even k → IsPinch57 rot ((chainStep rot)^[k] r₀)) ∧
                  (Odd k → IsPinch75 rot ((chainStep rot)^[k] r₀))
  hstep : ∀ k : ℕ,
    let d := (chainStep rot)^[k] r₀
    let d₁ := faceSuccessor rot d
    let d₂ := faceSuccessor rot d₁
    let t' := faceSuccessor rot (rot d₁)
    vtype rot d₁.fst = [3, 3, 5, 7] ∧
    faceSize rot (rot d₁) = 3 ∧
    vtype rot d₂.fst = [3, 3, 5, 7] ∧
    vtype rot t'.fst = [3, 3, 5, 7] ∧
    faceSize rot t' = 3 ∧
    rot (rot (chainStep rot d)) = t' ∧
    rot (chainStep rot d) = (rot d₁).symm ∧
    faceSuccessor rot d₂ = d ∧
    faceSuccessor rot t' = d₁.symm ∧
    t'.symm = rot (rot d₂)
  hno_rot2 : ∀ i j : Fin (2 * m), (chainStep rot)^[i.1] r₀ ≠ rot (rot ((chainStep rot)^[j.1] r₀))
  hp_inj : ∀ i j : Fin (2 * m), ((chainStep rot)^[i.1] r₀).fst = ((chainStep rot)^[j.1] r₀).fst → i = j
  ha_inj : ∀ i j : Fin (2 * m), (faceSuccessor rot ((chainStep rot)^[i.1] r₀)).fst =
      (faceSuccessor rot ((chainStep rot)^[j.1] r₀)).fst → i = j
  hb_inj : ∀ i j : Fin (2 * m), (faceSuccessor rot (faceSuccessor rot ((chainStep rot)^[i.1] r₀))).fst =
      (faceSuccessor rot (faceSuccessor rot ((chainStep rot)^[j.1] r₀))).fst → i = j
  hp_ne_a : ∀ i j : Fin (2 * m), ((chainStep rot)^[i.1] r₀).fst ≠ (faceSuccessor rot ((chainStep rot)^[j.1] r₀)).fst
  hp_ne_b : ∀ i j : Fin (2 * m), ((chainStep rot)^[i.1] r₀).fst ≠
      (faceSuccessor rot (faceSuccessor rot ((chainStep rot)^[j.1] r₀))).fst
  ha_ne_b : ∀ i j : Fin (2 * m), (faceSuccessor rot ((chainStep rot)^[i.1] r₀)).fst ≠
      (faceSuccessor rot (faceSuccessor rot ((chainStep rot)^[j.1] r₀))).fst
  htau_inj : ∀ i j : Fin (2 * m), faceOf rot ((chainStep rot)^[i.1] r₀) = faceOf rot ((chainStep rot)^[j.1] r₀) → i = j
  htau'_inj : ∀ i j : Fin (2 * m), faceOf rot (rot (faceSuccessor rot ((chainStep rot)^[i.1] r₀))) =
      faceOf rot (rot (faceSuccessor rot ((chainStep rot)^[j.1] r₀))) → i = j
  htau_ne_tau' : ∀ i j : Fin (2 * m), faceOf rot ((chainStep rot)^[i.1] r₀) ≠
      faceOf rot (rot (faceSuccessor rot ((chainStep rot)^[j.1] r₀)))

private def ChainWitness.q {rot : Equiv.Perm G.Dart} (W : ChainWitness rot) (k : Fin (2 * W.m)) : G.Dart :=
  (chainStep rot)^[k.1] W.r₀

private def ChainWitness.d1 {rot : Equiv.Perm G.Dart} (W : ChainWitness rot) (k : Fin (2 * W.m)) : G.Dart :=
  faceSuccessor rot (W.q k)

private def ChainWitness.d2 {rot : Equiv.Perm G.Dart} (W : ChainWitness rot) (k : Fin (2 * W.m)) : G.Dart :=
  faceSuccessor rot (W.d1 k)

private def ChainWitness.rd1 {rot : Equiv.Perm G.Dart} (W : ChainWitness rot) (k : Fin (2 * W.m)) : G.Dart :=
  rot (W.d1 k)

private def ChainWitness.t' {rot : Equiv.Perm G.Dart} (W : ChainWitness rot) (k : Fin (2 * W.m)) : G.Dart :=
  faceSuccessor rot (W.rd1 k)

private def ChainWitness.p {rot : Equiv.Perm G.Dart} (W : ChainWitness rot) (k : Fin (2 * W.m)) : Fin n :=
  (W.q k).fst

private def ChainWitness.a {rot : Equiv.Perm G.Dart} (W : ChainWitness rot) (k : Fin (2 * W.m)) : Fin n :=
  (W.d1 k).fst

private def ChainWitness.b {rot : Equiv.Perm G.Dart} (W : ChainWitness rot) (k : Fin (2 * W.m)) : Fin n :=
  (W.d2 k).fst

private def ChainWitness.succ {rot : Equiv.Perm G.Dart} (W : ChainWitness rot) (k : Fin (2 * W.m)) : Fin (2 * W.m) :=
  ⟨(k.1 + 1) % (2 * W.m), Nat.mod_lt _ (by have := W.hm_pos; omega)⟩

private def ChainWitness.pred {rot : Equiv.Perm G.Dart} (W : ChainWitness rot) (k : Fin (2 * W.m)) : Fin (2 * W.m) :=
  ⟨if k.1 = 0 then 2 * W.m - 1 else k.1 - 1, by have := W.hm_pos; split_ifs <;> omega⟩

private lemma ChainWitness.succ_pred {rot : Equiv.Perm G.Dart} (W : ChainWitness rot) (k : Fin (2 * W.m)) :
    W.succ (W.pred k) = k := by
  apply Fin.ext; dsimp only [ChainWitness.succ, ChainWitness.pred]
  have hm := W.hm_pos
  split_ifs with h0
  · rw [show 2 * W.m - 1 + 1 = 2 * W.m by omega, Nat.mod_self]; omega
  · rw [show k.1 - 1 + 1 = k.1 by omega, Nat.mod_eq_of_lt k.2]

private lemma ChainWitness.pred_succ {rot : Equiv.Perm G.Dart} (W : ChainWitness rot) (k : Fin (2 * W.m)) :
    W.pred (W.succ k) = k := by
  apply Fin.ext; dsimp only [ChainWitness.succ, ChainWitness.pred]
  have hm := W.hm_pos
  by_cases hlt : k.1 + 1 < 2 * W.m
  · simp [Nat.mod_eq_of_lt hlt]
  · have heq : k.1 + 1 = 2 * W.m := by omega
    simp [heq]; omega

private lemma ChainWitness.chainStep_q {rot : Equiv.Perm G.Dart} (W : ChainWitness rot) (k : Fin (2 * W.m)) :
    chainStep rot (W.q k) = W.q (W.succ k) := by
  dsimp only [ChainWitness.q, ChainWitness.succ]
  rw [← Function.iterate_succ_apply' (chainStep rot)]
  have hmod := Function.iterate_mod_minimalPeriod_eq (f := chainStep rot) (x := W.r₀) (n := k.1 + 1)
  rw [W.hper] at hmod; exact hmod.symm

private lemma ChainWitness.q_pinch {rot : Equiv.Perm G.Dart} (W : ChainWitness rot) (k : Fin (2 * W.m)) :
    IsPinch rot (W.q k) := by
  rcases Nat.even_or_odd k.1 with hev | hodd
  · exact Or.inl ((W.hpar k.1).1 hev)
  · exact Or.inr ((W.hpar k.1).2 hodd)

private lemma ChainWitness.vtype_p {rot : Equiv.Perm G.Dart} (W : ChainWitness rot) (k : Fin (2 * W.m)) :
    vtype rot (W.p k) = [3, 3, 5, 7] := by
  rcases W.q_pinch k with h | h <;> exact h.1

private lemma ChainWitness.t'_eq_rot2_q_succ {rot : Equiv.Perm G.Dart} (W : ChainWitness rot) (k : Fin (2 * W.m)) :
    W.t' k = rot (rot (W.q (W.succ k))) := by
  rw [← W.chainStep_q k]; exact (W.hstep k.1).2.2.2.2.2.1.symm

private lemma ChainWitness.rd1_symm_eq_rot_q_succ {rot : Equiv.Perm G.Dart} (W : ChainWitness rot) (k : Fin (2 * W.m)) :
    (W.rd1 k).symm = rot (W.q (W.succ k)) := by
  rw [← W.chainStep_q k]; exact (W.hstep k.1).2.2.2.2.2.2.1.symm

private lemma ChainWitness.d2_symm_eq_rot_symm_q {rot : Equiv.Perm G.Dart} (W : ChainWitness rot) (k : Fin (2 * W.m)) :
    (W.d2 k).symm = rot.symm (W.q k) := by
  have h := rot_symm_faceSuccessor rot (W.d2 k)
  have hfd : faceSuccessor rot (W.d2 k) = W.q k := (W.hstep k.1).2.2.2.2.2.2.2.1
  rw [hfd] at h; exact h.symm

private lemma ChainWitness.q_symm_eq_rot_symm_d1 {rot : Equiv.Perm G.Dart} (W : ChainWitness rot) (k : Fin (2 * W.m)) :
    (W.q k).symm = rot.symm (W.d1 k) := (rot_symm_faceSuccessor rot (W.q k)).symm

private lemma ChainWitness.d1_symm_eq_rot_symm_d2 {rot : Equiv.Perm G.Dart} (W : ChainWitness rot) (k : Fin (2 * W.m)) :
    (W.d1 k).symm = rot.symm (W.d2 k) := (rot_symm_faceSuccessor rot (W.d1 k)).symm

private lemma ChainWitness.rot_t'_symm {rot : Equiv.Perm G.Dart}
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (W : ChainWitness rot) (k : Fin (2 * W.m)) :
    rot (W.t' k).symm = (W.d1 k).symm := by
  have hts : (W.t' k).symm = rot (rot (W.d2 k)) := (W.hstep k.1).2.2.2.2.2.2.2.2.2
  have hL2 : vtype rot (W.d2 k).fst = [3, 3, 5, 7] := (W.hstep k.1).2.2.1
  rw [hts, (deg4_rot_props rot hrot (d := W.d2 k) (by rw [hL2]; rfl)).1, W.d1_symm_eq_rot_symm_d2]

/-- Deleted interior `(3, 3)` darts of the chain. -/
private def ChainWitness.isDel {rot : Equiv.Perm G.Dart} (W : ChainWitness rot) (d : G.Dart) : Prop :=
  ∃ k : Fin (2 * W.m), d = W.d1 k ∨ d = (W.d1 k).symm

private lemma ChainWitness.isDel_symm {rot : Equiv.Perm G.Dart} (W : ChainWitness rot) (d : G.Dart) :
    W.isDel d.symm ↔ W.isDel d := by
  constructor <;> rintro ⟨k, h | h⟩
  · exact ⟨k, Or.inr (by have := congrArg SimpleGraph.Dart.symm h; simpa using this)⟩
  · exact ⟨k, Or.inl (by have := congrArg SimpleGraph.Dart.symm h; simpa using this)⟩
  · exact ⟨k, Or.inr (by rw [h])⟩
  · exact ⟨k, Or.inl (by rw [h, SimpleGraph.Dart.symm_symm])⟩

/-- Pinch vertices of the chain. -/
private def ChainWitness.isPinchV {rot : Equiv.Perm G.Dart} (W : ChainWitness rot) (v : Fin n) : Prop :=
  ∃ k : Fin (2 * W.m), W.p k = v

/-- Vertex type of the cut graph `G_cut`: non-pinch vertices plus two copies `(k, false)` (`a`-side)
and `(k, true)` (`b`-side) of each pinch vertex `p k`. -/
private abbrev CutVert {rot : Equiv.Perm G.Dart} (W : ChainWitness rot) : Type :=
  {v : Fin n // ¬ W.isPinchV v} ⊕ (Fin (2 * W.m) × Bool)

private def ChainWitness.projCut {rot : Equiv.Perm G.Dart} (W : ChainWitness rot) : CutVert W → Fin n
  | Sum.inl v => v.1
  | Sum.inr (k, _) => W.p k

/-- Map every dart `d` of `G` to its starting vertex in `CutVert W`. -/
private noncomputable def ChainWitness.srcCut {rot : Equiv.Perm G.Dart} (W : ChainWitness rot)
    (d : G.Dart) : CutVert W :=
  if h : W.isPinchV d.fst then
    let k := Classical.choose h
    Sum.inr (k, decide (d = rot (rot (W.q k)) ∨ d = rot.symm (W.q k)))
  else Sum.inl ⟨d.fst, h⟩

private lemma ChainWitness.projCut_srcCut {rot : Equiv.Perm G.Dart} (W : ChainWitness rot) (d : G.Dart) :
    W.projCut (W.srcCut d) = d.fst := by
  unfold ChainWitness.srcCut
  split_ifs with h
  · exact Classical.choose_spec h
  · rfl

private lemma ChainWitness.srcCut_of_pinch {rot : Equiv.Perm G.Dart} (W : ChainWitness rot)
    {d : G.Dart} {k : Fin (2 * W.m)} (hfst : d.fst = W.p k) :
    W.srcCut d = Sum.inr (k, decide (d = rot (rot (W.q k)) ∨ d = rot.symm (W.q k))) := by
  have h : W.isPinchV d.fst := ⟨k, hfst.symm⟩
  unfold ChainWitness.srcCut; rw [dif_pos h]
  have hk : Classical.choose h = k := W.hp_inj _ _ ((Classical.choose_spec h).trans hfst)
  simp [hk]

private lemma ChainWitness.srcCut_q {rot : Equiv.Perm G.Dart}
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (W : ChainWitness rot) (k : Fin (2 * W.m)) :
    W.srcCut (W.q k) = Sum.inr (k, false) := by
  rw [W.srcCut_of_pinch (k := k) rfl]
  have hdp := deg4_rot_props rot hrot (d := W.q k) (by change (vtype rot (W.p k)).length = 4; rw [W.vtype_p k]; rfl)
  have h1 : W.q k ≠ rot (rot (W.q k)) := hdp.2.2.1.symm
  have h2 : W.q k ≠ rot.symm (W.q k) := fun h => hdp.2.2.2.2.1 (by
    have h' := congrArg rot h; rw [perm_apply_inv] at h'
    have h'' := congrArg rot h'; exact h''.trans (h'.trans h))
  simp [h1, h2]

private lemma ChainWitness.srcCut_rot_q {rot : Equiv.Perm G.Dart}
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (W : ChainWitness rot) (k : Fin (2 * W.m)) :
    W.srcCut (rot (W.q k)) = Sum.inr (k, false) := by
  rw [W.srcCut_of_pinch (k := k) (rot_fst rot hrot _)]
  have hdp := deg4_rot_props rot hrot (d := W.q k) (by change (vtype rot (W.p k)).length = 4; rw [W.vtype_p k]; rfl)
  simp [hdp.2.2.2.1.symm, rot_ne_rot_symm rot hdeg3 hrot (W.q k)]

private lemma ChainWitness.srcCut_rot2_q {rot : Equiv.Perm G.Dart}
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (W : ChainWitness rot) (k : Fin (2 * W.m)) :
    W.srcCut (rot (rot (W.q k))) = Sum.inr (k, true) := by
  rw [W.srcCut_of_pinch (k := k) (by rw [rot_fst rot hrot, rot_fst rot hrot]; rfl)]
  simp

private lemma ChainWitness.srcCut_rot_symm_q {rot : Equiv.Perm G.Dart}
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (W : ChainWitness rot) (k : Fin (2 * W.m)) :
    W.srcCut (rot.symm (W.q k)) = Sum.inr (k, true) := by
  rw [W.srcCut_of_pinch (k := k) (rot_symm_fst rot hrot _)]
  simp

/-- The cut graph `G_cut` on `CutVert W`. -/
private noncomputable def ChainWitness.Gcut {rot : Equiv.Perm G.Dart} (W : ChainWitness rot) :
    SimpleGraph (CutVert W) where
  Adj x y := ∃ d : G.Dart, ¬ W.isDel d ∧ W.srcCut d = x ∧ W.srcCut d.symm = y
  symm := ⟨fun _ _ ⟨d, hnd, h1, h2⟩ => ⟨d.symm, (W.isDel_symm d).not.mpr hnd, h2, by simpa using h1⟩⟩
  loopless := ⟨fun _ ⟨d, _, h1, h2⟩ =>
    have ha := W.projCut_srcCut d
    have hb := W.projCut_srcCut d.symm
    d.adj.ne (ha.symm.trans ((congrArg W.projCut (h1.trans h2.symm)).trans hb))⟩

/-- Canonical dart bijection `W.Gcut.Dart ≃ {d : G.Dart // ¬ W.isDel d}`! -/
private noncomputable def ChainWitness.cutDartEquiv {rot : Equiv.Perm G.Dart} (W : ChainWitness rot) :
    W.Gcut.Dart ≃ {d : G.Dart // ¬ W.isDel d} where
  toFun e := ⟨Classical.choose e.adj, (Classical.choose_spec e.adj).1⟩
  invFun d := ⟨(W.srcCut d.1, W.srcCut d.1.symm), ⟨d.1, d.2, rfl, rfl⟩⟩
  left_inv e := by
    apply SimpleGraph.Dart.ext; apply Prod.ext
    · exact (Classical.choose_spec e.adj).2.1
    · exact (Classical.choose_spec e.adj).2.2
  right_inv d := by
    apply Subtype.ext
    have hspec := Classical.choose_spec (show W.Gcut.Adj (W.srcCut d.1) (W.srcCut d.1.symm) from ⟨d.1, d.2, rfl, rfl⟩)
    apply SimpleGraph.Dart.ext; apply Prod.ext
    · have h1 := congrArg W.projCut hspec.2.1; simpa [W.projCut_srcCut] using h1
    · have h2 := congrArg W.projCut hspec.2.2; simpa [W.projCut_srcCut] using h2

private lemma ChainWitness.cutDartEquiv_symm_fst {rot : Equiv.Perm G.Dart} (W : ChainWitness rot)
    (d : {d : G.Dart // ¬ W.isDel d}) : (W.cutDartEquiv.symm d).fst = W.srcCut d.1 := rfl

private lemma ChainWitness.cutDartEquiv_symm_symm {rot : Equiv.Perm G.Dart} (W : ChainWitness rot)
    (d : {d : G.Dart // ¬ W.isDel d}) :
    (W.cutDartEquiv.symm d).symm = W.cutDartEquiv.symm ⟨d.1.symm, (W.isDel_symm d.1).not.mpr d.2⟩ := by
  apply SimpleGraph.Dart.ext; apply Prod.ext <;> simp [ChainWitness.cutDartEquiv]

/-- At any vertex `p k`, the 4 darts of `G` are `{q k, rot (q k), rot² (q k), rot.symm (q k)}`. -/
private lemma ChainWitness.dart_at_pinch_cases {rot : Equiv.Perm G.Dart}
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (W : ChainWitness rot) {k : Fin (2 * W.m)} {d : G.Dart} (hfst : d.fst = W.p k) :
    d = W.q k ∨ d = rot (W.q k) ∨ d = rot (rot (W.q k)) ∨ d = rot.symm (W.q k) := by
  have hdp := deg4_rot_props rot hrot (d := W.q k) (by change (vtype rot (W.p k)).length = 4; rw [W.vtype_p k]; rfl)
  have hdeg4 : Nat.card (G.neighborSet (W.p k)) = 4 := by rw [← vtype_length, W.vtype_p k]; rfl
  obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate rot (W.q k) d).mp ((hrot _ _).mpr hfst.symm)
  have hmod : rot^[t] (W.q k) = rot^[t % 4] (W.q k) := by
    have hcyc : rot^[4] (W.q k) = W.q k := by
      have h := rot_iterate_deg rot hrot (W.q k)
      change rot^[Nat.card (G.neighborSet (W.p k))] (W.q k) = W.q k at h
      rwa [hdeg4] at h
    have hdiv : t = 4 * (t / 4) + t % 4 := (Nat.div_add_mod t 4).symm
    conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply]
    congr 1
    have hm4 : ∀ q, rot^[4 * q] (W.q k) = W.q k := fun q => by
      induction q with | zero => rfl | succ q ihq => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ihq, hcyc]
    exact hm4 (t / 4)
  rw [hmod] at ht
  have ht4 : t % 4 < 4 := Nat.mod_lt t (by omega)
  interval_cases (t % 4)
  · left; exact ht.symm
  · right; left; exact ht.symm
  · right; right; left; exact ht.symm
  · right; right; right; rw [← ht]; exact hdp.1

/-- Deleted darts never start at pinch vertices, and consecutive `rot`-images are never both deleted. -/
private lemma ChainWitness.not_isPinchV_of_isDel {rot : Equiv.Perm G.Dart}
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (W : ChainWitness rot) {d : G.Dart} (hd : W.isDel d) : ¬ W.isPinchV d.fst := by
  rintro ⟨k, hk⟩
  rcases hd with ⟨j, rfl | rfl⟩
  · exact W.hp_ne_a k j hk
  · have hfst : (W.d1 j).symm.fst = W.b j := (faceSuccessor_fst rot hrot _).symm
    exact W.hp_ne_b k j (hk.trans hfst)

private lemma ChainWitness.not_isDel_rot_of_isDel {rot : Equiv.Perm G.Dart}
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (W : ChainWitness rot) {d : G.Dart} (hd : W.isDel d) : ¬ W.isDel (rot d) := by
  intro hd'
  have hfst : (rot d).fst = d.fst := rot_fst rot hrot d
  rcases hd with ⟨i, rfl | rfl⟩ <;> rcases hd' with ⟨j, h | h⟩
  · have hij : i = j := W.ha_inj i j (by change (W.d1 i).fst = (W.d1 j).fst; rw [← hfst, h])
    subst hij; exact rot_ne_self rot hdeg3 hrot (W.d1 i) h
  · have hbj : (W.d1 j).symm.fst = W.b j := (faceSuccessor_fst rot hrot _).symm
    exact W.ha_ne_b i j (by change (W.d1 i).fst = W.b j; rw [← hfst, h, hbj])
  · have hbi : (W.d1 i).symm.fst = W.b i := (faceSuccessor_fst rot hrot _).symm
    exact W.ha_ne_b j i (by change (W.d1 j).fst = W.b i; rw [← hbi, ← hfst, h])
  · have hbi : (W.d1 i).symm.fst = W.b i := (faceSuccessor_fst rot hrot _).symm
    have hbj : (W.d1 j).symm.fst = W.b j := (faceSuccessor_fst rot hrot _).symm
    have hij : i = j := W.hb_inj i j (by change W.b i = W.b j; rw [← hbi, ← hfst, h, hbj])
    subst hij; exact rot_ne_self rot hdeg3 hrot (W.d1 i).symm h

private lemma ChainWitness.not_isDel_rot_symm_of_isDel {rot : Equiv.Perm G.Dart}
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (W : ChainWitness rot) {d : G.Dart} (hd : W.isDel d) : ¬ W.isDel (rot.symm d) := fun h' => by
  have := W.not_isDel_rot_of_isDel hdeg3 hrot h'
  rw [perm_apply_inv] at this; exact this hd

/-- Raw forward rotation map on `G.Dart` implementing `rot_cut` on kept darts. -/
private noncomputable def ChainWitness.rotCutRaw {rot : Equiv.Perm G.Dart} (W : ChainWitness rot)
    (d : G.Dart) : G.Dart :=
  if h : W.isPinchV d.fst then
    let k := Classical.choose h
    if d = W.q k then rot (W.q k)
    else if d = rot (W.q k) then W.q k
    else if d = rot (rot (W.q k)) then rot.symm (W.q k)
    else rot (rot (W.q k))
  else if W.isDel (rot d) then rot (rot d)
  else rot d

/-- Raw inverse rotation map on `G.Dart` implementing `rot_cut.symm` on kept darts. -/
private noncomputable def ChainWitness.rotCutInvRaw {rot : Equiv.Perm G.Dart} (W : ChainWitness rot)
    (d : G.Dart) : G.Dart :=
  if h : W.isPinchV d.fst then
    let k := Classical.choose h
    if d = W.q k then rot (W.q k)
    else if d = rot (W.q k) then W.q k
    else if d = rot (rot (W.q k)) then rot.symm (W.q k)
    else rot (rot (W.q k))
  else if W.isDel (rot.symm d) then rot.symm (rot.symm d)
  else rot.symm d

private lemma ChainWitness.rotCutRaw_at_pinch {rot : Equiv.Perm G.Dart}
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (W : ChainWitness rot) (k : Fin (2 * W.m)) :
    W.rotCutRaw (W.q k) = rot (W.q k) ∧
    W.rotCutRaw (rot (W.q k)) = W.q k ∧
    W.rotCutRaw (rot (rot (W.q k))) = rot.symm (W.q k) ∧
    W.rotCutRaw (rot.symm (W.q k)) = rot (rot (W.q k)) := by
  have hdp := deg4_rot_props rot hrot (d := W.q k) (by change (vtype rot (W.p k)).length = 4; rw [W.vtype_p k]; rfl)
  have hq_ne_rq : W.q k ≠ rot (W.q k) := (rot_ne_self rot hdeg3 hrot _).symm
  have hq_ne_r2q : W.q k ≠ rot (rot (W.q k)) := hdp.2.2.1.symm
  have hq_ne_rsq : W.q k ≠ rot.symm (W.q k) := (rot_symm_ne_self rot hdeg3 hrot _).symm
  have hrq_ne_r2q : rot (W.q k) ≠ rot (rot (W.q k)) := hdp.2.2.2.1.symm
  have hrq_ne_rsq : rot (W.q k) ≠ rot.symm (W.q k) := rot_ne_rot_symm rot hdeg3 hrot _
  have hr2q_ne_rsq : rot (rot (W.q k)) ≠ rot.symm (W.q k) := hdp.2.2.2.2.1
  have hpick : ∀ {d : G.Dart} (hfst : d.fst = W.p k),
      W.rotCutRaw d = if d = W.q k then rot (W.q k) else if d = rot (W.q k) then W.q k
        else if d = rot (rot (W.q k)) then rot.symm (W.q k) else rot (rot (W.q k)) := by
    intro d hfst
    have h : W.isPinchV d.fst := ⟨k, hfst.symm⟩
    unfold ChainWitness.rotCutRaw; rw [dif_pos h]
    have hk : Classical.choose h = k := W.hp_inj _ _ ((Classical.choose_spec h).trans hfst)
    simp [hk]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpick rfl]; simp
  · rw [hpick (rot_fst rot hrot _)]; simp [hq_ne_rq.symm]
  · rw [hpick (by rw [rot_fst rot hrot, rot_fst rot hrot]; rfl)]; simp [hq_ne_r2q.symm, hrq_ne_r2q.symm]
  · rw [hpick (rot_symm_fst rot hrot _)]; simp [hq_ne_rsq.symm, hrq_ne_rsq.symm, hr2q_ne_rsq.symm]

private lemma ChainWitness.rotCutInvRaw_at_pinch {rot : Equiv.Perm G.Dart}
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (W : ChainWitness rot) (k : Fin (2 * W.m)) :
    W.rotCutInvRaw (W.q k) = rot (W.q k) ∧
    W.rotCutInvRaw (rot (W.q k)) = W.q k ∧
    W.rotCutInvRaw (rot (rot (W.q k))) = rot.symm (W.q k) ∧
    W.rotCutInvRaw (rot.symm (W.q k)) = rot (rot (W.q k)) := by
  have heq : ∀ {d : G.Dart}, W.isPinchV d.fst → W.rotCutInvRaw d = W.rotCutRaw d := fun h => by
    unfold ChainWitness.rotCutInvRaw ChainWitness.rotCutRaw; rw [dif_pos h, dif_pos h]
  have h1 := W.rotCutRaw_at_pinch hdeg3 hrot k
  exact ⟨(heq ⟨k, rfl⟩).trans h1.1, (heq ⟨k, (rot_fst rot hrot _).symm⟩).trans h1.2.1,
    (heq ⟨k, by rw [rot_fst rot hrot, rot_fst rot hrot]; rfl⟩).trans h1.2.2.1,
    (heq ⟨k, (rot_symm_fst rot hrot _).symm⟩).trans h1.2.2.2⟩

private lemma ChainWitness.rotCutRaw_srcCut {rot : Equiv.Perm G.Dart}
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (W : ChainWitness rot) (d : G.Dart) :
    W.srcCut (W.rotCutRaw d) = W.srcCut d := by
  by_cases hp : W.isPinchV d.fst
  · obtain ⟨k, hk⟩ := hp
    have h4 := W.rotCutRaw_at_pinch hdeg3 hrot k
    rcases W.dart_at_pinch_cases hrot hk.symm with rfl | rfl | rfl | rfl
    · rw [h4.1, W.srcCut_rot_q hdeg3 hrot, W.srcCut_q hrot]
    · rw [h4.2.1, W.srcCut_q hrot, W.srcCut_rot_q hdeg3 hrot]
    · rw [h4.2.2.1, W.srcCut_rot_symm_q hrot, W.srcCut_rot2_q hrot]
    · rw [h4.2.2.2, W.srcCut_rot2_q hrot, W.srcCut_rot_symm_q hrot]
  · unfold ChainWitness.rotCutRaw; rw [dif_neg hp]
    split_ifs
    · have hfst : (rot (rot d)).fst = d.fst := by rw [rot_fst rot hrot, rot_fst rot hrot]
      unfold ChainWitness.srcCut; rw [dif_neg hp, dif_neg (by rwa [hfst])]; simp [hfst]
    · have hfst : (rot d).fst = d.fst := rot_fst rot hrot d
      unfold ChainWitness.srcCut; rw [dif_neg hp, dif_neg (by rwa [hfst])]; simp [hfst]

private lemma ChainWitness.not_isDel_rotCutRaw {rot : Equiv.Perm G.Dart}
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (W : ChainWitness rot) {d : G.Dart} (_hd : ¬ W.isDel d) : ¬ W.isDel (W.rotCutRaw d) := by
  by_cases hp : W.isPinchV d.fst
  · intro hdel
    have hfst : (W.rotCutRaw d).fst = d.fst := by
      have := congrArg W.projCut (W.rotCutRaw_srcCut hdeg3 hrot d)
      simpa [W.projCut_srcCut] using this
    exact W.not_isPinchV_of_isDel hrot hdel (by rwa [hfst])
  · unfold ChainWitness.rotCutRaw; rw [dif_neg hp]
    split_ifs with h1
    · exact W.not_isDel_rot_of_isDel hdeg3 hrot h1
    · exact h1

private lemma ChainWitness.not_isDel_rotCutInvRaw {rot : Equiv.Perm G.Dart}
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (W : ChainWitness rot) {d : G.Dart} (hd : ¬ W.isDel d) : ¬ W.isDel (W.rotCutInvRaw d) := by
  by_cases hp : W.isPinchV d.fst
  · have hEq : W.rotCutInvRaw d = W.rotCutRaw d := by
      unfold ChainWitness.rotCutInvRaw ChainWitness.rotCutRaw; rw [dif_pos hp, dif_pos hp]
    rw [hEq]; exact W.not_isDel_rotCutRaw hdeg3 hrot hd
  · unfold ChainWitness.rotCutInvRaw; rw [dif_neg hp]
    split_ifs with h1
    · exact W.not_isDel_rot_symm_of_isDel hdeg3 hrot h1
    · exact h1

/-- Induced rotation permutation on `{d : G.Dart // ¬ W.isDel d}` and on `W.Gcut.Dart`. -/
private noncomputable def ChainWitness.rotCutSub {rot : Equiv.Perm G.Dart}
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (W : ChainWitness rot) : Equiv.Perm {d : G.Dart // ¬ W.isDel d} where
  toFun d := ⟨W.rotCutRaw d.1, W.not_isDel_rotCutRaw hdeg3 hrot d.2⟩
  invFun d := ⟨W.rotCutInvRaw d.1, W.not_isDel_rotCutInvRaw hdeg3 hrot d.2⟩
  left_inv d := by
    apply Subtype.ext; dsimp only
    by_cases hp : W.isPinchV d.1.fst
    · obtain ⟨k, hk⟩ := hp
      have hf := W.rotCutRaw_at_pinch hdeg3 hrot k
      have hi := W.rotCutInvRaw_at_pinch hdeg3 hrot k
      rcases W.dart_at_pinch_cases hrot hk.symm with h | h | h | h <;> rw [h]
      · rw [hf.1, hi.2.1]
      · rw [hf.2.1, hi.1]
      · rw [hf.2.2.1, hi.2.2.2]
      · rw [hf.2.2.2, hi.2.2.1]
    · unfold ChainWitness.rotCutRaw; rw [dif_neg hp]
      split_ifs with h1
      · have hp2 : ¬ W.isPinchV (rot (rot d.1)).fst := by rw [rot_fst rot hrot, rot_fst rot hrot]; exact hp
        unfold ChainWitness.rotCutInvRaw; rw [dif_neg hp2, perm_inv_apply, if_pos h1, perm_inv_apply]
      · have hp1 : ¬ W.isPinchV (rot d.1).fst := by rw [rot_fst rot hrot]; exact hp
        unfold ChainWitness.rotCutInvRaw; rw [dif_neg hp1, perm_inv_apply, if_neg d.2]
  right_inv d := by
    apply Subtype.ext; dsimp only
    by_cases hp : W.isPinchV d.1.fst
    · obtain ⟨k, hk⟩ := hp
      have hf := W.rotCutRaw_at_pinch hdeg3 hrot k
      have hi := W.rotCutInvRaw_at_pinch hdeg3 hrot k
      rcases W.dart_at_pinch_cases hrot hk.symm with h | h | h | h <;> rw [h]
      · rw [hi.1, hf.2.1]
      · rw [hi.2.1, hf.1]
      · rw [hi.2.2.1, hf.2.2.2]
      · rw [hi.2.2.2, hf.2.2.1]
    · unfold ChainWitness.rotCutInvRaw; rw [dif_neg hp]
      split_ifs with h1
      · have hp2 : ¬ W.isPinchV (rot.symm (rot.symm d.1)).fst := by rw [rot_symm_fst rot hrot, rot_symm_fst rot hrot]; exact hp
        unfold ChainWitness.rotCutRaw; rw [dif_neg hp2, perm_apply_inv, if_pos h1, perm_apply_inv]
      · have hp1 : ¬ W.isPinchV (rot.symm d.1).fst := by rw [rot_symm_fst rot hrot]; exact hp
        unfold ChainWitness.rotCutRaw; rw [dif_neg hp1, perm_apply_inv, if_neg d.2]

private noncomputable def ChainWitness.rotCut {rot : Equiv.Perm G.Dart}
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (W : ChainWitness rot) : Equiv.Perm W.Gcut.Dart :=
  (W.cutDartEquiv.trans (W.rotCutSub hdeg3 hrot)).trans W.cutDartEquiv.symm

/-- `W.rotCut` is a valid rotation system on `W.Gcut`! -/
private lemma ChainWitness.rotCut_cond {rot : Equiv.Perm G.Dart}
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (W : ChainWitness rot) (x y : W.Gcut.Dart) :
    (W.rotCut hdeg3 hrot).SameCycle x y ↔ x.fst = y.fst := by
  set R := W.rotCut hdeg3 hrot
  set RS := W.rotCutSub hdeg3 hrot
  have hR_fst : ∀ z : W.Gcut.Dart, (R z).fst = z.fst := fun z => by
    have h1 : (W.cutDartEquiv.symm (RS (W.cutDartEquiv z))).fst = W.srcCut (W.rotCutRaw (W.cutDartEquiv z).1) := rfl
    change (W.cutDartEquiv.symm (RS (W.cutDartEquiv z))).fst = z.fst
    rw [h1, W.rotCutRaw_srcCut hdeg3 hrot]
    have h2 : W.srcCut (W.cutDartEquiv z).1 = (W.cutDartEquiv.symm (W.cutDartEquiv z)).fst := rfl
    rw [h2, Equiv.symm_apply_apply]
  constructor
  · intro hsc
    obtain ⟨k, rfl⟩ := (sameCycle_iff_exists_nat_iterate R x y).mp hsc
    clear hsc
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', hR_fst, ih]
  · intro hfst
    set dx := W.cutDartEquiv x; set dy := W.cutDartEquiv y
    have hsrc : W.srcCut dx.1 = W.srcCut dy.1 := by
      have hx : W.srcCut dx.1 = x.fst := by
        change (W.cutDartEquiv.symm (W.cutDartEquiv x)).fst = x.fst; rw [Equiv.symm_apply_apply]
      have hy : W.srcCut dy.1 = y.fst := by
        change (W.cutDartEquiv.symm (W.cutDartEquiv y)).fst = y.fst; rw [Equiv.symm_apply_apply]
      rw [hx, hy, hfst]
    have hscSub : RS.SameCycle dx dy := by
      by_cases hp : W.isPinchV dx.1.fst
      · obtain ⟨k, hk⟩ := hp
        have hpy : dy.1.fst = W.p k := by
          have := congrArg W.projCut hsrc; simpa [W.projCut_srcCut, ← hk] using this.symm
        have h4 := W.rotCutRaw_at_pinch hdeg3 hrot k
        have hsq := W.srcCut_q hrot k; have hsrq := W.srcCut_rot_q hdeg3 hrot k
        have hsr2 := W.srcCut_rot2_q hrot k; have hsrs := W.srcCut_rot_symm_q hrot k
        rcases W.dart_at_pinch_cases hrot hk.symm with hx | hx | hx | hx <;>
        rcases W.dart_at_pinch_cases hrot hpy with hy | hy | hy | hy
        all_goals first
          | (exfalso; rw [hx, hy] at hsrc; simp [hsq, hsrq, hsr2, hsrs] at hsrc; done)
          | exact (Subtype.ext (hx.trans hy.symm) : dx = dy) ▸ Equiv.Perm.SameCycle.refl RS dx
          | exact (sameCycle_iff_exists_nat_iterate RS dx dy).mpr ⟨1, Subtype.ext (by change W.rotCutRaw dx.1 = dy.1; rw [hx, hy, h4.1])⟩
          | exact (sameCycle_iff_exists_nat_iterate RS dx dy).mpr ⟨1, Subtype.ext (by change W.rotCutRaw dx.1 = dy.1; rw [hx, hy, h4.2.1])⟩
          | exact (sameCycle_iff_exists_nat_iterate RS dx dy).mpr ⟨1, Subtype.ext (by change W.rotCutRaw dx.1 = dy.1; rw [hx, hy, h4.2.2.1])⟩
          | exact (sameCycle_iff_exists_nat_iterate RS dx dy).mpr ⟨1, Subtype.ext (by change W.rotCutRaw dx.1 = dy.1; rw [hx, hy, h4.2.2.2])⟩
      · have hfstG : dx.1.fst = dy.1.fst := by
          have := congrArg W.projCut hsrc; simpa [W.projCut_srcCut] using this
        obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_iterate rot dx.1 dy.1).mp ((hrot _ _).mpr hfstG)
        have hstep_sub : ∀ (t : ℕ) (a : {d : G.Dart // ¬ W.isDel d}) (ha_np : ¬ W.isPinchV a.1.fst)
            (hnd : ¬ W.isDel (rot^[t] a.1)), RS.SameCycle a ⟨rot^[t] a.1, hnd⟩ := by
          intro t; induction t using Nat.strong_induction_on with | _ t iht =>
            intro a ha_np hnd
            cases t with
            | zero => exact Equiv.Perm.SameCycle.refl _ _
            | succ t₁ =>
              by_cases h1 : W.isDel (rot a.1)
              · cases t₁ with
                | zero => exact absurd h1 hnd
                | succ t₂ =>
                  have hnd2 : ¬ W.isDel (rot (rot a.1)) := W.not_isDel_rot_of_isDel hdeg3 hrot h1
                  have hnext : RS a = ⟨rot (rot a.1), hnd2⟩ := Subtype.ext (by
                    change W.rotCutRaw a.1 = _; unfold ChainWitness.rotCutRaw; rw [dif_neg ha_np, if_pos h1])
                  have hsc1 : RS.SameCycle a ⟨rot (rot a.1), hnd2⟩ := by
                    rw [← hnext]; exact (sameCycle_iff_exists_nat_iterate RS _ _).mpr ⟨1, rfl⟩
                  have hnd' : ¬ W.isDel (rot^[t₂] (⟨rot (rot a.1), hnd2⟩ : {d : G.Dart // ¬ W.isDel d}).1) := by
                    simpa [Function.iterate_succ_apply] using hnd
                  have ha_np2 : ¬ W.isPinchV (rot (rot a.1)).fst := by rw [rot_fst rot hrot, rot_fst rot hrot]; exact ha_np
                  refine hsc1.trans ?_
                  convert iht t₂ (by omega) ⟨rot (rot a.1), hnd2⟩ ha_np2 hnd' using 1
                  apply Subtype.ext; simp [Function.iterate_succ_apply]
              · have hnext : RS a = ⟨rot a.1, h1⟩ := Subtype.ext (by
                  change W.rotCutRaw a.1 = _; unfold ChainWitness.rotCutRaw; rw [dif_neg ha_np, if_neg h1])
                have hsc1 : RS.SameCycle a ⟨rot a.1, h1⟩ := by
                  rw [← hnext]; exact (sameCycle_iff_exists_nat_iterate RS _ _).mpr ⟨1, rfl⟩
                have hnd' : ¬ W.isDel (rot^[t₁] (⟨rot a.1, h1⟩ : {d : G.Dart // ¬ W.isDel d}).1) := by
                  simpa [Function.iterate_succ_apply] using hnd
                have ha_np1 : ¬ W.isPinchV (rot a.1).fst := by rw [rot_fst rot hrot]; exact ha_np
                refine hsc1.trans ?_
                convert iht t₁ (by omega) ⟨rot a.1, h1⟩ ha_np1 hnd' using 1
                apply Subtype.ext; simp [Function.iterate_succ_apply]
        have h := hstep_sub k dx hp (by rw [hk]; exact dy.2)
        have heq : (⟨rot^[k] dx.1, by rw [hk]; exact dy.2⟩ : {d : G.Dart // ¬ W.isDel d}) = dy := Subtype.ext hk
        rwa [heq] at h
    obtain ⟨j, hj⟩ := (sameCycle_iff_exists_nat_iterate RS dx dy).mp hscSub
    refine (sameCycle_iff_exists_nat_iterate R x y).mpr ⟨j, ?_⟩
    have hconj : ∀ t : ℕ, R^[t] x = W.cutDartEquiv.symm (RS^[t] (W.cutDartEquiv x)) := by
      intro t; induction t with
      | zero => simp
      | succ t iht =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        change W.cutDartEquiv.symm (RS (W.cutDartEquiv (R^[t] x))) = _
        rw [iht, Equiv.apply_symm_apply]
    rw [hconj, hj, Equiv.symm_apply_apply]

/-- Conjugated face-successor permutation on `{d : G.Dart // ¬ W.isDel d}`:
`fCutSub d = rotCutRaw d.symm`. -/
private noncomputable def ChainWitness.fCutSub {rot : Equiv.Perm G.Dart}
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (W : ChainWitness rot) : Equiv.Perm {d : G.Dart // ¬ W.isDel d} :=
  (W.cutDartEquiv.symm.trans (genFaceSucc (W.rotCut hdeg3 hrot))).trans W.cutDartEquiv

private lemma ChainWitness.fCutSub_val {rot : Equiv.Perm G.Dart}
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (W : ChainWitness rot) (d : {d : G.Dart // ¬ W.isDel d}) :
    (W.fCutSub hdeg3 hrot d).1 = W.rotCutRaw d.1.symm := by
  change (W.cutDartEquiv (W.rotCut hdeg3 hrot (W.cutDartEquiv.symm d).symm)).1 = _
  rw [W.cutDartEquiv_symm_symm]
  change (W.cutDartEquiv (W.cutDartEquiv.symm (W.rotCutSub hdeg3 hrot (W.cutDartEquiv (W.cutDartEquiv.symm _))))).1 = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl

/-- Red-triangle darts of the chain. -/
private def ChainWitness.isRedFace {rot : Equiv.Perm G.Dart} (W : ChainWitness rot) (F : Face rot) : Prop :=
  ∃ k : Fin (2 * W.m), F = faceOf rot (W.q k) ∨ F = faceOf rot (W.rd1 k)

private def ChainWitness.isBaDart {rot : Equiv.Perm G.Dart} (W : ChainWitness rot) (d : G.Dart) : Prop :=
  ∃ k : Fin (2 * W.m), d = W.q k ∨ d = W.rd1 k

private def ChainWitness.isBbDart {rot : Equiv.Perm G.Dart} (W : ChainWitness rot) (d : G.Dart) : Prop :=
  ∃ k : Fin (2 * W.m), d = W.t' k ∨ d = W.d2 k

/-- Every red-triangle dart is either deleted, in `B_a`, or in `B_b`! -/
private lemma ChainWitness.redFace_dart_cases {rot : Equiv.Perm G.Dart}
    (W : ChainWitness rot) {d : G.Dart} (hred : W.isRedFace (faceOf rot d)) :
    W.isDel d ∨ W.isBaDart d ∨ W.isBbDart d := by
  rcases hred with ⟨k, h | h⟩
  · have hsc : (faceSuccessor rot).SameCycle (W.q k) d := (faceOf_eq_iff rot _ _).mp h.symm
    obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate (faceSuccessor rot) _ _).mp hsc
    have hq3 : faceSize rot (W.q k) = 3 := by rcases W.q_pinch k with h' | h' <;> exact h'.2.1
    have hcyc : (faceSuccessor rot)^[3] (W.q k) = W.q k := by rw [← hq3]; exact faceSuccessor_iterate_faceSize rot _
    have hmod : (faceSuccessor rot)^[t] (W.q k) = (faceSuccessor rot)^[t % 3] (W.q k) := by
      have hdiv : t = 3 * (t / 3) + t % 3 := (Nat.div_add_mod t 3).symm
      conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply]
      congr 1
      have hm3 : ∀ q, (faceSuccessor rot)^[3 * q] (W.q k) = W.q k := fun q => by
        induction q with | zero => rfl | succ q ihq => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ihq, hcyc]
      exact hm3 (t / 3)
    rw [hmod] at ht; have ht3 : t % 3 < 3 := Nat.mod_lt t (by omega)
    interval_cases (t % 3)
    · right; left; exact ⟨k, Or.inl ht.symm⟩
    · left; exact ⟨k, Or.inl ht.symm⟩
    · right; right; exact ⟨k, Or.inr ht.symm⟩
  · have hsc : (faceSuccessor rot).SameCycle (W.rd1 k) d := (faceOf_eq_iff rot _ _).mp h.symm
    obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate (faceSuccessor rot) _ _).mp hsc
    have hrd3 : faceSize rot (W.rd1 k) = 3 := (W.hstep k.1).2.1
    have hcyc : (faceSuccessor rot)^[3] (W.rd1 k) = W.rd1 k := by rw [← hrd3]; exact faceSuccessor_iterate_faceSize rot _
    have hmod : (faceSuccessor rot)^[t] (W.rd1 k) = (faceSuccessor rot)^[t % 3] (W.rd1 k) := by
      have hdiv : t = 3 * (t / 3) + t % 3 := (Nat.div_add_mod t 3).symm
      conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply]
      congr 1
      have hm3 : ∀ q, (faceSuccessor rot)^[3 * q] (W.rd1 k) = W.rd1 k := fun q => by
        induction q with | zero => rfl | succ q ihq => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ihq, hcyc]
      exact hm3 (t / 3)
    rw [hmod] at ht; have ht3 : t % 3 < 3 := Nat.mod_lt t (by omega)
    interval_cases (t % 3)
    · right; left; exact ⟨k, Or.inr ht.symm⟩
    · right; right; exact ⟨k, Or.inl ht.symm⟩
    · left; refine ⟨k, Or.inr ?_⟩
      rw [← ht]; change faceSuccessor rot (W.t' k) = _; exact (W.hstep k.1).2.2.2.2.2.2.2.2.1

/-- On every kept non-red-triangle dart, `fCutSub` agrees identically with `faceSuccessor rot`! -/
private lemma ChainWitness.fCutSub_eq_faceSuccessor_of_not_red {rot : Equiv.Perm G.Dart}
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (W : ChainWitness rot) {d : G.Dart} (hnot : ¬ W.isRedFace (faceOf rot d)) :
    W.rotCutRaw d.symm = faceSuccessor rot d := by
  by_cases hp : W.isPinchV d.symm.fst
  · obtain ⟨k, hk⟩ := hp
    have h4 := W.rotCutRaw_at_pinch hdeg3 hrot k
    have hdp := deg4_rot_props rot hrot (d := W.q k) (by change (vtype rot (W.p k)).length = 4; rw [W.vtype_p k]; rfl)
    rcases W.dart_at_pinch_cases hrot hk.symm with h | h | h | h
    · change W.rotCutRaw d.symm = rot d.symm; rw [h, h4.1]
    · exfalso
      have hd : d = W.rd1 (W.pred k) := by
        have h1 : d.symm = (W.rd1 (W.pred k)).symm := by rw [W.rd1_symm_eq_rot_q_succ, W.succ_pred]; exact h
        have := congrArg SimpleGraph.Dart.symm h1; simpa using this
      exact hnot ⟨W.pred k, Or.inr (by rw [hd])⟩
    · change W.rotCutRaw d.symm = rot d.symm; rw [h, h4.2.2.1]; exact hdp.1.symm
    · exfalso
      have hd : d = W.d2 k := by
        have h1 : d.symm = (W.d2 k).symm := by rw [W.d2_symm_eq_rot_symm_q]; exact h
        have := congrArg SimpleGraph.Dart.symm h1; simpa using this
      exact hnot ⟨k, Or.inl (by
        rw [hd]; change faceOf rot (faceSuccessor rot (faceSuccessor rot (W.q k))) = _
        rw [faceOf_faceSuccessor, faceOf_faceSuccessor])⟩
  · unfold ChainWitness.rotCutRaw; rw [dif_neg hp]
    have hnd : ¬ W.isDel (rot d.symm) := by
      rintro ⟨k, h | h⟩
      · have hd : d = W.q k := (faceSuccessor rot).injective h
        exact hnot ⟨k, Or.inl (by rw [hd])⟩
      · have hd : d = W.t' k := (faceSuccessor rot).injective (h.trans (W.hstep k.1).2.2.2.2.2.2.2.2.1.symm)
        exact hnot ⟨k, Or.inr (by rw [hd]; exact faceOf_faceSuccessor rot _)⟩
    rw [if_neg hnd]; rfl

/-- Exact `fCutSub` action on the two boundary `4m`-cycles `B_a` and `B_b`! -/
private lemma ChainWitness.fCutSub_Ba_Bb {rot : Equiv.Perm G.Dart}
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (W : ChainWitness rot) (k : Fin (2 * W.m)) :
    W.rotCutRaw (W.q k).symm = W.rd1 k ∧
    W.rotCutRaw (W.rd1 k).symm = W.q (W.succ k) ∧
    W.rotCutRaw (W.t' k).symm = W.d2 k ∧
    W.rotCutRaw (W.d2 k).symm = W.t' (W.pred k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hnp : ¬ W.isPinchV (W.q k).symm.fst := by
      rintro ⟨j, hj⟩
      have hf : (W.q k).symm.fst = W.a k := (faceSuccessor_fst rot hrot _).symm
      exact W.hp_ne_a j k (hj.trans hf)
    unfold ChainWitness.rotCutRaw; rw [dif_neg hnp]
    have hr : rot (W.q k).symm = W.d1 k := rfl
    rw [hr, if_pos ⟨k, Or.inl rfl⟩]; rfl
  · rw [W.rd1_symm_eq_rot_q_succ]
    exact (W.rotCutRaw_at_pinch hdeg3 hrot (W.succ k)).2.1
  · have hnp : ¬ W.isPinchV (W.t' k).symm.fst := by
      rintro ⟨j, hj⟩
      have hf : (W.t' k).symm.fst = W.b k := by
        have hts : (W.t' k).symm = rot (rot (W.d2 k)) := (W.hstep k.1).2.2.2.2.2.2.2.2.2
        rw [hts, rot_fst rot hrot, rot_fst rot hrot]; rfl
      exact W.hp_ne_b j k (hj.trans hf)
    unfold ChainWitness.rotCutRaw; rw [dif_neg hnp]
    rw [W.rot_t'_symm hrot k, if_pos ⟨k, Or.inr rfl⟩]
    change rot (W.d1 k).symm = W.d2 k; rfl
  · rw [W.d2_symm_eq_rot_symm_q, (W.rotCutRaw_at_pinch hdeg3 hrot k).2.2.2,
      W.t'_eq_rot2_q_succ, W.succ_pred]

/-- Every dart in `B_a` or `B_b` is kept (not deleted)! -/
private lemma ChainWitness.not_isDel_Ba_Bb {rot : Equiv.Perm G.Dart}
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (W : ChainWitness rot) (k : Fin (2 * W.m)) :
    ¬ W.isDel (W.q k) ∧ ¬ W.isDel (W.rd1 k) ∧ ¬ W.isDel (W.t' k) ∧ ¬ W.isDel (W.d2 k) := by
  refine ⟨fun h => W.not_isPinchV_of_isDel hrot h ⟨k, rfl⟩,
    W.not_isDel_rot_of_isDel hdeg3 hrot ⟨k, Or.inl rfl⟩,
    fun h => W.not_isPinchV_of_isDel hrot h ⟨W.succ k, by rw [W.t'_eq_rot2_q_succ, rot_fst rot hrot, rot_fst rot hrot]; rfl⟩,
    ?_⟩
  have hd2_eq : W.d2 k = rot (W.d1 k).symm := rfl
  rw [hd2_eq]; exact W.not_isDel_rot_of_isDel hdeg3 hrot ⟨k, Or.inr rfl⟩

/-- `B_a` and `B_b` are disjoint sets of darts! -/
private lemma ChainWitness.Ba_disjoint_Bb {rot : Equiv.Perm G.Dart}
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (W : ChainWitness rot) {d : G.Dart} : ¬ (W.isBaDart d ∧ W.isBbDart d) := by
  rintro ⟨⟨i, rfl | rfl⟩, ⟨j, h | h⟩⟩
  · rw [W.t'_eq_rot2_q_succ] at h; exact W.hno_rot2 i (W.succ j) h
  · exact W.hp_ne_b i j (congrArg (fun z : G.Dart => z.fst) h)
  · exact W.hp_ne_a (W.succ j) i (by
      have hf1 : (W.rd1 i).fst = W.a i := rot_fst rot hrot _
      have hf2 : (W.t' j).fst = W.p (W.succ j) := by rw [W.t'_eq_rot2_q_succ, rot_fst rot hrot, rot_fst rot hrot]; rfl
      exact hf2.symm.trans ((congrArg (fun z : G.Dart => z.fst) h.symm).trans hf1))
  · exact W.ha_ne_b i j (by
      have hf1 : (W.rd1 i).fst = W.a i := rot_fst rot hrot _
      have hf2 : (W.d2 j).fst = W.b j := rfl
      exact hf1.symm.trans ((congrArg (fun z : G.Dart => z.fst) h).trans hf2))

/-- **Master Cut-Graph Splitting Theorem**: cutting `G` along `W` yields `G_cut` with:
- `V(G_cut) = n + 2 * m`
- `E(G_cut) + 2 * m = E(G)`
- `F(G_cut) + 4 * m = F(G) + 2`
- ZERO isolated vertices
- EXACTLY 2 connected components `c_a ≠ c_b` (`B_a ⊆ c_a`, `B_b ⊆ c_b`)
- Both induced components `K_a` and `K_b` are spherical (`V + F = E + 2`) with `V(K_a) + V(K_b) = n + 2 * m`! -/
private lemma ChainWitness.cut_graph_counts_and_split {rot : Equiv.Perm G.Dart}
    (hconn : G.Connected)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (heuler : n + Nat.card (Face rot) = Nat.card G.edgeSet + 2)
    (W : ChainWitness rot) :
    let c_a := W.Gcut.connectedComponentMk (Sum.inr (⟨0, by have := W.hm_pos; omega⟩, false))
    let c_b := W.Gcut.connectedComponentMk (Sum.inr (⟨0, by have := W.hm_pos; omega⟩, true))
    Fintype.card (CutVert W) = n + 2 * W.m ∧
    Nat.card W.Gcut.edgeSet + 2 * W.m = Nat.card G.edgeSet ∧
    Nat.card (GenFace (W.rotCut hdeg3 hrot)) + 4 * W.m = Nat.card (Face rot) + 2 ∧
    (∀ x : CutVert W, ∃ y : CutVert W, W.Gcut.Adj x y) ∧
    (∀ k : Fin (2 * W.m),
      W.Gcut.connectedComponentMk (Sum.inr (k, false)) = c_a ∧
      W.Gcut.connectedComponentMk (W.srcCut (W.d1 k)) = c_a ∧
      W.Gcut.connectedComponentMk (Sum.inr (k, true)) = c_b ∧
      W.Gcut.connectedComponentMk (W.srcCut (W.d2 k)) = c_b) ∧
    (∀ x : CutVert W, W.Gcut.connectedComponentMk x = c_a ∨ W.Gcut.connectedComponentMk x = c_b) ∧
    c_a ≠ c_b := by
  intro c_a c_b
  have hm := W.hm_pos
  -- 1. Vertex count: `Fintype.card (CutVert W) = n + 2 * W.m`!
  have hV_cut : Fintype.card (CutVert W) = n + 2 * W.m := by
    have hp_card : (Finset.univ.filter (fun v : Fin n => W.isPinchV v)).card = 2 * W.m := by
      have heq : Finset.univ.filter (fun v : Fin n => W.isPinchV v) = Finset.univ.image W.p := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]; rfl
      have hpinj : Function.Injective W.p := fun i j h => W.hp_inj i j h
      rw [heq, Finset.card_image_of_injective _ hpinj, Finset.card_univ, Fintype.card_fin]
    have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := fun v => W.isPinchV v)
    rw [Finset.card_univ, Fintype.card_fin, hp_card] at hcomp
    have hsub : Fintype.card {v : Fin n // ¬ W.isPinchV v} =
        (Finset.univ.filter (fun v : Fin n => ¬ W.isPinchV v)).card := Fintype.card_subtype _
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hsub]
    omega
  -- 2. Edge count: `Nat.card W.Gcut.edgeSet + 2 * W.m = Nat.card G.edgeSet`!
  have hE_cut : Nat.card W.Gcut.edgeSet + 2 * W.m = Nat.card G.edgeSet := by
    let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
    have hdel_card : (Finset.univ.filter (fun d : G.Dart => W.isDel d)).card = 4 * W.m := by
      let S1 : Finset G.Dart := Finset.univ.image W.d1
      let S2 : Finset G.Dart := Finset.univ.image (fun k => (W.d1 k).symm)
      have heq : Finset.univ.filter (fun d : G.Dart => W.isDel d) = S1 ∪ S2 := by
        refine Finset.ext fun d => ?_
        rw [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_image]
        simp only [Finset.mem_univ, true_and, ChainWitness.isDel]
        constructor
        · rintro ⟨k, rfl | rfl⟩
          · exact Or.inl ⟨k, rfl⟩
          · exact Or.inr ⟨k, rfl⟩
        · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
          · exact ⟨k, Or.inl rfl⟩
          · exact ⟨k, Or.inr rfl⟩
      have hinj1 : Function.Injective W.d1 := fun i j h => W.ha_inj i j (congrArg (fun z : G.Dart => z.fst) h)
      have hinj2 : Function.Injective (fun k => (W.d1 k).symm) := fun i j h => by
        have := congrArg SimpleGraph.Dart.symm h; exact hinj1 (by simpa using this)
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro d h1 h2
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
        have hbj : (W.d1 j).symm.fst = W.b j := (faceSuccessor_fst rot hrot _).symm
        exact W.ha_ne_b i j (by
          change (W.d1 i).fst = W.b j
          exact (congrArg (fun z : G.Dart => z.fst) hj.symm).trans hbj)
      rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj1,
        Finset.card_image_of_injective _ hinj2, Finset.card_univ, Fintype.card_fin]
      omega
    have hdart_cut : Nat.card W.Gcut.Dart + 4 * W.m = Nat.card G.Dart := by
      rw [Nat.card_congr W.cutDartEquiv, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G.Dart)) (p := fun d => W.isDel d)
      rw [Finset.card_univ, hdel_card] at hcomp; omega
    have h1 := two_mul_card_edgeSet_eq_card_dart W.Gcut
    have h2 := two_mul_card_edgeSet_eq_card_dart G
    omega
  -- 3. Face count: `Nat.card (GenFace (W.rotCut hdeg3 hrot)) + 4 * W.m = Nat.card (Face rot) + 2`!
  have hF_cut : Nat.card (GenFace (W.rotCut hdeg3 hrot)) + 4 * W.m = Nat.card (Face rot) + 2 := by
    set fSub := W.fCutSub hdeg3 hrot
    have hF_sub : Nat.card (GenFace (W.rotCut hdeg3 hrot)) = Nat.card (Quot fSub.SameCycle) := by
      refine Nat.card_congr (Equiv.ofBijective
        (Quot.lift (fun x : W.Gcut.Dart => Quot.mk fSub.SameCycle (W.cutDartEquiv x)) (fun a b hab => Quot.sound ?_)) ⟨?_, ?_⟩)
      · obtain ⟨k, rfl⟩ := (sameCycle_iff_exists_nat_iterate (genFaceSucc (W.rotCut hdeg3 hrot)) a b).mp hab
        clear hab
        refine (sameCycle_iff_exists_nat_iterate fSub _ _).mpr ⟨k, ?_⟩
        induction k with
        | zero => rfl
        | succ k ihk =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          change W.cutDartEquiv (genFaceSucc (W.rotCut hdeg3 hrot) (W.cutDartEquiv.symm (fSub^[k] (W.cutDartEquiv a)))) = _
          rw [ihk, Equiv.symm_apply_apply]
      · intro q₁ q₂ hq
        induction q₁ using Quot.ind with | _ a =>
        induction q₂ using Quot.ind with | _ b =>
          obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_iterate fSub _ _).mp (quot_sameCycle_exact fSub hq)
          have hiter : ∀ t : ℕ, fSub^[t] (W.cutDartEquiv a) = W.cutDartEquiv ((genFaceSucc (W.rotCut hdeg3 hrot))^[t] a) := by
            intro t; induction t with
            | zero => rfl
            | succ t iht =>
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
              change W.cutDartEquiv (genFaceSucc (W.rotCut hdeg3 hrot) (W.cutDartEquiv.symm (fSub^[t] (W.cutDartEquiv a)))) = _
              rw [iht, Equiv.symm_apply_apply]
          rw [hiter] at hk
          exact Quot.sound ((sameCycle_iff_exists_nat_iterate _ a b).mpr ⟨k, W.cutDartEquiv.injective hk⟩)
      · intro q; induction q using Quot.ind with | _ z =>
          exact ⟨Quot.mk _ (W.cutDartEquiv.symm z), by simp⟩
    rw [hF_sub]
    -- Partition `Quot fSub.SameCycle` into `{F : Face rot // ¬ W.isRedFace F} ⊕ Bool`!
    let k0 : Fin (2 * W.m) := ⟨0, by omega⟩
    let dBa0 : {d : G.Dart // ¬ W.isDel d} := ⟨W.q k0, (W.not_isDel_Ba_Bb hdeg3 hrot k0).1⟩
    let dBb0 : {d : G.Dart // ¬ W.isDel d} := ⟨W.t' k0, (W.not_isDel_Ba_Bb hdeg3 hrot k0).2.2.1⟩
    have hBa_sc : ∀ d : {d : G.Dart // ¬ W.isDel d}, W.isBaDart d.1 → fSub.SameCycle dBa0 d := by
      have hwalk : ∀ (t : ℕ) (ht : t < 2 * W.m),
          fSub.SameCycle dBa0 ⟨W.q ⟨t, ht⟩, (W.not_isDel_Ba_Bb hdeg3 hrot ⟨t, ht⟩).1⟩ := by
        intro t; induction t with
        | zero => intro _; exact Equiv.Perm.SameCycle.refl _ _
        | succ t ih =>
          intro ht
          have h1 := ih (by omega)
          let kt : Fin (2 * W.m) := ⟨t, by omega⟩
          have hstep1 : fSub ⟨W.q kt, (W.not_isDel_Ba_Bb hdeg3 hrot kt).1⟩ =
              ⟨W.rd1 kt, (W.not_isDel_Ba_Bb hdeg3 hrot kt).2.1⟩ := Subtype.ext (by
            rw [W.fCutSub_val]; exact (W.fCutSub_Ba_Bb hdeg3 hrot kt).1)
          have hstep2 : fSub ⟨W.rd1 kt, (W.not_isDel_Ba_Bb hdeg3 hrot kt).2.1⟩ =
              ⟨W.q (W.succ kt), (W.not_isDel_Ba_Bb hdeg3 hrot (W.succ kt)).1⟩ := Subtype.ext (by
            rw [W.fCutSub_val]; exact (W.fCutSub_Ba_Bb hdeg3 hrot kt).2.1)
          have hsucc_eq : W.succ kt = ⟨t + 1, ht⟩ := Fin.ext (Nat.mod_eq_of_lt ht)
          have hsc2 : fSub.SameCycle ⟨W.q kt, (W.not_isDel_Ba_Bb hdeg3 hrot kt).1⟩
              ⟨W.q (W.succ kt), (W.not_isDel_Ba_Bb hdeg3 hrot (W.succ kt)).1⟩ :=
            (sameCycle_iff_exists_nat_iterate fSub _ _).mpr ⟨2, by rw [Function.iterate_succ_apply', Function.iterate_one, hstep1, hstep2]⟩
          have heqSub : (⟨W.q (W.succ kt), (W.not_isDel_Ba_Bb hdeg3 hrot (W.succ kt)).1⟩ : {d : G.Dart // ¬ W.isDel d}) =
              ⟨W.q ⟨t + 1, ht⟩, (W.not_isDel_Ba_Bb hdeg3 hrot ⟨t + 1, ht⟩).1⟩ := Subtype.ext (congrArg W.q hsucc_eq)
          rw [← heqSub]; exact h1.trans hsc2
      rintro ⟨d, hnd⟩ ⟨k, rfl | rfl⟩
      · exact hwalk k.1 k.2
      · have h1 := hwalk k.1 k.2
        have hstep1 : fSub ⟨W.q k, (W.not_isDel_Ba_Bb hdeg3 hrot k).1⟩ = ⟨W.rd1 k, hnd⟩ := Subtype.ext (by
          rw [W.fCutSub_val]; exact (W.fCutSub_Ba_Bb hdeg3 hrot k).1)
        exact h1.trans ((sameCycle_iff_exists_nat_iterate fSub _ _).mpr ⟨1, hstep1⟩)
    have hBb_sc : ∀ d : {d : G.Dart // ¬ W.isDel d}, W.isBbDart d.1 → fSub.SameCycle dBb0 d := by
      have hwalk : ∀ (t : ℕ), t < 2 * W.m →
          fSub.SameCycle dBb0 ⟨W.t' ⟨(2 * W.m - t) % (2 * W.m), Nat.mod_lt _ (by omega)⟩,
            (W.not_isDel_Ba_Bb hdeg3 hrot _).2.2.1⟩ := by
        intro t; induction t with
        | zero =>
          intro _
          have heq0 : (⟨W.t' ⟨(2 * W.m - 0) % (2 * W.m), Nat.mod_lt _ (by omega)⟩,
              (W.not_isDel_Ba_Bb hdeg3 hrot _).2.2.1⟩ : {d : G.Dart // ¬ W.isDel d}) = dBb0 :=
            Subtype.ext (congrArg W.t' (Fin.ext (by simp [k0])))
          rw [heq0]
        | succ t ih =>
          intro ht
          have h1 := ih (by omega)
          let kt : Fin (2 * W.m) := ⟨(2 * W.m - t) % (2 * W.m), Nat.mod_lt _ (by omega)⟩
          have hstep1 : fSub ⟨W.t' kt, (W.not_isDel_Ba_Bb hdeg3 hrot kt).2.2.1⟩ =
              ⟨W.d2 kt, (W.not_isDel_Ba_Bb hdeg3 hrot kt).2.2.2⟩ := Subtype.ext (by
            rw [W.fCutSub_val]; exact (W.fCutSub_Ba_Bb hdeg3 hrot kt).2.2.1)
          have hstep2 : fSub ⟨W.d2 kt, (W.not_isDel_Ba_Bb hdeg3 hrot kt).2.2.2⟩ =
              ⟨W.t' (W.pred kt), (W.not_isDel_Ba_Bb hdeg3 hrot (W.pred kt)).2.2.1⟩ := Subtype.ext (by
            rw [W.fCutSub_val]; exact (W.fCutSub_Ba_Bb hdeg3 hrot kt).2.2.2)
          have hpred_eq : W.pred kt = ⟨(2 * W.m - (t + 1)) % (2 * W.m), Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext
            change (if kt.1 = 0 then 2 * W.m - 1 else kt.1 - 1) = (2 * W.m - (t + 1)) % (2 * W.m)
            have hkt_val : kt.1 = (2 * W.m - t) % (2 * W.m) := rfl
            rw [hkt_val]
            cases t with
            | zero =>
              have hlt : 2 * W.m - 1 < 2 * W.m := by omega
              simp [Nat.mod_eq_of_lt hlt]
            | succ t' =>
              have hlt1 : 2 * W.m - (t' + 1) < 2 * W.m := by omega
              have hlt2 : 2 * W.m - (t' + 1 + 1) < 2 * W.m := by omega
              rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, if_neg (by omega)]; omega
          have hsc2 : fSub.SameCycle ⟨W.t' kt, (W.not_isDel_Ba_Bb hdeg3 hrot kt).2.2.1⟩
              ⟨W.t' (W.pred kt), (W.not_isDel_Ba_Bb hdeg3 hrot (W.pred kt)).2.2.1⟩ :=
            (sameCycle_iff_exists_nat_iterate fSub _ _).mpr ⟨2, by rw [Function.iterate_succ_apply', Function.iterate_one, hstep1, hstep2]⟩
          have heqSub : (⟨W.t' (W.pred kt), (W.not_isDel_Ba_Bb hdeg3 hrot (W.pred kt)).2.2.1⟩ : {d : G.Dart // ¬ W.isDel d}) =
              ⟨W.t' ⟨(2 * W.m - (t + 1)) % (2 * W.m), Nat.mod_lt _ (by omega)⟩,
                (W.not_isDel_Ba_Bb hdeg3 hrot _).2.2.1⟩ := Subtype.ext (congrArg W.t' hpred_eq)
          rw [← heqSub]; exact h1.trans hsc2
      rintro ⟨d, hnd⟩ ⟨k, rfl | rfl⟩
      · let t := (2 * W.m - k.1) % (2 * W.m)
        have htk : (2 * W.m - t) % (2 * W.m) = k.1 := by
          dsimp only [t]
          by_cases hk0 : k.1 = 0
          · simp [hk0]
          · have hlt : 2 * W.m - k.1 < 2 * W.m := by omega
            rw [Nat.mod_eq_of_lt hlt, show 2 * W.m - (2 * W.m - k.1) = k.1 by omega, Nat.mod_eq_of_lt k.2]
        have h := hwalk t (Nat.mod_lt _ (by omega))
        have heqSub : (⟨W.t' ⟨(2 * W.m - t) % (2 * W.m), Nat.mod_lt _ (by omega)⟩,
            (W.not_isDel_Ba_Bb hdeg3 hrot _).2.2.1⟩ : {d : G.Dart // ¬ W.isDel d}) = ⟨W.t' k, hnd⟩ :=
          Subtype.ext (congrArg W.t' (Fin.ext htk))
        rwa [heqSub] at h
      · let t := (2 * W.m - k.1) % (2 * W.m)
        have htk : (2 * W.m - t) % (2 * W.m) = k.1 := by
          dsimp only [t]
          by_cases hk0 : k.1 = 0
          · simp [hk0]
          · have hlt : 2 * W.m - k.1 < 2 * W.m := by omega
            rw [Nat.mod_eq_of_lt hlt, show 2 * W.m - (2 * W.m - k.1) = k.1 by omega, Nat.mod_eq_of_lt k.2]
        have h1 : fSub.SameCycle dBb0 ⟨W.t' k, (W.not_isDel_Ba_Bb hdeg3 hrot k).2.2.1⟩ := by
          have h := hwalk t (Nat.mod_lt _ (by omega))
          have heqSub : (⟨W.t' ⟨(2 * W.m - t) % (2 * W.m), Nat.mod_lt _ (by omega)⟩,
              (W.not_isDel_Ba_Bb hdeg3 hrot _).2.2.1⟩ : {d : G.Dart // ¬ W.isDel d}) =
              ⟨W.t' k, (W.not_isDel_Ba_Bb hdeg3 hrot k).2.2.1⟩ :=
            Subtype.ext (congrArg W.t' (Fin.ext htk))
          rwa [heqSub] at h
        have hstep1 : fSub ⟨W.t' k, (W.not_isDel_Ba_Bb hdeg3 hrot k).2.2.1⟩ = ⟨W.d2 k, hnd⟩ := Subtype.ext (by
          rw [W.fCutSub_val]; exact (W.fCutSub_Ba_Bb hdeg3 hrot k).2.2.1)
        exact h1.trans ((sameCycle_iff_exists_nat_iterate fSub _ _).mpr ⟨1, hstep1⟩)
    -- Invariance of the 3 classes (`¬ isRedFace`, `isBaDart`, `isBbDart`) under `fSub`!
    have hBa_inv : ∀ d : {d : G.Dart // ¬ W.isDel d}, W.isBaDart d.1 → W.isBaDart (fSub d).1 := by
      rintro d ⟨k, hk | hk⟩
      · rw [W.fCutSub_val, hk, (W.fCutSub_Ba_Bb hdeg3 hrot k).1]; exact ⟨k, Or.inr rfl⟩
      · rw [W.fCutSub_val, hk, (W.fCutSub_Ba_Bb hdeg3 hrot k).2.1]; exact ⟨W.succ k, Or.inl rfl⟩
    have hBb_inv : ∀ d : {d : G.Dart // ¬ W.isDel d}, W.isBbDart d.1 → W.isBbDart (fSub d).1 := by
      rintro d ⟨k, hk | hk⟩
      · rw [W.fCutSub_val, hk, (W.fCutSub_Ba_Bb hdeg3 hrot k).2.2.1]; exact ⟨k, Or.inr rfl⟩
      · rw [W.fCutSub_val, hk, (W.fCutSub_Ba_Bb hdeg3 hrot k).2.2.2]; exact ⟨W.pred k, Or.inl rfl⟩
    have hNonRed_iter : ∀ (d : {d : G.Dart // ¬ W.isDel d}) (hnot : ¬ W.isRedFace (faceOf rot d.1)) (t : ℕ),
        (fSub^[t] d).1 = (faceSuccessor rot)^[t] d.1 := by
      intro d hnot t; induction t with
      | zero => rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', W.fCutSub_val, ih]
        apply W.fCutSub_eq_faceSuccessor_of_not_red hdeg3 hrot
        rw [faceOf_faceSuccessor_iterate]; exact hnot
    have hBa_red : ∀ d : G.Dart, W.isBaDart d → W.isRedFace (faceOf rot d) := by
      rintro d ⟨k, rfl | rfl⟩
      · exact ⟨k, Or.inl rfl⟩
      · exact ⟨k, Or.inr rfl⟩
    have hBb_red : ∀ d : G.Dart, W.isBbDart d → W.isRedFace (faceOf rot d) := by
      rintro d ⟨k, rfl | rfl⟩
      · exact ⟨k, Or.inr (faceOf_faceSuccessor rot _)⟩
      · exact ⟨k, Or.inl (by
          change faceOf rot (faceSuccessor rot (faceSuccessor rot (W.q k))) = _
          rw [faceOf_faceSuccessor, faceOf_faceSuccessor])⟩
    -- Build explicit bijection `({F : Face rot // ¬ W.isRedFace F} ⊕ Bool) ≃ Quot fSub.SameCycle`!
    let toF : {F : Face rot // ¬ W.isRedFace F} ⊕ Bool → Quot fSub.SameCycle
      | Sum.inr false => Quot.mk _ dBa0
      | Sum.inr true => Quot.mk _ dBb0
      | Sum.inl F =>
        let d := Classical.choose (Quot.exists_rep F.1)
        have hnd : ¬ W.isDel d := fun hdel => F.2 (by
          have hrep : faceOf rot d = F.1 := Classical.choose_spec (Quot.exists_rep F.1)
          rw [← hrep]
          rcases hdel with ⟨k, hk | hk⟩
          · rw [hk]; exact ⟨k, Or.inl (faceOf_faceSuccessor rot _)⟩
          · rw [hk]; refine ⟨k, Or.inr ?_⟩
            have hft' : faceSuccessor rot (W.t' k) = (W.d1 k).symm := (W.hstep k.1).2.2.2.2.2.2.2.2.1
            rw [← hft', faceOf_faceSuccessor]; exact faceOf_faceSuccessor rot (W.rd1 k))
        Quot.mk _ ⟨d, hnd⟩
    have hbij : Function.Bijective toF := by
      constructor
      · intro x y hxy
        cases x with
        | inr bx =>
          cases y with
          | inr by' =>
            cases bx <;> cases by'
            · rfl
            · exfalso
              obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate fSub dBa0 dBb0).mp (quot_sameCycle_exact fSub hxy)
              have hinv : ∀ s, W.isBaDart (fSub^[s] dBa0).1 := fun s => by
                induction s with | zero => exact ⟨k0, Or.inl rfl⟩ | succ s ihs => rw [Function.iterate_succ_apply']; exact hBa_inv _ ihs
              have hval : (fSub^[t] dBa0).1 = W.t' k0 := congrArg Subtype.val ht
              exact W.Ba_disjoint_Bb hrot ⟨hval ▸ hinv t, ⟨k0, Or.inl rfl⟩⟩
            · exfalso
              obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate fSub dBa0 dBb0).mp (quot_sameCycle_exact fSub hxy).symm
              have hinv : ∀ s, W.isBaDart (fSub^[s] dBa0).1 := fun s => by
                induction s with | zero => exact ⟨k0, Or.inl rfl⟩ | succ s ihs => rw [Function.iterate_succ_apply']; exact hBa_inv _ ihs
              have hval : (fSub^[t] dBa0).1 = W.t' k0 := congrArg Subtype.val ht
              exact W.Ba_disjoint_Bb hrot ⟨hval ▸ hinv t, ⟨k0, Or.inl rfl⟩⟩
            · rfl
          | inl Fy =>
            exfalso
            let dy := Classical.choose (Quot.exists_rep Fy.1)
            have hrep : faceOf rot dy = Fy.1 := Classical.choose_spec (Quot.exists_rep Fy.1)
            have hnoty : ¬ W.isRedFace (faceOf rot dy) := by rw [hrep]; exact Fy.2
            cases bx
            · obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate fSub dBa0 _).mp (quot_sameCycle_exact fSub hxy)
              have hinv : ∀ s, W.isBaDart (fSub^[s] dBa0).1 := fun s => by
                induction s with | zero => exact ⟨k0, Or.inl rfl⟩ | succ s ihs => rw [Function.iterate_succ_apply']; exact hBa_inv _ ihs
              have hdy : (fSub^[t] dBa0).1 = dy := congrArg Subtype.val ht
              exact hnoty (hBa_red dy (hdy ▸ hinv t))
            · obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate fSub dBb0 _).mp (quot_sameCycle_exact fSub hxy)
              have hinv : ∀ s, W.isBbDart (fSub^[s] dBb0).1 := fun s => by
                induction s with | zero => exact ⟨k0, Or.inl rfl⟩ | succ s ihs => rw [Function.iterate_succ_apply']; exact hBb_inv _ ihs
              have hdy : (fSub^[t] dBb0).1 = dy := congrArg Subtype.val ht
              exact hnoty (hBb_red dy (hdy ▸ hinv t))
        | inl Fx =>
          cases y with
          | inr by' =>
            exfalso
            let dx := Classical.choose (Quot.exists_rep Fx.1)
            have hrep : faceOf rot dx = Fx.1 := Classical.choose_spec (Quot.exists_rep Fx.1)
            have hnotx : ¬ W.isRedFace (faceOf rot dx) := by rw [hrep]; exact Fx.2
            cases by'
            · obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate fSub dBa0 _).mp (quot_sameCycle_exact fSub hxy).symm
              have hinv : ∀ s, W.isBaDart (fSub^[s] dBa0).1 := fun s => by
                induction s with | zero => exact ⟨k0, Or.inl rfl⟩ | succ s ihs => rw [Function.iterate_succ_apply']; exact hBa_inv _ ihs
              have hdx : (fSub^[t] dBa0).1 = dx := congrArg Subtype.val ht
              exact hnotx (hBa_red dx (hdx ▸ hinv t))
            · obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate fSub dBb0 _).mp (quot_sameCycle_exact fSub hxy).symm
              have hinv : ∀ s, W.isBbDart (fSub^[s] dBb0).1 := fun s => by
                induction s with | zero => exact ⟨k0, Or.inl rfl⟩ | succ s ihs => rw [Function.iterate_succ_apply']; exact hBb_inv _ ihs
              have hdx : (fSub^[t] dBb0).1 = dx := congrArg Subtype.val ht
              exact hnotx (hBb_red dx (hdx ▸ hinv t))
          | inl Fy =>
            congr 1; apply Subtype.ext
            let dx := Classical.choose (Quot.exists_rep Fx.1)
            let dy := Classical.choose (Quot.exists_rep Fy.1)
            have hrepx : faceOf rot dx = Fx.1 := Classical.choose_spec (Quot.exists_rep Fx.1)
            have hrepy : faceOf rot dy = Fy.1 := Classical.choose_spec (Quot.exists_rep Fy.1)
            obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate fSub _ _).mp (quot_sameCycle_exact fSub hxy)
            have hval := congrArg Subtype.val ht
            rw [hNonRed_iter _ (by rw [hrepx]; exact Fx.2) t] at hval
            change (faceSuccessor rot)^[t] dx = dy at hval
            rw [← hrepx, ← hrepy, ← hval, faceOf_faceSuccessor_iterate]
      · intro q; induction q using Quot.ind with | _ d =>
        by_cases hred : W.isRedFace (faceOf rot d.1)
        · rcases W.redFace_dart_cases hred with hdel | hBa | hBb
          · exact absurd hdel d.2
          · exact ⟨Sum.inr false, Quot.sound (hBa_sc d hBa)⟩
          · exact ⟨Sum.inr true, Quot.sound (hBb_sc d hBb)⟩
        · refine ⟨Sum.inl ⟨faceOf rot d.1, hred⟩, ?_⟩
          let d' := Classical.choose (Quot.exists_rep (faceOf rot d.1))
          have hrep : faceOf rot d' = faceOf rot d.1 := Classical.choose_spec (Quot.exists_rep (faceOf rot d.1))
          have hscG : (faceSuccessor rot).SameCycle d' d.1 := (faceOf_eq_iff rot _ _).mp hrep
          obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate (faceSuccessor rot) d' d.1).mp hscG
          refine Quot.sound ((sameCycle_iff_exists_nat_iterate fSub _ _).mpr ⟨t, Subtype.ext ?_⟩)
          rw [hNonRed_iter _ (by rwa [hrep]) t]; exact ht
    have hred_card : (Finset.univ.filter (fun F : Face rot => W.isRedFace F)).card = 4 * W.m := by
      let S1 : Finset (Face rot) := Finset.univ.image (fun k => faceOf rot (W.q k))
      let S2 : Finset (Face rot) := Finset.univ.image (fun k => faceOf rot (W.rd1 k))
      have heq : Finset.univ.filter (fun F : Face rot => W.isRedFace F) = S1 ∪ S2 := by
        refine Finset.ext fun F => ?_
        rw [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_image]
        simp only [Finset.mem_univ, true_and, ChainWitness.isRedFace]
        constructor
        · rintro ⟨k, rfl | rfl⟩
          · exact Or.inl ⟨k, rfl⟩
          · exact Or.inr ⟨k, rfl⟩
        · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
          · exact ⟨k, Or.inl rfl⟩
          · exact ⟨k, Or.inr rfl⟩
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro F h1 h2
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
        exact W.htau_ne_tau' i j hj.symm
      have hinj1 : Function.Injective (fun k => faceOf rot (W.q k)) := fun i j h => W.htau_inj i j h
      have hinj2 : Function.Injective (fun k => faceOf rot (W.rd1 k)) := fun i j h => W.htau'_inj i j h
      rw [heq, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ hinj1,
        Finset.card_image_of_injective _ hinj2,
        Finset.card_univ, Fintype.card_fin]
      omega
    have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Face rot))) (p := fun F => W.isRedFace F)
    rw [Finset.card_univ, hred_card] at hcomp
    have hcard := Nat.card_congr (Equiv.ofBijective toF hbij)
    have : Finite (Quot fSub.SameCycle) := Finite.of_surjective (Quot.mk _) Quot.mk_surjective
    let _ : Fintype (Quot fSub.SameCycle) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_subtype,
      Fintype.card_bool] at hcard
    rw [Nat.card_eq_fintype_card (α := Face rot), Nat.card_eq_fintype_card (α := Quot fSub.SameCycle)]
    omega
  -- 4. Zero isolated vertices in `W.Gcut`!
  have hno_iso : ∀ x : CutVert W, ∃ y : CutVert W, W.Gcut.Adj x y := by
    intro x; cases x with
    | inl v =>
      have hcard_pos : 3 ≤ (dartsAt G v.1).card := by rw [card_dartsAt]; exact hdeg3 v.1
      -- At most 1 dart at `v.1` is deleted!
      have hdel_le1 : ((dartsAt G v.1).filter (fun d => W.isDel d)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro d₁ hd1 d₂ hd2
        have hf1 : d₁.fst = v.1 := (mem_dartsAt_iff _ _).mp (Finset.mem_filter.mp hd1).1
        have hf2 : d₂.fst = v.1 := (mem_dartsAt_iff _ _).mp (Finset.mem_filter.mp hd2).1
        rcases (Finset.mem_filter.mp hd1).2 with ⟨i, rfl | rfl⟩ <;>
        rcases (Finset.mem_filter.mp hd2).2 with ⟨j, rfl | rfl⟩
        · have hij : i = j := W.ha_inj i j (hf1.trans hf2.symm); rw [hij]
        · exfalso; have hbj : (W.d1 j).symm.fst = W.b j := (faceSuccessor_fst rot hrot _).symm
          exact W.ha_ne_b i j (hf1.trans (hf2.symm.trans hbj))
        · exfalso; have hbi : (W.d1 i).symm.fst = W.b i := (faceSuccessor_fst rot hrot _).symm
          exact W.ha_ne_b j i (hf2.trans (hf1.symm.trans hbi))
        · have hbi : (W.d1 i).symm.fst = W.b i := (faceSuccessor_fst rot hrot _).symm
          have hbj : (W.d1 j).symm.fst = W.b j := (faceSuccessor_fst rot hrot _).symm
          have hij : i = j := W.hb_inj i j (hbi.symm.trans (hf1.trans (hf2.symm.trans hbj)))
          rw [hij]
      have hcomp := Finset.card_filter_add_card_filter_not (s := dartsAt G v.1) (p := fun d => W.isDel d)
      have hpos : 0 < ((dartsAt G v.1).filter (fun d => ¬ W.isDel d)).card := by omega
      obtain ⟨d, hd⟩ := Finset.card_pos.mp hpos
      have hdfst : d.fst = v.1 := (mem_dartsAt_iff _ _).mp (Finset.mem_filter.mp hd).1
      have hnd : ¬ W.isDel d := (Finset.mem_filter.mp hd).2
      refine ⟨W.srcCut d.symm, d, hnd, ?_, rfl⟩
      unfold ChainWitness.srcCut; rw [dif_neg (by rw [hdfst]; exact v.2)]
      congr 1; exact Subtype.ext hdfst
    | inr kb =>
      rcases kb with ⟨k, b⟩
      cases b
      · exact ⟨W.srcCut (W.q k).symm, W.q k, (W.not_isDel_Ba_Bb hdeg3 hrot k).1, W.srcCut_q hrot k, rfl⟩
      · exact ⟨W.srcCut (rot (rot (W.q k))).symm, rot (rot (W.q k)),
          by rw [← W.succ_pred k, ← W.t'_eq_rot2_q_succ]; exact (W.not_isDel_Ba_Bb hdeg3 hrot (W.pred k)).2.2.1,
          W.srcCut_rot2_q hrot k, rfl⟩
  -- 5. All `B_a` vertices lie in `c_a`, all `B_b` vertices lie in `c_b`!
  have hB_comp : ∀ k : Fin (2 * W.m),
      W.Gcut.connectedComponentMk (Sum.inr (k, false)) = c_a ∧
      W.Gcut.connectedComponentMk (W.srcCut (W.d1 k)) = c_a ∧
      W.Gcut.connectedComponentMk (Sum.inr (k, true)) = c_b ∧
      W.Gcut.connectedComponentMk (W.srcCut (W.d2 k)) = c_b := by
    have ha_adj : ∀ k : Fin (2 * W.m),
        W.Gcut.Adj (Sum.inr (k, false)) (W.srcCut (W.d1 k)) ∧
        W.Gcut.Adj (W.srcCut (W.d1 k)) (Sum.inr (W.succ k, false)) := by
      intro k
      have hq_symm_src : W.srcCut (W.q k).symm = W.srcCut (W.d1 k) := by
        have hnp : ¬ W.isPinchV (W.d1 k).fst := fun ⟨j, hj⟩ => W.hp_ne_a j k hj
        have hfst : (W.q k).symm.fst = (W.d1 k).fst := (faceSuccessor_fst rot hrot _).symm
        unfold ChainWitness.srcCut; rw [dif_neg hnp, dif_neg (by rwa [hfst])]; congr 1; exact Subtype.ext hfst
      have hrd1_src : W.srcCut (W.rd1 k) = W.srcCut (W.d1 k) := by
        have hnp : ¬ W.isPinchV (W.d1 k).fst := fun ⟨j, hj⟩ => W.hp_ne_a j k hj
        have hfst : (W.rd1 k).fst = (W.d1 k).fst := rot_fst rot hrot _
        unfold ChainWitness.srcCut; rw [dif_neg hnp, dif_neg (by rwa [hfst])]; congr 1; exact Subtype.ext hfst
      refine ⟨⟨W.q k, (W.not_isDel_Ba_Bb hdeg3 hrot k).1, W.srcCut_q hrot k, hq_symm_src⟩,
        ⟨W.rd1 k, (W.not_isDel_Ba_Bb hdeg3 hrot k).2.1, hrd1_src, ?_⟩⟩
      rw [W.rd1_symm_eq_rot_q_succ]; exact W.srcCut_rot_q hdeg3 hrot (W.succ k)
    have hb_adj : ∀ k : Fin (2 * W.m),
        W.Gcut.Adj (Sum.inr (k, true)) (W.srcCut (W.d2 k)) ∧
        W.Gcut.Adj (W.srcCut (W.d2 k)) (Sum.inr (W.succ k, true)) := by
      intro k
      have ht'_symm_src : W.srcCut (W.t' k).symm = W.srcCut (W.d2 k) := by
        have hnp : ¬ W.isPinchV (W.d2 k).fst := fun ⟨j, hj⟩ => W.hp_ne_b j k hj
        have hfst : (W.t' k).symm.fst = (W.d2 k).fst := by
          have hts : (W.t' k).symm = rot (rot (W.d2 k)) := (W.hstep k.1).2.2.2.2.2.2.2.2.2
          rw [hts, rot_fst rot hrot, rot_fst rot hrot]
        unfold ChainWitness.srcCut; rw [dif_neg hnp, dif_neg (by rwa [hfst])]; congr 1; exact Subtype.ext hfst
      refine ⟨⟨(W.d2 k).symm, (W.isDel_symm _).not.mpr (W.not_isDel_Ba_Bb hdeg3 hrot k).2.2.2,
          by rw [W.d2_symm_eq_rot_symm_q]; exact W.srcCut_rot_symm_q hrot k, by simp⟩,
        ⟨(W.t' k).symm, (W.isDel_symm _).not.mpr (W.not_isDel_Ba_Bb hdeg3 hrot k).2.2.1,
          ht'_symm_src, by rw [SimpleGraph.Dart.symm_symm, W.t'_eq_rot2_q_succ]; exact W.srcCut_rot2_q hrot (W.succ k)⟩⟩
    have hwalk : ∀ t : ℕ, (ht : t < 2 * W.m) →
        W.Gcut.connectedComponentMk (Sum.inr (⟨t, ht⟩, false)) = c_a ∧
        W.Gcut.connectedComponentMk (Sum.inr (⟨t, ht⟩, true)) = c_b := by
      intro t; induction t with
      | zero => intro _; exact ⟨rfl, rfl⟩
      | succ t ih =>
        intro ht
        have ⟨h1, h2⟩ := ih (by omega)
        let kt : Fin (2 * W.m) := ⟨t, by omega⟩
        have hsucc_eq : W.succ kt = ⟨t + 1, ht⟩ := Fin.ext (Nat.mod_eq_of_lt ht)
        refine ⟨?_, ?_⟩
        · rw [← hsucc_eq, ← h1]
          exact (SimpleGraph.ConnectedComponent.sound ((ha_adj kt).1.reachable.trans (ha_adj kt).2.reachable)).symm
        · rw [← hsucc_eq, ← h2]
          exact (SimpleGraph.ConnectedComponent.sound ((hb_adj kt).1.reachable.trans (hb_adj kt).2.reachable)).symm
    intro k
    have ⟨h1, h2⟩ := hwalk k.1 k.2
    exact ⟨h1, (SimpleGraph.ConnectedComponent.sound (ha_adj k).1.reachable).symm.trans h1,
      h2, (SimpleGraph.ConnectedComponent.sound (hb_adj k).1.reachable).symm.trans h2⟩
  -- 6. Every vertex of `W.Gcut` lies in `c_a` or `c_b` (by `G.Connected`!)
  have hall_comp : ∀ x : CutVert W, W.Gcut.connectedComponentMk x = c_a ∨ W.Gcut.connectedComponentMk x = c_b := by
    intro x
    cases x with
    | inr kb =>
      rcases kb with ⟨k, b⟩
      cases b
      · left; exact (hB_comp k).1
      · right; exact (hB_comp k).2.2.1
    | inl v =>
      obtain ⟨p⟩ := hconn v.1 (W.p ⟨0, by omega⟩)
      -- Induction on `p` from `u` (`¬ isPinchV u`) to a pinch vertex `p 0`!
      have hwalk_lift : ∀ {u w : Fin n} (q : G.Walk u w) (hu : ¬ W.isPinchV u) (hw : W.isPinchV w),
          W.Gcut.connectedComponentMk (Sum.inl ⟨u, hu⟩) = c_a ∨
          W.Gcut.connectedComponentMk (Sum.inl ⟨u, hu⟩) = c_b := by
        intro u w q
        induction q with
        | nil => intro hu hw; exact absurd hw hu
        | @cons u₁ u₂ w hadj q' ih =>
          intro hu1 hw
          let d : G.Dart := ⟨(u₁, u₂), hadj⟩
          by_cases hdel : W.isDel d
          · rcases hdel with ⟨k, hd | hd⟩
            · left
              have hsrc : W.srcCut (W.d1 k) = Sum.inl ⟨u₁, hu1⟩ := by
                have hf : (W.d1 k).fst = u₁ := by rw [← hd]
                unfold ChainWitness.srcCut; rw [dif_neg (by rw [hf]; exact hu1)]; congr 1; exact Subtype.ext hf
              rw [← hsrc]; exact (hB_comp k).2.1
            · right
              have hsrc : W.srcCut (W.d2 k) = Sum.inl ⟨u₁, hu1⟩ := by
                have hf : (W.d2 k).fst = u₁ := by
                  have h1 := faceSuccessor_fst rot hrot (W.d1 k)
                  have h2 : (W.d1 k).snd = u₁ := by
                    have := congrArg (fun z : G.Dart => z.fst) hd; exact this.symm
                  exact h1.trans h2
                unfold ChainWitness.srcCut; rw [dif_neg (by rw [hf]; exact hu1)]; congr 1; exact Subtype.ext hf
              rw [← hsrc]; exact (hB_comp k).2.2.2
          · have hsrc1 : W.srcCut d = Sum.inl ⟨u₁, hu1⟩ := by
              unfold ChainWitness.srcCut; rw [dif_neg hu1]
            have hadj_cut : W.Gcut.Adj (Sum.inl ⟨u₁, hu1⟩) (W.srcCut d.symm) := ⟨d, hdel, hsrc1, rfl⟩
            have hmk_eq : W.Gcut.connectedComponentMk (Sum.inl ⟨u₁, hu1⟩) =
                W.Gcut.connectedComponentMk (W.srcCut d.symm) :=
              SimpleGraph.ConnectedComponent.sound hadj_cut.reachable
            rw [hmk_eq]
            by_cases hu2 : W.isPinchV u₂
            · obtain ⟨k, hk⟩ := hu2
              have hsrc2 : W.srcCut d.symm = Sum.inr (k, decide (d.symm = rot (rot (W.q k)) ∨ d.symm = rot.symm (W.q k))) :=
                W.srcCut_of_pinch (k := k) hk.symm
              rw [hsrc2]
              cases decide (d.symm = rot (rot (W.q k)) ∨ d.symm = rot.symm (W.q k))
              · left; exact (hB_comp k).1
              · right; exact (hB_comp k).2.2.1
            · have hsrc2 : W.srcCut d.symm = Sum.inl ⟨u₂, hu2⟩ := by
                have hds : d.symm.fst = u₂ := rfl
                unfold ChainWitness.srcCut; rw [dif_neg (by rw [hds]; exact hu2)]; rfl
              rw [hsrc2]; exact ih hu2 hw
      exact hwalk_lift p v.2 ⟨⟨0, by omega⟩, rfl⟩
  -- 7. Apply `euler_le_two_comp_sub_isolated` to `W.Gcut` to prove `c_a ≠ c_b`!
  have hca_ne_cb : c_a ≠ c_b := by
    intro hEq
    have hC1 : Nat.card W.Gcut.ConnectedComponent = 1 := by
      have huniq : ∀ c : W.Gcut.ConnectedComponent, c = c_a := fun c => by
        induction c using SimpleGraph.ConnectedComponent.ind with | _ x =>
          rcases hall_comp x with h | h
          · exact h
          · rw [h, hEq]
      have : Unique W.Gcut.ConnectedComponent := ⟨⟨c_a⟩, huniq⟩
      exact Nat.card_unique
    have hI0 : (Finset.univ.filter (fun v : CutVert W => ∀ w : CutVert W, ¬ W.Gcut.Adj v w)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hno; obtain ⟨y, hy⟩ := hno_iso x; exact hno y hy
    have heul := euler_le_two_comp_sub_isolated (Nat.card W.Gcut.edgeSet) W.Gcut (W.rotCut hdeg3 hrot)
      rfl (W.rotCut_cond hdeg3 hrot)
    rw [hV_cut, hI0, hC1] at heul
    omega
  exact ⟨hV_cut, hE_cut, hF_cut, hno_iso, hB_comp, hall_comp, hca_ne_cb⟩

end CutGraphSplit

/-! ### Step 5B.4: Component Sphericity, Side-Swap WLOG, and Mirror-Free Doubling (`n ≠ 209`) -/

section DoublingAnd209

open Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Induced subgraph on a single connected component `c` of a simple graph `H`. -/
private def compGraph {α : Type*} (H : SimpleGraph α) (c : H.ConnectedComponent) :
    SimpleGraph {x : α // H.connectedComponentMk x = c} where
  Adj u v := H.Adj u.1 v.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.ne rfl⟩

private lemma rotH_fst {α : Type*} {H : SimpleGraph α} (rotH : Equiv.Perm H.Dart)
    (hrotH : ∀ d e : H.Dart, rotH.SameCycle d e ↔ d.fst = e.fst) (d : H.Dart) :
    (rotH d).fst = d.fst :=
  ((hrotH d (rotH d)).mp ⟨1, by simp⟩).symm

private lemma rotH_symm_fst {α : Type*} {H : SimpleGraph α} (rotH : Equiv.Perm H.Dart)
    (hrotH : ∀ d e : H.Dart, rotH.SameCycle d e ↔ d.fst = e.fst) (d : H.Dart) :
    (rotH.symm d).fst = d.fst := by
  have h := rotH_fst rotH hrotH (rotH.symm d)
  rw [perm_apply_inv] at h; exact h.symm

/-- Embed a dart of `compGraph H c` into `H.Dart`. -/
private def compDartEmb {α : Type*} {H : SimpleGraph α} {c : H.ConnectedComponent}
    (d : (compGraph H c).Dart) : H.Dart :=
  ⟨(d.fst.1, d.snd.1), d.adj⟩

private lemma compDartEmb_symm {α : Type*} {H : SimpleGraph α} {c : H.ConnectedComponent}
    (d : (compGraph H c).Dart) : compDartEmb d.symm = (compDartEmb d).symm := rfl

private lemma compDartEmb_injective {α : Type*} {H : SimpleGraph α} {c : H.ConnectedComponent} :
    Function.Injective (compDartEmb (H := H) (c := c)) := by
  intro d₁ d₂ h
  have h1 : d₁.fst.1 = d₂.fst.1 := congrArg (fun z : H.Dart => z.fst) h
  have h2 : d₁.snd.1 = d₂.snd.1 := congrArg (fun z : H.Dart => z.snd) h
  exact SimpleGraph.Dart.ext _ _ (Prod.ext (Subtype.ext h1) (Subtype.ext h2))

/-- Restrict a rotation system `rotH` on `H` to `compGraph H c`. -/
private def compRot {α : Type*} {H : SimpleGraph α} (rotH : Equiv.Perm H.Dart)
    (hrotH : ∀ d e : H.Dart, rotH.SameCycle d e ↔ d.fst = e.fst) (c : H.ConnectedComponent) :
    Equiv.Perm (compGraph H c).Dart where
  toFun d :=
    let e := rotH (compDartEmb d)
    have h1 : H.connectedComponentMk e.fst = c := by rw [rotH_fst rotH hrotH]; exact d.fst.2
    have h2 : H.connectedComponentMk e.snd = c :=
      (SimpleGraph.ConnectedComponent.sound e.adj.reachable).symm.trans h1
    ⟨(⟨e.fst, h1⟩, ⟨e.snd, h2⟩), e.adj⟩
  invFun d :=
    let e := rotH.symm (compDartEmb d)
    have h1 : H.connectedComponentMk e.fst = c := by rw [rotH_symm_fst rotH hrotH]; exact d.fst.2
    have h2 : H.connectedComponentMk e.snd = c :=
      (SimpleGraph.ConnectedComponent.sound e.adj.reachable).symm.trans h1
    ⟨(⟨e.fst, h1⟩, ⟨e.snd, h2⟩), e.adj⟩
  left_inv d := compDartEmb_injective (by
    change rotH.symm (rotH (compDartEmb d)) = compDartEmb d; exact perm_inv_apply rotH _)
  right_inv d := compDartEmb_injective (by
    change rotH (rotH.symm (compDartEmb d)) = compDartEmb d; exact perm_apply_inv rotH _)

private lemma compDartEmb_compRot {α : Type*} {H : SimpleGraph α} (rotH : Equiv.Perm H.Dart)
    (hrotH : ∀ d e : H.Dart, rotH.SameCycle d e ↔ d.fst = e.fst) (c : H.ConnectedComponent)
    (d : (compGraph H c).Dart) :
    compDartEmb (compRot rotH hrotH c d) = rotH (compDartEmb d) := rfl

private lemma compDartEmb_genFaceSucc {α : Type*} {H : SimpleGraph α} (rotH : Equiv.Perm H.Dart)
    (hrotH : ∀ d e : H.Dart, rotH.SameCycle d e ↔ d.fst = e.fst) (c : H.ConnectedComponent)
    (d : (compGraph H c).Dart) :
    compDartEmb (genFaceSucc (compRot rotH hrotH c) d) = genFaceSucc rotH (compDartEmb d) := rfl

private lemma compRot_cond {α : Type*} [Finite α] {H : SimpleGraph α} (rotH : Equiv.Perm H.Dart)
    (hrotH : ∀ d e : H.Dart, rotH.SameCycle d e ↔ d.fst = e.fst) (c : H.ConnectedComponent)
    (d e : (compGraph H c).Dart) :
    (compRot rotH hrotH c).SameCycle d e ↔ d.fst = e.fst := by
  have : Finite H.Dart :=
    Finite.of_injective SimpleGraph.Dart.toProd (fun _ _ h => SimpleGraph.Dart.ext _ _ h)
  have : Finite (compGraph H c).Dart :=
    Finite.of_injective SimpleGraph.Dart.toProd (fun _ _ h => SimpleGraph.Dart.ext _ _ h)
  have hiter : ∀ t : ℕ, compDartEmb ((compRot rotH hrotH c)^[t] d) = rotH^[t] (compDartEmb d) := fun t => by
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', compDartEmb_compRot, ih]
  constructor
  · intro hsc
    obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate _ d e).mp hsc
    have h1 : rotH^[t] (compDartEmb d) = compDartEmb e := by rw [← hiter t, ht]
    have hfst : (compDartEmb d).fst = (compDartEmb e).fst :=
      (hrotH _ _).mp ((sameCycle_iff_exists_nat_iterate rotH _ _).mpr ⟨t, h1⟩)
    exact Subtype.ext hfst
  · intro hfst
    have hscH : rotH.SameCycle (compDartEmb d) (compDartEmb e) :=
      (hrotH _ _).mpr (congrArg Subtype.val hfst)
    obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate rotH _ _).mp hscH
    refine (sameCycle_iff_exists_nat_iterate _ d e).mpr ⟨t, compDartEmb_injective ?_⟩
    rw [hiter t, ht]

private lemma compGraph_card_connectedComponent {α : Type*} {H : SimpleGraph α}
    (c : H.ConnectedComponent) :
    Nat.card (compGraph H c).ConnectedComponent = 1 := by
  obtain ⟨x₀, hx₀⟩ : ∃ x : α, H.connectedComponentMk x = c := by
    induction c using SimpleGraph.ConnectedComponent.ind with | _ x => exact ⟨x, rfl⟩
  let u₀ : {x : α // H.connectedComponentMk x = c} := ⟨x₀, hx₀⟩
  have hreach : ∀ u v : {x : α // H.connectedComponentMk x = c}, (compGraph H c).Reachable u v := by
    intro u v
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (u.2.trans v.2.symm)
    have hlift : ∀ {a b : α} (q : H.Walk a b) (ha : H.connectedComponentMk a = c)
        (hb : H.connectedComponentMk b = c), (compGraph H c).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b q
      induction q with
      | nil => intro ha hb; exact SimpleGraph.Reachable.refl _
      | @cons a₁ a₂ b hadj q' ih =>
        intro ha1 hb
        have ha2 : H.connectedComponentMk a₂ = c :=
          (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm.trans ha1
        exact (SimpleGraph.Adj.reachable (G := compGraph H c) (u := ⟨a₁, ha1⟩) (v := ⟨a₂, ha2⟩) hadj).trans (ih ha2 hb)
    exact hlift p u.2 v.2
  have huniq : ∀ cc : (compGraph H c).ConnectedComponent,
      cc = (compGraph H c).connectedComponentMk u₀ := fun cc => by
    induction cc using SimpleGraph.ConnectedComponent.ind with | _ u =>
      exact SimpleGraph.ConnectedComponent.sound (hreach u u₀)
  have : Unique (compGraph H c).ConnectedComponent := ⟨⟨(compGraph H c).connectedComponentMk u₀⟩, huniq⟩
  exact Nat.card_unique

private lemma genFaceSucc_comp_eq {α : Type*} {H : SimpleGraph α} (rotH : Equiv.Perm H.Dart)
    (hrotH : ∀ d e : H.Dart, rotH.SameCycle d e ↔ d.fst = e.fst) (d : H.Dart) :
    H.connectedComponentMk (genFaceSucc rotH d).fst = H.connectedComponentMk d.fst := by
  change H.connectedComponentMk (rotH d.symm).fst = _
  rw [rotH_fst rotH hrotH]
  exact (SimpleGraph.ConnectedComponent.sound d.adj.reachable).symm

/-- Exact sphericity (`V + F = E + 2`) of BOTH components `c_a` and `c_b` of `W.Gcut`,
together with `V(K_a) + V(K_b) = n + 2 * W.m`! -/
private lemma ChainWitness.ka_kb_euler {rot : Equiv.Perm G.Dart}
    (hconn : G.Connected)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (heuler : n + Nat.card (Face rot) = Nat.card G.edgeSet + 2)
    (W : ChainWitness rot) :
    let c_a := W.Gcut.connectedComponentMk (Sum.inr (⟨0, by have := W.hm_pos; omega⟩, false))
    let c_b := W.Gcut.connectedComponentMk (Sum.inr (⟨0, by have := W.hm_pos; omega⟩, true))
    let Ga := compGraph W.Gcut c_a
    let Gb := compGraph W.Gcut c_b
    let rota := compRot (W.rotCut hdeg3 hrot) (W.rotCut_cond hdeg3 hrot) c_a
    let rotb := compRot (W.rotCut hdeg3 hrot) (W.rotCut_cond hdeg3 hrot) c_b
    Fintype.card {x : CutVert W // W.Gcut.connectedComponentMk x = c_a} +
      Fintype.card {x : CutVert W // W.Gcut.connectedComponentMk x = c_b} = n + 2 * W.m ∧
    Fintype.card {x : CutVert W // W.Gcut.connectedComponentMk x = c_a} +
      Nat.card (GenFace rota) = Nat.card Ga.edgeSet + 2 ∧
    Fintype.card {x : CutVert W // W.Gcut.connectedComponentMk x = c_b} +
      Nat.card (GenFace rotb) = Nat.card Gb.edgeSet + 2 := by
  intro c_a c_b Ga Gb rota rotb
  have hsplit := W.cut_graph_counts_and_split hconn hdeg3 hrot heuler
  obtain ⟨hV_cut, hE_cut, hF_cut, hno_iso, _, hall_comp, hca_ne_cb⟩ := hsplit
  -- 1. Vertex partition: `V_a + V_b = n + 2 * W.m`.
  have hV_sum : Fintype.card {x : CutVert W // W.Gcut.connectedComponentMk x = c_a} +
      Fintype.card {x : CutVert W // W.Gcut.connectedComponentMk x = c_b} = n + 2 * W.m := by
    let eV : CutVert W ≃ {x : CutVert W // W.Gcut.connectedComponentMk x = c_a} ⊕
        {x : CutVert W // W.Gcut.connectedComponentMk x = c_b} :=
      { toFun := fun x =>
          if h : W.Gcut.connectedComponentMk x = c_a then Sum.inl ⟨x, h⟩
          else Sum.inr ⟨x, (hall_comp x).resolve_left h⟩
        invFun := fun s => Sum.elim Subtype.val Subtype.val s
        left_inv := fun x => by dsimp only; split_ifs <;> rfl
        right_inv := fun s => by
          cases s with
          | inl u => dsimp only [Sum.elim]; rw [dif_pos u.2]
          | inr u => dsimp only [Sum.elim]; rw [dif_neg (fun h => hca_ne_cb (h.symm.trans u.2))] }
    rw [← Fintype.card_sum, ← Fintype.card_congr eV, hV_cut]
  -- 2. Edge partition: `E_a + E_b = E(G_cut)`.
  have hE_sum : Nat.card Ga.edgeSet + Nat.card Gb.edgeSet = Nat.card W.Gcut.edgeSet := by
    let eD : W.Gcut.Dart ≃ Ga.Dart ⊕ Gb.Dart :=
      { toFun := fun d =>
          if h : W.Gcut.connectedComponentMk d.fst = c_a then
            have h2 : W.Gcut.connectedComponentMk d.snd = c_a :=
              (SimpleGraph.ConnectedComponent.sound d.adj.reachable).symm.trans h
            Sum.inl ⟨(⟨d.fst, h⟩, ⟨d.snd, h2⟩), d.adj⟩
          else
            have h1 : W.Gcut.connectedComponentMk d.fst = c_b := (hall_comp d.fst).resolve_left h
            have h2 : W.Gcut.connectedComponentMk d.snd = c_b :=
              (SimpleGraph.ConnectedComponent.sound d.adj.reachable).symm.trans h1
            Sum.inr ⟨(⟨d.fst, h1⟩, ⟨d.snd, h2⟩), d.adj⟩
        invFun := fun s => Sum.elim compDartEmb compDartEmb s
        left_inv := fun d => by dsimp only; split_ifs <;> rfl
        right_inv := fun s => by
          cases s with
          | inl d =>
            dsimp only [Sum.elim, compDartEmb]; rw [dif_pos d.fst.2]
          | inr d =>
            dsimp only [Sum.elim, compDartEmb]; rw [dif_neg (fun h => hca_ne_cb (h.symm.trans d.fst.2))] }
    have hD_card : Nat.card W.Gcut.Dart = Nat.card Ga.Dart + Nat.card Gb.Dart := by
      have h1 := Nat.card_congr eD
      have : Finite Ga.Dart := Finite.of_injective SimpleGraph.Dart.toProd (fun _ _ h => SimpleGraph.Dart.ext _ _ h)
      have : Finite Gb.Dart := Finite.of_injective SimpleGraph.Dart.toProd (fun _ _ h => SimpleGraph.Dart.ext _ _ h)
      let _ : Fintype Ga.Dart := Fintype.ofFinite _
      let _ : Fintype Gb.Dart := Fintype.ofFinite _
      rw [h1, Nat.card_eq_fintype_card, Fintype.card_sum, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    have h1 := two_mul_card_edgeSet_eq_card_dart W.Gcut
    have h2 := two_mul_card_edgeSet_eq_card_dart Ga
    have h3 := two_mul_card_edgeSet_eq_card_dart Gb
    omega
  -- 3. Face partition: `F_a + F_b = F(G_cut)`.
  have hF_sum : Nat.card (GenFace rota) + Nat.card (GenFace rotb) =
      Nat.card (GenFace (W.rotCut hdeg3 hrot)) := by
    set R := W.rotCut hdeg3 hrot
    have hR := W.rotCut_cond hdeg3 hrot
    have hiter_a : ∀ (d : Ga.Dart) (t : ℕ),
        compDartEmb ((genFaceSucc rota)^[t] d) = (genFaceSucc R)^[t] (compDartEmb d) := fun d t => by
      induction t with
      | zero => rfl
      | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', compDartEmb_genFaceSucc, ih]
    have hiter_b : ∀ (d : Gb.Dart) (t : ℕ),
        compDartEmb ((genFaceSucc rotb)^[t] d) = (genFaceSucc R)^[t] (compDartEmb d) := fun d t => by
      induction t with
      | zero => rfl
      | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', compDartEmb_genFaceSucc, ih]
    have hcomp_iter : ∀ (d : W.Gcut.Dart) (t : ℕ),
        W.Gcut.connectedComponentMk ((genFaceSucc R)^[t] d).fst = W.Gcut.connectedComponentMk d.fst := fun d t => by
      induction t with
      | zero => rfl
      | succ t ih => rw [Function.iterate_succ_apply', genFaceSucc_comp_eq R hR, ih]
    let toF : GenFace rota ⊕ GenFace rotb → GenFace R
      | Sum.inl q => Quot.lift (fun d : Ga.Dart => Quot.mk (genFaceSucc R).SameCycle (compDartEmb d))
          (fun d₁ d₂ h => Quot.sound (by
            obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate _ d₁ d₂).mp h
            exact (sameCycle_iff_exists_nat_iterate _ _ _).mpr ⟨t, by rw [← hiter_a, ht]⟩)) q
      | Sum.inr q => Quot.lift (fun d : Gb.Dart => Quot.mk (genFaceSucc R).SameCycle (compDartEmb d))
          (fun d₁ d₂ h => Quot.sound (by
            obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate _ d₁ d₂).mp h
            exact (sameCycle_iff_exists_nat_iterate _ _ _).mpr ⟨t, by rw [← hiter_b, ht]⟩)) q
    have hbij : Function.Bijective toF := by
      constructor
      · intro x y hxy
        cases x with
        | inl qa =>
          cases y with
          | inl qa' =>
            congr 1
            induction qa using Quot.ind with | _ d₁ =>
            induction qa' using Quot.ind with | _ d₂ =>
              obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate _ _ _).mp (quot_sameCycle_exact _ hxy)
              refine Quot.sound ((sameCycle_iff_exists_nat_iterate _ d₁ d₂).mpr ⟨t, compDartEmb_injective ?_⟩)
              rw [hiter_a, ht]
          | inr qb =>
            exfalso
            induction qa using Quot.ind with | _ d₁ =>
            induction qb using Quot.ind with | _ d₂ =>
              obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate _ _ _).mp (quot_sameCycle_exact _ hxy)
              have hc := hcomp_iter (compDartEmb d₁) t
              rw [ht] at hc
              exact hca_ne_cb (d₁.fst.2.symm.trans (hc.symm.trans d₂.fst.2))
        | inr qb =>
          cases y with
          | inl qa =>
            exfalso
            induction qb using Quot.ind with | _ d₁ =>
            induction qa using Quot.ind with | _ d₂ =>
              obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate _ _ _).mp (quot_sameCycle_exact _ hxy)
              have hc := hcomp_iter (compDartEmb d₁) t
              rw [ht] at hc
              exact hca_ne_cb (d₂.fst.2.symm.trans (hc.trans d₁.fst.2))
          | inr qb' =>
            congr 1
            induction qb using Quot.ind with | _ d₁ =>
            induction qb' using Quot.ind with | _ d₂ =>
              obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate _ _ _).mp (quot_sameCycle_exact _ hxy)
              refine Quot.sound ((sameCycle_iff_exists_nat_iterate _ d₁ d₂).mpr ⟨t, compDartEmb_injective ?_⟩)
              rw [hiter_b, ht]
      · intro q
        induction q using Quot.ind with | _ d =>
          rcases hall_comp d.fst with h1 | h1
          · have h2 : W.Gcut.connectedComponentMk d.snd = c_a :=
              (SimpleGraph.ConnectedComponent.sound d.adj.reachable).symm.trans h1
            exact ⟨Sum.inl (Quot.mk _ ⟨(⟨d.fst, h1⟩, ⟨d.snd, h2⟩), d.adj⟩), rfl⟩
          · have h2 : W.Gcut.connectedComponentMk d.snd = c_b :=
              (SimpleGraph.ConnectedComponent.sound d.adj.reachable).symm.trans h1
            exact ⟨Sum.inr (Quot.mk _ ⟨(⟨d.fst, h1⟩, ⟨d.snd, h2⟩), d.adj⟩), rfl⟩
    have hcard := Nat.card_congr (Equiv.ofBijective toF hbij)
    have : Finite (GenFace rota) := Finite.of_surjective (Quot.mk _) Quot.mk_surjective
    have : Finite (GenFace rotb) := Finite.of_surjective (Quot.mk _) Quot.mk_surjective
    let _ : Fintype (GenFace rota) := Fintype.ofFinite _
    let _ : Fintype (GenFace rotb) := Fintype.ofFinite _
    change Nat.card (GenFace rota) + Nat.card (GenFace rotb) = Nat.card (GenFace R)
    rw [← hcard, Nat.card_eq_fintype_card (α := GenFace rota ⊕ GenFace rotb), Fintype.card_sum,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  -- 4. Apply `euler_le_two_comp_sub_isolated` to `Ga` and `Gb` separately!
  have hle_a : Fintype.card {x : CutVert W // W.Gcut.connectedComponentMk x = c_a} +
      Nat.card (GenFace rota) ≤ Nat.card Ga.edgeSet + 2 := by
    have hI0 : (Finset.univ.filter (fun v : {x : CutVert W // W.Gcut.connectedComponentMk x = c_a} =>
        ∀ w, ¬ Ga.Adj v w)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _ hno
      obtain ⟨y, hy⟩ := hno_iso v.1
      have hyc : W.Gcut.connectedComponentMk y = c_a :=
        (SimpleGraph.ConnectedComponent.sound hy.reachable).symm.trans v.2
      exact hno ⟨y, hyc⟩ hy
    have he := euler_le_two_comp_sub_isolated (Nat.card Ga.edgeSet) Ga rota rfl (compRot_cond _ _ _)
    rw [hI0, compGraph_card_connectedComponent] at he; omega
  have hle_b : Fintype.card {x : CutVert W // W.Gcut.connectedComponentMk x = c_b} +
      Nat.card (GenFace rotb) ≤ Nat.card Gb.edgeSet + 2 := by
    have hI0 : (Finset.univ.filter (fun v : {x : CutVert W // W.Gcut.connectedComponentMk x = c_b} =>
        ∀ w, ¬ Gb.Adj v w)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _ hno
      obtain ⟨y, hy⟩ := hno_iso v.1
      have hyc : W.Gcut.connectedComponentMk y = c_b :=
        (SimpleGraph.ConnectedComponent.sound hy.reachable).symm.trans v.2
      exact hno ⟨y, hyc⟩ hy
    have he := euler_le_two_comp_sub_isolated (Nat.card Gb.edgeSet) Gb rotb rfl (compRot_cond _ _ _)
    rw [hI0, compGraph_card_connectedComponent] at he; omega
  exact ⟨hV_sum, by omega, by omega⟩

/-- Build a `ChainWitness rot` directly from `red_chain_structure` applied to any `IsPinch57` dart `r₀`. -/
private lemma exists_chainWitness_of_pinch57 {rot : Equiv.Perm G.Dart}
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (heuler : n + Nat.card (Face rot) = Nat.card G.edgeSet + 2)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    (hadm : ∀ v : Fin n, vtype rot v ∈ admissible342) (hn : n = 209)
    (hred209 : Red209Prop rot)
    {r₀ : G.Dart} (hr₀ : IsPinch57 rot r₀) :
    ∃ W : ChainWitness rot, W.r₀ = r₀ ∧
      IsPinch57 rot (rot (rot ((chainStep rot).symm r₀))) ∧
      (∀ k : ℕ, (chainStep rot)^[k] (rot (rot ((chainStep rot).symm r₀))) =
        rot (rot ((chainStep rot)^[2 * W.m - 1 - k % (2 * W.m)] r₀))) := by
  obtain ⟨m, hm_pos, hper, hpar, hno_rot2, hp_inj, ha_inj, hb_inj, hp_ne_a, hp_ne_b, ha_ne_b,
    htau_inj, htau'_inj, htau_ne_tau', hr0'_57, hr0'_orbit⟩ :=
    red_chain_structure rot hdeg3 hrot heuler hface hpos hadm hn hred209 hr₀
  have hstep : ∀ k : ℕ,
      let d := (chainStep rot)^[k] r₀
      let d₁ := faceSuccessor rot d
      let d₂ := faceSuccessor rot d₁
      let t' := faceSuccessor rot (rot d₁)
      vtype rot d₁.fst = [3, 3, 5, 7] ∧
      faceSize rot (rot d₁) = 3 ∧
      vtype rot d₂.fst = [3, 3, 5, 7] ∧
      vtype rot t'.fst = [3, 3, 5, 7] ∧
      faceSize rot t' = 3 ∧
      rot (rot (chainStep rot d)) = t' ∧
      rot (chainStep rot d) = (rot d₁).symm ∧
      faceSuccessor rot d₂ = d ∧
      faceSuccessor rot t' = d₁.symm ∧
      t'.symm = rot (rot d₂) := by
    intro k
    have hp : IsPinch rot ((chainStep rot)^[k] r₀) := by
      rcases Nat.even_or_odd k with hev | hodd
      · exact Or.inl ((hpar k).1 hev)
      · exact Or.inr ((hpar k).2 hodd)
    have h := chainStep_pinch_props rot hdeg3 hrot heuler hface hpos hadm hn hred209 hp
    exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1⟩
  exact ⟨⟨m, hm_pos, r₀, hr₀, hper, hpar, hstep, hno_rot2, hp_inj, ha_inj, hb_inj,
    hp_ne_a, hp_ne_b, ha_ne_b, htau_inj, htau'_inj, htau_ne_tau'⟩, rfl, hr0'_57, hr0'_orbit⟩

/-- **WLOG Side-Swap**: when `n = 209`, there exists a `ChainWitness rot` whose `a`-component `K_a`
is STRICTLY LARGER than its `b`-component `K_b` (`2 * V(K_a) ≥ 210 + 2 * W.m`)! -/
private lemma exists_witness_ka_ge_kb {rot : Equiv.Perm G.Dart}
    (hconn : G.Connected)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (heuler : n + Nat.card (Face rot) = Nat.card G.edgeSet + 2)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    (hadm : ∀ v : Fin n, vtype rot v ∈ admissible342) (hn : n = 209)
    (hex_df : ∃ v : Fin n, isDfaceType (vtype rot v) = true)
    (h5prop : Pent209Prop rot)
    (hred209 : Red209Prop rot) :
    ∃ W : ChainWitness rot,
      let c_a := W.Gcut.connectedComponentMk (Sum.inr (⟨0, by have := W.hm_pos; omega⟩, false))
      let c_b := W.Gcut.connectedComponentMk (Sum.inr (⟨0, by have := W.hm_pos; omega⟩, true))
      Fintype.card {x : CutVert W // W.Gcut.connectedComponentMk x = c_b} <
        Fintype.card {x : CutVert W // W.Gcut.connectedComponentMk x = c_a} := by
  obtain ⟨r₀, hr₀⟩ := exists_pinch57_of_n_eq_209 rot hdeg3 hrot heuler hface hpos hadm hn hex_df h5prop
  obtain ⟨W, hWr0, hr0'_57, hr0'_orbit⟩ :=
    exists_chainWitness_of_pinch57 hdeg3 hrot heuler hface hpos hadm hn hred209 hr₀
  set c_a := W.Gcut.connectedComponentMk (Sum.inr (⟨0, by have := W.hm_pos; omega⟩, false))
  set c_b := W.Gcut.connectedComponentMk (Sum.inr (⟨0, by have := W.hm_pos; omega⟩, true))
  have hsum := (W.ka_kb_euler hconn hdeg3 hrot heuler).1
  by_cases hgt : Fintype.card {x : CutVert W // W.Gcut.connectedComponentMk x = c_b} <
      Fintype.card {x : CutVert W // W.Gcut.connectedComponentMk x = c_a}
  · exact ⟨W, hgt⟩
  · -- Flip to `W'` starting at `r₀' = rot (rot ((chainStep rot).symm r₀))`!
    obtain ⟨W', hW'r0, _, _⟩ :=
      exists_chainWitness_of_pinch57 hdeg3 hrot heuler hface hpos hadm hn hred209 hr0'_57
    set c_a' := W'.Gcut.connectedComponentMk (Sum.inr (⟨0, by have := W'.hm_pos; omega⟩, false))
    set c_b' := W'.Gcut.connectedComponentMk (Sum.inr (⟨0, by have := W'.hm_pos; omega⟩, true))
    have hm_pos := W.hm_pos
    have hm_eq : W'.m = W.m := by
      have hT := hr0'_orbit
      have h0 : rot (rot ((chainStep rot).symm r₀)) = rot (rot ((chainStep rot)^[2 * W.m - 1] r₀)) := by
        simpa using hT 0
      have hper2m : Function.IsPeriodicPt (chainStep rot) (2 * W.m) W'.r₀ := by
        change (chainStep rot)^[2 * W.m] W'.r₀ = W'.r₀
        rw [hW'r0, hT (2 * W.m), h0]; simp
      have hdvd : 2 * W'.m ∣ 2 * W.m := by
        rw [← W'.hper]; exact Function.IsPeriodicPt.minimalPeriod_dvd hper2m
      have hle : W'.m ≤ W.m := by
        have := Nat.le_of_dvd (by omega) hdvd; omega
      by_contra hne
      have hlt : 2 * W'.m < 2 * W.m := by omega
      have h2m' : (chainStep rot)^[2 * W'.m] W'.r₀ = W'.r₀ := by
        rw [← W'.hper]; exact Function.iterate_minimalPeriod
      rw [hW'r0, hT (2 * W'.m), h0, Nat.mod_eq_of_lt hlt] at h2m'
      have hqeq : (chainStep rot)^[2 * W.m - 1 - 2 * W'.m] r₀ = (chainStep rot)^[2 * W.m - 1] r₀ :=
        rot.injective (rot.injective h2m')
      let hi : Fin (2 * W.m) := ⟨2 * W.m - 1 - 2 * W'.m, by omega⟩
      let hj : Fin (2 * W.m) := ⟨2 * W.m - 1, by omega⟩
      have heq_ij : hi = hj := W.hp_inj hi hj (by
        rw [hWr0, hqeq])
      have hval := congrArg Fin.val heq_ij
      dsimp only [hi, hj] at hval
      have := W'.hm_pos; omega
    -- Helper index map `revIdx : Fin (2 * W'.m) ≃ Fin (2 * W.m)` sending `k ↦ 2*m - 1 - k`.
    let revIdx : Fin (2 * W'.m) ≃ Fin (2 * W.m) :=
      { toFun := fun k => ⟨2 * W.m - 1 - k.1, by omega⟩
        invFun := fun k => ⟨2 * W.m - 1 - k.1, by omega⟩
        left_inv := fun k => Fin.ext (by change 2 * W.m - 1 - (2 * W.m - 1 - k.1) = k.1; have := k.2; omega)
        right_inv := fun k => Fin.ext (by change 2 * W.m - 1 - (2 * W.m - 1 - k.1) = k.1; have := k.2; omega) }
    have hq'_eq : ∀ k : Fin (2 * W'.m), W'.q k = rot (rot (W.q (revIdx k))) := fun k => by
      change (chainStep rot)^[k.1] W'.r₀ = rot (rot ((chainStep rot)^[(revIdx k).1] W.r₀))
      rw [hW'r0, hWr0, hr0'_orbit k.1, Nat.mod_eq_of_lt (by omega)]; rfl
    have hp'_eq : ∀ k : Fin (2 * W'.m), W'.p k = W.p (revIdx k) := fun k => by
      change (W'.q k).fst = (W.q (revIdx k)).fst
      rw [hq'_eq k, rot_fst rot hrot, rot_fst rot hrot]
    have hisPinch_iff : ∀ v : Fin n, W'.isPinchV v ↔ W.isPinchV v := fun v => by
      constructor
      · rintro ⟨k, hk⟩; exact ⟨revIdx k, (hp'_eq k).symm.trans hk⟩
      · rintro ⟨k, hk⟩; exact ⟨revIdx.symm k, (hp'_eq _).trans (by rw [Equiv.apply_symm_apply]; exact hk)⟩
    have hd1'_eq : ∀ k : Fin (2 * W'.m), W'.d1 k = (W.d1 (W.pred (revIdx k))).symm := fun k => by
      change faceSuccessor rot (W'.q k) = _
      rw [hq'_eq k]
      have h1 : rot (rot (W.q (revIdx k))) = W.t' (W.pred (revIdx k)) := by
        rw [W.t'_eq_rot2_q_succ, W.succ_pred]
      rw [h1]; exact (W.hstep (W.pred (revIdx k)).1).2.2.2.2.2.2.2.2.1
    have hisDel_iff : ∀ d : G.Dart, W'.isDel d ↔ W.isDel d := fun d => by
      constructor
      · rintro ⟨k, hk | hk⟩
        · exact ⟨W.pred (revIdx k), Or.inr (hk.trans (hd1'_eq k))⟩
        · exact ⟨W.pred (revIdx k), Or.inl (by rw [hk, hd1'_eq k, SimpleGraph.Dart.symm_symm])⟩
      · rintro ⟨j, hj | hj⟩
        · let k := revIdx.symm (W.succ j)
          refine ⟨k, Or.inr ?_⟩
          rw [hd1'_eq k]; simp only [k, Equiv.apply_symm_apply, W.pred_succ, SimpleGraph.Dart.symm_symm]; exact hj
        · let k := revIdx.symm (W.succ j)
          refine ⟨k, Or.inl ?_⟩
          rw [hd1'_eq k]; simp only [k, Equiv.apply_symm_apply, W.pred_succ]; exact hj
    -- Vertex bijection `flipCut : CutVert W' ≃ CutVert W` swapping `a`-side and `b`-side!
    let flipCut : CutVert W' ≃ CutVert W :=
      { toFun := fun x => match x with
          | Sum.inl v => Sum.inl ⟨v.1, (hisPinch_iff v.1).not.mp v.2⟩
          | Sum.inr (k, side) => Sum.inr (revIdx k, !side)
        invFun := fun x => match x with
          | Sum.inl v => Sum.inl ⟨v.1, (hisPinch_iff v.1).not.mpr v.2⟩
          | Sum.inr (k, side) => Sum.inr (revIdx.symm k, !side)
        left_inv := fun x => by
          cases x with
          | inl v => rfl
          | inr ks => rcases ks with ⟨k, s⟩; simp [Bool.not_not]
        right_inv := fun x => by
          cases x with
          | inl v => rfl
          | inr ks => rcases ks with ⟨k, s⟩; simp [Bool.not_not] }
    have hflip_src : ∀ d : G.Dart, flipCut (W'.srcCut d) = W.srcCut d := by
      intro d
      by_cases hp : W'.isPinchV d.fst
      · obtain ⟨k, hk⟩ := hp
        have hkW : d.fst = W.p (revIdx k) := hk.symm.trans (hp'_eq k)
        have hdp := deg4_rot_props rot hrot (d := W.q (revIdx k))
          (by change (vtype rot (W.p (revIdx k))).length = 4; rw [W.vtype_p]; rfl)
        have hr4 : rot (rot (rot (rot (W.q (revIdx k))))) = W.q (revIdx k) := by
          rw [hdp.1, perm_apply_inv]
        have hq'0 : W'.q k = rot (rot (W.q (revIdx k))) := hq'_eq k
        have hq'1 : rot (W'.q k) = rot.symm (W.q (revIdx k)) := by rw [hq'0, hdp.1]
        have hq'2 : rot (rot (W'.q k)) = W.q (revIdx k) := by rw [hq'0, hr4]
        have hq'3 : rot.symm (W'.q k) = rot (W.q (revIdx k)) := by rw [hq'0, perm_inv_apply]
        rcases W.dart_at_pinch_cases hrot hkW with rfl | rfl | rfl | rfl
        · rw [← hq'2, W'.srcCut_rot2_q hrot k, hq'2, W.srcCut_q hrot]; rfl
        · rw [← hq'3, W'.srcCut_rot_symm_q hrot k, hq'3, W.srcCut_rot_q hdeg3 hrot]; rfl
        · rw [← hq'0, W'.srcCut_q hrot k, hq'0, W.srcCut_rot2_q hrot]; rfl
        · rw [← hq'1, W'.srcCut_rot_q hdeg3 hrot k, hq'1, W.srcCut_rot_symm_q hrot]; rfl
      · have hpW : ¬ W.isPinchV d.fst := (hisPinch_iff d.fst).not.mp hp
        unfold ChainWitness.srcCut; rw [dif_neg hp, dif_neg hpW]; rfl
    have hflip_adj : ∀ x y : CutVert W', W'.Gcut.Adj x y ↔ W.Gcut.Adj (flipCut x) (flipCut y) := by
      intro x y; constructor
      · rintro ⟨d, hnd, h1, h2⟩
        exact ⟨d, (hisDel_iff d).not.mp hnd, by rw [← h1, hflip_src], by rw [← h2, hflip_src]⟩
      · rintro ⟨d, hnd, h1, h2⟩
        exact ⟨d, (hisDel_iff d).not.mpr hnd,
          flipCut.injective (by rw [hflip_src, h1]), flipCut.injective (by rw [hflip_src, h2])⟩
    have hflip_reach : ∀ x y : CutVert W', W'.Gcut.Reachable x y ↔ W.Gcut.Reachable (flipCut x) (flipCut y) := by
      intro x y; constructor
      · rintro ⟨p⟩; induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | cons hadj _ ih => exact ((hflip_adj _ _).mp hadj).reachable.trans ih
      · intro hr
        have hlift : ∀ {u v : CutVert W} (q : W.Gcut.Walk u v),
            W'.Gcut.Reachable (flipCut.symm u) (flipCut.symm v) := by
          intro u v q; induction q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons u₁ u₂ v hadj _ ih =>
            have h' : W'.Gcut.Adj (flipCut.symm u₁) (flipCut.symm u₂) :=
              (hflip_adj _ _).mpr (by simpa using hadj)
            exact h'.reachable.trans ih
        obtain ⟨q⟩ := hr
        simpa using hlift q
    have hsplitW := W.cut_graph_counts_and_split hconn hdeg3 hrot heuler
    have hflip_ca : W.Gcut.connectedComponentMk (flipCut (Sum.inr (⟨0, by have := W'.hm_pos; omega⟩, false))) = c_b := by
      exact (hsplitW.2.2.2.2.1 (revIdx ⟨0, by have := W'.hm_pos; omega⟩)).2.2.1
    have hcomp_iff : ∀ x : CutVert W', W'.Gcut.connectedComponentMk x = c_a' ↔
        W.Gcut.connectedComponentMk (flipCut x) = c_b := by
      intro x
      rw [← hflip_ca]
      exact ⟨fun h => SimpleGraph.ConnectedComponent.sound ((hflip_reach _ _).mp (SimpleGraph.ConnectedComponent.exact h)),
        fun h => SimpleGraph.ConnectedComponent.sound ((hflip_reach _ _).mpr (SimpleGraph.ConnectedComponent.exact h))⟩
    have hcard_a' : Fintype.card {x : CutVert W' // W'.Gcut.connectedComponentMk x = c_a'} =
        Fintype.card {x : CutVert W // W.Gcut.connectedComponentMk x = c_b} := by
      refine Fintype.card_congr
        { toFun := fun u => ⟨flipCut u.1, (hcomp_iff u.1).mp u.2⟩
          invFun := fun v => ⟨flipCut.symm v.1, (hcomp_iff _).mpr (by simpa using v.2)⟩
          left_inv := fun u => Subtype.ext (flipCut.symm_apply_apply u.1)
          right_inv := fun v => Subtype.ext (flipCut.apply_symm_apply v.1) }
    have hsum' := (W'.ka_kb_euler hconn hdeg3 hrot heuler).1
    refine ⟨W', ?_⟩
    change Fintype.card {x : CutVert W' // W'.Gcut.connectedComponentMk x = c_b'} <
      Fintype.card {x : CutVert W' // W'.Gcut.connectedComponentMk x = c_a'}
    change Fintype.card {x : CutVert W' // W'.Gcut.connectedComponentMk x = c_a'} +
      Fintype.card {x : CutVert W' // W'.Gcut.connectedComponentMk x = c_b'} = n + 2 * W'.m at hsum'
    change Fintype.card {x : CutVert W // W.Gcut.connectedComponentMk x = c_a} +
      Fintype.card {x : CutVert W // W.Gcut.connectedComponentMk x = c_b} = n + 2 * W.m at hsum
    omega

/-- If the darts incident to `v₁` in `(G₁, rot₁)` biject to those incident to `v₂` in `(G₂, rot₂)`
preserving `faceSize`, then `vtype rot₁ v₁ = vtype rot₂ v₂`. -/
private lemma vtype_eq_of_dart_equiv {n₁ n₂ : ℕ} {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (rot₁ : Equiv.Perm G₁.Dart) (rot₂ : Equiv.Perm G₂.Dart)
    {v₁ : Fin n₁} {v₂ : Fin n₂}
    (e : {d : G₁.Dart // d.fst = v₁} ≃ {d : G₂.Dart // d.fst = v₂})
    (hfs : ∀ d : {d : G₁.Dart // d.fst = v₁}, faceSize rot₁ d.1 = faceSize rot₂ (e d).1) :
    vtype rot₁ v₁ = vtype rot₂ v₂ := by
  have hcnt : ∀ {m : ℕ} {H : SimpleGraph (Fin m)} (r : Equiv.Perm H.Dart) (v : Fin m) (k : ℕ),
      Multiset.count k ((dartsAt H v).val.map (faceSize r)) =
        Nat.card {d : {d : H.Dart // d.fst = v} // faceSize r d.1 = k} := by
    intro m H r v k
    have h1 : Multiset.count k ((dartsAt H v).val.map (faceSize r)) =
        ((dartsAt H v).filter (fun d => faceSize r d = k)).card := by
      rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
      congr 1; exact Multiset.filter_congr (fun _ _ => eq_comm)
    rw [h1, ← Fintype.card_coe, Nat.card_eq_fintype_card]
    refine Fintype.card_congr
      { toFun := fun x => ⟨⟨x.1, (mem_dartsAt_iff v x.1).mp (Finset.mem_filter.mp x.2).1⟩,
          (Finset.mem_filter.mp x.2).2⟩
        invFun := fun y => ⟨y.1.1, Finset.mem_filter.mpr ⟨(mem_dartsAt_iff v y.1.1).mpr y.1.2, y.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  unfold vtype; congr 1
  apply Multiset.ext.mpr; intro k
  rw [hcnt rot₁ v₁ k, hcnt rot₂ v₂ k]
  refine Nat.card_congr
    { toFun := fun x => ⟨e x.1, (hfs x.1).symm.trans x.2⟩
      invFun := fun y => ⟨e.symm y.1, (hfs (e.symm y.1)).trans (by rw [Equiv.apply_symm_apply]; exact y.2)⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }

/-- **Mirror-Free Doubling Contradiction**: given a `ChainWitness rot` with `n = 209` and
`V(K_a) > V(K_b)`, doubling `K_a` along its boundary `4m`-cycle `B_a` (with index reflections
`rev0` / `rev1` so NO rotation reversal is needed) produces a spherical admissible positive-curvature
map `(G', rot')` on `n' = 2 * V(K_a) - 2 * m ≥ 210` vertices, contradicting `thm_n_le_210` + `thm_n_ne_210`! -/
private abbrev KaNP {rot : Equiv.Perm G.Dart} (W : ChainWitness rot) : Type :=
  {v : {u : Fin n // ¬ W.isPinchV u} //
    W.Gcut.connectedComponentMk (Sum.inl v) =
      W.Gcut.connectedComponentMk (Sum.inr (⟨0, by have := W.hm_pos; omega⟩, false))}

private abbrev KaDart {rot : Equiv.Perm G.Dart} (W : ChainWitness rot) : Type :=
  {d : G.Dart // ¬ W.isDel d ∧
    W.Gcut.connectedComponentMk (W.srcCut d) =
      W.Gcut.connectedComponentMk (Sum.inr (⟨0, by have := W.hm_pos; omega⟩, false))}

private abbrev DblVert {rot : Equiv.Perm G.Dart} (W : ChainWitness rot) : Type :=
  (KaNP W × Bool) ⊕ Fin (2 * W.m)

private abbrev DblDart {rot : Equiv.Perm G.Dart} (W : ChainWitness rot) : Type :=
  (KaDart W × Bool) ⊕ (Fin (2 * W.m) × Bool)

/-- Vertex-type preservation for the mirror-free doubled map: every vertex `v'` of `(G', rot')`
has the EXACT `vtype` of its corresponding vertex in `(G, rot)`. -/
private lemma doubling_vtype {rot : Equiv.Perm G.Dart}
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (W : ChainWitness rot)
    (hB_comp : ∀ k : Fin (2 * W.m),
      W.Gcut.connectedComponentMk (Sum.inr (k, false)) =
        W.Gcut.connectedComponentMk (Sum.inr (⟨0, by have := W.hm_pos; omega⟩, false)) ∧
      W.Gcut.connectedComponentMk (W.srcCut (W.d1 k)) =
        W.Gcut.connectedComponentMk (Sum.inr (⟨0, by have := W.hm_pos; omega⟩, false)) ∧
      W.Gcut.connectedComponentMk (Sum.inr (k, true)) =
        W.Gcut.connectedComponentMk (Sum.inr (⟨0, by have := W.hm_pos; omega⟩, true)) ∧
      W.Gcut.connectedComponentMk (W.srcCut (W.d2 k)) =
        W.Gcut.connectedComponentMk (Sum.inr (⟨0, by have := W.hm_pos; omega⟩, true)))
    (hca_ne_cb : W.Gcut.connectedComponentMk (Sum.inr (⟨0, by have := W.hm_pos; omega⟩, false)) ≠
      W.Gcut.connectedComponentMk (Sum.inr (⟨0, by have := W.hm_pos; omega⟩, true)))
    (rev0 rev1 : Fin (2 * W.m) → Fin (2 * W.m))
    (rev0_rev0 : ∀ k, rev0 (rev0 k) = k)
    (rev1_rev1 : ∀ k, rev1 (rev1 k) = k)
    (rev1_parity : ∀ k, (Even k.1 → Odd (rev1 k).1) ∧ (Odd k.1 → Even (rev1 k).1))
    (qKa rotQKa qSymmKa rd1Ka : Fin (2 * W.m) → KaDart W)
    (hqKa_val : ∀ k, (qKa k).1 = W.q k)
    (hrotQKa_val : ∀ k, (rotQKa k).1 = rot (W.q k))
    (hqSymmKa_val : ∀ k, (qSymmKa k).1 = (W.q k).symm)
    (hrd1Ka_val : ∀ k, (rd1Ka k).1 = W.rd1 k)
    (aVert : Fin (2 * W.m) → KaNP W)
    (haVert_val : ∀ k, (aVert k).1.1 = W.a k)
    (srcDbl : DblDart W → DblVert W)
    (hsrc_qKa : ∀ k s, srcDbl (Sum.inl (qKa k, s)) = Sum.inr (if s then rev1 k else k))
    (hsrc_rotQKa : ∀ k s, srcDbl (Sum.inl (rotQKa k, s)) = Sum.inr (if s then rev1 k else k))
    (hsrc_inr_false : ∀ k, srcDbl (Sum.inr (k, false)) = Sum.inl (aVert k, false))
    (hsrc_inr_true : ∀ k, srcDbl (Sum.inr (k, true)) = Sum.inl (aVert (rev0 k), true))
    (hsrc_inl_nonpinch : ∀ (d : KaDart W) (s : Bool) (u : KaNP W), W.srcCut d.1 = Sum.inl u.1 →
      srcDbl (Sum.inl (d, s)) = Sum.inl (u, s))
    (hpinch_darts : ∀ (k : Fin (2 * W.m)) (z : DblDart W), srcDbl z = Sum.inr k →
      z = Sum.inl (qKa k, false) ∨ z = Sum.inl (rotQKa k, false) ∨
      z = Sum.inl (qKa (rev1 k), true) ∨ z = Sum.inl (rotQKa (rev1 k), true))
    (ha_darts : ∀ (k : Fin (2 * W.m)) (s : Bool) (z : DblDart W), srcDbl z = Sum.inl (aVert k, s) →
      z = Sum.inr (if s then rev0 k else k, s) ∨
      z = Sum.inl (rd1Ka k, s) ∨
      (∃ hd : ¬ W.isDel (rot (W.rd1 k)) ∧
          W.Gcut.connectedComponentMk (W.srcCut (rot (W.rd1 k))) =
            W.Gcut.connectedComponentMk (Sum.inr (⟨0, by have := W.hm_pos; omega⟩, false)),
        z = Sum.inl (⟨rot (W.rd1 k), hd⟩, s)) ∨
      z = Sum.inl (qSymmKa k, s))
    (hnp_of_src_inl : ∀ {d : KaDart W} {s' s : Bool} {u : KaNP W},
      srcDbl (Sum.inl (d, s')) = Sum.inl (u, s) → ¬ W.isPinchV d.1.fst ∧ d.1.fst = u.1.1 ∧ s' = s)
    (fDbl : Equiv.Perm (DblDart W))
    (hcard_fDbl_nonred : ∀ (d : KaDart W) (s : Bool), ¬ W.isRedFace (faceOf rot d.1) →
      Nat.card {z : DblDart W // fDbl.SameCycle (Sum.inl (d, s)) z} = faceSize rot d.1)
    (hcard_tau0 : ∀ k : Fin (2 * W.m),
      Nat.card {z : DblDart W // fDbl.SameCycle (Sum.inl (qKa k, false)) z} = 3 ∧
      Nat.card {z : DblDart W // fDbl.SameCycle (Sum.inr (k, false)) z} = 3 ∧
      Nat.card {z : DblDart W // fDbl.SameCycle (Sum.inl (rd1Ka (rev0 k), true)) z} = 3)
    (hcard_tau1 : ∀ k : Fin (2 * W.m),
      Nat.card {z : DblDart W // fDbl.SameCycle (Sum.inl (qKa k, true)) z} = 3 ∧
      Nat.card {z : DblDart W // fDbl.SameCycle (Sum.inr (rev0 k, true)) z} = 3 ∧
      Nat.card {z : DblDart W // fDbl.SameCycle (Sum.inl (rd1Ka (rev0 k), false)) z} = 3)
    {n' : ℕ} {G' : SimpleGraph (Fin n')} (rot' : Equiv.Perm G'.Dart)
    (eV : DblVert W ≃ Fin n') (eD : G'.Dart ≃ DblDart W)
    (heD_fst : ∀ d : G'.Dart, srcDbl (eD d) = eV.symm d.fst)
    (hfs_eq : ∀ d : G'.Dart, faceSize rot' d = Nat.card {z : DblDart W // fDbl.SameCycle (eD d) z}) :
    ∀ v' : Fin n', ∃ v : Fin n, vtype rot' v' = vtype rot v := by
  intro v'
  have hlft : ∀ (v : Fin n) (φ : {z : DblDart W // srcDbl z = eV.symm v'} ≃ {d : G.Dart // d.fst = v}),
      (∀ z, Nat.card {w : DblDart W // fDbl.SameCycle z.1 w} = faceSize rot (φ z).1) →
      vtype rot' v' = vtype rot v := by
    intro v φ hφ
    let e1 : {d : G'.Dart // d.fst = v'} ≃ {z : DblDart W // srcDbl z = eV.symm v'} :=
      { toFun := fun d => ⟨eD d.1, (heD_fst d.1).trans (congrArg eV.symm d.2)⟩
        invFun := fun z => ⟨eD.symm z.1, eV.symm.injective ((heD_fst (eD.symm z.1)).symm.trans
          (by rw [Equiv.apply_symm_apply]; exact z.2))⟩
        left_inv := fun d => Subtype.ext (eD.symm_apply_apply d.1)
        right_inv := fun z => Subtype.ext (eD.apply_symm_apply z.1) }
    exact vtype_eq_of_dart_equiv rot' rot (e1.trans φ) (fun d => (hfs_eq d.1).trans (hφ (e1 d)))
  cases hv : eV.symm v' with
  | inr k =>
    have hdp := deg4_rot_props rot hrot (d := W.q k) (by change (vtype rot (W.p k)).length = 4; rw [W.vtype_p k]; rfl)
    have hq_ne_rq : W.q k ≠ rot (W.q k) := (rot_ne_self rot hdeg3 hrot _).symm
    have hq_ne_r2q : W.q k ≠ rot (rot (W.q k)) := hdp.2.2.1.symm
    have hq_ne_rsq : W.q k ≠ rot.symm (W.q k) := (rot_symm_ne_self rot hdeg3 hrot _).symm
    have hrq_ne_r2q : rot (W.q k) ≠ rot (rot (W.q k)) := hdp.2.2.2.1.symm
    have hrq_ne_rsq : rot (W.q k) ≠ rot.symm (W.q k) := rot_ne_rot_symm rot hdeg3 hrot _
    have hr2q_ne_rsq : rot (rot (W.q k)) ≠ rot.symm (W.q k) := hdp.2.2.2.2.1
    have h0s : srcDbl (Sum.inl (qKa k, false)) = eV.symm v' := by rw [hv, hsrc_qKa]; rfl
    have h1s : srcDbl (Sum.inl (rotQKa k, false)) = eV.symm v' := by rw [hv, hsrc_rotQKa]; rfl
    have h2s : srcDbl (Sum.inl (qKa (rev1 k), true)) = eV.symm v' := by rw [hv, hsrc_qKa]; simp [rev1_rev1]
    have h3s : srcDbl (Sum.inl (rotQKa (rev1 k), true)) = eV.symm v' := by rw [hv, hsrc_rotQKa]; simp [rev1_rev1]
    have hne_01 : Sum.inl (rotQKa k, false) ≠ (Sum.inl (qKa k, false) : DblDart W) := fun e =>
      hq_ne_rq (by have h := congrArg Subtype.val (Prod.mk.inj (Sum.inl.inj e)).1; rw [hrotQKa_val, hqKa_val] at h; exact h.symm)
    have hne_23 : Sum.inl (rotQKa (rev1 k), true) ≠ (Sum.inl (qKa (rev1 k), true) : DblDart W) := fun e =>
      rot_ne_self rot hdeg3 hrot (W.q (rev1 k))
        (by have h := congrArg Subtype.val (Prod.mk.inj (Sum.inl.inj e)).1; rw [hrotQKa_val, hqKa_val] at h; exact h)
    let φp : {z : DblDart W // srcDbl z = eV.symm v'} ≃ {d : G.Dart // d.fst = W.p k} :=
      { toFun := fun z =>
          if z.1 = Sum.inl (qKa k, false) then ⟨W.q k, rfl⟩
          else if z.1 = Sum.inl (rotQKa k, false) then ⟨rot (W.q k), rot_fst rot hrot _⟩
          else if z.1 = Sum.inl (qKa (rev1 k), true) then ⟨rot (rot (W.q k)), by rw [rot_fst rot hrot, rot_fst rot hrot]; rfl⟩
          else ⟨rot.symm (W.q k), rot_symm_fst rot hrot _⟩
        invFun := fun d =>
          if d.1 = W.q k then ⟨Sum.inl (qKa k, false), h0s⟩
          else if d.1 = rot (W.q k) then ⟨Sum.inl (rotQKa k, false), h1s⟩
          else if d.1 = rot (rot (W.q k)) then ⟨Sum.inl (qKa (rev1 k), true), h2s⟩
          else ⟨Sum.inl (rotQKa (rev1 k), true), h3s⟩
        left_inv := fun z => by
          rcases z with ⟨zval, hz⟩
          rcases hpinch_darts k zval (hz.trans hv) with rfl | rfl | rfl | rfl
          · apply Subtype.ext; simp
          · apply Subtype.ext; simp [hne_01, hq_ne_rq.symm]
          · apply Subtype.ext; simp [hq_ne_r2q.symm, hrq_ne_r2q.symm]
          · apply Subtype.ext; simp [hne_23, hq_ne_rsq.symm, hrq_ne_rsq.symm, hr2q_ne_rsq.symm]
        right_inv := fun d => by
          rcases d with ⟨dval, hd⟩
          rcases W.dart_at_pinch_cases hrot hd with rfl | rfl | rfl | rfl
          · apply Subtype.ext; simp
          · apply Subtype.ext; simp [hq_ne_rq.symm, hne_01]
          · apply Subtype.ext; simp [hq_ne_r2q.symm, hrq_ne_r2q.symm]
          · apply Subtype.ext; simp [hq_ne_rsq.symm, hrq_ne_rsq.symm, hr2q_ne_rsq.symm, hne_23] }
    refine ⟨W.p k, hlft (W.p k) φp ?_⟩
    intro z
    have hnotRed_rotQ : ∀ j : Fin (2 * W.m), ¬ W.isRedFace (faceOf rot (rot (W.q j))) := fun j hred => by
      have h57 : faceSize rot (rot (W.q j)) = 5 ∨ faceSize rot (rot (W.q j)) = 7 := by
        rcases W.q_pinch j with hp | hp
        · left; exact hp.2.2.1
        · right; exact hp.2.2.1
      rcases hred with ⟨i, hi | hi⟩
      · have h3 : faceSize rot (rot (W.q j)) = 3 := by
          rw [faceSize_congr rot hi]; rcases W.q_pinch i with hp | hp <;> exact hp.2.1
        omega
      · have h3 : faceSize rot (rot (W.q j)) = 3 := by
          rw [faceSize_congr rot hi]; exact (W.hstep i.1).2.1
        omega
    rcases z with ⟨zval, hz⟩
    rcases hpinch_darts k zval (hz.trans hv) with rfl | rfl | rfl | rfl
    · simp only [φp, Equiv.coe_fn_mk, ↓reduceIte, (hcard_tau0 k).1]
      rcases W.q_pinch k with hp | hp <;> exact hp.2.1.symm
    · simp only [φp, Equiv.coe_fn_mk, hne_01, ↓reduceIte]
      have hnr := hcard_fDbl_nonred (rotQKa k) false (by rw [hrotQKa_val]; exact hnotRed_rotQ k)
      rwa [hrotQKa_val] at hnr
    · have hne_a : Sum.inl (qKa (rev1 k), true) ≠ (Sum.inl (qKa k, false) : DblDart W) := by simp
      have hne_b : Sum.inl (qKa (rev1 k), true) ≠ (Sum.inl (rotQKa k, false) : DblDart W) := by simp
      simp only [φp, Equiv.coe_fn_mk, hne_a, hne_b, ↓reduceIte, (hcard_tau1 (rev1 k)).1]
      have ht3 : faceSize rot (rot (rot (W.q k))) = 3 := by
        have h1 : rot (rot (W.q k)) = W.t' (W.pred k) := by rw [W.t'_eq_rot2_q_succ, W.succ_pred]
        rw [h1]; exact (W.hstep (W.pred k).1).2.2.2.2.1
      exact ht3.symm
    · have hne_a : Sum.inl (rotQKa (rev1 k), true) ≠ (Sum.inl (qKa k, false) : DblDart W) := by simp
      have hne_b : Sum.inl (rotQKa (rev1 k), true) ≠ (Sum.inl (rotQKa k, false) : DblDart W) := by simp
      simp only [φp, Equiv.coe_fn_mk, hne_a, hne_b, hne_23, ↓reduceIte]
      have hnr := hcard_fDbl_nonred (rotQKa (rev1 k)) true (by rw [hrotQKa_val]; exact hnotRed_rotQ (rev1 k))
      rw [hrotQKa_val] at hnr; rw [hnr]
      rcases Nat.even_or_odd k.1 with hev | hodd
      · have h57 := (W.hpar k.1).1 hev
        have h75 := (W.hpar (rev1 k).1).2 ((rev1_parity k).1 hev)
        exact h75.2.2.1.trans h57.2.2.2.symm
      · have h75 := (W.hpar k.1).2 hodd
        have h57 := (W.hpar (rev1 k).1).1 ((rev1_parity k).2 hodd)
        exact h57.2.2.1.trans h75.2.2.2.symm
  | inl us =>
    rcases us with ⟨u, s⟩
    by_cases ha : ∃ k : Fin (2 * W.m), u = aVert k
    · obtain ⟨k, rfl⟩ := ha
      let zNew : DblDart W := Sum.inr (if s then rev0 k else k, s)
      have hzNew_src : srcDbl zNew = eV.symm v' := by
        rw [hv]; cases s
        · exact hsrc_inr_false k
        · simp only [zNew, ↓reduceIte]; rw [hsrc_inr_true, rev0_rev0]
      have hka_of_a : ∀ (d : G.Dart), d.fst = W.a k → d ≠ W.d1 k →
          ¬ W.isDel d ∧ W.Gcut.connectedComponentMk (W.srcCut d) =
            W.Gcut.connectedComponentMk (Sum.inr (⟨0, by have := W.hm_pos; omega⟩, false)) := by
        intro d hfst hne
        have hnd : ¬ W.isDel d := by
          rintro ⟨j, rfl | rfl⟩
          · exact hne (congrArg W.d1 (W.ha_inj j k hfst))
          · exact W.ha_ne_b k j (hfst.symm.trans (faceSuccessor_fst rot hrot _).symm)
        have hnp : ¬ W.isPinchV (W.a k) := fun ⟨j, hj⟩ => W.hp_ne_a j k hj
        have hsc : W.srcCut d = W.srcCut (W.d1 k) := by
          unfold ChainWitness.srcCut
          rw [dif_neg (by rw [hfst]; exact hnp), dif_neg (by change ¬ W.isPinchV (W.a k); exact hnp)]
          congr 1; exact Subtype.ext hfst
        exact ⟨hnd, by rw [hsc]; exact (hB_comp k).2.1⟩
      let φa : {z : DblDart W // srcDbl z = eV.symm v'} ≃ {d : G.Dart // d.fst = W.a k} :=
        { toFun := fun z => match z with
            | ⟨Sum.inl (d, _), hz⟩ => ⟨d.1, (hnp_of_src_inl (hz.trans hv)).2.1.trans (haVert_val k)⟩
            | ⟨Sum.inr _, _⟩ => ⟨W.d1 k, rfl⟩
          invFun := fun d =>
            if h : d.1 = W.d1 k then ⟨zNew, hzNew_src⟩
            else ⟨Sum.inl (⟨d.1, hka_of_a d.1 d.2 h⟩, s), by
              rw [hv]
              have hnp : ¬ W.isPinchV d.1.fst := fun ⟨j, hj⟩ => W.hp_ne_a j k (hj.trans d.2)
              have hsc : W.srcCut d.1 = Sum.inl (aVert k).1 := by
                unfold ChainWitness.srcCut; rw [dif_neg hnp]; congr 1
                exact Subtype.ext (d.2.trans (haVert_val k).symm)
              exact hsrc_inl_nonpinch ⟨d.1, hka_of_a d.1 d.2 h⟩ s (aVert k) hsc⟩
          left_inv := fun z => by
            rcases z with ⟨⟨d, s'⟩ | ⟨j, b⟩, hz⟩
            · have hne : d.1 ≠ W.d1 k := fun h => d.2.1 ⟨k, Or.inl h⟩
              have hs' : s' = s := (hnp_of_src_inl (hz.trans hv)).2.2
              subst hs'; apply Subtype.ext; dsimp only; rw [dif_neg hne]
            · apply Subtype.ext; dsimp only; rw [dif_pos rfl]
              rcases ha_darts k s (Sum.inr (j, b)) (hz.trans hv) with h | h | ⟨_, h⟩ | h
              · exact h.symm
              · cases h
              · cases h
              · cases h
          right_inv := fun d => by
            rcases d with ⟨dval, hd⟩; dsimp only [zNew]
            by_cases h : dval = W.d1 k
            · rw [dif_pos h]; exact Subtype.ext h.symm
            · rw [dif_neg h] }
      refine ⟨W.a k, hlft (W.a k) φa ?_⟩
      intro z
      rcases z with ⟨zval, hz⟩
      rcases ha_darts k s zval (hz.trans hv) with rfl | rfl | ⟨hd, rfl⟩ | rfl
      · have hd1_3 : faceSize rot (W.d1 k) = 3 := by
          rw [show W.d1 k = faceSuccessor rot (W.q k) from rfl, faceSize_faceSuccessor]
          rcases W.q_pinch k with hp | hp <;> exact hp.2.1
        simp only [φa, Equiv.coe_fn_mk]
        cases s
        · simp only [Bool.false_eq_true, ↓reduceIte, (hcard_tau0 k).2.1, hd1_3]
        · simp only [↓reduceIte, (hcard_tau1 k).2.1, hd1_3]
      · have hrd1_3 : faceSize rot (W.rd1 k) = 3 := (W.hstep k.1).2.1
        simp only [φa, Equiv.coe_fn_mk]; rw [hrd1Ka_val k]
        cases s
        · have h3 := (hcard_tau1 (rev0 k)).2.2; rw [rev0_rev0] at h3; exact h3.trans hrd1_3.symm
        · have h3 := (hcard_tau0 (rev0 k)).2.2; rw [rev0_rev0] at h3; exact h3.trans hrd1_3.symm
      · have hnotRed : ¬ W.isRedFace (faceOf rot (rot (W.rd1 k))) := by
          have hL1 : vtype rot (W.d1 k).fst = [3, 3, 5, 7] := (W.hstep k.1).1
          have hdp := (deg4_rot_props rot hrot (d := W.d1 k) (by rw [hL1]; rfl)).2.2.2.2.2
          have hd1_3 : faceSize rot (W.d1 k) = 3 := by
            rw [show W.d1 k = faceSuccessor rot (W.q k) from rfl, faceSize_faceSuccessor]
            rcases W.q_pinch k with hp | hp <;> exact hp.2.1
          have hrd1_3 : faceSize rot (rot (W.d1 k)) = 3 := (W.hstep k.1).2.1
          rw [hL1, hd1_3, hrd1_3] at hdp
          have hne3 : faceSize rot (rot (rot (W.d1 k))) ≠ 3 := by
            intro h3; rw [h3] at hdp
            have hc := hdp.count_eq 3; simp at hc
          rintro ⟨i, hi | hi⟩
          · apply hne3; change faceSize rot (rot (W.rd1 k)) = 3
            rw [faceSize_congr rot hi]; rcases W.q_pinch i with hp | hp <;> exact hp.2.1
          · apply hne3; change faceSize rot (rot (W.rd1 k)) = 3
            rw [faceSize_congr rot hi]; exact (W.hstep i.1).2.1
        simp only [φa, Equiv.coe_fn_mk]
        exact hcard_fDbl_nonred ⟨rot (W.rd1 k), hd⟩ s hnotRed
      · have hnotRed : ¬ W.isRedFace (faceOf rot (W.q k).symm) := by
          have h57 : faceSize rot (W.q k).symm = 5 ∨ faceSize rot (W.q k).symm = 7 := by
            rw [← faceSize_rot_eq_symm]; rcases W.q_pinch k with hp | hp
            · left; exact hp.2.2.1
            · right; exact hp.2.2.1
          rintro ⟨i, hi | hi⟩
          · have h3 : faceSize rot (W.q k).symm = 3 := by
              rw [faceSize_congr rot hi]; rcases W.q_pinch i with hp | hp <;> exact hp.2.1
            omega
          · have h3 : faceSize rot (W.q k).symm = 3 := by
              rw [faceSize_congr rot hi]; exact (W.hstep i.1).2.1
            omega
        simp only [φa, Equiv.coe_fn_mk]
        exact hcard_fDbl_nonred (qSymmKa k) s (by rw [hqSymmKa_val]; exact hnotRed)
    · have hu_ne_a : ∀ k, u.1.1 ≠ W.a k := fun k h => ha ⟨k, Subtype.ext (Subtype.ext (h.trans (haVert_val k).symm))⟩
      have hu_ne_b : ∀ k, u.1.1 ≠ W.b k := fun k h => by
        have hsrc_b : W.srcCut (W.d2 k) = Sum.inl u.1 := by
          unfold ChainWitness.srcCut; rw [dif_neg (by change ¬ W.isPinchV (W.b k); rw [← h]; exact u.1.2)]
          congr 1; exact Subtype.ext h.symm
        exact hca_ne_cb (u.2.symm.trans (hsrc_b ▸ (hB_comp k).2.2.2))
      have hka_of_u : ∀ d : G.Dart, d.fst = u.1.1 →
          ¬ W.isDel d ∧ W.Gcut.connectedComponentMk (W.srcCut d) =
            W.Gcut.connectedComponentMk (Sum.inr (⟨0, by have := W.hm_pos; omega⟩, false)) := by
        intro d hfst
        have hnd : ¬ W.isDel d := by
          rintro ⟨j, rfl | rfl⟩
          · exact hu_ne_a j hfst.symm
          · exact hu_ne_b j (hfst.symm.trans (faceSuccessor_fst rot hrot _).symm)
        have hsc : W.srcCut d = Sum.inl u.1 := by
          unfold ChainWitness.srcCut; rw [dif_neg (by rw [hfst]; exact u.1.2)]
          congr 1; exact Subtype.ext hfst
        exact ⟨hnd, by rw [hsc]; exact u.2⟩
      have hnotRed_of_u : ∀ d : G.Dart, d.fst = u.1.1 → ¬ W.isRedFace (faceOf rot d) := fun d hfst hred => by
        rcases W.redFace_dart_cases hred with hdel | ⟨k, rfl | rfl⟩ | ⟨k, rfl | rfl⟩
        · exact (hka_of_u d hfst).1 hdel
        · exact u.1.2 ⟨k, hfst⟩
        · exact hu_ne_a k (hfst.symm.trans (rot_fst rot hrot _))
        · exact u.1.2 ⟨W.succ k, (by rw [W.t'_eq_rot2_q_succ, rot_fst rot hrot, rot_fst rot hrot]; rfl : (W.t' k).fst = W.p (W.succ k)).symm.trans hfst⟩
        · exact hu_ne_b k hfst.symm
      have hof_u : ∀ z : DblDart W, srcDbl z = eV.symm v' →
          ∃ d : KaDart W, z = Sum.inl (d, s) ∧ d.1.fst = u.1.1 := by
        intro z hz; rw [hv] at hz
        rcases z with ⟨d, s'⟩ | ⟨k, b⟩
        · obtain ⟨_, hfst, hs'⟩ := hnp_of_src_inl hz
          exact ⟨d, by rw [hs'], hfst⟩
        · exfalso
          cases b
          · rw [hsrc_inr_false] at hz
            simp only [Sum.inl.injEq, Prod.mk.injEq] at hz; exact ha ⟨k, hz.1.symm⟩
          · rw [hsrc_inr_true] at hz
            simp only [Sum.inl.injEq, Prod.mk.injEq] at hz; exact ha ⟨rev0 k, hz.1.symm⟩
      let φu : {z : DblDart W // srcDbl z = eV.symm v'} ≃ {d : G.Dart // d.fst = u.1.1} :=
        { toFun := fun z =>
            ⟨(Classical.choose (hof_u z.1 z.2)).1, (Classical.choose_spec (hof_u z.1 z.2)).2⟩
          invFun := fun d => ⟨Sum.inl (⟨d.1, hka_of_u d.1 d.2⟩, s), by
            rw [hv]
            have hsc : W.srcCut d.1 = Sum.inl u.1 := by
              unfold ChainWitness.srcCut; rw [dif_neg (by rw [d.2]; exact u.1.2)]
              congr 1; exact Subtype.ext d.2
            exact hsrc_inl_nonpinch ⟨d.1, hka_of_u d.1 d.2⟩ s u hsc⟩
          left_inv := fun z => Subtype.ext (by
            have hspec := Classical.choose_spec (hof_u z.1 z.2)
            rw [hspec.1])
          right_inv := fun d => Subtype.ext (by
            have hsrc_d : srcDbl (Sum.inl (⟨d.1, hka_of_u d.1 d.2⟩, s)) = eV.symm v' := by
              rw [hv]
              have hsc : W.srcCut d.1 = Sum.inl u.1 := by
                unfold ChainWitness.srcCut; rw [dif_neg (by rw [d.2]; exact u.1.2)]
                congr 1; exact Subtype.ext d.2
              exact hsrc_inl_nonpinch ⟨d.1, hka_of_u d.1 d.2⟩ s u hsc
            have hspec := Classical.choose_spec (hof_u (Sum.inl (⟨d.1, hka_of_u d.1 d.2⟩, s)) hsrc_d)
            exact congrArg (fun x : KaDart W => x.1) (Prod.mk.inj (Sum.inl.inj hspec.1.symm)).1) }
      refine ⟨u.1.1, hlft u.1.1 φu ?_⟩
      intro z
      have hspec := Classical.choose_spec (hof_u z.1 z.2)
      simp only [φu, Equiv.coe_fn_mk]
      conv_lhs => rw [hspec.1]
      exact hcard_fDbl_nonred _ s (hnotRed_of_u _ hspec.2)

private lemma doubling_contradiction {rot : Equiv.Perm G.Dart}
    (hconn : G.Connected)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (heuler : n + Nat.card (Face rot) = Nat.card G.edgeSet + 2)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (h41 : ∀ d : G.Dart, faceSize rot d ≤ 41)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    (hadm : ∀ v : Fin n, vtype rot v ∈ admissible342) (hn : n = 209)
    (h2u : DischUnivProp)
    (W : ChainWitness rot)
    (hka_gt :
      let c_a := W.Gcut.connectedComponentMk (Sum.inr (⟨0, by have := W.hm_pos; omega⟩, false))
      let c_b := W.Gcut.connectedComponentMk (Sum.inr (⟨0, by have := W.hm_pos; omega⟩, true))
      Fintype.card {x : CutVert W // W.Gcut.connectedComponentMk x = c_b} <
        Fintype.card {x : CutVert W // W.Gcut.connectedComponentMk x = c_a}) :
    False := by
  have hm_pos := W.hm_pos
  let k0 : Fin (2 * W.m) := ⟨0, by omega⟩
  let c_a := W.Gcut.connectedComponentMk (Sum.inr (k0, false))
  let c_b := W.Gcut.connectedComponentMk (Sum.inr (k0, true))
  have hsplit := W.cut_graph_counts_and_split hconn hdeg3 hrot heuler
  obtain ⟨_, _, _, _, hB_comp, _, hca_ne_cb⟩ := hsplit
  have hka_eul := W.ka_kb_euler hconn hdeg3 hrot heuler
  obtain ⟨hV_sum, hEul_a, _⟩ := hka_eul
  -- `K_a` splits cleanly into `(KaNP W) ⊕ Fin (2 * W.m)`.
  have hV_ka : Fintype.card {x : CutVert W // W.Gcut.connectedComponentMk x = c_a} =
      Fintype.card (KaNP W) + 2 * W.m := by
    let eKa : {x : CutVert W // W.Gcut.connectedComponentMk x = c_a} ≃ (KaNP W) ⊕ Fin (2 * W.m) :=
      { toFun := fun x => match x with
          | ⟨Sum.inl v, hx⟩ => Sum.inl ⟨v, hx⟩
          | ⟨Sum.inr (k, false), _⟩ => Sum.inr k
          | ⟨Sum.inr (k, true), hx⟩ => absurd (hx.symm.trans (hB_comp k).2.2.1) hca_ne_cb
        invFun := fun s => match s with
          | Sum.inl u => ⟨Sum.inl u.1, u.2⟩
          | Sum.inr k => ⟨Sum.inr (k, false), (hB_comp k).1⟩
        left_inv := fun x => by
          rcases x with ⟨v | ⟨k, b⟩, hx⟩
          · rfl
          · cases b
            · rfl
            · exact absurd (hx.symm.trans (hB_comp k).2.2.1) hca_ne_cb
        right_inv := fun s => by cases s <;> rfl }
    rw [Fintype.card_congr eKa, Fintype.card_sum, Fintype.card_fin]
  -- Index reflections `rev0 k = (-k) mod 2m` and `rev1 k = (1 - k) mod 2m`.
  let rev0 : Fin (2 * W.m) → Fin (2 * W.m) := fun k => ⟨(2 * W.m - k.1) % (2 * W.m), Nat.mod_lt _ (by omega)⟩
  let rev1 : Fin (2 * W.m) → Fin (2 * W.m) := fun k => ⟨(2 * W.m + 1 - k.1) % (2 * W.m), Nat.mod_lt _ (by omega)⟩
  have rev0_rev0 : ∀ k, rev0 (rev0 k) = k := fun k => by
    apply Fin.ext; dsimp only [rev0]
    by_cases hk0 : k.1 = 0
    · simp [hk0]
    · have hlt : 2 * W.m - k.1 < 2 * W.m := by omega
      rw [Nat.mod_eq_of_lt hlt, show 2 * W.m - (2 * W.m - k.1) = k.1 by omega, Nat.mod_eq_of_lt k.2]
  have rev1_rev1 : ∀ k, rev1 (rev1 k) = k := fun k => by
    apply Fin.ext; dsimp only [rev1]
    by_cases hk0 : k.1 = 0
    · have h1 : (2 * W.m + 1 - 0) % (2 * W.m) = 1 := by
        rw [Nat.sub_zero, show 2 * W.m + 1 = 1 + 2 * W.m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hk0, h1, show 2 * W.m + 1 - 1 = 2 * W.m by omega, Nat.mod_self]
    · by_cases hk1 : k.1 = 1
      · have h1 : (2 * W.m + 1 - 1) % (2 * W.m) = 0 := by
          rw [show 2 * W.m + 1 - 1 = 2 * W.m by omega, Nat.mod_self]
        rw [hk1, h1, Nat.sub_zero, show 2 * W.m + 1 = 1 + 2 * W.m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hlt : 2 * W.m + 1 - k.1 < 2 * W.m := by omega
        rw [Nat.mod_eq_of_lt hlt, show 2 * W.m + 1 - (2 * W.m + 1 - k.1) = k.1 by omega, Nat.mod_eq_of_lt k.2]
  have succ_rev0 : ∀ k, W.succ (rev0 k) = rev1 k := fun k => by
    apply Fin.ext; dsimp only [ChainWitness.succ, rev0, rev1]
    by_cases hk0 : k.1 = 0
    · simp only [hk0, Nat.sub_zero, Nat.mod_self, zero_add]
      rw [show 2 * W.m + 1 = 1 + 2 * W.m by omega, Nat.add_mod_right]
    · have hlt : 2 * W.m - k.1 < 2 * W.m := by omega
      rw [Nat.mod_eq_of_lt hlt, show 2 * W.m - k.1 + 1 = 2 * W.m + 1 - k.1 by omega]
  have rev1_succ : ∀ k, rev1 (W.succ k) = rev0 k := fun k => by
    conv_lhs => rw [← rev0_rev0 k]
    rw [succ_rev0, rev1_rev1]
  have rev1_parity : ∀ k, (Even k.1 → Odd (rev1 k).1) ∧ (Odd k.1 → Even (rev1 k).1) := fun k => by
    dsimp only [rev1]
    by_cases hk0 : k.1 = 0
    · have h1 : (2 * W.m + 1 - 0) % (2 * W.m) = 1 := by
        rw [Nat.sub_zero, show 2 * W.m + 1 = 1 + 2 * W.m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hk0, h1]; exact ⟨fun _ => ⟨0, rfl⟩, fun ⟨t, ht⟩ => by omega⟩
    · by_cases hk1 : k.1 = 1
      · have h1 : (2 * W.m + 1 - 1) % (2 * W.m) = 0 := by
          rw [show 2 * W.m + 1 - 1 = 2 * W.m by omega, Nat.mod_self]
        rw [hk1, h1]; exact ⟨fun ⟨t, ht⟩ => by omega, fun _ => ⟨0, rfl⟩⟩
      · have hlt : 2 * W.m + 1 - k.1 < 2 * W.m := by omega
        rw [Nat.mod_eq_of_lt hlt]
        constructor
        · rintro ⟨t, ht⟩; exact ⟨W.m - t, by omega⟩
        · rintro ⟨t, ht⟩; exact ⟨W.m - t, by omega⟩
  -- Basic `(KaDart W)` closures & special darts.
  have hka_symm : ∀ {d : G.Dart}, (¬ W.isDel d ∧ W.Gcut.connectedComponentMk (W.srcCut d) = c_a) →
      (¬ W.isDel d.symm ∧ W.Gcut.connectedComponentMk (W.srcCut d.symm) = c_a) := by
    intro d ⟨hnd, hc⟩
    refine ⟨(W.isDel_symm d).not.mpr hnd, ?_⟩
    have hadj : W.Gcut.Adj (W.srcCut d) (W.srcCut d.symm) := ⟨d, hnd, rfl, rfl⟩
    exact (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm.trans hc
  have hka_rotCut : ∀ {d : G.Dart}, (¬ W.isDel d ∧ W.Gcut.connectedComponentMk (W.srcCut d) = c_a) →
      (¬ W.isDel (W.rotCutRaw d) ∧ W.Gcut.connectedComponentMk (W.srcCut (W.rotCutRaw d)) = c_a) := by
    intro d ⟨hnd, hc⟩
    exact ⟨W.not_isDel_rotCutRaw hdeg3 hrot hnd, by rw [W.rotCutRaw_srcCut hdeg3 hrot]; exact hc⟩
  have hka_rotCutInv : ∀ {d : G.Dart}, (¬ W.isDel d ∧ W.Gcut.connectedComponentMk (W.srcCut d) = c_a) →
      (¬ W.isDel (W.rotCutInvRaw d) ∧ W.Gcut.connectedComponentMk (W.srcCut (W.rotCutInvRaw d)) = c_a) := by
    intro d ⟨hnd, hc⟩
    have hnd' := W.not_isDel_rotCutInvRaw hdeg3 hrot hnd
    have hinv_eq : W.rotCutRaw (W.rotCutInvRaw d) = d :=
      congrArg Subtype.val ((W.rotCutSub hdeg3 hrot).apply_symm_apply ⟨d, hnd⟩)
    refine ⟨hnd', ?_⟩
    rw [← W.rotCutRaw_srcCut hdeg3 hrot (W.rotCutInvRaw d), hinv_eq]; exact hc
  let qKa : Fin (2 * W.m) → (KaDart W) := fun k =>
    ⟨W.q k, (W.not_isDel_Ba_Bb hdeg3 hrot k).1, by rw [W.srcCut_q hrot k]; exact (hB_comp k).1⟩
  let rotQKa : Fin (2 * W.m) → (KaDart W) := fun k =>
    ⟨rot (W.q k), by
      have h := W.not_isDel_rotCutRaw hdeg3 hrot (W.not_isDel_Ba_Bb hdeg3 hrot k).1
      rwa [(W.rotCutRaw_at_pinch hdeg3 hrot k).1] at h,
      by rw [W.srcCut_rot_q hdeg3 hrot k]; exact (hB_comp k).1⟩
  let qSymmKa : Fin (2 * W.m) → (KaDart W) := fun k =>
    ⟨(W.q k).symm, hka_symm (qKa k).2⟩
  let rd1Ka : Fin (2 * W.m) → (KaDart W) := fun k =>
    ⟨W.rd1 k, (W.not_isDel_Ba_Bb hdeg3 hrot k).2.1, by
      have h1 : W.srcCut (W.rd1 k) = W.srcCut (W.d1 k) := by
        have hnp : ¬ W.isPinchV (W.d1 k).fst := fun ⟨j, hj⟩ => W.hp_ne_a j k hj
        have hfst : (W.rd1 k).fst = (W.d1 k).fst := rot_fst rot hrot _
        unfold ChainWitness.srcCut; rw [dif_neg hnp, dif_neg (by rwa [hfst])]; congr 1; exact Subtype.ext hfst
      rw [h1]; exact (hB_comp k).2.1⟩
  let aVert : Fin (2 * W.m) → (KaNP W) := fun k =>
    ⟨⟨W.a k, fun ⟨j, hj⟩ => W.hp_ne_a j k hj⟩, by
      have hsrc : W.srcCut (W.d1 k) = Sum.inl ⟨W.a k, fun ⟨j, hj⟩ => W.hp_ne_a j k hj⟩ := by
        unfold ChainWitness.srcCut; exact dif_neg (fun ⟨j, hj⟩ => W.hp_ne_a j k hj)
      rw [← hsrc]; exact (hB_comp k).2.1⟩
  have haVert_inj : Function.Injective aVert := fun i j h =>
    W.ha_inj i j (congrArg (fun u : (KaNP W) => u.1.1) h)
  let glueV : Bool → (x : CutVert W) → W.Gcut.connectedComponentMk x = c_a → (DblVert W) := fun side x hx =>
    match x, hx with
    | Sum.inl v, hx => Sum.inl (⟨v, hx⟩, side)
    | Sum.inr (k, false), _ => Sum.inr (if side then rev1 k else k)
    | Sum.inr (k, true), hx => absurd (hx.symm.trans (hB_comp k).2.2.1) hca_ne_cb
  have hglueV_eq : ∀ (s : Bool) {x y : CutVert W} (hxy : x = y)
      (hx : W.Gcut.connectedComponentMk x = c_a) (hy : W.Gcut.connectedComponentMk y = c_a),
      glueV s x hx = glueV s y hy := by
    intro s x y hxy; subst hxy; intro _ _; rfl
  have hglueV_inj : ∀ (side : Bool) {x y : CutVert W} (hx : W.Gcut.connectedComponentMk x = c_a)
      (hy : W.Gcut.connectedComponentMk y = c_a), glueV side x hx = glueV side y hy → x = y := by
    intro side x y hx hy heq
    rcases x with vx | ⟨kx, bx⟩ <;> rcases y with vy | ⟨ky, by'⟩
    · simp only [glueV, Sum.inl.injEq, Prod.mk.injEq] at heq
      exact congrArg Sum.inl (congrArg Subtype.val heq.1)
    · cases by'
      · simp [glueV] at heq
      · exact absurd (hy.symm.trans (hB_comp ky).2.2.1) hca_ne_cb
    · cases bx
      · simp [glueV] at heq
      · exact absurd (hx.symm.trans (hB_comp kx).2.2.1) hca_ne_cb
    · cases bx <;> cases by'
      · simp only [glueV, Sum.inr.injEq] at heq
        cases side
        · simp only [Bool.false_eq_true, ↓reduceIte] at heq; rw [heq]
        · simp only [↓reduceIte] at heq
          have hk : kx = ky := by rw [← rev1_rev1 kx, ← rev1_rev1 ky, heq]
          rw [hk]
      · exact absurd (hy.symm.trans (hB_comp ky).2.2.1) hca_ne_cb
      · exact absurd (hx.symm.trans (hB_comp kx).2.2.1) hca_ne_cb
      · exact absurd (hx.symm.trans (hB_comp kx).2.2.1) hca_ne_cb
  let srcDbl : (DblDart W) → (DblVert W)
    | Sum.inl (d, side) => glueV side (W.srcCut d.1) d.2.2
    | Sum.inr (k, false) => Sum.inl (aVert k, false)
    | Sum.inr (k, true) => Sum.inl (aVert (rev0 k), true)
  let symmDbl : (DblDart W) → (DblDart W)
    | Sum.inl (d, side) => Sum.inl (⟨d.1.symm, hka_symm d.2⟩, side)
    | Sum.inr (k, side) => Sum.inr (k, !side)
  have symmDbl_symmDbl : ∀ z : (DblDart W), symmDbl (symmDbl z) = z := fun z => by
    rcases z with ⟨d, s⟩ | ⟨k, s⟩
    · simp [symmDbl]
    · simp [symmDbl, Bool.not_not]
  -- Every dart of `K_a` has at least one non-pinch endpoint (so `G_dbl` has NO parallel edges!).
  have hka_not_both_pinch : ∀ d : (KaDart W), ¬ (W.isPinchV d.1.fst ∧ W.isPinchV d.1.symm.fst) := by
    intro d ⟨⟨k, hk⟩, ⟨j, hj⟩⟩
    rcases W.dart_at_pinch_cases hrot hk.symm with h | h | h | h
    · have hf : d.1.symm.fst = W.a k := by rw [h]; exact (faceSuccessor_fst rot hrot _).symm
      exact W.hp_ne_a j k (hj.trans hf)
    · have hf : d.1.symm.fst = W.a (W.pred k) := by
        have h1 : d.1.symm = W.rd1 (W.pred k) := by
          have := W.rd1_symm_eq_rot_q_succ (W.pred k)
          rw [W.succ_pred] at this
          have h2 := congrArg SimpleGraph.Dart.symm (h.trans this.symm); simpa using h2
        rw [h1]; exact rot_fst rot hrot _
      exact W.hp_ne_a j (W.pred k) (hj.trans hf)
    · exact hca_ne_cb (d.2.2.symm.trans (by rw [h, W.srcCut_rot2_q hrot k]; exact (hB_comp k).2.2.1))
    · exact hca_ne_cb (d.2.2.symm.trans (by rw [h, W.srcCut_rot_symm_q hrot k]; exact (hB_comp k).2.2.1))
  -- No self-loops and no parallel edges on `(srcDbl, srcDbl ∘ symmDbl)`!
  have hdbl_ne : ∀ z : (DblDart W), srcDbl z ≠ srcDbl (symmDbl z) := by
    intro z heq
    rcases z with ⟨d, s⟩ | ⟨k, b⟩
    · have hsc := hglueV_inj s d.2.2 (hka_symm d.2).2 heq
      exact d.1.adj.ne ((W.projCut_srcCut d.1).symm.trans ((congrArg W.projCut hsc).trans (W.projCut_srcCut d.1.symm)))
    · cases b <;> simp [srcDbl, symmDbl] at heq
  have hdbl_inj : ∀ z₁ z₂ : (DblDart W), srcDbl z₁ = srcDbl z₂ → srcDbl (symmDbl z₁) = srcDbl (symmDbl z₂) → z₁ = z₂ := by
    intro z₁ z₂ h1 h2
    -- Helper: if `srcDbl (Sum.inl (d, s)) = Sum.inl (u, s')` then `s' = s`.
    have htag_inl : ∀ (d : (KaDart W)) (s : Bool),
        (∃ u, srcDbl (Sum.inl (d, s)) = Sum.inl (u, s)) ∨
        (∃ u, srcDbl (symmDbl (Sum.inl (d, s))) = Sum.inl (u, s)) := by
      intro d s
      by_cases hp : W.isPinchV d.1.fst
      · right
        have hnp : ¬ W.isPinchV d.1.symm.fst := fun h => hka_not_both_pinch d ⟨hp, h⟩
        have hsrc : W.srcCut d.1.symm = Sum.inl ⟨d.1.symm.fst, hnp⟩ := by
          unfold ChainWitness.srcCut; exact dif_neg hnp
        have hc : W.Gcut.connectedComponentMk (Sum.inl ⟨d.1.symm.fst, hnp⟩) = c_a := by
          rw [← hsrc]; exact (hka_symm d.2).2
        refine ⟨⟨⟨d.1.symm.fst, hnp⟩, hc⟩, ?_⟩
        exact hglueV_eq s hsrc (hka_symm d.2).2 hc
      · left
        have hsrc : W.srcCut d.1 = Sum.inl ⟨d.1.fst, hp⟩ := by
          unfold ChainWitness.srcCut; exact dif_neg hp
        have hc : W.Gcut.connectedComponentMk (Sum.inl ⟨d.1.fst, hp⟩) = c_a := by
          rw [← hsrc]; exact d.2.2
        refine ⟨⟨⟨d.1.fst, hp⟩, hc⟩, ?_⟩
        exact hglueV_eq s hsrc d.2.2 hc
    have htag_of_inl : ∀ (d : (KaDart W)) (s s' : Bool) (u : (KaNP W)),
        srcDbl (Sum.inl (d, s)) = Sum.inl (u, s') → s' = s := by
      intro d s s' u h
      change glueV s (W.srcCut d.1) d.2.2 = Sum.inl (u, s') at h
      generalize W.srcCut d.1 = x, d.2.2 = hx at h
      rcases x with v | ⟨k, b⟩
      · simp only [glueV, Sum.inl.injEq, Prod.mk.injEq] at h; exact h.2.symm
      · cases b
        · simp [glueV] at h
        · exact absurd (hx.symm.trans (hB_comp k).2.2.1) hca_ne_cb
    rcases z₁ with ⟨d₁, s₁⟩ | ⟨k₁, b₁⟩ <;> rcases z₂ with ⟨d₂, s₂⟩ | ⟨k₂, b₂⟩
    · have hs : s₁ = s₂ := by
        rcases htag_inl d₁ s₁ with ⟨u, hu⟩ | ⟨u, hu⟩
        · exact htag_of_inl d₂ s₂ s₁ u (h1.symm.trans hu)
        · exact htag_of_inl ⟨d₂.1.symm, hka_symm d₂.2⟩ s₂ s₁ u (h2.symm.trans hu)
      subst hs
      have hsc1 := hglueV_inj s₁ d₁.2.2 d₂.2.2 h1
      have hsc2 := hglueV_inj s₁ (hka_symm d₁.2).2 (hka_symm d₂.2).2 h2
      have hd_eq : d₁ = d₂ := Subtype.ext (SimpleGraph.Dart.ext _ _ (Prod.ext
        ((W.projCut_srcCut d₁.1).symm.trans ((congrArg W.projCut hsc1).trans (W.projCut_srcCut d₂.1)))
        ((W.projCut_srcCut d₁.1.symm).symm.trans ((congrArg W.projCut hsc2).trans (W.projCut_srcCut d₂.1.symm)))))
      rw [hd_eq]
    · exfalso
      cases b₂
      · have hs1 := htag_of_inl d₁ s₁ false (aVert k₂) h1
        have hs2 := htag_of_inl ⟨d₁.1.symm, hka_symm d₁.2⟩ s₁ true (aVert (rev0 k₂)) h2
        rw [← hs1] at hs2; cases hs2
      · have hs1 := htag_of_inl d₁ s₁ true (aVert (rev0 k₂)) h1
        have hs2 := htag_of_inl ⟨d₁.1.symm, hka_symm d₁.2⟩ s₁ false (aVert k₂) h2
        rw [← hs1] at hs2; cases hs2
    · exfalso
      cases b₁
      · have hs1 := htag_of_inl d₂ s₂ false (aVert k₁) h1.symm
        have hs2 := htag_of_inl ⟨d₂.1.symm, hka_symm d₂.2⟩ s₂ true (aVert (rev0 k₁)) h2.symm
        rw [← hs1] at hs2; cases hs2
      · have hs1 := htag_of_inl d₂ s₂ true (aVert (rev0 k₁)) h1.symm
        have hs2 := htag_of_inl ⟨d₂.1.symm, hka_symm d₂.2⟩ s₂ false (aVert k₁) h2.symm
        rw [← hs1] at hs2; cases hs2
    · cases b₁ <;> cases b₂
      · simp only [srcDbl, Sum.inl.injEq, Prod.mk.injEq] at h1
        rw [haVert_inj h1.1]
      · simp [srcDbl] at h1
      · simp [srcDbl] at h1
      · simp only [srcDbl, Sum.inl.injEq, Prod.mk.injEq] at h1
        have hk : rev0 k₁ = rev0 k₂ := haVert_inj h1.1
        rw [← rev0_rev0 k₁, ← rev0_rev0 k₂, hk]
  -- Build the doubled `SimpleGraph (DblVert W)` and its canonical dart bijection `Gdbl.Dart ≃ (DblDart W)`.
  let Gdbl : SimpleGraph (DblVert W) :=
    { Adj := fun x y => ∃ z : (DblDart W), srcDbl z = x ∧ srcDbl (symmDbl z) = y
      symm := ⟨fun _ _ ⟨z, h1, h2⟩ => ⟨symmDbl z, h2, by rw [symmDbl_symmDbl]; exact h1⟩⟩
      loopless := ⟨fun _ ⟨z, h1, h2⟩ => hdbl_ne z (h1.trans h2.symm)⟩ }
  let dblDartEquiv : Gdbl.Dart ≃ (DblDart W) :=
    { toFun := fun d => Classical.choose d.adj
      invFun := fun z => ⟨(srcDbl z, srcDbl (symmDbl z)), ⟨z, rfl, rfl⟩⟩
      left_inv := fun d => SimpleGraph.Dart.ext _ _ (Prod.ext
        (Classical.choose_spec d.adj).1 (Classical.choose_spec d.adj).2)
      right_inv := fun z =>
        have hs := Classical.choose_spec (show Gdbl.Adj (srcDbl z) (srcDbl (symmDbl z)) from ⟨z, rfl, rfl⟩)
        hdbl_inj _ z hs.1 hs.2 }
  have hdblDart_symm : ∀ z : (DblDart W), (dblDartEquiv.symm z).symm = dblDartEquiv.symm (symmDbl z) := fun z =>
    SimpleGraph.Dart.ext _ _ (Prod.ext rfl (by simp [dblDartEquiv, symmDbl_symmDbl]))
  -- Define `rotDbl : Equiv.Perm (DblDart W)`!
  let isRotQ : G.Dart → Prop := fun d => ∃ k : Fin (2 * W.m), d = rot (W.q k)
  let isQSymm : G.Dart → Prop := fun d => ∃ k : Fin (2 * W.m), d = (W.q k).symm
  let isQ : G.Dart → Prop := fun d => ∃ k : Fin (2 * W.m), d = W.q k
  let isRd1 : G.Dart → Prop := fun d => ∃ k : Fin (2 * W.m), d = W.rd1 k
  have hrotQ_inj : ∀ i j, rot (W.q i) = rot (W.q j) → i = j := fun i j h =>
    W.hp_inj i j (congrArg (fun d : G.Dart => d.fst) (rot.injective h))
  have hqSymm_inj : ∀ i j, (W.q i).symm = (W.q j).symm → i = j := fun i j h => by
    have hq : W.q i = W.q j := by have := congrArg SimpleGraph.Dart.symm h; simpa using this
    exact W.hp_inj i j (congrArg (fun d : G.Dart => d.fst) hq)
  have hq_inj : ∀ i j, W.q i = W.q j → i = j := fun i j h =>
    W.hp_inj i j (congrArg (fun d : G.Dart => d.fst) h)
  have hrd1_inj : ∀ i j, W.rd1 i = W.rd1 j → i = j := fun i j h =>
    W.ha_inj i j (by
      have h1 : (W.rd1 i).fst = W.a i := rot_fst rot hrot _
      have h2 : (W.rd1 j).fst = W.a j := rot_fst rot hrot _
      exact h1.symm.trans ((congrArg (fun d : G.Dart => d.fst) h).trans h2))
  have hrotCut_qSymm : ∀ k, W.rotCutRaw (W.q k).symm = W.rd1 k := fun k =>
    (W.fCutSub_Ba_Bb hdeg3 hrot k).1
  have hrotCutInv_rd1 : ∀ k, W.rotCutInvRaw (W.rd1 k) = (W.q k).symm := fun k => by
    have h1 := congrArg Subtype.val ((W.rotCutSub hdeg3 hrot).symm_apply_apply
      ⟨(W.q k).symm, (qSymmKa k).2.1⟩)
    change W.rotCutInvRaw (W.rotCutRaw (W.q k).symm) = (W.q k).symm at h1
    rwa [hrotCut_qSymm k] at h1
  let rotDblFun : (DblDart W) → (DblDart W)
    | Sum.inl (d, s) =>
        if h1 : isRotQ d.1 then Sum.inl (qKa (rev1 (Classical.choose h1)), !s)
        else if h2 : isQSymm d.1 then Sum.inr (if s then rev0 (Classical.choose h2) else Classical.choose h2, s)
        else Sum.inl (⟨W.rotCutRaw d.1, hka_rotCut d.2⟩, s)
    | Sum.inr (k, s) => Sum.inl (rd1Ka (if s then rev0 k else k), s)
  let rotDblInvFun : (DblDart W) → (DblDart W)
    | Sum.inl (d, s) =>
        if h1 : isQ d.1 then Sum.inl (rotQKa (rev1 (Classical.choose h1)), !s)
        else if h2 : isRd1 d.1 then Sum.inr (if s then rev0 (Classical.choose h2) else Classical.choose h2, s)
        else Sum.inl (⟨W.rotCutInvRaw d.1, hka_rotCutInv d.2⟩, s)
    | Sum.inr (k, s) => Sum.inl (qSymmKa (if s then rev0 k else k), s)
  have hrotDbl_rotQ : ∀ k s, rotDblFun (Sum.inl (rotQKa k, s)) = Sum.inl (qKa (rev1 k), !s) := fun k s => by
    dsimp only [rotDblFun]
    have h1 : isRotQ (rotQKa k).1 := ⟨k, rfl⟩
    rw [dif_pos h1]
    have hk : Classical.choose h1 = k := hrotQ_inj _ _ (Classical.choose_spec h1).symm
    rw [hk]
  have hrotDbl_qSymm : ∀ k s, rotDblFun (Sum.inl (qSymmKa k, s)) = Sum.inr (if s then rev0 k else k, s) := fun k s => by
    dsimp only [rotDblFun]
    have hnot1 : ¬ isRotQ (qSymmKa k).1 := by
      rintro ⟨j, hj⟩
      have hf1 : (W.q k).symm.fst = W.a k := (faceSuccessor_fst rot hrot _).symm
      have hf2 : (rot (W.q j)).fst = W.p j := rot_fst rot hrot _
      exact W.hp_ne_a j k (hf2.symm.trans ((congrArg (fun z : G.Dart => z.fst) hj.symm).trans hf1))
    have h2 : isQSymm (qSymmKa k).1 := ⟨k, rfl⟩
    rw [dif_neg hnot1, dif_pos h2]
    have hk : Classical.choose h2 = k := hqSymm_inj _ _ (Classical.choose_spec h2).symm
    rw [hk]
  have hrotDblInv_q : ∀ k s, rotDblInvFun (Sum.inl (qKa k, s)) = Sum.inl (rotQKa (rev1 k), !s) := fun k s => by
    dsimp only [rotDblInvFun]
    have h1 : isQ (qKa k).1 := ⟨k, rfl⟩
    rw [dif_pos h1]
    have hk : Classical.choose h1 = k := hq_inj _ _ (Classical.choose_spec h1).symm
    rw [hk]
  have hrotDblInv_rd1 : ∀ k s, rotDblInvFun (Sum.inl (rd1Ka k, s)) = Sum.inr (if s then rev0 k else k, s) := fun k s => by
    dsimp only [rotDblInvFun]
    have hnot1 : ¬ isQ (rd1Ka k).1 := by
      rintro ⟨j, hj⟩
      have hf1 : (W.rd1 k).fst = W.a k := rot_fst rot hrot _
      exact W.hp_ne_a j k ((congrArg (fun z : G.Dart => z.fst) hj.symm).trans hf1)
    have h2 : isRd1 (rd1Ka k).1 := ⟨k, rfl⟩
    rw [dif_neg hnot1, dif_pos h2]
    have hk : Classical.choose h2 = k := hrd1_inj _ _ (Classical.choose_spec h2).symm
    rw [hk]
  let rotDbl : Equiv.Perm (DblDart W) :=
    { toFun := rotDblFun
      invFun := rotDblInvFun
      left_inv := fun z => by
        rcases z with ⟨d, s⟩ | ⟨k, s⟩
        · by_cases h1 : isRotQ d.1
          · obtain ⟨k, hk⟩ := h1
            have hd : d = rotQKa k := Subtype.ext hk
            rw [hd, hrotDbl_rotQ, hrotDblInv_q, rev1_rev1, Bool.not_not]
          · by_cases h2 : isQSymm d.1
            · obtain ⟨k, hk⟩ := h2
              have hd : d = qSymmKa k := Subtype.ext hk
              rw [hd, hrotDbl_qSymm]
              cases s <;> simp [rotDblInvFun, rev0_rev0]
            · have hstep : rotDblFun (Sum.inl (d, s)) = Sum.inl (⟨W.rotCutRaw d.1, hka_rotCut d.2⟩, s) := by
                dsimp only [rotDblFun]; rw [dif_neg h1, dif_neg h2]
              rw [hstep]
              have hnotQ : ¬ isQ (W.rotCutRaw d.1) := by
                rintro ⟨k, hk⟩
                have hinv := congrArg Subtype.val ((W.rotCutSub hdeg3 hrot).symm_apply_apply ⟨d.1, d.2.1⟩)
                change W.rotCutInvRaw (W.rotCutRaw d.1) = d.1 at hinv
                rw [hk, (W.rotCutInvRaw_at_pinch hdeg3 hrot k).1] at hinv
                exact h1 ⟨k, hinv.symm⟩
              have hnotRd1 : ¬ isRd1 (W.rotCutRaw d.1) := by
                rintro ⟨k, hk⟩
                have hinv := congrArg Subtype.val ((W.rotCutSub hdeg3 hrot).symm_apply_apply ⟨d.1, d.2.1⟩)
                change W.rotCutInvRaw (W.rotCutRaw d.1) = d.1 at hinv
                rw [hk, hrotCutInv_rd1 k] at hinv
                exact h2 ⟨k, hinv.symm⟩
              dsimp only [rotDblInvFun]; rw [dif_neg hnotQ, dif_neg hnotRd1]
              have hinv : W.rotCutInvRaw (W.rotCutRaw d.1) = d.1 :=
                congrArg Subtype.val ((W.rotCutSub hdeg3 hrot).symm_apply_apply ⟨d.1, d.2.1⟩)
              exact congrArg (fun x => Sum.inl (x, s)) (Subtype.ext hinv)
        · dsimp only [rotDblFun]; rw [hrotDblInv_rd1]
          cases s <;> simp [rev0_rev0]
      right_inv := fun z => by
        rcases z with ⟨d, s⟩ | ⟨k, s⟩
        · by_cases h1 : isQ d.1
          · obtain ⟨k, hk⟩ := h1
            have hd : d = qKa k := Subtype.ext hk
            rw [hd, hrotDblInv_q, hrotDbl_rotQ, rev1_rev1, Bool.not_not]
          · by_cases h2 : isRd1 d.1
            · obtain ⟨k, hk⟩ := h2
              have hd : d = rd1Ka k := Subtype.ext hk
              rw [hd, hrotDblInv_rd1]
              cases s <;> simp [rotDblFun, rev0_rev0]
            · have hstep : rotDblInvFun (Sum.inl (d, s)) = Sum.inl (⟨W.rotCutInvRaw d.1, hka_rotCutInv d.2⟩, s) := by
                dsimp only [rotDblInvFun]; rw [dif_neg h1, dif_neg h2]
              rw [hstep]
              have hnotRotQ : ¬ isRotQ (W.rotCutInvRaw d.1) := by
                rintro ⟨k, hk⟩
                have hfwd := congrArg Subtype.val ((W.rotCutSub hdeg3 hrot).apply_symm_apply ⟨d.1, d.2.1⟩)
                change W.rotCutRaw (W.rotCutInvRaw d.1) = d.1 at hfwd
                rw [hk, (W.rotCutRaw_at_pinch hdeg3 hrot k).2.1] at hfwd
                exact h1 ⟨k, hfwd.symm⟩
              have hnotQSymm : ¬ isQSymm (W.rotCutInvRaw d.1) := by
                rintro ⟨k, hk⟩
                have hfwd := congrArg Subtype.val ((W.rotCutSub hdeg3 hrot).apply_symm_apply ⟨d.1, d.2.1⟩)
                change W.rotCutRaw (W.rotCutInvRaw d.1) = d.1 at hfwd
                rw [hk, hrotCut_qSymm k] at hfwd
                exact h2 ⟨k, hfwd.symm⟩
              dsimp only [rotDblFun]; rw [dif_neg hnotRotQ, dif_neg hnotQSymm]
              have hfwd : W.rotCutRaw (W.rotCutInvRaw d.1) = d.1 :=
                congrArg Subtype.val ((W.rotCutSub hdeg3 hrot).apply_symm_apply ⟨d.1, d.2.1⟩)
              exact congrArg (fun x => Sum.inl (x, s)) (Subtype.ext hfwd)
        · dsimp only [rotDblInvFun]; rw [hrotDbl_qSymm]
          cases s <;> simp [rev0_rev0] }
  -- Helper source formulas for `qKa`, `rotQKa`, `qSymmKa`, `rd1Ka`.
  have hsrc_qKa : ∀ k s, srcDbl (Sum.inl (qKa k, s)) = Sum.inr (if s then rev1 k else k) := fun k s =>
    hglueV_eq s (W.srcCut_q hrot k) (qKa k).2.2 (hB_comp k).1
  have hsrc_rotQKa : ∀ k s, srcDbl (Sum.inl (rotQKa k, s)) = Sum.inr (if s then rev1 k else k) := fun k s =>
    hglueV_eq s (W.srcCut_rot_q hdeg3 hrot k) (rotQKa k).2.2 (hB_comp k).1
  have hsrc_qSymmKa : ∀ k s, srcDbl (Sum.inl (qSymmKa k, s)) = Sum.inl (aVert k, s) := fun k s => by
    have hnp : ¬ W.isPinchV (W.a k) := fun ⟨j, hj⟩ => W.hp_ne_a j k hj
    have hf : (W.q k).symm.fst = W.a k := (faceSuccessor_fst rot hrot _).symm
    have hsc : W.srcCut (W.q k).symm = Sum.inl ⟨W.a k, hnp⟩ := by
      unfold ChainWitness.srcCut; rw [dif_neg (by rw [hf]; exact hnp)]; congr 1; exact Subtype.ext hf
    exact hglueV_eq s hsc (qSymmKa k).2.2 (aVert k).2
  have hsrc_rd1Ka : ∀ k s, srcDbl (Sum.inl (rd1Ka k, s)) = Sum.inl (aVert k, s) := fun k s => by
    have hnp : ¬ W.isPinchV (W.a k) := fun ⟨j, hj⟩ => W.hp_ne_a j k hj
    have hf : (W.rd1 k).fst = W.a k := rot_fst rot hrot _
    have hsc : W.srcCut (W.rd1 k) = Sum.inl ⟨W.a k, hnp⟩ := by
      unfold ChainWitness.srcCut; rw [dif_neg (by rw [hf]; exact hnp)]; congr 1; exact Subtype.ext hf
    exact hglueV_eq s hsc (rd1Ka k).2.2 (aVert k).2
  have hrotDbl_q : ∀ k s, rotDbl (Sum.inl (qKa k, s)) = Sum.inl (rotQKa k, s) := fun k s => by
    have hnot1 : ¬ isRotQ (qKa k).1 := fun ⟨j, hj⟩ => by
      have hk : k = j := W.hp_inj k j ((congrArg (fun d : G.Dart => d.fst) hj).trans (rot_fst rot hrot _))
      subst hk; exact rot_ne_self rot hdeg3 hrot (W.q k) hj.symm
    have hnot2 : ¬ isQSymm (qKa k).1 := fun ⟨j, hj⟩ =>
      W.hp_ne_a k j ((congrArg (fun d : G.Dart => d.fst) hj).trans (faceSuccessor_fst rot hrot _).symm)
    change rotDblFun (Sum.inl (qKa k, s)) = _
    dsimp only [rotDblFun]; rw [dif_neg hnot1, dif_neg hnot2]
    exact congrArg (fun x => Sum.inl (x, s)) (Subtype.ext (W.rotCutRaw_at_pinch hdeg3 hrot k).1)
  have hrotDbl_src : ∀ z : (DblDart W), srcDbl (rotDbl z) = srcDbl z := by
    intro z
    rcases z with ⟨d, s⟩ | ⟨k, s⟩
    · by_cases h1 : isRotQ d.1
      · obtain ⟨k, hk⟩ := h1
        have hd : d = rotQKa k := Subtype.ext hk
        rw [hd]; change srcDbl (rotDblFun (Sum.inl (rotQKa k, s))) = _
        rw [hrotDbl_rotQ, hsrc_qKa, hsrc_rotQKa]
        cases s <;> simp [rev1_rev1]
      · by_cases h2 : isQSymm d.1
        · obtain ⟨k, hk⟩ := h2
          have hd : d = qSymmKa k := Subtype.ext hk
          rw [hd]; change srcDbl (rotDblFun (Sum.inl (qSymmKa k, s))) = _
          rw [hrotDbl_qSymm, hsrc_qSymmKa]
          cases s <;> simp [srcDbl, rev0_rev0]
        · have hstep : rotDbl (Sum.inl (d, s)) = Sum.inl (⟨W.rotCutRaw d.1, hka_rotCut d.2⟩, s) := by
            change rotDblFun (Sum.inl (d, s)) = _; dsimp only [rotDblFun]; rw [dif_neg h1, dif_neg h2]
          rw [hstep]
          exact hglueV_eq s (W.rotCutRaw_srcCut hdeg3 hrot d.1) (hka_rotCut d.2).2 d.2.2
    · cases s <;> simp [rotDbl, rotDblFun, srcDbl, hsrc_rd1Ka]
  -- Exact dart classification at every vertex `v : (DblVert W)`!
  -- (1) Merged pinch vertex `Sum.inr k`: 4-cycle `(qKa k, false) → (rotQKa k, false) → (qKa (rev1 k), true) → (rotQKa (rev1 k), true)`.
  have hpinch_darts : ∀ (k : Fin (2 * W.m)) (z : (DblDart W)), srcDbl z = Sum.inr k →
      z = Sum.inl (qKa k, false) ∨ z = Sum.inl (rotQKa k, false) ∨
      z = Sum.inl (qKa (rev1 k), true) ∨ z = Sum.inl (rotQKa (rev1 k), true) := by
    intro k z hz
    rcases z with ⟨d, s⟩ | ⟨j, b⟩
    · change glueV s (W.srcCut d.1) d.2.2 = Sum.inr k at hz
      have hpinch : W.isPinchV d.1.fst := by
        by_contra hnp
        have hsc : W.srcCut d.1 = Sum.inl ⟨d.1.fst, hnp⟩ := by unfold ChainWitness.srcCut; exact dif_neg hnp
        have hc : W.Gcut.connectedComponentMk (Sum.inl ⟨d.1.fst, hnp⟩) = c_a := by rw [← hsc]; exact d.2.2
        have hge := (hglueV_eq s hsc d.2.2 hc).symm.trans hz
        cases hge
      obtain ⟨j, hj⟩ := hpinch
      rcases W.dart_at_pinch_cases hrot hj.symm with h | h | h | h
      · have hd : d = qKa j := Subtype.ext h
        rw [hd] at hz ⊢
        have hsq := hsrc_qKa j s
        change srcDbl (Sum.inl (qKa j, s)) = Sum.inr k at hz
        rw [hsq, Sum.inr.injEq] at hz
        cases s
        · simp only [Bool.false_eq_true, ↓reduceIte] at hz; subst hz; left; rfl
        · simp only [↓reduceIte] at hz; subst hz; right; right; left; rw [rev1_rev1]
      · have hd : d = rotQKa j := Subtype.ext h
        rw [hd] at hz ⊢
        have hsq := hsrc_rotQKa j s
        change srcDbl (Sum.inl (rotQKa j, s)) = Sum.inr k at hz
        rw [hsq, Sum.inr.injEq] at hz
        cases s
        · simp only [Bool.false_eq_true, ↓reduceIte] at hz; subst hz; right; left; rfl
        · simp only [↓reduceIte] at hz; subst hz; right; right; right; rw [rev1_rev1]
      · exact absurd (d.2.2.symm.trans (by rw [h, W.srcCut_rot2_q hrot j]; exact (hB_comp j).2.2.1)) hca_ne_cb
      · exact absurd (d.2.2.symm.trans (by rw [h, W.srcCut_rot_symm_q hrot j]; exact (hB_comp j).2.2.1)) hca_ne_cb
    · cases b <;> cases hz
  -- Helper: decode `srcDbl (Sum.inl (d, s')) = Sum.inl (u, s)` cleanly!
  have hnp_of_src_inl : ∀ {d : (KaDart W)} {s' s : Bool} {u : (KaNP W)},
      srcDbl (Sum.inl (d, s')) = Sum.inl (u, s) → ¬ W.isPinchV d.1.fst ∧ d.1.fst = u.1.1 ∧ s' = s := by
    intro d s' s u hz
    have hnp : ¬ W.isPinchV d.1.fst := by
      rintro ⟨j, hj⟩
      rcases W.dart_at_pinch_cases hrot hj.symm with h | h | h | h
      · have hd : d = qKa j := Subtype.ext h
        rw [hd, hsrc_qKa] at hz; cases hz
      · have hd : d = rotQKa j := Subtype.ext h
        rw [hd, hsrc_rotQKa] at hz; cases hz
      · exact hca_ne_cb (d.2.2.symm.trans (by rw [h, W.srcCut_rot2_q hrot j]; exact (hB_comp j).2.2.1))
      · exact hca_ne_cb (d.2.2.symm.trans (by rw [h, W.srcCut_rot_symm_q hrot j]; exact (hB_comp j).2.2.1))
    have hsc : W.srcCut d.1 = Sum.inl ⟨d.1.fst, hnp⟩ := by unfold ChainWitness.srcCut; exact dif_neg hnp
    have hc : W.Gcut.connectedComponentMk (Sum.inl ⟨d.1.fst, hnp⟩) = c_a := by rw [← hsc]; exact d.2.2
    have hz' : Sum.inl (⟨⟨d.1.fst, hnp⟩, hc⟩, s') = (Sum.inl (u, s) : (DblVert W)) :=
      (hglueV_eq s' hsc d.2.2 hc).symm.trans hz
    simp only [Sum.inl.injEq, Prod.mk.injEq] at hz'
    exact ⟨hnp, congrArg (fun x : (KaNP W) => x.1.1) hz'.1, hz'.2⟩
  -- (2) Side vertex `Sum.inl (aVert k, s)`: 4-cycle `inr (k', s) → (rd1Ka k, s) → (rotRd1Ka k, s) → (qSymmKa k, s)`.
  have ha_darts : ∀ (k : Fin (2 * W.m)) (s : Bool) (z : (DblDart W)), srcDbl z = Sum.inl (aVert k, s) →
      z = Sum.inr (if s then rev0 k else k, s) ∨
      z = Sum.inl (rd1Ka k, s) ∨
      (∃ hd : ¬ W.isDel (rot (W.rd1 k)) ∧ W.Gcut.connectedComponentMk (W.srcCut (rot (W.rd1 k))) = c_a,
        z = Sum.inl (⟨rot (W.rd1 k), hd⟩, s)) ∨
      z = Sum.inl (qSymmKa k, s) := by
    intro k s z hz
    rcases z with ⟨d, s'⟩ | ⟨j, b⟩
    · obtain ⟨_, hfst, hs'⟩ := hnp_of_src_inl hz
      subst hs'
      -- At `W.a k`, `deg = 4` so the 4 darts are `d1 k, rd1 k, rot (rd1 k), rot.symm (d1 k) = (q k).symm`!
      have hL1 : vtype rot (W.d1 k).fst = [3, 3, 5, 7] := (W.hstep k.1).1
      have hdp := deg4_rot_props rot hrot (d := W.d1 k) (by rw [hL1]; rfl)
      have hdeg4 : Nat.card (G.neighborSet (W.d1 k).fst) = 4 := by rw [← vtype_length, hL1]; rfl
      obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate rot (W.d1 k) d.1).mp ((hrot _ _).mpr hfst.symm)
      have hmod : rot^[t] (W.d1 k) = rot^[t % 4] (W.d1 k) := by
        have hcyc : rot^[4] (W.d1 k) = W.d1 k := by have h := rot_iterate_deg rot hrot (W.d1 k); rwa [hdeg4] at h
        have hdiv : t = 4 * (t / 4) + t % 4 := (Nat.div_add_mod t 4).symm
        conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply]
        congr 1
        have hm4 : ∀ q, rot^[4 * q] (W.d1 k) = W.d1 k := fun q => by
          induction q with | zero => rfl | succ q ihq => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ihq, hcyc]
        exact hm4 (t / 4)
      rw [hmod] at ht
      have ht4 : t % 4 < 4 := Nat.mod_lt t (by omega)
      interval_cases (t % 4)
      · exact absurd ⟨k, Or.inl ht.symm⟩ d.2.1
      · right; left; exact congrArg (fun x => Sum.inl (x, s')) (Subtype.ext ht.symm)
      · right; right; left
        have heq : d.1 = rot (W.rd1 k) := ht.symm
        exact ⟨heq ▸ d.2, congrArg (fun x => Sum.inl (x, s')) (Subtype.ext heq)⟩
      · right; right; right
        have heq : d.1 = (W.q k).symm := by
          rw [← ht, W.q_symm_eq_rot_symm_d1]; exact hdp.1
        exact congrArg (fun x => Sum.inl (x, s')) (Subtype.ext heq)
    · cases b <;> cases s
      · simp only [srcDbl, Sum.inl.injEq, Prod.mk.injEq] at hz
        left; rw [haVert_inj hz.1]; rfl
      · simp [srcDbl] at hz
      · simp [srcDbl] at hz
      · simp only [srcDbl, Sum.inl.injEq, Prod.mk.injEq] at hz
        have hj : rev0 j = k := haVert_inj hz.1
        left; rw [← rev0_rev0 j, hj]; rfl
  -- Verify `rotDbl` steps on the 4-cycle at `aVert k`!
  have hfst_rotRd1 : ∀ k : Fin (2 * W.m), (rot (W.rd1 k)).fst = W.a k := fun k =>
    (rot_fst rot hrot (W.rd1 k)).trans (rot_fst rot hrot (W.d1 k))
  have hrotDbl_rd1 : ∀ k s,
      rotDbl (Sum.inl (rd1Ka k, s)) = Sum.inl (⟨rot (W.rd1 k), by
        have hstep := hka_rotCut (rd1Ka k).2
        have hnp : ¬ W.isPinchV (W.rd1 k).fst := fun ⟨j, hj⟩ => W.hp_ne_a j k (hj.trans (rot_fst rot hrot _))
        have hnd : ¬ W.isDel (rot (W.rd1 k)) := by
          have hL1 : vtype rot (W.d1 k).fst = [3, 3, 5, 7] := (W.hstep k.1).1
          have hdp := deg4_rot_props rot hrot (d := W.d1 k) (by rw [hL1]; rfl)
          rintro ⟨j, h | h⟩
          · have hij : k = j := W.ha_inj k j ((hfst_rotRd1 k).symm.trans (congrArg (fun d : G.Dart => d.fst) h))
            subst hij; exact hdp.2.2.1 h
          · have hf2 : (W.d1 j).symm.fst = W.b j := (faceSuccessor_fst rot hrot _).symm
            exact W.ha_ne_b k j ((hfst_rotRd1 k).symm.trans ((congrArg (fun d : G.Dart => d.fst) h).trans hf2))
        have hraw : W.rotCutRaw (W.rd1 k) = rot (W.rd1 k) := by
          unfold ChainWitness.rotCutRaw; rw [dif_neg hnp, if_neg hnd]
        rwa [hraw] at hstep⟩, s) := fun k s => by
    have hnot1 : ¬ isRotQ (rd1Ka k).1 := fun ⟨j, hj⟩ =>
      W.hp_ne_a j k ((rot_fst rot hrot (W.q j)).symm.trans
        ((congrArg (fun d : G.Dart => d.fst) hj.symm).trans (rot_fst rot hrot _)))
    have hnot2 : ¬ isQSymm (rd1Ka k).1 := fun ⟨j, hj⟩ => by
      have hij : k = j := W.ha_inj k j ((rot_fst rot hrot _).symm.trans
        ((congrArg (fun d : G.Dart => d.fst) hj).trans (faceSuccessor_fst rot hrot _).symm))
      subst hij
      rw [W.q_symm_eq_rot_symm_d1] at hj
      exact rot_ne_rot_symm rot hdeg3 hrot (W.d1 k) hj
    have hnp : ¬ W.isPinchV (W.rd1 k).fst := fun ⟨j, hj⟩ => W.hp_ne_a j k (hj.trans (rot_fst rot hrot _))
    have hnd : ¬ W.isDel (rot (W.rd1 k)) := by
      have hL1 : vtype rot (W.d1 k).fst = [3, 3, 5, 7] := (W.hstep k.1).1
      have hdp := deg4_rot_props rot hrot (d := W.d1 k) (by rw [hL1]; rfl)
      rintro ⟨j, h | h⟩
      · have hij : k = j := W.ha_inj k j ((hfst_rotRd1 k).symm.trans (congrArg (fun d : G.Dart => d.fst) h))
        subst hij; exact hdp.2.2.1 h
      · have hf2 : (W.d1 j).symm.fst = W.b j := (faceSuccessor_fst rot hrot _).symm
        exact W.ha_ne_b k j ((hfst_rotRd1 k).symm.trans ((congrArg (fun d : G.Dart => d.fst) h).trans hf2))
    change rotDblFun (Sum.inl (rd1Ka k, s)) = _
    dsimp only [rotDblFun]; rw [dif_neg hnot1, dif_neg hnot2]
    have hraw : W.rotCutRaw (W.rd1 k) = rot (W.rd1 k) := by
      unfold ChainWitness.rotCutRaw; rw [dif_neg hnp, if_neg hnd]
    exact congrArg (fun x => Sum.inl (x, s)) (Subtype.ext hraw)
  have hrotDbl_rotRd1 : ∀ (k : Fin (2 * W.m)) (s : Bool)
      (hd : ¬ W.isDel (rot (W.rd1 k)) ∧ W.Gcut.connectedComponentMk (W.srcCut (rot (W.rd1 k))) = c_a),
      rotDbl (Sum.inl (⟨rot (W.rd1 k), hd⟩, s)) = Sum.inl (qSymmKa k, s) := fun k s hd => by
    have hL1 : vtype rot (W.d1 k).fst = [3, 3, 5, 7] := (W.hstep k.1).1
    have hdp := deg4_rot_props rot hrot (d := W.d1 k) (by rw [hL1]; rfl)
    have hrot3 : rot (rot (W.rd1 k)) = (W.q k).symm := by
      rw [W.q_symm_eq_rot_symm_d1]; exact hdp.1
    have hnot1 : ¬ isRotQ (rot (W.rd1 k)) := fun ⟨j, hj⟩ =>
      W.hp_ne_a j k ((rot_fst rot hrot (W.q j)).symm.trans
        ((congrArg (fun d : G.Dart => d.fst) hj.symm).trans (hfst_rotRd1 k)))
    have hnot2 : ¬ isQSymm (rot (W.rd1 k)) := fun ⟨j, hj⟩ => by
      have hij : k = j := W.ha_inj k j ((hfst_rotRd1 k).symm.trans
        ((congrArg (fun d : G.Dart => d.fst) hj).trans (faceSuccessor_fst rot hrot _).symm))
      subst hij
      rw [W.q_symm_eq_rot_symm_d1] at hj
      exact hdp.2.2.2.2.1 hj
    have hnp : ¬ W.isPinchV (rot (W.rd1 k)).fst := fun ⟨j, hj⟩ =>
      W.hp_ne_a j k (hj.trans (hfst_rotRd1 k))
    have hnd : ¬ W.isDel (rot (rot (W.rd1 k))) := by rw [hrot3]; exact (qSymmKa k).2.1
    change rotDblFun (Sum.inl (⟨rot (W.rd1 k), hd⟩, s)) = _
    dsimp only [rotDblFun]; rw [dif_neg hnot1, dif_neg hnot2]
    have hraw : W.rotCutRaw (rot (W.rd1 k)) = (W.q k).symm := by
      unfold ChainWitness.rotCutRaw; rw [dif_neg hnp, if_neg hnd]; exact hrot3
    exact congrArg (fun x => Sum.inl (x, s)) (Subtype.ext hraw)
  -- Prove `rotDbl.SameCycle z₁ z₂ ↔ srcDbl z₁ = srcDbl z₂`!
  have hrotDbl_cond : ∀ z₁ z₂ : (DblDart W), rotDbl.SameCycle z₁ z₂ ↔ srcDbl z₁ = srcDbl z₂ := by
    intro z₁ z₂; constructor
    · intro hsc
      obtain ⟨t, rfl⟩ := (sameCycle_iff_exists_nat_iterate rotDbl z₁ z₂).mp hsc
      clear hsc
      induction t with
      | zero => rfl
      | succ t ih => rw [Function.iterate_succ_apply', hrotDbl_src, ih]
    · intro hsrc
      cases hv : srcDbl z₁ with
      | inr k =>
        have hz1 := hpinch_darts k z₁ hv
        have hz2 := hpinch_darts k z₂ (hsrc.symm.trans hv)
        have hfrom0 : ∀ z, (z = Sum.inl (qKa k, false) ∨ z = Sum.inl (rotQKa k, false) ∨
            z = Sum.inl (qKa (rev1 k), true) ∨ z = Sum.inl (rotQKa (rev1 k), true)) →
            rotDbl.SameCycle (Sum.inl (qKa k, false)) z := by
          rintro z (rfl | rfl | rfl | rfl)
          · exact Equiv.Perm.SameCycle.refl _ _
          · exact (sameCycle_iff_exists_nat_iterate rotDbl _ _).mpr ⟨1, hrotDbl_q k false⟩
          · refine (sameCycle_iff_exists_nat_iterate rotDbl _ _).mpr ⟨2, ?_⟩
            rw [Function.iterate_succ_apply', Function.iterate_one, hrotDbl_q k false]
            exact hrotDbl_rotQ k false
          · refine (sameCycle_iff_exists_nat_iterate rotDbl _ _).mpr ⟨3, ?_⟩
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one,
              hrotDbl_q k false, show rotDbl (Sum.inl (rotQKa k, false)) = Sum.inl (qKa (rev1 k), true) from hrotDbl_rotQ k false,
              hrotDbl_q (rev1 k) true]
        exact (hfrom0 z₁ hz1).symm.trans (hfrom0 z₂ hz2)
      | inl us =>
        rcases us with ⟨u, s⟩
        by_cases ha : ∃ k : Fin (2 * W.m), u = aVert k
        · obtain ⟨k, rfl⟩ := ha
          have hz1 := ha_darts k s z₁ hv
          have hz2 := ha_darts k s z₂ (hsrc.symm.trans hv)
          let z0 : (DblDart W) := Sum.inr (if s then rev0 k else k, s)
          have hstep0 : rotDbl z0 = Sum.inl (rd1Ka k, s) := by
            cases s <;> simp [z0, rotDbl, rotDblFun, rev0_rev0]
          have hfrom0 : ∀ z, (z = z0 ∨ z = Sum.inl (rd1Ka k, s) ∨
              (∃ hd : ¬ W.isDel (rot (W.rd1 k)) ∧ W.Gcut.connectedComponentMk (W.srcCut (rot (W.rd1 k))) = c_a,
                z = Sum.inl (⟨rot (W.rd1 k), hd⟩, s)) ∨
              z = Sum.inl (qSymmKa k, s)) → rotDbl.SameCycle z0 z := by
            rintro z (rfl | rfl | ⟨hd, rfl⟩ | rfl)
            · exact Equiv.Perm.SameCycle.refl _ _
            · exact (sameCycle_iff_exists_nat_iterate rotDbl _ _).mpr ⟨1, hstep0⟩
            · refine (sameCycle_iff_exists_nat_iterate rotDbl _ _).mpr ⟨2, ?_⟩
              rw [Function.iterate_succ_apply', Function.iterate_one, hstep0, hrotDbl_rd1 k s]
            · refine (sameCycle_iff_exists_nat_iterate rotDbl _ _).mpr ⟨3, ?_⟩
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one,
                hstep0, hrotDbl_rd1 k s, hrotDbl_rotRd1 k s]
          exact (hfrom0 z₁ hz1).symm.trans (hfrom0 z₂ hz2)
        · -- Interior vertex `u` (`¬ isPinchV u`, `u ≠ a k`, `u ≠ b k`)!
          have hu_ne_a : ∀ k, u.1.1 ≠ W.a k := fun k h => ha ⟨k, Subtype.ext (Subtype.ext h)⟩
          have hu_ne_b : ∀ k, u.1.1 ≠ W.b k := fun k h => by
            have hsrc_b : W.srcCut (W.d2 k) = Sum.inl u.1 := by
              unfold ChainWitness.srcCut; rw [dif_neg (by change ¬ W.isPinchV (W.b k); rw [← h]; exact u.1.2)]
              congr 1; exact Subtype.ext h.symm
            exact hca_ne_cb (u.2.symm.trans (hsrc_b ▸ (hB_comp k).2.2.2))
          have hof_u : ∀ z : (DblDart W), srcDbl z = Sum.inl (u, s) →
              ∃ d : (KaDart W), z = Sum.inl (d, s) ∧ d.1.fst = u.1.1 := by
            intro z hz
            rcases z with ⟨d, s'⟩ | ⟨k, b⟩
            · obtain ⟨_, hfst, hs'⟩ := hnp_of_src_inl hz
              exact ⟨d, by rw [hs'], hfst⟩
            · exfalso
              cases b
              · simp only [srcDbl, Sum.inl.injEq, Prod.mk.injEq] at hz; exact ha ⟨k, hz.1.symm⟩
              · simp only [srcDbl, Sum.inl.injEq, Prod.mk.injEq] at hz; exact ha ⟨rev0 k, hz.1.symm⟩
          obtain ⟨d₁, rfl, hf1⟩ := hof_u z₁ hv
          obtain ⟨d₂, rfl, hf2⟩ := hof_u z₂ (hsrc.symm.trans hv)
          obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate rot d₁.1 d₂.1).mp ((hrot _ _).mpr (hf1.trans hf2.symm))
          have hiter_u : ∀ r : ℕ, ∃ hr : ¬ W.isDel (rot^[r] d₁.1) ∧ W.Gcut.connectedComponentMk (W.srcCut (rot^[r] d₁.1)) = c_a,
              rotDbl^[r] (Sum.inl (d₁, s)) = Sum.inl (⟨rot^[r] d₁.1, hr⟩, s) := by
            intro r; induction r with
            | zero => exact ⟨d₁.2, rfl⟩
            | succ r ih =>
              obtain ⟨hr, hreq⟩ := ih
              have hfr : (rot^[r] d₁.1).fst = u.1.1 := by rw [rot_iterate_fst rot hrot, hf1]
              have hfr1 : (rot (rot^[r] d₁.1)).fst = u.1.1 := by rw [rot_fst rot hrot, hfr]
              have hnotRotQ : ¬ isRotQ (rot^[r] d₁.1) := fun ⟨j, hj⟩ =>
                u.1.2 ⟨j, (rot_fst rot hrot (W.q j)).symm.trans ((congrArg (fun d : G.Dart => d.fst) hj.symm).trans hfr)⟩
              have hnotQSymm : ¬ isQSymm (rot^[r] d₁.1) := fun ⟨j, hj⟩ =>
                hu_ne_a j (hfr.symm.trans ((congrArg (fun d : G.Dart => d.fst) hj).trans (faceSuccessor_fst rot hrot _).symm))
              have hnd1 : ¬ W.isDel (rot (rot^[r] d₁.1)) := by
                rintro ⟨j, h | h⟩
                · exact hu_ne_a j (hfr1.symm.trans (congrArg (fun d : G.Dart => d.fst) h))
                · exact hu_ne_b j (hfr1.symm.trans ((congrArg (fun d : G.Dart => d.fst) h).trans (faceSuccessor_fst rot hrot _).symm))
              have hraw : W.rotCutRaw (rot^[r] d₁.1) = rot (rot^[r] d₁.1) := by
                unfold ChainWitness.rotCutRaw; rw [dif_neg (by rw [hfr]; exact u.1.2), if_neg hnd1]
              have hka1 : ¬ W.isDel (rot (rot^[r] d₁.1)) ∧ W.Gcut.connectedComponentMk (W.srcCut (rot (rot^[r] d₁.1))) = c_a := by
                have := hka_rotCut hr; rwa [hraw] at this
              refine ⟨by simpa [Function.iterate_succ_apply'] using hka1, ?_⟩
              rw [Function.iterate_succ_apply', hreq]
              change rotDblFun (Sum.inl (⟨rot^[r] d₁.1, hr⟩, s)) = _
              dsimp only [rotDblFun]; rw [dif_neg hnotRotQ, dif_neg hnotQSymm]
              exact congrArg (fun x => Sum.inl (x, s)) (Subtype.ext (hraw.trans (Function.iterate_succ_apply' rot r d₁.1).symm))
          obtain ⟨htka, hteq⟩ := hiter_u t
          refine (sameCycle_iff_exists_nat_iterate rotDbl _ _).mpr ⟨t, ?_⟩
          rw [hteq]; exact congrArg (fun x => Sum.inl (x, s)) (Subtype.ext ht)
  -- Face successor `fDbl := rotDbl ∘ symmDbl` on `(DblDart W)`!
  let symmEquiv : Equiv.Perm (DblDart W) := ⟨symmDbl, symmDbl, symmDbl_symmDbl, symmDbl_symmDbl⟩
  let fDbl : Equiv.Perm (DblDart W) := symmEquiv.trans rotDbl
  -- Exact action of `fDbl` on non-red `K_a` darts and on the `4m` new triangles `τ₀ k, τ₁ k`!
  have hfDbl_nonred : ∀ (d : (KaDart W)) (s : Bool), ¬ W.isRedFace (faceOf rot d.1) →
      ∃ hnext : ¬ W.isDel (faceSuccessor rot d.1) ∧ W.Gcut.connectedComponentMk (W.srcCut (faceSuccessor rot d.1)) = c_a,
        fDbl (Sum.inl (d, s)) = Sum.inl (⟨faceSuccessor rot d.1, hnext⟩, s) := by
    intro d s hnot
    have hnot1 : ¬ isRotQ d.1.symm := fun ⟨k, hk⟩ => by
      have hd : d.1 = W.rd1 (W.pred k) := by
        have h1 : d.1.symm = (W.rd1 (W.pred k)).symm := by rw [W.rd1_symm_eq_rot_q_succ, W.succ_pred]; exact hk
        have := congrArg SimpleGraph.Dart.symm h1; simpa using this
      exact hnot ⟨W.pred k, Or.inr (by rw [hd])⟩
    have hnot2 : ¬ isQSymm d.1.symm := fun ⟨k, hk⟩ => by
      have hd : d.1 = W.q k := by have := congrArg SimpleGraph.Dart.symm hk; simpa using this
      exact hnot ⟨k, Or.inl (by rw [hd])⟩
    have hraw : W.rotCutRaw d.1.symm = faceSuccessor rot d.1 :=
      W.fCutSub_eq_faceSuccessor_of_not_red hdeg3 hrot hnot
    have hka_next : ¬ W.isDel (faceSuccessor rot d.1) ∧ W.Gcut.connectedComponentMk (W.srcCut (faceSuccessor rot d.1)) = c_a := by
      have := hka_rotCut (hka_symm d.2); rwa [hraw] at this
    refine ⟨hka_next, ?_⟩
    change rotDblFun (Sum.inl (⟨d.1.symm, hka_symm d.2⟩, s)) = _
    dsimp only [rotDblFun]; rw [dif_neg hnot1, dif_neg hnot2]
    exact congrArg (fun x => Sum.inl (x, s)) (Subtype.ext hraw)
  have hfDbl_nonred_iter : ∀ (d : (KaDart W)) (s : Bool), ¬ W.isRedFace (faceOf rot d.1) →
      ∀ t : ℕ, ∃ ht : ¬ W.isDel ((faceSuccessor rot)^[t] d.1) ∧
          W.Gcut.connectedComponentMk (W.srcCut ((faceSuccessor rot)^[t] d.1)) = c_a,
        fDbl^[t] (Sum.inl (d, s)) = Sum.inl (⟨(faceSuccessor rot)^[t] d.1, ht⟩, s) := by
    intro d s hnot t; induction t with
    | zero => exact ⟨d.2, rfl⟩
    | succ t ih =>
      obtain ⟨ht, hteq⟩ := ih
      have hnot_t : ¬ W.isRedFace (faceOf rot ((faceSuccessor rot)^[t] d.1)) := by
        rw [faceOf_faceSuccessor_iterate]; exact hnot
      obtain ⟨hnext, hstep⟩ := hfDbl_nonred ⟨(faceSuccessor rot)^[t] d.1, ht⟩ s hnot_t
      refine ⟨by simpa [Function.iterate_succ_apply'] using hnext, ?_⟩
      rw [Function.iterate_succ_apply', hteq, hstep]
      exact congrArg (fun x => Sum.inl (x, s)) (Subtype.ext (Function.iterate_succ_apply' (faceSuccessor rot) t d.1).symm)
  -- Exact 3-cycles `τ₀ k` and `τ₁ k` for `fDbl`!
  have hfDbl_tau0 : ∀ k : Fin (2 * W.m),
      fDbl (Sum.inl (qKa k, false)) = Sum.inr (k, false) ∧
      fDbl (Sum.inr (k, false)) = Sum.inl (rd1Ka (rev0 k), true) ∧
      fDbl (Sum.inl (rd1Ka (rev0 k), true)) = Sum.inl (qKa k, false) := fun k => by
    refine ⟨?_, ?_, ?_⟩
    · change rotDblFun (Sum.inl (qSymmKa k, false)) = _; rw [hrotDbl_qSymm]; rfl
    · change rotDblFun (Sum.inr (k, true)) = _; simp [rotDblFun]
    · have hs : (⟨(W.rd1 (rev0 k)).symm, hka_symm (rd1Ka (rev0 k)).2⟩ : (KaDart W)) = rotQKa (rev1 k) :=
        Subtype.ext (show (W.rd1 (rev0 k)).symm = rot (W.q (rev1 k)) by rw [W.rd1_symm_eq_rot_q_succ, succ_rev0])
      change rotDblFun (Sum.inl (⟨(W.rd1 (rev0 k)).symm, hka_symm (rd1Ka (rev0 k)).2⟩, true)) = _
      rw [hs, hrotDbl_rotQ, rev1_rev1]; rfl
  have hfDbl_tau1 : ∀ k : Fin (2 * W.m),
      fDbl (Sum.inl (qKa k, true)) = Sum.inr (rev0 k, true) ∧
      fDbl (Sum.inr (rev0 k, true)) = Sum.inl (rd1Ka (rev0 k), false) ∧
      fDbl (Sum.inl (rd1Ka (rev0 k), false)) = Sum.inl (qKa k, true) := fun k => by
    refine ⟨?_, ?_, ?_⟩
    · change rotDblFun (Sum.inl (qSymmKa k, true)) = _; rw [hrotDbl_qSymm]; rfl
    · change rotDblFun (Sum.inr (rev0 k, false)) = _; simp [rotDblFun]
    · have hs : (⟨(W.rd1 (rev0 k)).symm, hka_symm (rd1Ka (rev0 k)).2⟩ : (KaDart W)) = rotQKa (rev1 k) :=
        Subtype.ext (show (W.rd1 (rev0 k)).symm = rot (W.q (rev1 k)) by rw [W.rd1_symm_eq_rot_q_succ, succ_rev0])
      change rotDblFun (Sum.inl (⟨(W.rd1 (rev0 k)).symm, hka_symm (rd1Ka (rev0 k)).2⟩, false)) = _
      rw [hs, hrotDbl_rotQ, rev1_rev1]; rfl
  -- Orbit sizes under `fDbl`:
  -- (A) Every non-red `(d, s)` has `fDbl`-orbit size EQUAL to `faceSize rot d.1`!
  have hcard_fDbl_nonred : ∀ (d : (KaDart W)) (s : Bool), ¬ W.isRedFace (faceOf rot d.1) →
      Nat.card {z : (DblDart W) // fDbl.SameCycle (Sum.inl (d, s)) z} = faceSize rot d.1 := by
    intro d s hnot
    unfold faceSize
    refine Nat.card_congr (Equiv.ofBijective
      (fun x : {z : (DblDart W) // fDbl.SameCycle (Sum.inl (d, s)) z} =>
        let t := Classical.choose ((sameCycle_iff_exists_nat_iterate fDbl _ _).mp x.2)
        ⟨(faceSuccessor rot)^[t] d.1, (sameCycle_iff_exists_nat_iterate (faceSuccessor rot) _ _).mpr ⟨t, rfl⟩⟩) ⟨?_, ?_⟩)
    · intro x y hxy
      have hx := Classical.choose_spec ((sameCycle_iff_exists_nat_iterate fDbl _ _).mp x.2)
      have hy := Classical.choose_spec ((sameCycle_iff_exists_nat_iterate fDbl _ _).mp y.2)
      obtain ⟨htx, hxeq⟩ := hfDbl_nonred_iter d s hnot _
      obtain ⟨hty, hyeq⟩ := hfDbl_nonred_iter d s hnot _
      have hval : (faceSuccessor rot)^[Classical.choose ((sameCycle_iff_exists_nat_iterate fDbl _ _).mp x.2)] d.1 =
          (faceSuccessor rot)^[Classical.choose ((sameCycle_iff_exists_nat_iterate fDbl _ _).mp y.2)] d.1 :=
        congrArg Subtype.val hxy
      apply Subtype.ext
      rw [← hx, ← hy, hxeq, hyeq]
      exact congrArg (fun x => Sum.inl (x, s)) (Subtype.ext hval)
    · rintro ⟨e, he⟩
      obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate (faceSuccessor rot) _ _).mp he
      obtain ⟨htka, hteq⟩ := hfDbl_nonred_iter d s hnot t
      let z : (DblDart W) := Sum.inl (⟨e, ht ▸ htka⟩, s)
      have hzsc : fDbl.SameCycle (Sum.inl (d, s)) z :=
        (sameCycle_iff_exists_nat_iterate fDbl _ _).mpr
          ⟨t, by rw [hteq]; exact congrArg (fun x => Sum.inl (x, s)) (Subtype.ext ht)⟩
      refine ⟨⟨z, hzsc⟩, Subtype.ext ?_⟩
      have hch := Classical.choose_spec ((sameCycle_iff_exists_nat_iterate fDbl _ _).mp hzsc)
      obtain ⟨hch_ka, hcheq⟩ := hfDbl_nonred_iter d s hnot (Classical.choose ((sameCycle_iff_exists_nat_iterate fDbl _ _).mp hzsc))
      rw [hcheq] at hch
      have hch' : Sum.inl (⟨(faceSuccessor rot)^[Classical.choose ((sameCycle_iff_exists_nat_iterate fDbl _ _).mp hzsc)] d.1, hch_ka⟩, s) =
          (Sum.inl (⟨e, ht ▸ htka⟩, s) : (DblDart W)) := hch
      exact congrArg (fun x : KaDart W => x.1) (Prod.mk.inj (Sum.inl.inj hch')).1
  -- (B) Every 3-cycle orbit `z₀ → z₁ → z₂ → z₀` with distinct `z₀, z₁, z₂` has `Nat.card = 3`!
  have hcard_3cycle : ∀ {z₀ z₁ z₂ : (DblDart W)}, fDbl z₀ = z₁ → fDbl z₁ = z₂ → fDbl z₂ = z₀ →
      z₀ ≠ z₁ → z₀ ≠ z₂ → z₁ ≠ z₂ →
      Nat.card {z : (DblDart W) // fDbl.SameCycle z₀ z} = 3 := by
    intro z₀ z₁ z₂ h01 h12 h20 hne01 hne02 hne12
    have hcyc : fDbl^[3] z₀ = z₀ := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one, h01, h12, h20]
    have hmod : ∀ t : ℕ, fDbl^[t] z₀ = fDbl^[t % 3] z₀ := fun t => by
      have hdiv : t = 3 * (t / 3) + t % 3 := (Nat.div_add_mod t 3).symm
      conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply]
      congr 1
      have hm3 : ∀ q, fDbl^[3 * q] z₀ = z₀ := fun q => by
        induction q with | zero => rfl | succ q ihq => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ihq, hcyc]
      exact hm3 (t / 3)
    let toS : Fin 3 → {z : (DblDart W) // fDbl.SameCycle z₀ z} := fun i =>
      ⟨fDbl^[i.1] z₀, (sameCycle_iff_exists_nat_iterate fDbl _ _).mpr ⟨i.1, rfl⟩⟩
    have hbij : Function.Bijective toS := by
      constructor
      · intro i j hij
        have hv : fDbl^[i.1] z₀ = fDbl^[j.1] z₀ := congrArg Subtype.val hij
        have hi := i.2; have hj := j.2
        interval_cases hi' : i.1 <;> interval_cases hj' : j.1 <;>
          simp only [Function.iterate_zero, id_eq,
            Function.iterate_succ_apply', h01, h12] at hv
        all_goals first | exact Fin.ext (by omega) | exact absurd hv hne01 | exact absurd hv hne02 |
          exact absurd hv hne12 | exact absurd hv.symm hne01 | exact absurd hv.symm hne02 | exact absurd hv.symm hne12
      · rintro ⟨z, hz⟩
        obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate fDbl _ _).mp hz
        refine ⟨⟨t % 3, Nat.mod_lt t (by omega)⟩, Subtype.ext ?_⟩
        change fDbl^[t % 3] z₀ = z
        rw [← hmod t, ht]
    rw [← Nat.card_congr (Equiv.ofBijective toS hbij), Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcard_tau0 : ∀ k : Fin (2 * W.m),
      Nat.card {z : (DblDart W) // fDbl.SameCycle (Sum.inl (qKa k, false)) z} = 3 ∧
      Nat.card {z : (DblDart W) // fDbl.SameCycle (Sum.inr (k, false)) z} = 3 ∧
      Nat.card {z : (DblDart W) // fDbl.SameCycle (Sum.inl (rd1Ka (rev0 k), true)) z} = 3 := fun k => by
    have ⟨h01, h12, h20⟩ := hfDbl_tau0 k
    have h0 := hcard_3cycle h01 h12 h20 (by simp) (by simp) (by simp)
    have hsc1 : fDbl.SameCycle (Sum.inl (qKa k, false)) (Sum.inr (k, false)) :=
      (sameCycle_iff_exists_nat_iterate fDbl _ _).mpr ⟨1, h01⟩
    have hsc2 : fDbl.SameCycle (Sum.inl (qKa k, false)) (Sum.inl (rd1Ka (rev0 k), true)) :=
      (sameCycle_iff_exists_nat_iterate fDbl _ _).mpr ⟨2, by rw [Function.iterate_succ_apply', Function.iterate_one, h01, h12]⟩
    have hcong : ∀ {a b : (DblDart W)}, fDbl.SameCycle a b →
        Nat.card {z : (DblDart W) // fDbl.SameCycle a z} = Nat.card {z : (DblDart W) // fDbl.SameCycle b z} := fun hab =>
      Nat.card_congr ⟨fun x => ⟨x.1, hab.symm.trans x.2⟩, fun x => ⟨x.1, hab.trans x.2⟩,
        fun _ => rfl, fun _ => rfl⟩
    exact ⟨h0, (hcong hsc1).symm.trans h0, (hcong hsc2).symm.trans h0⟩
  have hcard_tau1 : ∀ k : Fin (2 * W.m),
      Nat.card {z : (DblDart W) // fDbl.SameCycle (Sum.inl (qKa k, true)) z} = 3 ∧
      Nat.card {z : (DblDart W) // fDbl.SameCycle (Sum.inr (rev0 k, true)) z} = 3 ∧
      Nat.card {z : (DblDart W) // fDbl.SameCycle (Sum.inl (rd1Ka (rev0 k), false)) z} = 3 := fun k => by
    have ⟨h01, h12, h20⟩ := hfDbl_tau1 k
    have h0 := hcard_3cycle h01 h12 h20 (by simp) (by simp) (by simp)
    have hsc1 : fDbl.SameCycle (Sum.inl (qKa k, true)) (Sum.inr (rev0 k, true)) :=
      (sameCycle_iff_exists_nat_iterate fDbl _ _).mpr ⟨1, h01⟩
    have hsc2 : fDbl.SameCycle (Sum.inl (qKa k, true)) (Sum.inl (rd1Ka (rev0 k), false)) :=
      (sameCycle_iff_exists_nat_iterate fDbl _ _).mpr ⟨2, by rw [Function.iterate_succ_apply', Function.iterate_one, h01, h12]⟩
    have hcong : ∀ {a b : (DblDart W)}, fDbl.SameCycle a b →
        Nat.card {z : (DblDart W) // fDbl.SameCycle a z} = Nat.card {z : (DblDart W) // fDbl.SameCycle b z} := fun hab =>
      Nat.card_congr ⟨fun x => ⟨x.1, hab.symm.trans x.2⟩, fun x => ⟨x.1, hab.trans x.2⟩,
        fun _ => rfl, fun _ => rfl⟩
    exact ⟨h0, (hcong hsc1).symm.trans h0, (hcong hsc2).symm.trans h0⟩
  -- Count `Nat.card (Quot fDbl.SameCycle)` in terms of `Nat.card (GenFace rota)`!
  let Ga := compGraph W.Gcut c_a
  let rota := compRot (W.rotCut hdeg3 hrot) (W.rotCut_cond hdeg3 hrot) c_a
  have hF_dbl : Nat.card (Quot fDbl.SameCycle) + 2 = 2 * Nat.card (GenFace rota) + 4 * W.m := by
    -- Relate `Ga.Dart` to `(KaDart W)` and `genFaceSucc rota` to `fKaSub`!
    let eGaDart : Ga.Dart ≃ (KaDart W) :=
      { toFun := fun d =>
          let z := W.cutDartEquiv (compDartEmb d)
          ⟨z.1, z.2, by
            have hsrc : W.srcCut z.1 = (compDartEmb d).fst := by
              change (W.cutDartEquiv.symm (W.cutDartEquiv (compDartEmb d))).fst = _
              rw [Equiv.symm_apply_apply]
            rw [hsrc]; exact d.fst.2⟩
        invFun := fun d =>
          let e := W.cutDartEquiv.symm ⟨d.1, d.2.1⟩
          have h1 : W.Gcut.connectedComponentMk e.fst = c_a := d.2.2
          have h2 : W.Gcut.connectedComponentMk e.snd = c_a :=
            (SimpleGraph.ConnectedComponent.sound e.adj.reachable).symm.trans h1
          ⟨(⟨e.fst, h1⟩, ⟨e.snd, h2⟩), e.adj⟩
        left_inv := fun d => compDartEmb_injective (by
          change W.cutDartEquiv.symm (W.cutDartEquiv (compDartEmb d)) = compDartEmb d
          exact Equiv.symm_apply_apply _ _)
        right_inv := fun d => Subtype.ext (by
          change (W.cutDartEquiv (W.cutDartEquiv.symm ⟨d.1, d.2.1⟩)).1 = d.1
          exact congrArg Subtype.val (Equiv.apply_symm_apply W.cutDartEquiv ⟨d.1, d.2.1⟩)) }
    let fKa : Equiv.Perm (KaDart W) := (eGaDart.symm.trans (genFaceSucc rota)).trans eGaDart
    have hfKa_val : ∀ d : (KaDart W), (fKa d).1 = W.rotCutRaw d.1.symm := fun d => by
      have h1 : compDartEmb (genFaceSucc rota (eGaDart.symm d)) =
          genFaceSucc (W.rotCut hdeg3 hrot) (W.cutDartEquiv.symm ⟨d.1, d.2.1⟩) := rfl
      change (W.cutDartEquiv (compDartEmb (genFaceSucc rota (eGaDart.symm d)))).1 = _
      rw [h1]
      exact W.fCutSub_val hdeg3 hrot ⟨d.1, d.2.1⟩
    have hF_ka_eq : Nat.card (GenFace rota) = Nat.card (Quot fKa.SameCycle) := by
      have hiter : ∀ (d : Ga.Dart) (t : ℕ), fKa^[t] (eGaDart d) = eGaDart ((genFaceSucc rota)^[t] d) := fun d t => by
        induction t with
        | zero => rfl
        | succ t ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          change eGaDart (genFaceSucc rota (eGaDart.symm (fKa^[t] (eGaDart d)))) = _
          rw [ih, Equiv.symm_apply_apply]
      refine Nat.card_congr (Equiv.ofBijective
        (Quot.lift (fun d : Ga.Dart => Quot.mk fKa.SameCycle (eGaDart d)) (fun a b hab => Quot.sound (by
          obtain ⟨t, rfl⟩ := (sameCycle_iff_exists_nat_iterate _ a b).mp hab
          exact (sameCycle_iff_exists_nat_iterate fKa _ _).mpr ⟨t, hiter a t⟩))) ⟨?_, ?_⟩)
      · intro q₁ q₂ hq
        induction q₁ using Quot.ind with | _ a =>
        induction q₂ using Quot.ind with | _ b =>
          obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate fKa _ _).mp (quot_sameCycle_exact fKa hq)
          rw [hiter] at ht
          exact Quot.sound ((sameCycle_iff_exists_nat_iterate _ a b).mpr ⟨t, eGaDart.injective ht⟩)
      · intro q; induction q using Quot.ind with | _ d =>
          exact ⟨Quot.mk _ (eGaDart.symm d), by simp⟩
    -- Identify the single boundary face `FBa := Quot.mk fKa.SameCycle (qKa k0)`!
    let FBa : Quot fKa.SameCycle := Quot.mk fKa.SameCycle (qKa k0)
    have hka_red_iff_Ba : ∀ d : (KaDart W), W.isRedFace (faceOf rot d.1) ↔ W.isBaDart d.1 := fun d => by
      constructor
      · intro hred
        rcases W.redFace_dart_cases hred with hdel | hBa | hBb
        · exact absurd hdel d.2.1
        · exact hBa
        · exfalso
          rcases hBb with ⟨k, hk | hk⟩
          · exact hca_ne_cb (d.2.2.symm.trans (by
              rw [hk, W.t'_eq_rot2_q_succ, W.srcCut_rot2_q hrot]; exact (hB_comp (W.succ k)).2.2.1))
          · exact hca_ne_cb (d.2.2.symm.trans (by rw [hk]; exact (hB_comp k).2.2.2))
      · rintro ⟨k, hk | hk⟩
        · exact ⟨k, Or.inl (by rw [hk])⟩
        · exact ⟨k, Or.inr (by rw [hk])⟩
    have hfKa_nonred_iter : ∀ (d : (KaDart W)), ¬ W.isRedFace (faceOf rot d.1) →
        ∀ t : ℕ, (fKa^[t] d).1 = (faceSuccessor rot)^[t] d.1 := by
      intro d hnot t; induction t with
      | zero => rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hfKa_val, ih]
        apply W.fCutSub_eq_faceSuccessor_of_not_red hdeg3 hrot
        rw [faceOf_faceSuccessor_iterate]; exact hnot
    have hBa_fKa_eq : ∀ d : (KaDart W), Quot.mk fKa.SameCycle d = FBa ↔ W.isBaDart d.1 := by
      have hwalk : ∀ (t : ℕ) (ht : t < 2 * W.m), fKa.SameCycle (qKa k0) (qKa ⟨t, ht⟩) := by
        intro t; induction t with
        | zero => intro _; exact Equiv.Perm.SameCycle.refl _ _
        | succ t ih =>
          intro ht
          let kt : Fin (2 * W.m) := ⟨t, by omega⟩
          have h1 : fKa (qKa kt) = rd1Ka kt := Subtype.ext (by rw [hfKa_val]; exact (W.fCutSub_Ba_Bb hdeg3 hrot kt).1)
          have h2 : fKa (rd1Ka kt) = qKa (W.succ kt) := Subtype.ext (by rw [hfKa_val]; exact (W.fCutSub_Ba_Bb hdeg3 hrot kt).2.1)
          have hsucc : W.succ kt = ⟨t + 1, ht⟩ := Fin.ext (Nat.mod_eq_of_lt ht)
          exact (ih (by omega)).trans ((sameCycle_iff_exists_nat_iterate fKa _ _).mpr
            ⟨2, by rw [Function.iterate_succ_apply', Function.iterate_one, h1, h2, hsucc]⟩)
      have hBa_sc : ∀ d : (KaDart W), W.isBaDart d.1 → fKa.SameCycle (qKa k0) d := by
        rintro d ⟨k, hk | hk⟩
        · have hd : d = qKa k := Subtype.ext hk; rw [hd]; exact hwalk k.1 k.2
        · have hd : d = rd1Ka k := Subtype.ext hk
          have h1 : fKa (qKa k) = rd1Ka k := Subtype.ext (by rw [hfKa_val]; exact (W.fCutSub_Ba_Bb hdeg3 hrot k).1)
          rw [hd]; exact (hwalk k.1 k.2).trans ((sameCycle_iff_exists_nat_iterate fKa _ _).mpr ⟨1, h1⟩)
      intro d; constructor
      · intro hq
        by_contra hnotBa
        have hnotRed : ¬ W.isRedFace (faceOf rot d.1) := (hka_red_iff_Ba d).not.mpr hnotBa
        obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate fKa d (qKa k0)).mp (quot_sameCycle_exact fKa hq)
        have hval := congrArg Subtype.val ht
        rw [hfKa_nonred_iter d hnotRed t] at hval
        change (faceSuccessor rot)^[t] d.1 = W.q k0 at hval
        exact hnotRed ⟨k0, Or.inl (by rw [← hval, faceOf_faceSuccessor_iterate])⟩
      · intro hBa; exact Quot.sound (hBa_sc d hBa).symm
    -- Explicit bijection `({F : Quot fKa.SameCycle // F ≠ FBa} × Bool) ⊕ (Fin (2 * W.m) × Bool) ≃ Quot fDbl.SameCycle`!
    let toFDbl : ({F : Quot fKa.SameCycle // F ≠ FBa} × Bool) ⊕ (Fin (2 * W.m) × Bool) → Quot fDbl.SameCycle
      | Sum.inl (F, s) => Quot.mk fDbl.SameCycle (Sum.inl (Classical.choose (Quot.exists_rep F.1), s))
      | Sum.inr (k, s) => Quot.mk fDbl.SameCycle (Sum.inl (qKa k, s))
    have htau_inv : ∀ (k : Fin (2 * W.m)) (s : Bool) (t : ℕ),
        fDbl^[t] (Sum.inl (qKa k, s)) = Sum.inl (qKa k, s) ∨
        fDbl^[t] (Sum.inl (qKa k, s)) = Sum.inr (if s then rev0 k else k, s) ∨
        fDbl^[t] (Sum.inl (qKa k, s)) = Sum.inl (rd1Ka (rev0 k), !s) := by
      intro k s t; induction t with
      | zero => left; rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        cases s
        · have ⟨h01, h12, h20⟩ := hfDbl_tau0 k
          rcases ih with h | h | h <;> rw [h]
          · right; left; exact h01
          · right; right; exact h12
          · left; exact h20
        · have ⟨h01, h12, h20⟩ := hfDbl_tau1 k
          rcases ih with h | h | h <;> rw [h]
          · right; left; exact h01
          · right; right; exact h12
          · left; exact h20
    have hbij_F : Function.Bijective toFDbl := by
      constructor
      · intro x y hxy
        cases x with
        | inr ks1 =>
          rcases ks1 with ⟨k1, s1⟩
          cases y with
          | inr ks2 =>
            rcases ks2 with ⟨k2, s2⟩
            obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate fDbl _ _).mp (quot_sameCycle_exact fDbl hxy)
            rcases htau_inv k1 s1 t with h | h | h <;> rw [h] at ht
            · simp only [Sum.inl.injEq, Prod.mk.injEq] at ht
              rw [hq_inj k1 k2 (congrArg Subtype.val ht.1), ht.2]
            · cases ht
            · exfalso
              have h1 : W.rd1 (rev0 k1) = W.q k2 := congrArg Subtype.val (Prod.mk.inj (Sum.inl.inj ht)).1
              exact W.hp_ne_a k2 (rev0 k1) ((congrArg (fun d : G.Dart => d.fst) h1.symm).trans (rot_fst rot hrot _))
          | inl Fs2 =>
            rcases Fs2 with ⟨F2, s2⟩
            exfalso
            let d2 := Classical.choose (Quot.exists_rep F2.1)
            have hrep2 : Quot.mk fKa.SameCycle d2 = F2.1 := Classical.choose_spec (Quot.exists_rep F2.1)
            have hnotBa2 : ¬ W.isBaDart d2.1 := fun h => F2.2 (hrep2.symm.trans ((hBa_fKa_eq d2).mpr h))
            obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate fDbl _ _).mp (quot_sameCycle_exact fDbl hxy)
            rcases htau_inv k1 s1 t with h | h | h <;> rw [h] at ht
            · have h1 : W.q k1 = d2.1 := congrArg Subtype.val (Prod.mk.inj (Sum.inl.inj ht)).1
              exact hnotBa2 ⟨k1, Or.inl h1.symm⟩
            · cases ht
            · have h1 : W.rd1 (rev0 k1) = d2.1 := congrArg Subtype.val (Prod.mk.inj (Sum.inl.inj ht)).1
              exact hnotBa2 ⟨rev0 k1, Or.inr h1.symm⟩
        | inl Fs1 =>
          rcases Fs1 with ⟨F1, s1⟩
          cases y with
          | inr ks2 =>
            rcases ks2 with ⟨k2, s2⟩
            exfalso
            let d1 := Classical.choose (Quot.exists_rep F1.1)
            have hrep1 : Quot.mk fKa.SameCycle d1 = F1.1 := Classical.choose_spec (Quot.exists_rep F1.1)
            have hnotBa1 : ¬ W.isBaDart d1.1 := fun h => F1.2 (hrep1.symm.trans ((hBa_fKa_eq d1).mpr h))
            obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate fDbl _ _).mp (quot_sameCycle_exact fDbl hxy).symm
            rcases htau_inv k2 s2 t with h | h | h <;> rw [h] at ht
            · have h1 : W.q k2 = d1.1 := congrArg Subtype.val (Prod.mk.inj (Sum.inl.inj ht)).1
              exact hnotBa1 ⟨k2, Or.inl h1.symm⟩
            · cases ht
            · have h1 : W.rd1 (rev0 k2) = d1.1 := congrArg Subtype.val (Prod.mk.inj (Sum.inl.inj ht)).1
              exact hnotBa1 ⟨rev0 k2, Or.inr h1.symm⟩
          | inl Fs2 =>
            rcases Fs2 with ⟨F2, s2⟩
            let d1 := Classical.choose (Quot.exists_rep F1.1)
            let d2 := Classical.choose (Quot.exists_rep F2.1)
            have hrep1 : Quot.mk fKa.SameCycle d1 = F1.1 := Classical.choose_spec (Quot.exists_rep F1.1)
            have hrep2 : Quot.mk fKa.SameCycle d2 = F2.1 := Classical.choose_spec (Quot.exists_rep F2.1)
            have hnotRed1 : ¬ W.isRedFace (faceOf rot d1.1) :=
              (hka_red_iff_Ba d1).not.mpr (fun h => F1.2 (hrep1.symm.trans ((hBa_fKa_eq d1).mpr h)))
            obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate fDbl _ _).mp (quot_sameCycle_exact fDbl hxy)
            obtain ⟨_, hteq⟩ := hfDbl_nonred_iter d1 s1 hnotRed1 t
            rw [hteq] at ht
            have hp := Prod.mk.inj (Sum.inl.inj ht)
            have hs : s1 = s2 := hp.2
            have hd_eq : (faceSuccessor rot)^[t] d1.1 = d2.1 := congrArg Subtype.val hp.1
            have hfka_eq : fKa^[t] d1 = d2 := Subtype.ext ((hfKa_nonred_iter d1 hnotRed1 t).trans hd_eq)
            have hF_eq : F1 = F2 := Subtype.ext (hrep1.symm.trans ((Quot.sound
              ((sameCycle_iff_exists_nat_iterate fKa d1 d2).mpr ⟨t, hfka_eq⟩)).trans hrep2))
            rw [hF_eq, hs]
      · intro q; induction q using Quot.ind with | _ z =>
        rcases z with ⟨d, s⟩ | ⟨k, s⟩
        · by_cases hBa : W.isBaDart d.1
          · rcases hBa with ⟨k, hk | hk⟩
            · exact ⟨Sum.inr (k, s), by rw [show d = qKa k from Subtype.ext hk]⟩
            · refine ⟨Sum.inr (rev0 k, !s), Quot.sound ?_⟩
              have hd : d = rd1Ka (rev0 (rev0 k)) := Subtype.ext (by rw [rev0_rev0]; exact hk)
              rw [hd]
              cases s
              · have ⟨h01, h12, _⟩ := hfDbl_tau1 (rev0 k)
                exact (sameCycle_iff_exists_nat_iterate fDbl _ _).mpr ⟨2, by
                  simp only [Bool.not_false]
                  rw [Function.iterate_succ_apply', Function.iterate_one, h01, h12]⟩
              · have ⟨h01, h12, _⟩ := hfDbl_tau0 (rev0 k)
                exact (sameCycle_iff_exists_nat_iterate fDbl _ _).mpr ⟨2, by
                  simp only [Bool.not_true]
                  rw [Function.iterate_succ_apply', Function.iterate_one, h01, h12]⟩
          · have hne : Quot.mk fKa.SameCycle d ≠ FBa := fun h => hBa ((hBa_fKa_eq d).mp h)
            refine ⟨Sum.inl (⟨Quot.mk fKa.SameCycle d, hne⟩, s), ?_⟩
            let d' := Classical.choose (Quot.exists_rep (Quot.mk fKa.SameCycle d))
            have hrep : Quot.mk fKa.SameCycle d' = Quot.mk fKa.SameCycle d :=
              Classical.choose_spec (Quot.exists_rep _)
            have hnotRed' : ¬ W.isRedFace (faceOf rot d'.1) :=
              (hka_red_iff_Ba d').not.mpr (fun h => hne (hrep.symm.trans ((hBa_fKa_eq d').mpr h)))
            obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate fKa d' d).mp (quot_sameCycle_exact fKa hrep)
            obtain ⟨_, hteq⟩ := hfDbl_nonred_iter d' s hnotRed' t
            have hval : (faceSuccessor rot)^[t] d'.1 = d.1 :=
              (hfKa_nonred_iter d' hnotRed' t).symm.trans (congrArg Subtype.val ht)
            refine Quot.sound ((sameCycle_iff_exists_nat_iterate fDbl _ _).mpr ⟨t, ?_⟩)
            rw [hteq]; exact congrArg (fun x => Sum.inl (x, s)) (Subtype.ext hval)
        · cases s
          · refine ⟨Sum.inr (k, false), Quot.sound ?_⟩
            exact (sameCycle_iff_exists_nat_iterate fDbl _ _).mpr ⟨1, (hfDbl_tau0 k).1⟩
          · refine ⟨Sum.inr (rev0 k, true), Quot.sound ?_⟩
            refine (sameCycle_iff_exists_nat_iterate fDbl _ _).mpr ⟨1, ?_⟩
            have h := (hfDbl_tau1 (rev0 k)).1; rwa [rev0_rev0] at h
    have hcard_bij := Nat.card_congr (Equiv.ofBijective toFDbl hbij_F)
    have : Finite (Quot fKa.SameCycle) := Finite.of_surjective (Quot.mk _) Quot.mk_surjective
    have : Finite (Quot fDbl.SameCycle) := Finite.of_surjective (Quot.mk _) Quot.mk_surjective
    let _ : Fintype (Quot fKa.SameCycle) := Fintype.ofFinite _
    let _ : Fintype (Quot fDbl.SameCycle) := Fintype.ofFinite _
    have hsub1 : Fintype.card {F : Quot fKa.SameCycle // F ≠ FBa} + 1 = Fintype.card (Quot fKa.SameCycle) := by
      have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Quot fKa.SameCycle))) (p := fun F => F = FBa)
      have hsing : Finset.univ.filter (fun F : Quot fKa.SameCycle => F = FBa) = {FBa} := by
        refine Finset.ext fun F => ?_; simp
      rw [Finset.card_univ, hsing, Finset.card_singleton] at hcomp
      have hfeq : (Finset.univ.filter (fun F : Quot fKa.SameCycle => F ≠ FBa)).card =
          (Finset.univ.filter (fun F : Quot fKa.SameCycle => ¬ F = FBa)).card := by
        congr 1
      rw [Fintype.card_subtype, hfeq]; omega
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hcard_bij
    rw [hF_ka_eq, Nat.card_eq_fintype_card (α := Quot fKa.SameCycle),
      Nat.card_eq_fintype_card (α := Quot fDbl.SameCycle)]
    omega
  -- Transport `(Gdbl, rotDbl)` onto `Fin (Fintype.card (DblVert W))`!
  let n' : ℕ := Fintype.card (DblVert W)
  let eV : (DblVert W) ≃ Fin n' := Fintype.equivFin (DblVert W)
  let G' : SimpleGraph (Fin n') :=
    { Adj := fun u v => Gdbl.Adj (eV.symm u) (eV.symm v)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  let eGD : G'.Dart ≃ Gdbl.Dart :=
    { toFun := fun d => ⟨(eV.symm d.fst, eV.symm d.snd), d.adj⟩
      invFun := fun d => ⟨(eV d.fst, eV d.snd), by
        change Gdbl.Adj (eV.symm (eV d.fst)) (eV.symm (eV d.snd))
        rw [eV.symm_apply_apply, eV.symm_apply_apply]; exact d.adj⟩
      left_inv := fun d => SimpleGraph.Dart.ext _ _ (Prod.ext (eV.apply_symm_apply _) (eV.apply_symm_apply _))
      right_inv := fun d => SimpleGraph.Dart.ext _ _ (Prod.ext (eV.symm_apply_apply _) (eV.symm_apply_apply _)) }
  let eD : G'.Dart ≃ (DblDart W) := eGD.trans dblDartEquiv
  let rot' : Equiv.Perm G'.Dart := (eD.trans rotDbl).trans eD.symm
  have heD_fst : ∀ d : G'.Dart, srcDbl (eD d) = eV.symm d.fst := fun d => by
    change srcDbl (Classical.choose (eGD d).adj) = eV.symm d.fst
    exact (Classical.choose_spec (eGD d).adj).1
  have heD_symm : ∀ d : G'.Dart, eD d.symm = symmDbl (eD d) := fun d => by
    have h1 : eD d.symm = dblDartEquiv (eGD d).symm := rfl
    rw [h1]
    have h2 : eGD d = dblDartEquiv.symm (eD d) := (Equiv.symm_apply_apply dblDartEquiv (eGD d)).symm
    conv_lhs => rw [h2, hdblDart_symm]
    exact Equiv.apply_symm_apply dblDartEquiv _
  have heD_rot : ∀ d : G'.Dart, eD (rot' d) = rotDbl (eD d) := fun d => by
    change eD (eD.symm (rotDbl (eD d))) = _; exact Equiv.apply_symm_apply eD _
  have heD_fsucc : ∀ d : G'.Dart, eD (faceSuccessor rot' d) = fDbl (eD d) := fun d => by
    change eD (rot' d.symm) = rotDbl (symmDbl (eD d))
    rw [heD_rot, heD_symm]
  have heD_fsucc_iter : ∀ (d : G'.Dart) (t : ℕ), eD ((faceSuccessor rot')^[t] d) = fDbl^[t] (eD d) := fun d t => by
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heD_fsucc, ih]
  -- 1. `hrot'` on `(G', rot')`!
  have hrot' : ∀ d e : G'.Dart, rot'.SameCycle d e ↔ d.fst = e.fst := by
    have hiter : ∀ (d : G'.Dart) (t : ℕ), eD (rot'^[t] d) = rotDbl^[t] (eD d) := fun d t => by
      induction t with
      | zero => rfl
      | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heD_rot, ih]
    intro d e; constructor
    · intro hsc
      obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate rot' d e).mp hsc
      have hscD : rotDbl.SameCycle (eD d) (eD e) :=
        (sameCycle_iff_exists_nat_iterate rotDbl _ _).mpr ⟨t, by rw [← hiter, ht]⟩
      have hsrc := (hrotDbl_cond _ _).mp hscD
      rw [heD_fst, heD_fst] at hsrc
      exact eV.symm.injective hsrc
    · intro hfst
      have hscD : rotDbl.SameCycle (eD d) (eD e) :=
        (hrotDbl_cond _ _).mpr (by rw [heD_fst, heD_fst, hfst])
      obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate rotDbl _ _).mp hscD
      refine (sameCycle_iff_exists_nat_iterate rot' d e).mpr ⟨t, eD.injective ?_⟩
      rw [hiter, ht]
  -- 2. `heuler'` on `(G', rot')`, and `n' ≥ 210`!
  have hn'_eq : n' + 2 * W.m = 2 * Fintype.card {x : CutVert W // W.Gcut.connectedComponentMk x = c_a} := by
    dsimp only [n']
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, hV_ka]; omega
  have hn'_ge : 210 ≤ n' := by
    change Fintype.card {x : CutVert W // W.Gcut.connectedComponentMk x = c_a} +
      Fintype.card {x : CutVert W // W.Gcut.connectedComponentMk x = c_b} = n + 2 * W.m at hV_sum
    change Fintype.card {x : CutVert W // W.Gcut.connectedComponentMk x = c_b} <
      Fintype.card {x : CutVert W // W.Gcut.connectedComponentMk x = c_a} at hka_gt
    omega
  have hE'_eq : Nat.card G'.edgeSet = 2 * Nat.card Ga.edgeSet + 2 * W.m := by
    have hD_ga : Nat.card Ga.Dart = Nat.card (KaDart W) := by
      let eGaD : Ga.Dart ≃ (KaDart W) :=
        { toFun := fun d =>
            let z := W.cutDartEquiv (compDartEmb d)
            ⟨z.1, z.2, by
              have hsrc : W.srcCut z.1 = (compDartEmb d).fst := by
                change (W.cutDartEquiv.symm (W.cutDartEquiv (compDartEmb d))).fst = _
                rw [Equiv.symm_apply_apply]
              rw [hsrc]; exact d.fst.2⟩
          invFun := fun d =>
            let e := W.cutDartEquiv.symm ⟨d.1, d.2.1⟩
            have h1 : W.Gcut.connectedComponentMk e.fst = c_a := d.2.2
            have h2 : W.Gcut.connectedComponentMk e.snd = c_a :=
              (SimpleGraph.ConnectedComponent.sound e.adj.reachable).symm.trans h1
            ⟨(⟨e.fst, h1⟩, ⟨e.snd, h2⟩), e.adj⟩
          left_inv := fun d => compDartEmb_injective (Equiv.symm_apply_apply W.cutDartEquiv (compDartEmb d))
          right_inv := fun d => Subtype.ext (by
          change (W.cutDartEquiv (W.cutDartEquiv.symm ⟨d.1, d.2.1⟩)).1 = d.1
          exact congrArg Subtype.val (Equiv.apply_symm_apply W.cutDartEquiv ⟨d.1, d.2.1⟩)) }
      exact Nat.card_congr eGaD
    have hD' : Nat.card G'.Dart = 2 * Nat.card (KaDart W) + 4 * W.m := by
      rw [Nat.card_congr eD, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_bool, Fintype.card_fin, ← Nat.card_eq_fintype_card]
      omega
    have h1 := two_mul_card_edgeSet_eq_card_dart G'
    have h2 := two_mul_card_edgeSet_eq_card_dart Ga
    omega
  have hF'_eq : Nat.card (Face rot') = Nat.card (Quot fDbl.SameCycle) := by
    refine Nat.card_congr (Equiv.ofBijective
      (Quot.lift (fun d : G'.Dart => Quot.mk fDbl.SameCycle (eD d)) (fun a b hab => Quot.sound (by
        obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate (faceSuccessor rot') a b).mp hab
        exact (sameCycle_iff_exists_nat_iterate fDbl _ _).mpr ⟨t, by rw [← heD_fsucc_iter, ht]⟩))) ⟨?_, ?_⟩)
    · intro q₁ q₂ hq
      induction q₁ using Quot.ind with | _ a =>
      induction q₂ using Quot.ind with | _ b =>
        obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate fDbl _ _).mp (quot_sameCycle_exact fDbl hq)
        rw [← heD_fsucc_iter] at ht
        exact Quot.sound ((sameCycle_iff_exists_nat_iterate _ a b).mpr ⟨t, eD.injective ht⟩)
    · intro q; induction q using Quot.ind with | _ z =>
        exact ⟨Quot.mk _ (eD.symm z), by simp⟩
  have heuler' : n' + Nat.card (Face rot') = Nat.card G'.edgeSet + 2 := by
    change Fintype.card {x : CutVert W // W.Gcut.connectedComponentMk x = c_a} +
      Nat.card (GenFace rota) = Nat.card Ga.edgeSet + 2 at hEul_a
    omega
  -- 3. `faceSize rot' d = Nat.card {z : (DblDart W) // fDbl.SameCycle (eD d) z}`!
  have hfs_eq : ∀ d : G'.Dart, faceSize rot' d = Nat.card {z : (DblDart W) // fDbl.SameCycle (eD d) z} := by
    intro d; unfold faceSize
    refine Nat.card_congr
      { toFun := fun x => ⟨eD x.1, by
          obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate _ d x.1).mp x.2
          exact (sameCycle_iff_exists_nat_iterate fDbl _ _).mpr ⟨t, by rw [← heD_fsucc_iter, ht]⟩⟩
        invFun := fun y => ⟨eD.symm y.1, by
          obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_iterate fDbl _ _).mp y.2
          refine (sameCycle_iff_exists_nat_iterate _ d _).mpr ⟨t, eD.injective ?_⟩
          rw [heD_fsucc_iter, Equiv.apply_symm_apply, ht]⟩
        left_inv := fun x => Subtype.ext (eD.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (eD.apply_symm_apply y.1) }
  -- 4. EVERY vertex `v' : Fin n'` has `∃ v : Fin n, vtype rot' v' = vtype rot v`!
  have hvtype' : ∀ v' : Fin n', ∃ v : Fin n, vtype rot' v' = vtype rot v :=
    doubling_vtype hdeg3 hrot W hB_comp hca_ne_cb rev0 rev1 rev0_rev0 rev1_rev1 rev1_parity
      qKa rotQKa qSymmKa rd1Ka (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      aVert (fun _ => rfl) srcDbl hsrc_qKa hsrc_rotQKa (fun _ => rfl) (fun _ => rfl)
      (fun d s u hsc => hglueV_eq s hsc d.2.2 u.2)
      hpinch_darts ha_darts hnp_of_src_inl fDbl hcard_fDbl_nonred hcard_tau0 hcard_tau1
      rot' eV eD heD_fst hfs_eq
  -- 5. Deduce `hdeg3'`, `hface'`, `hpos'`, `hadm'` in 8 lines from `hvtype'` and contradict `thm_n_le_210` + `thm_n_ne_210`!
  have hdeg3' : ∀ v' : Fin n', 3 ≤ Nat.card (G'.neighborSet v') := fun v' => by
    obtain ⟨v, hv⟩ := hvtype' v'
    rw [← vtype_length rot' v', hv, vtype_length rot v]; exact hdeg3 v
  have hface' : ∀ d' : G'.Dart, 3 ≤ faceSize rot' d' := fun d' => by
    obtain ⟨v, hv⟩ := hvtype' d'.fst
    have hmem : faceSize rot' d' ∈ vtype rot v := by
      rw [← hv]; exact (mem_vtype_iff rot' d'.fst _).mpr ⟨d', rfl, rfl⟩
    obtain ⟨d, _, hd⟩ := (mem_vtype_iff rot v _).mp hmem
    rw [← hd]; exact hface d
  have hpos' : ∀ v' : Fin n', 0 < curvature rot' v' := fun v' => by
    obtain ⟨v, hv⟩ := hvtype' v'
    rw [curvature_eq_curvOfList, hv, ← curvature_eq_curvOfList]; exact hpos v
  have hadm' : ∀ v' : Fin n', vtype rot' v' ∈ admissible342 := fun v' => by
    obtain ⟨v, hv⟩ := hvtype' v'; rw [hv]; exact hadm v
  have h41' : ∀ d' : G'.Dart, faceSize rot' d' ≤ 41 := fun d' => by
    obtain ⟨v, hv⟩ := hvtype' d'.fst
    have hmem : faceSize rot' d' ∈ vtype rot v := by
      rw [← hv]; exact (mem_vtype_iff rot' d'.fst _).mpr ⟨d', rfl, rfl⟩
    obtain ⟨d, _, hd⟩ := (mem_vtype_iff rot v _).mp hmem
    rw [← hd]; exact h41 d
  have hres' := h2u n' G' rot' hdeg3' hrot' heuler' (fun d' => ⟨hface' d', h41' d'⟩) hpos'
  have hle210 : n' ≤ 210 := hres'.1
  have hdf210' : n' = 210 → ∀ v' : Fin n', isDfaceType (vtype rot' v') = true := fun hn' v' =>
    (dface_iff_curv105_and_5 rot' hadm' v').mp (hres'.2 hn' v')
  have hne210 := thm_n_ne_210 rot' hdeg3' hrot' heuler' hface' hpos' hadm' hdf210'
  omega

/-- **Step 5B Main Theorem**: No connected spherical admissible positive-curvature rotation system
has `n = 209` vertices! -/
theorem thm_n_ne_209 (rot : Equiv.Perm G.Dart)
    (hconn : G.Connected)
    (hdeg3 : ∀ v : Fin n, 3 ≤ Nat.card (G.neighborSet v))
    (hrot : ∀ d e : G.Dart, rot.SameCycle d e ↔ d.fst = e.fst)
    (heuler : n + Nat.card (Face rot) = Nat.card G.edgeSet + 2)
    (hface : ∀ d : G.Dart, 3 ≤ faceSize rot d)
    (h41 : ∀ d : G.Dart, faceSize rot d ≤ 41)
    (hpos : ∀ v : Fin n, 0 < curvature rot v)
    (hadm : ∀ v : Fin n, vtype rot v ∈ admissible342)
    (h2u : DischUnivProp)
    (hex_df : n = 209 → ∃ v : Fin n, isDfaceType (vtype rot v) = true)
    (h5prop : n = 209 → Pent209Prop rot)
    (hred209 : n = 209 → Red209Prop rot) :
    n ≠ 209 := by
  intro hn
  obtain ⟨W, hgt⟩ := exists_witness_ka_ge_kb hconn hdeg3 hrot heuler hface hpos hadm hn
    (hex_df hn) (h5prop hn) (hred209 hn)
  exact doubling_contradiction hconn hdeg3 hrot heuler hface h41 hpos hadm hn h2u W hgt

end DoublingAnd209

end Step5Endgame



end PCCBound

theorem OMA.solution :
    OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R1_H2_R1.H3 := by
  intro h2u n G rot hconn hdeg3 hrot heuler hfb hpos h209
  have hface : ∀ d : G.Dart, 3 ≤ faceSize rot d := fun d => (hfb d).1
  have h41 : ∀ d : G.Dart, faceSize rot d ≤ 41 := fun d => (hfb d).2
  have hadm : ∀ v : Fin n, PCCBound.vtype rot v ∈ PCCBound.admissible342 :=
    PCCBound.vtype_mem_admissible342 rot hdeg3 hface h41 hpos
  have hne210 : n ≠ 210 := by
    have hres := h2u n G rot hdeg3 hrot heuler hfb hpos
    refine PCCBound.thm_n_ne_210 rot hdeg3 hrot heuler hface hpos hadm fun hn v => ?_
    exact (PCCBound.dface_iff_curv105_and_5 rot hadm v).mp (hres.2 hn v)
  have hne209 : n ≠ 209 := by
    refine PCCBound.thm_n_ne_209 rot hconn hdeg3 hrot heuler hface h41 hpos hadm h2u
      (fun hn => ?_) (fun hn => ?_) (fun hn => ?_)
    · obtain ⟨v, hv⟩ := (h209 hn).1
      exact ⟨v, (PCCBound.dface_iff_curv105_and_5 rot hadm v).mp hv⟩
    · intro d e hd5 hsc hdf_d
      have hcd : curvature rot d.fst = 1 / 105 :=
        ((PCCBound.dface_iff_curv105_and_5 rot hadm d.fst).mpr hdf_d).1
      have hce : curvature rot e.fst = 1 / 105 := (h209 hn).2.1 d e hd5 hsc hcd
      have he5 : faceSize rot e = 5 := by
        rw [← PCCBound.faceSize_congr rot ((PCCBound.faceOf_eq_iff rot d e).mpr hsc)]; exact hd5
      exact (PCCBound.dface_iff_curv105_and_5 rot hadm e.fst).mp ⟨hce, e, rfl, he5⟩
    · intro d hL0 hd3 hside
      have hcd := (PCCBound.vtype_3357_iff_curv105_deg4 rot hadm d.fst).mpr hL0
      have hred := (h209 hn).2.2 d hcd.1 hcd.2 hd3 hside
      dsimp only at hred ⊢
      exact ⟨(PCCBound.vtype_3357_iff_curv105_deg4 rot hadm _).mp ⟨hred.1, hred.2.1⟩,
        hred.2.2.1,
        (PCCBound.vtype_3357_iff_curv105_deg4 rot hadm _).mp ⟨hred.2.2.2.1, hred.2.2.2.2.1⟩,
        (PCCBound.vtype_3357_iff_curv105_deg4 rot hadm _).mp ⟨hred.2.2.2.2.2.1, hred.2.2.2.2.2.2⟩⟩
  exact ⟨hne210, hne209⟩
