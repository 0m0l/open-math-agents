import OMAStatements.S_mo_153777
import Mathlib

/-!
# Conway–Sloane covering multiplicity via faces of a lattice box

A half-integer point gives a lower bound on the covering radius. All vertices
of a selected box face lie strictly within this radius of the face center
when the two diagonal quadratic-form bounds in FaceBound separate the costs.
This yields 2^(n-1) points for rectangular lattices, and more than n for
bases whose Gram eigenvalues lie in [l,u] with 0<l and u<2*l, in dimension
at least nine. For other bases the remaining step is a finite system of
distance inequalities with rational test coordinates and radius. The dual
basis bounds show exactly how large an integer box needs to be checked.
-/

namespace OMA.R_mo_153777_R1

open OMA.S_mo_153777 Set
open scoped RealInnerProductSpace

variable {n : ℕ}

private lemma point_sum (b : Module.Basis (Fin n) ℝ (Space n)) (a : Fin n → ℝ) :
    b.equivFun.symm a = ∑ i, a i • b i := b.equivFun_symm_apply a

private lemma points_eq (b : Module.Basis (Fin n) ℝ (Space n)) : latticePoints b = range ((fun a : Fin n → ℤ => b.equivFun.symm (fun j => (a j : ℝ)))) := by
  unfold latticePoints
  congr 1
  funext a
  exact (point_sum b _).symm

private lemma integer_inj (b : Module.Basis (Fin n) ℝ (Space n)) : Function.Injective ((fun a : Fin n → ℤ => b.equivFun.symm (fun j => (a j : ℝ)))) := by
  intro a c h
  have e := b.equivFun.symm.injective h
  funext i
  exact_mod_cast congrFun e i

private lemma ball_finite (b : Module.Basis (Fin n) ℝ (Space n)) (c : Space n) (r : ℝ) :
    (latticePoints b ∩ Metric.ball c r).Finite := by
  apply (ZSpan.setFinite_inter b (Metric.isBounded_ball (x:=c) (r:=r))).subset
  rintro _ ⟨⟨a,rfl⟩,hd⟩
  refine ⟨hd, Submodule.sum_mem _ fun i _ => ?_⟩
  rw [Int.cast_smul_eq_zsmul]
  exact (Submodule.span ℤ (range b)).smul_mem (a i) (Submodule.subset_span ⟨i,rfl⟩)

private lemma radius_bounded (b : Module.Basis (Fin n) ℝ (Space n)) :
    BddAbove (range fun x : Space n => Metric.infDist x (latticePoints b)) := by
  refine ⟨∑ i, ‖b i‖, ?_⟩
  rintro _ ⟨x,rfl⟩
  let a : Fin n → ℤ := fun i => ⌊b.equivFun x i⌋
  have hm : b.equivFun.symm (fun j => (a j : ℝ)) ∈ latticePoints b := by rw [points_eq]; exact ⟨a,rfl⟩
  apply (Metric.infDist_le_dist_of_mem hm).trans
  rw [dist_eq_norm, ← b.equivFun.symm_apply_apply x, ← map_sub,b.equivFun_symm_apply]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul, Real.norm_eq_abs]
  have hlo := Int.floor_le (b.equivFun x i)
  have hhi := Int.lt_floor_add_one (b.equivFun x i)
  change |b.equivFun x i - (⌊b.equivFun x i⌋ : ℝ)| * ‖b i‖ ≤ ‖b i‖
  rw [abs_of_nonneg (by linarith)]
  nlinarith [norm_nonneg (b i),mul_nonneg (show 0 ≤ (⌊b.equivFun x i⌋ : ℝ)+1-b.equivFun x i by linarith) (norm_nonneg (b i))]

private lemma lower_radius (b : Module.Basis (Fin n) ℝ (Space n)) (hole : Space n) (r : ℝ)
    (h : ∀ a : Fin n → ℤ, r ≤ dist hole (b.equivFun.symm (fun j => (a j : ℝ)))) : r ≤ coveringRadius (latticePoints b) := by
  have hne : (latticePoints b).Nonempty := by rw [points_eq]; exact range_nonempty _
  apply le_trans _ (le_csSup (radius_bounded b) (mem_range_self hole))
  apply (Metric.le_infDist hne).mpr
  rw [points_eq]
  rintro _ ⟨a,rfl⟩
  exact h a

private lemma count_points {ι : Type} [Fintype ι] (b : Module.Basis (Fin n) ℝ (Space n)) (c : Space n)
    (a : ι → Fin n → ℤ) (hinj : Function.Injective a)
    (h : ∀ i, dist (b.equivFun.symm (fun j => (a i j : ℝ))) c < coveringRadius (latticePoints b)) :
    Fintype.card ι ≤ (latticePoints b ∩ Metric.ball c (coveringRadius (latticePoints b))).ncard := by
  classical
  let f : ι → Space n := (fun a : Fin n → ℤ => b.equivFun.symm (fun j => (a j : ℝ))) ∘ a
  have hf : Function.Injective f := (integer_inj b).comp hinj
  have hsub : f '' univ ⊆ latticePoints b ∩ Metric.ball c (coveringRadius (latticePoints b)) := by
    rintro _ ⟨i,_,rfl⟩
    exact ⟨points_eq b ▸ mem_range_self (a i), h i⟩
  have hc := ncard_le_ncard hsub (ball_finite b c _)
  rwa [Set.ncard_image_of_injective _ hf,Set.ncard_univ,Nat.card_eq_fintype_card] at hc


private lemma corners_injective (J : Finset (Fin n)) : Function.Injective ((fun (v : ↥J → Bool) (i : Fin n) => if h : i ∈ J then (if v ⟨i,h⟩ then (1:ℤ) else 0) else 0)) := by
  intro u v h
  funext i
  have e := congrFun h i.val
  cases hu : u i <;> cases hv : v i <;> simp_all [i.property]

private lemma half_gap (z : ℤ) : (1/2 : ℝ)^2 ≤ (1/2 - (z : ℝ))^2 := by
  rcases le_or_gt z 0 with h | h
  · have h' : (z:ℝ) ≤ 0 := by exact_mod_cast h
    nlinarith [sq_nonneg (z:ℝ)]
  · have h' : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ (z:ℝ) by linarith)]

/-- Every binary corner of the selected face is strictly in the covering ball at its center. -/
theorem face_count (b : Module.Basis (Fin n) ℝ (Space n)) (J : Finset (Fin n))
    (hb : (∃ lo hi : Fin n → ℝ, (∀ i, 0 ≤ lo i) ∧
    (∀ x : Fin n → ℝ, ∑ i, lo i * (x i)^2 ≤ ‖b.equivFun.symm x‖^2) ∧
    (∀ x : Fin n → ℝ, (∀ i ∉ J, x i = 0) →
      ‖b.equivFun.symm x‖^2 ≤ ∑ i ∈ J, hi i * (x i)^2) ∧
    (∑ i ∈ J, hi i) < ∑ i, lo i)) :
    ∃ c : Space n, 2^J.card ≤ (latticePoints b ∩ Metric.ball c (coveringRadius (latticePoints b))).ncard := by
  classical
  obtain ⟨lo,hi,hlo,hl,hu,gap⟩ := hb
  let h : Fin n → ℝ := fun _ => 1/2
  let c : Fin n → ℝ := fun i => if i ∈ J then 1/2 else 0
  let R := Real.sqrt ((∑ i, lo i) / 4)
  have hR : R^2 = (∑ i, lo i)/4 := Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun i _ => hlo i) (by norm_num))
  have hrad : R ≤ coveringRadius (latticePoints b) := by
    apply lower_radius b (b.equivFun.symm h)
    intro a
    rw [dist_eq_norm, ← map_sub]
    have hl' := hl (h - fun i => (a i : ℝ))
    have hh : (∑ i, lo i)/4 ≤ ∑ i, lo i * ((h - fun i => (a i : ℝ)) i)^2 := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum fun i _ => by
        convert mul_le_mul_of_nonneg_left (half_gap (a i)) (hlo i) using 1 <;> simp [h]; ring
    nlinarith [norm_nonneg (b.equivFun.symm (h - fun i => (a i : ℝ)))]
  refine ⟨b.equivFun.symm c, ?_⟩
  let corner (v : ↥J → Bool) (i : Fin n) : ℤ :=
    if h : i ∈ J then (if v ⟨i,h⟩ then (1:ℤ) else 0) else 0
  have hc := count_points b (b.equivFun.symm c) (corner) (corners_injective J) (by
    intro v
    apply lt_of_lt_of_le _ hrad
    rw [dist_eq_norm, ← map_sub]
    let t : Fin n → ℝ := (fun i => (corner v i : ℝ)) - c
    have hzero (i) (hout : i ∉ J) : t i = 0 := by simp [t,corner,c,hout]
    have hbit (i) (hin : i ∈ J) : (t i)^2 = 1/4 := by
      cases he : v ⟨i,hin⟩ <;> norm_num [t,corner,c,hin,he]
    have heq : (∑ i ∈ J, hi i * (t i)^2) = (∑ i ∈ J, hi i)/4 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i hin => by rw [hbit i hin]; ring
    have hup := hu t hzero
    rw [heq] at hup
    change ‖b.equivFun.symm t‖ < R
    nlinarith [Real.sqrt_nonneg ((∑ i, lo i)/4)])
  simpa using hc

private lemma pythagoras (b : Module.Basis (Fin n) ℝ (Space n))
    (orth : ∀ i j : Fin n, i ≠ j → inner ℝ (b i) (b j) = 0) (a : Fin n → ℝ) :
    ‖b.equivFun.symm a‖^2 = ∑ i, ‖b i‖^2 * (a i)^2 := by
  classical
  rw [point_sum,← real_inner_self_eq_norm_sq, sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_comm]
  · intro j _ hji
    simp [real_inner_smul_left,real_inner_smul_right,orth i j hji.symm]
  · simp

/-- For any orthogonal lattice basis, the ball through a face center contains
all vertices of that face strictly, independently of the side lengths. -/
theorem orthogonal_face (b : Module.Basis (Fin n) ℝ (Space n))
    (orth : ∀ i j : Fin n, i ≠ j → inner ℝ (b i) (b j) = 0) (axis : Fin n) :
    (∃ lo hi : Fin n → ℝ, (∀ i, 0 ≤ lo i) ∧
    (∀ x : Fin n → ℝ, ∑ i, lo i * (x i)^2 ≤ ‖b.equivFun.symm x‖^2) ∧
    (∀ x : Fin n → ℝ, (∀ i ∉ (Finset.univ.erase axis), x i = 0) →
      ‖b.equivFun.symm x‖^2 ≤ ∑ i ∈ (Finset.univ.erase axis), hi i * (x i)^2) ∧
    (∑ i ∈ (Finset.univ.erase axis), hi i) < ∑ i, lo i) := by
  classical
  let w : Fin n → ℝ := fun j => ‖b j‖^2
  refine ⟨w,w,fun _ => sq_nonneg _,fun a => (pythagoras b orth a).ge,?_,?_⟩
  · intro a ha
    rw [pythagoras b orth]
    have hi : a axis = 0 := ha axis (by simp)
    have eq := Finset.sum_erase_add (s:=Finset.univ) (fun j => w j * (a j)^2)
      (Finset.mem_univ axis)
    rw [← eq]; simp [hi,w]
  · have eq := Finset.sum_erase_add (s:=Finset.univ) w (Finset.mem_univ axis)
    have pos : 0 < w axis := sq_pos_of_pos (norm_pos_iff.mpr (b.ne_zero axis))
    linarith

/-- In particular the multiplicity at a suitable center is at least 2^(n-1)
for every positive-dimensional rectangular lattice. -/
theorem rectangular_count (hn : 0 < n) (b : Module.Basis (Fin n) ℝ (Space n))
    (orth : ∀ i j : Fin n, i ≠ j → inner ℝ (b i) (b j) = 0) :
    ∃ c : Space n, 2^(n-1) ≤ (latticePoints b ∩ Metric.ball c (coveringRadius (latticePoints b))).ncard := by
  let i : Fin n := ⟨0,hn⟩
  simpa using face_count b _ (orthogonal_face b orth i)

private lemma from_certificate (b : Module.Basis (Fin n) ℝ (Space n)) (hc : (∃ c h : Fin n → ℚ, ∃ r : ℚ, ∃ a : Fin (n+1) ↪ (Fin n → ℤ),
    (∀ i, dist (b.equivFun.symm (fun j => (a i j : ℝ))) (b.equivFun.symm (fun j => (c j : ℝ))) < r) ∧
    ∀ z : Fin n → ℤ, (r:ℝ) ≤ dist (b.equivFun.symm (fun j => (h j : ℝ))) (b.equivFun.symm (fun j => (z j : ℝ))))) :
    ∃ c, n < (latticePoints b ∩ Metric.ball c (coveringRadius (latticePoints b))).ncard := by
  obtain ⟨c,h,r,a,hin,hout⟩ := hc
  refine ⟨b.equivFun.symm (fun j => (c j : ℝ)), ?_⟩
  have hh := lower_radius b _ _ hout
  simpa using count_points b _ a a.injective (fun i => (hin i).trans_le hh)

/-- The certificate is equivalent to the multiplicity assertion for this basis.
Both test points and the separating radius may be taken rational in basis coordinates. -/
theorem certificate_iff (b : Module.Basis (Fin n) ℝ (Space n)) : (∃ c h : Fin n → ℚ, ∃ r : ℚ, ∃ a : Fin (n+1) ↪ (Fin n → ℤ),
    (∀ i, dist (b.equivFun.symm (fun j => (a i j : ℝ))) (b.equivFun.symm (fun j => (c j : ℝ))) < r) ∧
    ∀ z : Fin n → ℤ, (r:ℝ) ≤ dist (b.equivFun.symm (fun j => (h j : ℝ))) (b.equivFun.symm (fun j => (z j : ℝ)))) ↔
    ∃ c, n < (latticePoints b ∩ Metric.ball c (coveringRadius (latticePoints b))).ncard := by
  classical
  refine ⟨from_certificate b, ?_⟩
  rintro ⟨c,hc⟩
  let L := latticePoints b
  let R := coveringRadius L
  let S := L ∩ Metric.ball c R
  let : Fintype S := (ball_finite b c R).fintype
  have hcard : Fintype.card (Fin (n+1)) ≤ Fintype.card S := by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have mem (j : Fin (n+1)) : (e j).val ∈ range ((fun a : Fin n → ℤ => b.equivFun.symm (fun j => (a j : ℝ)))) :=
    points_eq b ▸ (e j).property.1
  choose a ha using mem
  change ∀ j, b.equivFun.symm (fun i => (a j i : ℝ)) = (e j).val at ha
  have hinj : Function.Injective a := fun i j hij => e.injective (Subtype.ext <| by
    rw [← ha i,← ha j,hij])
  let f (j : Fin (n+1)) := dist (b.equivFun.symm (fun i => (a j i : ℝ))) c
  obtain ⟨j,_,hm⟩ := Finset.univ.exists_max_image f Finset.univ_nonempty
  have hj : f j < R := by dsimp [f]; rw [ha]; exact (e j).property.2
  obtain ⟨r,hjr,hr⟩ := exists_rat_btwn hj
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := exists_lt_of_lt_csSup (range_nonempty (fun z : Space n => Metric.infDist z L)) hr
  let q (u : Fin n → ℚ) := b.equivFun.symm (fun i => (u i : ℝ))
  have hd : DenseRange q := b.equivFun.symm.surjective.denseRange.comp
    (DenseRange.piMap (fun _ : Fin n => Rat.denseRange_cast (𝕜:=ℝ))) b.equivFun.symm.toLinearMap.continuous_of_finiteDimensional
  let U := ⋂ i, Metric.ball (b.equivFun.symm (fun j => (a i j : ℝ))) (r:ℝ)
  have hU : IsOpen U := isOpen_iInter_of_finite fun _ => Metric.isOpen_ball
  have hcu : c ∈ U := Set.mem_iInter.mpr fun i => by
    rw [Metric.mem_ball,dist_comm]
    exact (hm i (Finset.mem_univ _)).trans_lt hjr
  obtain ⟨u,hu⟩ := hd.exists_mem_open hU ⟨c,hcu⟩
  obtain ⟨v,hv⟩ := hd.exists_mem_open
    (isOpen_lt continuous_const (Metric.continuous_infDist_pt L)) ⟨x,hx⟩
  refine ⟨u,v,r,⟨a,hinj⟩,fun i => ?_, fun z => ?_⟩
  · change dist (b.equivFun.symm (fun j => (a i j : ℝ))) (q u) < (r:ℝ)
    rw [dist_comm]; exact Set.mem_iInter.mp hu i
  · have hmem : b.equivFun.symm (fun j => (z j : ℝ)) ∈ L := by
      change b.equivFun.symm (fun j => (z j : ℝ)) ∈ latticePoints b
      rw [points_eq]; exact mem_range_self z
    exact (show (r:ℝ) < Metric.infDist (q v) L from hv).le.trans (Metric.infDist_le_dist_of_mem hmem)

/-- Bounds on the singular values squared give an explicit test in terms of face size. -/
theorem spectral_face (b : Module.Basis (Fin n) ℝ (Space n)) (J : Finset (Fin n))
    (l u : ℝ) (hl : 0 ≤ l)
    (bounds : ∀ t : Fin n → ℝ, l * ∑ i, (t i)^2 ≤ ‖b.equivFun.symm t‖^2 ∧
      ‖b.equivFun.symm t‖^2 ≤ u * ∑ i, (t i)^2)
    (gap : u * J.card < l * n) : (∃ lo hi : Fin n → ℝ, (∀ i, 0 ≤ lo i) ∧
    (∀ x : Fin n → ℝ, ∑ i, lo i * (x i)^2 ≤ ‖b.equivFun.symm x‖^2) ∧
    (∀ x : Fin n → ℝ, (∀ i ∉ J, x i = 0) →
      ‖b.equivFun.symm x‖^2 ≤ ∑ i ∈ J, hi i * (x i)^2) ∧
    (∑ i ∈ J, hi i) < ∑ i, lo i) := by
  classical
  refine ⟨fun _ => l,fun _ => u,fun _ => hl,fun t => ?_,?_,?_⟩
  · rw [← Finset.mul_sum]; exact (bounds t).1
  · intro t ht
    rw [← Finset.mul_sum]
    have he : (∑ i, (t i)^2) = ∑ i ∈ J, (t i)^2 := by
      symm
      exact Finset.sum_subset (Finset.subset_univ J) fun i _ hn => by simp [ht i hn]
    rw [← he]; exact (bounds t).2
  · simpa [mul_comm] using gap

/-- A uniform skew-lattice family in every dimension of the conjecture. -/
theorem well_conditioned_count (hn : 9 ≤ n) (b : Module.Basis (Fin n) ℝ (Space n))
    (l u : ℝ) (hl : 0 < l) (hu : u < 2*l)
    (bounds : ∀ t : Fin n → ℝ, l * ∑ i, (t i)^2 ≤ ‖b.equivFun.symm t‖^2 ∧
      ‖b.equivFun.symm t‖^2 ≤ u * ∑ i, (t i)^2) :
    ∃ c, n < (latticePoints b ∩ Metric.ball c (coveringRadius (latticePoints b))).ncard := by
  have hsize : n/2 ≤ (Finset.univ : Finset (Fin n)).card := by simpa using Nat.div_le_self n 2
  obtain ⟨J,_,hJ⟩ := Finset.exists_subset_card_eq hsize
  have hpos : 0 < ((n/2:ℕ):ℝ) := by exact_mod_cast (show 0<n/2 by omega)
  have hhalf : 2*((n/2:ℕ):ℝ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
  have hgap : u*(J.card:ℝ) < l*n := by
    rw [hJ]; nlinarith [mul_lt_mul_of_pos_right hu hpos, mul_le_mul_of_nonneg_left hhalf hl.le]
  obtain ⟨c,hc⟩ := face_count b J (spectral_face b J l u hl.le bounds hgap)
  have growth (k : ℕ) (hk : 4 ≤ k) : 2*k+1 < 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  rw [hJ] at hc
  exact ⟨c, lt_of_lt_of_le (by have := growth (n/2) (by omega); omega) hc⟩

private lemma coordinates_bounded (b : Module.Basis (Fin n) ℝ (Space n))
    (h : Fin n → ℚ) (r : ℚ) (B : ℕ)
    (hB : ∀ i, |(h i : ℝ)| + ‖LinearMap.toContinuousLinearMap (b.coord i)‖ * (r:ℝ) ≤ B)
    (z : Fin n → ℤ)
    (hlt : dist (b.equivFun.symm (fun i => (h i : ℝ))) (b.equivFun.symm (fun i => (z i : ℝ))) < r) :
    ∀ i, (z i).natAbs ≤ B := by
  intro i
  let F := LinearMap.toContinuousLinearMap (b.coord i)
  let x := b.equivFun.symm (fun j => (h j:ℝ))
  let y := b.equivFun.symm (fun j => (z j : ℝ))
  have hev (v : Fin n → ℝ) : F (b.equivFun.symm v) = v i := by
    change b.equivFun (b.equivFun.symm v) i = v i
    rw [b.equivFun.apply_symm_apply]
  have hcoord := F.le_opNorm (x-y)
  rw [F.map_sub,Real.norm_eq_abs,hev,hev,← dist_eq_norm] at hcoord
  have htri := abs_add_le (h i : ℝ) ((z i:ℝ)-(h i:ℝ))
  rw [show (h i:ℝ) + ((z i:ℝ)-(h i:ℝ)) = (z i:ℝ) by ring,abs_sub_comm] at htri
  have hdist : dist x y ≤ (r:ℝ) := hlt.le
  have hh := mul_le_mul_of_nonneg_left hdist (norm_nonneg F)
  have hz : |(z i:ℝ)| ≤ (B:ℝ) := by linarith [hB i]
  exact_mod_cast (show ((z i).natAbs:ℝ) ≤ (B:ℝ) by simpa using hz)

theorem box_iff (b : Module.Basis (Fin n) ℝ (Space n)) :
    (∃ c h : Fin n → ℚ, ∃ r : ℚ, ∃ B : ℕ, ∃ a : Fin (n+1) ↪ (Fin n → ℤ),
    (∀ i, dist (b.equivFun.symm (fun j => (a i j : ℝ))) (b.equivFun.symm (fun j => (c j : ℝ))) < r) ∧
    (∀ i, |(h i : ℝ)| + ‖LinearMap.toContinuousLinearMap (b.coord i)‖ * (r:ℝ) ≤ B) ∧
    ∀ z : Fin n → ℤ, (∀ i, (z i).natAbs ≤ B) →
      (r:ℝ) ≤ dist (b.equivFun.symm (fun j => (h j : ℝ))) (b.equivFun.symm (fun j => (z j : ℝ)))) ↔ (∃ c h : Fin n → ℚ, ∃ r : ℚ, ∃ a : Fin (n+1) ↪ (Fin n → ℤ),
    (∀ i, dist (b.equivFun.symm (fun j => (a i j : ℝ))) (b.equivFun.symm (fun j => (c j : ℝ))) < r) ∧
    ∀ z : Fin n → ℤ, (r:ℝ) ≤ dist (b.equivFun.symm (fun j => (h j : ℝ))) (b.equivFun.symm (fun j => (z j : ℝ)))) := by
  classical
  constructor
  · rintro ⟨c,h,r,B,a,hin,hB,hbox⟩
    refine ⟨c,h,r,a,hin,fun z => le_of_not_gt fun hlt => ?_⟩
    apply (hbox z ?_).not_gt hlt
    exact coordinates_bounded b h r B hB z hlt
  · rintro ⟨c,h,r,a,hin,hout⟩
    let v (i : Fin n) := |(h i:ℝ)| + ‖LinearMap.toContinuousLinearMap (b.coord i)‖ * (r:ℝ)
    let B := ∑ i, ⌈v i⌉₊
    refine ⟨c,h,r,B,a,hin,fun i => ?_,fun z _ => hout z⟩
    have hle : ⌈v i⌉₊ ≤ B := Finset.single_le_sum
      (s:=Finset.univ) (f:=fun j => ⌈v j⌉₊) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact (Nat.le_ceil (v i)).trans (by exact_mod_cast hle)

/-- A dual-basis cutoff converts an empty finite integer box test to a covering-radius bound. -/
def H1 : Prop :=
  ∀ (n : ℕ) (b : Module.Basis (Fin n) ℝ (Space n)) (h : Fin n → ℚ) (r : ℚ) (B : ℕ),
    (∀ i, |(h i : ℝ)| + ‖LinearMap.toContinuousLinearMap (b.coord i)‖ * (r:ℝ) ≤ B) →
    (∀ z : Fin n → ℤ, (∀ i, (z i).natAbs ≤ B) →
      (r:ℝ) ≤ dist (b.equivFun.symm (fun j => (h j : ℝ))) (b.equivFun.symm (fun j => (z j : ℝ)))) →
    (r:ℝ) ≤ coveringRadius (latticePoints b)

/-- Construct finite witnesses for the bases outside the box-face criterion. -/
def H2 : Prop :=
  ∀ (n : ℕ), 9 ≤ n → ∀ b : Module.Basis (Fin n) ℝ (Space n),
    (∀ J : Finset (Fin n), (∃ lo hi : Fin n → ℝ, (∀ i, 0 ≤ lo i) ∧
    (∀ x : Fin n → ℝ, ∑ i, lo i * (x i)^2 ≤ ‖b.equivFun.symm x‖^2) ∧
    (∀ x : Fin n → ℝ, (∀ i ∉ J, x i = 0) →
      ‖b.equivFun.symm x‖^2 ≤ ∑ i ∈ J, hi i * (x i)^2) ∧
    (∑ i ∈ J, hi i) < ∑ i, lo i) → 2^J.card ≤ n) →
    ∃ c h : Fin n → ℚ, ∃ r : ℚ, ∃ B : ℕ, ∃ a : Fin (n+1) ↪ (Fin n → ℤ),
    (∀ i, dist (b.equivFun.symm (fun j => (a i j : ℝ))) (b.equivFun.symm (fun j => (c j : ℝ))) < r) ∧
    (∀ i, |(h i : ℝ)| + ‖LinearMap.toContinuousLinearMap (b.coord i)‖ * (r:ℝ) ≤ B) ∧
    ∀ z : Fin n → ℤ, (∀ i, (z i).natAbs ≤ B) →
      (r:ℝ) ≤ dist (b.equivFun.symm (fun j => (h j : ℝ))) (b.equivFun.symm (fun j => (z j : ℝ)))

theorem finite_box_radius : H1 := by
  intro n b h r B hB hbox
  apply lower_radius b (b.equivFun.symm (fun j => (h j : ℝ)))
  intro z
  apply le_of_not_gt
  intro hlt
  apply (hbox z ?_).not_gt hlt
  exact coordinates_bounded b h r B hB z hlt

theorem main : H1 → H2 → type_of% @OMA.S_mo_153777.main := by
  classical
  intro hRadius hWitness n hn b
  by_cases hJ : ∃ J : Finset (Fin n), (∃ lo hi : Fin n → ℝ, (∀ i, 0 ≤ lo i) ∧
    (∀ x : Fin n → ℝ, ∑ i, lo i * (x i)^2 ≤ ‖b.equivFun.symm x‖^2) ∧
    (∀ x : Fin n → ℝ, (∀ i ∉ J, x i = 0) →
      ‖b.equivFun.symm x‖^2 ≤ ∑ i ∈ J, hi i * (x i)^2) ∧
    (∑ i ∈ J, hi i) < ∑ i, lo i) ∧ n < 2^J.card
  · obtain ⟨J,hb,hc⟩ := hJ
    obtain ⟨c,hm⟩ := face_count b J hb
    exact ⟨c,hc.trans_le hm⟩
  · obtain ⟨c,h,r,B,a,hin,hB,hout⟩ := hWitness n hn b
      (fun J hb => le_of_not_gt fun hlt => hJ ⟨J,hb,hlt⟩)
    have hr := hRadius n b h r B hB hout
    refine ⟨b.equivFun.symm (fun j => (c j : ℝ)), ?_⟩
    simpa using count_points b _ a a.injective (fun i => (hin i).trans_le hr)

end OMA.R_mo_153777_R1
