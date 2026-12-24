import OMAStatements.S_mo_264885

open OMA.S_mo_264885 AlgebraicGeometry
open scoped BigOperators

namespace OMA.P_mo_264885

variable {R : Type*} [CommRing R] {n N : ℕ}

theorem iciPWO (a : ℤ) : (Set.Ici a).IsPWO :=
  (show BddBelow (Set.Ici a) from ⟨a, fun _ h => h⟩).isWF.isPWO

def series (a : ℤ) (f : ℤ → R) (h : ∀ k < a, f k = 0) : LaurentSeries R :=
  ⟨f, (iciPWO a).mono fun k hk => le_of_not_gt fun hka => hk (h k hka)⟩

theorem bounded_exists (g : Loop n R) : ∃ N, bounded N g := by
  let b := ∑ s : Bool, ∑ i : Fin n, ∑ j : Fin n, ((part g s i j).order).natAbs
  refine ⟨b, fun s i j k hk => HahnSeries.coeff_eq_zero_of_lt_order (hk.trans_le ?_)⟩
  have hj : (part g s i j).order.natAbs ≤ ∑ j : Fin n, (part g s i j).order.natAbs :=
    Finset.single_le_sum (f := fun j => (part g s i j).order.natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hi : (∑ j : Fin n, (part g s i j).order.natAbs) ≤ ∑ i : Fin n, ∑ j : Fin n, (part g s i j).order.natAbs :=
    Finset.single_le_sum (f := fun i => ∑ j : Fin n, (part g s i j).order.natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hs : (∑ i : Fin n, ∑ j : Fin n, (part g s i j).order.natAbs) ≤ b :=
    Finset.single_le_sum (f := fun s => ∑ i : Fin n, ∑ j : Fin n, (part g s i j).order.natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
  have hb := hj.trans (hi.trans hs)
  omega

theorem bands (g : Loop n R) : Bands g := by
  have ht (v : Mat n R) : tangent g v :=
    TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr g.isUnit
  refine ⟨ht, fun v => ⟨g.mul_inv_cancel_left v, g.inv_mul_cancel_left v⟩, ?_⟩
  intro a d
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    let w : Mat n R := fun i j => series a
      (fun k => if h : a ≤ k ∧ (k - a).toNat < d then x (i, j, ⟨_, h.2⟩) else 0)
      (fun k hk => dif_neg (fun h => (not_le_of_gt hk) h.1))
    refine ⟨(g : Mat n R) * w, ht _, ?_, ?_⟩
    · rw [g.inv_mul_cancel_left]
      intro i j k hk
      exact dif_neg (fun h => (not_le_of_gt hk) h.1)
    · funext ⟨i,j,l⟩
      unfold trunc
      rw [g.inv_mul_cancel_left]
      change (if h : a ≤ a + (l.val : ℤ) ∧ (a + (l.val : ℤ) - a).toNat < d
        then x (i, j, ⟨_, h.2⟩) else 0) = x (i, j, l)
      rw [dif_pos (by omega)]
      congr 3
      apply Fin.ext
      change (a + (l.val : ℤ) - a).toNat = l.val
      omega
  · intro v hv
    constructor
    · intro hz i j k hk
      by_cases h : k < a
      · exact hv i j k h
      · let l : Fin d := ⟨(k - a).toNat, by omega⟩
        have he : a + (l.val : ℤ) = k := by dsimp [l]; omega
        have hc := congrFun hz (i,j,l)
        change ((((g⁻¹ : Loop n R) : Mat n R) * v) i j).coeff (a + (l.val : ℤ)) = 0 at hc
        rwa [he] at hc
    · intro hz
      funext ⟨i,j,l⟩
      exact hz i j _ (by omega)
  · intro v w
    funext ⟨i,j,l⟩
    simp [trunc, mul_add, HahnSeries.coeff_add]
  · intro r v
    funext ⟨i,j,l⟩
    letI : SMulCommClass R (LaurentSeries R) (LaurentSeries R) := ⟨by
      intro c y z
      change c • (y * z) = y * (c • z)
      simp only [← HahnSeries.single_zero_mul_eq_smul]
      ac_rfl⟩
    unfold trunc
    rw [Matrix.mul_smul]
    exact HahnSeries.coeff_smul

def entry {A : Type*} [Zero A] (a : Vars n N → A) (s : Bool) (i j : Fin n) (k : ℤ) : A :=
  if h : -(N : ℤ) ≤ k then a (s,i,j,⟨k,h⟩) else 0

def decode (a : Vars n N → R) (s : Bool) : Mat n R :=
  fun i j => series (-(N : ℤ)) (entry a s i j) (fun k hk => dif_neg (not_le_of_gt hk))

theorem decode_coords {g : Loop n R} (hg : bounded N g) (s : Bool) :
    decode (coords N g) s = part g s := by
  ext i j k
  change entry (coords N g) s i j k = _
  by_cases hk : -(N : ℤ) ≤ k
  · simp [entry, hk, coords]
  · simpa [entry, hk] using (hg s i j k (lt_of_not_ge hk)).symm

noncomputable def pairs (N : ℕ) (k : ℤ) : Finset (ℤ × ℤ) :=
  Finset.antidiagonal (iciPWO (-(N : ℤ))) (iciPWO (-(N : ℤ))) k

theorem decode_mul (a : Vars n N → R) (s : Bool) (i j : Fin n) (k : ℤ) :
    ((decode a s * decode a (!s)) i j).coeff k =
      ∑ l : Fin n, ∑ p ∈ pairs N k, entry a s i l p.1 * entry a (!s) l j p.2 := by
  simp only [Matrix.mul_apply, HahnSeries.coeff_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [HahnSeries.coeff_mul]
  apply Finset.sum_subset
  · intro p hp
    have hp' := Finset.mem_antidiagonal.mp hp
    exact Finset.mem_antidiagonal.mpr ⟨le_of_not_gt fun h => hp'.1 (dif_neg (not_le_of_gt h)),
      le_of_not_gt fun h => hp'.2.1 (dif_neg (not_le_of_gt h)), hp'.2.2⟩
  · intro p hp h
    have hk := (Finset.mem_antidiagonal.mp hp).2.2
    by_contra hn
    exact h (Finset.mem_antidiagonal.mpr
      ⟨fun h0 => hn (mul_eq_zero_of_left (show entry a s i l p.1 = 0 from h0) _),
       fun h0 => hn (mul_eq_zero_of_right _ (show entry a (!s) l j p.2 = 0 from h0)), hk⟩)

noncomputable def equation (K : Type*) [Field K] (s : Bool) (i j : Fin n) (k : ℤ) :
    MvPolynomial (Vars n N) K :=
  (∑ l : Fin n, ∑ p ∈ pairs N k,
    entry MvPolynomial.X s i l p.1 * entry MvPolynomial.X (!s) l j p.2) -
    MvPolynomial.C (if i = j ∧ k = 0 then 1 else 0)

theorem eval_equation {K : Type*} [Field K] [Algebra K R]
    (a : Vars n N → R) (s : Bool) (i j : Fin n) (k : ℤ) :
    MvPolynomial.aeval a (equation K (N := N) s i j k) = 0 ↔
      ((decode a s * decode a (!s)) i j).coeff k = ((1 : Mat n R) i j).coeff k := by
  have he (b : Bool) (i j : Fin n) (l : ℤ) :
      MvPolynomial.aeval a (entry MvPolynomial.X b i j l : MvPolynomial (Vars n N) K) = entry a b i j l := by
    by_cases h : -(N : ℤ) ≤ l <;> simp [entry, h]
  rw [decode_mul]
  simp only [equation, map_sub, map_sum, map_mul, he, MvPolynomial.aeval_C, sub_eq_zero]
  congr 1
  by_cases hij : i = j <;> by_cases hk : k = 0 <;>
    simp [Matrix.one_apply, HahnSeries.coeff_one, hij, hk, HahnSeries.coeff_zero]

theorem presents (K : Type*) [Field K] :
    Presents K n N (Set.range fun p : Bool × Fin n × Fin n × ℤ =>
      equation K (N := N) p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  intro B _ _
  constructor
  · intro g hg h hh e
    apply Units.ext
    simpa [part] using (decode_coords hg true).symm.trans (e ▸ decode_coords hh true)
  · intro a
    constructor
    · rintro ⟨g,hg,rfl⟩ _ ⟨⟨s,i,j,k⟩,rfl⟩
      apply (eval_equation (K := K) _ _ _ _ _).2
      rw [decode_coords hg, decode_coords hg]
      cases s <;> simp [part, g.mul_inv, g.inv_mul]
    · intro h
      have hm (s : Bool) : decode a s * decode a (!s) = 1 := by
        ext i j k
        exact (eval_equation (K := K) _ _ _ _ _).1 (h _ ⟨(s,i,j,k),rfl⟩)
      let g : Loop n B := ⟨decode a true, decode a false, hm true, hm false⟩
      have hp (s : Bool) : part g s = decode a s := by cases s <;> rfl
      refine ⟨g, fun s i j k hk => ?_, ?_⟩
      · rw [hp]
        exact dif_neg (not_le_of_gt hk)
      · funext ⟨s,i,j,⟨k,hk⟩⟩
        unfold coords
        rw [hp]
        exact dif_pos hk

theorem ample (A : Type*) [CommRing A] (n d : ℕ) : Ample A n d := by
  classical
  let G := MvPolynomial.homogeneousSubmodule (Band n d) A
  letI : GradedAlgebra G := MvPolynomial.gradedAlgebra (σ := Band n d) (R := A)
  intro U x hx
  obtain ⟨_, ⟨f,rfl⟩, hxf, hfU⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Proj.isBasis_basicOpen G) hx
  rw [Proj.basicOpen_eq_iSup_proj] at hxf
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hxf
  have hp : ∃ j > 0, ∃ t ∈ G j, x ∈ Proj.basicOpen G t := by
    by_contra! h
    apply x.not_irrelevant_le
    rw [HomogeneousIdeal.irrelevant_le]
    intro j hj t ht
    change t ∈ x.asHomogeneousIdeal
    simpa only [Proj.mem_basicOpen, not_not] using h j hj t ht
  obtain ⟨j,hj,t,ht,hxt⟩ := hp
  let z := GradedRing.proj G i f
  have hz : z ∈ G i := (DirectSum.decompose G f i).property
  have hm : 0 < i + j := by omega
  have hzt : z * t ∈ G (i + j) := SetLike.mul_mem_graded hz ht
  refine ⟨i+j,z*t,hm,hzt,?_,?_,Proj.isAffineOpen_basicOpen G (f := z*t) hzt hm⟩
  · rw [Proj.basicOpen_mul]
    exact ⟨hi,hxt⟩
  · rw [Proj.basicOpen_mul]
    refine (inf_le_left.trans (?_ : Proj.basicOpen G z ≤ Proj.basicOpen G f)).trans hfU
    rw [Proj.basicOpen_eq_iSup_proj G f]
    exact le_iSup (fun i => Proj.basicOpen G (GradedRing.proj G i f)) i

end OMA.P_mo_264885

open OMA.P_mo_264885

theorem OMA.solution : type_of% @OMA.S_mo_264885.main := by
  refine ⟨fun R _ n g => ⟨bounded_exists g, bands g⟩, ?_⟩
  intro K _ n N
  exact ⟨_, presents K, fun d _ => ample _ n d⟩
