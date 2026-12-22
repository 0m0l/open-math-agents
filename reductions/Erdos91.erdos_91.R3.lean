import FormalConjectures.ErdosProblems.«91»

/-!
If the minimum distance count D(n) is unchanged on passing from n to n+1,
then every one-point deletion of an optimal (n+1)-set is optimal at n.
If n has a unique minimizer, all such deletions are similar. Fix a diameter
pair p,q. The deletions away from p,q preserve that diameter, so the similarity
ratio between any two of them is 1. Equality of the sums of squared pairwise
distances then forces every deleted point to have the same sum of squared
distances to the full configuration; these points lie on a circle centered
at the centroid. Thus at least n-1 points are cocircular, forcing
2 D(n) >= n-2 by the two-circle intersection bound.

Since the classical lattice construction gives D(n)=o(n), eventually only
strict increases of D can be unique minimizers. The first hypothesis is a
much weaker bound than the classical result, and the second now asks for
nonuniqueness only at jump indices (an asymptotically negligible set).
-/

namespace OMA.R_Erdos91_erdos_91_R3
open Finset EuclideanGeometry Filter Erdos91
open scoped BigOperators

private theorem count_mono {A B : Finset ℝ²} (h : A⊆B) : distinctDistances A ≤ distinctDistances B := by
  classical
  unfold distinctDistances distanceSet
  apply Finset.card_le_card
  intro r hr
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨hx,hy,hne⟩ := Finset.mem_offDiag.mp hxy
  exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_offDiag.mpr ⟨h hx,h hy,hne⟩,rfl⟩

private theorem exists_optimal (n : ℕ) : ∃ A : Finset ℝ², IsOptimal A n := by
  classical
  obtain ⟨A,hA⟩ := Finset.exists_card_eq (α:=ℝ²) n
  have hne : {m : ℕ | ∃ points : Finset ℝ², points.card=n ∧ distinctDistances points=m}.Nonempty :=
    ⟨_,A,hA,rfl⟩
  obtain ⟨B,hB,hD⟩ := Nat.sInf_mem hne
  exact ⟨B,hB,hD⟩

private theorem min_le {A : Finset ℝ²} {n : ℕ} (h : A.card=n) :
    minimalDistinctDistances ℝ² n ≤ distinctDistances A := by
  exact Nat.sInf_le ⟨A,h,rfl⟩

private theorem optimal_erase (A : Finset ℝ²) (n : ℕ) (hA : IsOptimal A (n+1))
    (he : minimalDistinctDistances ℝ² (n+1) = minimalDistinctDistances ℝ² n) {x : ℝ²}
    (hx : x∈A) : IsOptimal (A.erase x) n := by
  classical
  have hc : (A.erase x).card=n := by rw [Finset.card_erase_of_mem hx,hA.1]; omega
  refine ⟨hc,le_antisymm ?_ (min_le hc)⟩
  rw [←he,←hA.2]
  exact count_mono (Finset.erase_subset _ _)

private theorem energy_erase (A : Finset ℝ²) (x : ℝ²) (hx : x∈A) :
    (∑ u ∈ A, ∑ v ∈ A, dist u v ^ 2) =
      (∑ u ∈ A.erase x, ∑ v ∈ A.erase x, dist u v ^ 2) +
        2 * ∑ v ∈ A, dist x v ^ 2 := by
  classical
  have h1 := Finset.sum_erase_add A (fun u => ∑ v ∈ A, dist u v ^ 2) hx
  have h2 : (∑ u ∈ A.erase x, ∑ v ∈ A, dist u v ^ 2) =
      (∑ u ∈ A.erase x, ∑ v ∈ A.erase x, dist u v ^ 2) +
        (∑ u ∈ A.erase x, dist u x^2) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    exact (Finset.sum_erase_add A (fun v => dist u v ^ 2) hx).symm
  have h3 : (∑ u ∈ A.erase x, dist u x ^ 2) = ∑ v ∈ A, dist x v ^ 2 := by
    have hh := Finset.sum_erase_add A (fun u => dist u x ^ 2) hx
    simp at hh
    rw [hh]
    exact Finset.sum_congr rfl (fun u hu => by rw [dist_comm u x])
  rw [h2,h3] at h1
  linarith

private theorem energy_similar_diameter (A S T : Finset ℝ²) (p q : ℝ²)
    (hST : Erdos91.DilationEquivSimilar S T) (hSA : S⊆A) (hTA : T⊆A)
    (hpS : p∈S) (hqS : q∈S) (hpT : p∈T) (hqT : q∈T)
    (hpq : p≠q) (hmax : ∀ x∈A, ∀ y∈A, dist x y ≤ dist p q) :
    (∑ x ∈ S, ∑ y ∈ S, dist x y^2) = ∑ x ∈ T, ∑ y ∈ T, dist x y^2 := by
  classical
  obtain ⟨f,hf⟩ := hST
  have hfin : S.image f = T := by
    apply Finset.coe_injective
    simpa [Finset.coe_image] using hf
  have hfmem (x) (hx : x∈S) : f x∈T := by rw [←hfin]; exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
  have h1 := hmax (f p) (hTA (hfmem p hpS)) (f q) (hTA (hfmem q hqS))
  rw [Dilation.dist_eq] at h1
  rw [←hfin] at hpT hqT
  obtain ⟨u,hu,he1⟩ := Finset.mem_image.mp hpT
  obtain ⟨v,hv,he2⟩ := Finset.mem_image.mp hqT
  have h2 := hmax u (hSA hu) v (hSA hv)
  have h3 := Dilation.dist_eq f u v
  rw [he1,he2] at h3
  have hd : 0<dist p q := dist_pos.mpr hpq
  have hpos : 0 < (Dilation.ratio f : ℝ) := by exact_mod_cast Dilation.ratio_pos f
  have hratio : (Dilation.ratio f : ℝ)=1 := by
    have hu : (Dilation.ratio f : ℝ)≤1 := by nlinarith
    have hl : 1≤(Dilation.ratio f : ℝ) := by nlinarith [mul_le_mul_of_nonneg_left h2 hpos.le]
    exact le_antisymm hu hl
  rw [←hfin,Finset.sum_image f.injective.injOn]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_image f.injective.injOn]
  apply Finset.sum_congr rfl
  intro y hy
  rw [Dilation.dist_eq,hratio,one_mul]

private theorem sum_sq (A : Finset ℝ²) (b : ℝ²→ℝ) (a : ℝ) :
    (∑ y ∈ A, (a-b y)^2) = (A.card:ℝ)*a^2 - 2*a*(∑ y ∈ A,b y) + ∑ y ∈ A,(b y)^2 := by
  calc
    _ = ∑ y ∈ A, (a^2-2*a*b y+(b y)^2) := Finset.sum_congr rfl (fun y hy => by ring)
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,←Finset.mul_sum,nsmul_eq_mul]

private theorem dist_sq_formula (x y : ℝ²) :
    dist x y^2=(x 0-y 0)^2+(x 1-y 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private theorem energy_centroid (A : Finset ℝ²) (hA : A.Nonempty) :
    ∃ c : ℝ², ∀ x y : ℝ²,
      (∑ z ∈ A, dist x z^2) = (∑ z ∈ A, dist y z^2) → dist x c = dist y c := by
  let c : ℝ² := !₂[(∑ z ∈ A,z 0)/(A.card:ℝ),(∑ z ∈ A,z 1)/(A.card:ℝ)]
  have hn : 0 < (A.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
  have h0 : (A.card:ℝ)*c 0 = ∑ z ∈ A,z 0 := by
    simp [c,hn.ne',mul_div_cancel₀]
  have h1 : (A.card:ℝ)*c 1 = ∑ z ∈ A,z 1 := by
    simp [c,hn.ne',mul_div_cancel₀]
  have identity (x : ℝ²) : (∑ z ∈ A, dist x z^2) =
      (A.card:ℝ)*dist x c^2 +
      (∑ z ∈ A, (z 0)^2) + (∑ z ∈ A, (z 1)^2) -
      (A.card:ℝ)*((c 0)^2+(c 1)^2) := by
    simp_rw [dist_sq_formula]
    rw [Finset.sum_add_distrib,sum_sq,sum_sq,←h0,←h1]
    ring
  refine ⟨c,?_⟩
  intro x y h
  rw [identity x,identity y] at h
  have hsq : dist x c^2 = dist y c^2 := by
    have hh : (A.card:ℝ)*(dist x c^2-dist y c^2)=0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hn.ne')
  nlinarith [dist_nonneg (x:=x) (y:=c),dist_nonneg (x:=y) (y:=c)]


private theorem circle_count (A B : Finset ℝ²) (hBA : B⊆A) (c : ℝ²) (r : ℝ)
    (hcircle : ∀ x∈B, dist x c=r) :
    B.card-1 ≤ 2*distinctDistances A := by
  classical
  by_cases hB : B.card≤1
  · omega
  obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp (by omega : 1<B.card)
  have he : ∃ x∈B, x≠c := by
    by_cases h : u=c
    · exact ⟨v,hv,by intro hh; exact huv (h.trans hh.symm)⟩
    · exact ⟨u,hu,h⟩
  obtain ⟨x,hx,hxc⟩ := he
  have hcard : (B.erase x).card ≤ 2*(distanceSet A).card := by
    apply Finset.card_le_mul_card_image_of_maps_to (f:=fun y => dist y x)
    · intro y hy
      unfold distanceSet
      obtain ⟨hyx,hyB⟩ := Finset.mem_erase.mp hy
      exact Finset.mem_image.mpr ⟨(y,x),Finset.mem_offDiag.mpr ⟨hBA hyB,hBA hx,hyx⟩,rfl⟩
    · intro d hd
      let C := (B.erase x).filter (fun y => dist y x=d)
      change C.card≤2
      by_cases hc : C.card≤1
      · omega
      obtain ⟨p,hp,q,hq,hpq⟩ := Finset.one_lt_card.mp (by omega : 1<C.card)
      have hP (z : ℝ²) (hz : z∈C) : dist z c=r ∧ dist z x=d := by
        exact ⟨hcircle z (Finset.mem_of_mem_erase (Finset.mem_filter.mp hz).1),
          (Finset.mem_filter.mp hz).2⟩
      have hsub : C⊆{p,q} := by
        intro z hz
        have h := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
          (V:=ℝ²) (by simp) (Ne.symm hxc) hpq
          (hP p hp).1 (hP q hq).1 (hP z hz).1
          (hP p hp).2 (hP q hq).2 (hP z hz).2
        simpa using h
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  rw [Finset.card_erase_of_mem hx] at hcard
  exact hcard

private theorem plateau_unique_lower (n : ℕ) (hn : 3≤n)
    (h : UniqueMinimizer n)
    (he : minimalDistinctDistances ℝ² (n+1) = minimalDistinctDistances ℝ² n) :
    n-2 ≤ 2*minimalDistinctDistances ℝ² n := by
  classical
  obtain ⟨A,hA⟩ := exists_optimal (n+1)
  have hAn : A.Nonempty := Finset.card_pos.mp (by rw [hA.1]; omega)
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (by rw [hA.1]; omega)
  have hpne : (A×ˢA).Nonempty := ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩⟩
  obtain ⟨⟨p,q⟩,hpq,hmax⟩ := Finset.exists_max_image (A×ˢA)
    (fun ab => dist ab.1 ab.2) hpne
  have hmax' (x : ℝ²) (hx : x∈A) (y : ℝ²) (hy : y∈A) : dist x y ≤ dist p q :=
    hmax (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩)
  obtain ⟨hp,hq⟩ := Finset.mem_product.mp hpq
  have hpqn : p≠q := by
    intro e
    have hh := hmax' a ha b hb
    rw [e,dist_self] at hh
    exact (not_le_of_gt (dist_pos.mpr hab)) hh
  let B := (A.erase p).erase q
  have hB : B⊆A := (Finset.erase_subset q (A.erase p)).trans (Finset.erase_subset p A)
  have hBc : B.card=n-1 := by
    dsimp [B]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hpqn,hq⟩),
      Finset.card_erase_of_mem hp,hA.1]
    omega
  have hBne : B.Nonempty := Finset.card_pos.mp (by rw [hBc]; omega)
  obtain ⟨c,hc⟩ := energy_centroid A hAn
  obtain ⟨x0,hx0⟩ := hBne
  have heq (x : ℝ²) (hx : x∈B) : dist x c=dist x0 c := by
    apply hc
    have has : x∈A := hB hx
    have h0s : x0∈A := hB hx0
    have hxq : x≠q := (Finset.mem_erase.mp hx).1
    have hxp : x≠p := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hx0q : x0≠q := (Finset.mem_erase.mp hx0).1
    have hx0p : x0≠p := (Finset.mem_erase.mp (Finset.mem_erase.mp hx0).2).1
    have hh := energy_similar_diameter A (A.erase x) (A.erase x0) p q
      (h (A.erase x) (A.erase x0) (optimal_erase A n hA he has)
        (optimal_erase A n hA he h0s))
      (Finset.erase_subset _ _) (Finset.erase_subset _ _)
      (Finset.mem_erase.mpr ⟨Ne.symm hxp,hp⟩) (Finset.mem_erase.mpr ⟨Ne.symm hxq,hq⟩)
      (Finset.mem_erase.mpr ⟨Ne.symm hx0p,hp⟩) (Finset.mem_erase.mpr ⟨Ne.symm hx0q,hq⟩)
      hpqn hmax'
    have h1 := energy_erase A x has
    have h2 := energy_erase A x0 h0s
    linarith
  have hl := circle_count A B hB c (dist x0 c) heq
  rw [hBc,hA.2,he] at hl
  omega
private theorem minimum_succ_mono (n : ℕ) :
    minimalDistinctDistances ℝ² n ≤ minimalDistinctDistances ℝ² (n+1) := by
  classical
  obtain ⟨A,hA⟩ := exists_optimal (n+1)
  have hne : A.Nonempty := Finset.card_pos.mp (by rw [hA.1]; omega)
  obtain ⟨x,hx⟩ := hne
  have hc : (A.erase x).card=n := by rw [Finset.card_erase_of_mem hx,hA.1]; omega
  rw [←hA.2]
  exact (min_le hc).trans (count_mono (Finset.erase_subset _ _))

def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, 2*minimalDistinctDistances ℝ² n < n-2

def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, minimalDistinctDistances ℝ² n < minimalDistinctDistances ℝ² (n+1) →
    ¬ UniqueMinimizer n

theorem main : H1 → H2 → type_of% @Erdos91.erdos_91 := by
  intro h1 h2
  have hthree : ∀ᶠ n : ℕ in atTop, 3 ≤ n := eventually_ge_atTop 3
  filter_upwards [h1,h2,hthree] with n hsmall hjump hn
  by_cases h : minimalDistinctDistances ℝ² n = minimalDistinctDistances ℝ² (n+1)
  · intro hu
    have hl := plateau_unique_lower n hn hu h.symm
    omega
  · exact hjump (lt_of_le_of_ne (minimum_succ_mono n) h)

end OMA.R_Erdos91_erdos_91_R3
