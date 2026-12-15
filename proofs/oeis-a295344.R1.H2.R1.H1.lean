import OMAReductions.R_oeis_a295344_R1_H2_R1

/-!
## A bounded rational center for the entire chord score

The center runs along the perpendicular bisector of the chord. Rather
than approximate the original circle, shrink the circle through the
two endpoints. Each site imposes just one linear constraint on the
offset. The smallest admissible nonnegative offset is zero or an exact
ratio at a third site. All computations below use integer coordinates.
-/

namespace ChordOffset

open Finset

private def score (D F K C : ℤ) : Prop :=
  if 0 ≤ C then K ≤ 0 ∨ K^2*D ≤ C^2*F else K ≤ 0 ∧ C^2*F ≤ K^2*D

/-- Select the last lower bound. Negative cross products only impose upper bounds. -/
private theorem selectOffset {ι : Type} (S : Finset ι) (K C : ι → ℤ)
    (D F B : ℤ) (hd : 0 < D) (hf : 0 ≤ F) (hb : 1 ≤ B)
    (bounds : ∀ i ∈ S, C i ≤ B)
    (good : ∀ i ∈ S, score D F (K i) (C i)) :
    ∃ a q : ℤ, 0 ≤ a ∧ 0 < q ∧ q ≤ B ∧ a^2*D ≤ q^2*F ∧
      ∀ i ∈ S, K i*q ≤ C i*a := by
  let T := S.filter fun i => 0 < K i
  have pos (i) (hi : i ∈ T) : 0 < C i ∧ K i ^ 2 * D ≤ C i ^ 2 * F := by
    obtain ⟨hs,hk⟩ := mem_filter.mp hi
    have hg := good i hs
    unfold score at hg
    split_ifs at hg with hc
    · have h := hg.resolve_left hk.not_ge
      refine ⟨lt_of_le_of_ne hc ?_,h⟩
      intro he
      rw [← he, zero_pow (by decide : 2 ≠ 0), zero_mul] at h
      exact (mul_pos (pow_pos hk 2) hd).not_ge h
    · exact (hk.not_ge hg.1).elim
  by_cases ht : T.Nonempty
  · obtain ⟨j,hj,hmax⟩ := T.exists_max_image (fun i => (K i : ℚ) / C i) ht
    obtain ⟨sj,kj⟩ := mem_filter.mp hj
    obtain ⟨cj,upper⟩ := pos j hj
    refine ⟨K j,C j,kj.le,cj,bounds _ sj,upper,?_⟩
    intro i hi
    by_cases h : 0 < K i
    · have hti : i ∈ T := mem_filter.mpr ⟨hi,h⟩
      have hh := (div_le_div_iff₀ (by exact_mod_cast (pos i hti).1 : 0 < (C i : ℚ))
        (by exact_mod_cast cj : 0 < (C j : ℚ))).mp (hmax i hti)
      rw [mul_comm (C i)]
      exact_mod_cast hh
    by_cases hci : 0 ≤ C i
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) cj.le).trans (mul_nonneg hci kj.le)
    have hg := good i hi
    rw [score, if_neg hci] at hg
    have hs : (C i * K j)^2 ≤ (K i * C j)^2 := by
      apply le_of_mul_le_mul_right _ hd
      calc
        _ = C i ^ 2 * (K j ^ 2 * D) := by ring
        _ ≤ C i ^ 2 * (C j ^ 2 * F) := mul_le_mul_of_nonneg_left upper (sq_nonneg _)
        _ = C j ^ 2 * (C i ^ 2 * F) := by ring
        _ ≤ C j ^ 2 * (K i ^ 2 * D) := mul_le_mul_of_nonneg_left hg.2 (sq_nonneg _)
        _ = _ := by ring
    have neg := mul_nonpos_of_nonpos_of_nonneg hg.1 cj.le
    nlinarith only [hs,neg]
  · refine ⟨0,1,le_rfl,by decide,hb,by simpa using hf,?_⟩
    intro i hi
    have hk : ¬ 0 < K i := fun h => ht ⟨i,mem_filter.mpr ⟨hi,h⟩⟩
    simpa using le_of_not_gt hk

/-- Put a single scaled coordinate into the half-open strip [nd,(n+1)d). -/
private theorem move (n d x : ℤ) (hn : 1 ≤ n) (hd : 0 < d) :
    ∃ j : ℤ, ∃ u : ℕ, (u : ℤ) = x + d*j ∧ n*d ≤ u ∧ (u:ℤ) < (n+1)*d ∧
      (u:ℤ) ≤ 2*n*d := by
  have hm := Int.emod_nonneg x hd.ne'
  have hl := Int.emod_lt_of_pos x hd
  refine ⟨n - x/d,(n*d + x%d).toNat,?_⟩
  rw [Int.toNat_of_nonneg (add_nonneg (mul_nonneg (by omega) hd.le) hm)]
  refine ⟨?_,by linarith, by linarith, ?_⟩
  · linear_combination Int.emod_add_mul_ediv x d
  · nlinarith only [hl, mul_nonneg (sub_nonneg.mpr hn) hd.le]

private theorem coord {n d u x : ℤ} (hn : 0 ≤ n) (hd : 0 < d)
    (lo : n*d ≤ u) (hi : u < (n+1)*d) (h : (d*x-u)^2 ≤ (n*d)^2) :
    0 ≤ x ∧ x ≤ 2*n := by
  have hnd := mul_nonneg hn hd.le
  have l : -(n*d) ≤ d*x-u := by nlinarith only [h,hnd]
  have r : d*x-u ≤ n*d := by nlinarith only [h,hnd]
  constructor
  · apply le_of_mul_le_mul_left _ hd
    linarith
  · have hlt : x < 2*n+1 := by
      apply lt_of_mul_lt_mul_left _ hd.le
      linarith
    omega

/-- Clear the equation of the circle with the smaller offset. -/
private theorem inDisk (x y b c n a q : ℤ) (hq : 0 < q)
    (ht : a^2*(b^2+c^2) ≤ q^2*(4*n^2-(b^2+c^2)))
    (hs : (x^2+y^2-x*b-y*c)*q ≤ (b*y-c*x)*a) :
    (2*q*x-(b*q-c*a))^2 + (2*q*y-(c*q+b*a))^2 ≤ (n*(2*q))^2 := by
  linear_combination ht + 4*q*hs

end ChordOffset

open ChordOffset in
theorem OMA.solution : OMA.R_oeis_a295344_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a295344_R1_H2_R1.H1
  intro good V chords n hn e he
  obtain ⟨heV,hd,hle⟩ := Finset.mem_filter.mp he
  let S := (V n).filter (good n e)
  let D := e.1^2+e.2^2
  let F := 4*(n:ℤ)^2-D
  let K (z : ℤ × ℤ) := z.1^2+z.2^2-z.1*e.1-z.2*e.2
  let C (z : ℤ × ℤ) := e.1*z.2-e.2*z.1
  let B := 8*(n:ℤ)^2 + 1
  have hn' : 1 ≤ (n:ℤ) := by exact_mod_cast hn
  have hB : 1 ≤ B := by unfold B; nlinarith [sq_nonneg (n:ℤ)]
  have bound (z) (hz : z ∈ S) : C z ≤ B := by
    have hzV := (Finset.mem_filter.mp hz).1
    obtain ⟨el,er⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp heV).1
    obtain ⟨fl,fr⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp heV).2
    obtain ⟨xl,xr⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hzV).1
    obtain ⟨yl,yr⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hzV).2
    unfold C B
    nlinarith only [
      mul_nonneg (sub_nonneg.mpr el) (sub_nonneg.mpr yr),
      mul_nonneg (sub_nonneg.mpr er) (sub_nonneg.mpr yl),
      mul_nonneg (sub_nonneg.mpr fl) (sub_nonneg.mpr xl),
      mul_nonneg (sub_nonneg.mpr fr) (sub_nonneg.mpr xr)]
  obtain ⟨a,q,_,hq,qB,ht,hs⟩ :=
    selectOffset S K C D F B hd (sub_nonneg.mpr hle) hB bound
      (fun _ hz => (Finset.mem_filter.mp hz).2)
  let d := 2*q
  have dpos : 0 < d := by unfold d; omega
  have dmax : d ≤ 16*(n:ℤ)^2+2 := by unfold d; unfold B at qB; linarith
  obtain ⟨i,u,eu,lu,hu,bu⟩ := move n d (e.1*q-e.2*a) hn' dpos
  obtain ⟨j,v,ev,lv,hv,bv⟩ := move n d (e.2*q+e.1*a) hn' dpos
  refine ⟨(i,j),d.toNat,u,v,by omega,?_,?_,?_,?_⟩
  · have h : (d.toNat:ℤ) ≤ 16*(n:ℤ)^2+2 := by rwa [Int.toNat_of_nonneg dpos.le]
    exact_mod_cast h
  · have h : (u:ℤ) ≤ 2*n*(d.toNat:ℤ) := by rwa [Int.toNat_of_nonneg dpos.le]
    exact_mod_cast h
  · have h : (v:ℤ) ≤ 2*n*(d.toNat:ℤ) := by rwa [Int.toNat_of_nonneg dpos.le]
    exact_mod_cast h
  intro z hz p
  have hit : (d*p.1-u)^2+(d*p.2-v)^2 ≤ ((n:ℤ)*d)^2 := by
    have hx : d*p.1-u = d*z.1-(e.1*q-e.2*a) := by
      change d*(z.1+i)-u = _
      rw [eu]; ring
    have hy : d*p.2-v = d*z.2-(e.2*q+e.1*a) := by
      change d*(z.2+j)-v = _
      rw [ev]; ring
    rw [hx,hy]
    exact inDisk z.1 z.2 e.1 e.2 n a q hq ht (hs z hz)
  obtain ⟨x0,x1⟩ := coord (Int.natCast_nonneg n) dpos lu hu
    ((le_add_of_nonneg_right (sq_nonneg _)).trans hit)
  obtain ⟨y0,y1⟩ := coord (Int.natCast_nonneg n) dpos lv hv
    ((le_add_of_nonneg_left (sq_nonneg _)).trans hit)
  exact ⟨⟨x0,x1,y0,y1⟩,by rwa [Int.toNat_of_nonneg dpos.le]⟩
