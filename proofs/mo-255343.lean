import OMAStatements.S_mo_255343
import Mathlib

open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace
open Filter Finset Matrix Set Unitary
namespace OMA.Aux255343
lemma rounded {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (ha : A.PosSemidef) (hb : (1-A).PosSemidef) :
    ∃ z : ℤ, |A.trace.re-z| ≤ 2*(A-A*A).trace.re := by
  classical
  let e := ha.1.eigenvalues
  let U := ha.1.eigenvectorUnitary
  let d : ι → ℂ := fun i => e i
  let φ := conjStarAlgAut ℂ (Matrix ι ι ℂ) U
  have hA : A = φ (diagonal d) := ha.1.spectral_theorem
  have hB : 1-A = φ (diagonal (fun i => 1-d i)) := by
    rw [hA,show diagonal (fun i => 1-d i) = 1-diagonal d by
      ext i j;simp [diagonal_apply, Matrix.one_apply];split_ifs <;> simp_all,map_sub,map_one]
  have upper (i : ι) : e i ≤ 1 := by
    rw [hB] at hb
    have hd : (diagonal (fun i => 1-d i)).PosSemidef := by
      simpa [φ,conjStarAlgAut_apply,isUnit_coe.posSemidef_star_right_conjugate_iff] using hb
    have hi := (posSemidef_diagonal_iff.mp hd) i
    exact sub_nonneg.mp (by simpa [d] using (Complex.nonneg_iff.mp hi).1)
  have tr (f : ι → ℂ) : (φ (diagonal f)).trace = ∑ i, f i := by
    simp [φ,conjStarAlgAut_apply,trace_mul_cycle,coe_star_mul_self]
  have hV : A-A*A = φ (diagonal (fun i => d i-d i*d i)) := by
    rw [hA,← map_mul,← map_sub,diagonal_mul_diagonal];congr 1;ext i j
    simp [diagonal_apply];split_ifs <;> simp_all
  let z : ι → ℤ := fun i => if e i ≤ 1/2 then 0 else 1
  refine ⟨∑ i, z i, ?_⟩
  rw [hV,hA,tr,tr,Complex.re_sum,Complex.re_sum,Int.cast_sum,← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  have hl := ha.eigenvalues_nonneg i
  change 0 ≤ e i at hl
  have hu := upper i
  simp only [d,Complex.ofReal_re,← Complex.ofReal_mul,← Complex.ofReal_sub]
  dsimp [z]
  split_ifs with h
  · simp [abs_of_nonneg hl];nlinarith [mul_nonneg hl (show 0 ≤ 1-2*e i by linarith)]
  · simp [abs_of_nonpos (sub_nonpos.mpr hu)];nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 2*e i-1 by linarith)]

noncomputable abbrev Space := lp (fun _ : ℤ => ℂ) 2
lemma mem_two {f : ℤ → ℂ} (h : Summable fun i => ‖f i‖^2) : Memℓp f 2 := by
  apply (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).2
  simpa using h

set_option maxHeartbeats 1000000 in
lemma basis {a : ℤ → ℂ} (ha : Summable fun i => ‖a i‖^2)
    (hc : ∀ k : ℤ, ∑' n : ℤ, a n * conj (a (n+k)) = if k=0 then 1 else 0) :
    ∃ b : HilbertBasis ℤ ℂ Space, ∀ i k, b i k = a (i+k) := by
  classical
  have hs (i : ℤ) : Summable fun k => ‖a (i+k)‖^2 :=
    (Equiv.addLeft i).summable_iff.mpr ha
  let v (i : ℤ) : Space := ⟨_,mem_two (hs i)⟩
  have corr (i j : ℤ) : ∑' k, a (j+k)*conj (a (i+k)) = if i=j then 1 else 0 := by
    have h := (Equiv.addLeft j).tsum_eq (fun n => a n*conj (a (n+(i-j))))
    change (∑' k, a (j+k)*conj (a (j+k+(i-j)))) = _ at h
    simp only [show ∀ k : ℤ, j+k+(i-j)=i+k by intro k;ring] at h
    rw [h,hc];simp [sub_eq_zero]
  have ho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite];intro i j;rw [lp.inner_eq_tsum]
    simpa only [v,RCLike.inner_apply] using corr i j
  let K := (Submodule.span ℂ (Set.range v)).topologicalClosure
  have single_mem (i : ℤ) : lp.single (E := fun _ : ℤ => ℂ) 2 i 1 ∈ K := by
    let w : Space := ⟨fun k => conj (a (i+k)),mem_two (by simpa using hs i)⟩
    let y := ho.orthogonalFamily.linearIsometry w
    have hy : HasSum (fun k => w k • v k) y := ho.orthogonalFamily.hasSum_linearIsometry w
    have hyi : y = lp.single 2 i 1 := by
      ext j
      have hh := ((lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 j).hasSum hy).tsum_eq
      change (∑' k, conj (a (i+k)) * a (k+j)) = y j at hh
      rw [← hh,lp.single_apply,Pi.single_apply]
      simpa only [add_comm _ j,mul_comm (conj _),eq_comm] using corr i j
    rw [← hyi]
    apply mem_closure_of_tendsto hy
    apply Eventually.of_forall;intro s
    apply (Submodule.span ℂ (Set.range v)).sum_mem;intro k _
    exact (Submodule.span ℂ (Set.range v)).smul_mem _ (Submodule.subset_span ⟨k,rfl⟩)
  have hd : ⊤ ≤ K := by
    intro x _
    apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) x)
    apply Eventually.of_forall;intro s;apply Submodule.sum_mem;intro i _
    simpa [← lp.single_smul] using K.smul_mem (x i) (single_mem i)
  refine ⟨HilbertBasis.mk ho hd,?_⟩
  intro i k;rw [HilbertBasis.coe_mk]

lemma section_limit {d : ℤ → ℝ} {p : ℤ → ℤ} {v : ℤ → ℤ → ℝ}
    (hv : ∀ i j, 0 ≤ v i j) (hh : ∀ i, HasSum (v i) (d i))
    (hd : ∀ i, v i i = (d i)^2) (hb : ∀ i, d i-(d i)^2 ≤ |d i-(p i : ℝ)|)
    (hs : Summable fun i => d i - (p i : ℝ))
    (hr : ∀ s : Finset ℤ, ∃ z : ℤ, |(∑ i ∈ s, d i)-(z : ℝ)| ≤
      2 * ∑ i ∈ s, (d i - ∑ j ∈ s, v i j)) :
    ∃ z : ℤ, HasSum (fun i => d i-(p i : ℝ)) (z : ℝ) := by
  classical
  let f (s : Finset ℤ) (i : ℤ) := if i ∈ s then d i-∑ j ∈ s,v i j else 0
  have hf : Tendsto (fun s : Finset ℤ => ∑ i ∈ s,(d i-∑ j ∈ s,v i j)) atTop (nhds 0) := by
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := f) (g := fun _ => (0:ℝ)) hs.abs
    have lim (i : ℤ) : Tendsto (f · i) atTop (nhds 0) := by
      apply Tendsto.congr' _ (show Tendsto (fun s : Finset ℤ => d i-∑ j ∈ s,v i j) atTop (nhds 0) by
        simpa using (tendsto_const_nhds (x := d i)).sub (hh i))
      filter_upwards [eventually_ge_atTop ({i}:Finset ℤ)] with s hs'
      simp [f,show i ∈ s from hs' (by simp)]
    have bound (s : Finset ℤ) (i : ℤ) : ‖f s i‖ ≤ |d i-(p i : ℝ)| := by
      by_cases h : i ∈ s
      · have h₁ := (hh i).summable.sum_le_tsum s (fun j _ => hv i j)
        rw [(hh i).tsum_eq] at h₁
        have h₂ := single_le_sum (f := v i) (fun j _ => hv i j) h
        rw [hd] at h₂
        simpa [f,h,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h₁)] using
          (show d i-∑ j ∈ s,v i j ≤ |d i-(p i : ℝ)| by linarith [hb i])
      · simp [f,h]
    have hfin (s : Finset ℤ) : ∑' i, f s i = ∑ i ∈ s,(d i-∑ j ∈ s,v i j) := by
      rw [tsum_eq_sum (s := s) (fun i hi => by simp [f,hi])]
      apply sum_congr rfl;intro i hi;simp [f,hi]
    simpa [hfin] using h lim (Eventually.of_forall bound)
  choose z hz using hr
  let Z (s : Finset ℤ) := z s - ∑ i ∈ s, p i
  have hz' (s : Finset ℤ) : |(∑ i ∈ s,(d i-(p i : ℝ)))-(Z s : ℝ)| ≤
      2*∑ i ∈ s,(d i-∑ j ∈ s,v i j) := by
    simpa [Z,Int.cast_sub,Int.cast_sum,sum_sub_distrib] using hz s
  have err : Tendsto (fun s : Finset ℤ => (∑ i ∈ s,(d i-(p i : ℝ)))-(Z s : ℝ)) atTop (nhds 0) := by
    apply squeeze_zero_norm' (Eventually.of_forall hz')
    simpa using hf.const_mul 2
  have lim := Tendsto.sub hs.hasSum err
  have zlim : Tendsto (fun s : Finset ℤ => (Z s : ℝ)) atTop (nhds (∑' i,(d i-(p i : ℝ)))) := by
    simpa [HasSum] using lim
  obtain ⟨z,hz⟩ := Real.isClosed_range_intCast.mem_of_tendsto zlim (Eventually.of_forall fun s => Set.mem_range_self (Z s))
  exact ⟨z,hz ▸ hs.hasSum⟩

noncomputable def tail (w : ℤ → ℝ) (i : ℤ) := ∑' n, if i ≤ n then w n else 0
def base (i : ℤ) : ℤ := if i ≤ 0 then 1 else 0

lemma tail_sum {w : ℤ → ℝ} (hw : ∀ n, 0 ≤ w n) (hs : HasSum w 1)
    (hw' : Summable fun n : ℤ => |(n : ℝ)| * w n) :
    HasSum (fun i => tail w i - (base i : ℝ)) (∑' n : ℤ,(n : ℝ)*w n) := by
  classical
  let t (n : ℤ) := Finset.Ioc (min n 0) (max n 0)
  let c (n : ℤ) := if 0 ≤ n then w n else -w n
  let g (p : ℤ × ℤ) := if p.2 ∈ t p.1 then c p.1 else 0
  have hc (n : ℤ) : ‖c n‖ = w n := by dsimp [c];split <;> simp [Real.norm_eq_abs,abs_of_nonneg (hw n)]
  have hf {f : ℤ → ℝ} (n : ℤ) (u : ℝ) (h : ∀ i, f i = if i ∈ t n then u else 0) :
      HasSum f (((t n).card : ℝ)*u) := by
    convert hasSum_sum_of_ne_finset_zero (L := .unconditional ℤ) (s := t n) (f := f) (fun i hi => by rw [h,if_neg hi]) using 1
    simp +contextual [h]
  have ct (n : ℤ) : ((t n).card : ℝ) = |(n : ℝ)| := by
    have h := Int.card_Ioc_of_le _ _ (min_le_max : min n 0 ≤ max n 0)
    change ((t n).card : ℤ) = _ at h
    rcases le_total n 0 with hn|hn <;> simp [min_eq_left,min_eq_right,max_eq_left,max_eq_right,hn] at h
    · rw [abs_of_nonpos (by exact_mod_cast hn)];exact_mod_cast h
    · rw [abs_of_nonneg (by exact_mod_cast hn)];exact_mod_cast h
  have hgn (n : ℤ) : HasSum (fun i => ‖g (n,i)‖) (|(n : ℝ)| *w n) := by
    rw [← ct];apply hf;intro i;by_cases hi : i ∈ t n <;> simp [g,hi,hc]
  have hgs (n : ℤ) : HasSum (fun i => g (n,i)) ((n : ℝ)*w n) := by
    have h := hf n (c n) (f := fun i => g (n,i)) (fun _ => rfl)
    rw [ct] at h;by_cases hn : 0 ≤ n
    · simpa [c,hn,abs_of_nonneg (show 0 ≤ (n : ℝ) by exact_mod_cast hn)] using h
    · simpa [c,hn,abs_of_nonpos (show (n : ℝ) ≤ 0 by exact_mod_cast (le_of_not_ge hn))] using h
  have hg : Summable g := by
    apply Summable.of_norm
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).2
    exact ⟨fun n => (hgn n).summable,hw'.congr fun n => (hgn n).tsum_eq.symm⟩
  have row (i : ℤ) : HasSum (fun n => g (n,i)) (tail w i - (base i : ℝ)) := by
    have hi : Summable (fun n => if i ≤ n then w n else 0) :=
      Summable.of_nonneg_of_le (fun n => by split_ifs <;> simp [hw]) (fun n => by split_ifs <;> simp [hw]) hs.summable
    by_cases hi0 : i ≤ 0
    · have he (n : ℤ) : g (n,i) = (if i ≤ n then w n else 0) - w n := by
        simp only [g,c,t,Finset.mem_Ioc];split_ifs <;> first | rfl | (exfalso;omega) | ring
      simpa only [he,base,if_pos hi0,Int.cast_one,tail] using hi.hasSum.sub hs
    · have he (n : ℤ) : g (n,i) = if i ≤ n then w n else 0 := by
        simp only [g,c,t,Finset.mem_Ioc];split_ifs <;> first | rfl | (exfalso;omega)
      simpa only [he,base,if_neg hi0,Int.cast_zero,sub_zero,tail] using hi.hasSum
  have H := hg.prod_symm.hasSum.prod_fiberwise row
  have hswap : ∑' b : ℤ × ℤ,g b.swap = ∑' b,g b := (Equiv.prodComm ℤ ℤ).tsum_eq g
  rw [(hg.hasSum.prod_fiberwise hgs).tsum_eq,← hswap]
  exact H

noncomputable def cut (v : Space) : Space :=
  ⟨fun k => if 0 ≤ k then v k else 0, mem_two (by
    have hh := v.2.summable (by norm_num : 0 < (2 : ENNReal).toReal)
    have h : Summable fun k => ‖v k‖^2 := by simpa using hh
    refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) ?_ h
    intro i;split_ifs <;> simp)⟩

lemma cut_inner (u v : Space) : inner ℂ (cut u) (cut v) = inner ℂ u (cut v) := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum];apply tsum_congr;intro k
  by_cases hk : 0 ≤ k <;> simp [cut,hk]

lemma split_inner (u v : Space) : inner ℂ (u-cut u) (v-cut v) =
    inner ℂ u v - inner ℂ (cut u) (cut v) := by
  have h : inner ℂ (cut u) v = inner ℂ (cut u) (cut v) := by
    rw [← inner_conj_symm,← cut_inner,inner_conj_symm]
  rw [inner_sub_left,inner_sub_right,inner_sub_right,← cut_inner,h];ring

lemma gram_round (b : HilbertBasis ℤ ℂ Space) (s : Finset ℤ) :
    ∃ z : ℤ, |(∑ i ∈ s,‖cut (b i)‖^2)-(z : ℝ)| ≤
      2*∑ i ∈ s,(‖cut (b i)‖^2-∑ j ∈ s,‖inner ℂ (cut (b i)) (cut (b j))‖^2) := by
  classical
  let u (i : s) := cut (b i)
  let A := gram ℂ u
  have hcomp : 1-A = gram ℂ (fun i : s => b i-u i) := by
    ext i j
    simp only [Matrix.sub_apply,Matrix.gram_apply,u,split_inner,Matrix.one_apply]
    rw [orthonormal_iff_ite.mp b.orthonormal]
    change (if i = j then (1:ℂ) else 0)-inner ℂ (cut (b i)) (cut (b j)) = (if (i:ℤ) = (j:ℤ) then 1 else 0)-_
    by_cases h : i = j <;> simp [h,Subtype.ext_iff.mp,show ((i:ℤ) = (j:ℤ)) ↔ i = j from Subtype.val_injective.eq_iff]
  obtain ⟨z,hz⟩ := rounded A (posSemidef_gram _ _) (hcomp ▸ posSemidef_gram _ _)
  have hmul (i j : s) : (A i j*A j i).re = ‖inner ℂ (u i) (u j)‖^2 := by
    change (inner ℂ (u i) (u j)*inner ℂ (u j) (u i)).re = _
    have hh : inner ℂ (u j) (u i) = conj (inner ℂ (u i) (u j)) := (inner_conj_symm _ _).symm
    rw [hh,Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re]
  have hd (i : s) : (A i i).re = ‖u i‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) (u i)).symm
  refine ⟨z,?_⟩
  let D (i : ℤ) := ‖cut (b i)‖^2
  let V (i j : ℤ) := ‖inner ℂ (cut (b i)) (cut (b j))‖^2
  change |(∑ i ∈ s,D i)-(z:ℝ)| ≤ 2*∑ i ∈ s,(D i-∑ j ∈ s,V i j)
  rw [← sum_coe_sort s D,← sum_coe_sort s (fun i => D i-∑ j ∈ s,V i j)]
  simp_rw [← sum_coe_sort s (V _)]
  simpa only [D,V,Matrix.trace,Matrix.diag_apply,Complex.re_sum,Matrix.sub_apply,Complex.sub_re,
    Matrix.mul_apply,hmul,hd,u,Finset.sum_coe_sort] using hz

end OMA.Aux255343
open OMA.Aux255343

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_255343.main := by
  classical
  intro a ha hc
  let w (n : ℤ) := ‖a n‖^2
  have hw (n : ℤ) : 0 ≤ w n := sq_nonneg _
  have hs : Summable w := by
    apply ha.of_norm_bounded_eventually
    filter_upwards [eventually_cofinite_ne (0:ℤ)] with n hn
    have hZ : (1:ℤ) ≤ |n| := by
      rcases le_total 0 n with h|h
      · rw [abs_of_nonneg h];omega
      · rw [abs_of_nonpos h];omega
    have h : 1 ≤ |(n : ℝ)| := by exact_mod_cast hZ
    simpa [w,Real.norm_eq_abs,abs_of_nonneg (hw n)] using
      (le_mul_of_one_le_left (hw n) h)
  obtain ⟨b,hb⟩ := basis hs hc
  have normsum (x : Space) : HasSum (fun k => ‖x k‖^2) (‖x‖^2) := by
    simpa using lp.hasSum_norm (by norm_num : 0 < (2:ENNReal).toReal) x
  have h1 : HasSum w 1 := by simpa [w,hb,b.orthonormal.1 0] using normsum (b 0)
  let u (i : ℤ) := cut (b i)
  let d (i : ℤ) := ‖u i‖^2
  let v (i j : ℤ) := ‖inner ℂ (u i) (u j)‖^2
  have dt (i : ℤ) : d i = tail w i := by
    rw [tail,← (Equiv.addLeft i).tsum_eq]
    change ‖u i‖^2 = ∑' k : ℤ, if i ≤ i+k then w (i+k) else 0
    rw [← (normsum (u i)).tsum_eq];apply tsum_congr;intro k
    by_cases hk : 0 ≤ k <;> simp [u,cut,hb,w,hk]
  have hsum := tail_sum hw h1 ha
  have hsum' : HasSum (fun i => d i - (base i:ℝ)) (∑' n : ℤ,(n : ℝ)*w n) := by simpa only [dt] using hsum
  have hh (i : ℤ) : HasSum (v i) (d i) := by
    have h := Complex.hasSum_re (b.hasSum_inner_mul_inner (u i) (u i))
    have hval (j : ℤ) : (inner ℂ (u i) (b j)*inner ℂ (b j) (u i)).re = v i j := by
      have hji : inner ℂ (b j) (u i) = conj (inner ℂ (u i) (b j)) := (inner_conj_symm _ _).symm
      rw [hji,Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re]
      change ‖inner ℂ (u i) (b j)‖^2 = _
      rw [norm_inner_symm]
      change ‖inner ℂ (b j) (cut (b i))‖^2 = _
      rw [← cut_inner]
      exact congrArg (fun r : ℝ => r^2) (norm_inner_symm (u j) (u i))
    rw [show d i = (inner ℂ (u i) (u i)).re from norm_sq_eq_re_inner (𝕜 := ℂ) (u i)]
    simpa only [hval] using h
  have hd (i : ℤ) : v i i = (d i)^2 := by simp [v,d,inner_self_eq_norm_sq_to_K]
  have hbound (i : ℤ) : d i-(d i)^2 ≤ |d i-(base i:ℝ)| := by
    dsimp [base];split_ifs <;> push_cast
    · have h := neg_le_abs (d i-1);nlinarith [sq_nonneg (1-d i)]
    · rw [sub_zero];have h := le_abs_self (d i);nlinarith [sq_nonneg (d i)]
  obtain ⟨z,hz⟩ := section_limit (fun i j => sq_nonneg _) hh hd hbound hsum'.summable (gram_round b)
  have hweighted : Summable fun n : ℤ => (n:ℝ)*w n := by
    apply Summable.of_norm;simpa only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw _)] using ha
  exact ⟨z,(hsum'.unique hz) ▸ hweighted.hasSum⟩

