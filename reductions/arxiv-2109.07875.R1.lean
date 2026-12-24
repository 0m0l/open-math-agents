import OMAStatements.S_arxiv_2109_07875
/-!
# Cutting a cylindrical grid at an unused seam
The target is Conjectures 1 and 2 of Bodroža-Pantić, Kwong, Djokić, Doroslovački and Pantić, arXiv:2109.07875. H1 counts distinct rotations of rectangular Hamiltonian edge sets. H2 asks for rectangular exponential estimates on the allowed widths. H3 concerns the limiting ratio between all zero-winding cycles and cut-open ones. H4 compares the two winding classes. The proof transfers these estimates to the growth rates and consecutive ratios occurring in the catalogue.
-/
namespace OMA.R_arxiv_2109_07875_R1.Aux
open Filter
open scoped Topology
/-- Extract the exponential growth rate and consecutive ratio from a polynomial times an exponential. -/
theorem laws (f : ℕ → ℝ) (p : ℕ) {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (h : Tendsto (fun n : ℕ => f n / ((n:ℝ)^p*r^n)) atTop (𝓝 b)) :
    limsup (fun n : ℕ => (f n)^(1/(n:ℝ))) atTop = r ∧
    Tendsto (fun n => f (n+1)/f n) atTop (𝓝 r) := by
  let u := fun n : ℕ => f n / ((n:ℝ)^p*r^n)
  have hu : Tendsto u atTop (𝓝 b) := h
  have pos := hu.eventually (Ioi_mem_nhds hb)
  have large : ∀ᶠ n : ℕ in atTop, 0<n := eventually_gt_atTop 0
  have eq (n : ℕ) (hn : 0<n) : f n = u n * (n:ℝ)^p * r^n := by
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    dsimp [u]; field_simp
  have invlim : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  constructor
  · have h₁ := hu.rpow invlim (Or.inl hb.ne')
    have h₂ := (tendsto_rpow_div.comp tendsto_natCast_atTop_atTop).pow p
    have h₃ : Tendsto (fun n : ℕ => (u n)^(1/(n:ℝ))*((n:ℝ)^(1/(n:ℝ)))^p*r) atTop (𝓝 r) := by
      simpa only [Function.comp_apply,Real.rpow_zero,one_pow,one_mul] using (h₁.mul h₂).mul_const r
    apply Filter.Tendsto.limsup_eq
    refine h₃.congr' ?_
    filter_upwards [large,pos] with n hn pu
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have up : 0 ≤ u n := le_of_lt pu
    rw [eq n hn,Real.mul_rpow (mul_nonneg up (pow_nonneg hn'.le _)) (pow_nonneg hr.le _),
      Real.mul_rpow up (pow_nonneg hn'.le _),← Real.rpow_natCast_mul hr.le,
      mul_one_div_cancel hn'.ne',Real.rpow_one,← Real.rpow_natCast_mul hn'.le,
      mul_comm (p:ℝ),Real.rpow_mul_natCast hn'.le]
  · have ushift : Tendsto (fun n => u (n+1)) atTop (𝓝 b) := (tendsto_add_atTop_iff_nat 1).2 hu
    have nlim : Tendsto (fun n : ℕ => ((n:ℝ)+1)/(n:ℝ)) atTop (𝓝 1) := by
      have hh := (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ))).add invlim
      simp only [add_zero] at hh
      refine hh.congr' ?_
      filter_upwards [large] with n hn
      have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
      field_simp
    have hl := (((ushift.div hu hb.ne').mul (nlim.pow p)).mul_const r)
    simp only [div_self hb.ne',one_pow,one_mul] at hl
    refine hl.congr' ?_
    filter_upwards [large,pos] with n hn pu
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have un : u n ≠ 0 := ne_of_gt pu
    rw [eq n hn,eq (n+1) (by omega),Nat.cast_add_one,pow_succ,div_pow]
    simp only [Pi.div_apply]
    field_simp
end OMA.R_arxiv_2109_07875_R1.Aux

open private rectangle cylinder GridVertex cycleCount winding total rectangular contractible noncontractible from OMAStatements.S_arxiv_2109_07875
namespace OMA.R_arxiv_2109_07875_R1.Aux
theorem counts (m n : ℕ) :
    contractible m n ≤ total m n ∧ noncontractible m n ≤ total m n ∧
    total m n ≤ contractible m n + noncontractible m n := by
  classical
  let S (P : ∀ x, (cylinder m n).Walk x x → Prop) : Set (Set (Sym2 (GridVertex m n))) :=
    {E | ∃ x, ∃ w : (cylinder m n).Walk x x, w.IsHamiltonianCycle ∧ P x w ∧ w.edgeSet=E}
  let T := S (fun _ _ => True)
  let A := S (fun _ w => winding w=0)
  let B := S (fun _ w => winding w≠0)
  have both : T=A∪B := by
    ext E
    constructor
    · rintro ⟨x,w,hw,_,rfl⟩
      by_cases h : winding w=0
      · exact Or.inl ⟨x,w,hw,h,rfl⟩
      · exact Or.inr ⟨x,w,hw,h,rfl⟩
    · rintro (⟨x,w,hw,_,rfl⟩|⟨x,w,hw,_,rfl⟩) <;> exact ⟨x,w,hw,trivial,rfl⟩
  change A.ncard ≤ T.ncard ∧ B.ncard ≤ T.ncard ∧ T.ncard ≤ A.ncard+B.ncard
  rw [both]
  exact ⟨Set.ncard_le_ncard Set.subset_union_left,Set.ncard_le_ncard Set.subset_union_right,Set.ncard_union_le _ _⟩
end OMA.R_arxiv_2109_07875_R1.Aux

namespace OMA.R_arxiv_2109_07875_R1.Aux
open Filter
open scoped Topology
theorem transfer (R C : ℕ → ℕ) {s : ℕ} (hs : 0<s) {b r q : ℝ} (hb : 0<b) (hr : 0<r)
    (cut : ∀ n, 3≤n → n*R n ≤ C n)
    (hR : Tendsto (fun n => (R (s*n):ℝ)/r^n) atTop (𝓝 b))
    (hC : Tendsto (fun n => (C (s*n):ℝ)/((s*n:ℕ)* (R (s*n):ℝ))) atTop (𝓝 q)) :
    1 ≤ q ∧ Tendsto (fun n => (C (s*n):ℝ)/((n:ℝ)*r^n)) atTop (𝓝 ((s:ℝ)*q*b)) := by
  have large : ∀ᶠ n : ℕ in atTop, 3≤n := eventually_ge_atTop 3
  have good : ∀ᶠ n in atTop, 0 < (R (s*n):ℝ) := by
    filter_upwards [hR.eventually (Ioi_mem_nhds hb)] with n hn
    exact (div_pos_iff_of_pos_right (pow_pos hr n)).mp hn
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  constructor
  · apply ge_of_tendsto hC
    filter_upwards [good,large] with n hn hn3
    have sn : 3 ≤ s*n := hn3.trans (Nat.le_mul_of_pos_left _ hs)
    have hpos : 0 < ((s*n:ℕ):ℝ) := by exact_mod_cast (show 0<s*n by omega)
    rw [le_div_iff₀ (mul_pos hpos hn),one_mul]
    exact_mod_cast cut _ sn
  · have hh := (hC.const_mul (s:ℝ)).mul hR
    refine hh.congr' ?_
    filter_upwards [good,large] with n hn hn3
    have npos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    simp only [Nat.cast_mul]
    field_simp
end OMA.R_arxiv_2109_07875_R1.Aux

namespace OMA.R_arxiv_2109_07875_R1.Aux
open Filter
open scoped Topology
theorem dominant (A B T : ℕ → ℕ) (D : ℕ → ℝ) {b : ℝ} (hb : 0<b)
    (bounds : ∀ n, A n≤T n ∧ T n≤A n+B n) (posD : ∀ᶠ n in atTop, 0<D n)
    (ha : Tendsto (fun n => (A n:ℝ)/D n) atTop (𝓝 b))
    (small : Tendsto (fun n => (B n:ℝ)/(A n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => (T n:ℝ)/D n) atTop (𝓝 b) := by
  have negligible : Tendsto (fun n => (B n:ℝ)/D n) atTop (𝓝 0) := by
    have hh := small.mul ha
    rw [zero_mul] at hh
    refine hh.congr' ?_
    filter_upwards [ha.eventually (Ioi_mem_nhds hb),posD] with n hn hnD
    have apos := (div_pos_iff_of_pos_right hnD).mp hn
    field_simp
  have up := ha.add negligible
  rw [add_zero] at up
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ha up
  · filter_upwards [posD] with n hn
    exact div_le_div_of_nonneg_right (by exact_mod_cast (bounds n).1) hn.le
  · filter_upwards [posD] with n hn
    simp only [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (bounds n).2) hn.le
theorem coefficient (f : ℕ → ℕ) (D : ℕ → ℝ) {b : ℝ} (hb : 0<b)
    (h : Tendsto (fun n => (f n:ℝ)/D n) atTop (𝓝 b)) :
    Tendsto (fun n => (f n:ℝ)/(b*D n)) atTop (𝓝 1) := by
  have hh := h.div_const b
  rw [div_self hb.ne'] at hh
  exact hh.congr (fun n => by simp [div_div,mul_comm])
end OMA.R_arxiv_2109_07875_R1.Aux
open private total rectangular contractible noncontractible growthRate consecutiveRatio hasAsymptotic from OMAStatements.S_arxiv_2109_07875
namespace OMA.R_arxiv_2109_07875_R1
open Filter
open scoped Topology
/-- Each rectangular Hamiltonian cycle can be wrapped at each of the n seams.
The resulting zero-winding edge sets have a unique unused seam. -/
def H1 : Prop := ∀ m n : ℕ, 3 ≤ n → n * rectangular m n ≤ contractible m n

/-- A pure exponential for rectangular counts on the permitted parity subsequence.
The parameter r is the multiplier for one step on that subsequence. -/
def H2 : Prop := ∀ m : ℕ, 1 ≤ m →
  let s := if Odd m then 1 else 2
  ∃ b r : ℝ, 0 < b ∧ 0 < r ∧
    Tendsto (fun n : ℕ => (rectangular m (s*n) : ℝ)/r^n) atTop (𝓝 b)

/-- A finite limit for the ratio of all contractible cycles to those coming from the rectangle.
Its positivity follows from H1 and eventual positivity of the rectangular count. -/
def H3 : Prop := ∀ m : ℕ, 1 ≤ m →
  let s := if Odd m then 1 else 2
  ∃ q : ℝ, Tendsto (fun n : ℕ => (contractible m (s*n):ℝ) /
    (((s*n:ℕ):ℝ) * rectangular m (s*n))) atTop (𝓝 q)

/-- Separation of the two winding classes, with the nonzero-winding exponential
normalized to have unit coefficient at even heights m. -/
def H4 : Prop := ∀ m : ℕ, 1 ≤ m →
  (Odd m → Tendsto (fun n => (noncontractible m n : ℝ)/contractible m n) atTop (𝓝 0)) ∧
  (¬ Odd m → ∃ t : ℝ, 0 < t ∧
    Tendsto (fun n => (noncontractible m n : ℝ)/t^n) atTop (𝓝 1) ∧
    Tendsto (fun n => (contractible m n : ℝ)/noncontractible m n) atTop (𝓝 0))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2109_07875.main := by
  intro cut rect dens sep m hm
  let s : ℕ := if Odd m then 1 else 2
  have hs : 0 < s := by dsimp [s]; split <;> decide
  obtain ⟨b,r,hb,hr,rectlim⟩ := rect m hm
  obtain ⟨q,qlim⟩ := dens m hm
  change Tendsto (fun n : ℕ => (rectangular m (s*n):ℝ)/r^n) atTop (𝓝 b) at rectlim
  change Tendsto (fun n : ℕ => (contractible m (s*n):ℝ)/(((s*n:ℕ):ℝ)*rectangular m (s*n))) atTop (𝓝 q) at qlim
  obtain ⟨hq,hcon⟩ := Aux.transfer (rectangular m) (contractible m) hs hb hr (cut m) rectlim qlim
  let a := (s:ℝ)*q*b
  have ha : 0<a := by dsimp [a]; positivity
  have hr0 := Aux.laws (fun n => (rectangular m (s*n):ℝ)) 0 hb hr (by simpa using rectlim)
  have hc1 := Aux.laws (fun n => (contractible m (s*n):ℝ)) 1 ha hr (by simpa [a] using hcon)
  constructor
  · by_cases odd : Odd m
    · rw [if_pos odd]
      have one : s=1 := if_pos odd
      rw [one] at hc1 hcon
      simp only [one_mul,Nat.cast_one] at hcon hc1
      have pos : 0<q*b := by positivity
      have theta : growthRate (contractible m)=r := hc1.1
      rw [theta]
      refine ⟨hr,q*b,pos,?_,?_⟩
      · simpa only [hasAsymptotic,mul_assoc] using Aux.coefficient _ _ pos hcon
      · have full := Aux.dominant (contractible m) (noncontractible m) (total m)
          (fun n => (n:ℝ)*r^n) pos
          (fun n => ⟨(Aux.counts m n).1,(Aux.counts m n).2.2⟩)
          (by filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn; positivity)
          hcon ((sep m hm).1 odd)
        simpa only [hasAsymptotic,mul_assoc] using Aux.coefficient _ _ pos full
    · rw [if_neg odd]
      obtain ⟨t,ht,hn,negl⟩ := (sep m hm).2 odd
      have h := Aux.laws (fun n => (noncontractible m n:ℝ)) 0 zero_lt_one ht (by simpa using hn)
      have theta : growthRate (noncontractible m)=t := h.1
      rw [theta]
      refine ⟨ht,?_⟩
      exact Aux.dominant (noncontractible m) (contractible m) (total m)
        (fun n => t^n) zero_lt_one
        (fun n => ⟨(Aux.counts m n).2.1,by simpa only [Nat.add_comm] using (Aux.counts m n).2.2⟩)
        (Eventually.of_forall (pow_pos ht)) hn negl
  · exact ⟨r,hr0.2,hc1.2⟩
end OMA.R_arxiv_2109_07875_R1
