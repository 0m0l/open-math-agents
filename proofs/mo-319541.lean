import OMAStatements.S_mo_319541

section

open Filter MeasureTheory ProbabilityTheory Set OMA.S_mo_319541
open scoped ENNReal

namespace RandomZeros

def addIndex (L i : ℕ) : ℕ ↪ ℕ := ⟨fun j ↦ i*L+j,fun _ _ h ↦ Nat.add_left_cancel h⟩
def indices (L i : ℕ) := (Finset.range L).map (addIndex L i)
def box (L : ℕ) (T : ℕ → Set unitInterval) (i : ℕ) : Set Sample :=
  (↑(indices L i) : Set ℕ).pi (fun n ↦ T (n%L))

theorem iidBlocks (L : ℕ) (hL : 0 < L) (T : ℕ → Set unitInterval)
    (hT : ∀ j, MeasurableSet (T j)) (pos : ∀ j < L, 0 < volume (T j)) :
    ∀ᵐ ω ∂law, ∃ᶠ i in atTop, ∀ j < L, ω (i*L+j) ∈ T j := by
  classical
  let A := box L T
  have point (i j : ℕ) (hj : j < L) : (i*L+j)%L = j := by
    simp [Nat.add_mod,Nat.mod_eq_of_lt hj]
  have equiv (ω : Sample) (i : ℕ) :
      ω ∈ A i ↔ ∀ j < L, ω (i*L+j) ∈ T j := by
    constructor
    · intro h j hj
      have hh := h (i*L+j) (Finset.mem_map.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩)
      simpa [point i j hj] using hh
    · intro h j hj
      obtain ⟨j,hmem,rfl⟩ := Finset.mem_map.mp hj
      have hj' := Finset.mem_range.mp hmem
      change ω (i*L+j) ∈ T ((i*L+j)%L)
      rw [point i j hj']
      exact h j hj'
  have hm (i) : MeasurableSet (A i) := MeasurableSet.pi (indices L i).countable_toSet
    (fun n _ ↦ hT (n%L))
  have mass (i) : law (A i) = ∏ j ∈ Finset.range L, volume (T j) := by
    rw [show law (A i) = ∏ n ∈ indices L i, volume (T (n%L)) from
      Measure.infinitePi_pi _ (fun n _ ↦ hT _)]
    rw [indices,Finset.prod_map]
    apply Finset.prod_congr rfl
    intro j hj
    rw [show addIndex L i j=i*L+j from rfl,point i j (Finset.mem_range.mp hj)]
  have blocksDis (i k : ℕ) (hne : i ≠ k) : Disjoint (indices L i) (indices L k) := by
    apply Finset.disjoint_left.mpr
    intro n hn hk
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hn
    obtain ⟨b,hb,eq⟩ := Finset.mem_map.mp hk
    change k*L+b=i*L+a at eq
    have H := congrArg (fun z : ℕ ↦ z/L) eq
    simp [Nat.mul_add_div hL,Nat.div_eq_of_lt (Finset.mem_range.mp ha),
      Nat.div_eq_of_lt (Finset.mem_range.mp hb),Nat.mul_comm] at H
    exact hne H.symm
  have hi : iIndepSet A law := by
    rw [iIndepSet_iff_meas_biInter hm]
    intro S
    have eq : (⋂ i ∈ S, A i) = (↑(S.biUnion (indices L)) : Set ℕ).pi (fun n ↦ T (n%L)) := by
      ext ω
      simp only [Set.mem_iInter,Set.mem_pi,Finset.mem_coe,Finset.mem_biUnion]
      constructor
      · intro h n ⟨i,hi,hn⟩
        exact h i hi n hn
      · intro h i hi n hn
        exact h n ⟨i,hi,hn⟩
    rw [eq,law,Measure.infinitePi_pi _ (fun n _ ↦ hT _),Finset.prod_biUnion]
    · apply Finset.prod_congr rfl
      intro i _
      exact (Measure.infinitePi_pi _ (s:=indices L i) (t:=fun n ↦ T (n%L))
        (fun n _ ↦ hT _)).symm
    · intro i _ k _ hne
      exact blocksDis i k hne
  have probability : IsProbabilityMeasure law := inferInstanceAs
    (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ ↦ (volume : Measure unitInterval))))
  have hpos : (∏ j ∈ Finset.range L, volume (T j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j hj ↦ (pos j (Finset.mem_range.mp hj)).ne')
  have tsum : (∑' i, law (A i)) = ∞ := by
    simp_rw [mass]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hpos
  have hl := measure_limsup_eq_one hm hi tsum
  have meas : MeasurableSet (limsup A atTop) := MeasurableSet.measurableSet_limsup hm
  have ae : ∀ᵐ ω ∂law, ω ∈ limsup A atTop := by
    rw [ae_iff]
    change law (limsup A atTop)ᶜ = 0
    rw [measure_compl meas (measure_ne_top _ _),measure_univ,hl,tsub_self]
  filter_upwards [ae] with ω h
  exact (mem_limsup_iff_frequently_mem.mp h).mono (fun i ↦ (equiv ω i).mp)

end RandomZeros
end

section

open Filter MeasureTheory Set OMA.S_mo_319541

namespace RandomZeros

noncomputable section

def term (a : ℕ → ℝ) (n : ℕ) (z : ℂ) : ℂ := (a n:ℂ)*z^n/(n.factorial:ℂ)
def gen (a : ℕ → ℝ) (z : ℂ) := ∑' n, term a n z
def major (C R : ℝ) (n : ℕ) := C*((2*R)^n/(n.factorial:ℝ))
def data (ω : Sample) (k n : ℕ) : ℝ := coeff ω (k+n)
def scale (k : ℕ) : ℝ := k+1
def scaled (ω : Sample) (k l n : ℕ) := data ω (k+l) n/scale k
def target : ℕ → ℝ | 0 => 1/4 | _+1 => 1/2

theorem normTerm (a : ℕ → ℝ) (n : ℕ) (z : ℂ) :
    ‖term a n z‖ = |a n| *‖z‖^n/(n.factorial:ℝ) := by
  simp [term,norm_div,norm_mul,norm_pow,Real.norm_eq_abs]

theorem termBound {a : ℕ → ℝ} {C R : ℝ} {n : ℕ} {z : ℂ} (ha : |a n| ≤ C*2^n)
    (hz : ‖z‖ ≤ R) : ‖term a n z‖ ≤ major C R n := by
  rw [normTerm,major,mul_pow]
  calc
    _ ≤ (C*2^n)*R^n/(n.factorial:ℝ) := by gcongr; exact (abs_nonneg _).trans ha
    _ = _ := by ring

theorem sumMajor (C R : ℝ) : Summable (major C R) := (Real.summable_pow_div_factorial _).mul_left C

theorem sumTerms {a : ℕ → ℝ} {C : ℝ} (ha : ∀ n : ℕ, |a n| ≤ C*2^n) (z : ℂ) :
    Summable (fun n ↦ term a n z) :=
  (sumMajor C ‖z‖).of_norm_bounded (fun n ↦ termBound (ha n) le_rfl)

theorem dataBounds (ω : Sample) (k n : ℕ) : 0 ≤ data ω k n ∧ data ω k n ≤ ((k:ℝ)+n+2) := by
  have H : coeff ω (k+n) ≤ k+n+2 := by unfold coeff; omega
  exact ⟨Nat.cast_nonneg _,by unfold data; exact_mod_cast H⟩

theorem linpow (n : ℕ) : (n:ℝ)+1 ≤ (2:ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    push_cast
    rw [pow_succ]
    linarith [show (1:ℝ) ≤ 2^n from one_le_pow₀ (by norm_num)]

theorem dataPow (ω : Sample) (k n : ℕ) : |data ω k n| ≤ ((k:ℝ)+2)*2^n := by
  rw [abs_of_nonneg (dataBounds ..).1]
  apply (dataBounds ω k n).2.trans
  nlinarith [linpow n,mul_nonneg (show 0 ≤ (k:ℝ)+1 by positivity)
    (sub_nonneg.mpr (show (1:ℝ) ≤ 2^n from one_le_pow₀ (by norm_num)))]

theorem frameGen (ω : Sample) (k : ℕ) (z : ℂ) : frame ω k z = gen (data ω k) z := by
  unfold frame gen term data
  push_cast
  rfl

theorem derivative (ω : Sample) (k : ℕ) (z : ℂ) :
    HasDerivAt (frame ω k) (frame ω (k+1) z) z := by
  let R := ‖z‖+1
  have hR : z ∈ Metric.ball (0:ℂ) R := by simp [R]
  have hterm (n : ℕ) (x : ℂ) : HasDerivAt (term (data ω k) (n+1)) (term (data ω (k+1)) n x) x := by
    have H := (((hasDerivAt_id x).pow (n+1)).const_mul (data ω k (n+1):ℂ)).div_const ((n+1).factorial:ℂ)
    apply H.congr_deriv
    simp only [term,data,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,id_eq,
      Nat.add_sub_cancel,mul_one]
    rw [show k+(n+1)=k+1+n by omega]
    field_simp
  have ht : HasDerivAt (fun x ↦ ∑' n : ℕ, term (data ω k) (n+1) x)
      (gen (data ω (k+1)) z) z := by
    apply hasDerivAt_tsum_of_isPreconnected (u := major ((k+1:ℕ)+2:ℝ) R)
      (t:=Metric.ball (0:ℂ) R) (y₀:=z) (g' := fun n x ↦ term (data ω (k+1)) n x)
    · apply sumMajor
    · exact Metric.isOpen_ball
    · exact (convex_ball (0:ℂ) R).isPreconnected
    · exact fun n x _ ↦ hterm n x
    · intro n x hx
      exact termBound (dataPow ω (k+1) n) ((show ‖x‖ < R by simpa using hx).le)
    · exact hR
    · exact (summable_nat_add_iff 1).2 (sumTerms (dataPow ω k) z)
    · exact hR
  have full := (hasDerivAt_const z (data ω k 0:ℂ)).add ht
  have eq : frame ω k = ((fun _ ↦ (data ω k 0:ℂ)) + fun x ↦ ∑' n : ℕ, term (data ω k) (n+1) x) := by
    funext x
    rw [frameGen,gen,(sumTerms (dataPow ω k) x).tsum_eq_zero_add]
    simp [term]
  rw [eq,frameGen]
  simpa only [zero_add] using full

theorem scalePos (k : ℕ) : 0 < scale k := by unfold scale; positivity

theorem scaledBound (ω : Sample) (k l n : ℕ) (hl : l ≤ 1) : |scaled ω k l n| ≤ 4*2^n := by
  have hp := scalePos k
  rw [scaled,abs_of_nonneg (div_nonneg (dataBounds ..).1 hp.le),div_le_iff₀ hp]
  apply (dataBounds ω (k+l) n).2.trans
  have hl' : (l:ℝ) ≤ 1 := by exact_mod_cast hl
  push_cast
  dsimp [scale]
  nlinarith [linpow n,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k)
    (sub_nonneg.mpr (show (1:ℝ) ≤ 2^n from one_le_pow₀ (by norm_num)))]

theorem genScaled (ω : Sample) (k l : ℕ) (z : ℂ) :
    gen (scaled ω k l) z = frame ω (k+l) z/((k:ℂ)+1) := by
  rw [frameGen,gen,gen,← tsum_div_const]
  apply tsum_congr
  intro n
  simp [scaled,scale,term]
  ring

end
end RandomZeros
end

section

open Filter MeasureTheory Set OMA.S_mo_319541

namespace RandomZeros

noncomputable section

theorem targetBounds (n : ℕ) : 1/4 ≤ target n ∧ target n ≤ 1/2 := by cases n <;> norm_num [target]

theorem modelSeries (z : ℂ) : gen target z = model z ∧ gen (fun n ↦ target (1+n)) z = Complex.exp z/2 := by
  let c := fun _ : ℕ ↦ (1/2:ℝ)
  have hc : gen c z = Complex.exp z/2 := by
    rw [gen, Complex.exp_eq_exp_ℂ,NormedSpace.exp_eq_tsum_div,← tsum_div_const]
    apply tsum_congr
    intro n
    simp [term,c]
    ring
  have bound (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1) :
      Summable (fun n ↦ term a n z) := sumTerms (C:=1) (fun n ↦ by
        simpa using (ha n).trans (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))) z
  have bt : ∀ n, |target n| ≤ 1 := by intro n; have := targetBounds n; rw [abs_le]; constructor <;> linarith
  have bc : ∀ n, |c n| ≤ 1 := by intro n; norm_num [c]
  have tail : (fun n : ℕ ↦ term target (n+1) z) = (fun n ↦ term c (n+1) z) := rfl
  have hm : gen target z = gen c z-1/4 := by
    rw [gen,gen,(bound _ bt).tsum_eq_zero_add,(bound _ bc).tsum_eq_zero_add,tail]
    simp [term,target,c]
    ring
  constructor
  · rw [hm,hc,model]
  · have eq : (fun n ↦ target (1+n)) = c := by funext n; rw [Nat.add_comm]; rfl
    rwa [eq]

theorem quantize (ω : Sample) (n : ℕ) :
    let a := ((n:ℝ)+1)*(ω n : ℝ)
    a ≤ (coeff ω n:ℝ) ∧ (coeff ω n:ℝ) ≤ a+2 := by
  dsimp only
  let a := ((n:ℝ)+1)*(ω n : ℝ)
  have ha : 0 ≤ a := mul_nonneg (by positivity) (ω n).2.1
  have hb : a ≤ (n:ℝ)+1 := by
    simpa [a] using mul_le_mul_of_nonneg_left (ω n).2.2 (show 0 ≤ (n:ℝ)+1 by positivity)
  have hl := Nat.lt_floor_add_one a
  have hu := Nat.floor_le ha
  change a ≤ ((2+min n ⌊a⌋₊:ℕ):ℝ) ∧ ((2+min n ⌊a⌋₊:ℕ):ℝ) ≤ a+2
  push_cast
  constructor
  · rcases le_total (n:ℝ) (⌊a⌋₊:ℝ) with h|h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  · have := min_le_right (n:ℝ) (⌊a⌋₊:ℝ)
    linarith

theorem roundError (ω : Sample) (k l n : ℕ) :
    |scaled ω k l n-(ω (k+l+n):ℝ)| ≤ ((l:ℝ)+n+2)/scale k := by
  obtain ⟨hl,hu⟩ := quantize ω (k+l+n)
  have e := (ω (k+l+n)).2
  have hp := scalePos k
  have eq : scaled ω k l n-(ω (k+l+n):ℝ) =
      ((coeff ω (k+l+n):ℝ)-(ω (k+l+n):ℝ)*scale k)/scale k := by
    rw [sub_div,mul_div_cancel_right₀ _ hp.ne']; rfl
  rw [eq,abs_div,abs_of_pos hp,div_le_div_iff_of_pos_right hp,abs_le]
  push_cast at hl hu
  dsimp [scale] at *
  constructor
  · nlinarith [mul_nonneg (show 0 ≤ (l:ℝ)+n by positivity) e.1]
  · nlinarith [mul_nonneg (show 0 ≤ (l:ℝ)+n by positivity) (sub_nonneg.mpr e.2)]

theorem pattern (L : ℕ) (hL : 0 < L) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᵐ ω ∂law, ∃ᶠ i in atTop, ∀ j < L, |(ω (i*L+j):ℝ)-target j| < δ := by
  let d := min (1/8:ℝ) δ
  have hd : 0 < d := lt_min (by norm_num) hδ
  let lo (j : ℕ) : unitInterval := ⟨target j-d,by
    obtain ⟨h1,h2⟩ := targetBounds j
    have h3 : d ≤ 1/8 := min_le_left _ _
    constructor <;> linarith⟩
  let hi (j : ℕ) : unitInterval := ⟨target j+d,by
    obtain ⟨h1,h2⟩ := targetBounds j
    have h3 : d ≤ 1/8 := min_le_left _ _
    constructor <;> linarith⟩
  have pos (j : ℕ) : 0 < volume (Ioo (lo j) (hi j)) := by
    rw [unitInterval.volume_Ioo,ENNReal.ofReal_pos]
    dsimp [lo,hi]
    linarith
  filter_upwards [iidBlocks L hL (fun j ↦ Ioo (lo j) (hi j)) (fun _ ↦ measurableSet_Ioo)
    (fun j _ ↦ pos j)] with ω h
  apply h.mono
  intro i hi' j hj
  have H := hi' j hj
  change target j-d < (ω _ : ℝ) ∧ (ω _ : ℝ) < target j+d at H
  rw [abs_lt]
  have h3 : d ≤ δ := min_le_right _ _
  constructor <;> linarith

theorem finiteError (R ε : ℝ) (hR : 0 ≤ R) (he : 0 < ε) :
    ∃ N : ℕ, ∃ δ > 0, ∀ (ω : Sample) (k l : ℕ), l ≤ 1 →
    (∀ n < N, |scaled ω k l n-target (l+n)| ≤ δ) → ∀ z : ℂ, ‖z‖ ≤ R →
      ‖gen (scaled ω k l) z-gen (fun n ↦ target (l+n)) z‖ < ε := by
  have ht := (tendsto_sum_nat_add (f:=major 5 R)).eventually (gt_mem_nhds (half_pos he))
  obtain ⟨N,hN⟩ := ht.exists
  let W := ∑ n ∈ Finset.range N, R^n/(n.factorial:ℝ)
  have hW : 0 ≤ W := Finset.sum_nonneg fun n _ ↦ by positivity
  let δ := ε/(2*(W+1))
  have hd : 0 < δ := div_pos he (by linarith)
  refine ⟨N,δ,hd,?_⟩
  intro ω k l hl hclose z hz
  let b := fun n ↦ target (l+n)
  let a := scaled ω k l
  let e := fun n ↦ a n-b n
  have sb (n : ℕ) : |b n| ≤ 1*2^n := by
    have H := targetBounds (l+n)
    have h : |b n| ≤ 1 := (abs_le.mpr (by dsimp [b]; constructor <;> linarith))
    simpa using h.trans (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  have se (n : ℕ) : |e n| ≤ 5*2^n := by
    apply (abs_sub _ _).trans
    linarith [scaledBound ω k l n hl,sb n]
  have de : gen a z-gen b z = gen e z := by
    rw [gen,gen,gen,← (sumTerms (fun n ↦ scaledBound ω k l n hl) z).tsum_sub (sumTerms sb z)]
    apply tsum_congr
    intro n
    simp [term,e,a,b]
    ring
  rw [show gen (scaled ω k l) z-gen (fun n ↦ target (l+n)) z=gen e z from de,gen,
    ← (sumTerms se z).sum_add_tsum_nat_add N]
  have part : ‖∑ n ∈ Finset.range N, term e n z‖ ≤ δ*W := by
    apply (norm_sum_le ..).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    rw [normTerm]
    have h := hclose n (Finset.mem_range.mp hn)
    calc
      _ ≤ δ*R^n/(n.factorial:ℝ) := by gcongr
      _ = _ := by ring
  have rem : ‖∑' i : ℕ, term e (i+N) z‖ ≤ ∑' i : ℕ, major 5 R (i+N) :=
    tsum_of_norm_bounded ((summable_nat_add_iff N).2 (sumMajor _ _)).hasSum
      (fun i ↦ termBound (se _) hz)
  have hb : δ*(2*(W+1))=ε := div_mul_cancel₀ _ (by positivity)
  have H := norm_add_le (∑ n ∈ Finset.range N, term e n z) (∑' i : ℕ, term e (i+N) z)
  change (∑' i : ℕ, major 5 R (i+N)) < ε/2 at hN
  nlinarith only [H,hN,rem,part,hb,hd]

end
end RandomZeros
end

section

open Filter MeasureTheory Set OMA.S_mo_319541

namespace RandomZeros

def matching (ω : Sample) (R ε : ℝ) (k : ℕ) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ R →
    ‖frame ω k z/((k:ℂ)+1)-model z‖ < ε ∧
    ‖frame ω (k+1) z/((k:ℂ)+1)-Complex.exp z/2‖ < ε

theorem framesAt (R ε : ℝ) (hR : 0 ≤ R) (he : 0 < ε) :
    ∀ᵐ ω ∂law, ∃ᶠ k in atTop, matching ω R ε k := by
  obtain ⟨N,δ,hd,hN⟩ := finiteError R ε hR he
  let L := N+1
  have hL : 0 < L := Nat.succ_pos _
  obtain ⟨B,hB⟩ := exists_nat_gt (((N:ℝ)+3)/(δ/2))
  filter_upwards [pattern L hL (δ/2) (half_pos hd)] with ω hb
  rw [frequently_atTop] at hb ⊢
  intro K
  obtain ⟨i,hi,hit⟩ := hb (max K B)
  let k := i*L
  have hik : i ≤ k := Nat.le_mul_of_pos_right i hL
  have hk : K ≤ k := ((le_max_left K B).trans hi).trans hik
  have hbk : (B:ℝ) ≤ k := by exact_mod_cast (((le_max_right K B).trans hi).trans hik)
  have he' : ((N:ℝ)+3) < scale k*(δ/2) := by
    have H := (div_lt_iff₀ (half_pos hd)).mp hB
    dsimp [scale]
    nlinarith [mul_le_mul_of_nonneg_right hbk (half_pos hd).le]
  have front (l : ℕ) (hl : l ≤ 1) (n : ℕ) (hn : n < N) : |scaled ω k l n - target (l+n)| ≤ δ := by
    have hn' : l+n < L := by dsimp [L]; omega
    have hh := hit (l+n) hn'
    change |(ω (k+(l+n)) : ℝ)-target (l+n)| < δ/2 at hh
    rw [← Nat.add_assoc] at hh
    have hsmall : ((l:ℝ)+n+2)/scale k ≤ δ/2 := by
      rw [div_le_iff₀ (scalePos k)]
      have hn'' : (n:ℝ) ≤ N := by exact_mod_cast hn.le
      have hl' : (l:ℝ) ≤ 1 := by exact_mod_cast hl
      linarith
    have e := (roundError ω k l n).trans hsmall
    have tr := abs_sub_le (scaled ω k l n) (ω (k+l+n):ℝ) (target (l+n))
    linarith
  refine ⟨k,hk,?_⟩
  intro z hz
  have H := modelSeries z
  have h1 := hN ω k 0 (by decide) (front 0 (by decide)) z hz
  have h2 := hN ω k 1 (by decide) (front 1 (by decide)) z hz
  rw [genScaled,Nat.add_zero] at h1
  simp only [Nat.zero_add] at h1
  rw [H.1] at h1
  rw [genScaled,H.2] at h2
  exact ⟨h1,h2⟩

theorem frames : ∀ᵐ ω ∂law, ∀ R ε : ℝ, 0 < ε → ∃ᶠ k in atTop, matching ω R ε k := by
  have H : ∀ᵐ ω ∂law, ∀ n m : ℕ, ∃ᶠ k in atTop, matching ω n (1/((m:ℝ)+1)) k :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun m ↦ framesAt _ _ (Nat.cast_nonneg _) (by positivity)
  filter_upwards [H] with ω h
  intro R ε he
  obtain ⟨n,hn⟩ := exists_nat_gt R
  obtain ⟨m,hm⟩ := exists_nat_gt (1/ε)
  have he' : 1/((m:ℝ)+1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [(div_lt_iff₀ he).mp hm]
  apply (h n m).mono
  intro k hk z hz
  obtain ⟨h1,h2⟩ := hk z (hz.trans hn.le)
  exact ⟨h1.trans he',h2.trans he'⟩

end RandomZeros
end

section

open Filter Set OMA.S_mo_319541

namespace RandomZeros

noncomputable section

def base := Complex.log (1/2:ℂ)
def periodZ : ℂ := 2*Real.pi*Complex.I
def site (n : ℕ) : ℂ := base+n*periodZ

theorem modelDiff : Differentiable ℂ model := by unfold model; fun_prop

theorem siteZero (n : ℕ) : model (site n) = 0 := by
  unfold model site base periodZ
  rw [Complex.exp_add,Complex.exp_nat_mul_two_pi_mul_I,Complex.exp_log (by norm_num : (1/2:ℂ) ≠ 0)]
  ring

theorem atShift (n : ℕ) (z : ℂ) : model (z+n*periodZ) = model z := by
  simp [model,periodZ,Complex.exp_add]

theorem circleLower : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∃ δ > 0, ∀ n : ℕ, ∀ z ∈ Metric.sphere (site n) r,
    δ ≤ ‖model z‖ := by
  have hn : model 0 ≠ 0 := by norm_num [model]
  have hpunct : ∀ᶠ z in nhdsWithin base {base}ᶜ, model z ≠ 0 := by
    rcases (modelDiff.analyticAt base).eventually_eq_zero_or_eventually_ne_zero with hz|hh
    · have hA : AnalyticOnNhd ℂ model univ := fun z _ ↦ modelDiff.analyticAt z
      exact False.elim (hn (hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (mem_univ base) hz (mem_univ 0)))
    · exact hh
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpunct
  obtain ⟨d,hd,hd'⟩ := hpunct
  let r := min (d/2) 1
  have hr : 0 < r := lt_min (half_pos hd) zero_lt_one
  have hrd : r < d := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hd)
  have sne : (Metric.sphere base r).Nonempty := ⟨base+(r:ℂ),by simp [abs_of_pos hr]⟩
  obtain ⟨u,hu,low⟩ := (isCompact_sphere base r).exists_isMinOn sne modelDiff.continuous.norm.continuousOn
  have hdist := Metric.mem_sphere.mp hu
  have hne : u ≠ base := by intro h; rw [h,dist_self] at hdist; linarith
  refine ⟨r,hr,min_le_right ..,‖model u‖,norm_pos_iff.mpr (hd' (hdist.trans_lt hrd) hne),?_⟩
  intro n z hz
  have H : z-(n:ℂ)*periodZ ∈ Metric.sphere base r := by
    rw [Metric.mem_sphere,dist_eq_norm]
    have := Metric.mem_sphere.mp hz
    rw [dist_eq_norm,site] at this
    convert this using 2 <;> ring
  have h : ‖model u‖ ≤ ‖model (z-(n:ℂ)*periodZ)‖ := low H
  rw [← atShift n (z-(n:ℂ)*periodZ),sub_add_cancel] at h
  exact h

theorem siteFar (i j : ℕ) (h : i ≠ j) : 2 < dist (site i) (site j) := by
  have eq : site i-site j=((i:ℂ)-j)*periodZ := by unfold site; ring
  have gap : (1:ℝ) ≤ |(i:ℝ)-j| := by
    rcases lt_or_gt_of_ne h with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h.le) : (i:ℝ)-j ≤ 0)]
      have H : (i:ℝ)+1 ≤ j := by exact_mod_cast h
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le) : 0 ≤ (i:ℝ)-j)]
      have H : (j:ℝ)+1 ≤ i := by exact_mod_cast h
      linarith
  have eq' : (i:ℂ)-j=(((i:ℝ)-j:ℝ):ℂ) := by push_cast; rfl
  rw [dist_eq_norm,eq,norm_mul,eq',Complex.norm_real,Real.norm_eq_abs]
  have normP : ‖periodZ‖ = 2*Real.pi := by simp [periodZ,norm_mul,abs_of_pos Real.pi_pos]
  rw [normP]
  nlinarith [mul_le_mul_of_nonneg_right gap (le_of_lt (show 0 < 2*Real.pi by positivity)),Real.pi_gt_three]

theorem transfer {g : ℂ → ℂ} {s : ℂ} {r δ : ℝ}
    (dg : Differentiable ℂ g) (zero : model s=0) (hr : 0 < r) (hd : 0 < δ)
    (low : ∀ z ∈ Metric.sphere s r, δ ≤ ‖model z‖)
    (close : ∀ z ∈ Metric.closedBall s r, ‖g z-model z‖ < δ/4) :
    ∃ z ∈ Metric.closedBall s r, g z=0 := by
  by_contra hn
  have ng : ∀ z ∈ Metric.closedBall s r, g z ≠ 0 := fun z hz h ↦ hn ⟨z,hz,h⟩
  let w (z : ℂ) := (g z-model z)/g z
  have dw : DifferentiableOn ℂ w (Metric.closedBall s r) :=
    (dg.differentiableOn.sub modelDiff.differentiableOn).div dg.differentiableOn ng
  have cl : DiffContOnCl ℂ w (Metric.ball s r) :=
    ⟨dw.mono Metric.ball_subset_closedBall,dw.continuousOn.mono Metric.closure_ball_subset_closedBall⟩
  have boundary (z) (hz : z ∈ frontier (Metric.ball s r)) : ‖w z‖ ≤ 1/2 := by
    have hs := Metric.frontier_ball_subset_sphere hz
    have hc := close z (Metric.sphere_subset_closedBall hs)
    have hl := low z hs
    have tri := norm_sub_norm_le (model z) (g z)
    rw [norm_sub_rev] at tri
    rw [show ‖w z‖=‖g z-model z‖/‖g z‖ from norm_div ..]
    apply (div_le_iff₀ (by linarith)).mpr
    linarith
  have mid := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball cl boundary
    (subset_closure (Metric.mem_ball_self hr))
  have one : ‖w s‖ = 1 := by simp [w,zero,div_self (ng s (Metric.mem_closedBall_self hr.le))]
  linarith

end
end RandomZeros
end

section

open Filter MeasureTheory Set OMA.S_mo_319541

namespace RandomZeros

theorem holes (ω : Sample) (matchFrames : ∀ R ε : ℝ, 0 < ε → ∃ᶠ k in atTop, matching ω R ε k)
    (M : ℕ) : ∃ R : ℝ, 0 < R ∧ ∀ S : ℝ, R ≤ S → ∃ᶠ k in atTop,
        (∃ roots : Fin M → ℂ, Function.Injective roots ∧
          ∀ j, ‖roots j‖ ≤ R ∧ frame ω k (roots j) = 0) ∧
        ∀ z : ℂ, ‖z‖ ≤ S → frame ω (k+1) z ≠ 0 := by
  classical
  obtain ⟨r,hr,hr1,δ,hd,low⟩ := circleLower
  let R := 2+∑ i : Fin M, ‖site i‖
  have hradius (i : Fin M) (z : ℂ) (hz : z ∈ Metric.closedBall (site i) r) : ‖z‖ ≤ R := by
    have hi : ‖site i‖ ≤ ∑ j : Fin M, ‖site j‖ := Finset.single_le_sum (fun (j : Fin M) _ ↦ norm_nonneg (site j)) (Finset.mem_univ i)
    have h := norm_le_norm_add_norm_sub' z (site i)
    have hz' : ‖z-site i‖ ≤ r := by simpa [dist_eq_norm] using hz
    dsimp [R]
    linarith
  refine ⟨R,by dsimp [R]; positivity,?_⟩
  intro S hS
  let ε := min (δ/4) (Real.exp (-S)/4)
  have he : 0 < ε := lt_min (by positivity) (by positivity)
  apply (matchFrames S ε he).mono
  intro k hk
  let g (z : ℂ) := frame ω k z/((k:ℂ)+1)
  have dg : Differentiable ℂ g := fun z ↦ (derivative ω k z).differentiableAt.div_const _
  have roots (i : Fin M) : ∃ z ∈ Metric.closedBall (site i) r, g z=0 := by
    apply transfer dg (siteZero i) hr hd (low i)
    intro z hz
    exact ((hk z ((hradius i z hz).trans hS)).1).trans_le (min_le_left ..)
  choose f hf hz using roots
  have denominator : (k:ℂ)+1 ≠ 0 := by exact_mod_cast (show (k:ℕ)+1 ≠ 0 by omega)
  constructor
  · refine ⟨f,?_,fun i ↦ ⟨hradius i _ (hf i),(div_eq_zero_iff.mp (hz i)).resolve_right denominator⟩⟩
    intro i j eq
    by_contra hn
    have hi : dist (site i) (f i) ≤ r := by simpa [dist_comm] using hf i
    have hj : dist (f j) (site j) ≤ r := hf j
    rw [eq] at hi
    have tr := dist_triangle (site i) (f j) (site j)
    have H := siteFar i j (fun h ↦ hn (Fin.ext h))
    linarith
  · intro z hz h0
    have h := (hk z hz).2
    rw [h0,zero_div,zero_sub,norm_neg,norm_div,Complex.norm_exp] at h
    have hE : Real.exp (-S) ≤ Real.exp z.re := by
      apply Real.exp_le_exp.mpr
      have := (abs_le.mp (Complex.abs_re_le_norm z)).1
      linarith
    have hε : ε ≤ Real.exp (-S)/4 := min_le_right _ _
    norm_num at h
    linarith [Real.exp_pos (-S)]

end RandomZeros

theorem OMA.solution : type_of% @OMA.S_mo_319541.main := by
  refine ⟨RandomZeros.derivative,?_⟩
  filter_upwards [RandomZeros.frames] with ω h
  exact ⟨h,RandomZeros.holes ω h⟩
end
