import OMAStatements.S_mo_339745
import Mathlib

/-!
A continuous map from the two-sphere onto the unit square can have a singleton
fiber over every point with two irrational coordinates. On a Cantor subset the
map splits a binary sequence into its even and odd digits. Nested Urysohn
neighborhoods extend the digit functions over the sphere. Off the Cantor set,
at most one digit is nonbinary and all later digits vanish, so at least one
coordinate of the resulting convergent series is rational.
-/

open Set Metric Real
namespace SphereFibers

theorem sphere_codes : ∃ e : (ℕ → Bool) → OMA.S_mo_339745.Sphere, Continuous e ∧ Function.Injective e := by
  let E := EuclideanSpace ℝ (Fin 3)
  let P := EuclideanSpace ℝ (Fin 2)
  let : Fact (Module.finrank ℝ E = 2+1) := ⟨by simp [E]⟩
  let v : OMA.S_mo_339745.Sphere := ⟨EuclideanSpace.single (0 : Fin 3) (1:ℝ),by
    simp⟩
  let chart := stereographic' 2 v
  have onto : chart.target = (univ : Set P) := stereographic'_target v
  have cinv : Continuous chart.symm := continuousOn_univ.mp (onto ▸ chart.continuousOn_symm)
  have iinv : Function.Injective chart.symm := by
    intro a b h
    have ha : a ∈ chart.target := onto ▸ mem_univ a
    have hb : b ∈ chart.target := onto ▸ mem_univ b
    simpa only [chart.right_inv ha,chart.right_inv hb] using congrArg chart h
  obtain ⟨f,_,cf,if'⟩ := (PerfectSpace.univ_perfect P : Perfect (univ : Set P)).exists_nat_bool_injection univ_nonempty
  exact ⟨chart.symm ∘ f, cinv.comp cf, iinv.comp if'⟩


/-- Extend a binary digit so it is locally constant near both parts of the code.
Its support stays in the previous neighborhood. -/
private theorem digit_step {X : Type*} [MetricSpace X] [CompactSpace X]
    {L R U W : Set X} (hL : IsCompact L) (hR : IsCompact R) (dis : Disjoint L R)
    (uopen : IsOpen U) (inU : L ∪ R ⊆ U) (wopen : IsOpen W) (inW : L ∪ R ⊆ W) :
    ∃ (f : C(X,ℝ)) (V : Set X), IsOpen V ∧ L ∪ R ⊆ V ∧ V ⊆ U ∩ W ∧
      (∀ x ∈ V, f x = 0 ∨ f x = 1) ∧ (∀ x ∈ L, f x = 0) ∧
      (∀ x ∈ R, f x = 1) ∧ (∀ x ∉ U, f x = 0) ∧ ∀ x, f x ∈ Icc 0 1 := by
  have vopen : IsOpen (U ∩ Lᶜ) := uopen.inter hL.isClosed.isOpen_compl
  have into : R ⊆ U ∩ Lᶜ := fun x hx => ⟨inU (Or.inr hx),fun hz => Set.disjoint_left.mp dis hz hx⟩
  obtain ⟨T,ht,rt,cl⟩ := normal_exists_closure_subset hR.isClosed vopen into
  obtain ⟨f,one,_,supp,bounds⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen (isClosed_closure.isCompact) vopen cl
  have zero (x : X) (hx : x ∉ tsupport f) : f x = 0 := by
    by_contra h; exact hx (subset_closure h)
  refine ⟨f,(U ∩ W) ∩ (T ∪ (tsupport f)ᶜ),(uopen.inter wopen).inter
    (ht.union (isClosed_tsupport _).isOpen_compl),?_,inter_subset_left,?_,?_,?_,?_,bounds⟩
  · intro x hx
    refine ⟨⟨inU hx,inW hx⟩,?_⟩
    rcases hx with hl | hr
    · exact Or.inr (fun z => (supp z).2 hl)
    · exact Or.inl (rt hr)
  · intro x hx
    rcases hx.2 with ht | hz
    · exact Or.inr (one (subset_closure ht))
    · exact Or.inl (zero x hz)
  · exact fun x hx => zero x (fun z => (supp z).2 hx)
  · exact fun _ hx => one (subset_closure (rt hx))
  · exact fun x hx => zero x (fun z => hx (supp z).1)

/-- Extend all digits. Outside the closed coding set, there is a last possible
nonzero digit, and all earlier digits still have binary values. -/
theorem extend_digits {X : Type*} [MetricSpace X] [CompactSpace X] {K : Set X}
    (hK : IsClosed K) (ne : K.Nonempty) (L R : ℕ → Set X)
    (hl : ∀ n, IsCompact (L n)) (hr : ∀ n, IsCompact (R n))
    (dis : ∀ n, Disjoint (L n) (R n)) (part : ∀ n, L n ∪ R n = K) :
    ∃ f : ℕ → C(X,ℝ), (∀ n x, f n x ∈ Icc 0 1) ∧
      (∀ n x, x ∈ L n → f n x = 0) ∧ (∀ n x, x ∈ R n → f n x = 1) ∧
      ∀ x ∉ K, ∃ N : ℕ, (∀ i < N, f i x = 0 ∨ f i x = 1) ∧ ∀ i > N, f i x = 0 := by
  classical
  let S := {U : Set X // IsOpen U ∧ K ⊆ U}
  let W (n : ℕ) := {x : X | infDist x K < 1 / (n+1 : ℝ)}
  have existsStep (n : ℕ) (u : S) :
      ∃ (g : C(X,ℝ)) (v : S), v.val ⊆ u.val ∩ W n ∧
        (∀ x ∈ v.val, g x = 0 ∨ g x = 1) ∧ (∀ x ∈ L n, g x = 0) ∧
        (∀ x ∈ R n, g x = 1) ∧ (∀ x ∉ u.val, g x = 0) ∧ ∀ x, g x ∈ Icc 0 1 := by
    have wo : IsOpen (W n) := isOpen_lt (continuous_infDist_pt K) continuous_const
    have kw : K ⊆ W n := by
      intro x hx
      change infDist x K < _
      rw [infDist_zero_of_mem hx]
      positivity
    obtain ⟨g,v,vo,kv,rest⟩ := digit_step (hl n) (hr n) (dis n) u.property.1
      ((part n) ▸ u.property.2) wo ((part n) ▸ kw)
    exact ⟨g,⟨v,vo,(part n) ▸ kv⟩,rest⟩
  choose g v step using existsStep
  let us : ℕ → S := fun n => Nat.rec (⟨univ,isOpen_univ,subset_univ _⟩ : S) v n
  have suc (n : ℕ) : us (n+1) = v n (us n) := rfl
  have sub : Antitone (fun n => (us n).val) := antitone_nat_of_succ_le fun n x hx =>
    ((step n (us n)).1 (suc n ▸ hx)).1
  refine ⟨fun n => g n (us n),fun n => (step n (us n)).2.2.2.2.2,
    fun n => (step n (us n)).2.2.1,fun n => (step n (us n)).2.2.2.1,?_⟩
  intro x hx
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt ((hK.notMem_iff_infDist_pos ne).mp hx)
  have ev : ∃ j, x ∉ (us (j+1)).val := by
    refine ⟨n,fun ex => ?_⟩
    have w := ((step n (us n)).1 (suc n ▸ ex)).2
    exact (not_lt.mpr hn.le) w
  let N := Nat.find ev
  refine ⟨N,?_,?_⟩
  · intro i hi
    have mem : x ∈ (us (i+1)).val := not_not.mp (Nat.find_min ev hi)
    exact (step i (us i)).2.1 x (suc i ▸ mem)
  · intro i hi
    exact (step i (us i)).2.2.2.2.1 x (fun mem => Nat.find_spec ev (sub hi mem))


private theorem prefix_rational (d : ℕ → Fin 2) (n : ℕ) :
    ∃ q : ℚ, (q : ℝ) = ∑ i ∈ Finset.range n, Real.ofDigitsTerm d i := by
  refine ⟨∑ i ∈ Finset.range n, ((d i).val : ℚ) / (2 : ℚ)^(i+1), ?_⟩
  push_cast
  simp only [Real.ofDigitsTerm, Nat.cast_ofNat, div_eq_mul_inv]

private theorem first_diff_rational (a b : ℕ → Fin 2) (n : ℕ)
    (pre : ∀ i < n, a i = b i) (az : a n = 0) (bo : b n = 1)
    (eq : Real.ofDigits a = Real.ofDigits b) : ∃ q : ℚ, (q : ℝ) = Real.ofDigits a := by
  let s := ∑ i ∈ Finset.range n, Real.ofDigitsTerm a i
  have pb : ∑ i ∈ Finset.range n, Real.ofDigitsTerm b i = s := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Real.ofDigitsTerm,pre i (Finset.mem_range.mp hi)]
  have low := Real.ofDigits_nonneg (fun i => b (i+(n+1)))
  have up := Real.ofDigits_le_one (fun i => a (i+(n+1)))
  have A := Real.ofDigits_eq_sum_add_ofDigits a (n+1)
  have B := Real.ofDigits_eq_sum_add_ofDigits b (n+1)
  rw [Finset.sum_range_succ] at A B
  change Real.ofDigits a = s + Real.ofDigitsTerm a n + _ at A
  rw [pb] at B
  simp only [Real.ofDigitsTerm,az,bo,Fin.val_zero,Fin.val_one,Nat.cast_zero,Nat.cast_one,
    Nat.cast_ofNat,zero_mul,one_mul,add_zero] at A B
  obtain ⟨q,hq⟩ := prefix_rational a n
  refine ⟨q + ((2:ℚ)^(n+1))⁻¹,?_⟩
  push_cast
  change (q:ℝ) = s at hq
  rw [hq]
  have hpos : 0 ≤ ((2:ℝ)^(n+1))⁻¹ := by positivity
  linarith only [A,B,eq,mul_le_mul_of_nonneg_left up hpos,mul_nonneg hpos low]

theorem ofDigits_unique {a b : ℕ → Fin 2} (h : Irrational (Real.ofDigits a))
    (eq : Real.ofDigits a = Real.ofDigits b) : a = b := by
  classical
  by_contra ne
  have ex : ∃ n, a n ≠ b n := Function.ne_iff.mp ne
  let n := Nat.find ex
  have pre (i) (hi : i < n) : a i = b i := not_not.mp (Nat.find_min ex hi)
  have diff : a n ≠ b n := Nat.find_spec ex
  have cases : (a n = 0 ∧ b n = 1) ∨ (a n = 1 ∧ b n = 0) := by
    have av := (a n).isLt
    have bv := (b n).isLt
    have dn : (a n).val ≠ (b n).val := fun e => diff (Fin.ext e)
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
    omega
  rcases cases with ⟨az,bo⟩ | ⟨ao,bz⟩
  · exact h (first_diff_rational a b n pre az bo eq)
  · rw [eq] at h
    exact h (first_diff_rational b a n (fun i hi => (pre i hi).symm) bz ao eq.symm)

theorem disprove_of_dense (f : C(OMA.S_mo_339745.Sphere, ℝ × ℝ))
    (unique : Dense {y : Set.range f | ∀ x z, f x = y.val → f z = y.val → x = z}) :
    ¬ type_of% @OMA.S_mo_339745.main := by
  intro assertion
  obtain ⟨V,ne,op,multiple⟩ := assertion f
  obtain ⟨y,hm,hy⟩ := unique.inter_open_nonempty V op ne
  obtain ⟨x,z,neq,hx,hz⟩ := multiple y hm
  exact neq (hy x z hx hz)


private noncomputable def wt (n : ℕ) : ℝ := ((2:ℝ)^(n+1))⁻¹
private theorem wt_sum : HasSum wt 1 := by
  convert ((summable_geometric_two' (1:ℝ)).hasSum) using 1
  · ext n
    simp [wt,pow_succ,div_eq_mul_inv,mul_comm]
  · exact (tsum_geometric_two' 1).symm

private noncomputable def readDigits (f : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑' n, f (2*n+s) * wt n

private theorem read_bounds (f : ℕ → ℝ) (hf : ∀ n, f n ∈ Icc 0 1) (s : ℕ) :
    readDigits f s ∈ Icc 0 1 := by
  have lo n : 0 ≤ f (2*n+s)*wt n := mul_nonneg (hf _).1 (by dsimp [wt]; positivity)
  have hi n : f (2*n+s)*wt n ≤ wt n := by
    simpa using mul_le_mul_of_nonneg_right (hf (2*n+s)).2 (show 0 ≤ wt n by dsimp [wt]; positivity)
  exact ⟨tsum_nonneg lo, ((Summable.of_nonneg_of_le lo hi wt_sum.summable).tsum_le_tsum hi
    wt_sum.summable).trans_eq wt_sum.tsum_eq⟩

private theorem read_cont {X : Type*} [TopologicalSpace X] (f : ℕ → C(X,ℝ))
    (hf : ∀ n x, f n x ∈ Icc 0 1) (s : ℕ) :
    Continuous (fun x => readDigits (fun n => f n x) s) := by
  refine continuous_tsum (fun n => (f _).continuous.mul continuous_const) wt_sum.summable ?_
  intro n x
  have pos : 0 ≤ wt n := by dsimp [wt]; positivity
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hf _ x).1 pos)]
  simpa using mul_le_mul_of_nonneg_right (hf (2*n+s) x).2 pos

private theorem read_binary (f : ℕ → ℝ) (s : ℕ) (a : ℕ → Fin 2)
    (h : ∀ n, f (2*n+s) = (a n).val) : readDigits f s = Real.ofDigits a := by
  unfold readDigits Real.ofDigits
  apply tsum_congr
  intro n
  rw [h]
  rfl

private theorem read_rational (f : ℕ → ℝ) (N s : ℕ)
    (early : ∀ i < N, f i = 0 ∨ f i = 1) (late : ∀ i > N, f i = 0)
    (miss : ∀ k, 2*k+s ≠ N) : ∃ q : ℚ, (q : ℝ) = readDigits f s := by
  classical
  let a (i : ℕ) : ℚ := if f (2*i+s) = 1 then 1 else 0
  refine ⟨∑ i ∈ Finset.range (N+1), a i * ((2:ℚ)^(i+1))⁻¹,?_⟩
  unfold readDigits
  rw [tsum_eq_sum (s := Finset.range (N+1)) (by
    intro i hi
    have : N < i := by simpa using hi
    simp [late _ (show N < 2*i+s by omega)])]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  have fb : f (2*i+s) = 0 ∨ f (2*i+s) = 1 := by
    by_cases lt : 2*i+s < N
    · exact early _ lt
    · exact Or.inl (late _ (by have := miss i; omega))
  rcases fb with h|h <;> simp [a,h,wt]

private def bit (c : ℕ → Bool) (n : ℕ) : Fin 2 := if c n then 1 else 0

private def mix (a b : ℕ → Fin 2) (n : ℕ) : Bool :=
  if n % 2 = 0 then decide (a (n/2) = 1) else decide (b (n/2) = 1)

private theorem mix_read (a b : ℕ → Fin 2) (n : ℕ) :
    bit (mix a b) (2*n+0) = a n ∧ bit (mix a b) (2*n+1) = b n := by
  have even : (2*n+0)%2 = 0 := by omega
  have odd : (2*n+1)%2 ≠ 0 := by omega
  have d0 : (2*n+0)/2 = n := by omega
  have d1 : (2*n+1)/2 = n := by omega
  simp only [bit,mix,even,odd,if_true,if_false,d0,d1,decide_eq_true_eq]
  constructor <;> split <;> omega

private theorem bits_determine (a b : ℕ → Bool)
    (even : (fun n => bit a (2*n+0)) = (fun n => bit b (2*n+0)))
    (odd : (fun n => bit a (2*n+1)) = (fun n => bit b (2*n+1))) : a = b := by
  funext n
  have h : bit a n = bit b n := by
    by_cases he : n%2 = 0
    · simpa only [show 2*(n/2)+0 = n by omega] using congrFun even (n/2)
    · simpa only [show 2*(n/2)+1 = n by omega] using congrFun odd (n/2)
  cases ha : a n <;> cases hb : b n <;> simp_all [bit]

private theorem interval_closure : Icc (0:ℝ) 1 ⊆ closure (Ioo (0:ℝ) 1 ∩ {x | Irrational x}) := by
  rw [← closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
  apply closure_minimal _ isClosed_closure
  intro x hx
  apply _root_.mem_closure_iff.mpr
  intro U op xu
  obtain ⟨z,⟨zu,zi⟩,hz⟩ := dense_irrational.inter_open_nonempty (U ∩ Ioo 0 1)
    (op.inter isOpen_Ioo) ⟨x,xu,hx⟩
  exact ⟨z,zu,zi,hz⟩

private theorem plane_counterexample : ¬ type_of% @OMA.S_mo_339745.main := by
  classical
  obtain ⟨e,ce,ie⟩ := sphere_codes
  let X := OMA.S_mo_339745.Sphere
  let K := range e
  let L (n : ℕ) := e '' {c | c n = false}
  let R (n : ℕ) := e '' {c | c n = true}
  have part (n : ℕ) : L n ∪ R n = K := by
    ext x
    constructor
    · rintro (⟨c,_,rfl⟩|⟨c,_,rfl⟩) <;> exact ⟨c,rfl⟩
    · rintro ⟨c,rfl⟩
      cases h : c n
      · exact Or.inl ⟨c,h,rfl⟩
      · exact Or.inr ⟨c,h,rfl⟩
  have compactDigit (n : ℕ) (b : Bool) : IsCompact (e '' {c | c n = b}) :=
    ((isClosed_eq (continuous_apply n) continuous_const).isCompact).image ce
  have dis (n : ℕ) : Disjoint (L n) (R n) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨a,ha,rfl⟩ ⟨b,hb,eq⟩
    have q := ie eq
    subst b
    exact Bool.noConfusion (ha.symm.trans hb)
  obtain ⟨f,bounds,fl,fr,off⟩ := extend_digits (isCompact_range ce).isClosed
    (range_nonempty e) L R (fun n => compactDigit n false) (fun n => compactDigit n true) dis part
  let F : C(X,ℝ × ℝ) := ⟨fun x => (readDigits (fun n => f n x) 0,readDigits (fun n => f n x) 1),
    (read_cont f bounds 0).prodMk (read_cont f bounds 1)⟩
  have eval (c : ℕ → Bool) (s : ℕ) :
      readDigits (fun n => f n (e c)) s = Real.ofDigits (fun n => bit c (2*n+s)) := by
    apply read_binary
    intro n
    cases h : c (2*n+s)
    · simpa [bit,h] using fl (2*n+s) (e c) ⟨c,h,rfl⟩
    · simpa [bit,h] using fr (2*n+s) (e c) ⟨c,h,rfl⟩
  let I := Icc (0:ℝ) 1
  have incl (x : X) : F x ∈ I ×ˢ I :=
    ⟨read_bounds _ (fun n => bounds n x) 0,read_bounds _ (fun n => bounds n x) 1⟩
  have covers {y : ℝ × ℝ} (hy : y ∈ I ×ˢ I) : y ∈ range F := by
    obtain ⟨a,_,ha⟩ := Real.ofDigits_SurjOn (by decide : 1 < 2) hy.1
    obtain ⟨b,_,hb⟩ := Real.ofDigits_SurjOn (by decide : 1 < 2) hy.2
    refine ⟨e (mix a b),Prod.ext ?_ ?_⟩
    · exact ((eval _ 0).trans (congrArg Real.ofDigits (funext fun n => (mix_read a b n).1))).trans ha
    · exact ((eval _ 1).trans (congrArg Real.ofDigits (funext fun n => (mix_read a b n).2))).trans hb
  have inK (x : X) (irr0 : Irrational (F x).1) (irr1 : Irrational (F x).2) : x ∈ K := by
    by_contra nk
    obtain ⟨N,early,late⟩ := off x nk
    by_cases h : N % 2 = 0
    · exact irr1 (read_rational _ N 1 early late (by intro k; omega))
    · exact irr0 (read_rational _ N 0 early late (by intro k; omega))
  have unique {y : ℝ × ℝ} (h0 : Irrational y.1) (h1 : Irrational y.2) (x z : X)
      (hx : F x = y) (hz : F z = y) : x = z := by
    obtain ⟨a,rfl⟩ := inK x (hx ▸ h0) (hx ▸ h1)
    obtain ⟨b,rfl⟩ := inK z (hz ▸ h0) (hz ▸ h1)
    have ea := congrArg Prod.fst hx
    have eb := congrArg Prod.fst hz
    have oa := congrArg Prod.snd hx
    have ob := congrArg Prod.snd hz
    change readDigits (fun n => f n (e a)) 0 = y.1 at ea
    change readDigits (fun n => f n (e b)) 0 = y.1 at eb
    change readDigits (fun n => f n (e a)) 1 = y.2 at oa
    change readDigits (fun n => f n (e b)) 1 = y.2 at ob
    rw [eval] at ea eb oa ob
    exact congrArg e (bits_determine a b (ofDigits_unique (ea ▸ h0) (ea.trans eb.symm))
      (ofDigits_unique (oa ▸ h1) (oa.trans ob.symm)))
  apply disprove_of_dense F
  intro y
  apply closure_subtype.mpr
  let G := Ioo (0:ℝ) 1 ∩ {x | Irrational x}
  have lower : G ×ˢ G ⊆ Subtype.val '' {y : range F | ∀ x z, F x = y.val → F z = y.val → x = z} := by
    intro p hp
    exact ⟨⟨p,covers ⟨Ioo_subset_Icc_self hp.1.1,Ioo_subset_Icc_self hp.2.1⟩⟩,
      unique hp.1.2 hp.2.2,rfl⟩
  apply closure_mono lower
  rw [closure_prod_eq]
  obtain ⟨x,hx⟩ := y.property
  have mem := hx ▸ incl x
  exact ⟨interval_closure mem.1,interval_closure mem.2⟩

end SphereFibers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_339745.main) := SphereFibers.plane_counterexample
