import OMAReductions.R_Arxiv_2406_10319_pittel_hyperbola_threshold_R1
import Mathlib

-- Adapted from skyho0526's Apache-2.0 licensed proof of Pittel's stable-matching hyperbola threshold
-- (github.com/skyho0526/pittel-hyperbola, Palomar PALOMAR-2026-12-08-000033,
-- Apache License Version 2.0, https://www.apache.org/licenses/LICENSE-2.0).
-- Credit: @chenran818

open Filter MeasureTheory StableMarriage Arxiv.«2406.10319»
open scoped Topology

namespace PittelHyperbola

noncomputable def e93 (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ ↦ (Fintype.card α : ENNReal)⁻¹) (by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))
lemma d31 {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    e93 α a=(Fintype.card α : ENNReal)⁻¹:=rfl
lemma e66 (n : ℕ) (p : unitInterval) (ε : ℝ) :
    Finite (Profile n × Admissibility n) ∧ Finite (PartialMatching n) ∧
      MeasurableSet (hyperbolaEvent n p ε) ∧
      MeasurableSet (hyperbolaEvent n p ε)ᶜ ∧ IsProbabilityMeasure (marketLaw n p):=by
  classical
  have hmatching : Finite (PartialMatching n) :=
    Finite.of_injective PartialMatching.pairs (fun _ _ h=>PartialMatching.ext h)
  have hevent : MeasurableSet (hyperbolaEvent n p ε):=MeasurableSet.of_discrete
  exact ⟨inferInstance,hmatching,hevent,hevent.compl,by unfold marketLaw; infer_instance⟩
lemma aux_sequence_to_isup {S : ℕ → Type*} (f : ∀ n,S n → ENNReal)
    (h : ∀ (ns : ℕ → ℕ),StrictMono ns → ∀ p : ∀ i,S (ns i),
      Tendsto (fun i=>f (ns i) (p i)) atTop (𝓝 0)) :
    Tendsto (fun n=>⨆ p : S n,f n p) atTop (𝓝 0):=by
  classical
  refine tendsto_order.2 ⟨fun a ha=>(not_lt_bot ha).elim,?_⟩
  intro b hb
  by_contra he
  have hfreq : ∃ᶠ n : ℕ in atTop,b ≤ ⨆ p : S n,f n p:=by
    simpa only [Filter.Frequently,not_le] using he
  obtain ⟨a,ha,hab⟩:=exists_between hb
  obtain ⟨ns,hns,hnsb⟩ : ∃ ns : ℕ → ℕ,StrictMono ns ∧
      ∀ i,b ≤ ⨆ p : S (ns i),f (ns i) p:=by
    choose u hu hub using frequently_atTop.mp hfreq
    obtain ⟨v,hv,huv⟩:=strictMono_subseq_of_id_le hu
    exact ⟨u ∘ v,huv,fun i=>hub (v i)⟩
  have hp (i : ℕ) : ∃ p : S (ns i),a < f (ns i) p:=by
    by_contra! hevery
    exact (not_lt_of_ge (iSup_le hevery)) (hab.trans_le (hnsb i))
  choose p hp using hp
  obtain ⟨i,hi⟩:=((tendsto_order.mp (h ns hns p)).2 a ha).exists
  exact (not_lt_of_ge (hp i).le) hi
def c95 {n : ℕ} (p : Profile n) (A : Admissibility n) (M : Matching n)
    (m w : Fin n) : Prop :=
  A (m,w) ∧ p.manRank m (M m) < p.manRank m w ∧
    p.womanRank w m < p.womanRank w (M.symm w)
noncomputable def d1 {n : ℕ} (p : Profile n) (A : Admissibility n)
    (M : Matching n) (m : Fin n) : Option (Fin n):=by
  classical
  let I:=(Finset.univ.filter fun w=>c95 p A M m w).map
    (p.manRank m).toEmbedding
  exact if h : I.Nonempty then some (M.symm ((p.manRank m).symm (I.min' h))) else none
lemma c56 {n : ℕ} (p : Profile n) (A : Admissibility n)
    (M : Matching n) (m : Fin n) :
    (d1 p A M m=none ↔ ∀ w,¬ c95 p A M m w) ∧
    ∀ j,d1 p A M m=some j ↔
      c95 p A M m (M j) ∧
        ∀ w,c95 p A M m w → p.manRank m (M j) ≤ p.manRank m w:=by
  classical
  let I:=(Finset.univ.filter fun w=>c95 p A M m w).map
    (p.manRank m).toEmbedding
  have hI (w : Fin n) : p.manRank m w ∈ I ↔ c95 p A M m w:=by
    simp [I]
  have hIl (r : Fin n) : r ∈ I ↔ c95 p A M m ((p.manRank m).symm r):=by
    simpa using hI ((p.manRank m).symm r)
  unfold d1
  change ((if h : I.Nonempty then some (M.symm ((p.manRank m).symm (I.min' h))) else none)
   =none ↔ _) ∧
    ∀ j,(if h : I.Nonempty then some (M.symm ((p.manRank m).symm (I.min' h))) else none)
     =some j ↔ _
  by_cases hi : I.Nonempty
  · rw [dif_pos hi]
    constructor
    · obtain ⟨r,hr⟩:=hi
      exact ⟨(fun h=>by cases h),fun h=>(h _ ((hIl r).mp hr)).elim⟩
    · intro j
      simp only [Option.some.injEq]
      have he : M.symm ((p.manRank m).symm (I.min' hi))=j ↔
          I.min' hi=p.manRank m (M j):=by
        constructor
        · intro h
          rw [← h]
          simp
        · intro h
          rw [h]
          simp
      rw [he]
      constructor
      · intro hh
        refine ⟨(hI _).mp (hh ▸ I.min'_mem hi),?_⟩
        intro w hw
        rw [← hh]
        exact I.min'_le _ ((hI w).mpr hw)
      · rintro ⟨hj,hmin⟩
        refine le_antisymm (I.min'_le _ ((hI _).mpr hj)) ?_
        simpa using hmin _ ((hIl _).mp (I.min'_mem hi))
  · rw [dif_neg hi]
    have hn (w : Fin n) : ¬ c95 p A M m w :=
      fun h=>hi ⟨_,(hI w).mpr h⟩
    exact ⟨⟨fun _=>hn,fun _=>rfl⟩,fun j =>
      ⟨(fun h=>by cases h),fun h=>(hn _ h.1).elim⟩⟩
noncomputable def e38 (m : ℕ) (z : ℝ) : ℝ :=
  z ^ (m - 1)*Real.exp (-z) / ((m - 1).factorial : ℝ)
lemma f10 (m : ℕ) (hm : 1 ≤ m) {l : ℝ} (hl : l < 1) :
    (∫ z : ℝ in Set.Ioi 0,Real.exp (l*z)*e38 m z) =
      (1 - l)⁻¹ ^ m:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hk : 0 < (k : ℝ)+1:=by positivity
  have hr : 0 < 1 - l:=by linarith
  have h:=Real.integral_rpow_mul_exp_neg_mul_Ioi hk hr
  rw [Real.Gamma_nat_eq_factorial,one_div] at h
  have hleft (t : ℝ) : t ^ ((k : ℝ)+1 - 1)=t ^ k:=by
    rw [show (k : ℝ)+1 - 1=k by ring,Real.rpow_natCast]
  have hright : (1 - l)⁻¹ ^ ((k : ℝ)+1)=(1 - l)⁻¹ ^ k.succ:=by
    rw [← Nat.cast_succ,Real.rpow_natCast]
  simp_rw [hleft,hright] at h
  have heq : ∀ z : ℝ,Real.exp (l*z)*e38 k.succ z =
      (z^k*Real.exp (-((1 - l)*z))) / (k.factorial : ℝ):=by
    intro z
    rw [e38,Nat.succ_sub_one,← mul_div_assoc,
      mul_left_comm,← Real.exp_add]
    congr 4
    ring
  simp_rw [heq]
  rw [integral_div,h]
  field_simp
lemma c94 (m : ℕ) (hm : 2 ≤ m) :
    (∫ z : ℝ in Set.Ioi 0,Real.exp ((Real.exp 1 - 1) / m*z)*e38 m z) =
      (1 - (Real.exp 1 - 1) / m)⁻¹ ^ m:=by
  have hm' : (2 : ℝ) ≤ m:=by exact_mod_cast hm
  have h:=Real.exp_one_lt_three
  exact f10 m (by omega) ((div_lt_one (by positivity)).mpr (by linarith))
lemma b9 (m : ℕ) (hm : 2 ≤ m)
    (hlarge : 2*(Real.exp 1 - 1) ≤ m) :
    (∫ z : ℝ in Set.Ioi 0,Real.exp ((Real.exp 1 - 1) / m*z)*e38 m z) ≤
      Real.exp (2*(Real.exp 1 - 1)):=by
  rw [c94 m hm]
  have hm' : (0 : ℝ) < m:=by exact_mod_cast (show 0 < m by omega)
  set b:=Real.exp 1 - 1
  have hb : 0 ≤ b:=sub_nonneg.mpr (Real.one_le_exp (by norm_num))
  have hx : b / (m : ℝ) ≤ 1 / 2:=(div_le_iff₀ hm').mpr (by linarith)
  have hr : 0 < 1 - b / (m : ℝ):=by linarith
  have he : -Real.log (1 - b / (m : ℝ)) ≤ 2*(b / m):=by
    have hl:=Real.one_sub_inv_le_log_of_pos hr
    have hi : (1 - b / (m : ℝ))⁻¹ - 1 ≤ 2*(b / m):=by
      rw [sub_le_iff_le_add]
      rw [← one_div]
      apply (div_le_iff₀ hr).2
      nlinarith [mul_nonneg (div_nonneg hb hm'.le) (show 0 ≤ 1 - 2*(b / m) by linarith)]
    linarith
  calc
    _=Real.exp ((m : ℝ)*(-Real.log (1 - b / (m : ℝ)))):=by
      rw [Real.exp_nat_mul,Real.exp_neg,Real.exp_log hr]
    _ ≤ Real.exp (2*b):=by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ (m : ℝ)*(2*(b / m)):=mul_le_mul_of_nonneg_left he hm'.le
        _=_:=by field_simp
lemma e92 {R : Type*} [CommSemiring R] (x : R) (s : Multiset R) (k : ℕ) :
    (x ::ₘ s).esymm (k+1)=s.esymm (k+1)+x*s.esymm k:=by
  simp only [Multiset.esymm,Multiset.powersetCard_cons,Multiset.map_add,Multiset.sum_add,
    Multiset.map_map,Function.comp_def,Multiset.prod_cons,← Multiset.sum_map_mul_left]
lemma e58 {s : Multiset ℝ} (hs : ∀ x ∈ s,0 ≤ x) (k : ℕ) :
    0 ≤ s.esymm k:=by
  unfold Multiset.esymm
  apply Multiset.sum_nonneg
  intro x hx
  obtain ⟨t,ht,rfl⟩:=Multiset.mem_map.mp hx
  exact Multiset.prod_nonneg fun a ha=>hs a (Multiset.mem_of_le (Multiset.mem_powersetCard.mp ht).1 ha)
lemma e36 (a b : ℝ) {s : Multiset ℝ} (hs : ∀ x ∈ s,0 ≤ x) (k : ℕ) :
    (a ::ₘ b ::ₘ s).esymm k ≤ (((a+b) / 2) ::ₘ ((a+b) / 2) ::ₘ s).esymm k:=by
  rcases k with _ | _ | k
  · simp [Multiset.esymm]
  · have hzero (t : Multiset ℝ) : t.esymm 0=1:=by simp [Multiset.esymm]
    simp only [e92,hzero,mul_one]
    linarith
  · simp only [e92]
    have h:=mul_nonneg (sq_nonneg (a - b)) (e58 hs k)
    nlinarith only [h]
noncomputable def f8 {ι : Type*} [Fintype ι] (k : ℕ) (v : ι → ℝ) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset ι).powersetCard k,∏ i ∈ s,v i
lemma b32 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ) (hv : ∀ i,0 ≤ v i) (i j : ι) (hij : i ≠ j) (k : ℕ) :
    let u:=(v i+v j) / 2
    let w:=Function.update (Function.update v i u) j u
    (∀ a,0 ≤ w a) ∧ (∑ a,w a)=(∑ a,v a) ∧
      f8 k v ≤ f8 k w ∧
      (v i ≠ v j → (∑ a,(w a)^2) < (∑ a,(v a)^2)):=by
  dsimp only
  let u:=(v i+v j) / 2
  let w:=Function.update (Function.update v i u) j u
  let s:=(Finset.univ.erase j).erase i
  have his : i ∉ s:=Finset.notMem_erase _ _
  have hjs : j ∉ s:=fun h=>Finset.notMem_erase _ _ (Finset.mem_erase.mp h).2
  have hji : j ∉ Finset.cons i s his:=by simp [hij.symm,hjs]
  have hu : (Finset.univ : Finset ι)=Finset.cons j (Finset.cons i s his) hji:=by
    ext a
    simp only [Finset.mem_univ,Finset.mem_cons,true_iff]
    by_cases h₁ : a=j
    · exact Or.inl h₁
    by_cases h₂ : a=i
    · exact Or.inr (Or.inl h₂)
    exact Or.inr (Or.inr (by simp [s,h₁,h₂]))
  have hwi : w i=u:=by simp [w,hij]
  have hwj : w j=u:=by simp [w]
  have hwother (a : ι) (ha : a ∈ s) : w a=v a:=by
    have h₁:=(Finset.mem_erase.mp ha).1
    have h₂:=(Finset.mem_erase.mp ((Finset.mem_erase.mp ha).2)).1
    simp [w,Function.update_of_ne h₁,Function.update_of_ne h₂]
  have hsum (g : ℝ → ℝ) :
      (∑ a,g (w a))=g u+g u+∑ a ∈ s,g (v a):=by
    conv_lhs=>rw [show (Finset.univ : Finset ι)=_ from hu]
    simp only [Finset.sum_cons,hwi,hwj]
    rw [Finset.sum_congr rfl (fun a ha=>congrArg g (hwother a ha))]
    ring
  have hsum' (g : ℝ → ℝ) :
      (∑ a,g (v a))=g (v j)+g (v i)+∑ a ∈ s,g (v a):=by
    conv_lhs=>rw [show (Finset.univ : Finset ι)=_ from hu]
    simp only [Finset.sum_cons]
    ring
  have hval (f : ι → ℝ) : f8 k f =
      (f j ::ₘ f i ::ₘ s.val.map f).esymm k:=by
    unfold f8
    rw [← Finset.esymm_map_val,hu]
    simp only [Finset.cons_val,Multiset.map_cons]
  have hmap : s.val.map w=s.val.map v :=
    Multiset.map_congr rfl fun a ha=>hwother a (Finset.mem_def.mpr ha)
  change (∀ a,0 ≤ w a) ∧ _ ∧ _ ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · intro a
    by_cases h₁ : a=j
    · rw [h₁,hwj]; exact div_nonneg (add_nonneg (hv i) (hv j)) (by norm_num)
    by_cases h₂ : a=i
    · rw [h₂,hwi]; exact div_nonneg (add_nonneg (hv i) (hv j)) (by norm_num)
    rw [hwother a (by simp [s,h₁,h₂])]
    exact hv a
  · have h₁:=hsum id
    have h₂:=hsum' id
    dsimp [id] at h₁ h₂
    rw [h₁,h₂]
    dsimp [u]
    ring
  · rw [hval v,hval w,hmap,hwi,hwj]
    have h:=e36 (v j) (v i) (s:=s.val.map v)
      (fun a ha=>by obtain ⟨b,_,rfl⟩:=Multiset.mem_map.mp ha; exact hv b) k
    simpa only [add_comm (v j) (v i)] using h
  · intro hne
    rw [hsum (fun x=>x^2),hsum' (fun x=>x^2)]
    have hp:=sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    dsimp [u]
    nlinarith only [hp]
lemma f29 {m : ℕ} (hm : 0 < m) (k : ℕ) (v : Fin m → ℝ) (hv : ∀ i,0 ≤ v i) :
    f8 k v ≤ (m.choose k : ℝ)*((∑ i,v i) / m)^k:=by
  classical
  let T:=∑ i,v i
  let S : Set (Fin m → ℝ):={w | (∀ i,0 ≤ w i) ∧ ∑ i,w i=T}
  have hSv : v ∈ S:=⟨hv,rfl⟩
  have hcSum : Continuous (fun w : Fin m → ℝ=>∑ i,w i):=by fun_prop
  have hcE : Continuous (f8 (ι:=Fin m) k):=by
    unfold f8
    fun_prop
  have hScompact : IsCompact S:=by
    have he : S=Set.univ.pi (fun _=>Set.Icc 0 T) ∩ {w | (∑ i,w i)=T}:=by
      ext w
      constructor
      · rintro ⟨hw,ht⟩
        exact ⟨fun i _=>⟨hw i,ht ▸ Finset.single_le_sum (f:=w)
          (fun a _=>hw a) (Finset.mem_univ i)⟩,ht⟩
      · rintro ⟨hw,ht⟩
        exact ⟨fun i=>(hw i (Set.mem_univ _)).1,ht⟩
    rw [he]
    exact (isCompact_univ_pi fun _=>isCompact_Icc).inter_right
      (isClosed_eq hcSum continuous_const)
  obtain ⟨v₀,hv₀,hmax₀⟩:=hScompact.exists_isMaxOn ⟨v,hSv⟩ hcE.continuousOn
  let Smax:=S ∩ {w | f8 k w=f8 k v₀}
  have hSc : IsCompact Smax:=hScompact.inter_right (isClosed_eq hcE continuous_const)
  have hcont : Continuous (fun w : Fin m → ℝ=>∑ i,(w i)^2):=by fun_prop
  obtain ⟨z,hz,hzmin⟩:=hSc.exists_isMinOn ⟨v₀,hv₀,rfl⟩ hcont.continuousOn
  have hzS : z ∈ S:=hz.1
  have hzmax : f8 k z=f8 k v₀:=hz.2
  have hzconst (i j : Fin m) : z i=z j:=by
    by_contra hne
    have hij : i ≠ j:=fun he=>hne (congrArg z he)
    obtain ⟨hp,hsum,he,hsq⟩:=b32 z hzS.1 i j hij k
    let w:=Function.update (Function.update z i ((z i+z j) / 2)) j ((z i+z j) / 2)
    have hwS : w ∈ S:=⟨hp,hsum.trans hzS.2⟩
    have hwMax : w ∈ Smax:=⟨hwS,le_antisymm (isMaxOn_iff.mp hmax₀ w hwS)
      (hzmax ▸ he)⟩
    exact (not_lt_of_ge (isMinOn_iff.mp hzmin w hwMax)) (hsq hne)
  have hzavg (j : Fin m) : z j=T / m:=by
    have hs : (∑ i,z i)=(m : ℝ)*z j:=by
      rw [Finset.sum_congr rfl (fun i _=>hzconst i j)]
      simp
    apply (eq_div_iff (by exact_mod_cast hm.ne')).2
    rw [mul_comm,← hs]
    exact hzS.2
  calc
    _ ≤ f8 k v₀:=isMaxOn_iff.mp hmax₀ _ hSv
    _=f8 k z:=hzmax.symm
    _=_:=by
      unfold f8
      have hprod (s : Finset (Fin m)) : (∏ i ∈ s,z i)=(T / m) ^ s.card:=by
        simp_rw [hzavg,Finset.prod_const]
      rw [Finset.sum_congr rfl (fun s hs=>by
        rw [hprod,(Finset.mem_powersetCard.mp hs).2])]
      simp [T]
def f27 {n : ℕ} (p : Profile n) (s : Finset (Fin n × Fin n)) (m w : Fin n) : Prop :=
  (m,w) ∈ s ∧ ∀ u,(u,w) ∈ s → p.womanRank w m ≤ p.womanRank w u
def f3 {n : ℕ} (p : Profile n) (A : Admissibility n)
    (s : Finset (Fin n × Fin n)) (m w : Fin n) : Prop :=
  (∀ z,¬ f27 p s m z) ∧ A (m,w) ∧ (m,w) ∉ s ∧
    ∀ z,A (m,z) → (m,z) ∉ s → p.manRank m w ≤ p.manRank m z
def f25 {n : ℕ} (p : Profile n) (A : Admissibility n)
    (s t : Finset (Fin n × Fin n)) : Prop :=
  ∃ m w,f3 p A s m w ∧ t=insert (m,w) s
def e72 {n : ℕ} (p : Profile n) (A : Admissibility n) :
    Finset (Fin n × Fin n) → Prop :=
  Relation.ReflTransGen (f25 p A) ∅
lemma e7 {n : ℕ} {p : Profile n} {s : Finset (Fin n × Fin n)} {m w : Fin n}
    (h : (m,w) ∈ s) : ∃ u,f27 p s u w:=by
  classical
  let I:=(Finset.univ.filter (fun u=>(u,w) ∈ s)).map (p.womanRank w).toEmbedding
  have hI (v : Fin n) : p.womanRank w v ∈ I ↔ (v,w) ∈ s:=by simp [I]
  have hne : I.Nonempty:=⟨_,(hI m).mpr h⟩
  let u:=(p.womanRank w).symm (I.min' hne)
  have hu : p.womanRank w u=I.min' hne:=(p.womanRank w).apply_symm_apply _
  refine ⟨u,(hI u).mp (hu.symm ▸ I.min'_mem hne),?_⟩
  intro v hv
  rw [hu]
  exact I.min'_le _ ((hI v).mpr hv)
lemma d21 {n : ℕ} {p : Profile n} {s t : Finset (Fin n × Fin n)}
    (hst : s ⊆ t) {m w : Fin n} (h : f27 p t m w) (hs : (m,w) ∈ s) :
    f27 p s m w:=⟨hs,fun u hu=>h.2 u (hst hu)⟩
lemma e32 {n : ℕ} {p : Profile n} {A : Admissibility n}
    {s : Finset (Fin n × Fin n)} (hs : e72 p A s) :
    (∀ e ∈ s,A e) ∧
    (∀ m w v,f27 p s m w → f27 p s m v → w=v) ∧
    (∀ m w z,(m,w) ∈ s → A (m,z) → p.manRank m z < p.manRank m w → (m,z) ∈ s):=by
  classical
  induction hs with
  | refl=>simp [f27]
  | @tail s t hs ht ih =>
    obtain ⟨m,w,hs₁,rfl⟩:=ht
    have hsub : s ⊆ insert (m,w) s:=Finset.subset_insert _ _
    refine ⟨?_,?_,?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact hs₁.2.1
      · exact ih.1 _ he
    · intro u z v hz hv
      rcases Finset.mem_insert.mp hz.1 with he | he
      · have hm : u=m:=congrArg Prod.fst he
        have hw : z=w:=congrArg Prod.snd he
        subst u
        subst z
        rcases Finset.mem_insert.mp hv.1 with hv' | hv'
        · exact (congrArg Prod.snd hv').symm
        · exact (hs₁.1 v (d21 hsub hv hv')).elim
      · rcases Finset.mem_insert.mp hv.1 with he' | he'
        · have hm : u=m:=congrArg Prod.fst he'
          subst u
          exact (hs₁.1 z (d21 hsub hz he)).elim
        · exact ih.2.1 u z v (d21 hsub hz he)
            (d21 hsub hv he')
    · intro u v z huv hz hlt
      rcases Finset.mem_insert.mp huv with he | he
      · have hm : u=m:=congrArg Prod.fst he
        have hw : v=w:=congrArg Prod.snd he
        subst u
        subst v
        by_cases h : (m,z) ∈ s
        · exact hsub h
        · exact (not_lt_of_ge (hs₁.2.2.2 z hz h) hlt).elim
      · exact hsub (ih.2.2 u v z he hz hlt)
noncomputable def f1 {n : ℕ} (p : Profile n) (A : Admissibility n)
    (s : Finset (Fin n × Fin n)) (hs : e72 p A s) : PartialMatching n:=by
  classical
  refine ⟨s.filter (fun e=>f27 p s e.1 e.2),?_,?_⟩
  · rintro ⟨u,w⟩ hu ⟨v,z⟩ hv h
    change u=v at h
    subst v
    exact Prod.ext rfl ((e32 hs).2.1 _ _ _
      (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2)
  · rintro ⟨u,w⟩ hu ⟨v,z⟩ hv h
    change w=z at h
    subst z
    have hu' : f27 p s u w:=(Finset.mem_filter.mp hu).2
    have hv' : f27 p s v w:=(Finset.mem_filter.mp hv).2
    exact Prod.ext ((p.womanRank w).injective (le_antisymm (hu'.2 v hv'.1) (hv'.2 u hu'.1))) rfl
lemma d71 {n : ℕ} {p : Profile n} {A : Admissibility n}
    {s : Finset (Fin n × Fin n)} (hs : e72 p A s) (m w : Fin n) :
    (m,w) ∈ (f1 p A s hs).pairs ↔ f27 p s m w:=by
  classical
  change (m,w) ∈ s.filter (fun e=>f27 p s e.1 e.2) ↔ _
  exact Finset.mem_filter.trans ⟨fun h=>h.2,fun h=>⟨h.1,h⟩⟩
lemma f7 {n : ℕ} {p : Profile n} {A : Admissibility n}
    {s : Finset (Fin n × Fin n)} (hs : e72 p A s)
    (hterminal : ∀ t,¬ f25 p A s t) :
    IsPartialStable p A (f1 p A s hs):=by
  classical
  have hinv:=e32 hs
  refine ⟨?_,?_⟩
  · rintro ⟨m,w⟩ he
    exact hinv.1 _ ((d71 hs m w).mp he).1
  · rintro m w ⟨ha,hm,hw⟩
    have hproposed : (m,w) ∈ s:=by
      by_contra hno
      have hfree : ∀ z,¬ f27 p s m z:=by
        intro z hz
        exact hno (hinv.2.2 m z w hz.1 ha (hm z ((d71 hs m z).mpr hz)))
      let I:=(Finset.univ.filter (fun z=>A (m,z) ∧ (m,z) ∉ s)).map
        (p.manRank m).toEmbedding
      have hI (z : Fin n) : p.manRank m z ∈ I ↔ A (m,z) ∧ (m,z) ∉ s:=by simp [I]
      have hi : I.Nonempty:=⟨_,(hI w).mpr ⟨ha,hno⟩⟩
      let z:=(p.manRank m).symm (I.min' hi)
      have hz : p.manRank m z=I.min' hi:=(p.manRank m).apply_symm_apply _
      have hz':=(hI z).mp (hz.symm ▸ I.min'_mem hi)
      apply hterminal (insert (m,z) s)
      refine ⟨m,z,⟨hfree,hz'.1,hz'.2,?_⟩,rfl⟩
      intro v hv hv'
      rw [hz]
      exact I.min'_le _ ((hI v).mpr ⟨hv,hv'⟩)
    obtain ⟨u,hu⟩:=e7 (p:=p) hproposed
    exact (not_lt_of_ge (hu.2 _ hproposed)) (hw u ((d71 hs u w).mpr hu))
lemma e56 {n : ℕ} {p : Profile n} {A : Admissibility n}
    {s : Finset (Fin n × Fin n)} (hs : e72 p A s)
    {N : PartialMatching n} (hN : IsPartialStable p A N) :
    (∀ m w,(m,w) ∈ s → ∀ v,(m,v) ∈ N.pairs →
      p.manRank m w ≤ p.manRank m v) ∧
    ∀ m w,(m,w) ∈ s → (m,w) ∈ N.pairs → f27 p s m w:=by
  classical
  have held {t : Finset (Fin n × Fin n)} (hA : ∀ e ∈ t,A e)
      (hgood : ∀ m w,(m,w) ∈ t → ∀ v,(m,v) ∈ N.pairs →
        p.manRank m w ≤ p.manRank m v)
      (m w : Fin n) (ht : (m,w) ∈ t) (hmw : (m,w) ∈ N.pairs) : f27 p t m w:=by
    refine ⟨ht,fun u hu=>le_of_not_gt fun hbetter=>?_⟩
    apply hN.2 u w
    refine ⟨hA _ hu,?_,?_⟩
    · intro v hv
      apply lt_of_le_of_ne (hgood _ _ hu _ hv)
      intro he
      have h : w=v:=(p.manRank u).injective he
      subst v
      have h' : u=m:=congrArg Prod.fst (N.right_inj hv hmw rfl)
      subst u
      exact (lt_irrefl _) hbetter
    · intro v hv
      have h : v=m:=congrArg Prod.fst (N.right_inj hv hmw rfl)
      rwa [h]
  induction hs with
  | refl=>simp
  | @tail s t hst hstep ih =>
    have hi:=e32 (show e72 p A t from hst.tail hstep)
    obtain ⟨m,w,he,rfl⟩:=hstep
    have hgood (u v : Fin n) (hu : (u,v) ∈ insert (m,w) s) (z : Fin n)
        (hz : (u,z) ∈ N.pairs) : p.manRank u v ≤ p.manRank u z:=by
      rcases Finset.mem_insert.mp hu with heq | hu
      · have h₁ : u=m:=congrArg Prod.fst heq
        have h₂ : v=w:=congrArg Prod.snd heq
        subst u
        subst v
        by_cases hpast : (m,z) ∈ s
        · exact (he.1 z (ih.2 m z hpast hz)).elim
        · exact he.2.2.2 _ (hN.1 _ hz) hpast
      · exact ih.1 _ _ hu _ hz
    exact ⟨hgood,held hi.1 hgood⟩
lemma f0 {n : ℕ} {p : Profile n} {A : Admissibility n}
    {s : Finset (Fin n × Fin n)} (hs : e72 p A s)
    (hterminal : ∀ t,¬ f25 p A s t)
    {N : PartialMatching n} (hN : IsPartialStable p A N)
    (m w : Fin n) (h : (m,w) ∈ N.pairs) :
    ∃ v,(m,v) ∈ (f1 p A s hs).pairs ∧ p.manRank m v ≤ p.manRank m w:=by
  classical
  have hadm:=hN.1 _ h
  have hgood:=e56 hs hN
  by_cases hs' : (m,w) ∈ s
  · exact ⟨w,(d71 hs m w).mpr (hgood.2 _ _ hs' h),le_rfl⟩
  · have hfree : ¬ (∀ v,¬ f27 p s m v):=by
      intro hf
      let I:=(Finset.univ.filter (fun z=>A (m,z) ∧ (m,z) ∉ s)).map
        (p.manRank m).toEmbedding
      have hI (z : Fin n) : p.manRank m z ∈ I ↔ A (m,z) ∧ (m,z) ∉ s:=by simp [I]
      have hi : I.Nonempty:=⟨_,(hI w).mpr ⟨hadm,hs'⟩⟩
      let z:=(p.manRank m).symm (I.min' hi)
      have hz : p.manRank m z=I.min' hi:=(p.manRank m).apply_symm_apply _
      have hz':=(hI z).mp (hz.symm ▸ I.min'_mem hi)
      apply hterminal (insert (m,z) s)
      refine ⟨m,z,⟨hf,hz'.1,hz'.2,?_⟩,rfl⟩
      intro v hv hv'
      rw [hz]
      exact I.min'_le _ ((hI v).mpr ⟨hv,hv'⟩)
    push Not at hfree
    obtain ⟨v,hv⟩:=hfree
    exact ⟨v,(d71 hs m v).mpr hv,hgood.1 _ _ hv.1 _ h⟩
lemma c79 {n : ℕ} (p : Profile n) (A : Admissibility n)
    (M : Matching n) (m w : Fin n) :
    IsPartialBlockingPair p A M.toPartialMatching m w ↔
      A (m,w) ∧ p.manRank m w < p.manRank m (M m) ∧
        p.womanRank w m < p.womanRank w (M.symm w):=by
  unfold IsPartialBlockingPair
  simp only [mem_toPartialMatching_pairs]
  exact ⟨fun h=>⟨h.1,h.2.1 _ rfl,h.2.2 _ (M.apply_symm_apply w)⟩,
    fun h=>⟨h.1,fun v hv=>hv ▸ h.2.1,
      fun u hu=>(M.eq_symm_apply.mpr hu) ▸ h.2.2⟩⟩
lemma e70 {n : ℕ} (p : Profile n) (A : Admissibility n) (m u v : Fin n)
    (hu : A (m,u)) (h : p.manRank m u < p.manRank m v) :
    wifeRank p A m u < wifeRank p A m v:=by
  classical
  unfold wifeRank
  apply Nat.add_lt_add_left
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · intro z hz
    have hz':=(Finset.mem_filter.mp hz).2
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at *
    exact ⟨hz'.1,hz'.2.trans h⟩
  · intro he
    have hin : u ∈ Finset.univ.filter (fun z=>A (m,z) ∧ p.manRank m z < p.manRank m v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu,h⟩
    have hbad:=(Finset.mem_filter.mp (he.symm ▸ hin)).2.2
    exact (lt_irrefl _) hbad
lemma d66 {n : ℕ} {p : Profile n} {A : Admissibility n} {M : Matching n}
    (hM : IsPartialStable p A M.toPartialMatching) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ m,σ m ≠ m → d1 p A M m=some (σ m))
    (hne : σ ≠ Equiv.refl _) :
    IsPartialStable p A (Matching.toPartialMatching (σ.trans M)) ∧
      totalWifeRank p A M.toPartialMatching < totalWifeRank p A (Matching.toPartialMatching (σ.trans M)):=by
  classical
  let N:=σ.trans M
  have hnew (m : Fin n) : N m=M (σ m):=rfl
  have hnewInv (w : Fin n) : N.symm w=σ.symm (M.symm w):=rfl
  have hOld (m : Fin n) : A (m,M m):=hM.1 _ (mem_toPartialMatching_pairs _ _ _ |>.mpr rfl)
  have hmove (m : Fin n) (hm : σ m ≠ m) :
      c95 p A M m (N m) ∧
      ∀ w,c95 p A M m w → p.manRank m (N m) ≤ p.manRank m w :=
    ((c56 p A M m).2 (σ m)).mp (hσ m hm)
  have hwomen (w : Fin n) : p.womanRank w (N.symm w) ≤ p.womanRank w (M.symm w):=by
    by_cases hw : N.symm w=M.symm w
    · rw [hw]
    have h : σ (N.symm w)=M.symm w:=by rw [hnewInv,σ.apply_symm_apply]
    have hc:=(hmove _ (h ▸ Ne.symm hw)).1.2.2
    simpa only [N.apply_symm_apply] using hc.le
  have hwife (m : Fin n) (hm : σ m ≠ m) :
      p.womanRank (M m) (N.symm (M m)) < p.womanRank (M m) m:=by
    have he : σ (N.symm (M m))=m:=by rw [hnewInv,σ.apply_symm_apply,M.symm_apply_apply]
    have hn : σ (N.symm (M m)) ≠ N.symm (M m):=by
      rw [he]
      intro h
      exact hm ((congrArg σ h).trans he)
    have hc:=(hmove _ hn).1.2.2
    simpa only [N.apply_symm_apply,M.symm_apply_apply] using hc
  have hold_block {m w : Fin n} (ha : A (m,w))
      (h : p.manRank m w < p.manRank m (M m)) :
      p.womanRank w (M.symm w) ≤ p.womanRank w m:=by
    apply le_of_not_gt
    intro hw
    exact hM.2 m w ((c79 p A M m w).mpr ⟨ha,h,hw⟩)
  refine ⟨?_,?_⟩
  · refine ⟨?_,?_⟩
    · rintro ⟨m,w⟩ hw
      rw [← (mem_toPartialMatching_pairs N m w).mp hw]
      by_cases hm : σ m=m
      · rw [hnew,hm]
        exact hOld m
      · exact (hmove m hm).1.1
    · intro m w hb
      obtain ⟨ha,hm,hw⟩:=(c79 p A N m w).mp hb
      have hw':=hw.trans_le (hwomen w)
      by_cases hfix : σ m=m
      · have hm' : p.manRank m w < p.manRank m (M m):=by simpa only [hnew,hfix] using hm
        exact (not_lt_of_ge (hold_block ha hm')) hw'
      · rcases lt_trichotomy (p.manRank m w) (p.manRank m (M m)) with h | h | h
        · exact (not_lt_of_ge (hold_block ha h)) hw'
        · have he:=(p.manRank m).injective h
          subst w
          exact (not_lt_of_ge (hwife m hfix).le) hw
        · exact (not_lt_of_ge ((hmove m hfix).2 w ⟨ha,h,hw'⟩)) hm
  · simp only [totalWifeRank,Matching.toPartialMatching,Finset.sum_map]
    change (∑ m,wifeRank p A m (M m)) < ∑ m,wifeRank p A m (N m)
    have hrank (m : Fin n) (hm : σ m ≠ m) :
        wifeRank p A m (M m) < wifeRank p A m (N m) :=
      e70 p A m _ _ (hOld m) (hmove m hm).1.2.1
    have hsome : ∃ m,σ m ≠ m:=by
      by_contra! h
      exact hne (Equiv.ext h)
    obtain ⟨m,hm⟩:=hsome
    refine Finset.sum_lt_sum (fun u _=>?_) ⟨m,Finset.mem_univ _,hrank m hm⟩
    by_cases hu : σ u=u
    · rw [hnew,hu]
    · exact (hrank u hu).le
def f22 (d : ℕ) (T : ℝ) : Set (Fin d → ℝ) :=
  {x | (∀ i,0 ≤ x i) ∧ ∑ i,x i ≤ T}
lemma c60 (d : ℕ) (T : ℝ) : MeasurableSet (f22 d T):=by
  change MeasurableSet ({x : Fin d → ℝ | ∀ i,0 ≤ x i} ∩ {x | ∑ i,x i ≤ T})
  apply MeasurableSet.inter
  · rw [show {x : Fin d → ℝ | ∀ i,0 ≤ x i}=⋂ i,{x | 0 ≤ x i} by ext; simp]
    exact MeasurableSet.iInter fun i=>measurableSet_le measurable_const (measurable_pi_apply i)
  · apply measurableSet_le _ measurable_const
    fun_prop
lemma e4 (d : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    volume (f22 d T)=ENNReal.ofReal (T^d / d.factorial):=by
  classical
  induction d generalizing T with
  | zero =>
    have h : f22 0 T=Set.univ:=by
      ext x
      simp [f22,hT]
    rw [h,Measure.volume_pi_eq_dirac]
    simp
  | succ d ih =>
    let e:=MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1)=>ℝ) (0 : Fin (d+1))
    have he : MeasurePreserving e:=volume_preserving_piFinSuccAbove _ _
    let S : Set (ℝ × (Fin d → ℝ)) :=
      {y | 0 ≤ y.1 ∧ y.2 ∈ f22 d (T - y.1)}
    have hS : S=e.symm ⁻¹' f22 (d+1) T:=by
      ext ⟨t,x⟩
      simp only [S,Set.mem_ofPred_eq,Set.mem_preimage,f22,
        MeasurableEquiv.piFinSuccAbove_symm_apply,e,Fin.insertNthEquiv,Equiv.coe_fn_mk]
      rw [Fin.forall_fin_succ,Fin.sum_univ_succ]
      simp only [Fin.insertNth_apply_same,← Fin.succAbove_zero,Fin.insertNth_apply_succAbove]
      constructor
      · rintro ⟨ht,hx,hs⟩
        exact ⟨⟨ht,hx⟩,by linarith⟩
      · rintro ⟨⟨ht,hx⟩,hs⟩
        exact ⟨ht,hx,by linarith⟩
    have hSm : MeasurableSet S:=hS ▸ (e.symm.measurable (c60 _ _))
    have hvol : volume (f22 (d+1) T) =
        ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) S:=by
      rw [hS]
      exact ((he.symm e).measure_preimage (c60 _ _).nullMeasurableSet).symm
    rw [hvol,Measure.prod_apply hSm]
    have hf (t : ℝ) : (volume : Measure (Fin d → ℝ)) (Prod.mk t ⁻¹' S) =
        (Set.Icc 0 T).indicator (fun y=>ENNReal.ofReal ((T - y)^d / d.factorial)) t:=by
      by_cases ht : t ∈ Set.Icc 0 T
      · rw [Set.indicator_of_mem ht,← ih _ (sub_nonneg.mpr ht.2)]
        congr 1
        ext y
        simp [S,ht.1]
      · rw [Set.indicator_of_notMem ht]
        have hE : Prod.mk t ⁻¹' S=∅:=by
          refine Set.eq_empty_iff_forall_notMem.mpr fun y hy=>?_
          obtain ⟨h₁,h₂⟩:=hy
          have h₃ : t ≤ T:=by
            have hsum:=h₂.2
            have hsum₀ : 0 ≤ ∑ i,y i:=Finset.sum_nonneg fun i _=>h₂.1 i
            linarith
          exact ht ⟨h₁,h₃⟩
        rw [hE,measure_empty]
    simp_rw [hf]
    rw [lintegral_indicator measurableSet_Icc]
    have hc : Continuous (fun y : ℝ=>(T - y)^d / (d.factorial : ℝ)):=by fun_prop
    have hi : IntegrableOn (fun y : ℝ=>(T - y)^d / (d.factorial : ℝ)) (Set.Icc 0 T) :=
      hc.continuousOn.integrableOn_compact isCompact_Icc
    have hn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Icc 0 T)]
        (fun y : ℝ=>(T - y)^d / (d.factorial : ℝ)):=by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      exact div_nonneg (pow_nonneg (sub_nonneg.mpr hy.2) _) (by positivity)
    rw [← ofReal_integral_eq_lintegral_ofReal hi hn,← restrict_Ioc_eq_restrict_Icc,
      ← intervalIntegral.integral_of_le hT,intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ=>x^d) T,
      sub_self,sub_zero,integral_pow,zero_pow (Nat.succ_ne_zero _),sub_zero]
    norm_cast
    rw [Nat.factorial_succ,Nat.cast_mul,← div_div]
def f17 (d : ℕ) : Set (Fin d → ℝ):=Set.univ.pi fun _=>Set.Icc 0 1
def e50 (d : ℕ) (T : ℝ) : Set (Fin d → ℝ) :=
  f17 d ∩ {x | T - ∑ i,x i ∈ Set.Icc (0 : ℝ) 1}
lemma a88 (d : ℕ) (T : ℝ) : MeasurableSet (e50 d T):=by
  apply MeasurableSet.inter (MeasurableSet.univ_pi fun _=>measurableSet_Icc)
  exact measurableSet_Icc.preimage (show Measurable (fun x : Fin d → ℝ=>T - ∑ i,x i)
    by fun_prop)
lemma c9 (d : ℕ) (T : ℝ) :
    e50 d T ⊆ f22 d T:=by
  rintro x ⟨hx,hT⟩
  refine ⟨fun i=>(hx i (Set.mem_univ i)).1,?_⟩
  exact sub_nonneg.mp hT.1
noncomputable def e85 (d : ℕ) (T : ℝ) : ENNReal :=
  if T=0 then 1 else volume (e50 d T) / volume (f22 d T)
lemma b93 (d : ℕ) {T : ℝ} (hT : 0 < T) :
    volume (e50 d T) =
      ENNReal.ofReal (T^d / d.factorial)*e85 d T:=by
  rw [e85,if_neg hT.ne',← e4 d T hT.le,mul_comm,
    ENNReal.div_mul_cancel]
  · rw [e4 d T hT.le]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  · rw [e4 d T hT.le]
    exact ENNReal.ofReal_ne_top
lemma c0 (d : ℕ) :
    MeasurePreserving (fun y : ℝ × (Fin d → ℝ)=>(y.1+∑ i,y.2 i,y.2)):=by
  let f (x : Fin d → ℝ):=∑ i,x i
  have hf : Measurable f:=by unfold f; fun_prop
  let g:=fun y : ℝ × (Fin d → ℝ)=>(y.1+f y.2,y.2)
  have hg : Measurable g:=(measurable_fst.add (hf.comp measurable_snd)).prodMk measurable_snd
  refine ⟨hg,?_⟩
  change (Measure.prod volume volume).map g=Measure.prod volume volume
  ext E hE
  rw [Measure.map_apply hg hE,Measure.prod_apply_symm (hg hE),Measure.prod_apply_symm hE]
  apply lintegral_congr
  intro x
  have he : (fun t : ℝ=>(t,x)) ⁻¹' (g ⁻¹' E) =
      (fun t : ℝ=>t+f x) ⁻¹' ((fun t : ℝ=>(t,x)) ⁻¹' E):=rfl
  rw [he,measure_preimage_add_right]
lemma c64 (d : ℕ) (B : Set ℝ) (hB : MeasurableSet B) :
    ((volume : Measure (Fin (d+1) → ℝ)).restrict (f17 (d+1))).map
        (fun x=>∑ i,x i) B =
      ∫⁻ T in B,volume (e50 d T):=by
  let e:=MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1)=>ℝ) (0 : Fin (d+1))
  let g:=fun y : ℝ × (Fin d → ℝ)=>(y.1+∑ i,y.2 i,y.2)
  let S : Set (ℝ × (Fin d → ℝ)):={y | y.1 ∈ B ∧ y.2 ∈ e50 d y.1}
  have hS : MeasurableSet S:=by
    have hsum : Measurable (fun y : ℝ × (Fin d → ℝ)=>y.1 - ∑ i,y.2 i):=by fun_prop
    have hcube : MeasurableSet (f17 d):=MeasurableSet.univ_pi fun _=>measurableSet_Icc
    exact (measurable_fst hB).inter ((measurable_snd hcube).inter (hsum measurableSet_Icc))
  have he : MeasurePreserving e volume volume:=volume_preserving_piFinSuccAbove _ _
  have hg : MeasurePreserving g volume volume:=c0 d
  have hcomp:=hg.comp he
  have hr : (fun x : Fin (d+1) → ℝ=>∑ i,x i) ⁻¹' B ∩ f17 (d+1) =
      (g ∘ e) ⁻¹' S:=by
    ext x
    simp only [g,e,Function.comp_apply,Set.mem_preimage,Set.mem_inter_iff,S,
      Set.mem_ofPred_eq,e50,f17,Set.mem_pi,Set.mem_univ,true_implies,
      MeasurableEquiv.piFinSuccAbove_apply,Fin.insertNthEquiv,Equiv.symm_mk,Equiv.coe_fn_mk]
    rw [Fin.sum_univ_succ,Fin.forall_fin_succ]
    simp only [add_sub_cancel_right]
    tauto
  have hsum : Measurable (fun x : Fin (d+1) → ℝ=>∑ i,x i):=by fun_prop
  rw [Measure.map_apply hsum hB,Measure.restrict_apply (hsum hB),hr,
    hcomp.measure_preimage hS.nullMeasurableSet]
  change ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) S=_
  rw [Measure.prod_apply hS,← lintegral_indicator hB]
  apply lintegral_congr
  intro T
  by_cases h : T ∈ B <;> simp [S,h]
lemma b67 (d : ℕ) (T : ℝ)
    (h : ¬ T ∈ Set.Icc (0 : ℝ) (d+1)) :
    e50 d T=∅:=by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx=>?_
  have h₁ : 0 ≤ ∑ i,x i:=Finset.sum_nonneg fun i _=>(hx.1 i (Set.mem_univ i)).1
  have h₂ : (∑ i,x i) ≤ d:=by
    calc
      _ ≤ ∑ _ : Fin d,(1 : ℝ):=Finset.sum_le_sum fun i _=>(hx.1 i (Set.mem_univ i)).2
      _=_:=by simp
  have h₃ : T - ∑ i,x i ∈ Set.Icc (0 : ℝ) 1:=hx.2
  exact h ⟨by linarith [h₃.1],by linarith [h₃.2]⟩
lemma e33 (d : ℕ) (B : Set ℝ) (hB : MeasurableSet B) :
    ((volume : Measure (Fin (d+1) → ℝ)).restrict (f17 (d+1))).map
        (fun x=>∑ i,x i) B =
      ∫⁻ T in B ∩ Set.Ioc 0 ((d : ℝ)+1),
        ENNReal.ofReal (T^d / d.factorial)*e85 d T:=by
  rw [c64 d B hB,Set.inter_comm B,← Measure.restrict_restrict measurableSet_Ioc,
    ← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr_ae
  have hz : ∀ᵐ T : ℝ ∂(volume : Measure ℝ).restrict B,T ≠ 0:=by
    apply ae_iff.mpr
    simpa using (measure_singleton (μ:=(volume : Measure ℝ).restrict B) (0 : ℝ))
  filter_upwards [hz] with T hT
  by_cases h : T ∈ Set.Ioc (0 : ℝ) (d+1)
  · rw [Set.indicator_of_mem h,b93 d h.1]
  · rw [Set.indicator_of_notMem h,b67 d T,measure_empty]
    intro h'
    exact h ⟨lt_of_le_of_ne h'.1 (Ne.symm hT),h'.2⟩
lemma d16 {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i,MeasurableSpace (α i)] (μ : ∀ i,Measure (α i)) [∀ i,IsProbabilityMeasure (μ i)]
    (E : ∀ i,Set (α i)) (hE : ∀ i,MeasurableSet (E i)) :
    ProbabilityTheory.cond (Measure.pi μ) (Set.univ.pi E) =
      Measure.pi (fun i=>ProbabilityTheory.cond (μ i) (E i)):=by
  classical
  have (i : ι) : IsFiniteMeasure (ProbabilityTheory.cond (μ i) (E i)):=by
    refine ⟨?_⟩
    rw [ProbabilityTheory.cond_apply (hE i),Set.inter_univ]
    exact lt_of_le_of_lt (ENNReal.inv_mul_le_one _) ENNReal.one_lt_top
  symm
  apply Measure.pi_eq
  intro G hG
  rw [ProbabilityTheory.cond_apply (MeasurableSet.univ_pi hE),← Set.pi_inter_distrib,
    Measure.pi_pi,Measure.pi_pi,ENNReal.prod_inv_distrib (fun i _ j _ _=>Or.inr (measure_ne_top _ _)),
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _=>(ProbabilityTheory.cond_apply (hE i) (μ i) (G i)).symm
lemma c65 (n u : ℕ) (hu : 0 < u) (hun : u ≤ n) :
    (n.choose u : ℝ) ≤ (Real.exp 1*n / u)^u:=by
  have hn : 0 < (n : ℝ):=by exact_mod_cast (hu.trans_le hun)
  have hu' : 0 < (u : ℝ):=by exact_mod_cast hu
  let x:=(u : ℝ) / n
  have hx : 0 < x:=div_pos hu' hn
  have hterm : (n.choose u : ℝ)*x^u ≤ (x+1)^n:=by
    rw [add_pow]
    have hs:=Finset.single_le_sum (f:=fun j : ℕ =>
      x ^ j*(1 : ℝ) ^ (n - j)*↑(n.choose j))
      (fun j _=>by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hun))
    simpa [mul_comm] using hs
  have hpow : (x+1)^n ≤ Real.exp u:=by
    calc
      (x+1)^n ≤ (Real.exp x)^n :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp x]) _
      _=Real.exp u:=by
        rw [← Real.exp_nat_mul]
        congr 1
        dsimp [x]
        field_simp
  have h:=(le_div_iff₀ (pow_pos hx u)).mpr (hterm.trans hpow)
  rw [← Real.exp_one_pow,← div_pow] at h
  rwa [show Real.exp 1 / x=Real.exp 1*n / u by dsimp [x]; field_simp] at h
lemma d70 (n : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))] :
    Measurable (Tuple.sort : (Fin n → ℝ) → Equiv.Perm (Fin n)):=by
  apply measurable_to_countable'
  intro σ
  have hm : MeasurableSet {x : Fin n → ℝ | Monotone (x ∘ σ)}:=by
    rw [show {x : Fin n → ℝ | Monotone (x ∘ σ)} =
      ⋂ i : Fin n,⋂ j : Fin n,⋂ (_ : i ≤ j),{x | x (σ i) ≤ x (σ j)} by
        ext x
        simp [Monotone]]
    exact MeasurableSet.iInter fun i=>MeasurableSet.iInter fun j=>MeasurableSet.iInter
      fun _=>measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
  have ht : MeasurableSet {x : Fin n → ℝ |
      ∀ i j,i < j → x (σ i)=x (σ j) → σ i < σ j}:=by
    rw [show {x : Fin n → ℝ | ∀ i j,i < j → x (σ i)=x (σ j) → σ i < σ j} =
      ⋂ i : Fin n,⋂ j : Fin n,⋂ (_ : i < j),⋂ (_ : ¬ σ i < σ j),
        {x | x (σ i) ≠ x (σ j)} by
          ext x
          simp only [Set.mem_iInter,Set.mem_ofPred_eq]
          exact ⟨fun h i j hij hn he=>hn (h i j hij he),
            fun h i j hij he=>by by_contra hn; exact h i j hij hn he⟩]
    exact MeasurableSet.iInter fun i=>MeasurableSet.iInter fun j=>MeasurableSet.iInter
      fun _=>MeasurableSet.iInter fun _ =>
        (measurableSet_eq_fun (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))).compl
  convert hm.inter ht using 1
  ext x
  exact eq_comm.trans Tuple.eq_sort_iff
lemma d91 {ι : Type*} [Fintype ι] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] :
    ∀ᵐ x : ι → ℝ ∂Measure.pi (fun _ : ι=>ν),Function.Injective x:=by
  let μ : Measure (ι → ℝ):=Measure.pi (fun _ : ι=>ν)
  have hpair (i j : ι) (hij : i ≠ j) : ∀ᵐ x ∂μ,x i ≠ x j:=by
    have hi:=measurable_pi_apply (X:=fun _ : ι=>ℝ) i
    have hj:=measurable_pi_apply (X:=fun _ : ι=>ℝ) j
    have hind : ProbabilityTheory.iIndepFun (fun i (x : ι → ℝ)=>x i) μ :=
      ProbabilityTheory.iIndepFun_pi (fun _=>aemeasurable_id)
    have hmap:=(hind.indepFun hij).map_prod_eq_prod_map_map hi.aemeasurable hj.aemeasurable
    have heval (i : ι) : μ.map (fun x=>x i)=ν:=(measurePreserving_eval _ i).map_eq
    rw [heval i,heval j] at hmap
    let D:={xy : ℝ × ℝ | xy.1=xy.2}
    have hD : MeasurableSet D:=measurableSet_eq_fun measurable_fst measurable_snd
    have hzero : (ν.prod ν) D=0:=by
      rw [Measure.prod_apply hD]
      have hf (x : ℝ) : ν (Prod.mk x ⁻¹' D)=0:=by
        rw [show Prod.mk x ⁻¹' D={x} by ext y; exact eq_comm,measure_singleton]
      simp_rw [hf,lintegral_zero]
    apply ae_iff.mpr
    rw [show {x : ι → ℝ | ¬ x i ≠ x j}=(fun x=>(x i,x j)) ⁻¹' D by ext x; simp [D]]
    rw [← Measure.map_apply (hi.prodMk hj) hD,hmap,hzero]
  refine (ae_all_iff.mpr fun i=>ae_all_iff.mpr fun j=>?_)
  by_cases hij : i=j
  · exact .of_forall fun x _=>hij
  · exact (hpair i j hij).mono fun x hx he=>(hx he).elim
lemma e73 (n : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    (Measure.pi (fun _ : Fin n=>ν)).map (Tuple.sort : (Fin n → ℝ) → Equiv.Perm (Fin n)) =
      (e93 (Equiv.Perm (Fin n))).toMeasure:=by
  classical
  let μ : Measure (Fin n → ℝ):=Measure.pi (fun _ : Fin n=>ν)
  let Q : Measure (Equiv.Perm (Fin n)):=μ.map (Tuple.sort : (Fin n → ℝ) → _)
  have hsort:=d70 n
  have : IsProbabilityMeasure Q:=Measure.isProbabilityMeasure_map hsort.aemeasurable
  have hsame (σ : Equiv.Perm (Fin n)) : Q {σ}=Q {Equiv.refl _}:=by
    have hpres : MeasurePreserving (fun x : Fin n → ℝ=>x ∘ σ) μ μ:=by
      convert measurePreserving_piCongrLeft (α:=fun _ : Fin n=>ℝ) (fun _=>ν) σ.symm using 1
      funext x i
      simp [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply]
    have hE : μ (Tuple.sort ⁻¹' {Equiv.refl (Fin n)}) =
        μ ((fun x : Fin n → ℝ=>x ∘ σ) ⁻¹' (Tuple.sort ⁻¹' {Equiv.refl (Fin n)})) :=
      (hpres.measure_preimage (hsort (measurableSet_singleton _)).nullMeasurableSet).symm
    change μ.map Tuple.sort {σ}=μ.map Tuple.sort {Equiv.refl _}
    rw [Measure.map_apply hsort (measurableSet_singleton _),
      Measure.map_apply hsort (measurableSet_singleton _),hE]
    apply measure_congr
    filter_upwards [d91 (ι:=Fin n) ν] with x hx
    apply propext
    change Tuple.sort x = σ ↔ Tuple.sort (x ∘ σ) = Equiv.refl _
    rw [Tuple.sort_eq_refl_iff_monotone,eq_comm,Tuple.eq_sort_iff]
    refine ⟨And.left,fun hm=>⟨hm,?_⟩⟩
    intro i j hij he
    exact (hij.ne (σ.injective (hx he))).elim
  apply Measure.ext_of_singleton
  intro σ
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),d31]
  change Q {σ}=_
  have hsum : (Fintype.card (Equiv.Perm (Fin n)) : ENNReal)*Q {Equiv.refl _}=1:=by
    calc
      _=∑ σ : Equiv.Perm (Fin n),Q {Equiv.refl _}:=by simp
      _=∑ σ : Equiv.Perm (Fin n),Q {σ}:=Finset.sum_congr rfl fun τ _=>(hsame τ).symm
      _=1:=by simp
  have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ENNReal) ≠ 0:=by positivity
  rw [hsame σ,← one_mul (Q {Equiv.refl _}),← ENNReal.inv_mul_cancel hcard (ENNReal.natCast_ne_top _),
    mul_assoc,hsum,mul_one]
noncomputable def f6 : Measure ℝ:=volume.restrict (Set.Icc 0 1)
lemma b76 : IsProbabilityMeasure f6:=by
  constructor
  simp [f6,Real.volume_Icc]
noncomputable def f11 (n : ℕ) : Measure (Fin n → Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n=>Measure.pi (fun _ : Fin n=>f6))
noncomputable def e65 {n : ℕ} (xy : (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) :
    Profile n :=
  ⟨fun m=>(Tuple.sort (xy.1 m)).symm,fun w=>(Tuple.sort (xy.2 w)).symm⟩
lemma b3 (n : ℕ) : Measurable (@e65 n):=by
  let : MeasurableSpace (Equiv.Perm (Fin n)):=⊤
  apply measurable_to_countable'
  intro v
  have hm (m : Fin n) : Measurable (fun xy : (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) =>
      Tuple.sort (xy.1 m)):=(d70 n).comp ((measurable_pi_apply m).comp measurable_fst)
  have hw (w : Fin n) : Measurable (fun xy : (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) =>
      Tuple.sort (xy.2 w)):=(d70 n).comp ((measurable_pi_apply w).comp measurable_snd)
  have hs (σ : Equiv.Perm (Fin n)) : MeasurableSet ({σ} : Set (Equiv.Perm (Fin n))):=trivial
  change MeasurableSet (e65 ⁻¹' {v})
  have h : e65 ⁻¹' {v} =
      (⋂ i : Fin n,{xy | Tuple.sort (xy.1 i)=(v.manRank i).symm}) ∩
        ⋂ i : Fin n,{xy | Tuple.sort (xy.2 i)=(v.womanRank i).symm}:=by
    ext xy
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_inter_iff,Set.mem_iInter,
      Set.mem_ofPred_eq]
    rcases xy with ⟨x,y⟩
    rcases v with ⟨a,b⟩
    simp only [e65,Profile.mk.injEq,funext_iff]
    constructor
    · rintro ⟨h,h'⟩
      exact ⟨fun i=>by rw [← h i]; simp,fun i=>by rw [← h' i]; simp⟩
    · rintro ⟨h,h'⟩
      exact ⟨fun i=>by rw [h i]; simp,fun i=>by rw [h' i]; simp⟩
  rw [h]
  exact (MeasurableSet.iInter fun i=>hm i (hs _)).inter
    (MeasurableSet.iInter fun i=>hw i (hs _))
lemma d8 (n : ℕ) :
    ((f11 n).prod (f11 n)).map e65=(uniformProfile n).toMeasure:=by
  classical
  let : MeasurableSpace (Equiv.Perm (Fin n)):=⊤
  let : MeasurableSingletonClass (Equiv.Perm (Fin n)):=⟨fun _=>trivial⟩
  have:=b76
  have : NullSingletonClass f6:=by unfold f6; infer_instance
  have : IsProbabilityMeasure (f11 n):=by unfold f11; infer_instance
  let P:=Equiv.Perm (Fin n)
  have hsort (σ : P) : (Measure.pi (fun _ : Fin n=>f6))
      (Tuple.sort ⁻¹' {σ})=(Fintype.card P : ENNReal)⁻¹:=by
    rw [← Measure.map_apply (d70 n) (measurableSet_singleton _),
      e73,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      d31]
  have hrow (r : Fin n → P) : f11 n (Set.univ.pi fun i=>Tuple.sort ⁻¹' {(r i).symm}) =
      ((Fintype.card P : ENNReal)⁻¹)^n:=by
    rw [f11,Measure.pi_pi]
    simp only [hsort,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have e : Profile n ≃ (Fin n → P) × (Fin n → P) :=
    ⟨fun v=>(v.manRank,v.womanRank),fun v=>⟨v.1,v.2⟩,by intro v; cases v; rfl,
      by intro v; cases v; rfl⟩
  have hcard : Fintype.card (Profile n)=(Fintype.card P)^n*(Fintype.card P)^n:=by
    rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  apply Measure.ext_of_singleton
  intro v
  rw [Measure.map_apply (b3 n) (measurableSet_singleton _),
    uniformProfile,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply,hcard]
  have h : e65 ⁻¹' {v} =
      (Set.univ.pi fun i=>Tuple.sort ⁻¹' {(v.manRank i).symm}) ×ˢ
        (Set.univ.pi fun i=>Tuple.sort ⁻¹' {(v.womanRank i).symm}):=by
    ext ⟨x,y⟩
    rcases v with ⟨a,b⟩
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_prod,Set.mem_univ_pi,
      e65,Profile.mk.injEq,funext_iff]
    constructor
    · rintro ⟨h,h'⟩
      exact ⟨fun i=>by rw [← h i]; simp,fun i=>by rw [← h' i]; simp⟩
    · rintro ⟨h,h'⟩
      exact ⟨fun i=>by rw [h i]; simp,fun i=>by rw [h' i]; simp⟩
  rw [h,Measure.prod_prod,hrow,hrow,Nat.cast_mul,Nat.cast_pow]
  have hp : (Fintype.card P : ENNReal) ≠ 0:=by positivity
  have hp' : (Fintype.card P : ENNReal)^n ≠ 0:=pow_ne_zero _ hp
  rw [ENNReal.mul_inv (Or.inl hp') (Or.inr hp'),ENNReal.inv_pow]
lemma e61 (n : ℕ) (p : unitInterval) :
    (((f11 n).prod (f11 n)).prod (Admissibility.law n p)).map
      (fun z=>(e65 z.1,z.2))=marketLaw n p:=by
  have:=b76
  have hprob : IsProbabilityMeasure (f11 n):=by unfold f11; infer_instance
  change Measure.map (Prod.map e65 id)
    (((f11 n).prod (f11 n)).prod (Admissibility.law n p))=_
  unfold marketLaw
  rw [← Measure.map_prod_map _ _ (b3 n) measurable_id,
    d8,Measure.map_id]
def c81 {Ω ι : Type*} {k : ℕ} (dest : ι → Ω → Option ι)
    (path : Fin (k+1) → ι) : Set Ω :=
  {ω | ∀ i : Fin k,dest (path i.castSucc) ω=some (path i.succ)}
lemma c67 {Ω ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace (Option ι)] [MeasurableSingletonClass (Option ι)]
    {k : ℕ} {dest : ι → Ω → Option ι} {μ : Measure Ω}
    (hind : ProbabilityTheory.iIndepFun dest μ)
    (path : Fin (k+1) → ι) (hpath : Function.Injective path) :
    μ (c81 dest path) =
      ∏ i : Fin k,μ (dest (path i.castSucc) ⁻¹' {some (path i.succ)}):=by
  have hi:=ProbabilityTheory.iIndepFun.precomp
    (show Function.Injective (fun i : Fin k=>path i.castSucc) from
      hpath.comp (Fin.castSucc_injective k)) hind
  have h:=hi.measure_inter_preimage_eq_mul Finset.univ
    (sets:=fun i : Fin k=>{some (path i.succ)})
    (fun i _=>measurableSet_singleton _)
  convert h using 1
  congr 1
  ext ω
  simp [c81]
lemma c70 {c n X Y W : ℝ} (hc : 0 < c) (hn : 0 < n)
    (hX : 0 < X)
    (hq : W / (n*Real.sqrt c) ≤ 2)
    (hW : 2 / 3 ≤ W / (c*X))
    (hXY : n / 2 ≤ (c / n)*X*Y) :
    X ≤ 3*n / Real.sqrt c ∧ n / (6*Real.sqrt c) ≤ Y:=by
  have hs:=Real.sqrt_pos.mpr hc
  have hsq:=Real.sq_sqrt hc.le
  have h₁:=(le_div_iff₀ (mul_pos hc hX)).mp hW
  have h₂:=(div_le_iff₀ (mul_pos hn hs)).mp hq
  have ha : c*X ≤ 3*n*Real.sqrt c:=by linarith
  have h₃ : (X*Real.sqrt c)*Real.sqrt c ≤ (3*n)*Real.sqrt c:=by
    rw [mul_assoc,← pow_two,hsq,mul_comm X c]
    exact ha
  have hX':=le_of_mul_le_mul_right h₃ hs
  have hh : 0 < c / n*X:=mul_pos (div_pos hc hn) hX
  have hY : 0 ≤ Y:=by
    by_contra! h
    exact (not_le_of_gt (half_pos hn)) (hXY.trans (mul_neg_of_pos_of_neg hh h).le)
  have h₄ : c / n*X ≤ 3*Real.sqrt c:=by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hn).mpr (by linarith only [ha])
  have h₅:=hXY.trans (mul_le_mul_of_nonneg_right h₄ hY)
  exact ⟨(le_div_iff₀ hs).mpr hX',(div_le_iff₀ (by positivity)).mpr (by linarith)⟩
abbrev e14 (n m : ℕ):={s : Finset (Fin n) // s.card=m}
lemma c25 (n m : ℕ) :
    Fintype.card (e14 n m)=n.choose m:=by
  classical
  rw [Fintype.card_of_subtype ((Finset.univ : Finset (Fin n)).powersetCard m)]
  · simp [Finset.card_powersetCard]
  · simp
noncomputable def e29 {n : ℕ} (s t : Finset (Fin n)) (e : s ≃ t) :
    PartialMatching n:=by
  classical
  let f : s ↪ Fin n × Fin n:=⟨fun i=>(i.val,(e i).val),
    fun _ _ h=>Subtype.ext (congrArg Prod.fst h)⟩
  refine ⟨Finset.univ.map f,?_,?_⟩
  · intro a ha b hb h
    obtain ⟨i,-,rfl⟩:=Finset.mem_map.mp ha
    obtain ⟨j,-,rfl⟩:=Finset.mem_map.mp hb
    exact congrArg f (Subtype.ext h)
  · intro a ha b hb h
    obtain ⟨i,-,rfl⟩:=Finset.mem_map.mp ha
    obtain ⟨j,-,rfl⟩:=Finset.mem_map.mp hb
    exact congrArg f (e.injective (Subtype.ext h))
lemma d15 {n : ℕ} {s t : Finset (Fin n)} (e : s ≃ t) (a b : Fin n) :
    (a,b) ∈ (e29 s t e).pairs ↔ ∃ i : s,i.val=a ∧ (e i).val=b:=by
  classical
  unfold e29
  rw [Finset.mem_map]
  constructor
  · rintro ⟨i,_,hi⟩
    exact ⟨i,congrArg Prod.fst hi,congrArg Prod.snd hi⟩
  · rintro ⟨i,ha,hb⟩
    exact ⟨i,Finset.mem_univ _,Prod.ext ha hb⟩
lemma c69 {n : ℕ} {s t : Finset (Fin n)} (e : s ≃ t) :
    (e29 s t e).pairs.card=s.card:=by
  classical
  simp [e29]
lemma b97 {n : ℕ} {s t : Finset (Fin n)} (e : s ≃ t) :
    (e29 s t e).pairs.image Prod.fst=s ∧
      (e29 s t e).pairs.image Prod.snd=t:=by
  classical
  constructor
  · ext a
    constructor
    · intro ha
      obtain ⟨⟨m,w⟩,he,rfl⟩:=Finset.mem_image.mp ha
      obtain ⟨i,rfl,_⟩:=(d15 e m w).mp he
      exact i.2
    · intro ha
      let i : s:=⟨a,ha⟩
      exact Finset.mem_image.mpr ⟨(a,(e i).val),(d15 e _ _).mpr ⟨i,rfl,rfl⟩,rfl⟩
  · ext b
    constructor
    · intro hb
      obtain ⟨⟨m,w⟩,he,rfl⟩:=Finset.mem_image.mp hb
      obtain ⟨i,_,rfl⟩:=(d15 e m w).mp he
      exact (e i).2
    · intro hb
      let i:=e.symm ⟨b,hb⟩
      have hi : (e i).val=b:=by simp [i]
      exact Finset.mem_image.mpr ⟨(i.val,b),(d15 e _ _).mpr ⟨i,rfl,hi⟩,rfl⟩
noncomputable def c63 {n : ℕ} (M : PartialMatching n)
    (f : Fin n × Fin n → Fin n) (hf : Set.InjOn f (M.pairs : Set (Fin n × Fin n))) :
    (M.pairs : Type) ≃ (M.pairs.image f : Finset (Fin n)):=by
  classical
  let g (i : M.pairs) : M.pairs.image f:=⟨f i.val,Finset.mem_image_of_mem _ i.2⟩
  apply Equiv.ofBijective g
  refine ⟨fun a b h=>Subtype.ext (hf a.2 b.2 (congrArg Subtype.val h)),?_⟩
  intro v
  obtain ⟨i,hi,he⟩:=Finset.mem_image.mp v.2
  exact ⟨⟨i,hi⟩,Subtype.ext he⟩
lemma d92 (n m : ℕ) [Fintype (PartialMatching n)]
    [DecidablePred (fun M : PartialMatching n=>M.pairs.card=m)] :
    Fintype.card {M : PartialMatching n // M.pairs.card=m} =
      n.choose m*n.choose m*m.factorial:=by
  classical
  let D:=e14 n m
  let G:=Σ st : D × D,(st.1.1 : Type) ≃ (st.2.1 : Type)
  let encode (g : G) : {M : PartialMatching n // M.pairs.card=m} :=
    ⟨e29 g.1.1.1 g.1.2.1 g.2,(c69 g.2).trans g.1.1.2⟩
  have hInj : Function.Injective encode:=by
    rintro ⟨⟨⟨s,hs⟩,⟨t,ht⟩⟩,e⟩ ⟨⟨⟨s',hs'⟩,⟨t',ht'⟩⟩,e'⟩ he
    have heq : e29 s t e=e29 s' t' e':=congrArg Subtype.val he
    have hi:=b97 e
    have hi':=b97 e'
    rw [heq] at hi
    have heS:=hi.1.symm.trans hi'.1
    have heT:=hi.2.symm.trans hi'.2
    change s=s' at heS
    change t=t' at heT
    subst s'
    subst t'
    have hE : e=e':=by
      apply Equiv.ext
      intro i
      apply Subtype.ext
      have h : (i.val,(e i).val) ∈ (e29 s t e).pairs :=
        (d15 e _ _).mpr ⟨i,rfl,rfl⟩
      rw [heq] at h
      obtain ⟨j,hij,hj⟩:=(d15 e' _ _).mp h
      have hji : j=i:=Subtype.ext hij
      simpa only [hji] using hj.symm
    subst e'
    rfl
  have hSurj : Function.Surjective encode:=by
    rintro ⟨M,hM⟩
    let left:=c63 M Prod.fst M.left_inj
    let right:=c63 M Prod.snd M.right_inj
    let e:=left.symm.trans right
    let s : D:=⟨M.pairs.image Prod.fst,(Finset.card_image_of_injOn M.left_inj).trans hM⟩
    let t : D:=⟨M.pairs.image Prod.snd,(Finset.card_image_of_injOn M.right_inj).trans hM⟩
    refine ⟨⟨⟨s,t⟩,e⟩,Subtype.ext (PartialMatching.ext ?_)⟩
    ext ⟨a,b⟩
    rw [d15 e]
    constructor
    · rintro ⟨i,rfl,hb⟩
      have h₁ : (left.symm i).val.1=i.val:=congrArg Subtype.val (left.apply_symm_apply i)
      have h₂ : (left.symm i).val.2=b:=hb
      have hpair:=(left.symm i).2
      rwa [show (left.symm i).val=(i.val,b) from Prod.ext h₁ h₂] at hpair
    · intro h
      let x : M.pairs:=⟨(a,b),h⟩
      refine ⟨left x,rfl,?_⟩
      change (right (left.symm (left x))).val=b
      rw [left.symm_apply_apply]
      rfl
  have hc (st : D × D) : Fintype.card ((st.1.1 : Type) ≃ (st.2.1 : Type))=m.factorial:=by
    have h₁ : Fintype.card (st.1.1 : Type)=m:=(Fintype.card_coe _).trans st.1.2
    have h₂ : Fintype.card (st.2.1 : Type)=m:=(Fintype.card_coe _).trans st.2.2
    obtain ⟨e⟩:=Fintype.card_eq.mp (h₁.trans h₂.symm)
    rw [Fintype.card_equiv e,h₁]
  rw [← Fintype.card_congr (Equiv.ofBijective encode ⟨hInj,hSurj⟩),Fintype.card_sigma]
  simp only [hc,Finset.sum_const,Finset.card_univ,Fintype.card_prod,nsmul_eq_mul]
  change Fintype.card (e14 n m)*Fintype.card (e14 n m)*_=_
  rw [c25]
lemma d32 {n : ℕ} (M : PartialMatching n) :
    ∃ (f g : Equiv.Perm (Fin n)) (i : Fin M.pairs.card ↪ Fin n),
      ∀ a b,(a,b) ∈ M.pairs ↔ ∃ j,f a=i j ∧ g b=i j:=by
  classical
  let e:=Fintype.equivFinOfCardEq (Fintype.card_coe M.pairs)
  have hcard : M.pairs.card ≤ n:=by
    have h:=Finset.card_le_univ (M.pairs.image Prod.fst)
    simpa [Finset.card_image_of_injOn M.left_inj] using h
  let i : Fin M.pairs.card ↪ Fin n:=Fin.castLEEmb hcard
  have hleft : Function.Injective (fun j : M.pairs=>j.val.1) :=
    fun a b h=>Subtype.ext (M.left_inj a.2 b.2 h)
  have hright : Function.Injective (fun j : M.pairs=>j.val.2) :=
    fun a b h=>Subtype.ext (M.right_inj a.2 b.2 h)
  obtain ⟨f,hf⟩:=Equiv.Perm.exists_extending_pair _ _ hleft (i.injective.comp e.injective)
  obtain ⟨g,hg⟩:=Equiv.Perm.exists_extending_pair _ _ hright (i.injective.comp e.injective)
  refine ⟨f,g,i,fun a b=>?_⟩
  constructor
  · intro h
    exact ⟨e ⟨(a,b),h⟩,hf ⟨(a,b),h⟩,hg ⟨(a,b),h⟩⟩
  · rintro ⟨j,ha,hb⟩
    have hf':=hf (e.symm j)
    have hg':=hg (e.symm j)
    change f _=i (e (e.symm j)) at hf'
    change g _=i (e (e.symm j)) at hg'
    rw [e.apply_symm_apply] at hf' hg'
    have hp : (e.symm j).val=(a,b) :=
      Prod.ext (f.injective (hf'.trans ha.symm)) (g.injective (hg'.trans hb.symm))
    exact hp ▸ (e.symm j).2
noncomputable def f24 (p : unitInterval) : Measure (Bool × ℝ × ℝ) :=
  (ProbabilityTheory.bernoulliMeasure true false p).prod (f6.prod f6)
def d67 (x : Option unitInterval) : Set ℝ :=
  match x with
  | none=>Set.univ
  | some a=>Set.Iio (a : ℝ)
def d88 (x : Option unitInterval) : ℝ :=
  match x with
  | none=>1
  | some a=>a
lemma b87 (x : ℝ) : f6 {x}=0:=by
  unfold f6
  exact measure_singleton x
lemma b54 (x : Option unitInterval) :
    f6 (d67 x)=ENNReal.ofReal (d88 x):=by
  cases x with
  | none =>
    have:=b76
    simp [d67,d88]
  | some a =>
    have h : Set.Iio (a : ℝ) ∩ Set.Icc (0 : ℝ) 1=Set.Ico 0 (a : ℝ):=by
      ext t
      constructor
      · rintro ⟨ht,h₁,_⟩
        exact ⟨h₁,ht⟩
      · intro ht
        exact ⟨ht.2,ht.1,ht.2.le.trans a.2.2⟩
    rw [d67,d88,f6,
      Measure.restrict_apply measurableSet_Iio,h,Real.volume_Ico,sub_zero]
lemma a43 (x : Option unitInterval) :
    MeasurableSet (d67 x):=by
  cases x
  · exact MeasurableSet.univ
  · exact measurableSet_Iio
def d83 (x y : Option unitInterval) : Set (Bool × ℝ × ℝ) :=
  ({true} ×ˢ (d67 x ×ˢ d67 y))ᶜ
lemma c16 (p : unitInterval) (x y : Option unitInterval) :
    f24 p (d83 x y) =
      ENNReal.ofReal (1 - (p : ℝ)*d88 x*d88 y):=by
  have:=b76
  have : IsProbabilityMeasure (f24 p):=by unfold f24; infer_instance
  have hm : MeasurableSet ({true} ×ˢ (d67 x ×ˢ d67 y)) :=
    (measurableSet_singleton _).prod
      ((a43 x).prod (a43 y))
  rw [d83,measure_compl hm (measure_ne_top _ _),measure_univ]
  unfold f24
  rw [Measure.prod_prod,Measure.prod_prod,b54,
    b54]
  have hb : (ProbabilityTheory.bernoulliMeasure true false p) {true}=ENNReal.ofReal (p : ℝ):=by
    simp [unitInterval.toNNReal,ENNReal.ofReal,Real.toNNReal_of_nonneg p.2.1]; rfl
  have hx : 0 ≤ d88 x:=by cases x with
    | none=>simp [d88]
    | some a=>exact a.2.1
  have hy : 0 ≤ d88 y:=by cases y with
    | none=>simp [d88]
    | some a=>exact a.2.1
  rw [hb,← mul_assoc,← ENNReal.ofReal_mul p.2.1,← ENNReal.ofReal_mul (mul_nonneg p.2.1 hx),
    ← ENNReal.ofReal_one,← ENNReal.ofReal_sub 1 (mul_nonneg (mul_nonneg p.2.1 hx) hy)]
lemma d98 {m u : ℕ} (p : unitInterval) (x y : Fin m → unitInterval) :
    let E : (Fin m ⊕ Fin u) × (Fin m ⊕ Fin u) → Set (Bool × ℝ × ℝ):=fun e =>
      match e with
      | (.inl i,.inl j)=>if i=j then Set.univ else d83 (some (x i)) (some (y j))
      | (.inl i,.inr _)=>d83 (some (x i)) none
      | (.inr _,.inl j)=>d83 none (some (y j))
      | (.inr _,.inr _)=>d83 none none
    (Measure.pi (fun _=>f24 p)) (Set.univ.pi E) =
      (∏ i : Fin m,∏ j ∈ Finset.univ.erase i,
        ENNReal.ofReal (1 - (p : ℝ)*(x i : ℝ)*(y j : ℝ))) *
      (∏ i : Fin m,ENNReal.ofReal (1 - (p : ℝ)*(x i : ℝ))^u) *
      (∏ j : Fin m,ENNReal.ofReal (1 - (p : ℝ)*(y j : ℝ))^u) *
      ENNReal.ofReal (1 - (p : ℝ))^(u*u):=by
  classical
  have:=b76
  have : IsProbabilityMeasure (f24 p):=by unfold f24; infer_instance
  dsimp only
  rw [Measure.pi_pi,Fintype.prod_prod_type,Fintype.prod_sum_type]
  simp only [Fintype.prod_sum_type,c16]
  have hMM (i : Fin m) :
      (∏ j : Fin m,f24 p
        (if i=j then Set.univ else d83 (some (x i)) (some (y j)))) =
        ∏ j ∈ Finset.univ.erase i,ENNReal.ofReal (1 - (p : ℝ)*(x i : ℝ)*(y j : ℝ)):=by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    simp only [if_pos,measure_univ,mul_one]
    exact Finset.prod_congr rfl fun j hj=>by
      rw [if_neg (Finset.ne_of_mem_erase hj).symm,c16]
      rfl
  simp only [hMM,d88,mul_one,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,← pow_mul]
  simp only [← Finset.prod_pow]
  ac_rfl
lemma a59 {n : ℕ} {p : Profile n} {A : Admissibility n}
    {M N : Matching n}
    (hM : IsPartialStable p A M.toPartialMatching) (hN : IsPartialStable p A N.toPartialMatching)
    (hbest : ∀ w,p.womanRank w (N.symm w) ≤ p.womanRank w (M.symm w)) :
    ∀ m,M m ≠ N m → ∃ j,d1 p A M m=some j ∧ M j ≠ N j ∧ j ≠ m:=by
  classical
  intro m hm
  have hw : p.womanRank (N m) m < p.womanRank (N m) (M.symm (N m)):=by
    have h:=hbest (N m)
    rw [N.symm_apply_apply] at h
    refine lt_of_le_of_ne h fun he=>hm ?_
    have hh:=(p.womanRank (N m)).injective he
    simpa only [M.apply_symm_apply] using congrArg M hh
  have ha:=hN.1 (m,N m) ((mem_toPartialMatching_pairs N m (N m)).mpr rfl)
  have hr : p.manRank m (M m) < p.manRank m (N m):=by
    apply lt_of_le_of_ne _ (fun he=>hm ((p.manRank m).injective he))
    apply le_of_not_gt
    intro hb
    exact hM.2 m (N m) ((c79 p A M m (N m)).mpr ⟨ha,hb,hw⟩)
  have hc : c95 p A M m (N m):=⟨ha,hr,hw⟩
  obtain hn | ⟨j,hj⟩:=Option.eq_none_or_eq_some (d1 p A M m)
  · exact (((c56 p A M m).1.mp hn) _ hc).elim
  have hchoose:=((c56 p A M m).2 j).mp hj
  have hjm : j ≠ m:=fun he=>(lt_irrefl _) (he ▸ hchoose.1.2.1)
  refine ⟨j,hj,?_,hjm⟩
  intro hfix
  have hdiff : M j ≠ N m:=fun he=>hjm (N.injective (hfix.symm.trans he))
  have hman : p.manRank m (M j) < p.manRank m (N m) :=
    lt_of_le_of_ne (hchoose.2 _ hc) (fun he=>hdiff ((p.manRank m).injective he))
  have hwoman : p.womanRank (M j) m < p.womanRank (M j) (N.symm (M j)):=by
    have h:=hchoose.1.2.2
    rw [M.symm_apply_apply] at h
    rw [hfix,N.symm_apply_apply]
    simpa only [hfix] using h
  exact hN.2 m (M j) ((c79 p A N m (M j)).mpr ⟨hchoose.1.1,hman,hwoman⟩)
lemma b81 {n : ℕ} {p : Profile n} {A : Admissibility n}
    {M N : Matching n}
    (hM : IsPartialStable p A M.toPartialMatching) (hN : IsPartialStable p A N.toPartialMatching)
    (hbest : ∀ w,p.womanRank w (N.symm w) ≤ p.womanRank w (M.symm w))
    (hne : M ≠ N) :
    ∃ σ : Equiv.Perm (Fin n),σ.IsCycle ∧ σ ≠ Equiv.refl _ ∧
      ∀ m,σ m ≠ m → d1 p A M m=some (σ m) ∧ M m ≠ N m:=by
  classical
  let C (i : Fin n) : Prop:=M i ≠ N i
  let f (i : Fin n) : Fin n:=if h : C i then (a59 hM hN hbest i h).choose else i
  have hstep (i : Fin n) (hi : C i) :
      d1 p A M i=some (f i) ∧ C (f i) ∧ f i ≠ i:=by
    unfold f
    rw [dif_pos hi]
    exact (a59 hM hN hbest i hi).choose_spec
  have hstart : ∃ i,C i:=by
    by_contra! h
    exact hne (Equiv.ext fun i=>not_ne_iff.mp (h i))
  obtain ⟨i,hi⟩:=hstart
  have horbit (k : ℕ) : C (f^[k] i):=by
    induction k with
    | zero=>exact hi
    | succ k ih=>simpa only [Function.iterate_succ_apply'] using (hstep _ ih).2.1
  obtain ⟨j,k,hjk,he⟩:=Finite.exists_ne_map_eq_of_infinite (fun k : ℕ=>f^[k] i)
  have ht : ∃ a b : ℕ,a < b ∧ f^[a] i=f^[b] i:=by
    exact (lt_or_gt_of_ne hjk).elim (fun h=>⟨j,k,h,he⟩) (fun h=>⟨k,j,h,he.symm⟩)
  obtain ⟨a,b,hab,hab'⟩:=ht
  let x:=f^[a] i
  have hx : x ∈ Function.periodicPts f:=by
    refine ⟨b - a,by omega,?_⟩
    change f^[b-a] (f^[a] i)=f^[a] i
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel hab.le,hab'.symm]
  let τ : Equiv.Perm (Fin n):=Equiv.Perm.ofSubtype (Function.bijOn_periodicPts f).equiv
  have hτ (a : Fin n) (ha : a ∈ Function.periodicPts f) : τ a=f a :=
    Equiv.Perm.ofSubtype_apply_of_mem _ ha
  have hτx : τ x ≠ x:=hτ x hx ▸ (hstep x (horbit a)).2.2
  let σ:=τ.cycleOf x
  have hcycle : σ.IsCycle:=Equiv.Perm.isCycle_cycleOf τ hτx
  have hfix (m : Fin n) (hm : σ m ≠ m) : τ.SameCycle x m:=by
    by_contra hbad
    exact hm (Equiv.Perm.cycleOf_apply_of_not_sameCycle hbad)
  refine ⟨σ,hcycle,?_,?_⟩
  · intro he
    apply hτx
    rw [← Equiv.Perm.cycleOf_apply_self τ x]
    change σ x=x
    rw [he]
    rfl
  · intro m hm
    have he : σ m=τ m:=(hfix m hm).cycleOf_apply
    have hperiodic : m ∈ Function.periodicPts f:=by
      by_contra hp
      exact hm (he.trans (Equiv.Perm.ofSubtype_apply_of_not_mem _ hp))
    have hc : C m:=by
      by_contra hd
      exact hm (he.trans ((hτ m hperiodic).trans (dif_neg (show ¬ C m from fun h=>h hd))))
    rw [he,hτ m hperiodic]
    exact ⟨(hstep _ hc).1,hc⟩
lemma a86 (d : ℕ) {a : ℝ} (ha : 0 < a) :
    (volume : Measure (Fin d → ℝ)).map (fun x i=>a*x i) =
      ENNReal.ofReal (a⁻¹ ^ d) • volume:=by
  classical
  let M : Matrix (Fin d) (Fin d) ℝ:=Matrix.diagonal (fun _=>a)
  have hd : M.det=a^d:=by simp [M,Matrix.det_diagonal]
  have hM : M.det ≠ 0:=by rw [hd]; exact pow_ne_zero d ha.ne'
  have h:=Real.map_matrix_volume_pi_eq_smul_volume_pi hM
  rw [hd,← inv_pow,abs_of_pos (pow_pos (inv_pos.mpr ha) _)] at h
  have hf : (fun x : Fin d → ℝ=>fun i=>a*x i)=(Matrix.toLin' M : (Fin d → ℝ) → _):=by
    funext x i
    simp [M,Matrix.diagonal_toLin',smul_eq_mul]
  rwa [hf]
lemma a55 (d : ℕ) {T S : ℝ} (hT : 0 < T) (hS : 0 < S)
    {B : Set (Fin d → ℝ)} (hB : MeasurableSet B) :
    (volume : Measure (Fin d → ℝ)) {x ∈ f22 d S |
      (fun i=>(T / S)*x i) ∈ B} =
      ENNReal.ofReal ((S / T) ^ d)*volume (f22 d T ∩ B):=by
  let f (x : Fin d → ℝ) (i : Fin d):=T / S*x i
  have hscale:=div_pos hT hS
  have hf : Measurable f:=measurable_pi_iff.mpr fun i=>measurable_const.mul (measurable_pi_apply i)
  have he : {x ∈ f22 d S | f x ∈ B}=f ⁻¹' (f22 d T ∩ B):=by
    ext x
    change ((∀ i,0 ≤ x i) ∧ ∑ i,x i ≤ S) ∧ f x ∈ B ↔
      ((∀ i,0 ≤ f x i) ∧ ∑ i,f x i ≤ T) ∧ f x ∈ B
    have hsum : (∑ i,f x i)=(T / S)*∑ i,x i:=(Finset.mul_sum _ _ _).symm
    have ht : (T / S)*S=T:=div_mul_cancel₀ _ hS.ne'
    rw [hsum,show ((T / S)*∑ i,x i ≤ T) ↔ (∑ i,x i) ≤ S by
      nth_rw 2 [← ht]
      exact mul_le_mul_iff_of_pos_left hscale]
    simp only [f,mul_nonneg_iff_of_pos_left hscale]
  rw [he,← Measure.map_apply hf ((c60 _ _).inter hB),
    a86 d hscale,inv_div,Measure.smul_apply,smul_eq_mul]
lemma a34 (d : ℕ) (f : Fin d → ℝ → ENNReal)
    (hf : ∀ i,Measurable (f i)) :
    (∫⁻ x : Fin d → ℝ,∏ i,f i (x i))=∏ i,∫⁻ x,f i x:=by
  induction d with
  | zero =>
    simp only [Finset.univ_eq_empty,Finset.prod_empty,lintegral_one]
    rw [Measure.volume_pi_eq_dirac,measure_univ]
  | succ d ih =>
    let e:=MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1)=>ℝ) (0 : Fin (d+1))
    have he : MeasurePreserving e:=volume_preserving_piFinSuccAbove _ _
    have hsplit:=(he.symm e).lintegral_map_equiv (fun x : Fin (d+1) → ℝ=>∏ i,f i (x i))
    rw [hsplit]
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk,e]
    simp_rw [Fin.prod_univ_succ,← Fin.succAbove_zero,Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove]
    change (∫⁻ y : ℝ × (Fin d → ℝ),f 0 y.1*(∏ i : Fin d,f i.succ (y.2 i))
         ∂(Measure.prod volume volume))=_
    have hm : Measurable (fun y : Fin d → ℝ=>∏ i,f i.succ (y i)) :=
      Finset.measurable_prod _ (fun i _=>(hf i.succ).comp (measurable_pi_apply i))
    rw [lintegral_prod_mul (hf 0).aemeasurable hm.aemeasurable,
      ih (fun i : Fin d=>f i.succ) (fun i=>hf i.succ),Fin.succAbove_zero]
lemma d63 (d : ℕ) :
    Measure.pi (fun _ : Fin d=>ProbabilityTheory.expMeasure 1) =
      (volume : Measure (Fin d → ℝ)).withDensity
        (fun x=>∏ i,ProbabilityTheory.exponentialPDF 1 (x i)):=by
  have : ∀ _ : Fin d,IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    fun _=>ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  apply Measure.pi_eq
  intro S hS
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS),← lintegral_indicator (MeasurableSet.univ_pi hS)]
  have hp (x : Fin d → ℝ) : (Set.univ.pi S).indicator
      (fun x : Fin d → ℝ=>∏ i,ProbabilityTheory.exponentialPDF 1 (x i)) x =
        ∏ i,(S i).indicator (ProbabilityTheory.exponentialPDF 1) (x i):=by
    classical
    by_cases hx : x ∈ Set.univ.pi S
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _=>(Set.indicator_of_mem (hx i (Set.mem_univ _)) _).symm
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨i,hi⟩ : ∃ i,x i ∉ S i:=by simpa [Set.mem_univ_pi,not_forall] using hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  simp_rw [hp]
  have hm (i : Fin d) : Measurable ((S i).indicator (ProbabilityTheory.exponentialPDF 1)) :=
    ((ProbabilityTheory.measurable_exponentialPDFReal 1).ennreal_ofReal).indicator (hS i)
  rw [a34 _ _ hm]
  refine Finset.prod_congr rfl fun i _=>?_
  rw [lintegral_indicator (hS i),ProbabilityTheory.expMeasure,ProbabilityTheory.gammaMeasure,
    withDensity_apply _ (hS i)]
  rfl
lemma c42 (d : ℕ) (x : Fin d → ℝ) :
    (∏ i,ProbabilityTheory.exponentialPDF 1 (x i)) =
      {y : Fin d → ℝ | ∀ i,0 ≤ y i}.indicator
        (fun y=>ENNReal.ofReal (Real.exp (-∑ i,y i))) x:=by
  classical
  by_cases hx : ∀ i,0 ≤ x i
  · rw [Set.indicator_of_mem (show x ∈ {y : Fin d → ℝ | ∀ i,0 ≤ y i} from hx)]
    simp_rw [ProbabilityTheory.exponentialPDF_of_nonneg (hx _),one_mul,
      ← ENNReal.ofReal_prod_of_nonneg (fun i _=>(Real.exp_pos (-x i)).le),← Real.exp_sum,
      Finset.sum_neg_distrib]
  · rw [Set.indicator_of_notMem (show x ∉ {y : Fin d → ℝ | ∀ i,0 ≤ y i} from hx)]
    obtain ⟨i,hi⟩:=not_forall.mp hx
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (ProbabilityTheory.exponentialPDF_of_neg (lt_of_not_ge hi))
noncomputable def b10 (d : ℕ) (T : ℝ) (x : Fin (d+1) → ℝ) :
    Fin d → ℝ:=fun i=>(T / ∑ j,x j)*x i.succ
lemma c88 (d : ℕ) {T : ℝ} (hT : 0 < T) :
    (Measure.pi (fun _ : Fin (d+1)=>ProbabilityTheory.expMeasure 1)).map
      (b10 d T) =
      ProbabilityTheory.cond volume (f22 d T):=by
  classical
  have : ∀ _ : Fin (d+1),IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    fun _=>ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  let law:=(Measure.pi (fun _ : Fin (d+1)=>ProbabilityTheory.expMeasure 1)).map
    (b10 d T)
  have hsample : Measurable (b10 d T):=by
    unfold b10
    fun_prop
  have : IsProbabilityMeasure law:=Measure.isProbabilityMeasure_map hsample.aemeasurable
  let e:=MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1)=>ℝ) (0 : Fin (d+1))
  let g:=fun y : ℝ × (Fin d → ℝ)=>(y.1+∑ i,y.2 i,y.2)
  have he : MeasurePreserving e:=volume_preserving_piFinSuccAbove _ _
  have hg : MeasurePreserving g:=c0 d
  have hcomp:=hg.comp he
  have hsum (x : Fin (d+1) → ℝ) : (g (e x)).1=∑ i,x i:=by
    simp [g,e,Fin.sum_univ_succ,MeasurableEquiv.piFinSuccAbove_apply,Fin.insertNthEquiv,Fin.tail]
  have hcoords (x : Fin (d+1) → ℝ) (i : Fin d) : (g (e x)).2 i=x i.succ:=by
    simp [g,e,MeasurableEquiv.piFinSuccAbove_apply,Fin.insertNthEquiv,Fin.tail]
  have hnonneg (x : Fin (d+1) → ℝ) :
      (∀ i,0 ≤ x i) ↔ (g (e x)).2 ∈ f22 d (g (e x)).1:=by
    simp only [f22,Set.mem_ofPred_eq,hsum,hcoords,Fin.sum_univ_succ,Fin.forall_fin_succ]
    constructor
    · intro h
      exact ⟨h.2,le_add_of_nonneg_left h.1⟩
    · intro h
      exact ⟨by linarith [h.2],h.1⟩
  have hz : ∀ᵐ x : Fin (d+1) → ℝ,(g (e x)).1 ≠ 0:=by
    refine ae_iff.mpr ?_
    rw [show {x : Fin (d+1) → ℝ | ¬ (g (e x)).1 ≠ 0} =
      (g ∘ e) ⁻¹' ({0} ×ˢ (Set.univ : Set (Fin d → ℝ))) by ext x; simp]
    rw [hcomp.measure_preimage ((measurableSet_singleton _).prod MeasurableSet.univ).nullMeasurableSet]
    change ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) ({0} ×ˢ Set.univ)=0
    rw [Measure.prod_prod,measure_singleton,zero_mul]
  let K:=∫⁻ z in Set.Ioi (0 : ℝ),ENNReal.ofReal (Real.exp (-z))*ENNReal.ofReal ((z/T)^d)
  have hlaw (B : Set (Fin d → ℝ)) (hB : MeasurableSet B) :
      law B=K*volume (f22 d T ∩ B):=by
    let U : Set (ℝ × (Fin d → ℝ)) :=
      {y | 0 < y.1 ∧ y.2 ∈ f22 d y.1 ∧ (fun i=>(T/y.1)*y.2 i) ∈ B}
    have hU : MeasurableSet U:=by
      have hF : Measurable (fun y : ℝ × (Fin d → ℝ)=>fun i : Fin d=>(T/y.1)*y.2 i) :=
        measurable_pi_iff.mpr fun i=>(measurable_const.div measurable_fst).mul
          ((measurable_pi_apply i).comp measurable_snd)
      have hs : Measurable (fun y : ℝ × (Fin d → ℝ)=>∑ i,y.2 i):=by fun_prop
      have ha : MeasurableSet {y : ℝ × (Fin d → ℝ) | ∀ i : Fin d,0 ≤ y.2 i}:=by
        rw [show {y : ℝ × (Fin d → ℝ) | ∀ i : Fin d,0 ≤ y.2 i} =
          ⋂ i : Fin d,{y | 0 ≤ y.2 i} by ext; simp]
        exact MeasurableSet.iInter fun i =>
          measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_snd)
      exact (measurable_fst measurableSet_Ioi).inter
        ((ha.inter (measurableSet_le hs measurable_fst)).inter (hF hB))
    let F:=U.indicator (fun y : ℝ × (Fin d → ℝ)=>ENNReal.ofReal (Real.exp (-y.1)))
    have hF : Measurable F:=by
      exact ((Real.measurable_exp.comp measurable_fst.neg).ennreal_ofReal).indicator hU
    change (Measure.pi (fun _ : Fin (d+1)=>ProbabilityTheory.expMeasure 1)).map
      (b10 d T) B=_
    rw [Measure.map_apply hsample hB,d63,withDensity_apply _ (hsample hB),
      ← lintegral_indicator (hsample hB)]
    calc
      _=∫⁻ x : Fin (d+1) → ℝ,F ((g ∘ e) x):=by
        apply lintegral_congr_ae
        filter_upwards [hz] with x hx
        simp_rw [c42]
        by_cases hpos : 0 < (g (e x)).1
        · by_cases h : (∀ i,0 ≤ x i) ∧ b10 d T x ∈ B
          · dsimp only [F,Function.comp_apply]
            have hy : (g (e x)) ∈ U:=⟨hpos,(hnonneg x).mp h.1,by
              rw [hsum]
              simp_rw [hcoords]
              exact h.2⟩
            rw [Set.indicator_of_mem (show x ∈ b10 d T ⁻¹' B from h.2),
              Set.indicator_of_mem (show x ∈ {y : Fin (d+1) → ℝ | ∀ i,0 ≤ y i} from h.1),
              Set.indicator_of_mem hy,hsum]
          · have hy : (g (e x)) ∉ U:=fun hh=>h ⟨(hnonneg x).mpr hh.2.1,by
              have hh':=hh.2.2
              simp only [hsum,hcoords] at hh'
              exact hh' ⟩
            simp only [Function.comp_apply,F,Set.indicator_of_notMem hy]
            by_cases hb : b10 d T x ∈ B
            · rw [Set.indicator_of_mem (show x ∈ b10 d T ⁻¹' B from hb),
                Set.indicator_of_notMem (show x ∉ {y : Fin (d+1) → ℝ | ∀ i,0 ≤ y i}
                  from fun h'=>h ⟨h',hb⟩)]
            · exact Set.indicator_of_notMem (show x ∉ b10 d T ⁻¹' B from hb) _
        · have hy : (g (e x)) ∉ U:=fun h=>hpos h.1
          have hbad : ¬ ∀ i,0 ≤ x i:=fun h=>hpos (lt_of_le_of_ne
            (by rw [hsum]; exact Finset.sum_nonneg fun i _=>h i) hx.symm)
          have hn : x ∉ {y : Fin (d+1) → ℝ | ∀ i,0 ≤ y i}:=hbad
          simp only [Function.comp_apply,F,Set.indicator_of_notMem hy]
          apply Set.indicator_apply_eq_zero.mpr
          intro _
          exact Set.indicator_of_notMem hn _
      _=∫⁻ y : ℝ × (Fin d → ℝ),F y:=hcomp.lintegral_comp hF
      _=_:=by
        change (∫⁻ y : ℝ × (Fin d → ℝ),F y ∂Measure.prod volume volume)=_
        rw [lintegral_prod _ hF.aemeasurable]
        have hinner (z : ℝ) :
            (∫⁻ x : Fin d → ℝ,F (z,x)) =
              (Set.Ioi (0 : ℝ)).indicator (fun t=>ENNReal.ofReal (Real.exp (-t)) *
                ENNReal.ofReal ((t/T)^d)*volume (f22 d T ∩ B)) z:=by
          by_cases hpos : 0 < z
          · let V:={x ∈ f22 d z | (fun i=>(T/z)*x i) ∈ B}
            have hV : MeasurableSet V:=by
              have hm : Measurable (fun x : Fin d → ℝ=>fun i=>(T/z)*x i) :=
                measurable_pi_iff.mpr fun i=>measurable_const.mul (measurable_pi_apply i)
              exact (c60 _ _).inter (hm hB)
            have heq (x : Fin d → ℝ) :
                F (z,x)=V.indicator (fun _=>ENNReal.ofReal (Real.exp (-z))) x:=by
              simp [F,U,V,Set.indicator_apply,hpos]
            simp_rw [heq]
            rw [lintegral_indicator_const hV,Set.indicator_of_mem (show z ∈ Set.Ioi 0 from hpos),
              a55 d hT hpos hB,mul_assoc]
          · have heq (x : Fin d → ℝ) : F (z,x)=0:=Set.indicator_of_notMem (show (z,x) ∉ U from fun h=>hpos h.1) _
            simp_rw [heq,lintegral_zero]
            rw [Set.indicator_of_notMem (show z ∉ Set.Ioi 0 from hpos)]
        simp_rw [hinner]
        rw [lintegral_indicator measurableSet_Ioi,lintegral_mul_const _ (by fun_prop)]
  have hVpos : volume (f22 d T) ≠ 0:=by
    rw [e4 d T hT.le]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hVfin : volume (f22 d T) ≠ ⊤:=by
    rw [e4 d T hT.le]
    exact ENNReal.ofReal_ne_top
  have hK:=hlaw Set.univ MeasurableSet.univ
  rw [measure_univ,Set.inter_univ] at hK
  have hK':=congrArg (·*(volume (f22 d T))⁻¹) hK
  simp only [one_mul,mul_assoc,ENNReal.mul_inv_cancel hVpos hVfin,mul_one] at hK'
  ext B hB
  change law B=_
  rw [hlaw B hB,← hK',ProbabilityTheory.cond_apply (c60 d T)]
def e57 {n : ℕ} (p : Profile n) (A : Admissibility n)
    (M N : Matching n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n),σ.IsCycle ∧ σ ≠ Equiv.refl _ ∧
    (∀ m,σ m ≠ m → d1 p A M m=some (σ m)) ∧ N=σ.trans M
lemma e6 {n : ℕ} {p : Profile n} {A : Admissibility n} {N : Matching n}
    (hN : IsPartialStable p A N.toPartialMatching)
    (hbest : ∀ M : Matching n,IsPartialStable p A M.toPartialMatching →
      ∀ w,p.womanRank w (N.symm w) ≤ p.womanRank w (M.symm w)) :
    ∀ M : Matching n,IsPartialStable p A M.toPartialMatching →
      Relation.ReflTransGen
        (fun M M'=>e57 p A M M' ∧
          IsPartialStable p A M'.toPartialMatching ∧
          totalWifeRank p A M.toPartialMatching < totalWifeRank p A M'.toPartialMatching)
        M N:=by
  classical
  let V (M : Matching n):=totalWifeRank p A M.toPartialMatching
  let bound:=∑ M : Matching n,V M
  have hbound (M : Matching n) : V M ≤ bound :=
    Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ M)
  intro M
  induction M using (InvImage.wf (fun M=>bound - V M) Nat.lt_wfRel.wf).induction with
  | h M ih =>
    intro hM
    by_cases he : M=N
    · subst M
      exact .refl
    obtain ⟨σ,hcycle,hne,hsucc⟩:=b81 hM hN (hbest M hM) he
    let M':=σ.trans M
    have hsucc' (m : Fin n) (hm : σ m ≠ m):=(hsucc m hm).1
    obtain ⟨hs,hinc⟩:=d66 hM σ hsucc' hne
    have hlt : V M < V M':=hinc
    have hdec : bound - V M' < bound - V M:=by have hh:=hbound M'; omega
    exact (Relation.ReflTransGen.single ⟨⟨σ,hcycle,hne,hsucc',rfl⟩,hs,hinc⟩).trans (ih M' hdec hs)
def e76 {n : ℕ} (p : Profile n) : Profile n:=⟨p.womanRank,p.manRank⟩
def d2 {n : ℕ} (A : Admissibility n) : Admissibility n :=
  fun e=>A e.swap
def e54 {n : ℕ} (M : PartialMatching n) : PartialMatching n where
  pairs:=M.pairs.map (Equiv.prodComm _ _).toEmbedding
  left_inj:=by
    intro a ha b hb h
    obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp ha
    obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hb
    exact congrArg Prod.swap (M.right_inj hi hj h)
  right_inj:=by
    intro a ha b hb h
    obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp ha
    obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hb
    exact congrArg Prod.swap (M.left_inj hi hj h)
lemma f15 {n : ℕ} (M : PartialMatching n) (m w : Fin n) :
    (w,m) ∈ (e54 M).pairs ↔ (m,w) ∈ M.pairs:=by
  unfold e54
  exact Finset.mem_map_equiv
lemma e67 {n : ℕ} {P : Profile n} {A : Admissibility n}
    {M : PartialMatching n} (hM : IsPartialStable P A M) :
    IsPartialStable (e76 P) (d2 A) (e54 M):=by
  constructor
  · rintro ⟨w,m⟩ h
    exact hM.1 _ ((f15 M m w).mp h)
  · rintro w m ⟨ha,hw,hm⟩
    exact hM.2 m w ⟨ha,fun v hv=>hm v ((f15 M m v).mpr hv),
      fun u hu=>hw u ((f15 M u w).mpr hu)⟩
lemma c33 {a n : ℝ} (ha : 0 < a) (f : ℝ → ENNReal) (hf : Measurable f) :
    (∫⁻ x in Set.Ioc 0 n,f (a*x)) =
      ENNReal.ofReal a⁻¹*(∫⁻ z in Set.Ioc 0 (a*n),f z):=by
  have hm : Measurable (fun x : ℝ=>a*x):=measurable_const.mul measurable_id
  have he : (fun x : ℝ=>a*x) ⁻¹' Set.Ioc 0 (a*n)=Set.Ioc 0 n:=by
    ext x
    simp only [Set.mem_preimage,Set.mem_Ioc,mul_pos_iff_of_pos_left ha,
      mul_le_mul_iff_of_pos_left ha]
  rw [← he,← lintegral_map hf hm,← Measure.restrict_map hm measurableSet_Ioc,Real.map_volume_mul_left ha.ne',abs_of_pos (inv_pos.mpr ha),
    Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul]
lemma b36 (d : ℕ) {p A n : ℝ} (hp : 0 < p) (hA : 0 < A)
    (f : ℝ → ENNReal) (hf : Measurable f) :
    (∫⁻ B in Set.Ioc 0 n,ENNReal.ofReal ((A*B)^d)*f (p*A*B)) =
      ∫⁻ z in Set.Ioc 0 (p*A*n),ENNReal.ofReal (p⁻¹^(d+1)*z^d / A)*f z:=by
  let g (z : ℝ):=ENNReal.ofReal ((z/p)^d)*f z
  have hg : Measurable g:=by
    unfold g
    exact (((measurable_id.div_const p).pow_const d).ennreal_ofReal).mul hf
  have he (B : ℝ) : (p*A*B) / p=A*B:=by field_simp
  have hM : ∀ B : ℝ,ENNReal.ofReal ((A*B)^d)*f (p*A*B)=g ((p*A)*B):=by
    intro B
    change _=ENNReal.ofReal (((p*A*B)/p)^d)*f (p*A*B)
    rw [he]
  simp_rw [hM]
  rw [c33 (mul_pos hp hA) g hg,← lintegral_const_mul _ hg]
  refine setLIntegral_congr_fun measurableSet_Ioc fun z hz=>?_
  dsimp [g]
  rw [← mul_assoc,← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_nonneg hp.le hA.le))]
  congr 2
  simp only [div_eq_mul_inv,mul_pow,pow_succ,mul_inv]
  ring
lemma c5 {p n z : ℝ} (hp : 0 < p) (hn : 0 < n)
    (hz : z ∈ Set.Ioc (0 : ℝ) (p*n^2)) :
    (∫⁻ a in Set.Icc (z / (p*n)) n,ENNReal.ofReal a⁻¹) =
      ENNReal.ofReal (Real.log (p*n^2/z)):=by
  have hl : 0 < z / (p*n):=div_pos hz.1 (mul_pos hp hn)
  have hle : z / (p*n) ≤ n:=(div_le_iff₀ (mul_pos hp hn)).mpr (by
    nlinarith [hz.2])
  have hi : IntervalIntegrable (fun a : ℝ=>a⁻¹) volume (z / (p*n)) n:=by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_id.inv₀
    intro x hx
    exact (hl.trans_le ((Set.uIcc_of_le hle ▸ hx).1)).ne'
  have hint : IntegrableOn (fun a : ℝ=>a⁻¹) (Set.Icc (z / (p*n)) n):=by
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mp hi
  have hae : 0 ≤ᵐ[volume.restrict (Set.Icc (z / (p*n)) n)] (fun a : ℝ=>a⁻¹):=by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact inv_nonneg.mpr (hl.le.trans hx.1)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hae,← restrict_Ioc_eq_restrict_Icc,
    ← intervalIntegral.integral_of_le hle,integral_inv_of_pos hl hn]
  congr 2
  field_simp
lemma d25 (d : ℕ) {p n : ℝ} (hp : 0 < p) (hn : 0 < n)
    (f : ℝ → ENNReal) (hf : Measurable f) :
    (∫⁻ A in Set.Ioc 0 n,∫⁻ B in Set.Ioc 0 n,ENNReal.ofReal ((A*B)^d)*f (p*A*B)) =
      ∫⁻ z in Set.Ioc 0 (p*n^2),
        ENNReal.ofReal (p⁻¹^(d+1)*z^d)*f z*ENNReal.ofReal (Real.log (p*n^2/z)):=by
  let g (z : ℝ):=ENNReal.ofReal (p⁻¹^(d+1)*z^d)*f z
  have hg : Measurable g:=(by fun_prop : Measurable (fun z : ℝ =>
    ENNReal.ofReal (p⁻¹^(d+1)*z^d))).mul hf
  let E : Set (ℝ × ℝ):={az | az.1 ∈ Set.Ioc 0 n ∧ az.2 ∈ Set.Ioc 0 (p*az.1*n)}
  have hE : MeasurableSet E:=by
    have hi : MeasurableSet {az : ℝ × ℝ | az.2 ≤ p*az.1*n} :=
      measurableSet_le measurable_snd (by fun_prop)
    exact (measurable_fst measurableSet_Ioc).inter ((measurable_snd measurableSet_Ioi).inter hi)
  let F:=E.indicator (fun az=>ENNReal.ofReal az.1⁻¹*g az.2)
  have hF : Measurable F :=
    (measurable_fst.inv.ennreal_ofReal.mul (hg.comp measurable_snd)).indicator hE
  have hfirst (A : ℝ) : (∫⁻ z : ℝ,F (A,z)) =
      (Set.Ioc (0 : ℝ) n).indicator
        (fun a=>∫⁻ z in Set.Ioc 0 (p*a*n),
          ENNReal.ofReal (p⁻¹^(d+1)*z^d / a)*f z) A:=by
    by_cases hA : A ∈ Set.Ioc 0 n
    · rw [Set.indicator_of_mem hA,← lintegral_indicator measurableSet_Ioc]
      apply lintegral_congr
      intro z
      by_cases hz : z ∈ Set.Ioc 0 (p*A*n)
      · simp only [F,Set.indicator_of_mem (show (A,z) ∈ E from ⟨hA,hz⟩),Set.indicator_of_mem hz]
        change ENNReal.ofReal A⁻¹*(ENNReal.ofReal (p⁻¹^(d+1)*z^d)*f z)=_
        rw [← mul_assoc,← ENNReal.ofReal_mul (inv_nonneg.mpr hA.1.le)]
        congr 2
        ring
      · simp only [F,Set.indicator_of_notMem (show (A,z) ∉ E from fun h=>hz h.2),
          Set.indicator_of_notMem hz]
    · have hi (z : ℝ) : F (A,z)=0:=Set.indicator_of_notMem (show (A,z) ∉ E from fun h=>hA h.1) _
      simp_rw [hi,lintegral_zero,Set.indicator_of_notMem hA]
  have hsecond (z : ℝ) : (∫⁻ A : ℝ,F (A,z)) =
      (Set.Ioc (0 : ℝ) (p*n^2)).indicator (fun z =>
        g z*ENNReal.ofReal (Real.log (p*n^2/z))) z:=by
    by_cases hz : z ∈ Set.Ioc (0 : ℝ) (p*n^2)
    · have hl : 0 < z/(p*n):=div_pos hz.1 (mul_pos hp hn)
      have he (A : ℝ) : (A,z) ∈ E ↔ A ∈ Set.Icc (z/(p*n)) n:=by
        constructor
        · intro h
          refine ⟨(div_le_iff₀ (mul_pos hp hn)).mpr ?_,h.1.2⟩
          linarith only [h.2.2]
        · intro h
          refine ⟨⟨hl.trans_le h.1,h.2⟩,hz.1,?_⟩
          linarith only [(div_le_iff₀ (mul_pos hp hn)).mp h.1]
      have heq (A : ℝ) : F (A,z) =
          (Set.Icc (z/(p*n)) n).indicator (fun A=>ENNReal.ofReal A⁻¹*g z) A:=by
        simp [F,Set.indicator_apply,he]
      simp_rw [heq]
      rw [Set.indicator_of_mem hz,lintegral_indicator measurableSet_Icc,
        lintegral_mul_const _ (show Measurable (fun a : ℝ=>ENNReal.ofReal a⁻¹) from measurable_id.inv.ennreal_ofReal),
        c5 hp hn hz,mul_comm]
    · have h (A : ℝ) : (A,z) ∉ E:=by
        intro hA
        apply hz
        refine ⟨hA.2.1,hA.2.2.trans ?_⟩
        calc
          p*A*n ≤ p*n*n:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA.1.2 hp.le) hn.le
          _=_:=by ring
      simp_rw [F,Set.indicator_of_notMem (h _),lintegral_zero,Set.indicator_of_notMem hz]
  calc
    _=∫⁻ A in Set.Ioc 0 n,∫⁻ z in Set.Ioc 0 (p*A*n),
          ENNReal.ofReal (p⁻¹^(d+1)*z^d / A)*f z:=by
        exact setLIntegral_congr_fun measurableSet_Ioc fun A hA =>
          b36 d hp hA.1 f hf
    _=∫⁻ A : ℝ,∫⁻ z : ℝ,F (A,z):=by
      simp_rw [hfirst]
      rw [lintegral_indicator measurableSet_Ioc]
    _=∫⁻ z : ℝ,∫⁻ A : ℝ,F (A,z) :=
      lintegral_lintegral_swap (by exact hF.aemeasurable)
    _=_:=by
      simp_rw [hsecond]
      rw [lintegral_indicator measurableSet_Ioc]
lemma b4 {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    (hv : ∀ i ∈ s,v i ≤ 1) :
    (∏ i ∈ s,(1 - v i)) ≤ Real.exp (-∑ i ∈ s,v i):=by
  rw [← Finset.sum_neg_distrib,Real.exp_sum]
  exact Finset.prod_le_prod (fun i hi=>sub_nonneg.mpr (hv i hi))
    (fun i _=>by linarith [Real.add_one_le_exp (-v i)])
lemma d78 {m u : ℕ} (p : unitInterval) (x y : Fin m → unitInterval) :
    let X : ℝ:=∑ i,(x i : ℝ)
    let Y : ℝ:=∑ j,(y j : ℝ)
    (∏ i : Fin m,∏ j ∈ Finset.univ.erase i,(1 - (p : ℝ)*(x i : ℝ)*(y j : ℝ))) *
      (∏ i : Fin m,(1 - (p : ℝ)*(x i : ℝ))^u) *
      (∏ j : Fin m,(1 - (p : ℝ)*(y j : ℝ))^u) *
      (1 - (p : ℝ))^(u*u) ≤
      Real.exp (-(p : ℝ)*(X+u)*(Y+u)+(p : ℝ)*(∑ i,(x i : ℝ)*(y i : ℝ))):=by
  classical
  dsimp only
  have hmul (a b : unitInterval) : (p : ℝ)*(a : ℝ)*(b : ℝ) ≤ 1:=calc
    _ ≤ (p : ℝ)*1*1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left a.2.2 p.2.1) b.2.2 b.2.1 (mul_nonneg p.2.1 zero_le_one)
    _ ≤ _:=by simpa using p.2.2
  have h₁ : (∏ i : Fin m,∏ j ∈ Finset.univ.erase i,(1 - (p : ℝ)*(x i : ℝ)*(y j : ℝ))) ≤
      Real.exp (-∑ i : Fin m,∑ j ∈ Finset.univ.erase i,(p : ℝ)*(x i : ℝ)*(y j : ℝ)):=by
    rw [← Finset.sum_neg_distrib,Real.exp_sum]
    apply Finset.prod_le_prod
    · intro i _
      exact Finset.prod_nonneg fun j _=>sub_nonneg.mpr (hmul (x i) (y j))
    · intro i _
      exact b4 _ _ (fun j _=>hmul (x i) (y j))
  have happ (z : Fin m → unitInterval) :
      (∏ i : Fin m,(1 - (p : ℝ)*(z i : ℝ))^u) ≤
        Real.exp (-(u : ℝ)*((p : ℝ)*∑ i,(z i : ℝ))):=by
    rw [Finset.prod_pow]
    have h₀ (i : Fin m) : (p : ℝ)*(z i : ℝ) ≤ 1:=by
      exact (mul_le_of_le_one_right p.2.1 (z i).2.2).trans p.2.2
    refine (pow_le_pow_left₀
      (Finset.prod_nonneg fun i _=>sub_nonneg.mpr (h₀ i))
      (b4 _ _ (fun i _=>h₀ i)) _).trans_eq ?_
    rw [← Real.exp_nat_mul,← Finset.mul_sum]
    congr 1
    ring
  have hup : (1 - (p : ℝ)) ^ (u*u) ≤ Real.exp (-(u : ℝ)*u*p):=by
    refine (pow_le_pow_left₀ (sub_nonneg.mpr p.2.2)
      (show 1 - (p : ℝ) ≤ Real.exp (-(p : ℝ)) by linarith [Real.add_one_le_exp (-(p : ℝ))]) _).trans_eq ?_
    rw [← Real.exp_nat_mul,Nat.cast_mul]
    congr 1
    ring
  have hsum (i : Fin m) :
      ∑ j ∈ Finset.univ.erase i,(p : ℝ)*(x i : ℝ)*(y j : ℝ) =
      (p : ℝ)*(x i : ℝ)*(∑ j,(y j : ℝ)) - (p : ℝ)*(x i : ℝ)*(y i : ℝ):=by
    rw [Finset.mul_sum]
    apply eq_sub_of_add_eq
    exact Finset.sum_erase_add _ _ (Finset.mem_univ _)
  calc
    _ ≤ Real.exp (-∑ i : Fin m,∑ j ∈ Finset.univ.erase i,(p : ℝ)*(x i : ℝ)*(y j : ℝ)) *
          Real.exp (-(u : ℝ)*((p : ℝ)*∑ i : Fin m,(x i : ℝ))) *
          Real.exp (-(u : ℝ)*((p : ℝ)*∑ j : Fin m,(y j : ℝ))) *
          Real.exp (-(u : ℝ)*u*p):=by
      have hx₀ : 0 ≤ ∏ i : Fin m,(1 - (p : ℝ)*(x i : ℝ))^u :=
        Finset.prod_nonneg fun i _=>pow_nonneg
          (sub_nonneg.mpr ((mul_le_of_le_one_right p.2.1 (x i).2.2).trans p.2.2)) _
      have hy₀ : 0 ≤ ∏ i : Fin m,(1 - (p : ℝ)*(y i : ℝ))^u :=
        Finset.prod_nonneg fun i _=>pow_nonneg
          (sub_nonneg.mpr ((mul_le_of_le_one_right p.2.1 (y i).2.2).trans p.2.2)) _
      exact mul_le_mul
        (mul_le_mul (mul_le_mul h₁ (happ x) hx₀ (Real.exp_nonneg _))
          (happ y) hy₀ (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)))
        hup (pow_nonneg (sub_nonneg.mpr p.2.2) _)
        (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _))
    _=_:=by
      have hsumTotal :
          (∑ i : Fin m,∑ j ∈ Finset.univ.erase i,(p : ℝ)*(x i : ℝ)*(y j : ℝ)) =
          (p : ℝ)*(∑ i,(x i : ℝ))*(∑ j,(y j : ℝ)) -
            (p : ℝ)*(∑ i,(x i : ℝ)*(y i : ℝ)):=by
        simp_rw [hsum]
        rw [Finset.sum_sub_distrib]
        congr 1
        · rw [← Finset.sum_mul,← Finset.mul_sum]
        · simp_rw [mul_assoc,← Finset.mul_sum]
      rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,hsumTotal]
      congr 1
      ring
lemma e95 (m : ℕ) (hm : 1 ≤ m) {l : ℝ} (hl : l < 1) :
    (∫⁻ z : ℝ in Set.Ioi 0,ENNReal.ofReal (Real.exp (l*z)*e38 m z)) =
      ENNReal.ofReal ((1-l)⁻¹^m):=by
  have hi : IntegrableOn (fun z=>Real.exp (l*z)*e38 m z) (Set.Ioi 0):=by
    apply Integrable.of_integral_ne_zero
    rw [f10 m hm hl]
    exact pow_ne_zero _ (inv_ne_zero (sub_pos.mpr hl).ne')
  have hn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioi 0)]
      (fun z=>Real.exp (l*z)*e38 m z):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hz' : 0 ≤ z:=hz.le
    unfold e38
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,f10 m hm hl]
lemma d5 (m : ℕ) (hm : 1 ≤ m) (l t a : ℝ) (hl : l+t < 1) :
    (∫⁻ z : ℝ in Set.Ioi 0 ∩ {z | a ≤ t*z},
      ENNReal.ofReal (Real.exp (l*z)*e38 m z)) ≤
      ENNReal.ofReal (Real.exp (-a)*(1-l-t)⁻¹^m):=by
  let F (z : ℝ):=ENNReal.ofReal (Real.exp ((l+t)*z)*e38 m z)
  have hF : Measurable F:=by unfold F e38; fun_prop
  have hs : MeasurableSet (Set.Ioi 0 ∩ {z : ℝ | a ≤ t*z}) :=
    measurableSet_Ioi.inter (measurableSet_le measurable_const (measurable_const.mul measurable_id))
  calc
    _ ≤ ∫⁻ z : ℝ in Set.Ioi 0 ∩ {z | a ≤ t*z},ENNReal.ofReal (Real.exp (-a))*F z:=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hs] with z hz
      have hz' : 0 ≤ z:=hz.1.le
      have hd : 0 ≤ e38 m z:=by unfold e38; positivity
      have ha' : a ≤ t*z:=hz.2
      have ha : l*z ≤ -a+(l+t)*z:=by linarith only [ha']
      dsimp [F]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← mul_assoc,← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) hd)
    _ ≤ ∫⁻ z : ℝ in Set.Ioi 0,ENNReal.ofReal (Real.exp (-a))*F z :=
      lintegral_mono_set Set.inter_subset_left
    _=_:=by
      rw [lintegral_const_mul _ hF,show (∫⁻ z : ℝ in Set.Ioi 0,F z) =
        ENNReal.ofReal ((1-(l+t))⁻¹^m) from e95 m hm hl,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      congr 4
      ring
lemma a62 {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ t₁ t₂ κ : ℝ,0 < t₁ ∧ t₂ < 0 ∧ 0 < κ ∧
      ∀ᶠ l : ℝ in 𝓝 0,
        l+t₁ < 1 ∧ l+t₂ < 1 ∧
        -t₁*(1+θ) - Real.log (1-l-t₁) < -κ ∧
        -t₂*(1-θ) - Real.log (1-l-t₂) < -κ:=by
  let t:=θ/4
  have ht : 0 < t:=by dsimp [t]; linarith
  have ht' : t < 1 / 4:=by dsimp [t]; linarith
  have h₁ : -t*(1+θ) - Real.log (1-t) < 0:=by
    have hpos : 0 < 1-t:=by linarith
    have hl:=Real.one_sub_inv_le_log_of_pos hpos
    have h : (1-t)⁻¹ < 1+t*(1+θ):=by
      rw [← one_div]
      apply (div_lt_iff₀ hpos).mpr
      have ha : 0 < θ - t*(1+θ):=by
        have:=mul_pos ht (by linarith : 0 < 3-θ)
        dsimp [t] at this ⊢
        nlinarith
      nlinarith [mul_pos ht ha]
    linarith
  have h₂ : -(-t)*(1-θ) - Real.log (1-(-t)) < 0:=by
    have hpos : 0 < 1+t:=by linarith
    have hl:=Real.one_sub_inv_le_log_of_pos hpos
    have h : (1+t)⁻¹ < 1 - t*(1-θ):=by
      rw [← one_div]
      apply (div_lt_iff₀ hpos).mpr
      have ha : 0 < θ - t*(1-θ):=by
        have:=mul_pos ht (by linarith : 0 < 3+θ)
        dsimp [t] at this ⊢
        nlinarith
      nlinarith [mul_pos ht ha]
    rw [sub_neg_eq_add]
    linarith
  let κ:=min (-(-t*(1+θ) - Real.log (1-t))/2) (-(-(-t)*(1-θ) - Real.log (1-(-t)))/2)
  have hκ : 0 < κ:=lt_min (by linarith) (by linarith)
  have ha : -t*(1+θ) - Real.log (1-t) < -κ:=by
    have:=min_le_left (-(-t*(1+θ) - Real.log (1-t))/2)
      (-(-(-t)*(1-θ) - Real.log (1-(-t)))/2)
    change κ ≤ _ at this
    linarith
  have hb : -(-t)*(1-θ) - Real.log (1-(-t)) < -κ:=by
    have:=min_le_right (-(-t*(1+θ) - Real.log (1-t))/2)
      (-(-(-t)*(1-θ) - Real.log (1-(-t)))/2)
    change κ ≤ _ at this
    linarith
  refine ⟨t,-t,κ,ht,neg_neg_of_pos ht,hκ,?_⟩
  have hc (a b : ℝ) (hb : b < 1) : ContinuousAt (fun l : ℝ =>
      a - Real.log (1-l-b)) 0:=by
    exact continuousAt_const.sub ((Real.continuousAt_log (by dsimp; linarith)).comp (by fun_prop))
  filter_upwards [(continuousAt_id.add (continuousAt_const (y:=t))).tendsto.eventually_lt_const
      (by linarith : (0 : ℝ)+t < 1),
    (continuousAt_id.add (continuousAt_const (y:=-t))).tendsto.eventually_lt_const
      (by linarith : (0 : ℝ)+(-t) < 1),
    (hc (-t*(1+θ)) t (by linarith)).tendsto.eventually_lt_const (by simpa using ha),
    (hc (-(-t)*(1-θ)) (-t) (by linarith)).tendsto.eventually_lt_const (by simpa using hb)]
    with l h₁' h₂' h₃ h₄
  exact ⟨h₁',h₂',h₃,h₄⟩
lemma f4 (b θ : ℝ) (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ κ > 0,∀ᶠ m : ℕ in atTop,
      (∫⁻ z : ℝ in Set.Ioi 0 ∩ {z | (1+θ)*(m : ℝ) < z},
          ENNReal.ofReal (Real.exp (b/m*z)*e38 m z)) ≤
        ENNReal.ofReal (Real.exp (-κ*m)) ∧
      (∫⁻ z : ℝ in Set.Ioi 0 ∩ {z | z < (1-θ)*(m : ℝ)},
          ENNReal.ofReal (Real.exp (b/m*z)*e38 m z)) ≤
        ENNReal.ofReal (Real.exp (-κ*m)):=by
  obtain ⟨t₁,t₂,κ,ht₁,ht₂,hκ,ht⟩:=a62 hθ hθ'
  have hb : Tendsto (fun m : ℕ=>b / (m : ℝ)) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using ((tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.const_mul b)
  refine ⟨κ,hκ,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ),hb.eventually ht] with m hm h
  have bound (t T : ℝ) (hl : b/m+t < 1)
      (ht : -t*T - Real.log (1-b/m-t) < -κ) :
      (∫⁻ z : ℝ in Set.Ioi 0 ∩ {z | (t*T)*(m : ℝ) ≤ t*z},
          ENNReal.ofReal (Real.exp (b/m*z)*e38 m z)) ≤
        ENNReal.ofReal (Real.exp (-κ*m)):=by
    have hr : 0 < (1-b/(m : ℝ)-t):=by linarith
    refine (d5 m hm _ _ _ hl).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [show (1-b/(m : ℝ)-t)⁻¹^m =
      Real.exp ((m : ℝ)*(-Real.log (1-b/(m : ℝ)-t))) by
        rw [Real.exp_nat_mul,Real.exp_neg,Real.exp_log hr],← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh:=mul_le_mul_of_nonneg_right ht.le (show 0 ≤ (m : ℝ) by positivity)
    linarith
  refine ⟨(lintegral_mono_set ?_).trans (bound t₁ (1+θ) h.1 h.2.2.1),
    (lintegral_mono_set ?_).trans (bound t₂ (1-θ) h.2.1 h.2.2.2)⟩
  · rintro z ⟨hz,hz'⟩
    exact ⟨hz,by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hz'.le ht₁.le⟩
  · rintro z ⟨hz,hz'⟩
    exact ⟨hz,by rw [mul_assoc]; exact mul_le_mul_of_nonpos_left hz'.le ht₂.le⟩
lemma c50 {a b c η : ℝ}
    (hη : η ≤ 1 / 2) (ha : |a - 1| ≤ η) (hb : |b - 1| ≤ η) (hc : |c - 1| ≤ η) :
    |a*b*c - 1| ≤ 8*η:=by
  have hη₀ : 0 ≤ η:=(abs_nonneg _).trans ha
  have hB : |b| ≤ 3 / 2:=by
    rw [show b=(b - 1)+1 by ring]
    have h:=abs_add_le (b - 1) (1 : ℝ)
    rw [abs_one] at h
    linarith
  have hC : |c| ≤ 3 / 2:=by
    rw [show c=(c - 1)+1 by ring]
    have h:=abs_add_le (c - 1) (1 : ℝ)
    rw [abs_one] at h
    linarith
  have h₁ : |(a - 1)*b*c| ≤ (9/4)*η:=by
    simp only [abs_mul]
    exact (mul_le_mul (mul_le_mul ha hB (abs_nonneg _) hη₀) hC
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h₂ : |(b - 1)*c| ≤ (3/2)*η:=by
    rw [abs_mul]
    exact (mul_le_mul hb hC (abs_nonneg _) hη₀).trans_eq (by ring)
  rw [show a*b*c - 1=(a-1)*b*c+(b-1)*c+(c-1) by ring]
  have h:=abs_add_le ((a-1)*b*c+(b-1)*c) (c-1)
  have h':=abs_add_le ((a-1)*b*c) ((b-1)*c)
  linarith
lemma e35 {p n X Y W H a : ℝ}
    (hp : 0 < p) (hn : 0 < n) (hX : 0 < X) (hY : 0 < Y)
    (hW : |W / (p*n*X) - 1| ≤ min (1/2) (a/8))
    (hH : |H / (p*n*Y) - 1| ≤ min (1/2) (a/8))
    (hXY : |p*X*Y/n - 1| ≤ min (1/2) (a/8)) :
    |W / Real.sqrt (p*n^3)*(H / Real.sqrt (p*n^3)) - 1| ≤ a:=by
  have hh : 0 < p*n^3:=by positivity
  have hs:=Real.sqrt_pos.mpr hh
  have h : W / Real.sqrt (p*n^3)*(H / Real.sqrt (p*n^3)) =
      W / (p*n*X)*(H / (p*n*Y))*(p*X*Y/n):=by
    rw [← mul_div_mul_comm,← pow_two,Real.sq_sqrt hh.le]
    field_simp
  rw [h]
  exact (c50 (min_le_left _ _) hW hH hXY).trans (by
    linarith [min_le_right (1/2 : ℝ) (a/8)])
lemma a97 {δ : ℝ} (hδ : 0 < δ) :
    ∃ ζ b : ℝ,0 < ζ ∧ 0 < b ∧ b < 2/3 ∧
      b=2*(1+ζ)/(3*Real.sqrt (1+δ)):=by
  have h : 1 < Real.sqrt (1+δ):=by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)
      (show (1 : ℝ) < 1+δ by linarith)
  let ζ:=(Real.sqrt (1+δ)-1)/2
  have hζ : 0 < ζ:=div_pos (sub_pos.mpr h) (by norm_num)
  let b:=2*(1+ζ)/(3*Real.sqrt (1+δ))
  refine ⟨ζ,b,hζ,by dsimp [b]; positivity,?_,rfl⟩
  refine (div_lt_iff₀ (by positivity : 0 < 3*Real.sqrt (1+δ))).mpr ?_
  dsimp [ζ]
  linarith
lemma d79 {δ ζ b c n W H q r η : ℝ}
    (hδ : 0 < δ) (hζ : 0 < ζ) (hn : 1 < n)
    (hc : (9/4)*(1+δ)*(Real.log n)^2 ≤ c)
    (hb : b=2*(1+ζ)/(3*Real.sqrt (1+δ))) (hb₀ : 0 < b)
    (hW : W ≤ (1+ζ)*n*Real.log n) (hH : H ≤ (1+ζ)*n*Real.log n)
    (hprod : |q*r - 1| ≤ η) (hr₀ : 0 < r) (hr : r ≤ b) (hη : η < 1-(3/2)*b) :
    W/(n*Real.sqrt c) ≤ b ∧ H/(n*Real.sqrt c) ≤ b ∧ 3/2 < q:=by
  have hn₀ : 0 < n:=by linarith
  have hL:=Real.log_pos hn
  have hδ₀ : 0 < 1+δ:=by positivity
  have ht : 0 < Real.sqrt (1+δ):=Real.sqrt_pos.mpr hδ₀
  have hscale : (3/2)*Real.sqrt (1+δ)*Real.log n ≤ Real.sqrt c:=by
    have hu:=Real.sqrt_le_sqrt hc
    have hs : ((3/2)*Real.sqrt (1+δ)*Real.log n)^2=(9/4)*(1+δ)*(Real.log n)^2:=by
      calc
        _=(9/4)*(Real.sqrt (1+δ))^2*(Real.log n)^2:=by ring
        _=_:=by rw [Real.sq_sqrt hδ₀.le]
    rw [← hs,Real.sqrt_sq (by positivity)] at hu
    exact hu
  have hpos : 0 < Real.sqrt c:=(show 0 < (3/2)*Real.sqrt (1+δ)*Real.log n by positivity).trans_le hscale
  have hu : (1+ζ)*n*Real.log n ≤ b*(n*Real.sqrt c):=by
    have h:=mul_le_mul_of_nonneg_left hscale (show 0 ≤ b*n by positivity)
    have h' : b*n*((3/2)*Real.sqrt (1+δ)*Real.log n)=(1+ζ)*n*Real.log n:=by
      rw [hb]
      field_simp
    rw [h'] at h
    simpa only [mul_assoc] using h
  have hqp : (3/2)*r < q*r:=by linarith [(abs_le.mp hprod).1]
  exact ⟨(div_le_iff₀ (mul_pos hn₀ hpos)).mpr (hW.trans hu),
    (div_le_iff₀ (mul_pos hn₀ hpos)).mpr (hH.trans hu),lt_of_mul_lt_mul_right hqp hr₀.le⟩
lemma d56 :
    ∀ᵐ x : ℝ ∂ProbabilityTheory.expMeasure 1,0 < x:=by
  apply ae_iff.mpr
  rw [show {x : ℝ | ¬ 0 < x}=Set.Iic 0 by ext; simp,
    ProbabilityTheory.expMeasure,ProbabilityTheory.gammaMeasure,withDensity_apply _ measurableSet_Iic]
  rw [← restrict_Iio_eq_restrict_Iic]
  exact ProbabilityTheory.lintegral_gammaPDF_of_nonpos le_rfl
lemma f23 {t : ℝ} (ht : t < 1) :
    (∫⁻ x,ENNReal.ofReal (Real.exp (t*x)) ∂ProbabilityTheory.expMeasure 1) =
      ENNReal.ofReal (1-t)⁻¹:=by
  have hpdf : (volume : Measure ℝ).withDensity (ProbabilityTheory.exponentialPDF 1) =
      ProbabilityTheory.expMeasure 1:=rfl
  have hmf : Measurable (ProbabilityTheory.exponentialPDF 1) :=
    (ProbabilityTheory.measurable_exponentialPDFReal 1).ennreal_ofReal
  have hmg : Measurable (fun x : ℝ=>ENNReal.ofReal (Real.exp (t*x))):=by fun_prop
  rw [← hpdf,lintegral_withDensity_eq_lintegral_mul _ hmf hmg]
  simp only [Pi.mul_apply]
  have he (x : ℝ) :
      ProbabilityTheory.exponentialPDF 1 x*ENNReal.ofReal (Real.exp (t*x)) =
        (Set.Ioi (0 : ℝ)).indicator
          (fun u=>ENNReal.ofReal (Real.exp (t*u)*e38 1 u)) x ∨ x=0:=by
    by_cases hx₀ : x=0
    · exact Or.inr hx₀
    left
    by_cases hx : 0 < x
    · rw [Set.indicator_of_mem (show x ∈ Set.Ioi 0 from hx),
        ProbabilityTheory.exponentialPDF_of_nonneg hx.le,one_mul,
        ← ENNReal.ofReal_mul (by positivity)]
      simp [e38,mul_comm]
    · have hn : x < 0:=lt_of_le_of_ne (le_of_not_gt hx) hx₀
      rw [ProbabilityTheory.exponentialPDF_of_neg hn,zero_mul,
        Set.indicator_of_notMem (show x ∉ Set.Ioi 0 from hx)]
  have hs : ∀ᵐ x : ℝ ∂volume,x ≠ 0:=by
    apply ae_iff.mpr
    simp
  rw [lintegral_congr_ae (f:=fun x=>ProbabilityTheory.exponentialPDF 1 x *
      ENNReal.ofReal (Real.exp (t*x))) (g:=(Set.Ioi (0 : ℝ)).indicator
        (fun u=>ENNReal.ofReal (Real.exp (t*u)*e38 1 u))) (by
    filter_upwards [hs] with x hx
    exact (he x).resolve_right hx),lintegral_indicator measurableSet_Ioi]
  simpa using e95 1 (by norm_num) ht
lemma e82 (m : ℕ) {t : ℝ} (ht : t < 1) :
    (∫⁻ x : Fin m → ℝ,ENNReal.ofReal (Real.exp (t*∑ i,x i))
      ∂(Measure.pi fun _=>ProbabilityTheory.expMeasure 1)) =
      ENNReal.ofReal ((1-t)⁻¹^m):=by
  have hh (x : Fin m → ℝ) : ENNReal.ofReal (Real.exp (t*∑ i,x i)) =
      ∏ i,ENNReal.ofReal (Real.exp (t*x i)):=by
    rw [Finset.mul_sum,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _=>Real.exp_nonneg _)]
  rw [d63,lintegral_withDensity_eq_lintegral_mul]
  · simp only [Pi.mul_apply,hh,← Finset.prod_mul_distrib]
    have hm (i : Fin m) : Measurable (fun x : ℝ=>ProbabilityTheory.exponentialPDF 1 x *
        ENNReal.ofReal (Real.exp (t*x))) :=
      (ProbabilityTheory.measurable_exponentialPDFReal 1).ennreal_ofReal.mul (by fun_prop)
    rw [a34 _ _ hm]
    have he : (∫⁻ x,ProbabilityTheory.exponentialPDF 1 x*ENNReal.ofReal (Real.exp (t*x))) =
        ENNReal.ofReal (1-t)⁻¹:=by
      have hmf : Measurable (ProbabilityTheory.exponentialPDF 1) :=
        (ProbabilityTheory.measurable_exponentialPDFReal 1).ennreal_ofReal
      have hmg : Measurable (fun x : ℝ=>ENNReal.ofReal (Real.exp (t*x))):=by fun_prop
      exact (lintegral_withDensity_eq_lintegral_mul _ hmf hmg).symm.trans (f23 ht)
    simp only [he,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      ENNReal.ofReal_pow (inv_nonneg.mpr (sub_nonneg.mpr ht.le))]
  · exact Finset.measurable_prod _ fun i _ =>
      (ProbabilityTheory.measurable_exponentialPDFReal 1).ennreal_ofReal.comp (measurable_pi_apply i)
  · fun_prop
lemma e25 {h : ℝ} (hh : 0 < h) :
    ∃ γ > 0,∀ m : ℕ,(Measure.pi (fun _ : Fin m=>ProbabilityTheory.expMeasure 1))
      {x | (1+h)*(m : ℝ) < ∑ i,x i} ≤ ENNReal.ofReal (Real.exp (-γ*m)):=by
  let t:=min (1/4 : ℝ) (h/(2*(1+h)))
  have ht : 0 < t:=lt_min (by norm_num) (by positivity)
  have ht' : t < 1:=(min_le_left _ _).trans_lt (by norm_num)
  let γ:=t*(1+h)+Real.log (1-t)
  have hg : 0 < γ:=by
    have ht1:=sub_pos.mpr ht'
    have hlog:=Real.one_sub_inv_le_log_of_pos ht1
    have h₀ : t*(1+h) ≤ h/2:=by
      have hb:=(le_div_iff₀ (by positivity : 0 < 2*(1+h))).mp (min_le_right (1/4 : ℝ)
        (h/(2*(1+h))))
      change t*(2*(1+h)) ≤ h at hb
      linarith
    have h₁ : (1-t)⁻¹ < 1+t*(1+h):=by
      rw [← one_div]
      apply (div_lt_iff₀ ht1).mpr
      nlinarith [mul_pos ht (show 0 < h - t*(1+h) by linarith)]
    dsimp [γ]
    linarith
  refine ⟨γ,hg,fun m=>?_⟩
  let ν : Measure (Fin m → ℝ):=Measure.pi fun _=>ProbabilityTheory.expMeasure 1
  let S : Set (Fin m → ℝ):={x | (1+h)*(m : ℝ) < ∑ i,x i}
  have hS : MeasurableSet S:=measurableSet_lt measurable_const (by fun_prop)
  have hF : Measurable (fun x : Fin m → ℝ=>ENNReal.ofReal (Real.exp (t*∑ i,x i))):=by fun_prop
  calc
    ν S=∫⁻ x,S.indicator (1 : (Fin m → ℝ) → ENNReal) x ∂ν :=
      (lintegral_indicator_one hS).symm
    _ ≤ ∫⁻ x,ENNReal.ofReal (Real.exp (-t*((1+h)*m))) *
        ENNReal.ofReal (Real.exp (t*∑ i,x i)) ∂ν:=by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ S
      · simp only [Set.indicator_of_mem hx,Pi.one_apply]
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),
          ← Real.exp_add,← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        apply Real.one_le_exp
        have hh:=mul_le_mul_of_nonneg_left (show (1+h)*(m : ℝ) ≤ ∑ i,x i from (show
          (1+h)*(m : ℝ) < ∑ i,x i from hx).le) ht.le
        linarith
      · rw [Set.indicator_of_notMem hx]
        exact bot_le
    _=_:=by
      rw [lintegral_const_mul _ hF,e82 m ht',
        show (1-t)⁻¹ ^ m=Real.exp ((m : ℝ)*(-Real.log (1-t))) by
          rw [Real.exp_nat_mul,Real.exp_neg,Real.exp_log (sub_pos.mpr ht')],
        ← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
      congr 2
      dsimp [γ]
      ring
lemma e77 {h : ℝ} (hh : 0 < h) :
    ∃ γ > 0,∀ (d : ℕ) (T : ℝ),0 < T →
      e85 d T ≤ ENNReal.ofReal
        (Real.exp (-γ*(d+1 : ℕ)) +
          Real.exp (-((d+1 : ℕ) : ℝ)*Real.exp (-((1+h)*(d+1 : ℕ)/T)))):=by
  obtain ⟨γ,hγ,htail⟩:=e25 hh
  refine ⟨γ,hγ,fun d T hT=>?_⟩
  have:=ProbabilityTheory.isProbabilityMeasure_expMeasure (show (0 : ℝ) < 1 by norm_num)
  let ν : Measure (Fin (d+1) → ℝ):=Measure.pi fun _=>ProbabilityTheory.expMeasure 1
  let S (x : Fin (d+1) → ℝ):=∑ i,x i
  let T₀ : ℝ:=(1+h)*(d+1 : ℕ)
  let H : Set (Fin (d+1) → ℝ):={x | T₀ < S x}
  let C : Set (Fin (d+1) → ℝ):=Set.univ.pi fun _=>Set.Iic (T₀/T)
  let F:=b10 d T
  have hF : Measurable F:=by unfold F b10; fun_prop
  have hcap : e85 d T=ν (F ⁻¹' e50 d T):=by
    rw [← Measure.map_apply hF (a88 _ _)]
    change _=((Measure.pi fun _ : Fin (d+1)=>ProbabilityTheory.expMeasure 1).map
      (b10 d T)) (e50 d T)
    rw [c88 d hT,ProbabilityTheory.cond_apply (c60 _ _),
      Set.inter_eq_right.mpr (c9 d T),e85,if_neg hT.ne',
      div_eq_mul_inv,mul_comm]
  have hpos : ∀ᵐ x ∂ν,∀ i,0 < x i:=by
    apply ae_all_iff.mpr
    intro i
    let e:=fun x : Fin (d+1) → ℝ=>x i
    have hm : MeasurePreserving e ν (ProbabilityTheory.expMeasure 1) :=
      measurePreserving_eval _ i
    have haux : ∀ᵐ y : ℝ ∂ν.map e,0 < y:=hm.map_eq.symm ▸ d56
    exact (ae_map_iff hm.aemeasurable measurableSet_Ioi).mp haux
  have hmon : ν (F ⁻¹' e50 d T) ≤ ν (H ∪ C):=by
    apply measure_mono_ae
    filter_upwards [hpos] with x hx hxB
    by_cases hs : T₀ < S x
    · exact Or.inl hs
    right
    have hsum : 0 < S x:=by
      exact (hx 0).trans_le (Finset.single_le_sum (fun i _=>(hx i).le) (Finset.mem_univ 0))
    have hcoef : 0 < T / S x:=div_pos hT hsum
    have hscale (i : Fin (d+1)) (hi : (T / S x)*x i ≤ 1) : x i ≤ T₀/T:=by
      have hi':=mul_le_mul_of_nonneg_right hi hsum.le
      rw [one_mul,show (T / S x)*x i*S x=x i*T by field_simp] at hi'
      exact (le_div_iff₀ hT).mpr (hi'.trans (le_of_not_gt hs))
    have hzero : (T / S x)*x 0 ≤ 1:=by
      have hrest : T - (∑ i : Fin d,F x i)=(T / S x)*x 0:=by
        change T - (∑ i : Fin d,(T/S x)*x i.succ)=_
        rw [← Finset.mul_sum]
        have he : S x=x 0+∑ i : Fin d,x i.succ:=Fin.sum_univ_succ _
        calc
          _=(T/S x)*S x - (T/S x)*∑ i : Fin d,x i.succ:=by rw [div_mul_cancel₀ _ hsum.ne']
          _=_:=by rw [← mul_sub,he,add_sub_cancel_right]
      have hB : F x ∈ e50 d T:=hxB
      rw [← hrest]
      exact hB.2.2
    refine fun i _=>?_
    refine Fin.cases (hscale 0 hzero) (fun j=>hscale j.succ ?_) i
    have hB : F x ∈ e50 d T:=hxB
    exact (hB.1 j (Set.mem_univ _)).2
  have hC : ν C=ENNReal.ofReal (1 - Real.exp (-(T₀/T)))^(d+1):=by
    have hT₀ : 0 ≤ T₀/T:=by dsimp [T₀]; positivity
    change (Measure.pi (fun _ : Fin (d+1)=>ProbabilityTheory.expMeasure 1))
      (Set.univ.pi fun _=>Set.Iic (T₀/T))=_
    rw [Measure.pi_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      ← ProbabilityTheory.ofReal_cdf _,ProbabilityTheory.cdf_expMeasure_eq one_pos,
      if_pos hT₀,one_mul]
  have hbound : ν C ≤ ENNReal.ofReal (Real.exp (-((d+1 : ℕ) : ℝ)*Real.exp (-(T₀/T)))):=by
    have hz : 0 ≤ T₀/T:=by dsimp [T₀]; positivity
    have h₀:=sub_nonneg.mpr ((Real.exp_le_one_iff).mpr (neg_nonpos.mpr hz))
    have hpos:=Real.exp_nonneg (-Real.exp (-(T₀/T)))
    rw [hC,← ENNReal.ofReal_pow h₀,
      show -((d+1 : ℕ) : ℝ)*Real.exp (-(T₀/T)) =
        ((d+1 : ℕ) : ℝ)*(-Real.exp (-(T₀/T))) by ring,Real.exp_nat_mul]
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ h₀
    linarith [Real.add_one_le_exp (-Real.exp (-(T₀/T)))]
  rw [hcap,ENNReal.ofReal_add (by positivity) (by positivity)]
  exact hmon.trans ((measure_union_le _ _).trans (add_le_add (htail (d+1)) hbound))
def e64 (x y : unitInterval) : Set (Bool × ℝ × ℝ) :=
  {true} ×ˢ (Set.Iio (x : ℝ) ×ˢ Set.Ici (y : ℝ))
lemma c4 (p x y : unitInterval)
    (h : 0 < 1 - (p : ℝ)*(x : ℝ)*(y : ℝ)) :
    ProbabilityTheory.cond (f24 p) (d83 (some x) (some y))
      (e64 x y) =
      ENNReal.ofReal ((p : ℝ)*x*(1-y) / (1-(p : ℝ)*x*y)):=by
  have:=b76
  have : IsProbabilityMeasure (f24 p):=by unfold f24; infer_instance
  let E:=d83 (some x) (some y)
  let R:=e64 x y
  have hE : MeasurableSet E:=((measurableSet_singleton _).prod
    (measurableSet_Iio.prod measurableSet_Iio)).compl
  have hsub : R ⊆ E:=by
    intro z hz hbad
    exact (not_lt_of_ge (show (y : ℝ) ≤ z.2.2 from hz.2.2)) (show z.2.2 < (y : ℝ) from hbad.2.2)
  have hmass:=c16 p (some x) (some y)
  change ProbabilityTheory.cond (f24 p) E R=_
  rw [ProbabilityTheory.cond_apply hE,Set.inter_eq_right.mpr hsub,hmass]
  have hx : f6 (Set.Iio (x : ℝ))=ENNReal.ofReal (x : ℝ) :=
    b54 (some x)
  have hy : f6 (Set.Ici (y : ℝ))=ENNReal.ofReal (1-(y : ℝ)):=by
    rw [f6,Measure.restrict_apply measurableSet_Ici,
      show Set.Ici (y : ℝ) ∩ Set.Icc 0 1=Set.Icc (y : ℝ) 1 by
        ext x
        exact ⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,y.2.1.trans h.1,h.2⟩⟩,
      Real.volume_Icc]
  have hp : (ProbabilityTheory.bernoulliMeasure true false p) {true}=ENNReal.ofReal (p : ℝ):=by
    simp [unitInterval.toNNReal,ENNReal.ofReal,Real.toNNReal_of_nonneg p.2.1]; rfl
  change _*f24 p (e64 x y)=_
  rw [e64,f24,Measure.prod_prod,Measure.prod_prod,hx,hy,hp]
  change (ENNReal.ofReal (1-(p : ℝ)*x*y))⁻¹ *
    (ENNReal.ofReal (p : ℝ)*(ENNReal.ofReal (x : ℝ)*ENNReal.ofReal (1-(y : ℝ))))=_
  rw [← mul_assoc (ENNReal.ofReal (p : ℝ)),← ENNReal.ofReal_mul p.2.1,
    ← ENNReal.ofReal_mul (mul_nonneg p.2.1 x.2.1),mul_comm,← div_eq_mul_inv,
    ← ENNReal.ofReal_div_of_pos h]
lemma b99 (p x y : unitInterval)
    (h : 0 < 1 - (p : ℝ)*(x : ℝ)*(y : ℝ)) :
    (p : ℝ)*x*(1-y) ≤ (p : ℝ)*x*(1-y)/(1-(p : ℝ)*x*y) ∧
     (p : ℝ)*x*(1-y)/(1-(p : ℝ)*x*y) ≤ (p : ℝ)*x:=by
  have ha : 0 ≤ (p : ℝ)*x:=mul_nonneg p.2.1 x.2.1
  have ha₁ : (p : ℝ)*x ≤ 1:=(mul_le_of_le_one_right p.2.1 x.2.2).trans p.2.2
  have hb : 0 ≤ (1-(y : ℝ)):=sub_nonneg.mpr y.2.2
  refine ⟨(le_div_iff₀ h).mpr ?_,(div_le_iff₀ h).mpr ?_⟩
  · have hr : 1-(p : ℝ)*x*y ≤ 1:=by nlinarith [mul_nonneg ha y.2.1]
    exact mul_le_of_le_one_right (mul_nonneg ha hb) hr
  · have hr : 1-(y : ℝ) ≤ 1-(p : ℝ)*x*y:=by nlinarith [mul_le_mul_of_nonneg_right ha₁ y.2.1]
    exact mul_le_mul_of_nonneg_left hr ha
noncomputable def f28 {ι : Type*} [Fintype ι] (p : unitInterval) :
    Measure (ι → Bool) :=
  Measure.pi fun _=>ProbabilityTheory.bernoulliMeasure true false p
def d55 {ι : Type*} (s : Finset ι) : Set (ι → Bool) :=
  {x | ∀ e ∈ s,x e=true}
lemma b48 {ι : Type*} [Fintype ι] (p : unitInterval) (s : Finset ι) :
    f28 p (d55 s)=ENNReal.ofReal (p : ℝ) ^ s.card:=by
  classical
  rw [show d55 s=Set.univ.pi (fun e=>if e ∈ s then {true} else Set.univ) by
    ext x; simp only [d55,Set.mem_ofPred_eq,Set.mem_pi,Set.mem_univ,
      forall_const]; constructor
    · intro hx e
      by_cases he : e ∈ s <;> simp [he,hx]
    · intro hx e he
      simpa [he] using hx e]
  unfold f28
  rw [Measure.pi_pi]
  calc
    _=∏ e,if e ∈ s then ENNReal.ofReal (p : ℝ) else 1:=by
      apply Finset.prod_congr rfl
      intro e _
      by_cases he : e ∈ s
      · simp [he,ENNReal.ofReal,
          unitInterval.toNNReal,Real.toNNReal_of_nonneg p.2.1]; rfl
      · simp [he]
    _=_:=by rw [Finset.prod_ite_mem_eq]; simp
lemma d39 {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x) (v w : Fin n) :
    (Tuple.sort x).symm v < (Tuple.sort x).symm w ↔ x v < x w:=by
  have hmono : StrictMono (x ∘ Tuple.sort x) :=
    (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using
    (hmono.lt_iff_lt (a:=(Tuple.sort x).symm v) (b:=(Tuple.sort x).symm w)).symm
lemma b37 (n : ℕ) :
    ∀ᵐ x ∂f11 n,∀ m,Function.Injective (x m):=by
  have:=b76
  have : NullSingletonClass f6:=⟨b87⟩
  refine ae_all_iff.mpr fun m=>?_
  exact (measurePreserving_eval (fun _ : Fin n=>Measure.pi fun _ : Fin n=>f6) m).quasiMeasurePreserving.ae (d91 f6)
lemma c12 {n : ℕ} (p : unitInterval) :
    Real.sqrt ((p : ℝ)*(n : ℝ)^3)=n*Real.sqrt ((p : ℝ)*n):=by
  rw [show (p : ℝ)*(n : ℝ)^3=(n : ℝ)^2*((p : ℝ)*n) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
def d93 {n : ℕ} (s t : Finset (Fin n)) : Set (Profile n × Admissibility n) :=
  {ω | ∀ m ∈ s,∀ w ∈ t,¬ ω.2 (m,w)}
lemma c73 {n : ℕ} (M : PartialMatching n) :
    (Finset.univ \ M.pairs.image Prod.fst).card=n - M.pairs.card ∧
      (Finset.univ \ M.pairs.image Prod.snd).card=n - M.pairs.card:=by
  constructor
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_image_of_injOn M.left_inj]
    simp
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_image_of_injOn M.right_inj]
    simp
lemma b74 {n : ℕ} {P : Profile n} {A : Admissibility n} {M : PartialMatching n}
    (hM : IsPartialStable P A M) :
    (P,A) ∈ d93 (Finset.univ \ M.pairs.image Prod.fst)
      (Finset.univ \ M.pairs.image Prod.snd):=by
  intro m hm w hw hA
  refine hM.2 m w ⟨hA,fun v hv=>?_,fun u hu=>?_⟩
  · exact False.elim ((Finset.mem_sdiff.mp hm).2 (Finset.mem_image_of_mem _ hv))
  · exact False.elim ((Finset.mem_sdiff.mp hw).2 (Finset.mem_image_of_mem _ hu))
lemma c31 {n : ℕ} (p : unitInterval) (s t : Finset (Fin n)) :
    marketLaw n p (d93 s t) =
      ENNReal.ofReal (1 - (p : ℝ)) ^ (s.card*t.card):=by
  classical
  let R:=s ×ˢ t
  let F : Fin n × Fin n → Set Bool:=fun e=>if e ∈ R then {false} else Set.univ
  have hE : d93 s t=(Set.univ : Set (Profile n)) ×ˢ Set.univ.pi F:=by
    ext ⟨P,A⟩
    simp only [d93,Set.mem_setOf_eq,Set.mem_prod,Set.mem_univ,true_and,
      Set.mem_pi,forall_const]
    constructor
    · intro h e
      by_cases he : e ∈ R
      · have hm:=Finset.mem_product.mp he
        simp [F,he,Bool.eq_false_iff.mpr (h e.1 hm.1 e.2 hm.2)]
      · simp [F,he]
    · intro h m hm w hw
      have he : (m,w) ∈ R:=Finset.mem_product.mpr ⟨hm,hw⟩
      simpa [F,he] using h (m,w)
  rw [hE,marketLaw,Measure.prod_prod,measure_univ,one_mul]
  change (Measure.pi fun _ : Fin n × Fin n =>
    ProbabilityTheory.bernoulliMeasure true false p) (Set.univ.pi F)=_
  rw [Measure.pi_pi,← Finset.card_product]
  calc
    _=∏ e : Fin n × Fin n,if e ∈ R then ENNReal.ofReal (1 - (p : ℝ)) else 1:=by
      apply Finset.prod_congr rfl
      intro e _
      by_cases he : e ∈ R
      · simp [F,he,unitInterval.toNNReal,ENNReal.ofReal,
          Real.toNNReal_of_nonneg (sub_nonneg.mpr p.2.2)]
        rfl
      · simp [F,he]
    _=_:=by rw [Finset.prod_ite_mem_eq]; simp [R]
def e15 {n : ℕ} (b : ℝ) : Set (Profile n × Admissibility n) :=
  {ω | ∃ M : PartialMatching n,IsPartialStable ω.1 ω.2 M ∧ b < ((n - M.pairs.card : ℕ) : ℝ)}
lemma b63 {n : ℕ} (b : ℝ) :
    e15 (n:=n) b ⊆ ⋃ (st : Finset (Fin n) × Finset (Fin n)),
      if b < (st.1.card : ℝ) ∧ b < (st.2.card : ℝ) then d93 st.1 st.2 else ∅:=by
  intro ω hω
  obtain ⟨M,hM,hb⟩:=hω
  let s:=Finset.univ \ M.pairs.image Prod.fst
  let t:=Finset.univ \ M.pairs.image Prod.snd
  apply Set.mem_iUnion.mpr
  refine ⟨(s,t),?_⟩
  have h:=c73 M
  have hs : b < (s.card : ℝ):=by simpa only [s,h.1] using hb
  have ht : b < (t.card : ℝ):=by simpa only [t,h.2] using hb
  change ω ∈ (if b < (s.card : ℝ) ∧ b < (t.card : ℝ) then d93 s t else ∅)
  rw [if_pos (And.intro hs ht)]
  exact b74 hM
lemma c53 {n : ℕ} (p : unitInterval) (s t : Finset (Fin n))
    {b : ℝ} (hb : 0 ≤ b) (hs : b ≤ s.card) (ht : b ≤ t.card) :
    marketLaw n p (d93 s t) ≤ ENNReal.ofReal (Real.exp (-(p : ℝ)*b^2)):=by
  rw [c31,← ENNReal.ofReal_pow (sub_nonneg.mpr p.2.2)]
  apply ENNReal.ofReal_le_ofReal
  calc
    (1 - (p : ℝ))^(s.card*t.card) ≤ (Real.exp (-(p : ℝ)))^(s.card*t.card) :=
      pow_le_pow_left₀ (sub_nonneg.mpr p.2.2) (by linarith [Real.add_one_le_exp (-(p : ℝ))]) _
    _=Real.exp (-(p : ℝ)*((s.card : ℝ)*(t.card : ℝ))):=by
      rw [← Real.exp_nat_mul,Nat.cast_mul]
      congr 1
      ring
    _ ≤ _:=Real.exp_le_exp.mpr (by
      have h:=mul_le_mul hs ht hb (by positivity : (0 : ℝ) ≤ s.card)
      rw [pow_two]
      exact mul_le_mul_of_nonpos_left h (neg_nonpos.mpr p.2.1))
lemma b89 {n : ℕ} (p : unitInterval) {b : ℝ} (hb : 0 ≤ b) :
    marketLaw n p (e15 b) ≤
      ENNReal.ofReal (Real.exp ((n : ℝ)*Real.log 4 - (p : ℝ)*b^2)):=by
  classical
  let E (st : Finset (Fin n) × Finset (Fin n)) :=
    if b < (st.1.card : ℝ) ∧ b < (st.2.card : ℝ) then d93 st.1 st.2 else ∅
  have hcard : Fintype.card (Finset (Fin n) × Finset (Fin n))=4^n:=by
    simp only [Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,← mul_pow]
    norm_num
  calc
    _ ≤ marketLaw n p (⋃ st,E st):=measure_mono (b63 b)
    _ ≤ ∑ st,marketLaw n p (E st):=measure_iUnion_fintype_le _ _
    _ ≤ ∑ _st : Finset (Fin n) × Finset (Fin n),
        ENNReal.ofReal (Real.exp (-(p : ℝ)*b^2)):=by
      apply Finset.sum_le_sum
      intro st _
      dsimp [E]
      split
      · rename_i h
        exact c53 p _ _ hb h.1.le h.2.le
      · simp
    _=_:=by
      rw [Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul,← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _),Nat.cast_pow,Nat.cast_ofNat,Real.exp_sub,
        Real.exp_nat_mul,Real.exp_log (by norm_num : (0 : ℝ) < 4),neg_mul,Real.exp_neg,div_eq_mul_inv]
lemma c76 {n : ℕ} (p : unitInterval) (hc : 0 < (p : ℝ)*n) :
    (p : ℝ)*((n : ℝ)*((p : ℝ)*n) ^ (-(1/4 : ℝ)))^2 =
      (n : ℝ)*Real.sqrt ((p : ℝ)*n):=by
  let c : ℝ:=(p : ℝ)*n
  have hc' : 0 < c:=hc
  have hpow : (c ^ (-(1/4 : ℝ)))^2=c ^ (-(1/2 : ℝ)):=by
    rw [← Real.rpow_mul_natCast hc'.le]
    norm_num
  have hs : c*c ^ (-(1/2 : ℝ))=Real.sqrt c:=by
    rw [show c*c ^ (-(1/2 : ℝ))=c ^ (1 : ℝ)*c ^ (-(1/2 : ℝ)) by rw [Real.rpow_one],← Real.rpow_add hc',Real.sqrt_eq_rpow]
    norm_num
  calc
    _=(n : ℝ)*(c*c ^ (-(1/2 : ℝ))):=by
      change (p : ℝ)*((n : ℝ)*c ^ (-(1/4 : ℝ)))^2=_
      rw [mul_pow,hpow]
      dsimp [c]
      ring
    _=_:=by rw [hs]
lemma d48 {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    (p : ∀ i,unitInterval)
    (hc : Tendsto (fun i=>(p i : ℝ)*(ns i : ℝ)) atTop atTop) :
    Tendsto (fun i=>marketLaw (ns i) (p i) (e15
      ((ns i : ℝ)*((p i : ℝ)*(ns i : ℝ)) ^ (-(1/4 : ℝ))))) atTop (𝓝 0):=by
  let c (i : ℕ) : ℝ:=(p i : ℝ)*(ns i : ℝ)
  have hs : Tendsto (fun i=>Real.sqrt (c i)) atTop atTop:=by
    simpa only [Real.sqrt_eq_rpow,c,Function.comp_def] using (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp hc
  have ht : Tendsto (fun i=>(ns i : ℝ)*(Real.sqrt (c i) - Real.log 4)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hns).atTop_mul_atTop₀
      (tendsto_atTop_add_const_right _ _ hs)
  have he : Tendsto (fun i=>ENNReal.ofReal (Real.exp (-((ns i : ℝ) *
      (Real.sqrt (c i) - Real.log 4))))) atTop (𝓝 0):=by
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he (.of_forall fun _=>bot_le) ?_
  filter_upwards [hc.eventually_ge_atTop 1] with i hi
  have hcpos : 0 < c i:=lt_of_lt_of_le (by norm_num) hi
  refine (b89 (p i) (by positivity)).trans_eq ?_
  rw [c76 (p i) hcpos]
  congr 2
  ring
lemma a71 {ns : ℕ → ℕ} (p : ∀ i,unitInterval)
    (hc : Tendsto (fun i=>(p i : ℝ)*(ns i : ℝ)) atTop atTop) :
    ∀ᶠ i in atTop,∀ M : PartialMatching (ns i),
      ((ns i - M.pairs.card : ℕ) : ℝ) ≤
        (ns i : ℝ)*((p i : ℝ)*(ns i : ℝ)) ^ (-(1/4 : ℝ)) →
      ns i ≤ 2*M.pairs.card:=by
  have ht:=(tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/4)).comp hc
  filter_upwards [(tendsto_order.mp ht).2 (1/2) (by norm_num)] with i hi M hm
  have hc' : M.pairs.card ≤ ns i:=by
    simpa [Finset.card_image_of_injOn M.left_inj] using Finset.card_le_univ (M.pairs.image Prod.fst)
  change ((p i : ℝ)*(ns i : ℝ)) ^ (-(1/4 : ℝ)) < 1 / 2 at hi
  have hmul:=mul_le_mul_of_nonneg_left hi.le (show (0 : ℝ) ≤ ns i by positivity)
  rw [Nat.cast_sub hc'] at hm
  exact_mod_cast (show (ns i : ℝ) ≤ 2*(M.pairs.card : ℝ) by linarith only [hm,hmul])
noncomputable def e10 {Ω : Type*} (E : Set Ω) (ω : Ω) : ℝ :=
  E.indicator (fun _=>1) ω
lemma c43 {Ω : Type*} (E : Set Ω) (ω : Ω) :
    e10 E ω ∈ Set.Icc (0 : ℝ) 1:=by
  classical
  by_cases h : ω ∈ E <;> simp [e10,h]
lemma e40 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {E : Set Ω} (hE : MeasurableSet E) (l : ℝ) :
    ProbabilityTheory.mgf (e10 E) μ l=1+μ.real E*(Real.exp l - 1):=by
  classical
  have heq : (fun ω=>Real.exp (l*e10 E ω)) =
      (fun ω=>(1 : ℝ)+E.indicator (fun _=>Real.exp l - 1) ω):=by
    funext ω
    by_cases h : ω ∈ E <;> simp [e10,h]
  rw [ProbabilityTheory.mgf,heq,integral_add (integrable_const _)
    ((integrable_const _).indicator hE),integral_const,
    integral_indicator hE,setIntegral_const]
  simp [measureReal_def,smul_eq_mul]
lemma b88 (l : ℝ) (hl : |l| ≤ 1) :
    Real.exp l - 1 ≤ l+l^2:=by
  have h:=(abs_le.mp (Real.abs_exp_sub_one_sub_id_le hl)).2
  linarith
lemma a54 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {E : Set Ω} (hE : MeasurableSet E) (l : ℝ) (hl : |l| ≤ 1) :
    ProbabilityTheory.mgf (e10 E) μ l ≤
      Real.exp (μ.real E*(l+l^2)):=by
  rw [e40 μ hE]
  calc
    _ ≤ 1+μ.real E*(l+l^2) :=
      add_le_add_right (mul_le_mul_of_nonneg_left (b88 l hl) measureReal_nonneg) _
    _ ≤ _:=by linarith [Real.add_one_le_exp (μ.real E*(l+l^2))]
lemma c97 {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (I : Finset ι) (E : ι → Set Ω) (hE : ∀ i,MeasurableSet (E i))
    (hind : ProbabilityTheory.iIndepFun (fun i ω=>e10 (E i) ω) μ)
    (l : ℝ) (hl : |l| ≤ 1) :
    ProbabilityTheory.mgf (fun ω=>∑ i ∈ I,e10 (E i) ω) μ l ≤
      Real.exp ((∑ i ∈ I,μ.real (E i))*(l+l^2)):=by
  have:=hind.isProbabilityMeasure
  have hf (i : ι) : Measurable (e10 (E i)) :=
    measurable_const.indicator (hE i)
  have heq : (fun ω=>∑ i ∈ I,e10 (E i) ω)=∑ i ∈ I,e10 (E i):=by
    ext ω
    simp only [Finset.sum_apply]
  rw [heq,hind.mgf_sum hf,Finset.sum_mul,Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _=>ProbabilityTheory.mgf_nonneg)
    (fun i _=>a54 μ (hE i) l hl)
lemma a89 {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (I : Finset ι) (E : ι → Set Ω)
    (hE : ∀ i,MeasurableSet (E i)) (l : ℝ) :
    Integrable (fun ω=>Real.exp (l*(∑ i ∈ I,e10 (E i) ω))) μ:=by
  refine (integrable_const (Real.exp (|l| * I.card))).mono' ?_ ?_
  · exact ((Finset.measurable_sum I (fun i _=>measurable_const.indicator (hE i))).const_mul l).exp.aestronglyMeasurable
  · refine ae_of_all _ fun ω=>?_
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_exp.mpr
    have hS : 0 ≤ ∑ i ∈ I,e10 (E i) ω :=
      Finset.sum_nonneg fun i _=>(c43 (E i) ω).1
    calc
      _ ≤ |l| * (∑ i ∈ I,e10 (E i) ω) :=
        mul_le_mul_of_nonneg_right (le_abs_self l) hS
      _ ≤ _:=mul_le_mul_of_nonneg_left
        (by simpa using Finset.sum_le_sum (s:=I) (fun i _=>(c43 (E i) ω).2))
        (abs_nonneg _)
lemma c77 {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (I : Finset ι) (E : ι → Set Ω) (hE : ∀ i,MeasurableSet (E i))
    (hind : ProbabilityTheory.iIndepFun (fun i ω=>e10 (E i) ω) μ)
    (v l : ℝ) (hl : 0 ≤ l) (hl' : l ≤ 1) :
    let a:=∑ i ∈ I,μ.real (E i)
    let S (ω : Ω):=∑ i ∈ I,e10 (E i) ω
    μ.real {ω | a+v ≤ S ω} ≤ Real.exp (-l*v+a*l^2) ∧
      μ.real {ω | S ω ≤ a-v} ≤ Real.exp (-l*v+a*l^2):=by
  dsimp only
  have:=hind.isProbabilityMeasure
  let a:=∑ i ∈ I,μ.real (E i)
  let S (ω : Ω):=∑ i ∈ I,e10 (E i) ω
  have hb₁:=c97 μ I E hE hind l (by rw [abs_of_nonneg hl]; exact hl')
  have hb₂:=c97 μ I E hE hind (-l) (by rw [abs_neg,abs_of_nonneg hl]; exact hl')
  change μ.real {ω | a+v ≤ S ω} ≤ _ ∧ μ.real {ω | S ω ≤ a-v} ≤ _
  constructor
  · calc
      _ ≤ Real.exp (-l*(a+v))*ProbabilityTheory.mgf S μ l :=
        ProbabilityTheory.measure_ge_le_exp_mul_mgf _ hl (a89 μ I E hE l)
      _ ≤ Real.exp (-l*(a+v))*Real.exp (a*(l+l^2)) :=
        mul_le_mul_of_nonneg_left hb₁ (Real.exp_nonneg _)
      _=_:=by rw [← Real.exp_add]; congr 1; ring
  · calc
      _ ≤ Real.exp (-(-l)*(a-v))*ProbabilityTheory.mgf S μ (-l) :=
        ProbabilityTheory.measure_le_le_exp_mul_mgf _ (neg_nonpos.mpr hl)
          (a89 μ I E hE (-l))
      _ ≤ Real.exp (-(-l)*(a-v))*Real.exp (a*((-l)+(-l)^2)) :=
        mul_le_mul_of_nonneg_left hb₂ (Real.exp_nonneg _)
      _=_:=by rw [← Real.exp_add]; congr 1; ring
lemma d38 {a v : ℝ} (ha : 0 ≤ a) (hv : 0 < v) :
    let l:=v / (2*(a+v))
    0 ≤ l ∧ l ≤ 1 ∧ -l*v+a*l^2 ≤ -v^2/(4*(a+v)):=by
  let l:=v / (2*(a+v))
  have hd : 0 < 2*(a+v):=by positivity
  have hl : 0 ≤ l:=(div_pos hv hd).le
  have hl' : l ≤ 1:=(div_le_iff₀ hd).mpr (by linarith)
  have ha' : a*l ≤ v/2:=by
    dsimp [l]
    rw [← mul_div_assoc,div_le_iff₀ hd]
    nlinarith only [sq_nonneg v]
  refine ⟨hl,hl',?_⟩
  calc
    -l*v+a*l^2=l*(a*l-v):=by ring
    _ ≤ l*(-(v/2)):=mul_le_mul_of_nonneg_left (by linarith only [ha']) hl
    _=_:=by dsimp [l]; field_simp; ring
lemma d95 {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (I : Finset ι) (E : ι → Set Ω) (hE : ∀ i,MeasurableSet (E i))
    (hind : ProbabilityTheory.iIndepFun (fun i ω=>e10 (E i) ω) μ)
    {v : ℝ} (hv : 0 < v) :
    let a:=∑ i ∈ I,μ.real (E i)
    μ {ω | v ≤ |(∑ i ∈ I,e10 (E i) ω)-a|} ≤
      ENNReal.ofReal (2*Real.exp (-v^2/(4*(a+v)))):=by
  let a:=∑ i ∈ I,μ.real (E i)
  let S (ω : Ω):=∑ i ∈ I,e10 (E i) ω
  let l:=v / (2*(a+v))
  have:=hind.isProbabilityMeasure
  have ha : 0 ≤ a:=Finset.sum_nonneg fun _ _=>measureReal_nonneg
  obtain ⟨hl,hl',hlam⟩:=d38 ha hv
  obtain ⟨hu,hd⟩:=c77 μ I E hE hind v l hl hl'
  have he : {ω | v ≤ |S ω-a|}={ω | a+v ≤ S ω} ∪ {ω | S ω ≤ a-v}:=by
    ext ω
    change v ≤ |S ω-a| ↔ a+v ≤ S ω ∨ S ω ≤ a-v
    rw [le_abs]
    constructor <;> intro h <;> rcases h with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  change μ {ω | v ≤ |S ω-a|} ≤ _
  rw [he,← ofReal_measureReal (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  exact (measureReal_union_le _ _).trans
    (by linarith only [hu,hd,Real.exp_le_exp.mpr hlam])
lemma e0 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t ≤ 1+(Real.exp 1 - 1)*t:=by
  have h:=convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr ht1) ht0 (show (1-t)+t=1 by ring)
  simpa [smul_eq_mul,show 1-t+t*Real.exp 1=1+(Real.exp 1-1)*t by ring] using h
lemma b96 {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ι → ℝ)
    {s t : Finset ι} (h : s.card=t.card) :
    (∑ σ : Equiv.Perm ι,∏ i ∈ s,y (σ i))=∑ σ : Equiv.Perm ι,∏ i ∈ t,y (σ i):=by
  classical
  obtain ⟨τ,hτ⟩:=Equiv.Perm.exists_map_finset_eq s t h
  rw [← hτ]
  simp only [Finset.prod_map,Equiv.toEmbedding_apply]
  exact (Equiv.sum_comp (Equiv.mulRight τ) (fun σ : Equiv.Perm ι=>∏ i ∈ s,y (σ i))).symm
lemma b69 {m : ℕ} (hm : 0 < m) (y : Fin m → ℝ) (hy : ∀ i,0 ≤ y i)
    (s : Finset (Fin m)) :
    (∑ σ : Equiv.Perm (Fin m),∏ i ∈ s,y (σ i)) ≤
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ)*((∑ i,y i)/m)^s.card:=by
  classical
  let P:=(Finset.univ : Finset (Fin m)).powersetCard s.card
  let A:=((∑ i,y i)/m)^s.card
  let C : ℝ:=m.choose s.card
  have hC : 0 < C:=by
    dsimp [C]
    exact_mod_cast Nat.choose_pos (card_finset_fin_le s)
  apply (mul_le_mul_iff_right₀ hC).mp
  have hP : (P.card : ℝ)=C:=by simp [P,C]
  calc
    _=∑ t ∈ P,∑ σ : Equiv.Perm (Fin m),∏ i ∈ t,y (σ i):=by
      rw [Finset.sum_congr rfl (fun t ht=>(b96 y ((Finset.mem_powersetCard.mp ht).2))),
        Finset.sum_const,nsmul_eq_mul,hP,mul_comm]
    _=∑ σ : Equiv.Perm (Fin m),f8 s.card (y ∘ σ):=Finset.sum_comm
    _ ≤ ∑ _σ : Equiv.Perm (Fin m),C*A:=by
      apply Finset.sum_le_sum
      intro σ _
      have h:=f29 hm s.card (y ∘ σ) (fun i=>hy (σ i))
      have he : ∑ i,(y ∘ σ) i=∑ i,y i:=Equiv.sum_comp σ y
      rwa [he] at h
    _=_:=by simp [A,Finset.sum_const,nsmul_eq_mul,mul_assoc,mul_left_comm,mul_comm]
lemma b7 {m : ℕ} (hm : 0 < m) (a y : Fin m → ℝ)
    (ha : ∀ i,0 ≤ a i) (hy : ∀ i,0 ≤ y i) :
    (∑ σ : Equiv.Perm (Fin m),∏ i : Fin m,(1+a i*y (σ i))) ≤
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ)*∏ i : Fin m,(1+a i*((∑ j,y j)/m)):=by
  classical
  let A:=(∑ j,y j)/(m : ℝ)
  let C : ℝ:=Fintype.card (Equiv.Perm (Fin m))
  let P:=(Finset.univ : Finset (Fin m)).powerset
  calc
    _=∑ s ∈ P,(∏ i ∈ s,a i)*(∑ σ : Equiv.Perm (Fin m),∏ i ∈ s,y (σ i)):=by
      simp_rw [Finset.prod_one_add,Finset.prod_mul_distrib]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun s _=>(Finset.mul_sum _ _ _).symm)
    _ ≤ ∑ s ∈ P,(∏ i ∈ s,a i)*(C*A^s.card):=by
      exact Finset.sum_le_sum fun s _=>mul_le_mul_of_nonneg_left
        (b69 hm y hy s) (Finset.prod_nonneg fun i _=>ha i)
    _=C*∏ i : Fin m,(1+a i*A):=by
      rw [Finset.prod_one_add,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.prod_mul_distrib,Finset.prod_const]
      ring
lemma e3 {p : ℝ} {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    Real.exp (p*v) ≤ 1+(Real.exp p - 1)*v:=by
  have h:=convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ p)
    (sub_nonneg.mpr hv.2) hv.1 (show (1-v)+v=1 by ring)
  simpa [smul_eq_mul,mul_comm v p,
    show 1-v+v*Real.exp p=1+(Real.exp p-1)*v by ring] using h
lemma c19 {m : ℕ} (hm : 0 < m) (p : unitInterval) (x y : Fin m → ℝ)
    (hx : ∀ i,x i ∈ Set.Icc (0 : ℝ) 1) (hy : ∀ i,y i ∈ Set.Icc (0 : ℝ) 1) :
    (∑ σ : Equiv.Perm (Fin m),Real.exp ((p : ℝ)*∑ i : Fin m,x i*y (σ i))) ≤
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
      Real.exp ((Real.exp 1-1)*(p : ℝ)*(∑ i,x i)*(∑ i,y i) / m):=by
  let a (i : Fin m):=(Real.exp (p : ℝ)-1)*x i
  let A:=(∑ i,y i)/(m : ℝ)
  let C : ℝ:=Fintype.card (Equiv.Perm (Fin m))
  have he : 0 ≤ Real.exp (p : ℝ)-1:=by
    rw [sub_nonneg,← Real.exp_zero]
    exact Real.exp_le_exp.mpr p.2.1
  have ha (i : Fin m) : 0 ≤ a i:=mul_nonneg he (hx i).1
  have hA : 0 ≤ A:=div_nonneg (Finset.sum_nonneg fun i _=>(hy i).1) (by positivity)
  have hp : Real.exp (p : ℝ)-1 ≤ (Real.exp 1-1)*(p : ℝ):=by
    linarith only [e0 p.2.1 p.2.2]
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin m),∏ i : Fin m,(1+a i*y (σ i)):=by
      apply Finset.sum_le_sum
      intro σ _
      rw [Finset.mul_sum,Real.exp_sum]
      apply Finset.prod_le_prod (fun _ _=>Real.exp_nonneg _)
      intro i _
      have hxy : x i*y (σ i) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg (hx i).1 (hy (σ i)).1,
          (mul_le_of_le_one_right (hx i).1 (hy (σ i)).2).trans (hx i).2⟩
      simpa only [a,mul_assoc] using e3 (p:=(p : ℝ)) hxy
    _ ≤ C*∏ i : Fin m,(1+a i*A) :=
      b7 hm a y ha (fun i=>(hy i).1)
    _ ≤ C*Real.exp (∑ i : Fin m,a i*A):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.exp_sum]
      exact Finset.prod_le_prod (fun i _=>add_nonneg zero_le_one (mul_nonneg (ha i) hA))
        (fun i _=>by linarith only [Real.add_one_le_exp (a i*A)])
    _ ≤ _:=by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      calc
        _=(Real.exp (p : ℝ)-1)*((∑ i,x i)*A):=by
          simp only [a,← Finset.sum_mul,← Finset.mul_sum]
          ring
        _ ≤ ((Real.exp 1-1)*(p : ℝ))*((∑ i,x i)*A) :=
          mul_le_mul_of_nonneg_right hp (mul_nonneg (Finset.sum_nonneg fun i _=>(hx i).1) hA)
        _=_:=by dsimp [A]; ring
lemma c7 (m : ℕ) :
    ∀ᵐ y ∂Measure.pi (fun _ : Fin m=>f6),
      ∀ i,y i ∈ Set.Icc (0 : ℝ) 1:=by
  have:=b76
  refine ae_all_iff.mpr fun i=>?_
  exact (measurePreserving_eval (fun _ : Fin m=>f6) i).quasiMeasurePreserving.ae
    (ae_restrict_mem measurableSet_Icc)
lemma b62 (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    MeasurePreserving (fun y : Fin m → ℝ=>y ∘ σ)
      (Measure.pi fun _ : Fin m=>f6) (Measure.pi fun _ : Fin m=>f6):=by
  have:=b76
  have h:=measurePreserving_piCongrLeft (fun _ : Fin m=>f6) σ.symm
  convert h using 1
  funext y i
  simpa [Function.comp_def] using (MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _=>ℝ) σ.symm y (σ i)).symm
lemma a25 (m : ℕ) (σ : Equiv.Perm (Fin m))
    (f : (Fin m → ℝ) → ENNReal) (hf : Measurable f) :
    (∫⁻ y,f (y ∘ σ) ∂Measure.pi (fun _ : Fin m=>f6)) =
      ∫⁻ y,f y ∂Measure.pi (fun _ : Fin m=>f6) :=
  (b62 m σ).lintegral_comp hf
lemma f14 {m : ℕ} (hm : 0 < m) (p : unitInterval) (x : Fin m → ℝ)
    (hx : ∀ i,x i ∈ Set.Icc (0 : ℝ) 1)
    (W : (Fin m → ℝ) → ENNReal) (hW : Measurable W)
    (hperm : ∀ (σ : Equiv.Perm (Fin m)) y,W (y ∘ σ)=W y) :
    let μ:=Measure.pi (fun _ : Fin m=>f6)
    (∫⁻ y,W y*ENNReal.ofReal (Real.exp ((p : ℝ)*∑ i,x i*y i)) ∂μ) ≤
      ∫⁻ y,W y*ENNReal.ofReal
        (Real.exp ((Real.exp 1-1)*(p : ℝ)*(∑ i,x i)*(∑ i,y i)/m)) ∂μ:=by
  let μ:=Measure.pi (fun _ : Fin m=>f6)
  let C : ENNReal:=Fintype.card (Equiv.Perm (Fin m))
  let f (σ : Equiv.Perm (Fin m)) (y : Fin m → ℝ) : ENNReal :=
    W y*ENNReal.ofReal (Real.exp ((p : ℝ)*∑ i,x i*y (σ i)))
  let g (y : Fin m → ℝ) : ENNReal:=W y*ENNReal.ofReal
    (Real.exp ((Real.exp 1-1)*(p : ℝ)*(∑ i,x i)*(∑ i,y i)/m))
  have hf (σ : Equiv.Perm (Fin m)) : Measurable (f σ):=by
    have hcoord (i : Fin m) : Measurable (fun y : Fin m → ℝ=>x i*y (σ i)) :=
      measurable_const.mul (measurable_pi_apply (σ i))
    apply hW.mul
    exact ENNReal.continuous_ofReal.measurable.comp (((Finset.measurable_sum _
      (fun i _=>hcoord i)).const_mul (p : ℝ)).exp)
  have hg : Measurable g:=by
    apply hW.mul
    exact ENNReal.continuous_ofReal.measurable.comp ((((Finset.measurable_sum _
      (fun i _=>measurable_pi_apply i)).const_mul _).div_const _).exp)
  have he (σ : Equiv.Perm (Fin m)) : (∫⁻ y,f σ y ∂μ)=∫⁻ y,f 1 y ∂μ:=by
    convert a25 m σ (f 1) (hf 1) using 1
    congr 1 with y
    simp [f,hperm]
  change (∫⁻ y,f 1 y ∂μ) ≤ ∫⁻ y,g y ∂μ
  have hC : C ≠ 0:=by dsimp [C]; positivity
  have hCt : C ≠ ⊤:=ENNReal.natCast_ne_top _
  apply (ENNReal.mul_le_mul_iff_right hC hCt).mp
  calc
    _=∫⁻ y,∑ σ : Equiv.Perm (Fin m),f σ y ∂μ:=by
      rw [lintegral_finsetSum _ (fun σ _=>hf σ)]
      simp_rw [he]
      simp [C,nsmul_eq_mul]
    _ ≤ ∫⁻ y,C*g y ∂μ:=by
      apply lintegral_mono_ae
      filter_upwards [c7 m] with y hy
      calc
        _=W y*ENNReal.ofReal (∑ σ : Equiv.Perm (Fin m),
            Real.exp ((p : ℝ)*∑ i,x i*y (σ i))):=by
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>Real.exp_nonneg _),Finset.mul_sum]
        _ ≤ W y*ENNReal.ofReal ((Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
            Real.exp ((Real.exp 1-1)*(p : ℝ)*(∑ i,x i)*(∑ i,y i)/m)) :=
          mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (c19 hm p x y hx hy))
        _=_:=by
          rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
          dsimp [C,g]
          ac_rfl
    _=_:=lintegral_const_mul _ hg
noncomputable def e9 {p : ℝ} (m n : ℕ) (z : ℝ) : ENNReal :=
  ENNReal.ofReal (Real.log (p*(n : ℝ)^2 / z) *
    (Real.exp ((Real.exp 1-1)/(m : ℝ)*z)*e38 m z))
lemma c41 {n : ℕ} (hn : 0 < n) {p z : ℝ}
    (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hz : 0 < z) :
    Real.log (p*(n : ℝ)^2/z) ≤ 2*Real.log n +
      (Set.Ioc (0 : ℝ) 1).indicator (fun z=>-Real.log z) z:=by
  have hn' : (0 : ℝ) < n:=by exact_mod_cast hn
  have hlogp:=Real.log_nonpos hp.1.le hp.2
  rw [Real.log_div (mul_ne_zero hp.1.ne' (pow_ne_zero _ hn'.ne')) hz.ne',
    Real.log_mul hp.1.ne' (pow_ne_zero _ hn'.ne'),Real.log_pow,Nat.cast_ofNat]
  by_cases h : z ≤ 1
  · rw [Set.indicator_of_mem (show z ∈ Set.Ioc (0 : ℝ) 1 from ⟨hz,h⟩)]
    linarith
  · rw [Set.indicator_of_notMem (show z ∉ Set.Ioc (0 : ℝ) 1 from fun h'=>h h'.2)]
    linarith [Real.log_nonneg (le_of_not_ge h)]
lemma a67 {m : ℕ} (hm : 2 ≤ m)
    {b z : ℝ} (hb : b/(m : ℝ) ≤ 1) (hz : z ∈ Set.Ioc (0 : ℝ) 1) :
    -Real.log z*(Real.exp (b / (m : ℝ)*z)*e38 m z)
      ≤ ((m-1).factorial : ℝ)⁻¹:=by
  have hlog : -Real.log z ≤ z⁻¹:=by
    linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hz.1),Real.log_inv z]
  have hp : z^(m-1) ≤ z:=by
    simpa using (pow_le_pow_of_le_one hz.1.le hz.2 (show 1 ≤ m-1 by omega))
  have hexp : Real.exp (b/(m : ℝ)*z+-z) ≤ 1:=by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hh:=mul_le_mul_of_nonneg_right hb hz.1.le
    linarith
  have he : -Real.log z*(Real.exp (b/(m : ℝ)*z)*e38 m z) =
      (-Real.log z*(z^(m-1)*Real.exp (b/(m : ℝ)*z+-z))) / ((m-1).factorial : ℝ):=by
    rw [e38,Real.exp_add]
    ring
  rw [he,← one_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ z⁻¹*(z^(m-1)*Real.exp (b/(m : ℝ)*z+-z)) :=
      mul_le_mul_of_nonneg_right hlog (mul_nonneg (pow_nonneg hz.1.le _) (Real.exp_nonneg _))
    _ ≤ z⁻¹*(z*1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hp hexp (Real.exp_nonneg _) hz.1.le) (inv_nonneg.mpr hz.1.le)
    _=1:=by rw [mul_one,inv_mul_cancel₀ hz.1.ne']
lemma a82 {m : ℕ} (hm : 2 ≤ m)
    {b : ℝ} (hb : b/(m : ℝ) ≤ 1) :
    (∫⁻ z : ℝ in Set.Ioc 0 1,ENNReal.ofReal
      (-Real.log z*(Real.exp (b/(m : ℝ)*z)*e38 m z))) ≤
      ENNReal.ofReal ((2 : ℝ)⁻¹^(m-2)):=by
  have hfac : (2 : ℝ)^(m-2) ≤ (m-1).factorial:=by
    exact_mod_cast (show 2^(m-2) ≤ (m-1).factorial by
      have h:=@Nat.factorial_mul_pow_le_factorial 1 (m-2)
      simpa [show 1+(m-2)=m-1 by omega] using h)
  calc
    _ ≤ ∫⁻ _ : ℝ in Set.Ioc 0 1,ENNReal.ofReal (((m-1).factorial : ℝ)⁻¹):=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      exact ENNReal.ofReal_le_ofReal (a67 hm hb hz)
    _=ENNReal.ofReal (((m-1).factorial : ℝ)⁻¹):=by
      rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Ioc]
      norm_num
    _ ≤ _:=by
      apply ENNReal.ofReal_le_ofReal
      rw [inv_pow]
      exact inv_anti₀ (by positivity) hfac
lemma a98 {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n)
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) (E : Set ℝ) :
    let b:=Real.exp 1-1
    (∫⁻ z in E ∩ Set.Ioc 0 (p*(n : ℝ)^2),e9 (p:=p) m n z) ≤
      ENNReal.ofReal (2*Real.log n) *
        (∫⁻ z in Set.Ioi 0 ∩ E,ENNReal.ofReal (Real.exp (b/(m : ℝ)*z)*e38 m z)) +
        ENNReal.ofReal ((2 : ℝ)⁻¹^(m-2)):=by
  let b:=Real.exp 1-1
  let F (z : ℝ):=Real.exp (b/(m : ℝ)*z)*e38 m z
  let K (z : ℝ):=ENNReal.ofReal (F z)
  let H (z : ℝ):=ENNReal.ofReal (-Real.log z*F z)
  let S:=E ∩ Set.Ioc 0 (p*(n : ℝ)^2)
  let R:=Set.Ioi (0 : ℝ) ∩ E
  let J:=Set.Ioc (0 : ℝ) 1
  let A:=ENNReal.ofReal (2*Real.log n)
  have hSR : S ⊆ R:=fun _ hz=>⟨hz.2.1,hz.1⟩
  have hK : Measurable K:=by unfold K F e38; fun_prop
  have hH : Measurable H:=by unfold H F e38; fun_prop
  have hJ : MeasurableSet J:=measurableSet_Ioc
  have hb : b/(m : ℝ) ≤ 1:=by
    have hm' : (2 : ℝ) ≤ m:=by exact_mod_cast hm
    exact (div_le_one (by positivity)).mpr (by dsimp [b]; linarith [Real.exp_one_lt_three])
  have hn' : (1 : ℝ) ≤ n:=by exact_mod_cast hn
  have hA : 0 ≤ 2*Real.log n:=mul_nonneg (by norm_num) (Real.log_nonneg hn')
  calc
    _ ≤ ∫⁻ z in R,e9 (p:=p) m n z:=lintegral_mono_set hSR
    _ ≤ ∫⁻ z in R,A*K z+J.indicator H z:=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (s:=R)
        Set.inter_subset_left (ae_restrict_mem measurableSet_Ioi)] with z hz
      have hz0 : 0 < z:=hz
      have hF : 0 ≤ F z:=by unfold F e38; positivity
      have hh:=c41 hn hp hz0
      change ENNReal.ofReal (Real.log (p*(n : ℝ)^2/z)*F z) ≤ A*K z+J.indicator H z
      by_cases h : z ∈ J
      · rw [Set.indicator_of_mem h] at hh ⊢
        have hl:=Real.log_nonpos h.1.le h.2
        rw [show A*K z=ENNReal.ofReal ((2*Real.log n)*F z) by
          dsimp [A,K]; rw [ENNReal.ofReal_mul hA],show H z=ENNReal.ofReal (-Real.log z*F z) from rfl,← ENNReal.ofReal_add (mul_nonneg hA hF)
            (mul_nonneg (neg_nonneg.mpr hl) hF),← add_mul]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hh hF)
      · rw [Set.indicator_of_notMem h,add_zero]
        have hz' : z ∉ Set.Ioc (0 : ℝ) 1:=h
        rw [Set.indicator_of_notMem hz'] at hh
        rw [show A*K z=ENNReal.ofReal ((2*Real.log n)*F z) by dsimp [A,K]; rw [ENNReal.ofReal_mul hA]]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by simpa only [add_zero] using hh) hF)
    _=A*(∫⁻ z in R,K z)+∫⁻ z in R,J.indicator H z:=by
      have hm : Measurable (fun z=>A*K z):=measurable_const.mul hK
      rw [lintegral_add_left hm,lintegral_const_mul _ hK]
    _ ≤ _:=by
      apply add_le_add_right
      refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
      rw [lintegral_indicator hJ]
      exact a82 hm hb
lemma b85 {m n : ℕ} (hm : 4 ≤ m) (hn : 2 ≤ n)
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    (∫⁻ z in Set.Ioc 0 (p*(n : ℝ)^2),e9 (p:=p) m n z) ≤
      ENNReal.ofReal ((2*Real.exp (2*(Real.exp 1-1))+(Real.log 2)⁻¹)*Real.log n):=by
  let b:=Real.exp 1-1
  have hb : 2*b ≤ (m : ℝ):=by
    have hm' : (4 : ℝ) ≤ m:=by exact_mod_cast hm
    dsimp [b]
    linarith [Real.exp_one_lt_three]
  have hlt : b/(m : ℝ) < 1:=(div_lt_one (by positivity)).mpr (by
    have hm' : (4 : ℝ) ≤ m:=by exact_mod_cast hm
    dsimp [b]
    linarith [Real.exp_one_lt_three])
  have hm' : 1 ≤ m:=by omega
  have hmass :
      (∫⁻ z in Set.Ioi (0 : ℝ),ENNReal.ofReal (Real.exp (b/(m : ℝ)*z)*e38 m z)) ≤
        ENNReal.ofReal (Real.exp (2*b)):=by
    rw [e95 m hm' hlt]
    apply ENNReal.ofReal_le_ofReal
    have h:=b9 m (by omega) hb
    rw [c94 m (by omega)] at h
    exact h
  have hn' : (2 : ℝ) ≤ n:=by exact_mod_cast hn
  have hlog₂ : 0 < Real.log 2:=Real.log_pos (by norm_num)
  have hlog:=Real.log_le_log (by norm_num : (0 : ℝ) < 2) hn'
  have hlogn : 0 ≤ Real.log n:=hlog₂.le.trans hlog
  have hpow : (2 : ℝ)⁻¹ ^ (m-2) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hrem : (2 : ℝ)⁻¹ ^ (m-2) ≤ (Real.log 2)⁻¹*Real.log n :=
    hpow.trans (by
      have h:=mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hlog₂.le)
      rwa [inv_mul_cancel₀ hlog₂.ne'] at h)
  have h:=a98 (m:=m) (n:=n) (by omega) (by omega) hp Set.univ
  simp only [Set.univ_inter,Set.inter_univ] at h
  refine h.trans ?_
  calc
    _ ≤ ENNReal.ofReal (2*Real.log n)*ENNReal.ofReal (Real.exp (2*b)) +
          ENNReal.ofReal ((Real.log 2)⁻¹*Real.log n) :=
      add_le_add (mul_le_mul' le_rfl hmass) (ENNReal.ofReal_le_ofReal hrem)
    _=_:=by
      rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hlogn),← ENNReal.ofReal_add
        (mul_nonneg (mul_nonneg (by norm_num) hlogn) (Real.exp_nonneg _))
        (mul_nonneg (inv_nonneg.mpr hlog₂.le) hlogn)]
      congr 1
      dsimp [b]
      ring
lemma a83 {n m : ℕ} (hm : 4 ≤ m) (hn : 2 ≤ n) (hmn : n ≤ 2*m)
    {p θ κ : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hκ : 0 < κ)
    (hhi : (∫⁻ z : ℝ in Set.Ioi 0 ∩ {z | (1+θ)*(m : ℝ) < z},
      ENNReal.ofReal (Real.exp ((Real.exp 1-1)/(m : ℝ)*z)*e38 m z)) ≤
        ENNReal.ofReal (Real.exp (-κ*m)))
    (hlo : (∫⁻ z : ℝ in Set.Ioi 0 ∩ {z | z < (1-θ)*(m : ℝ)},
      ENNReal.ofReal (Real.exp ((Real.exp 1-1)/(m : ℝ)*z)*e38 m z)) ≤
        ENNReal.ofReal (Real.exp (-κ*m))) :
    (∫⁻ z in {z : ℝ | (1+θ)*(m : ℝ) < z ∨ z < (1-θ)*(m : ℝ)} ∩
        Set.Ioc 0 (p*(n : ℝ)^2),e9 (p:=p) m n z) ≤
      ENNReal.ofReal ((4*Real.log n+4) *
        Real.exp (-(min κ (Real.log 2)) / 2*(n : ℝ))):=by
  let D:={z : ℝ | (1+θ)*(m : ℝ) < z ∨ z < (1-θ)*(m : ℝ)}
  let F (z : ℝ):=ENNReal.ofReal (Real.exp ((Real.exp 1-1)/(m : ℝ)*z)*e38 m z)
  let rate:=min κ (Real.log 2)
  let Q:=Real.exp (-rate / 2*(n : ℝ))
  have hRate : 0 < rate:=lt_min hκ (Real.log_pos (by norm_num))
  have hmn' : (n : ℝ) ≤ 2*(m : ℝ):=by exact_mod_cast hmn
  have hrate (x : ℝ) (hx : rate ≤ x) : Real.exp (-x*m) ≤ Q:=by
    apply Real.exp_le_exp.mpr
    have h₁:=mul_le_mul_of_nonneg_right hx (show 0 ≤ (m : ℝ) by positivity)
    have h₂:=mul_le_mul_of_nonneg_left hmn' hRate.le
    linarith only [h₁,h₂]
  have hD : Set.Ioi (0 : ℝ) ∩ D =
      (Set.Ioi 0 ∩ {z : ℝ | (1+θ)*(m : ℝ) < z}) ∪ (Set.Ioi 0 ∩ {z : ℝ | z < (1-θ)*(m : ℝ)}):=by
    ext z
    simp only [D,Set.mem_inter_iff,Set.mem_union,Set.mem_ofPred_eq]
    tauto
  have hT : (∫⁻ z in Set.Ioi 0 ∩ D,F z) ≤ ENNReal.ofReal (2*Q):=by
    rw [hD]
    refine (lintegral_union_le F _ _).trans ((add_le_add hhi hlo).trans ?_)
    rw [two_mul,ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
    exact add_le_add (ENNReal.ofReal_le_ofReal (hrate κ (min_le_left _ _)))
      (ENNReal.ofReal_le_ofReal (hrate κ (min_le_left _ _)))
  have hsmall : (2 : ℝ)⁻¹^(m-2) ≤ 4*Q:=by
    have hme : ((m-2 : ℕ) : ℝ)=(m : ℝ)-2:=Nat.cast_sub (by omega)
    calc
      _=Real.exp (-(Real.log 2)*((m : ℝ)-2)):=by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2),← Real.exp_neg,← Real.exp_nat_mul,
          hme,Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
      _=4*Real.exp (-(Real.log 2)*m):=by
        rw [show -(Real.log 2)*((m : ℝ)-2) =
          (2 : ℕ)*Real.log 2+(-(Real.log 2)*m) by push_cast; ring,Real.exp_add,Real.exp_nat_mul,
          Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        norm_num
      _ ≤ _:=mul_le_mul_of_nonneg_left (hrate (Real.log 2) (min_le_right _ _)) (by norm_num)
  have hln : 0 ≤ Real.log n:=Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  refine (a98 (by omega) (by omega) hp D).trans ?_
  calc
    _ ≤ ENNReal.ofReal (2*Real.log n)*ENNReal.ofReal (2*Q)+ENNReal.ofReal (4*Q) :=
      add_le_add (mul_le_mul' le_rfl hT) (ENNReal.ofReal_le_ofReal hsmall)
    _=_:=by
      have h₂ : 0 ≤ 2*Real.log n:=by positivity
      have hQ : 0 ≤ Q:=Real.exp_nonneg _
      rw [← ENNReal.ofReal_mul h₂,← ENNReal.ofReal_add (mul_nonneg h₂ (by positivity))
        (by positivity)]
      congr 1
      ring
lemma c38 {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop,(4*Real.log n+4)*Real.exp (-a*(n : ℝ)) ≤ 1:=by
  have ht : Tendsto (fun n : ℕ=>a*(n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop ha
  have h₁ : Tendsto (fun n : ℕ=>(4/a)*(a*(n : ℝ)*Real.exp (-(a*(n : ℝ))))) atTop (𝓝 0):=by
    simpa [Function.comp_def] using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht).const_mul (4/a)
  have h₂ : Tendsto (fun n : ℕ=>4*Real.exp (-(a*(n : ℝ)))) atTop (𝓝 0):=by
    simpa [Function.comp_def] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul (4 : ℝ)
  have h:=h₁.add h₂
  simp only [add_zero] at h
  filter_upwards [(tendsto_order.mp h).2 1 zero_lt_one,eventually_ge_atTop (1 : ℕ)] with n hn hpos
  have hn' : (0 : ℝ) < n:=by exact_mod_cast (show 0 < n by omega)
  have hL:=Real.log_le_sub_one_of_pos hn'
  have hm : (4/a)*(a*(n : ℝ)*Real.exp (-(a*(n : ℝ)))) =
      4*(n : ℝ)*Real.exp (-(a*(n : ℝ))):=by field_simp
  rw [hm,← add_mul,← neg_mul] at hn
  exact (mul_le_mul_of_nonneg_right (by linarith only [hL] : 4*Real.log n+4 ≤ 4*(n : ℝ)+4)
    (Real.exp_nonneg _)).trans hn.le
lemma d29 (θ : ℝ) (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ a > 0,∀ᶠ n : ℕ in atTop,∀ (m : ℕ) (p : ℝ),n ≤ 2*m →
      p ∈ Set.Ioc (0 : ℝ) 1 →
      ((∫⁻ z in Set.Ioc 0 (p*(n : ℝ)^2),e9 (p:=p) m n z) ≤
        ENNReal.ofReal ((2*Real.exp (2*(Real.exp 1-1))+(Real.log 2)⁻¹)*Real.log n)) ∧
      (∫⁻ z in {z : ℝ | (1+θ)*(m : ℝ) < z ∨ z < (1-θ)*(m : ℝ)} ∩
        Set.Ioc 0 (p*(n : ℝ)^2),e9 (p:=p) m n z) ≤
        ENNReal.ofReal (Real.exp (-a*(n : ℝ))):=by
  obtain ⟨κ,hκ,he⟩:=f4 (Real.exp 1-1) θ hθ hθ'
  obtain ⟨M,hM⟩:=eventually_atTop.mp he
  let a:=min κ (Real.log 2) / 4
  have ha : 0 < a:=div_pos (lt_min hκ (Real.log_pos (by norm_num))) (by norm_num)
  refine ⟨a,ha,?_⟩
  filter_upwards [eventually_ge_atTop (2*max M 4),c38 ha] with n hn hA m p hnm hp
  have hm : max M 4 ≤ m:=by omega
  have hh:=hM m ((le_max_left _ _).trans hm)
  have hnm' : 4 ≤ m:=(le_max_right _ _).trans hm
  have hn₂ : 2 ≤ n:=by
    have h:=le_max_right M 4
    omega
  refine ⟨b85 hnm' hn₂ hp,
    (a83 hnm' hn₂ hnm hp hκ hh.1 hh.2).trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  rw [show -(min κ (Real.log 2))/2*(n : ℝ)=(-a*(n : ℝ))+(-a*(n : ℝ)) by dsimp [a]; ring,
    Real.exp_add,← mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_nonneg _) hA
def e71 {J n : ℕ} (g : Fin J ↪ Fin n) : Finset (Fin n) :=
  Finset.univ.map g
lemma d40 {J n : ℕ} (g : Fin J ↪ Fin n) :
    (e71 g).card=J:=by simp [e71]
lemma d74 {J n : ℕ} (g : Fin J ↪ Fin n) (i : Fin n) :
    i ∈ e71 g ↔ ∃ j : Fin J,g j=i:=by simp [e71]
lemma c49 {J n : ℕ} (g : Fin J ↪ Fin n) (π : Fin n → ℝ) :
    (∏ i ∈ e71 g,π i)=∏ j : Fin J,π (g j):=by simp [e71]
lemma d84 {J n : ℕ} {s : Finset (Fin n)} (hs : s.card=J) :
    ((Finset.univ : Finset (Fin J ↪ Fin n)).filter (fun f=>e71 f=s)).card=J.factorial:=by
  classical
  let S:=(Finset.univ : Finset (Fin J ↪ Fin n)).filter (fun f=>e71 f=s)
  have hS (f : S) : e71 f.val=s:=(Finset.mem_filter.mp f.2).2
  let e (f : S) : Fin J ≃ s:=by
    let φ (j : Fin J) : s:=⟨f.val j,hS f ▸ (d74 f.val _).mpr ⟨j,rfl⟩⟩
    apply Equiv.ofBijective φ
    refine ⟨fun _ _ h=>f.val.injective (congrArg Subtype.val h),?_⟩
    intro i
    obtain ⟨j,hj⟩:=(d74 f.val i).mp ((hS f).symm ▸ i.2)
    exact ⟨j,Subtype.ext hj⟩
  have hinj : Function.Injective e:=by
    intro f g h
    apply Subtype.ext
    exact DFunLike.ext f.val g.val fun j=>congrArg (fun Q : Fin J ≃ s=>(Q j).val) h
  have hsurj : Function.Surjective e:=by
    intro f
    let g : Fin J ↪ Fin n:=⟨fun j=>(f j).val,Subtype.val_injective.comp f.injective⟩
    have hg : e71 g=s:=by
      ext i
      rw [d74]
      constructor
      · rintro ⟨j,rfl⟩
        exact (f j).2
      · intro hi
        exact ⟨f.symm ⟨i,hi⟩,congrArg Subtype.val (f.apply_symm_apply ⟨i,hi⟩)⟩
    let x : S:=⟨g,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩⟩
    exact ⟨x,Equiv.ext fun _=>Subtype.ext rfl⟩
  change S.card=_
  rw [← Fintype.card_coe,Fintype.card_congr (Equiv.ofBijective e ⟨hinj,hsurj⟩)]
  have h : Nonempty (Fin J ≃ s):=Fintype.card_eq.mp (by simp [hs])
  obtain ⟨f⟩:=h
  simp [Fintype.card_equiv f]
lemma d81 (J n : ℕ) (π : Fin n → ℝ) :
    (∑ g : Fin J ↪ Fin n,∏ j : Fin J,π (g j)) =
      (J.factorial : ℝ)*f8 J π:=by
  classical
  let P:=(Finset.univ : Finset (Fin n)).powersetCard J
  have hP : ∀ g ∈ (Finset.univ : Finset (Fin J ↪ Fin n)),e71 g ∈ P :=
    fun g _=>Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,d40 g⟩
  rw [← Finset.sum_fiberwise_of_maps_to hP (fun g=>∏ j : Fin J,π (g j))]
  unfold f8
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  let S:=(Finset.univ : Finset (Fin J ↪ Fin n)).filter (fun f=>e71 f=s)
  change (∑ g ∈ S,∏ j : Fin J,π (g j))=_
  rw [Finset.sum_congr rfl (fun g hg=>by
    rw [← c49,(Finset.mem_filter.mp hg).2])]
  rw [Finset.sum_const,nsmul_eq_mul,d84 (Finset.mem_powersetCard.mp hs).2]
lemma c23 (J n : ℕ) [MeasurableSpace (Fin n)] [MeasurableSingletonClass (Fin n)]
    (ν : Measure (Fin n)) [IsProbabilityMeasure ν] :
    (Measure.pi (fun _ : Fin J=>ν)).real {f : Fin J → Fin n | Function.Injective f} =
      (J.factorial : ℝ)*f8 J (fun i=>ν.real {i}):=by
  classical
  let E (g : Fin J ↪ Fin n) : Set (Fin J → Fin n):={(g : Fin J → Fin n)}
  have hE : {f : Fin J → Fin n | Function.Injective f}=⋃ g,E g:=by
    ext f
    simp only [Set.mem_setOf_eq,Set.mem_iUnion,E,Set.mem_singleton_iff]
    constructor
    · intro hf
      exact ⟨⟨f,hf⟩,rfl⟩
    · rintro ⟨g,rfl⟩
      exact g.injective
  have hd : Pairwise (Function.onFun Disjoint E):=by
    intro f g hfg
    exact Set.disjoint_singleton.mpr (fun h=>hfg (DFunLike.coe_injective h))
  rw [hE,measureReal_def,measure_iUnion hd (fun _=>measurableSet_singleton _),tsum_fintype,
    ENNReal.toReal_sum (fun _ _=>measure_ne_top _ _)]
  rw [← d81]
  exact Finset.sum_congr rfl (fun f _=>by simp [E,Measure.pi_singleton,ENNReal.toReal_prod,measureReal_def])
lemma c99 (n J : ℕ) (hn : 0 < n) (hJ : J ≤ n) :
    (n.descFactorial J : ℝ)*((n : ℝ)⁻¹)^J =
      ∏ j ∈ Finset.range J,(1 - (j : ℝ)/n):=by
  have hm : ((n : ℝ)⁻¹)^J=∏ _j ∈ Finset.range J,(n : ℝ)⁻¹:=by simp
  rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod,hm,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [Nat.cast_sub (hj.le.trans hJ)]
  have hn' : (n : ℝ) ≠ 0:=by exact_mod_cast hn.ne'
  field_simp
lemma c82 (n J : ℕ) (hn : 0 < n) :
    (∑ j ∈ Finset.range J,(j : ℝ)/n)=(J : ℝ)*((J : ℝ)-1)/(2*(n : ℝ)):=by
  by_cases hJ : J=0
  · subst J
    simp
  have hsum : (∑ j ∈ Finset.range J,(j : ℝ))*2=(J : ℝ)*((J : ℝ)-1):=by
    have h:=congrArg (fun k : ℕ=>(k : ℝ)) (Finset.sum_range_id_mul_two J)
    simpa only [Nat.cast_mul,Nat.cast_sum,Nat.cast_sub (Nat.pos_of_ne_zero hJ),Nat.cast_ofNat,Nat.cast_one] using h
  simp_rw [div_eq_mul_inv,← Finset.sum_mul]
  have hn' : (n : ℝ) ≠ 0:=by exact_mod_cast hn.ne'
  field_simp
  linarith
lemma d97 (J n : ℕ) (hn : 0 < n) (hJ : J ≤ n)
    [MeasurableSpace (Fin n)] [MeasurableSingletonClass (Fin n)]
    (ν : Measure (Fin n)) [IsProbabilityMeasure ν] :
    (Measure.pi (fun _ : Fin J=>ν)) {f : Fin J → Fin n | Function.Injective f} ≤
      ENNReal.ofReal (Real.exp (-(J : ℝ)*((J : ℝ)-1)/(2*(n : ℝ)))):=by
  have hs : (∑ i : Fin n,ν.real {i})=1:=by simp [measureReal_def,← ENNReal.toReal_sum (fun _ _=>measure_ne_top _ _)]
  rw [← ofReal_measureReal (measure_ne_top _ _),c23]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (J.factorial : ℝ)*((n.choose J : ℝ)*((∑ i : Fin n,ν.real {i})/(n : ℝ))^J) :=
      mul_le_mul_of_nonneg_left (f29 hn J _ (fun _=>measureReal_nonneg)) (by positivity)
    _=∏ j ∈ Finset.range J,(1 - (j : ℝ)/n):=by
      rw [hs,one_div,← mul_assoc,← Nat.cast_mul,← Nat.descFactorial_eq_factorial_mul_choose,
        c99 n J hn hJ]
    _ ≤ Real.exp (-∑ j ∈ Finset.range J,(j : ℝ)/n):=by
      refine b4 _ _ fun j hj=>?_
      have h : (j : ℝ) ≤ n:=by
        exact_mod_cast ((Finset.mem_range.mp hj).le.trans hJ)
      exact (div_le_one (by exact_mod_cast hn)).mpr h
    _=_:=by rw [c82 n J hn]; congr 1; ring
lemma b58 (J n : ℕ) (hn : 0 < n) (hJ : J ≤ n)
    {ρ : ℝ} (hρ : 0 < ρ) (h₁ : ρ*n/2 ≤ (J : ℝ)) (h₂ : ρ*n/3 ≤ (J : ℝ)-1)
    [MeasurableSpace (Fin n)] [MeasurableSingletonClass (Fin n)]
    (ν : Measure (Fin n)) [IsProbabilityMeasure ν] :
    (Measure.pi (fun _ : Fin J=>ν)) {f : Fin J → Fin n | Function.Injective f} ≤
      ENNReal.ofReal (Real.exp (-(ρ^2*(n : ℝ)/12))):=by
  refine (d97 J n hn hJ ν).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  have hn' : (0 : ℝ) < n:=by exact_mod_cast hn
  have hh:=mul_le_mul h₁ h₂ (by positivity : 0 ≤ ρ*(n : ℝ)/3) (by positivity : 0 ≤ (J : ℝ))
  have he : -(J : ℝ)*((J : ℝ)-1) ≤ -(ρ^2*(n : ℝ)/12)*(2*(n : ℝ)):=by
    nlinarith only [hh]
  exact (div_le_iff₀ (by positivity)).mpr he
def e24 (x y : unitInterval) (B : Set ℝ) : Set (Bool × ℝ × ℝ) :=
  {true} ×ˢ (({u | (x : ℝ) < u ∧ u-(x : ℝ) ∈ B}) ×ˢ Set.Iio (y : ℝ))
lemma a60 (x y : unitInterval) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (e24 x y B) :=
  (measurableSet_singleton _).prod ((measurableSet_Ioi.inter ((measurable_id.sub_const _) hB)).prod measurableSet_Iio)
lemma b77 (x y : unitInterval) (B : Set ℝ) :
    e24 x y B ⊆ d83 (some x) (some y):=by
  rintro ⟨a,u,v⟩ ⟨ha,hu,hv⟩ hbad
  exact (not_lt_of_ge hu.1.le) hbad.2.1
lemma c1 (x : unitInterval) {B : Set ℝ} (hB : MeasurableSet B)
    (hsub : B ⊆ Set.Ioc 0 (1-(x : ℝ))) :
    f6 {u | (x : ℝ) < u ∧ u-(x : ℝ) ∈ B}=volume B:=by
  let f (u : ℝ):=u - (x : ℝ)
  have hme : Measurable f:=measurable_id.sub_const _
  have he : {u | (x : ℝ) < u ∧ u-(x : ℝ) ∈ B}=f ⁻¹' B:=by
    ext u
    constructor
    · exact And.right
    · intro hu
      have hu':=hsub hu
      exact ⟨by linarith only [hu'.1],hu⟩
  have hs : f ⁻¹' B ⊆ Set.Icc (0 : ℝ) 1:=by
    intro u hu
    have hu':=hsub hu
    exact ⟨by linarith only [hu'.1,x.2.1],by linarith only [hu'.2]⟩
  rw [he,f6,Measure.restrict_apply (hme hB),Set.inter_eq_left.mpr hs]
  have hm : MeasurePreserving f volume volume:=by
    simpa [f,sub_eq_add_neg] using (measurePreserving_add_right (volume : Measure ℝ) (-(x : ℝ)))
  exact hm.measure_preimage hB.nullMeasurableSet
lemma b20 (p : unitInterval) (x y : unitInterval)
    (hpos : 0 < 1-(p : ℝ)*(x : ℝ)*(y : ℝ)) {B : Set ℝ} (hB : MeasurableSet B)
    (hsub : B ⊆ Set.Ioc 0 (1-(x : ℝ))) :
    ProbabilityTheory.cond (f24 p) (d83 (some x) (some y))
      (e24 x y B) =
      ENNReal.ofReal ((p : ℝ)*(y : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y : ℝ)))*volume B:=by
  have:=b76
  have hA : MeasurableSet (d83 (some x) (some y)) :=
    ((measurableSet_singleton _).prod (measurableSet_Iio.prod measurableSet_Iio)).compl
  have hprob : ProbabilityTheory.bernoulliMeasure true false p {true}=ENNReal.ofReal (p : ℝ):=by
    simp [unitInterval.toNNReal,ENNReal.ofReal,Real.toNNReal_of_nonneg p.2.1]
    rfl
  have hy : f6 (Set.Iio (y : ℝ))=ENNReal.ofReal (y : ℝ) :=
    b54 (some y)
  rw [ProbabilityTheory.cond_apply hA,Set.inter_eq_right.mpr (b77 x y B),
    c16,d88,d88,e24,f24,
    Measure.prod_prod,Measure.prod_prod,hprob,c1 x hB hsub,hy,
    ENNReal.ofReal_div_of_pos hpos,ENNReal.ofReal_mul p.2.1,div_eq_mul_inv]
  ac_rfl
noncomputable def c10 (p : unitInterval) (x y : unitInterval) :
    Measure (Bool × ℝ × ℝ) :=
  ProbabilityTheory.cond (f24 p) (d83 (some x) (some y))
lemma a5 (p : unitInterval) (x y : unitInterval)
    (h : 0 < 1-(p : ℝ)*(x : ℝ)*(y : ℝ)) :
    IsProbabilityMeasure (c10 p x y):=by
  have:=b76
  have : IsProbabilityMeasure (f24 p):=by unfold f24; infer_instance
  apply ProbabilityTheory.cond_isProbabilityMeasure
  rw [c16]
  exact (ENNReal.ofReal_pos.mpr h).ne'
lemma c48 (p : unitInterval) (x y : unitInterval)
    (hpos : 0 < 1-(p : ℝ)*(x : ℝ)*(y : ℝ)) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1-(x : ℝ)) :
    c10 p x y (e24 x y (Set.Ioc 0 v)) =
      ENNReal.ofReal (((p : ℝ)*(y : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y : ℝ)))*v):=by
  rw [c10,
    b20 p x y hpos measurableSet_Ioc
      (Set.Ioc_subset_Ioc_right hv'),Real.volume_Ioc,sub_zero,
    ENNReal.ofReal_mul (div_nonneg (mul_nonneg p.2.1 y.2.1) hpos.le)]
def d59 {κ : Type*} (x : unitInterval) (y : κ → unitInterval)
    (row : κ → Bool × ℝ × ℝ) (j : κ) : Prop :=
  row j ∈ e24 x (y j) Set.univ ∧
    ∀ l,row l ∈ e24 x (y l) Set.univ → (row j).2.1 ≤ (row l).2.1
lemma a32 {κ : Type*} [Countable κ] (x : unitInterval)
    (y : κ → unitInterval) (j : κ) :
    MeasurableSet {row | d59 x y row j}:=by
  have h (l : κ) : MeasurableSet {row : κ → Bool × ℝ × ℝ |
      row l ∈ e24 x (y l) Set.univ} :=
    measurable_pi_apply l (a60 x (y l) MeasurableSet.univ)
  have hle (l : κ) : MeasurableSet {row : κ → Bool × ℝ × ℝ | (row j).2.1 ≤ (row l).2.1} :=
    measurableSet_le (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply j)))
      (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply l)))
  rw [show {row | d59 x y row j} =
    {row | row j ∈ e24 x (y j) Set.univ} ∩
      ⋂ l,({row | row l ∈ e24 x (y l) Set.univ}ᶜ ∪
        {row | (row j).2.1 ≤ (row l).2.1}) by
        ext row
        simp only [d59,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter,
          Set.mem_union,Set.mem_compl_iff]
        congr 1
        simp [imp_iff_not_or]]
  exact (h j).inter (MeasurableSet.iInter fun l=>(h l).compl.union (hle l))
lemma a80 {κ : Type*} (x : unitInterval) (y : κ → unitInterval)
    (row : κ → Bool × ℝ × ℝ) (hinj : Function.Injective fun j=>(row j).2.1)
    {i j : κ} (hi : d59 x y row i) (hj : d59 x y row j) : i=j :=
  hinj ((hi.2 j hj.1).antisymm (hj.2 i hi.1))
lemma b64 (p : unitInterval) (x y : unitInterval)
    (hpos : 0 < 1-(p : ℝ)*(x : ℝ)*(y : ℝ)) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1-(x : ℝ)) :
    c10 p x y (e24 x y (Set.Ioc 0 v))ᶜ =
      ENNReal.ofReal (1 - ((p : ℝ)*(y : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y : ℝ)))*v):=by
  have:=a5 p x y hpos
  rw [prob_compl_eq_one_sub (a60 _ _ measurableSet_Ioc),
    c48 p x y hpos hv hv',ENNReal.ofReal_sub,
    ENNReal.ofReal_one]
  exact mul_nonneg (div_nonneg (mul_nonneg p.2.1 y.2.1) hpos.le) hv
lemma a38 (p : unitInterval) (x y : unitInterval) :
    ∀ᵐ z ∂c10 p x y,z.2.1 ∈ Set.Icc (0 : ℝ) 1:=by
  have:=b76
  have h : MeasurePreserving (fun z : Bool × ℝ × ℝ=>z.2.1) (f24 p) f6 :=
    (measurePreserving_fst (μ:=f6) (ν:=f6)).comp
      (measurePreserving_snd (μ:=ProbabilityTheory.bernoulliMeasure true false p)
        (ν:=f6.prod f6))
  exact (ProbabilityTheory.cond_absolutelyContinuous (μ:=f24 p)
    (s:=d83 (some x) (some y))).ae_le
    (h.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Icc))
noncomputable def e49 {κ : Type*} [Fintype κ] (x : unitInterval)
    (y : κ → unitInterval) (row : κ → Bool × ℝ × ℝ) : Finset ℝ:=by
  classical
  exact (Finset.univ.filter fun j=>row j ∈ e24 x (y j) Set.univ).image
    (fun j=>(row j).2.1-(x : ℝ))
noncomputable def e79 {κ : Type*} [Fintype κ] (x : unitInterval)
    (y : κ → unitInterval) (row : κ → Bool × ℝ × ℝ) : ℝ:=by
  classical
  let S:=e49 x y row
  exact if h : S.Nonempty then S.min' h else 0
lemma c61 {κ : Type*} [Fintype κ] (x : unitInterval)
    (y : κ → unitInterval) (row : κ → Bool × ℝ × ℝ) (v : ℝ) :
    v ∈ e49 x y row ↔
      ∃ j,row j ∈ e24 x (y j) Set.univ ∧ (row j).2.1-(x : ℝ)=v:=by
  classical
  simp [e49,Finset.mem_image,and_assoc]
lemma b90 {κ : Type*} [Fintype κ] (x : unitInterval)
    (y : κ → unitInterval) (row : κ → Bool × ℝ × ℝ) :
    0 ≤ e79 x y row:=by
  classical
  dsimp only [e79]
  split
  · rename_i h
    obtain ⟨j,hj,he⟩:=(c61 x y row _).mp (Finset.min'_mem _ h)
    rw [← he]
    exact sub_nonneg.mpr hj.2.1.1.le
  · exact le_rfl
lemma d19 {κ : Type*} [Fintype κ] (x : unitInterval)
    (y : κ → unitInterval) (row : κ → Bool × ℝ × ℝ) {v : ℝ} (hv : 0 ≤ v) :
    v < e79 x y row ↔
      (∃ j,row j ∈ e24 x (y j) Set.univ) ∧
        ∀ j,row j ∉ e24 x (y j) (Set.Ioc 0 v):=by
  classical
  let S:=e49 x y row
  by_cases h : S.Nonempty
  · have hEx : ∃ j,row j ∈ e24 x (y j) Set.univ:=by
      obtain ⟨w,hw⟩:=h
      obtain ⟨j,hj,_⟩:=(c61 x y row w).mp hw
      exact ⟨j,hj⟩
    simp only [hEx,true_and]
    rw [show e79 x y row=S.min' h by simp [e79,S,h]]
    constructor
    · intro hmin j hj
      have hj' : row j ∈ e24 x (y j) Set.univ:=⟨hj.1,⟨hj.2.1.1,trivial⟩,hj.2.2⟩
      have hg : (row j).2.1-(x : ℝ) ∈ S:=(c61 x y row _).mpr ⟨j,hj',rfl⟩
      exact (hmin.trans_le (Finset.min'_le _ _ hg)).not_ge hj.2.1.2.2
    · intro hNo
      obtain ⟨j,hj,he⟩:=(c61 x y row _).mp (Finset.min'_mem S h)
      rw [← he]
      refine lt_of_not_ge fun hle=>hNo j ?_
      exact ⟨hj.1,⟨hj.2.1.1,sub_pos.mpr hj.2.1.1,hle⟩,hj.2.2⟩
  · rw [show e79 x y row=0 by simp [e79,S,h]]
    refine ⟨fun hv'=>(hv.not_gt hv').elim,?_⟩
    rintro ⟨⟨j,hj⟩,_⟩
    exact (h ⟨_,(c61 x y row _).mpr ⟨j,hj,rfl⟩⟩).elim
lemma b2 {κ : Type*} [Fintype κ] (x : unitInterval)
    (y : κ → unitInterval) : Measurable (e79 x y):=by
  apply measurable_of_Ioi
  intro v
  by_cases hv : 0 ≤ v
  · have he : e79 x y ⁻¹' Set.Ioi v =
      (⋃ j,(fun row : κ → Bool × ℝ × ℝ=>row j) ⁻¹' e24 x (y j) Set.univ) ∩
        ⋂ j,((fun row : κ → Bool × ℝ × ℝ=>row j) ⁻¹' e24 x (y j) (Set.Ioc 0 v))ᶜ:=by
        ext row
        simp only [Set.mem_preimage,Set.mem_Ioi,Set.mem_inter_iff,Set.mem_iUnion,
          Set.mem_iInter,Set.mem_compl_iff]
        exact d19 x y row hv
    rw [he]
    refine (MeasurableSet.iUnion fun j=>measurable_pi_apply j
      (a60 _ _ MeasurableSet.univ)).inter ?_
    exact MeasurableSet.iInter fun j=>(measurable_pi_apply j
      (a60 _ _ measurableSet_Ioc)).compl
  · have he : e79 x y ⁻¹' Set.Ioi v=Set.univ:=by
      ext row
      exact iff_true_intro ((lt_of_not_ge hv).trans_le (b90 x y row))
    rw [he]
    exact MeasurableSet.univ
lemma d27 {κ : Type*} [Fintype κ] (x : unitInterval)
    (y : κ → unitInterval) (row : κ → Bool × ℝ × ℝ) (h : ∀ j,(row j).2.1 ≤ 1) :
    e79 x y row ≤ 1-(x : ℝ):=by
  classical
  dsimp only [e79]
  split
  · rename_i hN
    obtain ⟨j,_,he⟩:=(c61 x y row _).mp (Finset.min'_mem _ hN)
    rw [← he]
    exact sub_le_sub_right (h j) _
  · exact sub_nonneg.mpr x.2.2
noncomputable def e83 {κ : Type*} [Fintype κ] (p : unitInterval)
    (x : unitInterval) (y : κ → unitInterval) : Measure (κ → Bool × ℝ × ℝ) :=
  Measure.pi fun j=>c10 p x (y j)
lemma c47 {κ : Type*} [Fintype κ] (p : unitInterval)
    (x : unitInterval) (y : κ → unitInterval) (hpos : ∀ j,0 < 1-(p : ℝ)*(x : ℝ)*(y j : ℝ)) :
    ∀ᵐ row ∂e83 p x y,∀ j,(row j).2.1 ≤ 1:=by
  have (j : κ) : IsProbabilityMeasure (c10 p x (y j)) :=
    a5 p x (y j) (hpos j)
  refine ae_all_iff.mpr fun j=>?_
  exact ((measurePreserving_eval (fun j=>c10 p x (y j)) j).quasiMeasurePreserving.ae
    (a38 p x (y j))).mono fun _ h=>h.2
noncomputable def f9 (p : unitInterval) (x y : unitInterval) : ℝ :=
  (p : ℝ)*(y : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y : ℝ))
lemma b53 (p : unitInterval) (x y : unitInterval)
    (hpos : 0 < 1-(p : ℝ)*(x : ℝ)*(y : ℝ)) {v : ℝ} (hv : v ≤ 1-(x : ℝ)) :
    f9 p x y*v ≤ 1:=by
  have h:=mul_le_mul_of_nonneg_right p.2.2 y.2.1
  have hxy : (p : ℝ)*(y : ℝ) ≤ 1:=by simpa using h.trans (by simpa using y.2.2)
  rw [f9,div_mul_eq_mul_div,div_le_one hpos]
  refine (mul_le_mul_of_nonneg_left hv (mul_nonneg p.2.1 y.2.1)).trans ?_
  nlinarith only [hxy]
lemma e8 {κ : Type*} [Fintype κ] (p : unitInterval) (x : unitInterval)
    (y : κ → unitInterval) (hpos : ∀ j,0 < 1-(p : ℝ)*(x : ℝ)*(y j : ℝ))
    {r v : ℝ} (hr : r ≤ ∑ j,f9 p x (y j)) (hv : 0 ≤ v) :
    e83 p x y {row | v < e79 x y row} ≤
      ENNReal.ofReal (Real.exp (-r*v)):=by
  let μ:=e83 p x y
  have (j : κ) : IsProbabilityMeasure (c10 p x (y j)) :=
    a5 p x (y j) (hpos j)
  by_cases hV : v ≤ 1-(x : ℝ)
  · let T:=Set.univ.pi fun j : κ=>(e24 x (y j) (Set.Ioc 0 v))ᶜ
    calc
      _ ≤ μ T:=measure_mono fun row h=>by
        exact fun j _=>((d19 x y row hv).mp h).2 j
      _=∏ j : κ,ENNReal.ofReal (1-f9 p x (y j)*v):=by
        dsimp only [μ,e83,T]
        rw [Measure.pi_pi]
        exact Finset.prod_congr rfl fun j _=>b64 p x (y j) (hpos j) hv hV
      _ ≤ _:=by
        rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ =>
          sub_nonneg.mpr (b53 p x (y j) (hpos j) hV))]
        apply ENNReal.ofReal_le_ofReal
        refine (b4 _ _ (fun j _ =>
          b53 p x (y j) (hpos j) hV)).trans ?_
        rw [← Finset.sum_mul,Real.exp_le_exp]
        simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_right hr hv)
  · have he : {row | v < e79 x y row} =ᵐ[μ] (∅ : Set (κ → Bool × ℝ × ℝ)):=by
      filter_upwards [c47 p x y hpos] with row hrow
      have h:=(d27 x y row hrow).trans (le_of_not_ge hV)
      change (v < e79 x y row) = False
      exact propext ⟨fun hv => absurd hv (not_lt.mpr h), fun hf => hf.elim⟩
    rw [measure_congr he,measure_empty]
    exact bot_le
lemma e53 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Ω → ℝ) (hD : Measurable D) (hD₀ : ∀ ω,0 ≤ D ω)
    (r : ℝ) (hr : 0 < r)
    (htail : ∀ v ≥ 0,μ {ω | v < D ω} ≤ ENNReal.ofReal (Real.exp (-r*v))) :
    (∫⁻ ω,ENNReal.ofReal (Real.exp (r/2*D ω)) ∂μ) ≤ 2:=by
  let l:=r/2
  let g (t : ℝ):=l*Real.exp (l*t)
  have hl : 0 < l:=half_pos hr
  have hc : Continuous g:=by unfold g; fun_prop
  have hanti (v : ℝ) : (∫ t in (0 : ℝ)..v,g t)=Real.exp (l*v)-1:=by
    have hder (t : ℝ) : HasDerivAt (fun t=>Real.exp (l*t)) (g t) t:=by
      simpa [g,mul_comm] using ((hasDerivAt_id t).const_mul l).exp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hder t) (hc.intervalIntegrable _ _),
      mul_zero,Real.exp_zero]
  have hnonneg (ω : Ω) : 0 ≤ Real.exp (l*D ω)-1:=by
    exact sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hl.le (hD₀ ω)))
  let F (ω : Ω):=ENNReal.ofReal (Real.exp (l*D ω)-1)
  have hF : Measurable F:=by unfold F; fun_prop
  have hC:=lintegral_comp_eq_lintegral_meas_lt_mul μ (Filter.Eventually.of_forall hD₀)
    hD.aemeasurable (g:=g) (fun t _=>hc.intervalIntegrable _ _)
    (Filter.Eventually.of_forall fun t=>mul_nonneg hl.le (Real.exp_nonneg _))
  simp_rw [hanti] at hC
  have hE : (∫⁻ t : ℝ in Set.Ioi 0,ENNReal.ofReal (l*Real.exp (-l*t)))=1:=by
    have hI : IntegrableOn (fun t : ℝ=>l*Real.exp (-l*t)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hl) 0).const_mul l
    rw [← ofReal_integral_eq_lintegral_ofReal hI
      (Filter.Eventually.of_forall fun t=>mul_nonneg hl.le (Real.exp_nonneg _)),integral_const_mul,
      integral_exp_mul_Ioi (neg_neg_of_pos hl) 0,mul_zero,Real.exp_zero]
    rw [show l*(-1 / -l)=(1 : ℝ) by field_simp,ENNReal.ofReal_one]
  calc
    _=1+∫⁻ ω,F ω ∂μ:=by
      have hOne : (∫⁻ _ : Ω,(1 : ENNReal) ∂μ)=1:=by simp
      rw [← hOne,← lintegral_add_left (f:=fun _ : Ω=>(1 : ENNReal)) measurable_const F]
      apply lintegral_congr
      intro ω
      dsimp [F]
      rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one (hnonneg ω)]
      congr 1
      ring
    _ ≤ 1+∫⁻ t : ℝ in Set.Ioi 0,ENNReal.ofReal (l*Real.exp (-l*t)):=by
      apply add_le_add_right
      change (∫⁻ ω,ENNReal.ofReal (Real.exp (l*D ω)-1) ∂μ) ≤ _
      rw [hC]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      refine (mul_le_mul' (htail t ht.le) le_rfl).trans_eq ?_
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      congr 1
      dsimp [g]
      rw [show Real.exp (-r*t)*(l*Real.exp (l*t)) =
        l*(Real.exp (-r*t)*Real.exp (l*t)) by ring,← Real.exp_add]
      congr 2
      dsimp [l]
      ring
    _=2:=by rw [hE]; norm_num
lemma e34 (p : unitInterval) (x y : unitInterval)
    (h : 0 < 1-(p : ℝ)*(x : ℝ)*(y : ℝ)) :
    (p : ℝ)*(y : ℝ) ≤ f9 p x y:=by
  rw [f9,le_div_iff₀ h]
  exact mul_le_of_le_one_right (mul_nonneg p.2.1 y.2.1)
    (by linarith only [mul_nonneg (mul_nonneg p.2.1 x.2.1) y.2.1])
lemma c91 {n : ℕ} (p : unitInterval) (x : unitInterval)
    (y : Fin n → unitInterval) (i : Fin n)
    (h : ∀ j ∈ Finset.univ.erase i,0 < 1-(p : ℝ)*(x : ℝ)*(y j : ℝ)) :
    (p : ℝ)*((∑ j,(y j : ℝ))-1) ≤
      ∑ j : (Finset.univ.erase i : Finset (Fin n)),f9 p x (y j):=by
  rw [Finset.sum_coe_sort (Finset.univ.erase i) (fun j=>f9 p x (y j))]
  calc
    _ ≤ (p : ℝ)*∑ j ∈ Finset.univ.erase i,(y j : ℝ):=by
      apply mul_le_mul_of_nonneg_left _ p.2.1
      linarith only [Finset.sum_erase_add (s:=Finset.univ) (f:=fun j=>(y j : ℝ))
        (Finset.mem_univ i),(y i).2.2]
    _ ≤ _:=by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj=>e34 p x (y j) (h j hj)
lemma c11 {n : ℕ} (hn : 144 ≤ n) (p : unitInterval) (hp : 0 < (p : ℝ))
    {Y : ℝ} (hY : (n : ℝ)/(6*Real.sqrt ((p : ℝ)*n)) ≤ Y) :
    Real.sqrt ((p : ℝ)*n)/24 ≤ (p : ℝ)*(Y-1)/2:=by
  let c:=(p : ℝ)*n
  have hn' : (144 : ℝ) ≤ n:=by exact_mod_cast hn
  have hc : 0 < c:=mul_pos hp (by linarith)
  have hs : 0 < Real.sqrt c:=Real.sqrt_pos.mpr hc
  have hcn : c ≤ (n : ℝ):=by
    dsimp [c]
    simpa using mul_le_mul_of_nonneg_right p.2.2 (show (0 : ℝ) ≤ n by positivity)
  have hsn : Real.sqrt c ≤ Real.sqrt n:=Real.sqrt_le_sqrt hcn
  have hrn : (12 : ℝ) ≤ Real.sqrt n:=by
    have he : Real.sqrt (144 : ℝ)=12:=by
      rw [show (144 : ℝ)=(12 : ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
    rw [← he]
    exact Real.sqrt_le_sqrt hn'
  have hny : (12 : ℝ)*Real.sqrt c ≤ n:=by
    have h:=mul_le_mul hrn hsn hs.le (Real.sqrt_nonneg _)
    rw [← sq,Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)] at h
    exact h
  have hy' : 2 ≤ Y:=((le_div_iff₀ (by positivity : 0 < 6*Real.sqrt c)).mpr
    (by linarith only [hny])).trans hY
  have hpy : Real.sqrt c / 6 ≤ (p : ℝ)*Y:=by
    have h:=mul_le_mul_of_nonneg_left hY hp.le
    change (p : ℝ)*((n : ℝ)/(6*Real.sqrt c)) ≤ (p : ℝ)*Y at h
    rw [show (p : ℝ)*((n : ℝ)/(6*Real.sqrt c))=Real.sqrt c/6 by
      rw [← mul_div_assoc]
      change c/(6*Real.sqrt c)=_
      calc
        c/(6*Real.sqrt c)=(Real.sqrt c)^2/(6*Real.sqrt c) :=
          congrArg (fun t=>t/(6*Real.sqrt c)) (Real.sq_sqrt hc.le).symm
        _=Real.sqrt c/6:=by field_simp] at h
    exact h
  have he:=mul_le_mul_of_nonneg_left (show Y/2 ≤ Y-1 by linarith) hp.le
  linarith only [hpy,he]
lemma e41 {n : ℕ} (hn : 144 ≤ n) (p : unitInterval) (hp : 0 < (p : ℝ))
    (x : unitInterval) (y : Fin n → unitInterval) (i : Fin n)
    (h : ∀ j ∈ Finset.univ.erase i,0 < 1-(p : ℝ)*(x : ℝ)*(y j : ℝ))
    (hY : (n : ℝ)/(6*Real.sqrt ((p : ℝ)*n)) ≤ ∑ j,(y j : ℝ)) :
    let z (j : (Finset.univ.erase i : Finset (Fin n))):=y j
    let r:=(p : ℝ)*((∑ j,(y j : ℝ))-1)
    (∀ v ≥ 0,e83 p x z {row | v < e79 x z row} ≤
      ENNReal.ofReal (Real.exp (-r*v))) ∧
      (∫⁻ row,ENNReal.ofReal (Real.exp (r/2*e79 x z row)) ∂e83 p x z) ≤ 2:=by
  let z (j : (Finset.univ.erase i : Finset (Fin n))):=y j
  let r:=(p : ℝ)*((∑ j,(y j : ℝ))-1)
  have hr : 0 < r:=by
    have hbig:=c11 hn p hp hY
    have hpos : 0 < Real.sqrt ((p : ℝ)*n)/24:=by
      have hn' : (0 : ℝ) < n:=by exact_mod_cast (show 0 < n by omega)
      positivity
    dsimp [r]
    linarith only [hpos,hbig]
  have hpos (j : (Finset.univ.erase i : Finset (Fin n))) :
      0 < 1-(p : ℝ)*(x : ℝ)*(z j : ℝ):=h j j.2
  have htail (v : ℝ) (hv : 0 ≤ v) :
     e83 p x z {row | v < e79 x z row} ≤
       ENNReal.ofReal (Real.exp (-r*v)) :=
    e8 p x z hpos (c91 p x y i h) hv
  have (j : (Finset.univ.erase i : Finset (Fin n))) :
      IsProbabilityMeasure (c10 p x (z j)) :=
    a5 p x (z j) (hpos j)
  have : IsProbabilityMeasure (e83 p x z):=by unfold e83; infer_instance
  exact ⟨htail,e53 _ _ (b2 x z)
    (b90 x z) r hr htail⟩
lemma c55 (d : ℕ) :
    Measure.pi (fun _ : Fin d=>f6) =
      (volume : Measure (Fin d → ℝ)).restrict (f17 d):=by
  rw [f17,volume_pi,Measure.restrict_pi_pi]
  rfl
lemma a17 (d : ℕ) :
    Measurable (fun T=>(volume : Measure (Fin d → ℝ)) (e50 d T)):=by
  let A : Set (ℝ × (Fin d → ℝ)) :=
    (Set.univ ×ˢ f17 d) ∩ {z | z.1 - ∑ i,z.2 i ∈ Set.Icc (0 : ℝ) 1}
  have hm : MeasurableSet A:=by
    apply MeasurableSet.inter
    · exact MeasurableSet.univ.prod (MeasurableSet.univ_pi fun _=>measurableSet_Icc)
    · exact measurableSet_Icc.preimage
        (show Measurable (fun z : ℝ × (Fin d → ℝ)=>z.1 - ∑ i,z.2 i) by fun_prop)
  have he (T : ℝ) : Prod.mk T ⁻¹' A=e50 d T:=by ext z; simp [A,e50]
  simpa only [he] using (measurable_measure_prodMk_left (ν:=(volume : Measure (Fin d → ℝ))) hm)
lemma b18 (d : ℕ) (f : ℝ → ENNReal) (hf : Measurable f) :
    (∫⁻ x : Fin (d+1) → ℝ,f (∑ i,x i) ∂Measure.pi fun _ : Fin (d+1)=>f6) =
      ∫⁻ T in Set.Ioc 0 ((d : ℝ)+1),
        f T*(ENNReal.ofReal (T^d/d.factorial)*e85 d T):=by
  let σ (x : Fin (d+1) → ℝ):=∑ i,x i
  have hσ : Measurable σ:=Finset.measurable_sum _ (fun i _=>measurable_pi_apply i)
  let A:=Set.Ioc (0 : ℝ) ((d : ℝ)+1)
  let g (T : ℝ):=volume (e50 d T)
  have hg : Measurable g:=a17 d
  have hm : ((volume : Measure (Fin (d+1) → ℝ)).restrict (f17 (d+1))).map σ =
      ((volume : Measure ℝ).restrict A).withDensity g:=by
    ext B hB
    rw [withDensity_apply g hB,Measure.restrict_restrict hB,Set.inter_comm]
    rw [e33 d B hB]
    change _=∫⁻ T in A ∩ B,g T
    rw [Set.inter_comm A B]
    apply setLIntegral_congr_fun (hB.inter measurableSet_Ioc)
    intro T hT
    exact (b93 d hT.2.1).symm
  rw [c55,← lintegral_map hf hσ,hm,
    lintegral_withDensity_eq_lintegral_mul _ hg hf]
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro T hT
  change g T*f T=f T*(ENNReal.ofReal (T^d / d.factorial)*e85 d T)
  rw [mul_comm,← b93 d hT.1]
lemma a85 (d : ℕ) (f : ℝ × ℝ → ENNReal) (hf : Measurable f) :
    let μ:=Measure.pi (fun _ : Fin (d+1)=>f6)
    let A:=Set.Ioc 0 ((d : ℝ)+1)
    (∫⁻ x : (Fin (d+1) → ℝ) × (Fin (d+1) → ℝ),f (∑ i,x.1 i,∑ i,x.2 i) ∂μ.prod μ) =
      ∫⁻ a in A,∫⁻ b in A,
        f (a,b)*(ENNReal.ofReal (a^d/d.factorial)*e85 d a) *
          (ENNReal.ofReal (b^d/d.factorial)*e85 d b):=by
  have:=b76
  let μ:=Measure.pi (fun _ : Fin (d+1)=>f6)
  let s (x : Fin (d+1) → ℝ):=∑ i,x i
  let σ:=μ.map s
  let A:=Set.Ioc 0 ((d : ℝ)+1)
  let g (T : ℝ):=volume (e50 d T)
  have hg : Measurable g:=a17 d
  have hσ : Measurable s:=Finset.measurable_sum _ (fun i _=>measurable_pi_apply i)
  have hMeas (h : ℝ → ENNReal) (hh : Measurable h) :
      (∫⁻ T,h T ∂σ)=∫⁻ T in A,h T*g T:=by
    rw [lintegral_map hh hσ]
    refine (b18 d h hh).trans ?_
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro T hT
    change h T*(ENNReal.ofReal (T^d/d.factorial)*e85 d T)=h T*g T
    rw [← b93 d hT.1]
  dsimp only
  change (∫⁻ x,f (Prod.map s s x) ∂μ.prod μ)=_
  rw [← lintegral_map hf (hσ.prodMap hσ),← Measure.map_prod_map _ _ hσ hσ,
    lintegral_prod _ hf.aemeasurable]
  have hf' (a : ℝ) : Measurable (fun b=>f (a,b)):=hf.comp (measurable_const.prodMk measurable_id)
  change (∫⁻ a,∫⁻ b,f (a,b) ∂σ ∂σ)=_
  rw [hMeas _ (hf.lintegral_prod_right')]
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro a ha
  calc
    (∫⁻ b,f (a,b) ∂σ)*g a =
        (∫⁻ b in A,f (a,b)*g b)*g a:=by rw [hMeas _ (hf' a)]
    _=_:=by
      have hh : Measurable (fun b=>f (a,b)*g b):=(hf' a).mul hg
      rw [← lintegral_mul_const (g a) hh]
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro b hb
      change f (a,b)*g b*g a=f (a,b)*(ENNReal.ofReal (a^d/d.factorial)*e85 d a) *
        (ENNReal.ofReal (b^d/d.factorial)*e85 d b)
      rw [← b93 d ha.1,← b93 d hb.1]
      ac_rfl
noncomputable def d69 (m u : ℕ) (p : unitInterval) (a b : ℝ) : ENNReal :=
  ENNReal.ofReal (Real.exp (-(p : ℝ)*a*b+(Real.exp 1-1)*(p : ℝ)*a*b/m -
    (p : ℝ)*u*(a+b) - (p : ℝ)*(u : ℝ)^2))
lemma a81 (m u : ℕ) (p : unitInterval) (a b : ℝ) :
    d69 m u p a b =
      ENNReal.ofReal (Real.exp (-(p : ℝ)*(a+u)*(b+u))) *
        ENNReal.ofReal (Real.exp ((Real.exp 1-1)*(p : ℝ)*a*b/m)):=by
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
  unfold d69
  congr 2
  ring
lemma a0 {m : ℕ} (hm : 0 < m) (u : ℕ) (p : unitInterval)
    (E : Set (ℝ × ℝ)) (hE : MeasurableSet E) :
    let μ:=Measure.pi (fun _ : Fin m=>f6)
    let s (z : Fin m → ℝ):=∑ i,z i
    (∫⁻ xy,E.indicator (fun _=>(1 : ENNReal)) (s xy.1,s xy.2) *
      ENNReal.ofReal (Real.exp (-(p : ℝ)*(s xy.1+u)*(s xy.2+u) +
        (p : ℝ)*∑ i,xy.1 i*xy.2 i)) ∂μ.prod μ) ≤
      ∫⁻ xy,E.indicator (fun _=>(1 : ENNReal)) (s xy.1,s xy.2) *
        d69 m u p (s xy.1) (s xy.2) ∂μ.prod μ:=by
  have:=b76
  let μ:=Measure.pi (fun _ : Fin m=>f6)
  let s (z : Fin m → ℝ):=∑ i,z i
  let f (xy : (Fin m → ℝ) × (Fin m → ℝ)) :=
    E.indicator (fun _=>(1 : ENNReal)) (s xy.1,s xy.2) *
      ENNReal.ofReal (Real.exp (-(p : ℝ)*(s xy.1+u)*(s xy.2+u) +
        (p : ℝ)*∑ i,xy.1 i*xy.2 i))
  let g (xy : (Fin m → ℝ) × (Fin m → ℝ)) :=
    E.indicator (fun _=>(1 : ENNReal)) (s xy.1,s xy.2)*d69 m u p (s xy.1) (s xy.2)
  have hs : Measurable s:=Finset.measurable_sum _ (fun i _=>measurable_pi_apply i)
  have hI : Measurable (E.indicator (fun _=>(1 : ENNReal))) :=
    measurable_const.indicator hE
  have hf : Measurable f:=by unfold f; fun_prop
  have hg : Measurable g:=by unfold g d69; fun_prop
  change (∫⁻ xy,f xy ∂μ.prod μ) ≤ _
  rw [lintegral_prod _ hf.aemeasurable,lintegral_prod _ hg.aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [c7 m] with x hx
  let W (y : Fin m → ℝ) : ENNReal:=E.indicator (fun _=>(1 : ENNReal)) (s x,s y) *
    ENNReal.ofReal (Real.exp (-(p : ℝ)*(s x+u)*(s y+u)))
  have hW : Measurable W:=by unfold W; fun_prop
  have hp (τ : Equiv.Perm (Fin m)) (y : Fin m → ℝ) : W (y ∘ τ)=W y:=by
    have he : s (y ∘ τ)=s y:=Equiv.sum_comp τ y
    dsimp [W]
    rw [he]
  convert f14 hm p x hx W hW hp using 1
  · congr 1 with y
    dsimp [W,f]
    rw [Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
    ac_rfl
  · congr 1 with y
    dsimp [g,W]
    rw [a81]
    dsimp [s]
    ac_rfl
def e97 (x : ℝ) : unitInterval :=
  ⟨max 0 (min 1 x),le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
lemma e19 {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : (e97 x : ℝ)=x:=by
  simp [e97,min_eq_right hx.2,max_eq_right hx.1]
noncomputable def d47 {m u : ℕ} (p : unitInterval)
    (x y : Fin m → unitInterval) : ENNReal :=
  (∏ i : Fin m,∏ j ∈ Finset.univ.erase i,ENNReal.ofReal (1-(p : ℝ)*(x i : ℝ)*(y j : ℝ))) *
  (∏ i : Fin m,ENNReal.ofReal (1-(p : ℝ)*(x i : ℝ))^u) *
  (∏ j : Fin m,ENNReal.ofReal (1-(p : ℝ)*(y j : ℝ))^u) *
  ENNReal.ofReal (1-(p : ℝ))^(u*u)
lemma c71 {m u : ℕ} (p : unitInterval) (x y : Fin m → unitInterval) :
    let X:=∑ i,(x i : ℝ)
    let Y:=∑ i,(y i : ℝ)
    d47 (u:=u) p x y ≤ ENNReal.ofReal
      (Real.exp (-(p : ℝ)*(X+u)*(Y+u)+(p : ℝ)*∑ i,(x i : ℝ)*(y i : ℝ))):=by
  have h₁ (z : unitInterval) : 0 ≤ 1-(p : ℝ)*(z : ℝ) :=
    sub_nonneg.mpr ((mul_le_of_le_one_right p.2.1 z.2.2).trans p.2.2)
  have h₂ (z w : unitInterval) : 0 ≤ 1-(p : ℝ)*(z : ℝ)*(w : ℝ) :=
    sub_nonneg.mpr ((mul_le_of_le_one_right (mul_nonneg p.2.1 z.2.1) w.2.2).trans
      (sub_nonneg.mp (h₁ z)))
  dsimp only [d47]
  simp_rw [← ENNReal.ofReal_pow (h₁ _),← ENNReal.ofReal_pow (sub_nonneg.mpr p.2.2),
    ← ENNReal.ofReal_prod_of_nonneg (fun _ _=>pow_nonneg (h₁ _) _)]
  have hinner (i : Fin m) :
      (∏ j ∈ Finset.univ.erase i,ENNReal.ofReal (1-(p : ℝ)*(x i : ℝ)*(y j : ℝ))) =
        ENNReal.ofReal (∏ j ∈ Finset.univ.erase i,(1-(p : ℝ)*(x i : ℝ)*(y j : ℝ))) :=
    (ENNReal.ofReal_prod_of_nonneg fun j _=>h₂ (x i) (y j)).symm
  simp_rw [hinner]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _=>Finset.prod_nonneg fun j _=>h₂ (x i) (y j)),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _=>Finset.prod_nonneg fun j _=>h₂ (x i) (y j)),
    ← ENNReal.ofReal_mul (mul_nonneg (Finset.prod_nonneg fun i _=>Finset.prod_nonneg fun j _=>h₂ (x i) (y j))
      (Finset.prod_nonneg fun i _=>pow_nonneg (h₁ (x i)) _)),
    ← ENNReal.ofReal_mul (mul_nonneg
      (mul_nonneg (Finset.prod_nonneg fun i _=>Finset.prod_nonneg fun j _=>h₂ (x i) (y j))
        (Finset.prod_nonneg fun i _=>pow_nonneg (h₁ (x i)) _))
      (Finset.prod_nonneg fun j _=>pow_nonneg (h₁ (y j)) _))]
  exact ENNReal.ofReal_le_ofReal (d78 (u:=u) p x y)
abbrev d89 (m u : ℕ):=(Fin m ⊕ Fin u) × (Fin m ⊕ Fin u)
def e22 {m u : ℕ} (i : Fin m) : d89 m u:=(.inl i,.inl i)
abbrev d30 (m u : ℕ) :=
  {e : d89 m u // ¬ ∃ i : Fin m,e22 i=e}
def d99 {m u : ℕ} (x y : Fin m → unitInterval) :
    d89 m u → Set (Bool × ℝ × ℝ)
  | (.inl i,.inl j)=>if i=j then Set.univ else d83 (some (x i)) (some (y j))
  | (.inl i,.inr _)=>d83 (some (x i)) none
  | (.inr _,.inl j)=>d83 none (some (y j))
  | (.inr _,.inr _)=>d83 none none
lemma a99 {m u : ℕ} (p : unitInterval) (x y : Fin m → unitInterval) :
    (Measure.pi fun _ : d30 m u=>f24 p)
      (Set.univ.pi fun e=>d99 x y e.val) =
        d47 (u:=u) p x y:=by
  classical
  have:=b76
  have : IsProbabilityMeasure (f24 p):=by unfold f24; infer_instance
  have hD (e : {e : d89 m u // e ∈ Set.range e22}) :
      d99 x y e.val=Set.univ:=by
    obtain ⟨i,hi⟩:=e.2
    rw [← hi]
    simp [d99,e22]
  have hs:=d98 (m:=m) (u:=u) p x y
  change (Measure.pi fun _ : d89 m u=>f24 p)
    (Set.univ.pi (d99 x y))=d47 p x y at hs
  rw [Measure.pi_pi,← hs,Measure.pi_pi,
    ← Fintype.prod_subtype_mul_prod_subtype (fun e : d89 m u=>∃ i : Fin m,e22 i=e)]
  have hd : (∏ e : {e : d89 m u // ∃ i : Fin m,e22 i=e},
      f24 p (d99 x y e.val))=1:=by
    apply Finset.prod_eq_one
    intro e _
    rw [hD e,measure_univ]
  rw [hd,one_mul]
lemma b52 : Measurable (fun x : ℝ=>(e97 x : ℝ)):=by
  change Measurable (fun x : ℝ=>max 0 (min 1 x))
  fun_prop
lemma a1 {Ω : Type*} [MeasurableSpace Ω]
    (a b : Option (Ω → ℝ)) (ha : ∀ f ∈ a,Measurable f) (hb : ∀ f ∈ b,Measurable f)
    (v : Ω → Bool × ℝ × ℝ) (hv : Measurable v) :
    MeasurableSet {ω | v ω ∈
      d83 (a.map fun f=>e97 (f ω)) (b.map fun f=>e97 (f ω))}:=by
  have hA : MeasurableSet {ω | (v ω).2.1 ∈ d67 (a.map fun f=>e97 (f ω))}:=by
    cases a with
    | none=>simp [d67]
    | some f =>
      exact measurableSet_lt (measurable_fst.comp (measurable_snd.comp hv))
        (b52.comp (ha f rfl))
  have hB : MeasurableSet {ω | (v ω).2.2 ∈ d67 (b.map fun f=>e97 (f ω))}:=by
    cases b with
    | none=>simp [d67]
    | some f =>
      exact measurableSet_lt (measurable_snd.comp (measurable_snd.comp hv))
        (b52.comp (hb f rfl))
  exact ((measurable_fst.comp hv) (measurableSet_singleton true)).inter (hA.inter hB) |>.compl
abbrev b56 (m u : ℕ) :=
  ((Fin m → ℝ) × (Fin m → ℝ)) × ((Fin m → Bool) × (d30 m u → Bool × ℝ × ℝ))
noncomputable def c57 (m u : ℕ) (p : unitInterval) :
    Measure (b56 m u) :=
  let μ:=Measure.pi (fun _ : Fin m=>f6)
  (μ.prod μ).prod ((f28 p : Measure (Fin m → Bool)).prod
    (Measure.pi fun _ : d30 m u=>f24 p))
def b94 {m u : ℕ} (B : Set (ℝ × ℝ)) :
    Set (b56 m u) :=
  {z | (∑ i,z.1.1 i,∑ i,z.1.2 i) ∈ B ∧ (∀ i,z.2.1 i=true) ∧
    ∀ e,z.2.2 e ∈ d99 (e97 ∘ z.1.1) (e97 ∘ z.1.2) e.val}
lemma a7 {m u : ℕ} {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    MeasurableSet (b94 (m:=m) (u:=u) B):=by
  classical
  let Z:=b56 m u
  have hxy : Measurable (fun z : Z=>(∑ i,z.1.1 i,∑ i,z.1.2 i)):=by fun_prop
  have hD : MeasurableSet {z : Z | ∀ i,z.2.1 i=true}:=by
    rw [show {z : Z | ∀ i,z.2.1 i=true} =
      ⋂ i : Fin m,(fun z : Z=>z.2.1 i) ⁻¹' {true} by ext z; simp]
    exact MeasurableSet.iInter fun i =>
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)) (measurableSet_singleton true)
  have hE (e : d30 m u) : MeasurableSet {z : Z |
      z.2.2 e ∈ d99 (e97 ∘ z.1.1) (e97 ∘ z.1.2) e.val}:=by
    have hv : Measurable (fun z : Z=>z.2.2 e) :=
      (measurable_pi_apply e).comp (measurable_snd.comp measurable_snd)
    have hx (i : Fin m) : Measurable (fun z : Z=>z.1.1 i) :=
      (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
    have hy (j : Fin m) : Measurable (fun z : Z=>z.1.2 j) :=
      (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)
    rcases e with ⟨⟨i,j⟩,he⟩
    rcases i with i|i <;> rcases j with j|j
    · by_cases h : i=j
      · subst j
        simp [d99]
      · simpa [d99,h,Function.comp_def] using
          a1 (some _) (some _) (by simp [hx]) (by simp [hy]) _ hv
    · simpa [d99,Function.comp_def] using
        a1 (some _) none (by simp [hx]) (by simp) _ hv
    · simpa [d99,Function.comp_def] using
        a1 none (some _) (by simp) (by simp [hy]) _ hv
    · exact a1 none none (by simp) (by simp) _ hv
  have hAll : MeasurableSet {z : Z | ∀ e,z.2.2 e ∈ d99
      (e97 ∘ z.1.1) (e97 ∘ z.1.2) e.val}:=by
    rw [show {z : Z | ∀ e,z.2.2 e ∈ d99
      (e97 ∘ z.1.1) (e97 ∘ z.1.2) e.val} =
      ⋂ e,{z : Z | z.2.2 e ∈ d99 (e97 ∘ z.1.1) (e97 ∘ z.1.2) e.val} by
        ext z; simp]
    exact MeasurableSet.iInter hE
  exact (hxy hB).inter (hD.inter hAll)
lemma a65 {ι J A : Type*} [Fintype ι] [Fintype J]
    [MeasurableSpace A] [DecidableEq ι] (μ : Measure A) [IsProbabilityMeasure μ] (e : J ↪ ι) :
    MeasurePreserving (fun x : ι → A=>(fun j=>x (e j),fun i : {i // ¬ ∃ j,e j=i}=>x i.val))
      (Measure.pi fun _ : ι=>μ)
      ((Measure.pi fun _ : J=>μ).prod (Measure.infinitePi fun _ : {i // ¬ ∃ j,e j=i}=>μ)):=by
  rw [Measure.infinitePi_eq_pi]
  let R:={i : ι // ∃ j,e j=i}
  let e' : J ≃ R:=Equiv.ofInjective e e.injective
  have hf:=measurePreserving_piEquivPiSubtypeProd (fun _ : ι=>μ) (fun i=>∃ j,e j=i)
  let g (x : R → A) : J → A:=x ∘ e'
  have hg : MeasurePreserving g (Measure.pi fun _ : R=>μ) (Measure.pi fun _ : J=>μ):=by
    convert measurePreserving_piCongrLeft (α:=fun _ : J=>A) (fun _=>μ) e'.symm using 1
    funext x j
    simp [g,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply]
  exact (hg.prod (MeasurePreserving.id _)).comp hf
def a96 {m u : ℕ} (z : d89 m u → Bool × ℝ × ℝ) :
    b56 m u :=
  ((fun i=>(z (e22 i)).2.1,fun i=>(z (e22 i)).2.2),
    (fun i=>(z (e22 i)).1,fun e=>z e.val))
lemma a11 (m u : ℕ) (p : unitInterval) :
    MeasurePreserving (@a96 m u)
      (Measure.pi fun _ : d89 m u=>f24 p) (c57 m u p):=by
  have:=b76
  have : IsProbabilityMeasure (f24 p):=by unfold f24; infer_instance
  let e : Fin m ↪ d89 m u :=
    ⟨e22,fun a b h=>Sum.inl.inj (congrArg Prod.fst h)⟩
  have h₂:=measurePreserving_arrowProdEquivProdArrow Bool (ℝ × ℝ) (Fin m)
    (fun _=>ProbabilityTheory.bernoulliMeasure true false p) (fun _=>f6.prod f6)
  have h₃:=measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin m) (fun _=>f6) (fun _=>f6)
  let A:=Measure.pi fun _ : Fin m=>ProbabilityTheory.bernoulliMeasure true false p
  let B:=(Measure.pi fun _ : Fin m=>f6).prod (Measure.pi fun _ : Fin m=>f6)
  let C:=Measure.pi fun _ : d30 m u=>f24 p
  have h₁ : MeasurePreserving
      (fun x : d89 m u → Bool × ℝ × ℝ =>
        (fun i : Fin m=>x (e22 i),fun i : d30 m u=>x i.val))
      (Measure.pi fun _ : d89 m u=>f24 p)
      ((Measure.pi fun _ : Fin m=>f24 p).prod C):=by
    have heC : C=Measure.infinitePi (fun _ : d30 m u=>f24 p) :=
      (Measure.infinitePi_eq_pi _).symm
    rw [heC]
    exact a65 (f24 p) e
  have hswap : MeasurePreserving (fun z : ((Fin m → Bool) × ((Fin m → ℝ) × (Fin m → ℝ))) ×
      (d30 m u → Bool × ℝ × ℝ)=>(z.1.2,(z.1.1,z.2)))
      ((A.prod B).prod C) (B.prod (A.prod C)):=by
    have h:=(measurePreserving_prodAssoc B A C).comp
      ((Measure.measurePreserving_swap (μ:=A) (ν:=B)).prod (MeasurePreserving.id C))
    exact h
  exact hswap.comp (((MeasurePreserving.id _).prod h₃).prod (MeasurePreserving.id C) |>.comp
    ((h₂.prod (MeasurePreserving.id C)).comp h₁))
lemma a41 {m u : ℕ} (p : unitInterval) (B : Set (ℝ × ℝ))
    (hB : MeasurableSet B) :
    let μ:=Measure.pi (fun _ : Fin m=>f6)
    c57 m u p (b94 B) =
      ENNReal.ofReal (p : ℝ)^m *
        ∫⁻ xy,B.indicator (fun _=>(1 : ENNReal)) (∑ i,xy.1 i,∑ i,xy.2 i) *
          d47 (u:=u) p (e97 ∘ xy.1) (e97 ∘ xy.2)
          ∂μ.prod μ:=by
  classical
  have:=b76
  have : IsProbabilityMeasure (f24 p):=by unfold f24; infer_instance
  let P:=ENNReal.ofReal (p : ℝ)^m
  let A:=f28 p (ι:=Fin m)
  let C:=Measure.pi fun _ : d30 m u=>f24 p
  let μ:=Measure.pi (fun _ : Fin m=>f6)
  let S:=b94 (m:=m) (u:=u) B
  let W (xy : (Fin m → ℝ) × (Fin m → ℝ)) :=
    B.indicator (fun _=>(1 : ENNReal)) (∑ i,xy.1 i,∑ i,xy.2 i) *
      d47 (u:=u) p (e97 ∘ xy.1) (e97 ∘ xy.2)
  have hslice (xy : (Fin m → ℝ) × (Fin m → ℝ)) :
      (A.prod C) (Prod.mk xy ⁻¹' S)=P*W xy:=by
    by_cases h : (∑ i,xy.1 i,∑ i,xy.2 i) ∈ B
    · have he : Prod.mk xy ⁻¹' S =
          d55 Finset.univ ×ˢ
            Set.univ.pi (fun e=>d99 (e97 ∘ xy.1) (e97 ∘ xy.2) e.val):=by
        ext z
        simp [S,b94,h,d55]
      dsimp only [A,C]
      rw [he,Measure.prod_prod,b48,Finset.card_univ,Fintype.card_fin,
        a99]
      simp [P,W,h]
    · have he : Prod.mk xy ⁻¹' S=∅:=by ext z; simp [S,b94,h]
      simp [he,W,h]
  change (μ.prod μ).prod (A.prod C) S=P*∫⁻ z,W z ∂μ.prod μ
  rw [Measure.prod_apply (a7 hB)]
  change (∫⁻ xy,(A.prod C) (Prod.mk xy ⁻¹' S) ∂μ.prod μ)=_
  simp_rw [hslice]
  exact lintegral_const_mul' P W (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
lemma a51 {m u : ℕ} (p : unitInterval) (B : Set (ℝ × ℝ))
    (hB : MeasurableSet B) :
    let μ:=Measure.pi (fun _ : Fin m=>f6)
    c57 m u p (b94 B) ≤ ENNReal.ofReal (p : ℝ)^m *
      ∫⁻ xy,B.indicator (fun _=>(1 : ENNReal)) (∑ i,xy.1 i,∑ i,xy.2 i) *
        ENNReal.ofReal (Real.exp (-(p : ℝ)*((∑ i,xy.1 i)+u)*((∑ i,xy.2 i)+u) +
          (p : ℝ)*∑ i,xy.1 i*xy.2 i)) ∂μ.prod μ:=by
  have:=b76
  rw [a41 p B hB]
  refine mul_le_mul' le_rfl ?_
  apply lintegral_mono_ae
  let μ:=Measure.pi (fun _ : Fin m=>f6)
  filter_upwards [(measurePreserving_fst (μ:=μ) (ν:=μ)).quasiMeasurePreserving.ae
    (c7 m),(measurePreserving_snd (μ:=μ) (ν:=μ)).quasiMeasurePreserving.ae
    (c7 m)] with xy h₁ h₂
  refine mul_le_mul' le_rfl ?_
  have h:=c71 (u:=u) p (e97 ∘ xy.1) (e97 ∘ xy.2)
  simpa only [Function.comp_apply,e19 (h₁ _),e19 (h₂ _)] using h
noncomputable def c18 {n : ℕ} (z : (Fin n × Fin n) → Bool × ℝ × ℝ) :
    Profile n × Admissibility n :=
  (e65 (fun i j=>(z (i,j)).2.1,fun j i=>(z (i,j)).2.2),fun e=>(z e).1)
lemma c2 (n : ℕ) :
    MeasurePreserving (fun x : Fin n × Fin n → ℝ=>fun i j=>x (i,j))
      (Measure.pi fun _ : Fin n × Fin n=>f6) (f11 n):=by
  have:=b76
  refine ⟨(MeasurableEquiv.curry (Fin n) (Fin n) ℝ).measurable,?_⟩
  have h:=Measure.infinitePi_map_curry (fun (_ _ : Fin n)=>f6)
  rw [Measure.infinitePi_eq_pi (ι:=Fin n × Fin n)] at h
  simp_rw [Measure.infinitePi_eq_pi (ι:=Fin n)] at h
  exact h
lemma c39 (n : ℕ) :
    MeasurePreserving (fun x : Fin n × Fin n → ℝ=>fun i=>x i.swap)
      (Measure.pi fun _ : Fin n × Fin n=>f6)
      (Measure.pi fun _ : Fin n × Fin n=>f6):=by
  have:=b76
  refine ⟨measurable_pi_iff.mpr fun _=>measurable_pi_apply _,?_⟩
  have h:=Measure.map_infinitePi_infinitePi_of_inj
    (P:=fun _ : Fin n × Fin n=>f6) Prod.swap_injective
  simpa only [Measure.infinitePi_eq_pi] using h
lemma b95 (n : ℕ) (p : unitInterval) :
    MeasurePreserving
      (fun z : (Fin n × Fin n → Bool × ℝ × ℝ) =>
        ((fun i j=>(z (i,j)).2.1,fun j i=>(z (i,j)).2.2),fun e=>(z e).1))
      (Measure.pi fun _ : Fin n × Fin n=>f24 p)
      (((f11 n).prod (f11 n)).prod (Admissibility.law n p)):=by
  have:=b76
  let I:=Fin n × Fin n
  let A:=Admissibility.law n p
  let R:=f11 n
  have : IsProbabilityMeasure R:=by unfold R f11; infer_instance
  have h₁:=measurePreserving_arrowProdEquivProdArrow Bool (ℝ × ℝ) I
    (fun _=>ProbabilityTheory.bernoulliMeasure true false p) (fun _=>f6.prod f6)
  have h₂:=measurePreserving_arrowProdEquivProdArrow ℝ ℝ I (fun _=>f6) (fun _=>f6)
  have h₃:=(c2 n).prod ((c2 n).comp (c39 n))
  have h₄:=(Measure.measurePreserving_swap (μ:=A) (ν:=R.prod R))
  exact h₄.comp (((MeasurePreserving.id A).prod (h₃.comp h₂)).comp h₁)
set_option maxHeartbeats 800000 in
lemma a40 (n : ℕ) (p : unitInterval) :
    MeasurePreserving (@c18 n)
      (Measure.pi fun _ : Fin n × Fin n=>f24 p) (marketLaw n p):=by
  let R:=f11 n
  let A:=Admissibility.law n p
  have:=b76
  have : IsProbabilityMeasure R:=by unfold R f11; infer_instance
  have h : MeasurePreserving (fun z : ((Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) × Admissibility n =>
      (e65 z.1,z.2)) ((R.prod R).prod A) (marketLaw n p) :=
    ⟨((b3 n).comp measurable_fst).prodMk measurable_snd,e61 n p⟩
  change MeasurePreserving
    ((fun z : ((Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) × Admissibility n =>
        (e65 z.1,z.2)) ∘
      (fun z : (Fin n × Fin n → Bool × ℝ × ℝ) =>
        ((fun i j=>(z (i,j)).2.1,fun j i=>(z (i,j)).2.2),fun e=>(z e).1))) _ _
  exact h.comp (b95 n p)
lemma c22 {n : ℕ} (M : PartialMatching n) :
    let m:=M.pairs.card
    let u:=n-m
    ∃ f g : Fin n ≃ Fin m ⊕ Fin u,∀ a b,
      (a,b) ∈ M.pairs ↔ ∃ i,f a=.inl i ∧ g b=.inl i:=by
  let m:=M.pairs.card
  have hmn : m ≤ n:=by
    simpa [m,Finset.card_image_of_injOn M.left_inj] using Finset.card_le_univ (M.pairs.image Prod.fst)
  let e : Fin m ⊕ Fin (n-m) ≃ Fin n:=finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmn))
  obtain ⟨f,g,i,h⟩:=d32 M
  obtain ⟨τ,hτ⟩:=Equiv.Perm.exists_extending_pair i (fun j=>e (.inl j))
    i.injective (e.injective.comp Sum.inl_injective)
  refine ⟨(f.trans τ).trans e.symm,(g.trans τ).trans e.symm,fun a b=>?_⟩
  rw [h]
  refine exists_congr fun j=>?_
  simp only [Equiv.trans_apply,Equiv.symm_apply_eq,← hτ j,τ.apply_eq_iff_eq]
lemma b70 (n : ℕ) :
    ∀ᵐ z ∂f11 n,(∀ i,Function.Injective (z i)) ∧
      ∀ i j,z i j ∈ Set.Icc (0 : ℝ) 1:=by
  have:=b76
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin n=>f6):=inferInstance
  have h (i : Fin n) : ∀ᵐ z ∂f11 n,∀ j,z i j ∈ Set.Icc (0 : ℝ) 1 :=
    (measurePreserving_eval (fun _ : Fin n=>Measure.pi fun _ : Fin n=>f6)
      i).quasiMeasurePreserving.ae (c7 n)
  filter_upwards [b37 n,ae_all_iff.mpr h] with z ht hb
  exact ⟨ht,hb⟩
lemma b65 (n : ℕ) (p : unitInterval) :
    ∀ᵐ z ∂Measure.pi (fun _ : Fin n × Fin n=>f24 p),
      ((∀ i,Function.Injective fun j=>(z (i,j)).2.1) ∧
        ∀ i j,(z (i,j)).2.1 ∈ Set.Icc (0 : ℝ) 1) ∧
      ((∀ j,Function.Injective fun i=>(z (i,j)).2.2) ∧
        ∀ j i,(z (i,j)).2.2 ∈ Set.Icc (0 : ℝ) 1):=by
  have:=b76
  let R:=f11 n
  let A:=Admissibility.law n p
  have : IsProbabilityMeasure R:=by unfold R f11; infer_instance
  have h₁:=(measurePreserving_fst (μ:=R) (ν:=R)).comp
    (measurePreserving_fst (μ:=R.prod R) (ν:=A))
  have h₂:=(measurePreserving_snd (μ:=R) (ν:=R)).comp
    (measurePreserving_fst (μ:=R.prod R) (ν:=A))
  let h:=b95 n p
  exact Filter.Eventually.and ((h₁.comp h).quasiMeasurePreserving.ae (b70 n))
    ((h₂.comp h).quasiMeasurePreserving.ae (b70 n))
def e13 {n : ℕ} (M : PartialMatching n) (B : Set (ℝ × ℝ)) :
    Set ((Fin n × Fin n) → Bool × ℝ × ℝ) :=
  {z | IsPartialStable (c18 z).1 (c18 z).2 M ∧
    (∑ e ∈ M.pairs,(z e).2.1,∑ e ∈ M.pairs,(z e).2.2) ∈ B}
lemma a68 {n m u : ℕ} (M : PartialMatching n)
    (f g : Fin n ≃ Fin m ⊕ Fin u) (hlabel : ∀ a b,
      (a,b) ∈ M.pairs ↔ ∃ i,f a=.inl i ∧ g b=.inl i)
    (B : Set (ℝ × ℝ)) (z : Fin n × Fin n → Bool × ℝ × ℝ)
    (hX : ∀ i,Function.Injective fun j=>(z (i,j)).2.1)
    (hY : ∀ j,Function.Injective fun i=>(z (i,j)).2.2)
    (hx : ∀ i j,(z (i,j)).2.1 ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ j i,(z (i,j)).2.2 ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ∈ e13 M B) :
    a96 (fun e=>z (f.symm e.1,g.symm e.2)) ∈
      b94 B:=by
  classical
  let a (i : Fin m):=f.symm (.inl i)
  let b (i : Fin m):=g.symm (.inl i)
  let X (i : Fin m):=(z (a i,b i)).2.1
  let Y (i : Fin m):=(z (a i,b i)).2.2
  let P:=(c18 z).1
  let A:=(c18 z).2
  have hM : IsPartialStable P A M:=hz.1
  have hm (i : Fin m) : (a i,b i) ∈ M.pairs :=
    (hlabel _ _).mpr ⟨i,f.apply_symm_apply _,g.apply_symm_apply _⟩
  let em : Fin m ↪ Fin n × Fin n :=
    ⟨fun i=>(a i,b i),fun i j he=>Sum.inl_injective (f.symm.injective (congrArg Prod.fst he))⟩
  have he : M.pairs=Finset.univ.map em:=by
    ext ⟨a',b'⟩
    simp only [Finset.mem_map,Finset.mem_univ,true_and]
    constructor
    · intro h
      obtain ⟨i,hf,hg⟩:=(hlabel a' b').mp h
      exact ⟨i,Prod.ext (f.symm_apply_eq.mpr hf.symm) (g.symm_apply_eq.mpr hg.symm)⟩
    · rintro ⟨i,hi⟩
      exact hi ▸ hm i
  have hXs : (∑ e ∈ M.pairs,(z e).2.1)=∑ i,X i:=by
    rw [he,Finset.sum_map]
    rfl
  have hYs : (∑ e ∈ M.pairs,(z e).2.2)=∑ i,Y i:=by
    rw [he,Finset.sum_map]
    rfl
  have htotal : (∑ i,X i,∑ i,Y i) ∈ B:=by
    rw [← hXs,← hYs]
    exact hz.2
  have hxcmp (i : Fin n) (v w : Fin n) :
      P.manRank i v < P.manRank i w ↔ (z (i,v)).2.1 < (z (i,w)).2.1 :=
    d39 _ (hX i) v w
  have hycmp (j : Fin n) (v w : Fin n) :
      P.womanRank j v < P.womanRank j w ↔ (z (v,j)).2.2 < (z (w,j)).2.2 :=
    d39 _ (hY j) v w
  have hleft {c : Fin m ⊕ Fin u} {j : Fin n} :
      (z (f.symm c,j)).2.1 ∈ d67 (c.elim (fun i=>some (e97 (X i))) (fun _=>none)) →
      ∀ v,(f.symm c,v) ∈ M.pairs → P.manRank (f.symm c) j < P.manRank (f.symm c) v:=by
    intro hs v hv
    obtain ⟨i,hi,hv'⟩:=(hlabel _ _).mp hv
    rw [f.apply_symm_apply] at hi
    subst c
    change (z (a i,j)).2.1 < (e97 (X i) : ℝ) at hs
    rw [e19 (hx (a i) (b i))] at hs
    have heq : v=b i:=by symm; exact g.symm_apply_eq.mpr hv'.symm
    rw [heq]
    exact (hxcmp _ j _).mpr hs
  have hright {c : Fin m ⊕ Fin u} {i : Fin n} :
      (z (i,g.symm c)).2.2 ∈ d67 (c.elim (fun j=>some (e97 (Y j))) (fun _=>none)) →
      ∀ v,(v,g.symm c) ∈ M.pairs → P.womanRank (g.symm c) i < P.womanRank (g.symm c) v:=by
    intro hs v hv
    obtain ⟨j,hv',hj⟩:=(hlabel _ _).mp hv
    rw [g.apply_symm_apply] at hj
    subst c
    change (z (i,b j)).2.2 < (e97 (Y j) : ℝ) at hs
    rw [e19 (hy (b j) (a j))] at hs
    have heq : v=a j:=by symm; exact f.symm_apply_eq.mpr hv'.symm
    rw [heq]
    exact (hycmp _ i _).mpr hs
  refine ⟨htotal,fun i=>hM.1 _ (hm i),?_⟩
  rintro ⟨⟨c,d⟩,hnd⟩
  have hset : d99 (e97 ∘ X) (e97 ∘ Y) (c,d) =
      d83 (c.elim (fun i=>some (e97 (X i))) (fun _=>none))
        (d.elim (fun j=>some (e97 (Y j))) (fun _=>none)):=by
    rcases c with i|i <;> rcases d with j|j <;> simp [d99,Function.comp_def]
    intro h
    subst j
    exact (hnd ⟨i,rfl⟩).elim
  change z (f.symm c,g.symm d) ∈ d99 (e97 ∘ X) (e97 ∘ Y) (c,d)
  rw [hset]
  rintro ⟨ha,hx',hy'⟩
  exact hM.2 _ _ ⟨ha,hleft hx',hright hy'⟩
lemma a19 {n : ℕ} (p : unitInterval) (M : PartialMatching n)
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
    (Measure.pi fun _ : Fin n × Fin n=>f24 p) (e13 M B) ≤
      c57 M.pairs.card (n-M.pairs.card) p (b94 B):=by
  have:=b76
  have : IsProbabilityMeasure (f24 p):=by unfold f24; infer_instance
  let m:=M.pairs.card
  let u:=n-m
  obtain ⟨f,g,hlabels⟩:=c22 M
  let e : (Fin n × Fin n) ≃ d89 m u:=f.prodCongr g
  let G (z : (Fin n × Fin n) → Bool × ℝ × ℝ) (i : d89 m u) :=
    z (f.symm i.1,g.symm i.2)
  have hG : MeasurePreserving G
      (Measure.pi fun _ : Fin n × Fin n=>f24 p)
      (Measure.pi fun _ : d89 m u=>f24 p):=by
    convert measurePreserving_piCongrLeft (α:=fun _ : d89 m u=>Bool × ℝ × ℝ)
      (fun _=>f24 p) e using 1
    funext z i
    have hh:=(MeasurableEquiv.piCongrLeft_apply_apply
      (β:=fun _=>Bool × ℝ × ℝ) e z (e.symm i)).symm
    rw [e.apply_symm_apply] at hh
    rcases i with ⟨i,j⟩
    simpa [G,e] using hh
  let F:=@a96 m u ∘ G
  have hF:=(a11 m u p).comp hG
  have h:=a7 (m:=m) (u:=u) hB
  rw [← hF.measure_preimage h.nullMeasurableSet]
  apply measure_mono_ae
  filter_upwards [b65 n p] with z hZ hz
  exact a68 M f g hlabels B z hZ.1.1 hZ.2.1 hZ.1.2 hZ.2.2 hz
noncomputable def d12 (d u : ℕ) (p : unitInterval) (B : Set (ℝ × ℝ)) : ENNReal :=
  ∫⁻ a in Set.Ioc 0 ((d : ℝ)+1),∫⁻ b in Set.Ioc 0 ((d : ℝ)+1),
    B.indicator (fun _=>(1 : ENNReal)) (a,b)*d69 (d+1) u p a b *
      (ENNReal.ofReal (a^d/(d.factorial : ℝ))*e85 d a) *
      (ENNReal.ofReal (b^d/(d.factorial : ℝ))*e85 d b)
lemma a10 (p : unitInterval) (d u : ℕ)
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
    c57 (d+1) u p (b94 B) ≤
      ENNReal.ofReal (p : ℝ)^(d+1)*d12 d u p B:=by
  refine (a51 p B hB).trans ?_
  refine (mul_le_mul' le_rfl (a0 (by omega) u p B hB)).trans_eq ?_
  congr 1
  let f (z : ℝ × ℝ):=B.indicator (fun _=>(1 : ENNReal)) z*d69 (d+1) u p z.1 z.2
  have hf : Measurable f:=by
    refine (measurable_const.indicator hB).mul ?_
    unfold d69
    fun_prop
  exact a85 d f hf
lemma c58 (p : unitInterval) (n d : ℕ) (hn : d+1 ≤ n)
    [Fintype (PartialMatching n)]
    [DecidablePred (fun M : PartialMatching n=>M.pairs.card=d+1)]
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
    (∑ M : {M : PartialMatching n // M.pairs.card=d+1},
      (Measure.pi fun _ : Fin n × Fin n=>f24 p) (e13 M B)) ≤
      ((n.choose (n-(d+1)) : ENNReal)^2*((d+1).factorial : ENNReal)) *
        (ENNReal.ofReal (p : ℝ)^(d+1)*d12 d (n-(d+1)) p B):=by
  classical
  let C:=ENNReal.ofReal (p : ℝ)^(d+1)*d12 d (n-(d+1)) p B
  calc
    _ ≤ ∑ _M : {M : PartialMatching n // M.pairs.card=d+1},C:=by
      apply Finset.sum_le_sum
      intro M _
      have h:=a19 p M.val B hB
      rw [M.2] at h
      exact h.trans (a10 p d (n-(d+1)) B hB)
    _=_:=by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,d92,
        Nat.choose_symm hn,pow_two,Nat.cast_mul,Nat.cast_mul]
lemma c52 (d : ℕ) (T : ℝ) : e85 d T ≤ 1:=by
  by_cases hT : T=0
  · simp [e85,hT]
  · rw [e85,if_neg hT]
    exact (ENNReal.div_le_div_right (measure_mono (c9 d T)) _).trans ENNReal.div_self_le_one
lemma e75 {x u : ℝ} (hx : 0 < x) (hu : 0 ≤ u) (d : ℕ) :
    x^d ≤ (x+u)^d*Real.exp (-(d : ℝ)*u/(x+u)):=by
  let A:=x+u
  have hA : 0 < A:=add_pos_of_pos_of_nonneg hx hu
  have he : x=A*(1-u/A):=by dsimp [A] at *; field_simp; ring
  have hsub : 0 ≤ 1-u/A:=sub_nonneg.mpr ((div_le_one hA).mpr (by dsimp [A]; linarith))
  have hexp : 1-u/A ≤ Real.exp (-(u/A)):=by linarith [Real.add_one_le_exp (-(u/A))]
  calc
    _=A^d*(1-u/A)^d:=by rw [← mul_pow,← he]
    _ ≤ A^d*(Real.exp (-(u/A)))^d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsub hexp _) (pow_nonneg hA.le _)
    _=_:=by
      rw [← Real.exp_nat_mul]
      congr 2
      ring
lemma c8 {A B p : ℝ} (hA : 0 < A) (hB : 0 < B) (hp : 0 < p) :
    2*Real.sqrt (p/(p*A*B)) ≤ (1/A)+(1/B):=by
  have hAB : 0 < A*B:=mul_pos hA hB
  have he : p/(p*A*B)=(A*B)⁻¹:=by field_simp
  have hs : 0 < Real.sqrt (A*B):=Real.sqrt_pos.mpr hAB
  have hA':=Real.sq_sqrt hA.le
  have hB':=Real.sq_sqrt hB.le
  have hamb : 2*Real.sqrt (A*B) ≤ A+B:=by
    rw [Real.sqrt_mul hA.le B]
    nlinarith only [sq_nonneg (Real.sqrt A - Real.sqrt B),hA',hB']
  rw [he,Real.sqrt_inv]
  have he₂ : (1/A)+(1/B)=(A+B)/(A*B):=by field_simp; ring
  rw [he₂]
  apply (le_div_iff₀ hAB).2
  rw [show 2*(Real.sqrt (A*B))⁻¹*(A*B)=2*Real.sqrt (A*B) by
    have h:=Real.sq_sqrt hAB.le
    field_simp
    nlinarith only [h]]
  exact hamb
lemma c44 {x y u p : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 ≤ u) (hp : 0 < p) (d : ℕ) :
    x^d*y^d ≤ ((x+u)*(y+u))^d *
      Real.exp (-2*(d : ℝ)*u*Real.sqrt (p/(p*(x+u)*(y+u)))):=by
  let A:=x+u
  let B:=y+u
  have hA : 0 < A:=add_pos_of_pos_of_nonneg hx hu
  have hB : 0 < B:=add_pos_of_pos_of_nonneg hy hu
  have he:=c8 hA hB hp
  calc
    _ ≤ (A^d*Real.exp (-(d : ℝ)*u/A))*(B^d*Real.exp (-(d : ℝ)*u/B)) :=
      mul_le_mul (e75 hx hu d) (e75 hy hu d) (pow_nonneg hy.le _)
        (mul_nonneg (pow_nonneg hA.le _) (Real.exp_nonneg _))
    _=(A*B)^d*Real.exp (-(d : ℝ)*u/A+-(d : ℝ)*u/B):=by
      rw [mul_pow,Real.exp_add]
      ring
    _ ≤ _:=by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have h:=mul_le_mul_of_nonpos_left he (show -(d : ℝ)*u ≤ 0 by
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) hu)
      change -(d : ℝ)*u/A+ -(d : ℝ)*u/B ≤ -2*(d : ℝ)*u*Real.sqrt (p/(p*A*B))
      exact (show _ ≤ _ from (by simpa only [mul_add,mul_one_div] using h)).trans_eq (by ring)
lemma d22 {x y u p : ℝ} {m : ℕ} (hm : 0 < m) (hx : 0 < x) (hy : 0 < y)
    (hu : 0 ≤ u) (hp : 0 ≤ p) :
    -(p*x*y)+(Real.exp 1-1)*p*x*y/m-p*u*(x+y)-p*u^2 ≤
      -(p*(x+u)*(y+u))+(Real.exp 1-1)*(p*(x+u)*(y+u))/m:=by
  have hxy:=mul_le_mul (show x ≤ x+u by linarith) (show y ≤ y+u by linarith)
    hy.le (by positivity : 0 ≤ x+u)
  have he : 0 ≤ (Real.exp 1-1):=sub_nonneg.mpr (Real.one_le_exp (by norm_num))
  have h:=div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hxy (mul_nonneg he hp)) (by positivity : (0 : ℝ) ≤ m)
  calc
    _=-(p*(x+u)*(y+u))+(Real.exp 1-1)*p*(x*y)/m:=by ring
    _ ≤ -(p*(x+u)*(y+u))+(Real.exp 1-1)*p*((x+u)*(y+u))/m:=add_le_add_right h _
    _=_:=by ring
lemma b5 (t u : ℝ) (f : ℝ → ENNReal) (hf : Measurable f) :
    (∫⁻ x in Set.Ioc 0 t,f (x+u))=∫⁻ x in Set.Ioc u (t+u),f x:=by
  have he : (fun x : ℝ=>x+u) ⁻¹' Set.Ioc u (t+u)=Set.Ioc 0 t:=by
    ext x
    simp
  rw [← he]
  exact (measurePreserving_add_right (volume : Measure ℝ) u).setLIntegral_comp_preimage measurableSet_Ioc hf
lemma a91 (t u : ℝ) (f : ℝ × ℝ → ENNReal) (hf : Measurable f) :
    (∫⁻ a in Set.Ioc 0 t,∫⁻ b in Set.Ioc 0 t,f (a+u,b+u)) =
      ∫⁻ a in Set.Ioc u (t+u),∫⁻ b in Set.Ioc u (t+u),f (a,b):=by
  have hh (a : ℝ) : Measurable (fun b=>f (a,b)):=hf.comp (measurable_const.prodMk measurable_id)
  simp_rw [b5 t u _ (hh _)]
  exact b5 t u _ hf.lintegral_prod_right'
noncomputable def e69 (d u : ℕ) (p : unitInterval) (E : Set ℝ) (z : ℝ) : ENNReal :=
  E.indicator (fun _=>(1 : ENNReal)) z *
    ENNReal.ofReal (Real.exp (-z+(Real.exp 1-1)*z/(d+1))) *
    ENNReal.ofReal (Real.exp (-2*(d : ℝ)*u*Real.sqrt ((p : ℝ)/z)))
lemma b46 (d u : ℕ) (p : unitInterval) (E : Set ℝ) (hE : MeasurableSet E) :
    Measurable (e69 d u p E):=by
  unfold e69
  exact ((measurable_const.indicator hE).mul (by fun_prop)).mul (by fun_prop)
lemma b84 (d u : ℕ) (p : unitInterval) (hp : 0 < (p : ℝ))
    (E : Set ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    {z : ℝ × ℝ | (p : ℝ)*(z.1+u)*(z.2+u) ∈ E}.indicator (fun _=>(1 : ENNReal)) (x,y) *
      d69 (d+1) u p x y *
        (ENNReal.ofReal (x^d/(d.factorial : ℝ))*e85 d x) *
        (ENNReal.ofReal (y^d/(d.factorial : ℝ))*e85 d y) ≤
      ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2) *
        (ENNReal.ofReal (((x+u)*(y+u))^d)*e69 d u p E ((p : ℝ)*(x+u)*(y+u))):=by
  let A:=x+(u : ℝ)
  let B:=y+(u : ℝ)
  let z:=(p : ℝ)*A*B
  have ha : 0 < A:=by dsimp [A]; positivity
  have hb : 0 < B:=by dsimp [B]; positivity
  by_cases hE : z ∈ E
  · have he : (x,y) ∈ {z : ℝ × ℝ | (p : ℝ)*(z.1+u)*(z.2+u) ∈ E}:=hE
    rw [Set.indicator_of_mem he,one_mul]
    unfold e69
    rw [Set.indicator_of_mem hE,one_mul]
    have hxcap:=mul_le_of_le_one_right' (c52 d x)
      (a:=ENNReal.ofReal (x^d/(d.factorial : ℝ)))
    have hycap:=mul_le_of_le_one_right' (c52 d y)
      (a:=ENNReal.ofReal (y^d/(d.factorial : ℝ)))
    have hW : d69 (d+1) u p x y ≤
        ENNReal.ofReal (Real.exp (-z+(Real.exp 1-1)*z/(d+1))):=by
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      simpa only [Nat.cast_add,Nat.cast_one,z,A,B,neg_mul] using
        (d22 (m:=d+1) (u:=(u : ℝ)) (p:=(p : ℝ)) (by omega) hx hy (by positivity) hp.le)
    refine (mul_le_mul' (mul_le_mul' hW hxcap) hycap).trans ?_
    have hpow : x^d/(d.factorial : ℝ)*(y^d/(d.factorial : ℝ)) ≤
        (d.factorial : ℝ)⁻¹^2*((A*B)^d*Real.exp (-2*(d : ℝ)*u*Real.sqrt ((p : ℝ)/z))):=by
      calc
        _=(d.factorial : ℝ)⁻¹^2*(x^d*y^d):=by ring
        _ ≤ _:=mul_le_mul_of_nonneg_left (c44 hx hy (by positivity) hp d) (by positivity)
    have h:=ENNReal.ofReal_le_ofReal hpow
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ x^d/(d.factorial : ℝ)),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (d.factorial : ℝ)⁻¹^2),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (A*B)^d)] at h
    calc
      _=ENNReal.ofReal (Real.exp (-z+(Real.exp 1-1)*z/(d+1))) *
          (ENNReal.ofReal (x^d/(d.factorial : ℝ))*ENNReal.ofReal (y^d/(d.factorial : ℝ))):=by
        ac_rfl
      _ ≤ ENNReal.ofReal (Real.exp (-z+(Real.exp 1-1)*z/(d+1))) *
          (ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2) *
            (ENNReal.ofReal ((A*B)^d)*ENNReal.ofReal (Real.exp (-2*(d : ℝ)*u*Real.sqrt ((p : ℝ)/z))))) :=
        mul_le_mul' le_rfl h
      _=_:=by dsimp only [A,B,z]; ac_rfl
  · have he : (x,y) ∉ {z : ℝ × ℝ | (p : ℝ)*(z.1+u)*(z.2+u) ∈ E}:=hE
    rw [Set.indicator_of_notMem he,zero_mul,zero_mul,zero_mul]
    exact bot_le
lemma b57 (p : unitInterval) (hp : 0 < (p : ℝ))
    (d u n : ℕ) (hn : d+1+u=n) (E : Set ℝ) (hE : MeasurableSet E) :
    d12 d u p {xy | (p : ℝ)*(xy.1+u)*(xy.2+u) ∈ E} ≤
      ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2) *
        (∫⁻ z in Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2),
          ENNReal.ofReal ((p : ℝ)⁻¹^(d+1)*z^d)*e69 d u p E z *
            ENNReal.ofReal (Real.log ((p : ℝ)*(n : ℝ)^2/z))):=by
  let t:=(d : ℝ)+1
  let C:=ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2)
  let F (a b : ℝ):=ENNReal.ofReal ((a*b)^d)*e69 d u p E ((p : ℝ)*a*b)
  have hF : Measurable (Function.uncurry F):=by
    apply Measurable.mul
    · exact ((measurable_fst.mul measurable_snd).pow_const _).ennreal_ofReal
    · exact (b46 d u p E hE).comp ((measurable_fst.const_mul _).mul measurable_snd)
  have ht : t+(u : ℝ)=n:=by
    dsimp [t]
    exact_mod_cast hn
  have hn' : (0 : ℝ) < n:=by exact_mod_cast (show 0 < n by omega)
  have hsub : Set.Ioc (u : ℝ) (t+u) ⊆ Set.Ioc (0 : ℝ) n:=by
    rw [ht]
    exact Set.Ioc_subset_Ioc_left (by positivity)
  have hCt : C ≠ ⊤:=ENNReal.ofReal_ne_top
  calc
    _ ≤ ∫⁻ a in Set.Ioc 0 t,∫⁻ b in Set.Ioc 0 t,C*F (a+u) (b+u):=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with b hb
      exact b84 d u p hp E ha.1 hb.1
    _=C*(∫⁻ a in Set.Ioc 0 t,∫⁻ b in Set.Ioc 0 t,F (a+u) (b+u)):=by
      simp_rw [lintegral_const_mul' C _ hCt]
    _=C*(∫⁻ a in Set.Ioc (u : ℝ) (t+u),∫⁻ b in Set.Ioc (u : ℝ) (t+u),F a b):=by
      exact congrArg (C*·) (a91 t u (Function.uncurry F) hF)
    _ ≤ C*(∫⁻ a in Set.Ioc 0 (n : ℝ),∫⁻ b in Set.Ioc 0 (n : ℝ),F a b) :=
      mul_le_mul' le_rfl ((lintegral_mono_set hsub).trans (lintegral_mono fun _=>lintegral_mono_set hsub))
    _=_:=by exact congrArg (C*·) (d25 d hp hn' _
      (b46 d u p E hE))
noncomputable def d49 (d u n : ℕ) (p : unitInterval) (E : Set ℝ) : ENNReal :=
  ∫⁻ z in E ∩ Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2),
    e9 (p:=(p : ℝ)) (d+1) n z *
      ENNReal.ofReal (Real.exp (-2*(d : ℝ)*u*Real.sqrt ((p : ℝ)/z)))
lemma b14 (p : unitInterval) (hp : 0 < (p : ℝ)) (d u n : ℕ)
    (E : Set ℝ) {z : ℝ} (hz : z ∈ Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2)) :
    (ENNReal.ofReal (p : ℝ)^(d+1)*ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2)) *
      (ENNReal.ofReal ((p : ℝ)⁻¹^(d+1)*z^d)*e69 d u p E z *
        ENNReal.ofReal (Real.log ((p : ℝ)*(n : ℝ)^2/z))) =
      ENNReal.ofReal ((d.factorial : ℝ)⁻¹) *
        E.indicator (fun t=>e9 (p:=(p : ℝ)) (d+1) n t *
          ENNReal.ofReal (Real.exp (-2*(d : ℝ)*u*Real.sqrt ((p : ℝ)/t)))) z:=by
  let s : ℝ:=d.factorial
  let R:=(p : ℝ)*(n : ℝ)^2/z
  have hR : 0 ≤ Real.log R:=Real.log_nonneg ((le_div_iff₀ hz.1).mpr
    (by simpa using hz.2))
  have h₁ : ENNReal.ofReal (p : ℝ)^(d+1)*ENNReal.ofReal (s⁻¹^2) *
      ENNReal.ofReal ((p : ℝ)⁻¹^(d+1)*z^d) =
      ENNReal.ofReal s⁻¹*ENNReal.ofReal (z^d/s):=by
    rw [← ENNReal.ofReal_pow hp.le,← ENNReal.ofReal_mul (pow_nonneg hp.le _),
      ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hp.le _) (sq_nonneg _)),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ s⁻¹)]
    congr 1
    have h : (p : ℝ)^(d+1)*(p : ℝ)⁻¹^(d+1)=1:=by rw [← mul_pow,mul_inv_cancel₀ hp.ne',one_pow]
    calc
      _=((p : ℝ)^(d+1)*(p : ℝ)⁻¹^(d+1))*(s⁻¹^2*z^d):=by ring
      _=_:=by rw [h]; ring
  have h₂ : ENNReal.ofReal (z^d/s)*ENNReal.ofReal (Real.exp (-z+(Real.exp 1-1)*z/(d+1))) *
      ENNReal.ofReal (Real.log R)=e9 (p:=(p : ℝ)) (d+1) n z:=by
    have hz₀ : 0 ≤ z^d/s:=div_nonneg (pow_nonneg hz.1.le _) (by positivity)
    rw [← ENNReal.ofReal_mul hz₀,← ENNReal.ofReal_mul (mul_nonneg hz₀ (Real.exp_nonneg _))]
    unfold e9 e38
    rw [Nat.add_sub_cancel,Real.exp_add]
    congr 1
    dsimp [R,s]
    push_cast
    ring
  by_cases hE : z ∈ E
  · unfold e69
    rw [Set.indicator_of_mem hE,Set.indicator_of_mem hE,one_mul]
    calc
      _=(ENNReal.ofReal (p : ℝ)^(d+1)*ENNReal.ofReal (s⁻¹^2) *
          ENNReal.ofReal ((p : ℝ)⁻¹^(d+1)*z^d)) *
        (ENNReal.ofReal (Real.exp (-z+(Real.exp 1-1)*z/(d+1))) *
          ENNReal.ofReal (Real.log R)) *
        ENNReal.ofReal (Real.exp (-2*(d : ℝ)*u*Real.sqrt ((p : ℝ)/z))):=by dsimp [s,R]; ac_rfl
      _=_:=by rw [h₁]; rw [← h₂]; dsimp [s]; ac_rfl
  · simp [e69,Set.indicator_of_notMem hE]
lemma a21 (p : unitInterval) (hp : 0 < (p : ℝ))
    (d u n : ℕ) (hn : d+1+u=n) (E : Set ℝ) (hE : MeasurableSet E) :
    ENNReal.ofReal (p : ℝ)^(d+1) *
      d12 d u p {xy | (p : ℝ)*(xy.1+u)*(xy.2+u) ∈ E} ≤
        ENNReal.ofReal ((d.factorial : ℝ)⁻¹)*d49 d u n p E:=by
  refine (mul_le_mul' le_rfl (b57 p hp d u n hn E hE)).trans_eq ?_
  let C:=ENNReal.ofReal (p : ℝ)^(d+1)*ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2)
  have hC : C ≠ ⊤:=ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  rw [← mul_assoc,← lintegral_const_mul' C _ hC]
  unfold d49
  rw [← Measure.restrict_restrict hE,← lintegral_indicator hE,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_congr_fun measurableSet_Ioc fun z hz =>
    b14 p hp d u n E hz
lemma d43 (p : unitInterval) (hp : 0 < (p : ℝ)) (n d : ℕ) (hn : d+1 ≤ n)
    [Fintype (PartialMatching n)]
    [DecidablePred (fun M : PartialMatching n=>M.pairs.card=d+1)]
    (E : Set ℝ) (hE : MeasurableSet E) :
    let u:=n-(d+1)
    (∑ M : {M : PartialMatching n // M.pairs.card=d+1},
      (Measure.pi fun _ : Fin n × Fin n=>f24 p)
        (e13 M {xy | (p : ℝ)*(xy.1+u)*(xy.2+u) ∈ E})) ≤
      ((n.choose u : ENNReal)^2*((d+1 : ℕ) : ENNReal))*d49 d u n p E:=by
  let u:=n-(d+1)
  let B : Set (ℝ × ℝ):={xy | (p : ℝ)*(xy.1+u)*(xy.2+u) ∈ E}
  have hB : MeasurableSet B :=
    (show Measurable (fun xy : ℝ × ℝ=>(p : ℝ)*(xy.1+u)*(xy.2+u)) by fun_prop) hE
  have hu : d+1+u=n:=Nat.add_sub_of_le hn
  refine (c58 p n d hn B hB).trans ?_
  refine (mul_le_mul' le_rfl (a21 p hp d u n hu E hE)).trans_eq ?_
  have h : ((d+1).factorial : ENNReal)*ENNReal.ofReal ((d.factorial : ℝ)⁻¹) =
      ((d+1 : ℕ) : ENNReal):=by
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_natCast]
    congr 1
    rw [Nat.factorial_succ,Nat.cast_mul,mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
  change ((n.choose u : ENNReal)^2*((d+1).factorial : ENNReal)) *
      (ENNReal.ofReal ((d.factorial : ℝ)⁻¹)*d49 d u n p E)=_
  rw [mul_assoc,← mul_assoc (((d+1).factorial : ENNReal)),h,← mul_assoc]
lemma a37 (d u n : ℕ) (p : unitInterval) (E : Set ℝ) :
    d49 d u n p E ≤
      ∫⁻ z in E ∩ Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2),
        e9 (p:=(p : ℝ)) (d+1) n z:=by
  apply lintegral_mono
  intro z
  apply mul_le_of_le_one_right'
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  have hp : 0 ≤ (2 : ℝ)*d*u*Real.sqrt ((p : ℝ)/z):=by positivity
  linarith
lemma d34 {n : ℕ} (M : PartialMatching n) : M.pairs.card ≤ n:=by
  simpa [Finset.card_image_of_injOn M.left_inj] using Finset.card_le_univ (M.pairs.image Prod.fst)
lemma a75 (a : ℝ) (ha : 0 < a) :
    ∃ ρ > 0,∀ (n u : ℕ),0 < n → u ≤ n → (u : ℝ)/n ≤ ρ →
      (n.choose u : ℝ)^2 ≤ Real.exp (a*n):=by
  let g:=fun v : ℝ=>2*(v - v*Real.log v)
  have hg : Continuous g :=
    continuous_const.mul (continuous_id.sub Real.continuous_mul_log)
  have hg0 : g 0=0:=by simp [g]
  obtain ⟨ε,hε,hεg⟩:=Metric.continuousAt_iff.mp hg.continuousAt a ha
  refine ⟨ε/2,by positivity,?_⟩
  intro n u hn hu hsmall
  by_cases h0 : u=0
  · subst u
    simp [Real.one_le_exp (show 0 ≤ a*(n : ℝ) by positivity)]
  have hn' : 0 < (n : ℝ):=by exact_mod_cast hn
  have hu' : 0 < (u : ℝ):=by exact_mod_cast (Nat.pos_of_ne_zero h0)
  let v:=(u : ℝ) / n
  have hv : 0 < v:=div_pos hu' hn'
  have hvsmall : dist v 0 < ε:=by
    rw [Real.dist_eq,sub_zero,abs_of_pos hv]
    exact hsmall.trans_lt (by linarith)
  have hgsmall:=hεg hvsmall
  rw [Real.dist_eq,hg0,sub_zero] at hgsmall
  have hglt:=(abs_lt.mp hgsmall).2
  have hlog : Real.log (Real.exp 1*(n : ℝ) / u)=1 - Real.log v:=by
    rw [show Real.exp 1*(n : ℝ) / u=Real.exp 1 / v by dsimp [v]; field_simp,
      Real.log_div (Real.exp_ne_zero _) hv.ne',Real.log_exp]
  have hb' : 0 < Real.exp 1*(n : ℝ) / u:=by positivity
  calc
    (n.choose u : ℝ)^2 ≤ ((Real.exp 1*(n : ℝ) / u)^u)^2 :=
      pow_le_pow_left₀ (by positivity) (c65 n u (Nat.pos_of_ne_zero h0) hu) _
    _=Real.exp (g v*n):=by
      rw [← Real.exp_log hb',← Real.exp_nat_mul,← Real.exp_nat_mul,hlog]
      congr 1
      dsimp [g,v]
      field_simp
    _ ≤ _:=Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hglt.le hn'.le)
noncomputable def d23 (p : unitInterval) (n m : ℕ) (E : Set ℝ) : ENNReal:=by
  classical
  have : Finite (PartialMatching n):=(e66 n p 0).2.1
  letI : Fintype (PartialMatching n):=Fintype.ofFinite _
  exact ∑ M : {M : PartialMatching n // M.pairs.card=m},
    (Measure.pi fun _ : Fin n × Fin n=>f24 p)
      (e13 M {xy | (p : ℝ)*(xy.1+(n-m : ℕ))*(xy.2+(n-m : ℕ)) ∈ E})
lemma b38 (p : unitInterval) (hp : 0 < (p : ℝ)) {n m : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) (E : Set ℝ) (hE : MeasurableSet E) :
    d23 p n m E ≤ ((n.choose (n-m) : ENNReal)^2*(m : ENNReal)) *
      (∫⁻ z in E ∩ Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2),
        e9 (p:=(p : ℝ)) m n z):=by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hm.ne'
  classical
  have : Finite (PartialMatching n):=(e66 n p 0).2.1
  letI : Fintype (PartialMatching n):=Fintype.ofFinite _
  exact (d43 p hp n d hmn E hE).trans
    (mul_le_mul' le_rfl (a37 d (n-(d+1)) n p E))
lemma a35 (a : ℝ) (ha : 0 < a) (k : ℕ) :
    Tendsto (fun n : ℕ=>(n : ℝ)^k*Real.exp (-a*(n : ℝ))) atTop (𝓝 0):=by
  have ht : Tendsto (fun n : ℕ=>a*(n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop ha
  have h:=((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp ht).const_mul ((a⁻¹)^k)
  simp only [mul_zero] at h
  refine h.congr fun n=>?_
  simp only [Function.comp_apply,mul_pow,← neg_mul]
  rw [← mul_assoc,← mul_assoc,← mul_pow,inv_mul_cancel₀ ha.ne',one_pow,one_mul]
abbrev d51 (n : ℕ):=(Fin n × Fin n) → Bool × ℝ × ℝ
noncomputable def e45 (n : ℕ) (p : unitInterval) : Measure (d51 n) :=
  Measure.pi fun _ : Fin n × Fin n=>f24 p
noncomputable def d13 (n : ℕ) (p : unitInterval) : Set (d51 n) :=
  c18 ⁻¹' e15
    ((n : ℝ)*((p : ℝ)*n)^(-(1/4 : ℝ)))
lemma c37 {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    (p : ∀ i,unitInterval)
    (hc : Tendsto (fun i=>(p i : ℝ)*(ns i : ℝ)) atTop atTop) :
    Tendsto (fun i=>e45 (ns i) (p i) (d13 (ns i) (p i))) atTop (𝓝 0):=by
  refine (d48 hns p hc).congr fun i=>?_
  symm
  exact (a40 (ns i) (p i)).measure_preimage
    MeasurableSet.of_discrete.nullMeasurableSet
noncomputable def e23 (n : ℕ) (p : unitInterval) : Finset ℕ :=
  (Finset.range (n+1)).filter fun m=>0 < m ∧ n ≤ 2*m ∧
    ((n-m : ℕ) : ℝ) ≤ (n : ℝ)*((p : ℝ)*n)^(-(1/4 : ℝ))
def d41 (m : ℕ) (θ : ℝ) : Set ℝ :=
  {z | (1+θ)*(m : ℝ) < z ∨ z < (1-θ)*(m : ℝ)}
def c6 (n : ℕ) (p : unitInterval) (θ : ℝ) : Set (d51 n) :=
  ⋃ m : ℕ,⋃ M : {M : PartialMatching n // M.pairs.card=m},
    e13 M.val {xy | (p : ℝ)*(xy.1+(n-m : ℕ))*(xy.2+(n-m : ℕ)) ∈ d41 m θ}
lemma c90 (n m : ℕ) (p : unitInterval) (E : Set ℝ) :
    e45 n p (⋃ M : {M : PartialMatching n // M.pairs.card=m},
      e13 M.val {xy | (p : ℝ)*(xy.1+(n-m : ℕ))*(xy.2+(n-m : ℕ)) ∈ E}) ≤
      d23 p n m E:=by
  classical
  have : Finite (PartialMatching n):=(e66 n p 0).2.1
  letI : Fintype (PartialMatching n):=Fintype.ofFinite _
  exact measure_iUnion_fintype_le _ _
lemma a84 {n : ℕ} (hn : 0 < n) (p : unitInterval) (θ : ℝ)
    (hh : ∀ M : PartialMatching n,
      ((n-M.pairs.card : ℕ) : ℝ) ≤ (n : ℝ)*((p : ℝ)*n)^(-(1/4 : ℝ)) →
        n ≤ 2*M.pairs.card) :
    c6 n p θ ⊆
      d13 n p ∪ ⋃ m ∈ e23 n p,
        ⋃ M : {M : PartialMatching n // M.pairs.card=m},
          e13 M.val {xy | (p : ℝ)*(xy.1+(n-m : ℕ))*(xy.2+(n-m : ℕ)) ∈ d41 m θ}:=by
  intro z hz
  obtain ⟨m,hz'⟩:=Set.mem_iUnion.mp hz
  obtain ⟨M,hM⟩:=Set.mem_iUnion.mp hz'
  by_cases h : z ∈ d13 n p
  · exact Or.inl h
  · have hu : ((n-M.val.pairs.card : ℕ) : ℝ) ≤ (n : ℝ)*((p : ℝ)*n)^(-(1/4 : ℝ)):=by
      by_contra! ha
      exact h ⟨M.val,hM.1,ha⟩
    have hm:=hh M.val hu
    have hm_le:=d34 M.val
    rw [M.2] at hu hm hm_le
    have hwin : m ∈ e23 n p:=Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),by omega,hm,hu⟩
    exact Or.inr (Set.mem_iUnion.mpr ⟨m,Set.mem_iUnion.mpr
      ⟨hwin,Set.mem_iUnion.mpr ⟨M,hM⟩⟩⟩)
lemma b8 {n : ℕ} (hn : 0 < n) (p : unitInterval) (θ : ℝ)
    (hh : ∀ M : PartialMatching n,
      ((n-M.pairs.card : ℕ) : ℝ) ≤ (n : ℝ)*((p : ℝ)*n)^(-(1/4 : ℝ)) →
        n ≤ 2*M.pairs.card) :
    e45 n p (c6 n p θ) ≤
      e45 n p (d13 n p) +
        ∑ m ∈ e23 n p,d23 p n m (d41 m θ):=by
  let V (m : ℕ):=⋃ M : {M : PartialMatching n // M.pairs.card=m},
    e13 M.val {xy | (p : ℝ)*(xy.1+(n-m : ℕ))*(xy.2+(n-m : ℕ)) ∈ d41 m θ}
  let μ:=e45 n p
  calc
    _ ≤ μ (d13 n p ∪ ⋃ m ∈ e23 n p,V m) :=
      measure_mono (a84 hn p θ hh)
    _ ≤ μ (d13 n p)+μ (⋃ m ∈ e23 n p,V m):=measure_union_le _ _
    _ ≤ _:=add_le_add_right
      ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun m _=>c90 n m p _)) _
lemma b43 {n : ℕ} (hn : 0 < n) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (a b : ℝ) (hb : 0 ≤ b) (E : ℕ → Set ℝ)
    (hE : ∀ m,MeasurableSet (E m))
    (hchoose : ∀ m ∈ e23 n p,(n.choose (n-m) : ℝ)^2 ≤ Real.exp (a*n))
    (hweight : ∀ m ∈ e23 n p,
      (∫⁻ z in E m ∩ Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2),
        e9 (p:=(p : ℝ)) m n z) ≤ ENNReal.ofReal b) :
    (∑ m ∈ e23 n p,d23 p n m (E m)) ≤
      ENNReal.ofReal (((n : ℝ)+1)*((n : ℝ)*Real.exp (a*n)*b)):=by
  let F:=ENNReal.ofReal ((n : ℝ)*Real.exp (a*n)*b)
  have hF (m : ℕ) (hm : m ∈ e23 n p) :
      d23 p n m (E m) ≤ F:=by
    obtain ⟨hmem,hm₀,_,_⟩:=Finset.mem_filter.mp hm
    have hmn : m ≤ n:=by have hi:=Finset.mem_range.mp hmem; omega
    refine (b38 p hp hm₀ hmn (E m) (hE m)).trans ?_
    have hm' : (m : ENNReal) ≤ n:=by exact_mod_cast hmn
    have hc : (n.choose (n-m) : ENNReal)^2 ≤ ENNReal.ofReal (Real.exp (a*n)):=by
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_pow (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hchoose m hm)
    refine (mul_le_mul' (mul_le_mul' hc hm') (hweight m hm)).trans_eq ?_
    rw [show ENNReal.ofReal (Real.exp (a*n))*(n : ENNReal) =
      ENNReal.ofReal ((n : ℝ)*Real.exp (a*n)) by
        rw [mul_comm,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]]
    exact (ENNReal.ofReal_mul (by positivity)).symm
  calc
    _ ≤ ∑ _m ∈ e23 n p,F:=Finset.sum_le_sum hF
    _=((e23 n p).card : ENNReal)*F:=by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ((n+1 : ℕ) : ENNReal)*F:=by
      apply mul_le_mul' _ le_rfl
      exact_mod_cast (show (e23 n p).card ≤ n+1 by
        unfold e23
        exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _))
    _=_:=by
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),Nat.cast_add,Nat.cast_one]
lemma a9 {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    (p : ∀ i,unitInterval) (hc : Tendsto (fun i=>(p i : ℝ)*(ns i : ℝ)) atTop atTop)
    (a : ℝ) (ha : 0 < a) :
    ∀ᶠ i in atTop,∀ m ∈ e23 (ns i) (p i),
      ((ns i).choose (ns i-m) : ℝ)^2 ≤ Real.exp (a*(ns i : ℝ)):=by
  obtain ⟨ρ,hρ,hρ₁⟩:=a75 a ha
  have ht:=(tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/4)).comp hc
  filter_upwards [hns.eventually_ge_atTop 1,(tendsto_order.mp ht).2 ρ hρ] with i hni hi m hm
  obtain ⟨_,_,_,hU⟩:=Finset.mem_filter.mp hm
  have hns' : (0 : ℝ) < ns i:=by exact_mod_cast (show 0 < ns i by omega)
  have hU' : (((ns i-m : ℕ) : ℝ)/(ns i : ℝ)) ≤ ((p i : ℝ)*(ns i : ℝ)) ^ (-(1/4 : ℝ)) :=
    (div_le_iff₀ hns').mpr (by simpa only [mul_comm] using hU)
  exact hρ₁ _ _ (by omega) (Nat.sub_le _ _) (hU'.trans hi.le)
lemma b68 {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    (p : ∀ i,unitInterval) (hc : Tendsto (fun i=>(p i : ℝ)*(ns i : ℝ)) atTop atTop)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) :
    Tendsto (fun i=>e45 (ns i) (p i) (c6 (ns i) (p i) θ))
      atTop (𝓝 0):=by
  obtain ⟨κ,hκ,hγ⟩:=d29 θ hθ hθ'
  have h₀:=c37 hns p hc
  have hPoly:=((a35 (κ/2) (half_pos hκ) 2).comp hns).const_mul (2 : ℝ)
  have hPoly' : Tendsto (fun i=>ENNReal.ofReal (2*(ns i : ℝ)^2*Real.exp (-(κ/2)*(ns i : ℝ))))
      atTop (𝓝 0):=by
    simpa only [Function.comp_def,mul_zero,mul_assoc,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hPoly
  have hsum:=h₀.add hPoly'
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum (.of_forall fun _=>bot_le) ?_
  filter_upwards [hns.eventually_ge_atTop 1,hc.eventually_ge_atTop (1 : ℝ),
    a71 p hc,hns.eventually hγ,
    a9 hns p hc (κ/2) (half_pos hκ)] with i hni hi hhalf hγi hCi
  let n:=ns i
  have hn : 0 < n:=by omega
  have hcpos : 0 < (p i : ℝ)*(ns i : ℝ):=zero_lt_one.trans_le hi
  have hp : 0 < (p i : ℝ):=pos_of_mul_pos_left hcpos (Nat.cast_nonneg _)
  let E (m : ℕ):=d41 m θ
  have hE (m : ℕ) : MeasurableSet (E m) :=
    (measurableSet_lt measurable_const measurable_id).union (measurableSet_lt measurable_id measurable_const)
  have hw (m : ℕ) (hm : m ∈ e23 n (p i)) :
      (∫⁻ z in E m ∩ Set.Ioc 0 ((p i : ℝ)*(n : ℝ)^2),
        e9 (p:=(p i : ℝ)) m n z) ≤ ENNReal.ofReal (Real.exp (-κ*(n : ℝ))) :=
    (hγi m (p i : ℝ) (Finset.mem_filter.mp hm).2.2.1 ⟨hp,(p i).2.2⟩).2
  have h:=b43 hn (p i) hp (κ/2) (Real.exp (-κ*(n : ℝ)))
    (Real.exp_nonneg _) E hE hCi hw
  refine (b8 hn (p i) θ hhalf).trans (add_le_add_right (h.trans ?_) _)
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc (n : ℝ),← Real.exp_add,
    show κ/2*(n : ℝ)+-κ*(n : ℝ)=-(κ/2)*(n : ℝ) by ring]
  have hnn : (1 : ℝ) ≤ n:=by exact_mod_cast hn
  have hpref : ((n : ℝ)+1)*(n : ℝ) ≤ 2*(n : ℝ)^2:=by nlinarith only [hnn,mul_nonneg (sub_nonneg.mpr hnn) (show (0 : ℝ) ≤ n by positivity)]
  simpa only [mul_assoc] using (mul_le_mul_of_nonneg_right hpref (Real.exp_nonneg (-(κ/2)*(n : ℝ))))
noncomputable def b86 : ℝ :=
  2*Real.exp (2*(Real.exp 1-1))+(Real.log 2)⁻¹
lemma c14 {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1,∃ η > 0,∃ e ∈ Set.Ioo (0 : ℝ) 1,
      3*(1-e)^2*Real.sqrt ((1+ξ)/(1+θ)) ≥ 3+η:=by
  let θ:=min (ξ/2) (1/2)
  have hθ : 0 < θ:=lt_min (half_pos hξ) (by norm_num)
  have hθ' : θ < 1:=(min_le_right _ _).trans_lt (by norm_num)
  have hθξ : θ < ξ:=(min_le_left _ _).trans_lt (by linarith)
  let r:=Real.sqrt ((1+ξ)/(1+θ))
  have hr : 1 < r:=by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) ((lt_div_iff₀ (by positivity : 0 < 1+θ)).mpr (by linarith))
  let e:=min (1/2) ((r-1)/(8*r))
  have he : 0 < e:=lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have he' : e < 1:=(min_le_left _ _).trans_lt (by norm_num)
  refine ⟨θ,⟨hθ,hθ'⟩,r-1,sub_pos.mpr hr,e,⟨he,he'⟩,?_⟩
  change 3*(1-e)^2*r ≥ _
  have h:=(le_div_iff₀ (show 0 < 8*r by positivity)).mp (min_le_right (1/2 : ℝ) ((r-1)/(8*r)))
  nlinarith only [h,hr,mul_nonneg (sq_nonneg e) (show 0 ≤ r by linarith)]
lemma d24 {p n m z ξ θ : ℝ} (hp : 0 < p) (hn : 0 < n) (hm : 0 < m)
    (hz : 0 < z) (hξ : 0 < ξ) (hθ : 0 < θ) (hLog : 0 ≤ Real.log n)
    (hz' : z ≤ (1+θ)*m) (hc : (9/4)*(1+ξ)*(Real.log n)^2 ≤ p*n) :
    (3/2)*Real.log n*Real.sqrt ((1+ξ)/(1+θ))*Real.sqrt (m/n) ≤ m*Real.sqrt (p/z):=by
  have hθ₀ : 0 < 1+θ:=by linarith
  have hh₁ : 0 ≤ (1+ξ)/(1+θ):=by positivity
  have hh₂ : 0 ≤ m/n:=by positivity
  have hh₃ : 0 ≤ p/z:=by positivity
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hh₁,Real.sq_sqrt hh₂,mul_pow,Real.sq_sqrt hh₃]
  calc
    _=((9/4)*(1+ξ)*(Real.log n)^2)/n*(m/(1+θ)):=by ring
    _ ≤ (p*n)/n*(m/(1+θ)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc hn.le) (by positivity)
    _=m^2*(p/((1+θ)*m)):=by field_simp
    _ ≤ _:=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hp.le hz hz') (sq_nonneg _)
lemma d20 {p n m z ξ θ η e : ℝ} (hp : 0 < p) (hn : 0 < n) (hm : 0 < m)
    (hz : 0 < z) (hξ : 0 < ξ) (hθ : 0 < θ) (he : e < 1) (hLog : 0 ≤ Real.log n)
    (hz' : z ≤ (1+θ)*m) (hc : (9/4)*(1+ξ)*(Real.log n)^2 ≤ p*n)
    (hfrac : 1-e ≤ m/n) (hr : 1-e ≤ 1-1/m)
    (hmn : m ≤ n) (hconst : 3+η ≤ 3*(1-e)^2*Real.sqrt ((1+ξ)/(1+θ))) :
    (3+η)*Real.log n ≤ 2*(m-1)*Real.sqrt (p/z):=by
  let r:=Real.sqrt ((1+ξ)/(1+θ))
  have he' : 0 ≤ 1-e:=sub_nonneg.mpr he.le
  have hms : 1-e ≤ Real.sqrt (m/n):=hfrac.trans
    (Real.le_sqrt (by positivity) (div_nonneg hm.le hn.le) |>.mpr
      (by have h:=(div_le_one hn).mpr hmn; nlinarith [mul_nonneg (div_nonneg hm.le hn.le) (sub_nonneg.mpr h)]))
  calc
    _ ≤ (3*(1-e)^2*r)*Real.log n:=mul_le_mul_of_nonneg_right hconst hLog
    _=2*(1-e)*((3/2)*Real.log n*r*(1-e)):=by ring
    _ ≤ 2*(1-1/m)*((3/2)*Real.log n*r*Real.sqrt (m/n)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num))
        (mul_le_mul_of_nonneg_left hms (by positivity)) (by positivity) (mul_nonneg (by norm_num) (he'.trans hr))
    _ ≤ 2*(1-1/m)*(m*Real.sqrt (p/z)) :=
      mul_le_mul_of_nonneg_left (d24 hp hn hm hz hξ hθ hLog hz' hc)
        (mul_nonneg (by norm_num) (he'.trans hr))
    _=_:=by field_simp
lemma b41 (d u n : ℕ) (p : unitInterval) (E : Set ℝ) (hE : MeasurableSet E)
    (φ : ℝ)
    (hφ : ∀ z ∈ E,0 < z → Real.exp (-2*(d : ℝ)*u*Real.sqrt ((p : ℝ)/z)) ≤ φ) :
    d49 d u n p E ≤ ENNReal.ofReal φ *
      ∫⁻ z in Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2),e9 (p:=(p : ℝ)) (d+1) n z:=by
  unfold d49
  calc
    _ ≤ ∫⁻ z in E ∩ Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2),
        e9 (p:=(p : ℝ)) (d+1) n z*ENNReal.ofReal φ :=
      setLIntegral_mono' (hE.inter measurableSet_Ioc) fun z hz =>
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hφ z hz.1 hz.2.1))
    _=(∫⁻ z in E ∩ Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2),
        e9 (p:=(p : ℝ)) (d+1) n z)*ENNReal.ofReal φ :=
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ (∫⁻ z in Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2),
        e9 (p:=(p : ℝ)) (d+1) n z)*ENNReal.ofReal φ :=
      mul_le_mul' (lintegral_mono_set Set.inter_subset_right) le_rfl
    _=_:=mul_comm _ _
lemma b25 (p : unitInterval) (hp : 0 < (p : ℝ)) {n m : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) (E : Set ℝ) (hE : MeasurableSet E) (φ : ℝ)
    (hφ : ∀ z ∈ E,0 < z →
      Real.exp (-2*((m : ℝ)-1)*((n-m : ℕ) : ℝ)*Real.sqrt ((p : ℝ)/z)) ≤ φ) :
    d23 p n m E ≤ ((n.choose (n-m) : ENNReal)^2*(m : ENNReal)) *
      (ENNReal.ofReal φ *
        ∫⁻ z in Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2),e9 (p:=(p : ℝ)) m n z):=by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hm.ne'
  classical
  have : Finite (PartialMatching n):=(e66 n p 0).2.1
  letI : Fintype (PartialMatching n):=Fintype.ofFinite _
  refine (d43 p hp n d hmn E hE).trans (mul_le_mul' le_rfl
    (b41 d (n-(d+1)) n p E hE φ fun z hz hz0=>?_))
  have:=hφ z hz hz0
  simpa [Nat.succ_eq_add_one] using this
lemma d3 {n : ℕ} (hn : 0 < n) (p : unitInterval) (θ : ℝ)
    (hh : ∀ M : PartialMatching n,
      ((n-M.pairs.card : ℕ) : ℝ) ≤ (n : ℝ)*((p : ℝ)*n)^(-(1/4 : ℝ)) →
        n ≤ 2*M.pairs.card) :
    {z : d51 n | ∃ M : PartialMatching n,
        IsPartialStable (c18 z).1 (c18 z).2 M ∧
          M.pairs.card ≠ n} ⊆
      (d13 n p ∪ c6 n p θ) ∪
        ⋃ m ∈ (e23 n p).filter (· < n),
          ⋃ M : {M : PartialMatching n // M.pairs.card=m},
            e13 M.val {xy | (p : ℝ)*(xy.1+(n-m : ℕ))*(xy.2+(n-m : ℕ)) ∈
              Set.Iic ((1+θ)*(m : ℝ))}:=by
  intro z ⟨M,hM,hne⟩
  by_cases h : z ∈ d13 n p
  · exact Or.inl (Or.inl h)
  have hu : ((n-M.pairs.card : ℕ) : ℝ) ≤ (n : ℝ)*((p : ℝ)*n)^(-(1/4 : ℝ)):=by
    by_contra! ha
    exact h ⟨M,hM,ha⟩
  have hm:=hh M hu
  have hm_le:=d34 M
  have hmlt : M.pairs.card < n:=lt_of_le_of_ne hm_le hne
  have hwin : M.pairs.card ∈ e23 n p:=Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),by omega,hm,hu⟩
  by_cases hz : (p : ℝ)*(∑ e ∈ M.pairs,(z e).2.1+(n-M.pairs.card : ℕ))*
      (∑ e ∈ M.pairs,(z e).2.2+(n-M.pairs.card : ℕ)) ≤ (1+θ)*(M.pairs.card : ℝ)
  · refine Or.inr (Set.mem_iUnion.mpr ⟨M.pairs.card,Set.mem_iUnion.mpr
      ⟨Finset.mem_filter.mpr ⟨hwin,hmlt⟩,Set.mem_iUnion.mpr ⟨⟨M,rfl⟩,?_⟩⟩⟩)
    exact ⟨hM,hz⟩
  · refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨M.pairs.card,Set.mem_iUnion.mpr ⟨⟨M,rfl⟩,?_⟩⟩))
    exact ⟨hM,Or.inl (not_le.mp hz)⟩
lemma e74 (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ 1/2) (n : ℕ) (S : Finset ℕ)
    (hS : ∀ m ∈ S,m < n) : ∑ m ∈ S,r^(n-m) ≤ 2*r:=by
  calc
    _ ≤ ∑ m ∈ Finset.range n,r^(n-m) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun m hm=>Finset.mem_range.mpr (hS m hm))
        (fun _ _ _=>pow_nonneg hr0 _)
    _=∑ k ∈ Finset.range n,r^(k+1):=by
      rw [← Finset.sum_range_reflect (fun k=>r^(k+1)) n]
      refine Finset.sum_congr rfl fun k hk=>?_
      have:=Finset.mem_range.mp hk
      show r^(n-k)=r^(n-1-k+1)
      congr 1
      omega
    _=r*∑ k ∈ Finset.range n,r^k:=by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _=>by ring
    _ ≤ r*(1/(1-r)):=mul_le_mul_of_nonneg_left (by
      have:=geom_sum_Ico_le_of_lt_one (m:=0) (n:=n) hr0 (show r < 1 by linarith)
      rwa [← Finset.range_eq_Ico,pow_zero] at this) hr0
    _ ≤ r*2:=mul_le_mul_of_nonneg_left (by
      rw [div_le_iff₀ (by linarith)]; linarith) hr0
    _=_:=by ring
lemma e78 (N L η : ℝ) (u : ℕ) (hN : N=Real.exp L) (hL : 0 ≤ L) (hu : 1 ≤ u) :
    N^(2*u)*N*Real.exp (-((3+η)*L)*u) ≤ (Real.exp (-η*L))^u:=by
  subst hN
  have hu' : (1 : ℝ) ≤ u:=by exact_mod_cast hu
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  push_cast
  nlinarith [mul_nonneg hL (sub_nonneg.mpr hu')]
lemma c75 (p : unitInterval) (hp : 0 < (p : ℝ)) {n m : ℕ} (hmn : m < n)
    {ξ θ η e : ℝ} (hξ : 0 < ξ) (hθ : 0 < θ) (he : e < 1) (hη : 0 < η)
    (hm4 : 4 ≤ m) (hc : (9/4)*(1+ξ)*(Real.log n)^2 ≤ (p : ℝ)*n)
    (hfrac : 1-e ≤ (m : ℝ)/n) (hr : 1-e ≤ 1-1/(m : ℝ))
    (hconst : 3+η ≤ 3*(1-e)^2*Real.sqrt ((1+ξ)/(1+θ))) :
    d23 p n m (Set.Iic ((1+θ)*(m : ℝ))) ≤
      ENNReal.ofReal (b86*Real.log n *
        (Real.exp (-η*Real.log n))^(n-m)):=by
  have hnpos : (0 : ℝ) < n:=by exact_mod_cast (show 0 < n by omega)
  have hmpos : (0 : ℝ) < m:=by exact_mod_cast (show 0 < m by omega)
  have hL : 0 ≤ Real.log n:=Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hu1 : 1 ≤ n - m:=by omega
  set u:=n - m with hu
  let φ:=Real.exp (-((3+η)*Real.log n)*u)
  refine (b25 p hp (by omega) hmn.le _ measurableSet_Iic φ ?_).trans ?_
  · intro z hz hz0
    have hlow:=d20 (p:=(p : ℝ)) (n:=(n : ℝ)) (m:=(m : ℝ)) (z:=z)
      (ξ:=ξ) (θ:=θ) (η:=η) (e:=e) hp hnpos hmpos hz0 hξ hθ he hL hz hc hfrac hr
      (by exact_mod_cast hmn.le) hconst
    apply Real.exp_le_exp.mpr
    have hu0 : (0 : ℝ) ≤ u:=Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hlow hu0]
  have hlg:=b85 (m:=m) hm4 (by omega : 2 ≤ n) (p:=(p : ℝ)) ⟨hp,p.2.2⟩
  have hc1 : ((n.choose u : ℕ) : ENNReal)^2 ≤ ENNReal.ofReal ((n : ℝ)^(2*u)):=by
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_pow (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have h' : (n.choose u : ℝ) ≤ (n : ℝ)^u:=by exact_mod_cast Nat.choose_le_pow n u
    calc
      _ ≤ ((n : ℝ)^u)^2:=pow_le_pow_left₀ (Nat.cast_nonneg _) h' 2
      _=_:=by rw [← pow_mul]; ring_nf
  have hm1 : (m : ENNReal) ≤ ENNReal.ofReal (n : ℝ):=by
    rw [ENNReal.ofReal_natCast]; exact_mod_cast hmn.le
  calc
    _ ≤ (ENNReal.ofReal ((n : ℝ)^(2*u))*ENNReal.ofReal (n : ℝ)) *
        (ENNReal.ofReal φ*ENNReal.ofReal (b86*Real.log n)) :=
      mul_le_mul' (mul_le_mul' hc1 hm1) (mul_le_mul' le_rfl hlg)
    _=ENNReal.ofReal ((n : ℝ)^(2*u)*n*φ*(b86*Real.log n)):=by
      have hA : 0 ≤ b86:=by unfold b86; positivity
      rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    _ ≤ _:=by
      apply ENNReal.ofReal_le_ofReal
      have hA : 0 ≤ b86:=by unfold b86; positivity
      have h:=e78 (n : ℝ) (Real.log n) η u (Real.exp_log hnpos).symm hL hu1
      calc
        _ ≤ (Real.exp (-η*Real.log n))^u*(b86*Real.log n) :=
          mul_le_mul_of_nonneg_right h (by positivity)
        _=_:=by ring
lemma e26 {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) (p : ∀ i,unitInterval)
    {ξ : ℝ} (hξ : 0 < ξ)
    (hc : ∀ᶠ i in atTop,(9/4)*(1+ξ)*(Real.log (ns i))^2 ≤ (p i : ℝ)*(ns i : ℝ)) :
    Tendsto (fun i=>marketLaw (ns i) (p i)
      {ω | ∃ M : PartialMatching (ns i),IsPartialStable ω.1 ω.2 M ∧ M.pairs.card ≠ ns i})
      atTop (𝓝 0):=by
  obtain ⟨θ,⟨hθ,hθ'⟩,η,hη,e,⟨he,he'⟩,hconst⟩:=c14 hξ
  have hlog : Tendsto (fun i=>Real.log (ns i)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hns)
  have hcinf : Tendsto (fun i=>(p i : ℝ)*(ns i : ℝ)) atTop atTop:=by
    refine tendsto_atTop_mono' _ hc ?_
    exact (((tendsto_pow_atTop (two_ne_zero)).comp hlog).const_mul_atTop
      (by positivity : (0 : ℝ) < (9/4)*(1+ξ))).congr fun i=>by simp [mul_assoc]
  have h₀:=c37 hns p hcinf
  have h₁:=b68 hns p hcinf hθ hθ'
  have hpoly : Tendsto (fun i=>2*(b86*Real.log (ns i)*
      Real.exp (-η*Real.log (ns i)))) atTop (𝓝 0):=by
    have ht : Tendsto (fun i=>η*Real.log (ns i)) atTop atTop:=hlog.const_mul_atTop hη
    have h:=((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht).const_mul
      (2*b86/η)
    simp only [mul_zero] at h
    refine h.congr fun i=>?_
    simp only [Function.comp_apply,pow_one]
    field_simp
  have hq : Tendsto (fun i=>Real.exp (-η*Real.log (ns i))) atTop (𝓝 0):=by
    have:=Real.tendsto_exp_atBot.comp ((tendsto_neg_atBot_iff.mpr (hlog.const_mul_atTop hη)))
    refine this.congr fun i=>?_
    simp only [Function.comp_apply]; ring_nf
  have hg : Tendsto (fun i=>ENNReal.ofReal (2*(b86*Real.log (ns i)*
      Real.exp (-η*Real.log (ns i))))) atTop (𝓝 0):=by
    simpa using ENNReal.tendsto_ofReal hpoly
  have hsum:=(h₀.add h₁).add hg
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _=>bot_le) ?_
  have hct:=(tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/4)).comp hcinf
  filter_upwards [hns.eventually_ge_atTop (⌈2/e⌉₊+8),hc,a71 p hcinf,
    (tendsto_order.mp hct).2 e he,(tendsto_order.mp hq).2 (1/2) (by norm_num)] with
    i hni hci hhalf hce hqi
  let n:=ns i
  have hn : 0 < n:=by omega
  have hcpos : 0 < (p i : ℝ)*(ns i : ℝ):=by
    have : (0 : ℝ) < (9/4)*(1+ξ)*(Real.log (ns i))^2:=by
      have : (0 : ℝ) < Real.log (ns i):=Real.log_pos (by exact_mod_cast (show 1 < ns i by omega))
      positivity
    linarith
  have hp : 0 < (p i : ℝ):=pos_of_mul_pos_left hcpos (Nat.cast_nonneg _)
  have hBad : marketLaw n (p i) {ω | ∃ M : PartialMatching n,
      IsPartialStable ω.1 ω.2 M ∧ M.pairs.card ≠ n}=e45 n (p i)
      {z | ∃ M : PartialMatching n,
        IsPartialStable (c18 z).1 (c18 z).2 M ∧
          M.pairs.card ≠ n} :=
    ((a40 n (p i)).measure_preimage
      MeasurableSet.of_discrete.nullMeasurableSet).symm
  rw [hBad]
  set S:=(e23 n (p i)).filter (· < n) with hS
  let q:=Real.exp (-η*Real.log n)
  have hterm (m : ℕ) (hm : m ∈ S) : d23 (p i) n m (Set.Iic ((1+θ)*(m : ℝ))) ≤
      ENNReal.ofReal (b86*Real.log n*q^(n-m)):=by
    obtain ⟨hmw,hmn⟩:=Finset.mem_filter.mp hm
    obtain ⟨_,hm0,hmhalf,hmu⟩:=Finset.mem_filter.mp hmw
    have hnR : (0 : ℝ) < n:=by exact_mod_cast hn
    have hmR : (m : ℝ) ≥ n/2:=by
      have : (n : ℝ) ≤ 2*m:=by exact_mod_cast hmhalf
      linarith
    have hfrac : 1 - e ≤ (m : ℝ)/n:=by
      have h1 : ((n-m : ℕ) : ℝ) ≤ n*e:=hmu.trans (mul_le_mul_of_nonneg_left hce.le hnR.le)
      rw [Nat.cast_sub (by omega)] at h1
      rw [le_div_iff₀ hnR]
      nlinarith
    have hm4 : 4 ≤ m:=by omega
    have hr : 1 - e ≤ 1 - 1/(m : ℝ):=by
      have hmpos : (0 : ℝ) < m:=by exact_mod_cast hm0
      have h2 : 1/e ≤ (m : ℝ):=by
        have : 2/e ≤ (n : ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2/e⌉₊ ≤ n))
        rw [div_le_iff₀ he] at this ⊢
        nlinarith
      have : 1/(m : ℝ) ≤ e:=by
        rw [div_le_iff₀ hmpos]
        have:=(div_le_iff₀ he).mp h2
        nlinarith
      linarith
    exact c75 (p i) hp hmn hξ hθ he' hη hm4 hci hfrac hr hconst
  have hmass:=d3 hn (p i) θ hhalf
  have hq0 : 0 ≤ q:=(Real.exp_pos _).le
  calc
    _ ≤ e45 n (p i) ((d13 n (p i) ∪ c6 n (p i) θ) ∪
        ⋃ m ∈ S,⋃ M : {M : PartialMatching n // M.pairs.card=m},
          e13 M.val {xy | ((p i : ℝ))*(xy.1+(n-m : ℕ))*(xy.2+(n-m : ℕ)) ∈
            Set.Iic ((1+θ)*(m : ℝ))}):=measure_mono hmass
    _ ≤ (e45 n (p i) (d13 n (p i)) +
          e45 n (p i) (c6 n (p i) θ)) +
        e45 n (p i) (⋃ m ∈ S,⋃ M : {M : PartialMatching n // M.pairs.card=m},
          e13 M.val {xy | ((p i : ℝ))*(xy.1+(n-m : ℕ))*(xy.2+(n-m : ℕ)) ∈
            Set.Iic ((1+θ)*(m : ℝ))}) :=
      (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ _:=by
      refine add_le_add le_rfl ?_
      refine (measure_biUnion_finset_le _ _).trans ?_
      calc
        _ ≤ ∑ m ∈ S,ENNReal.ofReal (b86*Real.log n*q^(n-m)) :=
          Finset.sum_le_sum fun m hm=>(c90 n m (p i) _).trans (hterm m hm)
        _=ENNReal.ofReal (∑ m ∈ S,b86*Real.log n*q^(n-m)):=by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro m _
          have : 0 ≤ b86:=by unfold b86; positivity
          have : 0 ≤ Real.log n:=Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
          positivity
        _ ≤ ENNReal.ofReal (2*(b86*Real.log n*q)):=by
          apply ENNReal.ofReal_le_ofReal
          have hA : 0 ≤ b86:=by unfold b86; positivity
          have hL : 0 ≤ Real.log n:=Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
          rw [← Finset.mul_sum]
          have:=e74 q hq0 hqi.le n S (fun m hm=>(Finset.mem_filter.mp hm).2)
          nlinarith [mul_nonneg hA hL]
lemma a77 (d u : ℕ) (p : unitInterval) (hp : 0 < (p : ℝ))
    (E : Set ℝ) (B : Set (ℝ × ℝ)) (δ : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hB : (x,y) ∈ B → (p : ℝ)*(x+u)*(y+u) ∈ E ∧
      e85 d x*e85 d y ≤ ENNReal.ofReal δ) :
    B.indicator (fun _=>(1 : ENNReal)) (x,y) *
      d69 (d+1) u p x y *
        (ENNReal.ofReal (x^d/(d.factorial : ℝ))*e85 d x) *
        (ENNReal.ofReal (y^d/(d.factorial : ℝ))*e85 d y) ≤
      (ENNReal.ofReal δ*ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2)) *
        (ENNReal.ofReal (((x+u)*(y+u))^d)*e69 d u p E ((p : ℝ)*(x+u)*(y+u))):=by
  let A:=x+(u : ℝ)
  let B':=y+(u : ℝ)
  let z:=(p : ℝ)*A*B'
  have ha : 0 < A:=by dsimp [A]; positivity
  have hb : 0 < B':=by dsimp [B']; positivity
  by_cases hxy : (x,y) ∈ B
  · obtain ⟨hE,hcap⟩:=hB hxy
    rw [Set.indicator_of_mem hxy,one_mul]
    unfold e69
    rw [Set.indicator_of_mem hE,one_mul]
    have hW : d69 (d+1) u p x y ≤
        ENNReal.ofReal (Real.exp (-z+(Real.exp 1-1)*z/(d+1))):=by
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      simpa only [Nat.cast_add,Nat.cast_one,z,A,B',neg_mul] using
        (d22 (m:=d+1) (u:=(u : ℝ)) (p:=(p : ℝ)) (by omega) hx hy (by positivity) hp.le)
    have hpow : x^d/(d.factorial : ℝ)*(y^d/(d.factorial : ℝ)) ≤
        (d.factorial : ℝ)⁻¹^2*((A*B')^d*Real.exp (-2*(d : ℝ)*u*Real.sqrt ((p : ℝ)/z))):=by
      calc
        _=(d.factorial : ℝ)⁻¹^2*(x^d*y^d):=by ring
        _ ≤ _:=mul_le_mul_of_nonneg_left (c44 hx hy (by positivity) hp d) (by positivity)
    have h:=ENNReal.ofReal_le_ofReal hpow
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ x^d/(d.factorial : ℝ)),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (d.factorial : ℝ)⁻¹^2),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (A*B')^d)] at h
    calc
      _=(d69 (d+1) u p x y *
          (ENNReal.ofReal (x^d/(d.factorial : ℝ))*ENNReal.ofReal (y^d/(d.factorial : ℝ)))) *
          (e85 d x*e85 d y):=by ac_rfl
      _ ≤ (ENNReal.ofReal (Real.exp (-z+(Real.exp 1-1)*z/(d+1))) *
          (ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2) *
            (ENNReal.ofReal ((A*B')^d)*ENNReal.ofReal (Real.exp (-2*(d : ℝ)*u*Real.sqrt ((p : ℝ)/z)))))) *
          ENNReal.ofReal δ:=mul_le_mul' (mul_le_mul' hW h) hcap
      _=_:=by dsimp only [A,B',z]; ac_rfl
  · rw [Set.indicator_of_notMem hxy,zero_mul,zero_mul,zero_mul]
    exact bot_le
lemma a70 (p : unitInterval) (hp : 0 < (p : ℝ))
    (d u n : ℕ) (hn : d+1+u=n) (E : Set ℝ) (hE : MeasurableSet E) (B : Set (ℝ × ℝ)) (δ : ℝ)
    (hB : ∀ x y : ℝ,0 < x → 0 < y → (x,y) ∈ B → (p : ℝ)*(x+u)*(y+u) ∈ E ∧
      e85 d x*e85 d y ≤ ENNReal.ofReal δ) :
    d12 d u p B ≤
      ENNReal.ofReal δ*(ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2) *
        (∫⁻ z in Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2),
          ENNReal.ofReal ((p : ℝ)⁻¹^(d+1)*z^d)*e69 d u p E z *
            ENNReal.ofReal (Real.log ((p : ℝ)*(n : ℝ)^2/z)))):=by
  let t:=(d : ℝ)+1
  let C:=ENNReal.ofReal δ*ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2)
  let F (a b : ℝ):=ENNReal.ofReal ((a*b)^d)*e69 d u p E ((p : ℝ)*a*b)
  have hF : Measurable (Function.uncurry F):=by
    apply Measurable.mul
    · exact ((measurable_fst.mul measurable_snd).pow_const _).ennreal_ofReal
    · exact (b46 d u p E hE).comp ((measurable_fst.const_mul _).mul measurable_snd)
  have ht : t+(u : ℝ)=n:=by
    dsimp [t]
    exact_mod_cast hn
  have hn' : (0 : ℝ) < n:=by exact_mod_cast (show 0 < n by omega)
  have hsub : Set.Ioc (u : ℝ) (t+u) ⊆ Set.Ioc (0 : ℝ) n:=by
    rw [ht]
    exact Set.Ioc_subset_Ioc_left (by positivity)
  have hCt : C ≠ ⊤:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  calc
    _ ≤ ∫⁻ a in Set.Ioc 0 t,∫⁻ b in Set.Ioc 0 t,C*F (a+u) (b+u):=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with b hb
      exact a77 d u p hp E B δ ha.1 hb.1 (hB a b ha.1 hb.1)
    _=C*(∫⁻ a in Set.Ioc 0 t,∫⁻ b in Set.Ioc 0 t,F (a+u) (b+u)):=by
      simp_rw [lintegral_const_mul' C _ hCt]
    _=C*(∫⁻ a in Set.Ioc (u : ℝ) (t+u),∫⁻ b in Set.Ioc (u : ℝ) (t+u),F a b):=by
      exact congrArg (C*·) (a91 t u (Function.uncurry F) hF)
    _ ≤ C*(∫⁻ a in Set.Ioc 0 (n : ℝ),∫⁻ b in Set.Ioc 0 (n : ℝ),F a b) :=
      mul_le_mul' le_rfl ((lintegral_mono_set hsub).trans (lintegral_mono fun _=>lintegral_mono_set hsub))
    _=C*(∫⁻ z in Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2),
          ENNReal.ofReal ((p : ℝ)⁻¹^(d+1)*z^d)*e69 d u p E z *
            ENNReal.ofReal (Real.log ((p : ℝ)*(n : ℝ)^2/z))):=by
      exact congrArg (C*·) (d25 d hp hn' _
        (b46 d u p E hE))
    _=_:=mul_assoc _ _ _
lemma e31 (p : unitInterval) (hp : 0 < (p : ℝ))
    (d u n : ℕ) (E : Set ℝ) (hE : MeasurableSet E) :
    ENNReal.ofReal (p : ℝ)^(d+1)*(ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2) *
        (∫⁻ z in Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2),
          ENNReal.ofReal ((p : ℝ)⁻¹^(d+1)*z^d)*e69 d u p E z *
            ENNReal.ofReal (Real.log ((p : ℝ)*(n : ℝ)^2/z)))) =
      ENNReal.ofReal ((d.factorial : ℝ)⁻¹)*d49 d u n p E:=by
  let C:=ENNReal.ofReal (p : ℝ)^(d+1)*ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2)
  have hC : C ≠ ⊤:=ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  rw [← mul_assoc,← lintegral_const_mul' C _ hC]
  unfold d49
  rw [← Measure.restrict_restrict hE,← lintegral_indicator hE,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_congr_fun measurableSet_Ioc fun z hz =>
    b14 p hp d u n E hz
lemma c35 (p : unitInterval) (d u : ℕ) (B : Set (ℝ × ℝ)) (w : ℝ)
    (hw : ∀ x y : ℝ,0 < x → 0 < y → (x,y) ∈ B →
      Real.exp (-(p : ℝ)*u*(x+y) - (p : ℝ)*(u : ℝ)^2) ≤ w) :
    d12 d u p B ≤ ENNReal.ofReal w*d12 d 0 p B:=by
  unfold d12
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with b hb
  by_cases hab : (a,b) ∈ B
  · rw [Set.indicator_of_mem hab,one_mul,one_mul]
    have h:=hw a b ha.1 hb.1 hab
    have hw0 : 0 ≤ w:=(Real.exp_pos _).le.trans h
    have hW : d69 (d+1) u p a b ≤ ENNReal.ofReal w*d69 (d+1) 0 p a b:=by
      unfold d69
      rw [← ENNReal.ofReal_mul hw0]
      apply ENNReal.ofReal_le_ofReal
      have e1 : ∀ t : ℕ,Real.exp (-(p : ℝ)*a*b+(Real.exp 1-1)*(p : ℝ)*a*b/((d+1 : ℕ) : ℝ) -
          (p : ℝ)*t*(a+b) - (p : ℝ)*(t : ℝ)^2) =
          Real.exp (-(p : ℝ)*a*b+(Real.exp 1-1)*(p : ℝ)*a*b/((d+1 : ℕ) : ℝ)) *
            Real.exp (-(p : ℝ)*t*(a+b) - (p : ℝ)*(t : ℝ)^2):=by
        intro t; rw [← Real.exp_add]; congr 1; ring
      rw [e1 u,e1 0]
      simp only [Nat.cast_zero,mul_zero,zero_mul,sub_zero,ne_eq,OfNat.ofNat_ne_zero,
        not_false_eq_true,zero_pow,Real.exp_zero,mul_one]
      calc _ ≤ Real.exp (-(p : ℝ)*a*b+(Real.exp 1-1)*(p : ℝ)*a*b/((d+1 : ℕ) : ℝ))*w :=
            mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
        _=_:=mul_comm _ _
    calc
      _ ≤ (ENNReal.ofReal w*d69 (d+1) 0 p a b) *
          (ENNReal.ofReal (a^d/(d.factorial : ℝ))*e85 d a) *
          (ENNReal.ofReal (b^d/(d.factorial : ℝ))*e85 d b) :=
        mul_le_mul' (mul_le_mul' hW le_rfl) le_rfl
      _=_:=by ac_rfl
  · rw [Set.indicator_of_notMem hab]; simp
lemma e18 (p : unitInterval) (hp : 0 < (p : ℝ)) (n d : ℕ) (hn : d+1 ≤ n) (hd : 3 ≤ d)
    [Fintype (PartialMatching n)]
    [DecidablePred (fun M : PartialMatching n=>M.pairs.card=d+1)]
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) (w δ : ℝ)
    (hw : ∀ x y : ℝ,0 < x → 0 < y → (x,y) ∈ B →
      Real.exp (-(p : ℝ)*((n-(d+1) : ℕ) : ℝ)*(x+y) - (p : ℝ)*((n-(d+1) : ℕ) : ℝ)^2) ≤ w)
    (hδ : ∀ x y : ℝ,0 < x → 0 < y → (x,y) ∈ B →
      e85 d x*e85 d y ≤ ENNReal.ofReal δ) :
    (∑ M : {M : PartialMatching n // M.pairs.card=d+1},
      (Measure.pi fun _ : Fin n × Fin n=>f24 p) (e13 M B)) ≤
      ((n.choose (n-(d+1)) : ENNReal)^2*((d+1 : ℕ) : ENNReal)) *
        (ENNReal.ofReal w*(ENNReal.ofReal δ *
          ENNReal.ofReal (b86*Real.log ((d+1 : ℕ) : ℝ)))):=by
  let u:=n-(d+1)
  have h1:=c58 p n d hn B hB
  have h2:=c35 p d u B w hw
  have h3:=a70 p hp d 0 (d+1) rfl Set.univ MeasurableSet.univ B δ
    (fun x y hx hy hxy=>⟨Set.mem_univ _,hδ x y hx hy hxy⟩)
  have h4:=e31 p hp d 0 (d+1) Set.univ MeasurableSet.univ
  have h5 : d49 d 0 (d+1) p Set.univ ≤
      ENNReal.ofReal (b86*Real.log ((d+1 : ℕ) : ℝ)) :=
    (a37 d 0 (d+1) p Set.univ).trans (by
      rw [Set.univ_inter]
      exact b85 (m:=d+1) (n:=d+1) (by omega) (by omega) ⟨hp,p.2.2⟩)
  have hfac : ((d+1).factorial : ENNReal)*ENNReal.ofReal ((d.factorial : ℝ)⁻¹) =
      ((d+1 : ℕ) : ENNReal):=by
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_natCast]
    congr 1
    rw [Nat.factorial_succ,Nat.cast_mul,mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
  calc
    _ ≤ ((n.choose u : ENNReal)^2*((d+1).factorial : ENNReal)) *
        (ENNReal.ofReal (p : ℝ)^(d+1)*d12 d u p B):=h1
    _ ≤ ((n.choose u : ENNReal)^2*((d+1).factorial : ENNReal)) *
        (ENNReal.ofReal (p : ℝ)^(d+1)*(ENNReal.ofReal w*(ENNReal.ofReal δ *
          (ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2) *
          (∫⁻ z in Set.Ioc 0 ((p : ℝ)*((d+1 : ℕ) : ℝ)^2),
            ENNReal.ofReal ((p : ℝ)⁻¹^(d+1)*z^d)*e69 d 0 p Set.univ z *
              ENNReal.ofReal (Real.log ((p : ℝ)*((d+1 : ℕ) : ℝ)^2/z))))))) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl (h2.trans (mul_le_mul' le_rfl h3)))
    _=((n.choose u : ENNReal)^2*((d+1).factorial : ENNReal)) *
        (ENNReal.ofReal w*(ENNReal.ofReal δ*(ENNReal.ofReal ((d.factorial : ℝ)⁻¹) *
          d49 d 0 (d+1) p Set.univ))):=by
      rw [← h4]; ring
    _ ≤ ((n.choose u : ENNReal)^2*((d+1).factorial : ENNReal)) *
        (ENNReal.ofReal w*(ENNReal.ofReal δ*(ENNReal.ofReal ((d.factorial : ℝ)⁻¹) *
          ENNReal.ofReal (b86*Real.log ((d+1 : ℕ) : ℝ))))) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl h5)))
    _=_:=by
      rw [← hfac]; ring
lemma a90 {n : ℕ} (hn : 0 < n) (p : unitInterval) (K : ℝ) :
    {z : d51 n | ∃ M : PartialMatching n,
        IsPartialStable (c18 z).1 (c18 z).2 M ∧
          M.pairs.card=n ∧
          ((p : ℝ)*∑ e ∈ M.pairs,(z e).2.1 ≤ K ∨ (p : ℝ)*∑ e ∈ M.pairs,(z e).2.2 ≤ K)} ⊆
      c6 n p (1/2) ∪
        ⋃ M : {M : PartialMatching n // M.pairs.card=n},
          (e13 M.val {xy | (p : ℝ)*xy.1 ≤ K ∧ (n : ℝ)/2 ≤ (p : ℝ)*xy.1*xy.2} ∪
           e13 M.val {xy | (p : ℝ)*xy.2 ≤ K ∧ (n : ℝ)/2 ≤ (p : ℝ)*xy.1*xy.2}):=by
  intro z ⟨M,hM,hcard,hK⟩
  by_cases hz : (p : ℝ)*(∑ e ∈ M.pairs,(z e).2.1)*(∑ e ∈ M.pairs,(z e).2.2) < (n : ℝ)/2
  · refine Or.inl (Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨⟨M,hcard⟩,hM,Or.inr ?_⟩⟩)
    simp only [Nat.sub_self,Nat.cast_zero,add_zero]
    linarith
  · refine Or.inr (Set.mem_iUnion.mpr ⟨⟨M,hcard⟩,?_⟩)
    have hz' : (n : ℝ)/2 ≤ (p : ℝ)*(∑ e ∈ M.pairs,(z e).2.1)*(∑ e ∈ M.pairs,(z e).2.2) :=
      not_lt.mp hz
    rcases hK with h | h
    · exact Or.inl ⟨hM,h,hz'⟩
    · exact Or.inr ⟨hM,h,hz'⟩
lemma b28 (p : unitInterval) (hp : 0 < (p : ℝ)) (d : ℕ) (hd : 3 ≤ d)
    {K γ : ℝ} (hK : 0 < K)
    (hcap : ∀ (d : ℕ) (T : ℝ),0 < T → e85 d T ≤ ENNReal.ofReal
        (Real.exp (-γ*(d+1 : ℕ)) +
          Real.exp (-((d+1 : ℕ) : ℝ)*Real.exp (-((1+1)*(d+1 : ℕ)/T))))) :
    e45 (d+1) p (⋃ M : {M : PartialMatching (d+1) // M.pairs.card=d+1},
          (e13 M.val {xy | (p : ℝ)*xy.1 ≤ K ∧ ((d+1 : ℕ) : ℝ)/2 ≤ (p : ℝ)*xy.1*xy.2} ∪
           e13 M.val {xy | (p : ℝ)*xy.2 ≤ K ∧ ((d+1 : ℕ) : ℝ)/2 ≤ (p : ℝ)*xy.1*xy.2})) ≤
      ENNReal.ofReal (2*(((d+1 : ℕ) : ℝ)*(b86*Real.log ((d+1 : ℕ) : ℝ) *
        (Real.exp (-γ*(d+1 : ℕ))+Real.exp (-((d+1 : ℕ) : ℝ)*Real.exp (-(4*K))))))):=by
  classical
  have : Finite (PartialMatching (d+1)):=(e66 (d+1) p 0).2.1
  letI : Fintype (PartialMatching (d+1)):=Fintype.ofFinite _
  set δ:=Real.exp (-γ*(d+1 : ℕ))+Real.exp (-((d+1 : ℕ) : ℝ)*Real.exp (-(4*K))) with hδ
  have hn0 : (0 : ℝ) < ((d+1 : ℕ) : ℝ):=by positivity
  have hcapB (y : ℝ) (hy : 0 < y) (hyK : ((d+1 : ℕ) : ℝ)/(2*K) ≤ y) :
      e85 d y ≤ ENNReal.ofReal δ:=by
    refine (hcap d y hy).trans (ENNReal.ofReal_le_ofReal (add_le_add le_rfl ?_))
    apply Real.exp_le_exp.mpr
    have h1 : (2*((d+1 : ℕ) : ℝ)) / y ≤ 4*K:=by
      rw [div_le_iff₀ hy]
      have:=(div_le_iff₀ (by positivity : (0:ℝ) < 2*K)).mp hyK
      nlinarith
    have h2 : Real.exp (-(4*K)) ≤ Real.exp (-((1+1)*((d+1 : ℕ) : ℝ)/y)) :=
      Real.exp_le_exp.mpr (by norm_num at h1 ⊢; linarith)
    nlinarith
  have m1 : Measurable (fun xy : ℝ × ℝ=>(p : ℝ)*xy.1):=by fun_prop
  have m2 : Measurable (fun xy : ℝ × ℝ=>(p : ℝ)*xy.2):=by fun_prop
  have m3 : Measurable (fun xy : ℝ × ℝ=>(p : ℝ)*xy.1*xy.2):=by fun_prop
  have hmeas1 : MeasurableSet {xy : ℝ × ℝ | (p : ℝ)*xy.1 ≤ K ∧ ((d+1 : ℕ) : ℝ)/2 ≤ (p : ℝ)*xy.1*xy.2} :=
    (measurableSet_le m1 measurable_const).inter (measurableSet_le measurable_const m3)
  have hmeas2 : MeasurableSet {xy : ℝ × ℝ | (p : ℝ)*xy.2 ≤ K ∧ ((d+1 : ℕ) : ℝ)/2 ≤ (p : ℝ)*xy.1*xy.2} :=
    (measurableSet_le m2 measurable_const).inter (measurableSet_le measurable_const m3)
  have hw : ∀ (x y : ℝ),
      Real.exp (-(p : ℝ)*(((d+1)-(d+1) : ℕ) : ℝ)*(x+y) - (p : ℝ)*((((d+1)-(d+1) : ℕ) : ℝ))^2) ≤ 1:=by
    intro x y; simp
  have h1:=e18 p hp (d+1) d le_rfl hd _ hmeas1 1 δ (fun x y _ _ _=>hw x y)
    (fun x y hx hy ⟨hpx,hxy⟩=>by
      refine (mul_le_of_le_one_left' (c52 d x)).trans (hcapB y hy ?_)
      rw [div_le_iff₀ (by positivity)]
      have hpx0 : 0 < (p : ℝ)*x:=by positivity
      nlinarith)
  have h2:=e18 p hp (d+1) d le_rfl hd _ hmeas2 1 δ (fun x y _ _ _=>hw x y)
    (fun x y hx hy ⟨hpy,hxy⟩=>by
      refine (mul_le_of_le_one_right' (c52 d y)).trans (hcapB x hx ?_)
      rw [div_le_iff₀ (by positivity)]
      have hpy0 : 0 < (p : ℝ)*y:=by positivity
      nlinarith)
  simp only [Nat.sub_self,Nat.choose_zero_right,Nat.cast_one,one_pow,one_mul,
    ENNReal.ofReal_one] at h1 h2
  calc
    _ ≤ ∑ M : {M : PartialMatching (d+1) // M.pairs.card=d+1},
        ((Measure.pi fun _ : Fin (d+1) × Fin (d+1)=>f24 p)
          (e13 M.val {xy | (p : ℝ)*xy.1 ≤ K ∧ ((d+1 : ℕ) : ℝ)/2 ≤ (p : ℝ)*xy.1*xy.2}) +
         (Measure.pi fun _ : Fin (d+1) × Fin (d+1)=>f24 p)
          (e13 M.val {xy | (p : ℝ)*xy.2 ≤ K ∧ ((d+1 : ℕ) : ℝ)/2 ≤ (p : ℝ)*xy.1*xy.2})) :=
      (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun M _=>measure_union_le _ _)
    _=_:=Finset.sum_add_distrib
    _ ≤ _:=add_le_add h1 h2
    _=_:=by
      have hA : 0 ≤ b86:=by unfold b86; positivity
      have hL : 0 ≤ Real.log ((d+1 : ℕ) : ℝ):=Real.log_nonneg (by exact_mod_cast (show 1 ≤ d+1 by omega))
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_mul hn0.le,
        ENNReal.ofReal_mul (mul_nonneg hA hL),ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat]
      ring
lemma c45 (n : ℕ) (hn : 4 ≤ n) (p : unitInterval) (hp : 0 < (p : ℝ))
    {K γ : ℝ} (hK : 0 < K)
    (hcap : ∀ (d : ℕ) (T : ℝ),0 < T → e85 d T ≤ ENNReal.ofReal
        (Real.exp (-γ*(d+1 : ℕ)) +
          Real.exp (-((d+1 : ℕ) : ℝ)*Real.exp (-((1+1)*(d+1 : ℕ)/T))))) :
    e45 n p {z : d51 n | ∃ M : PartialMatching n,
        IsPartialStable (c18 z).1 (c18 z).2 M ∧
          M.pairs.card=n ∧
          ((p : ℝ)*∑ e ∈ M.pairs,(z e).2.1 ≤ K ∨ (p : ℝ)*∑ e ∈ M.pairs,(z e).2.2 ≤ K)} ≤
      e45 n p (c6 n p (1/2)) +
      ENNReal.ofReal (2*((n : ℝ)*(b86*Real.log (n : ℝ) *
        (Real.exp (-γ*(n : ℕ))+Real.exp (-(n : ℝ)*Real.exp (-(4*K))))))):=by
  obtain ⟨d,rfl⟩ : ∃ d,n=d+1:=⟨n-1,by omega⟩
  refine (measure_mono (a90 (by omega) p K)).trans ?_
  refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
  exact b28 p hp d (by omega) hK hcap
lemma d4 {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) (p : ∀ i,unitInterval)
    (hc : Tendsto (fun i=>(p i : ℝ)*(ns i : ℝ)) atTop atTop) {K : ℝ} (hK : 0 < K) :
    Tendsto (fun i=>e45 (ns i) (p i) {z : d51 (ns i) |
      ∃ M : PartialMatching (ns i),
        IsPartialStable (c18 z).1 (c18 z).2 M ∧
          M.pairs.card=ns i ∧
          ((p i : ℝ)*∑ e ∈ M.pairs,(z e).2.1 ≤ K ∨
            (p i : ℝ)*∑ e ∈ M.pairs,(z e).2.2 ≤ K)}) atTop (𝓝 0):=by
  obtain ⟨γ,hγ,hcap⟩:=e77 (h:=(1 : ℝ)) one_pos
  have h₁:=b68 hns p hc (θ:=1/2) (by norm_num) (by norm_num)
  have hκ : 0 < Real.exp (-(4*K)):=Real.exp_pos _
  have hA : 0 ≤ b86:=by unfold b86; positivity
  have t1:=(a35 γ hγ 2).comp hns
  have t2:=(a35 (Real.exp (-(4*K))) hκ 2).comp hns
  have hV : Tendsto (fun i=>ENNReal.ofReal (2*b86 *
      ((ns i : ℝ)^2*Real.exp (-γ*(ns i : ℝ)) +
        (ns i : ℝ)^2*Real.exp (-Real.exp (-(4*K))*(ns i : ℝ))))) atTop (𝓝 0):=by
    have:=(t1.add t2).const_mul (2*b86)
    simpa using ENNReal.tendsto_ofReal this
  have hsum:=h₁.add hV
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _=>bot_le) ?_
  filter_upwards [hns.eventually_ge_atTop 4,hc.eventually_ge_atTop 1] with i hni hci
  have hp : 0 < (p i : ℝ):=pos_of_mul_pos_left (by linarith [hci]) (Nat.cast_nonneg _)
  refine (c45 (ns i) hni (p i) hp hK hcap).trans (add_le_add le_rfl ?_)
  apply ENNReal.ofReal_le_ofReal
  have hn : (0 : ℝ) ≤ ns i:=Nat.cast_nonneg _
  have hlog : Real.log (ns i : ℝ) ≤ ns i:=by
    rcases hn.eq_or_lt with h | h
    · rw [← h]; simp
    · exact (Real.log_le_sub_one_of_pos h).trans (by linarith)
  have hlog0 : 0 ≤ Real.log (ns i : ℝ):=Real.log_nonneg (by exact_mod_cast (show 1 ≤ ns i by omega))
  have e1:=Real.exp_nonneg (-γ*((ns i : ℕ) : ℝ))
  have e2:=Real.exp_nonneg (-(ns i : ℝ)*Real.exp (-(4*K)))
  calc
    _ ≤ 2*((ns i : ℝ)*(b86*(ns i : ℝ) *
        (Real.exp (-γ*((ns i : ℕ) : ℝ))+Real.exp (-(ns i : ℝ)*Real.exp (-(4*K)))))):=by
      gcongr
    _=_:=by
      have : Real.exp (-(ns i : ℝ)*Real.exp (-(4*K)))=Real.exp (-Real.exp (-(4*K))*(ns i : ℝ)):=by
        congr 1; ring
      rw [this]; ring
def f26 {m u : ℕ} (i j : Fin m) (h : i ≠ j) : d30 m u :=
  ⟨(.inl i,.inl j),by
    rintro ⟨k,hk⟩
    simp only [e22,Prod.mk.injEq,Sum.inl.injEq] at hk
    exact h (hk.1.symm.trans hk.2)⟩
abbrev f21 (m : ℕ):={k : Fin m × Fin m // k.1 ≠ k.2}
lemma c83 {m : ℕ} (g : Fin m → Fin m → ℝ) :
    ∑ k : f21 m,g k.1.1 k.1.2=∑ i,∑ j ∈ Finset.univ.erase i,g i j:=by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun k : Fin m × Fin m=>k.1 ≠ k.2)
    (by simp) (fun k : Fin m × Fin m=>g k.1 k.2),Finset.sum_filter,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [← Finset.sum_filter,Finset.filter_ne]
noncomputable def f12 {m u : ℕ} (x y : Fin m → unitInterval)
    (off : d30 m u → Bool × ℝ × ℝ) : ℝ :=
  ∑ k : f21 m,e10 (e64 (x k.1.1) (y k.1.2))
    (off (f26 k.1.1 k.1.2 k.2))
def d77 (x y : unitInterval) : Set (Bool × ℝ × ℝ) :=
  {true} ×ˢ (Set.Ici (x : ℝ) ×ˢ Set.Iio (y : ℝ))
noncomputable def e55 {m u : ℕ} (x y : Fin m → unitInterval)
    (off : d30 m u → Bool × ℝ × ℝ) : ℝ :=
  ∑ k : f21 m,e10 (d77 (x k.1.2) (y k.1.1))
    (off (f26 k.1.2 k.1.1 k.2.symm))
lemma d7 {n m u : ℕ} (M : PartialMatching n) (f g : Fin n ≃ Fin m ⊕ Fin u)
    (hlabel : ∀ a b,(a,b) ∈ M.pairs ↔ ∃ i,f a=.inl i ∧ g b=.inl i)
    (z : Fin n × Fin n → Bool × ℝ × ℝ)
    (hX : ∀ i,Function.Injective fun j=>(z (i,j)).2.1)
    (hY : ∀ j,Function.Injective fun i=>(z (i,j)).2.2)
    (hx : ∀ i j,(z (i,j)).2.1 ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ j i,(z (i,j)).2.2 ∈ Set.Icc (0 : ℝ) 1)
    (hM : IsPartialStable (c18 z).1 (c18 z).2 M) :
    (totalWifeRank (c18 z).1 (c18 z).2 M : ℝ)=m +
      f12 (u:=u) (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1)
        (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2)
        (fun e=>z (f.symm e.val.1,g.symm e.val.2)):=by
  classical
  let a (i : Fin m):=f.symm (.inl i)
  let b (i : Fin m):=g.symm (.inl i)
  let X (i : Fin m):=(z (a i,b i)).2.1
  let Y (i : Fin m):=(z (a i,b i)).2.2
  let P:=(c18 z).1
  let A:=(c18 z).2
  have hm (i : Fin m) : (a i,b i) ∈ M.pairs :=
    (hlabel _ _).mpr ⟨i,f.apply_symm_apply _,g.apply_symm_apply _⟩
  let em : Fin m ↪ Fin n × Fin n :=
    ⟨fun i=>(a i,b i),fun i j he=>Sum.inl_injective (f.symm.injective (congrArg Prod.fst he))⟩
  have he : M.pairs=Finset.univ.map em:=by
    ext ⟨a',b'⟩
    simp only [Finset.mem_map,Finset.mem_univ,true_and]
    constructor
    · intro h
      obtain ⟨i,hf,hg⟩:=(hlabel a' b').mp h
      exact ⟨i,Prod.ext (f.symm_apply_eq.mpr hf.symm) (g.symm_apply_eq.mpr hg.symm)⟩
    · rintro ⟨i,hi⟩
      exact hi ▸ hm i
  have hxcmp (i : Fin n) (v w : Fin n) :
      P.manRank i v < P.manRank i w ↔ (z (i,v)).2.1 < (z (i,w)).2.1 :=
    d39 _ (hX i) v w
  have hycmp (j : Fin n) (v w : Fin n) :
      P.womanRank j v < P.womanRank j w ↔ (z (v,j)).2.2 < (z (w,j)).2.2 :=
    d39 _ (hY j) v w
  have hpl (i : Fin m) (w' : Fin n) (h : (a i,w') ∈ M.pairs) : w'=b i:=by
    obtain ⟨i',hi',hw'⟩:=(hlabel _ _).mp h
    have : f (a i)=.inl i:=f.apply_symm_apply _
    rw [this] at hi'
    have hii:=Sum.inl.inj hi'
    subst hii
    exact g.eq_symm_apply.mpr hw'
  have hpr (j : Fin m) (m' : Fin n) (h : (m',b j) ∈ M.pairs) : m'=a j:=by
    obtain ⟨i',hm',hj'⟩:=(hlabel _ _).mp h
    have : g (b j)=.inl j:=g.apply_symm_apply _
    rw [this] at hj'
    have hii:=Sum.inl.inj hj'
    subst hii
    exact f.eq_symm_apply.mpr hm'
  have hpr' (v : Fin n) (hv : ∀ j,v ≠ b j) (m' : Fin n) : (m',v) ∉ M.pairs:=by
    intro h
    obtain ⟨i',_,hg⟩:=(hlabel _ _).mp h
    exact hv i' (g.eq_symm_apply.mpr hg)
  have hcount (i : Fin m) :
      (Finset.univ.filter fun v=>A (a i,v)=true ∧ P.manRank (a i) v < P.manRank (a i) (b i)).card =
      ((Finset.univ.erase i).filter fun j =>
        z (a i,b j) ∈ e64 (e97 (X i)) (e97 (Y j))).card:=by
    symm
    refine Finset.card_bij (fun j _=>b j) ?_ ?_ ?_
    · intro j hj
      obtain ⟨hj1,hj2⟩:=Finset.mem_filter.mp hj
      obtain ⟨hz1,hz2,hz3⟩:=hj2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
      · exact (Set.mem_singleton_iff.mp hz1)
      · rw [hxcmp]
        have:=hz2
        simp only [Set.mem_Iio] at this
        rwa [e19 (hx (a i) (b i))] at this
    · intro j₁ _ j₂ _ h
      exact Sum.inl_injective (g.symm.injective h)
    · intro v hv
      obtain ⟨_,hA,hr⟩:=Finset.mem_filter.mp hv
      have hvmatched : ∃ j,v=b j:=by
        by_contra hcon
        push_neg at hcon
        refine hM.2 (a i) v ⟨hA,?_,fun m' hm'=>(hpr' v hcon m' hm').elim⟩
        intro w' hw'
        rw [hpl i w' hw']
        exact hr
      obtain ⟨j,rfl⟩:=hvmatched
      have hji : j ≠ i:=by
        rintro rfl
        exact lt_irrefl _ hr
      have hxlt : (z (a i,b j)).2.1 < X i:=(hxcmp _ _ _).mp hr
      have hylt : ¬ (z (a i,b j)).2.2 < Y j:=by
        intro hyl
        refine hM.2 (a i) (b j) ⟨hA,?_,?_⟩
        · intro w' hw'
          rw [hpl i w' hw']
          exact hr
        · intro m' hm'
          rw [hpr j m' hm']
          exact (hycmp _ _ _).mpr hyl
      refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hji,Finset.mem_univ _⟩,?_⟩,rfl⟩
      refine ⟨hA,?_,?_⟩
      · show (z (a i,b j)).2.1 < ((e97 (X i) : unitInterval) : ℝ)
        rw [e19 (hx (a i) (b i))]; exact hxlt
      · show ((e97 (Y j) : unitInterval) : ℝ) ≤ (z (a i,b j)).2.2
        rw [e19 (hy (b j) (a j))]; exact not_lt.mp hylt
  have hW : (totalWifeRank P A M : ℝ)=∑ i : Fin m,(1+((Finset.univ.filter fun v =>
      A (a i,v)=true ∧ P.manRank (a i) v < P.manRank (a i) (b i)).card : ℝ)):=by
    unfold totalWifeRank
    rw [he,Finset.sum_map,Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _=>?_
    simp only [wifeRank,Nat.cast_add,Nat.cast_one]
    rfl
  have hC : f12 (u:=u) (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1)
        (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2)
        (fun e=>z (f.symm e.val.1,g.symm e.val.2)) =
      ∑ i : Fin m,(((Finset.univ.erase i).filter fun j =>
        z (a i,b j) ∈ e64 (e97 (X i)) (e97 (Y j))).card : ℝ):=by
    unfold f12
    have hk : ∀ k : f21 m,e10
        (e64 ((e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1) k.1.1)
          ((e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2) k.1.2))
        ((fun e : d30 m u=>z (f.symm e.val.1,g.symm e.val.2))
          (f26 k.1.1 k.1.2 k.2)) =
        (fun i j : Fin m=>if h : i ≠ j then e10
          (e64 (e97 (X i)) (e97 (Y j))) (z (a i,b j)) else 0)
          k.1.1 k.1.2:=fun k=>by
      simp only [dif_pos k.2]; rfl
    rw [Finset.sum_congr rfl (fun k _=>hk k)]
    refine (c83 (fun i j : Fin m=>if h : i ≠ j then e10
          (e64 (e97 (X i)) (e97 (Y j))) (z (a i,b j)) else 0)).trans ?_
    refine Finset.sum_congr rfl fun i _=>?_
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun j hj=>?_
    rw [dif_pos (Finset.ne_of_mem_erase hj).symm]
    simp only [e10,Set.indicator_apply]
  rw [hW,hC,Finset.sum_add_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i _=>?_
  exact_mod_cast hcount i
lemma c20 {n m u : ℕ} (M : PartialMatching n) (f g : Fin n ≃ Fin m ⊕ Fin u)
    (hlabel : ∀ a b,(a,b) ∈ M.pairs ↔ ∃ i,f a=.inl i ∧ g b=.inl i)
    (z : Fin n × Fin n → Bool × ℝ × ℝ)
    (hX : ∀ i,Function.Injective fun j=>(z (i,j)).2.1)
    (hY : ∀ j,Function.Injective fun i=>(z (i,j)).2.2)
    (hx : ∀ i j,(z (i,j)).2.1 ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ j i,(z (i,j)).2.2 ∈ Set.Icc (0 : ℝ) 1)
    (hM : IsPartialStable (c18 z).1 (c18 z).2 M) :
    (totalHusbandRank (c18 z).1 (c18 z).2 M : ℝ)=m +
      e55 (u:=u) (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1)
        (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2)
        (fun e=>z (f.symm e.val.1,g.symm e.val.2)):=by
  classical
  let a (i : Fin m):=f.symm (.inl i)
  let b (i : Fin m):=g.symm (.inl i)
  let X (i : Fin m):=(z (a i,b i)).2.1
  let Y (i : Fin m):=(z (a i,b i)).2.2
  let P:=(c18 z).1
  let A:=(c18 z).2
  have hm (i : Fin m) : (a i,b i) ∈ M.pairs :=
    (hlabel _ _).mpr ⟨i,f.apply_symm_apply _,g.apply_symm_apply _⟩
  let em : Fin m ↪ Fin n × Fin n :=
    ⟨fun i=>(a i,b i),fun i j he=>Sum.inl_injective (f.symm.injective (congrArg Prod.fst he))⟩
  have he : M.pairs=Finset.univ.map em:=by
    ext ⟨a',b'⟩
    simp only [Finset.mem_map,Finset.mem_univ,true_and]
    constructor
    · intro h
      obtain ⟨i,hf,hg⟩:=(hlabel a' b').mp h
      exact ⟨i,Prod.ext (f.symm_apply_eq.mpr hf.symm) (g.symm_apply_eq.mpr hg.symm)⟩
    · rintro ⟨i,hi⟩
      exact hi ▸ hm i
  have hxcmp (i : Fin n) (v w : Fin n) :
      P.manRank i v < P.manRank i w ↔ (z (i,v)).2.1 < (z (i,w)).2.1 :=
    d39 _ (hX i) v w
  have hycmp (j : Fin n) (v w : Fin n) :
      P.womanRank j v < P.womanRank j w ↔ (z (v,j)).2.2 < (z (w,j)).2.2 :=
    d39 _ (hY j) v w
  have hpl (i : Fin m) (w' : Fin n) (h : (a i,w') ∈ M.pairs) : w'=b i:=by
    obtain ⟨i',hi',hw'⟩:=(hlabel _ _).mp h
    have : f (a i)=.inl i:=f.apply_symm_apply _
    rw [this] at hi'
    have hii:=Sum.inl.inj hi'
    subst hii
    exact g.eq_symm_apply.mpr hw'
  have hpr (j : Fin m) (m' : Fin n) (h : (m',b j) ∈ M.pairs) : m'=a j:=by
    obtain ⟨i',hm',hj'⟩:=(hlabel _ _).mp h
    have : g (b j)=.inl j:=g.apply_symm_apply _
    rw [this] at hj'
    have hii:=Sum.inl.inj hj'
    subst hii
    exact f.eq_symm_apply.mpr hm'
  have hpl' (v : Fin n) (hv : ∀ j,v ≠ a j) (w' : Fin n) : (v,w') ∉ M.pairs:=by
    intro h
    obtain ⟨i',hf,_⟩:=(hlabel _ _).mp h
    exact hv i' (f.eq_symm_apply.mpr hf)
  have hmatchedm (v : Fin n) : (∃ j,v=a j) ∨ ∀ j,v ≠ a j:=by
    by_cases h : ∃ j,v=a j
    · exact Or.inl h
    · push_neg at h; exact Or.inr h
  have hcount (i : Fin m) :
      (Finset.univ.filter fun v=>A (v,b i)=true ∧ P.womanRank (b i) v < P.womanRank (b i) (a i)).card =
      ((Finset.univ.erase i).filter fun j =>
        z (a j,b i) ∈ d77 (e97 (X j)) (e97 (Y i))).card:=by
    symm
    refine Finset.card_bij (fun j _=>a j) ?_ ?_ ?_
    · intro j hj
      obtain ⟨hj1,hj2⟩:=Finset.mem_filter.mp hj
      obtain ⟨hz1,hz2,hz3⟩:=hj2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
      · exact (Set.mem_singleton_iff.mp hz1)
      · rw [hycmp]
        have:=hz3
        simp only [Set.mem_Iio] at this
        rwa [e19 (hy (b i) (a i))] at this
    · intro j₁ _ j₂ _ h
      exact Sum.inl_injective (f.symm.injective h)
    · intro v hv
      obtain ⟨_,hA,hr⟩:=Finset.mem_filter.mp hv
      have hvmatched : ∃ j,v=a j:=by
        by_contra hcon
        push_neg at hcon
        refine hM.2 v (b i) ⟨hA,fun w' hw'=>(hpl' v hcon w' hw').elim,?_⟩
        intro m' hm'
        rw [hpr i m' hm']
        exact hr
      obtain ⟨j,rfl⟩:=hvmatched
      have hji : j ≠ i:=by
        rintro rfl
        exact lt_irrefl _ hr
      have hylt : (z (a j,b i)).2.2 < Y i:=(hycmp _ _ _).mp hr
      have hxlt : ¬ (z (a j,b i)).2.1 < X j:=by
        intro hxl
        refine hM.2 (a j) (b i) ⟨hA,?_,?_⟩
        · intro w' hw'
          rw [hpl j w' hw']
          exact (hxcmp _ _ _).mpr hxl
        · intro m' hm'
          rw [hpr i m' hm']
          exact hr
      refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hji,Finset.mem_univ _⟩,?_⟩,rfl⟩
      refine ⟨hA,?_,?_⟩
      · show ((e97 (X j) : unitInterval) : ℝ) ≤ (z (a j,b i)).2.1
        rw [e19 (hx (a j) (b j))]; exact not_lt.mp hxlt
      · show (z (a j,b i)).2.2 < ((e97 (Y i) : unitInterval) : ℝ)
        rw [e19 (hy (b i) (a i))]; exact hylt
  have hW : (totalHusbandRank P A M : ℝ)=∑ i : Fin m,(1+((Finset.univ.filter fun v =>
      A (v,b i)=true ∧ P.womanRank (b i) v < P.womanRank (b i) (a i)).card : ℝ)):=by
    unfold totalHusbandRank
    rw [he,Finset.sum_map,Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _=>?_
    simp only [husbandRank,Nat.cast_add,Nat.cast_one]
    rfl
  have hC : e55 (u:=u) (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1)
        (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2)
        (fun e=>z (f.symm e.val.1,g.symm e.val.2)) =
      ∑ i : Fin m,(((Finset.univ.erase i).filter fun j =>
        z (a j,b i) ∈ d77 (e97 (X j)) (e97 (Y i))).card : ℝ):=by
    unfold e55
    have hk : ∀ k : f21 m,e10
        (d77 ((e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1) k.1.2)
          ((e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2) k.1.1))
        ((fun e : d30 m u=>z (f.symm e.val.1,g.symm e.val.2))
          (f26 k.1.2 k.1.1 k.2.symm)) =
        (fun i j : Fin m=>if h : i ≠ j then e10
          (d77 (e97 (X j)) (e97 (Y i))) (z (a j,b i)) else 0)
          k.1.1 k.1.2:=fun k=>by
      simp only [dif_pos k.2]; rfl
    rw [Finset.sum_congr rfl (fun k _=>hk k)]
    refine (c83 (fun i j : Fin m=>if h : i ≠ j then e10
          (d77 (e97 (X j)) (e97 (Y i))) (z (a j,b i)) else 0)).trans ?_
    refine Finset.sum_congr rfl fun i _=>?_
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun j hj=>?_
    rw [dif_pos (Finset.ne_of_mem_erase hj).symm]
    simp only [e10,Set.indicator_apply]
  rw [hW,hC,Finset.sum_add_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i _=>?_
  exact_mod_cast hcount i
lemma d76 {ι κ : Type*} [Fintype ι] [Fintype κ] (φ : κ → ι)
    (hφ : Function.Injective φ)
    (ν : ι → Measure (Bool × ℝ × ℝ)) [∀ i,IsProbabilityMeasure (ν i)]
    (E : ι → Set (Bool × ℝ × ℝ)) (hE : ∀ i,MeasurableSet (E i))
    (R : κ → Set (Bool × ℝ × ℝ)) (hR : ∀ k,MeasurableSet (R k)) {v : ℝ} (hv : 0 < v) :
    (Measure.pi ν) (Set.univ.pi E ∩ {w | v ≤ |(∑ k,e10 (R k) (w (φ k))) -
        ∑ k,(ProbabilityTheory.cond (ν (φ k)) (E (φ k))).real (R k)|}) ≤
      ENNReal.ofReal (2*Real.exp (-v^2/(4*((∑ k,(ProbabilityTheory.cond (ν (φ k)) (E (φ k))).real (R k))+v)))) *
        (Measure.pi ν) (Set.univ.pi E):=by
  classical
  set S:=Set.univ.pi E with hSdef
  have hS : MeasurableSet S:=MeasurableSet.univ_pi hE
  by_cases h0 : (Measure.pi ν) S=0
  · have : (Measure.pi ν) (S ∩ {w | v ≤ |(∑ k,e10 (R k) (w (φ k))) -
        ∑ k,(ProbabilityTheory.cond (ν (φ k)) (E (φ k))).real (R k)|})=0 :=
      measure_mono_null Set.inter_subset_left h0
    rw [this]; exact bot_le
  have hνE : ∀ i,ν i (E i) ≠ 0:=by
    intro i hi
    apply h0
    rw [hSdef,Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  have hprob : ∀ i,IsProbabilityMeasure (ProbabilityTheory.cond (ν i) (E i)) :=
    fun i=>ProbabilityTheory.cond_isProbabilityMeasure (hνE i)
  have hcond : ProbabilityTheory.cond (Measure.pi ν) S =
      Measure.pi (fun i=>ProbabilityTheory.cond (ν i) (E i)):=d16 ν E hE
  set μ':=Measure.pi (fun i=>ProbabilityTheory.cond (ν i) (E i)) with hμ'
  let R'' : ι → Set (Bool × ℝ × ℝ):=fun i=>if h : ∃ k,φ k=i then R h.choose else ∅
  have hR'' (k : κ) : R'' (φ k)=R k:=by
    have h : ∃ k',φ k'=φ k:=⟨k,rfl⟩
    simp only [R'',dif_pos h]
    rw [hφ h.choose_spec]
  have hmeas'' (i : ι) : MeasurableSet (R'' i):=by
    by_cases h : ∃ k,φ k=i
    · simp only [R'',dif_pos h]; exact hR _
    · simp only [R'',dif_neg h]; exact MeasurableSet.empty
  have hind0:=ProbabilityTheory.iIndepFun_pi (μ:=fun i=>ProbabilityTheory.cond (ν i) (E i))
    (X:=fun i (t : Bool × ℝ × ℝ)=>e10 (R'' i) t)
    (fun i=>(measurable_const.indicator (hmeas'' i)).aemeasurable)
  have hind1:=hind0.precomp hφ
  let E' (k : κ) : Set (ι → Bool × ℝ × ℝ):=(fun w=>w (φ k)) ⁻¹' R k
  have hE' (k : κ) : MeasurableSet (E' k):=(measurable_pi_apply (φ k)) (hR k)
  have hbv (k : κ) (w : ι → Bool × ℝ × ℝ) : e10 (E' k) w=e10 (R k) (w (φ k)):=by
    simp only [e10,E',Set.indicator_apply,Set.mem_preimage]
  have hind : ProbabilityTheory.iIndepFun (fun k w=>e10 (E' k) w) μ':=by
    refine hind1.congr (fun k=>Filter.Eventually.of_forall fun w=>?_)
    show e10 (R'' (φ k)) (w (φ k))=e10 (E' k) w
    rw [hbv,hR'']
  have hreal (k : κ) : μ'.real (E' k)=(ProbabilityTheory.cond (ν (φ k)) (E (φ k))).real (R k):=by
    simp only [Measure.real,E']
    rw [(measurePreserving_eval (fun i=>ProbabilityTheory.cond (ν i) (E i)) (φ k)).measure_preimage
      (hR k).nullMeasurableSet]
  have htail:=d95 μ' Finset.univ E' hE' hind hv
  simp only [hreal,hbv] at htail
  calc
    _=(ProbabilityTheory.cond (Measure.pi ν) S) {w | v ≤ |(∑ k,e10 (R k) (w (φ k))) -
        ∑ k,(ProbabilityTheory.cond (ν (φ k)) (E (φ k))).real (R k)|}*(Measure.pi ν) S:=by
      rw [ProbabilityTheory.cond_mul_eq_inter' hS (measure_ne_top _ _)]
    _ ≤ _:=by
      rw [hcond]
      exact mul_le_mul' htail le_rfl
lemma b15 (p x y : unitInterval)
    (h : 0 < 1 - (p : ℝ)*(x : ℝ)*(y : ℝ)) :
    ProbabilityTheory.cond (f24 p) (d83 (some x) (some y))
      (d77 x y) =
      ENNReal.ofReal ((p : ℝ)*(1-x)*y / (1-(p : ℝ)*x*y)):=by
  have:=b76
  have : IsProbabilityMeasure (f24 p):=by unfold f24; infer_instance
  let E:=d83 (some x) (some y)
  let R:=d77 x y
  have hE : MeasurableSet E:=((measurableSet_singleton _).prod
    (measurableSet_Iio.prod measurableSet_Iio)).compl
  have hsub : R ⊆ E:=by
    intro z hz hbad
    exact (not_lt_of_ge (show (x : ℝ) ≤ z.2.1 from hz.2.1)) (show z.2.1 < (x : ℝ) from hbad.2.1)
  have hmass:=c16 p (some x) (some y)
  change ProbabilityTheory.cond (f24 p) E R=_
  rw [ProbabilityTheory.cond_apply hE,Set.inter_eq_right.mpr hsub,hmass]
  have hy : f6 (Set.Iio (y : ℝ))=ENNReal.ofReal (y : ℝ) :=
    b54 (some y)
  have hx : f6 (Set.Ici (x : ℝ))=ENNReal.ofReal (1-(x : ℝ)):=by
    rw [f6,Measure.restrict_apply measurableSet_Ici,
      show Set.Ici (x : ℝ) ∩ Set.Icc 0 1=Set.Icc (x : ℝ) 1 by
        ext t
        exact ⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,x.2.1.trans h.1,h.2⟩⟩,
      Real.volume_Icc]
  have hp : (ProbabilityTheory.bernoulliMeasure true false p) {true}=ENNReal.ofReal (p : ℝ):=by
    simp [unitInterval.toNNReal,ENNReal.ofReal,Real.toNNReal_of_nonneg p.2.1]; rfl
  change _*f24 p (d77 x y)=_
  rw [d77,f24,Measure.prod_prod,Measure.prod_prod,hx,hy,hp]
  change (ENNReal.ofReal (1-(p : ℝ)*x*y))⁻¹ *
    (ENNReal.ofReal (p : ℝ)*(ENNReal.ofReal (1-(x : ℝ))*ENNReal.ofReal (y : ℝ)))=_
  rw [← mul_assoc (ENNReal.ofReal (p : ℝ)),← ENNReal.ofReal_mul p.2.1,
    ← ENNReal.ofReal_mul (mul_nonneg p.2.1 (sub_nonneg.mpr x.2.2)),mul_comm,← div_eq_mul_inv,
    ← ENNReal.ofReal_div_of_pos h]
lemma a49 (a b : Option unitInterval) :
    MeasurableSet (d83 a b) :=
  ((measurableSet_singleton _).prod
    ((a43 a).prod (a43 b))).compl
lemma a61 {m u : ℕ} (x y : Fin m → unitInterval)
    (e : d89 m u) : MeasurableSet (d99 x y e):=by
  rcases e with ⟨i|i,j|j⟩
  · by_cases h : i=j
    · simp [d99,h]
    · simp only [d99,h,if_false]; exact a49 _ _
  · exact a49 _ _
  · exact a49 _ _
  · exact a49 _ _
noncomputable def f18 {m : ℕ} (p : unitInterval) (x y : Fin m → unitInterval) : ℝ :=
  ∑ i,∑ j ∈ Finset.univ.erase i,
    (p : ℝ)*(x i : ℝ)*(1 - (y j : ℝ)) / (1 - (p : ℝ)*(x i : ℝ)*(y j : ℝ))
noncomputable def e84 {m : ℕ} (p : unitInterval) (x y : Fin m → unitInterval) : ℝ :=
  ∑ i,∑ j ∈ Finset.univ.erase i,
    (p : ℝ)*(1 - (x j : ℝ))*(y i : ℝ) / (1 - (p : ℝ)*(x j : ℝ)*(y i : ℝ))
lemma e89 {m u : ℕ} (p : unitInterval) (x y : Fin m → unitInterval)
    (hpos : (Measure.pi fun _ : d30 m u=>f24 p)
      (Set.univ.pi (fun e=>d99 x y e.val)) ≠ 0) :
    ∀ i j : Fin m,i ≠ j → 0 < 1 - (p : ℝ)*(x i : ℝ)*(y j : ℝ):=by
  have:=b76
  have : IsProbabilityMeasure (f24 p):=by unfold f24; infer_instance
  intro i j hij
  by_contra hle
  push_neg at hle
  apply hpos
  rw [Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ (f26 (u:=u) i j hij)) ?_
  simp only [f26,d99,hij,if_false,c16,
    d88]
  exact ENNReal.ofReal_of_nonpos hle
lemma e11 {m u : ℕ} (p : unitInterval) (x y : Fin m → unitInterval) {v : ℝ}
    (hv : 0 < v) :
    (Measure.pi fun _ : d30 m u=>f24 p)
      (Set.univ.pi (fun e=>d99 x y e.val) ∩
        {off | v ≤ |f12 x y off - f18 p x y|}) ≤
      ENNReal.ofReal (2*Real.exp (-v^2/(4*(f18 p x y+v)))) *
        (Measure.pi fun _ : d30 m u=>f24 p)
          (Set.univ.pi (fun e=>d99 x y e.val)):=by
  classical
  have:=b76
  have : IsProbabilityMeasure (f24 p):=by unfold f24; infer_instance
  by_cases hpos : (Measure.pi fun _ : d30 m u=>f24 p)
      (Set.univ.pi (fun e=>d99 x y e.val))=0
  · rw [measure_mono_null Set.inter_subset_left hpos]; exact bot_le
  have hone:=e89 p x y hpos
  have hinj : Function.Injective (fun k : f21 m=>(f26 (u:=u) k.1.1 k.1.2 k.2)):=by
    intro k l h
    have:=congrArg (fun e : d30 m u=>e.val) h
    simp only [f26,Prod.mk.injEq,Sum.inl.injEq] at this
    exact Subtype.ext (Prod.ext this.1 this.2)
  have hmean : ∑ k : f21 m,(ProbabilityTheory.cond (f24 p)
      (d99 x y (f26 (u:=u) k.1.1 k.1.2 k.2).val)).real
        (e64 (x k.1.1) (y k.1.2))=f18 p x y:=by
    unfold f18
    rw [← c83 (fun i j=>(p : ℝ)*(x i : ℝ)*(1 - (y j : ℝ)) /
      (1 - (p : ℝ)*(x i : ℝ)*(y j : ℝ)))]
    refine Finset.sum_congr rfl fun k _=>?_
    have hk:=k.2
    have h1 : d99 (m:=m) (u:=u) x y (f26 (u:=u) k.1.1 k.1.2 k.2).val =
        d83 (some (x k.1.1)) (some (y k.1.2)):=by
      simp [f26,d99,hk]
    rw [h1,Measure.real,c4 p _ _ (hone _ _ hk)]
    exact ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (mul_nonneg p.2.1 (x _).2.1)
      (sub_nonneg.mpr (y _).2.2)) (hone _ _ hk).le)
  have hR (k : f21 m) : MeasurableSet (e64 (x k.1.1) (y k.1.2)) :=
    (measurableSet_singleton _).prod (measurableSet_Iio.prod measurableSet_Ici)
  have h:=d76 (φ:=fun k : f21 m=>f26 (u:=u) k.1.1 k.1.2 k.2)
    hinj (fun _ : d30 m u=>f24 p)
    (fun e=>d99 x y e.val) (fun e=>a61 x y e.val)
    (fun k=>e64 (x k.1.1) (y k.1.2)) hR hv
  simp only [hmean] at h
  exact h
lemma c78 {m u : ℕ} (p : unitInterval) (x y : Fin m → unitInterval) {v : ℝ}
    (hv : 0 < v) :
    (Measure.pi fun _ : d30 m u=>f24 p)
      (Set.univ.pi (fun e=>d99 x y e.val) ∩
        {off | v ≤ |e55 x y off - e84 p x y|}) ≤
      ENNReal.ofReal (2*Real.exp (-v^2/(4*(e84 p x y+v)))) *
        (Measure.pi fun _ : d30 m u=>f24 p)
          (Set.univ.pi (fun e=>d99 x y e.val)):=by
  classical
  have:=b76
  have : IsProbabilityMeasure (f24 p):=by unfold f24; infer_instance
  by_cases hpos : (Measure.pi fun _ : d30 m u=>f24 p)
      (Set.univ.pi (fun e=>d99 x y e.val))=0
  · rw [measure_mono_null Set.inter_subset_left hpos]; exact bot_le
  have hone:=e89 p x y hpos
  have hinj : Function.Injective
      (fun k : f21 m=>(f26 (u:=u) k.1.2 k.1.1 k.2.symm)):=by
    intro k l h
    have:=congrArg (fun e : d30 m u=>e.val) h
    simp only [f26,Prod.mk.injEq,Sum.inl.injEq] at this
    exact Subtype.ext (Prod.ext this.2 this.1)
  have hmean : ∑ k : f21 m,(ProbabilityTheory.cond (f24 p)
      (d99 x y (f26 (u:=u) k.1.2 k.1.1 k.2.symm).val)).real
        (d77 (x k.1.2) (y k.1.1))=e84 p x y:=by
    unfold e84
    rw [← c83 (fun i j=>(p : ℝ)*(1 - (x j : ℝ))*(y i : ℝ) /
      (1 - (p : ℝ)*(x j : ℝ)*(y i : ℝ)))]
    refine Finset.sum_congr rfl fun k _=>?_
    have hk:=k.2
    have h1 : d99 (m:=m) (u:=u) x y
        (f26 (u:=u) k.1.2 k.1.1 k.2.symm).val =
        d83 (some (x k.1.2)) (some (y k.1.1)):=by
      simp [f26,d99,hk.symm]
    rw [h1,Measure.real,b15 p _ _ (hone _ _ hk.symm)]
    exact ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (mul_nonneg p.2.1 (sub_nonneg.mpr (x _).2.2))
      (y _).2.1) (hone _ _ hk.symm).le)
  have hR (k : f21 m) : MeasurableSet (d77 (x k.1.2) (y k.1.1)) :=
    (measurableSet_singleton _).prod (measurableSet_Ici.prod measurableSet_Iio)
  have h:=d76
    (φ:=fun k : f21 m=>f26 (u:=u) k.1.2 k.1.1 k.2.symm)
    hinj (fun _ : d30 m u=>f24 p)
    (fun e=>d99 x y e.val) (fun e=>a61 x y e.val)
    (fun k=>d77 (x k.1.2) (y k.1.1)) hR hv
  simp only [hmean] at h
  exact h
lemma b91 {m u : ℕ} (p : unitInterval) (B : Set (ℝ × ℝ)) (hB : MeasurableSet B)
    (D : Set (b56 m u)) (hD : MeasurableSet D) (δ : ENNReal) (hδtop : δ ≠ ⊤)
    (hδ : ∀ xy : (Fin m → ℝ) × (Fin m → ℝ),(∑ i,xy.1 i,∑ i,xy.2 i) ∈ B →
      (Measure.pi fun _ : d30 m u=>f24 p)
        ({off | (xy,((fun _ : Fin m=>true),off)) ∈ D} ∩
          Set.univ.pi (fun e=>d99 (e97 ∘ xy.1) (e97 ∘ xy.2) e.val)) ≤
      δ*(Measure.pi fun _ : d30 m u=>f24 p)
        (Set.univ.pi (fun e=>d99 (e97 ∘ xy.1) (e97 ∘ xy.2) e.val))) :
    c57 m u p (b94 B ∩ D) ≤
      δ*c57 m u p (b94 B):=by
  classical
  have:=b76
  have : IsProbabilityMeasure (f24 p):=by unfold f24; infer_instance
  let A:=f28 p (ι:=Fin m)
  let C:=Measure.pi fun _ : d30 m u=>f24 p
  let μ:=Measure.pi (fun _ : Fin m=>f6)
  let S:=b94 (m:=m) (u:=u) B
  have hS : MeasurableSet S:=a7 (m:=m) (u:=u) hB
  change ((μ.prod μ).prod (A.prod C)) (S ∩ D) ≤ δ*((μ.prod μ).prod (A.prod C)) S
  rw [Measure.prod_apply (hS.inter hD),Measure.prod_apply hS,
    ← lintegral_const_mul' δ _ hδtop]
  apply lintegral_mono
  intro xy
  beta_reduce
  by_cases hxy : (∑ i,xy.1 i,∑ i,xy.2 i) ∈ B
  · have e1 : Prod.mk xy ⁻¹' S =
        d55 Finset.univ ×ˢ
          Set.univ.pi (fun e=>d99 (e97 ∘ xy.1) (e97 ∘ xy.2) e.val):=by
      ext z
      simp [S,b94,hxy,d55]
    have e2 : Prod.mk xy ⁻¹' (S ∩ D) =
        d55 Finset.univ ×ˢ ({off | (xy,((fun _ : Fin m=>true),off)) ∈ D} ∩
          Set.univ.pi (fun e=>d99 (e97 ∘ xy.1) (e97 ∘ xy.2) e.val)):=by
      ext ⟨adm,off⟩
      simp only [Set.mem_preimage,Set.mem_inter_iff,S,b94,Set.mem_setOf_eq,
        hxy,true_and,Set.mem_prod,d55,Finset.mem_univ,forall_true_left,
        Set.mem_pi,Set.mem_univ,forall_const]
      constructor
      · rintro ⟨⟨h1,h2⟩,h3⟩
        have : adm=fun _=>true:=funext h1
        subst this
        exact ⟨h1,h3,h2⟩
      · rintro ⟨h1,h3,h2⟩
        have : adm=fun _=>true:=funext h1
        subst this
        exact ⟨⟨h1,h2⟩,h3⟩
    rw [e1,e2,Measure.prod_prod,Measure.prod_prod]
    calc _ ≤ A (d55 Finset.univ)*(δ*C (Set.univ.pi (fun e =>
          d99 (e97 ∘ xy.1) (e97 ∘ xy.2) e.val))) :=
          mul_le_mul' le_rfl (hδ xy hxy)
      _=_:=by ring
  · have e1 : Prod.mk xy ⁻¹' S=∅:=by ext z; simp [S,b94,hxy]
    have e2 : Prod.mk xy ⁻¹' (S ∩ D)=∅:=by
      rw [Set.preimage_inter,e1]; simp
    rw [e2]; simp
lemma d85 (p x y : unitInterval) :
    (p : ℝ)*x*(1-y) ≤ (p : ℝ)*x*(1-y)/(1-(p : ℝ)*x*y) ∧
     (p : ℝ)*x*(1-y)/(1-(p : ℝ)*x*y) ≤ (p : ℝ)*x:=by
  have ha : 0 ≤ (p : ℝ)*x:=mul_nonneg p.2.1 x.2.1
  have ha₁ : (p : ℝ)*x ≤ 1:=(mul_le_of_le_one_right p.2.1 x.2.2).trans p.2.2
  have hd : 0 ≤ 1-(p : ℝ)*x*y:=by nlinarith [mul_nonneg ha y.2.1,y.2.2]
  rcases hd.eq_or_lt with h0 | hpos
  · rw [← h0,div_zero]
    have hy1 : (y : ℝ)=1:=by
      by_contra hne
      have hlt : (y : ℝ) < 1:=lt_of_le_of_ne y.2.2 hne
      nlinarith [mul_le_mul_of_nonneg_right ha₁ y.2.1]
    rw [hy1]; simp only [sub_self,mul_zero]
    exact ⟨le_rfl,ha⟩
  · exact b99 p x y hpos
lemma d50 {m : ℕ} (p : unitInterval) (x y : Fin m → unitInterval) :
    let X:=∑ i,(x i : ℝ)
    let Y:=∑ j,(y j : ℝ)
    let μ:=∑ i : Fin m,∑ j ∈ Finset.univ.erase i,
      (p : ℝ)*(x i : ℝ)*(1 - (y j : ℝ)) / (1 - (p : ℝ)*(x i : ℝ)*(y j : ℝ))
    (p : ℝ)*m*X-(p : ℝ)*X-(p : ℝ)*X*Y ≤ μ ∧ μ ≤ (p : ℝ)*m*X:=by
  dsimp only
  refine ⟨?_,?_⟩
  · have he (i : Fin m) :
        (∑ j ∈ Finset.univ.erase i,(p : ℝ)*(x i : ℝ)*(1-(y j : ℝ))) =
          (p : ℝ)*(x i : ℝ)*((m : ℝ) - ∑ j : Fin m,(y j : ℝ)) -
            (p : ℝ)*(x i : ℝ)*(1-(y i : ℝ)):=by
      have hsum : (∑ _ : Fin m,(1 : ℝ))=m:=by simp
      rw [← hsum,← Finset.sum_sub_distrib,Finset.mul_sum]
      exact eq_sub_of_add_eq (Finset.sum_erase_add _ _ (Finset.mem_univ i))
    have hlow (i : Fin m) : (p : ℝ)*(x i : ℝ)*
        ((m : ℝ) - ∑ j : Fin m,(y j : ℝ) - 1) ≤
        ∑ j ∈ Finset.univ.erase i,(p : ℝ)*(x i : ℝ)*(1-(y j : ℝ)):=by
      rw [he]
      nlinarith [mul_nonneg (mul_nonneg p.2.1 (x i).2.1) (y i).2.1]
    calc
      _=∑ i : Fin m,(p : ℝ)*(x i : ℝ)*((m : ℝ) - ∑ j : Fin m,(y j : ℝ) - 1):=by
        rw [← Finset.sum_mul,← Finset.mul_sum]
        ring
      _ ≤ _:=Finset.sum_le_sum fun i _=>(hlow i).trans <|
        Finset.sum_le_sum fun j hj=>(d85 p (x i) (y j)).1
  · calc
      _ ≤ ∑ i : Fin m,∑ _ ∈ Finset.univ.erase i,(p : ℝ)*(x i : ℝ) :=
        Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j hj =>
          (d85 p (x i) (y j)).2
      _ ≤ ∑ i : Fin m,∑ _ : Fin m,(p : ℝ)*(x i : ℝ) :=
        Finset.sum_le_sum fun i _=>Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _=>mul_nonneg p.2.1 (x i).2.1)
      _=_:=by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _=>by ring
lemma d94 {m : ℕ} (p : unitInterval) (x y : Fin m → unitInterval) :
    e84 p x y=f18 p y x:=by
  unfold e84 f18
  refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
  rw [show (p : ℝ)*(1 - (x j : ℝ))*(y i : ℝ)=(p : ℝ)*(y i : ℝ)*(1 - (x j : ℝ)) by ring,
    show (p : ℝ)*(x j : ℝ)*(y i : ℝ)=(p : ℝ)*(y i : ℝ)*(x j : ℝ) by ring]
lemma d52 {m : ℕ} (p : unitInterval) (x y : Fin m → unitInterval) :
    0 ≤ f18 p x y:=by
  unfold f18
  refine Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>?_
  exact (mul_nonneg (mul_nonneg p.2.1 (x i).2.1) (sub_nonneg.mpr (y j).2.2)).trans
    (d85 p (x i) (y j)).1
lemma e81 {m : ℕ} (p : unitInterval) (x y : Fin m → unitInterval) :
    f18 p x y ≤ (p : ℝ)*(m : ℝ)^2:=by
  have h:=(d50 p x y).2
  refine h.trans ?_
  have hX : ∑ i,(x i : ℝ) ≤ m:=by
    calc ∑ i,(x i : ℝ) ≤ ∑ _i : Fin m,(1 : ℝ):=Finset.sum_le_sum fun i _=>(x i).2.2
      _=m:=by simp
  have:=mul_le_mul_of_nonneg_left hX (mul_nonneg p.2.1 (Nat.cast_nonneg m))
  nlinarith
def e88 (m u : ℕ) (p : unitInterval) (v : ℝ) : Set (b56 m u) :=
  {ζ | v ≤ |f12 (e97 ∘ ζ.1.1) (e97 ∘ ζ.1.2) ζ.2.2 -
      f18 p (e97 ∘ ζ.1.1) (e97 ∘ ζ.1.2)|}
def e27 (m u : ℕ) (p : unitInterval) (v : ℝ) : Set (b56 m u) :=
  {ζ | v ≤ |e55 (e97 ∘ ζ.1.1) (e97 ∘ ζ.1.2) ζ.2.2 -
      e84 p (e97 ∘ ζ.1.1) (e97 ∘ ζ.1.2)|}
lemma d6 (m u : ℕ) (p : unitInterval) (v : ℝ) :
    MeasurableSet (e88 m u p v) ∧ MeasurableSet (e27 m u p v):=by
  classical
  have hc1 (i : Fin m) : Measurable (fun ζ : b56 m u =>
      ((e97 (ζ.1.1 i) : unitInterval) : ℝ)) :=
    b52.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))
  have hc2 (i : Fin m) : Measurable (fun ζ : b56 m u =>
      ((e97 (ζ.1.2 i) : unitInterval) : ℝ)) :=
    b52.comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))
  have hw (e : d30 m u) : Measurable (fun ζ : b56 m u=>ζ.2.2 e) :=
    (measurable_pi_apply e).comp (measurable_snd.comp measurable_snd)
  have hwm (e : d30 m u) : MeasurableSet {ζ : b56 m u |
      (ζ.2.2 e).1=true}:=(measurable_fst.comp (hw e)) (measurableSet_singleton true)
  have hwx (e : d30 m u) : Measurable (fun ζ : b56 m u =>
      (ζ.2.2 e).2.1):=measurable_fst.comp (measurable_snd.comp (hw e))
  have hwy (e : d30 m u) : Measurable (fun ζ : b56 m u =>
      (ζ.2.2 e).2.2):=measurable_snd.comp (measurable_snd.comp (hw e))
  have hcountW : Measurable (fun ζ : b56 m u =>
      f12 (e97 ∘ ζ.1.1) (e97 ∘ ζ.1.2) ζ.2.2):=by
    unfold f12
    refine Finset.measurable_sum _ fun k _=>?_
    have : (fun ζ : b56 m u=>e10
        (e64 ((e97 ∘ ζ.1.1) k.1.1) ((e97 ∘ ζ.1.2) k.1.2))
        (ζ.2.2 (f26 k.1.1 k.1.2 k.2)))=fun ζ=>if ((ζ.2.2 (f26 k.1.1 k.1.2 k.2)).1=true ∧
          (ζ.2.2 (f26 k.1.1 k.1.2 k.2)).2.1 < ((e97 (ζ.1.1 k.1.1) : unitInterval) : ℝ) ∧
          ((e97 (ζ.1.2 k.1.2) : unitInterval) : ℝ) ≤ (ζ.2.2 (f26 k.1.1 k.1.2 k.2)).2.2)
          then (1 : ℝ) else 0:=by
      ext ζ
      simp only [e10,Set.indicator_apply,e64,Set.mem_prod,
        Set.mem_singleton_iff,Set.mem_Iio,Set.mem_Ici,Function.comp_apply]
    rw [this]
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (hwm _).inter ((measurableSet_lt (hwx _) (hc1 _)).inter (measurableSet_le (hc2 _) (hwy _)))
  have hcountH : Measurable (fun ζ : b56 m u =>
      e55 (e97 ∘ ζ.1.1) (e97 ∘ ζ.1.2) ζ.2.2):=by
    unfold e55
    refine Finset.measurable_sum _ fun k _=>?_
    have : (fun ζ : b56 m u=>e10
        (d77 ((e97 ∘ ζ.1.1) k.1.2) ((e97 ∘ ζ.1.2) k.1.1))
        (ζ.2.2 (f26 k.1.2 k.1.1 k.2.symm)))=fun ζ=>if ((ζ.2.2 (f26 k.1.2 k.1.1 k.2.symm)).1=true ∧
          ((e97 (ζ.1.1 k.1.2) : unitInterval) : ℝ) ≤ (ζ.2.2 (f26 k.1.2 k.1.1 k.2.symm)).2.1 ∧
          (ζ.2.2 (f26 k.1.2 k.1.1 k.2.symm)).2.2 < ((e97 (ζ.1.2 k.1.1) : unitInterval) : ℝ))
          then (1 : ℝ) else 0:=by
      ext ζ
      simp only [e10,Set.indicator_apply,d77,Set.mem_prod,
        Set.mem_singleton_iff,Set.mem_Iio,Set.mem_Ici,Function.comp_apply]
    rw [this]
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (hwm _).inter ((measurableSet_le (hc1 _) (hwx _)).inter (measurableSet_lt (hwy _) (hc2 _)))
  have hmeanW : Measurable (fun ζ : b56 m u =>
      f18 p (e97 ∘ ζ.1.1) (e97 ∘ ζ.1.2)):=by
    unfold f18
    refine Finset.measurable_sum _ fun i _=>Finset.measurable_sum _ fun j _=>?_
    exact ((measurable_const.mul (hc1 i)).mul (measurable_const.sub (hc2 j))).div
      (measurable_const.sub ((measurable_const.mul (hc1 i)).mul (hc2 j)))
  have hmeanH : Measurable (fun ζ : b56 m u =>
      e84 p (e97 ∘ ζ.1.1) (e97 ∘ ζ.1.2)):=by
    unfold e84
    refine Finset.measurable_sum _ fun i _=>Finset.measurable_sum _ fun j _=>?_
    exact ((measurable_const.mul (measurable_const.sub (hc1 j))).mul (hc2 i)).div
      (measurable_const.sub ((measurable_const.mul (hc1 j)).mul (hc2 i)))
  exact ⟨measurableSet_le measurable_const (continuous_abs.measurable.comp (hcountW.sub hmeanW)),
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hcountH.sub hmeanH))⟩
lemma c80 {a b v : ℝ} (hv : 0 < v) (ha : 0 ≤ a) (hab : a ≤ b) :
    2*Real.exp (-v^2/(4*(a+v))) ≤ 2*Real.exp (-v^2/(4*(b+v))):=by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  rw [neg_div,neg_div,neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg v) (by positivity) (by linarith)
lemma e59 (m u : ℕ) (p : unitInterval) (B : Set (ℝ × ℝ)) (hB : MeasurableSet B)
    {v : ℝ} (hv : 0 < v) :
    c57 m u p (b94 B ∩ e88 m u p v) ≤
      ENNReal.ofReal (2*Real.exp (-v^2/(4*((p : ℝ)*(m : ℝ)^2+v)))) *
        c57 m u p (b94 B):=by
  refine b91 p B hB _ (d6 m u p v).1 _
    ENNReal.ofReal_ne_top fun xy _=>?_
  rw [Set.inter_comm]
  refine (e11 p (e97 ∘ xy.1) (e97 ∘ xy.2) hv).trans ?_
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (c80 hv
    (d52 _ _ _) (e81 _ _ _))) le_rfl
lemma d53 (m u : ℕ) (p : unitInterval) (B : Set (ℝ × ℝ)) (hB : MeasurableSet B)
    {v : ℝ} (hv : 0 < v) :
    c57 m u p (b94 B ∩ e27 m u p v) ≤
      ENNReal.ofReal (2*Real.exp (-v^2/(4*((p : ℝ)*(m : ℝ)^2+v)))) *
        c57 m u p (b94 B):=by
  refine b91 p B hB _ (d6 m u p v).2 _
    ENNReal.ofReal_ne_top fun xy _=>?_
  rw [Set.inter_comm]
  refine (c78 p (e97 ∘ xy.1) (e97 ∘ xy.2) hv).trans ?_
  rw [d94]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (c80 hv
    (d52 _ _ _) (e81 _ _ _))) le_rfl
lemma e80 (n : ℕ) (p : unitInterval) (M : PartialMatching n) :
    ∃ f g : Fin n ≃ Fin M.pairs.card ⊕ Fin (n - M.pairs.card),
      (∀ a b,(a,b) ∈ M.pairs ↔ ∃ i,f a=.inl i ∧ g b=.inl i) ∧
      MeasurePreserving
        (fun z : (Fin n × Fin n → Bool × ℝ × ℝ) =>
          a96 (fun e=>z (f.symm e.1,g.symm e.2)))
        (Measure.pi fun _ : Fin n × Fin n=>f24 p)
        (c57 M.pairs.card (n - M.pairs.card) p):=by
  have:=b76
  have : IsProbabilityMeasure (f24 p):=by unfold f24; infer_instance
  let m:=M.pairs.card
  let u:=n-m
  obtain ⟨f,g,hlabels⟩:=c22 M
  refine ⟨f,g,hlabels,?_⟩
  let e : (Fin n × Fin n) ≃ d89 m u:=f.prodCongr g
  let G (z : (Fin n × Fin n) → Bool × ℝ × ℝ) (i : d89 m u) :=
    z (f.symm i.1,g.symm i.2)
  have hG : MeasurePreserving G
      (Measure.pi fun _ : Fin n × Fin n=>f24 p)
      (Measure.pi fun _ : d89 m u=>f24 p):=by
    convert measurePreserving_piCongrLeft (α:=fun _ : d89 m u=>Bool × ℝ × ℝ)
      (fun _=>f24 p) e using 1
    funext z i
    have hh:=(MeasurableEquiv.piCongrLeft_apply_apply
      (β:=fun _=>Bool × ℝ × ℝ) e z (e.symm i)).symm
    rw [e.apply_symm_apply] at hh
    rcases i with ⟨i,j⟩
    simpa [G,e] using hh
  exact (a11 m u p).comp hG
lemma e51 {n m u : ℕ} (M : PartialMatching n) (f g : Fin n ≃ Fin m ⊕ Fin u)
    (hlabel : ∀ a b,(a,b) ∈ M.pairs ↔ ∃ i,f a=.inl i ∧ g b=.inl i)
    (h : Fin n × Fin n → ℝ) :
    ∑ e ∈ M.pairs,h e=∑ i : Fin m,h (f.symm (.inl i),g.symm (.inl i)):=by
  classical
  let em : Fin m ↪ Fin n × Fin n :=
    ⟨fun i=>(f.symm (.inl i),g.symm (.inl i)),
      fun i j he=>Sum.inl_injective (f.symm.injective (congrArg Prod.fst he))⟩
  have he : M.pairs=Finset.univ.map em:=by
    ext ⟨a',b'⟩
    simp only [Finset.mem_map,Finset.mem_univ,true_and]
    constructor
    · intro hh
      obtain ⟨i,hf,hg⟩:=(hlabel a' b').mp hh
      exact ⟨i,Prod.ext (f.symm_apply_eq.mpr hf.symm) (g.symm_apply_eq.mpr hg.symm)⟩
    · rintro ⟨i,hi⟩
      rw [← hi]
      exact (hlabel _ _).mpr ⟨i,f.apply_symm_apply _,g.apply_symm_apply _⟩
  rw [he,Finset.sum_map]
  rfl
lemma b72 {n : ℕ} (p : unitInterval) (M : PartialMatching n)
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) (hBreg : ∀ xy ∈ B,(p : ℝ)*xy.1*xy.2 ≤ 2*n)
    {w : ℝ} (hw : 4*(n : ℝ) < w) :
    (Measure.pi fun _ : Fin n × Fin n=>f24 p)
      (e13 M B ∩ {z | w ≤ |(totalWifeRank (c18 z).1
        (c18 z).2 M : ℝ) - (p : ℝ)*M.pairs.card*∑ e ∈ M.pairs,(z e).2.1|}) ≤
      c57 M.pairs.card (n - M.pairs.card) p
        (b94 B ∩ e88 M.pairs.card (n - M.pairs.card) p (w - 4*n)):=by
  classical
  obtain ⟨f,g,hlabels,hF⟩:=e80 n p M
  have h:=(a7 (m:=M.pairs.card) (u:=n - M.pairs.card) hB).inter
    (d6 M.pairs.card (n - M.pairs.card) p (w - 4*n)).1
  rw [← hF.measure_preimage h.nullMeasurableSet]
  apply measure_mono_ae
  filter_upwards [b65 n p] with z hZ hz
  refine ⟨a68 M f g hlabels B z hZ.1.1 hZ.2.1 hZ.1.2 hZ.2.2 hz.1,?_⟩
  have hM:=hz.1.1
  have hWf:=d7 M f g hlabels z hZ.1.1 hZ.2.1 hZ.1.2 hZ.2.2 hM
  have hXs:=e51 M f g hlabels (fun e=>(z e).2.1)
  have hYs:=e51 M f g hlabels (fun e=>(z e).2.2)
  change w - 4*n ≤ |f12 (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1)
        (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2)
        (fun e=>z (f.symm e.val.1,g.symm e.val.2)) -
      f18 p (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1)
        (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2)|
  have hbnd:=d50 p (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1)
    (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2)
  have hcx : ∑ i : Fin M.pairs.card,(((e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1) i : unitInterval) : ℝ) =
      ∑ e ∈ M.pairs,(z e).2.1:=by
    rw [hXs]
    refine Finset.sum_congr rfl fun i _=>?_
    exact e19 (hZ.1.2 _ _)
  have hcy : ∑ i : Fin M.pairs.card,(((e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2) i : unitInterval) : ℝ) =
      ∑ e ∈ M.pairs,(z e).2.2:=by
    rw [hYs]
    refine Finset.sum_congr rfl fun i _=>?_
    exact e19 (hZ.2.2 _ _)
  dsimp only at hbnd
  rw [hcx,hcy] at hbnd
  have hbnd' : (p : ℝ)*M.pairs.card*(∑ e ∈ M.pairs,(z e).2.1) - (p : ℝ)*(∑ e ∈ M.pairs,(z e).2.1) -
      (p : ℝ)*(∑ e ∈ M.pairs,(z e).2.1)*(∑ e ∈ M.pairs,(z e).2.2) ≤
      f18 p (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1)
        (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2) ∧
      f18 p (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1)
        (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2) ≤
        (p : ℝ)*M.pairs.card*(∑ e ∈ M.pairs,(z e).2.1):=hbnd
  set cnt:=f12 (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1)
        (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2)
        (fun e=>z (f.symm e.val.1,g.symm e.val.2)) with hcnt
  set μ:=f18 p (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1)
        (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2) with hμ
  set Xs:=∑ e ∈ M.pairs,(z e).2.1 with hXsd
  set Ys:=∑ e ∈ M.pairs,(z e).2.2 with hYsd
  have hXsm : Xs ≤ M.pairs.card:=by
    rw [hXs]
    calc _ ≤ ∑ _i : Fin M.pairs.card,(1 : ℝ):=Finset.sum_le_sum fun i _=>(hZ.1.2 _ _).2
      _=_:=by simp
  have hXs0 : 0 ≤ Xs:=by rw [hXsd]; exact Finset.sum_nonneg fun e _=>(hZ.1.2 e.1 e.2).1
  have hmn : (M.pairs.card : ℝ) ≤ n:=by exact_mod_cast d34 M
  have hreg : (p : ℝ)*Xs*Ys ≤ 2*n:=hBreg _ hz.1.2
  have hp0:=p.2.1
  have hp1:=p.2.2
  have hpX : (p : ℝ)*Xs ≤ n:=(mul_le_of_le_one_left hXs0 hp1).trans (hXsm.trans hmn)
  have hW : w ≤ |(totalWifeRank (c18 z).1 (c18 z).2 M : ℝ) -
      (p : ℝ)*M.pairs.card*Xs|:=hz.2
  rw [hWf] at hW
  by_contra hcon
  push_neg at hcon
  have ht : |(M.pairs.card : ℝ)+cnt - (p : ℝ)*M.pairs.card*Xs| < w:=by
    rw [abs_lt] at hcon ⊢
    constructor <;> nlinarith [hbnd'.1,hbnd'.2,hcon.1,hcon.2,hreg,hpX,hXsm,hmn,Nat.cast_nonneg (α:=ℝ) M.pairs.card]
  exact absurd hW (not_le.mpr ht)
lemma a22 {n : ℕ} (p : unitInterval) (M : PartialMatching n)
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) (hBreg : ∀ xy ∈ B,(p : ℝ)*xy.1*xy.2 ≤ 2*n)
    {w : ℝ} (hw : 4*(n : ℝ) < w) :
    (Measure.pi fun _ : Fin n × Fin n=>f24 p)
      (e13 M B ∩ {z | w ≤ |(totalHusbandRank (c18 z).1
        (c18 z).2 M : ℝ) - (p : ℝ)*M.pairs.card*∑ e ∈ M.pairs,(z e).2.2|}) ≤
      c57 M.pairs.card (n - M.pairs.card) p
        (b94 B ∩ e27 M.pairs.card (n - M.pairs.card) p (w - 4*n)):=by
  classical
  obtain ⟨f,g,hlabels,hF⟩:=e80 n p M
  have h:=(a7 (m:=M.pairs.card) (u:=n - M.pairs.card) hB).inter
    (d6 M.pairs.card (n - M.pairs.card) p (w - 4*n)).2
  rw [← hF.measure_preimage h.nullMeasurableSet]
  apply measure_mono_ae
  filter_upwards [b65 n p] with z hZ hz
  refine ⟨a68 M f g hlabels B z hZ.1.1 hZ.2.1 hZ.1.2 hZ.2.2 hz.1,?_⟩
  have hM:=hz.1.1
  have hWf:=c20 M f g hlabels z hZ.1.1 hZ.2.1 hZ.1.2 hZ.2.2 hM
  have hXs:=e51 M f g hlabels (fun e=>(z e).2.1)
  have hYs:=e51 M f g hlabels (fun e=>(z e).2.2)
  change w - 4*n ≤ |e55 (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1)
        (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2)
        (fun e=>z (f.symm e.val.1,g.symm e.val.2)) -
      e84 p (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1)
        (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2)|
  have hbnd:=d50 p (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2)
    (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1)
  have hcx : ∑ i : Fin M.pairs.card,(((e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1) i : unitInterval) : ℝ) =
      ∑ e ∈ M.pairs,(z e).2.1:=by
    rw [hXs]
    refine Finset.sum_congr rfl fun i _=>?_
    exact e19 (hZ.1.2 _ _)
  have hcy : ∑ i : Fin M.pairs.card,(((e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2) i : unitInterval) : ℝ) =
      ∑ e ∈ M.pairs,(z e).2.2:=by
    rw [hYs]
    refine Finset.sum_congr rfl fun i _=>?_
    exact e19 (hZ.2.2 _ _)
  dsimp only at hbnd
  rw [hcx,hcy] at hbnd
  have hbnd' : (p : ℝ)*M.pairs.card*(∑ e ∈ M.pairs,(z e).2.2) - (p : ℝ)*(∑ e ∈ M.pairs,(z e).2.2) -
      (p : ℝ)*(∑ e ∈ M.pairs,(z e).2.2)*(∑ e ∈ M.pairs,(z e).2.1) ≤
      e84 p (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1)
        (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2) ∧
      e84 p (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1)
        (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2) ≤
        (p : ℝ)*M.pairs.card*(∑ e ∈ M.pairs,(z e).2.2):=by
    rw [d94]; exact hbnd
  set cnt:=e55 (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1)
        (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2)
        (fun e=>z (f.symm e.val.1,g.symm e.val.2)) with hcnt
  set μ:=e84 p (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1)
        (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2) with hμ
  set Xs:=∑ e ∈ M.pairs,(z e).2.1 with hXsd
  set Ys:=∑ e ∈ M.pairs,(z e).2.2 with hYsd
  have hXsm : Xs ≤ M.pairs.card:=by
    rw [hXs]
    calc _ ≤ ∑ _i : Fin M.pairs.card,(1 : ℝ):=Finset.sum_le_sum fun i _=>(hZ.1.2 _ _).2
      _=_:=by simp
  have hXs0 : 0 ≤ Xs:=by rw [hXsd]; exact Finset.sum_nonneg fun e _=>(hZ.1.2 e.1 e.2).1
  have hYsm : Ys ≤ M.pairs.card:=by
    rw [hYs]
    calc _ ≤ ∑ _i : Fin M.pairs.card,(1 : ℝ):=Finset.sum_le_sum fun i _=>(hZ.2.2 _ _).2
      _=_:=by simp
  have hYs0 : 0 ≤ Ys:=by rw [hYsd]; exact Finset.sum_nonneg fun e _=>(hZ.2.2 e.2 e.1).1
  have hmn : (M.pairs.card : ℝ) ≤ n:=by exact_mod_cast d34 M
  have hreg : (p : ℝ)*Xs*Ys ≤ 2*n:=hBreg _ hz.1.2
  have hp0:=p.2.1
  have hp1:=p.2.2
  have hpX : (p : ℝ)*Ys ≤ n:=(mul_le_of_le_one_left hYs0 hp1).trans (hYsm.trans hmn)
  have hW : w ≤ |(totalHusbandRank (c18 z).1 (c18 z).2 M : ℝ) -
      (p : ℝ)*M.pairs.card*Ys|:=hz.2
  rw [hWf] at hW
  by_contra hcon
  push_neg at hcon
  have ht : |(M.pairs.card : ℝ)+cnt - (p : ℝ)*M.pairs.card*Ys| < w:=by
    rw [abs_lt] at hcon ⊢
    constructor <;> nlinarith [hbnd'.1,hbnd'.2,hcon.1,hcon.2,hreg,hpX,hYsm,hmn,Nat.cast_nonneg (α:=ℝ) M.pairs.card]
  exact absurd hW (not_le.mpr ht)
lemma e17 (p : unitInterval) (d u : ℕ) {B B' : Set (ℝ × ℝ)} (h : B ⊆ B') :
    d12 d u p B ≤ d12 d u p B':=by
  unfold d12
  apply lintegral_mono; intro a
  apply lintegral_mono; intro b
  apply mul_le_mul' (mul_le_mul' (mul_le_mul' _ le_rfl) le_rfl) le_rfl
  exact Set.indicator_le_indicator_of_subset h (fun _=>zero_le') _
lemma e90 (p : unitInterval) (hp : 0 < (p : ℝ)) (n d : ℕ) (hn : d+1 ≤ n)
    [Fintype (PartialMatching n)]
    [DecidablePred (fun M : PartialMatching n=>M.pairs.card=d+1)]
    (E : Set ℝ) (hE : MeasurableSet E) (B : Set (ℝ × ℝ)) (hB : MeasurableSet B)
    (hBE : B ⊆ {xy | (p : ℝ)*(xy.1+((n-(d+1) : ℕ) : ℝ))*(xy.2+((n-(d+1) : ℕ) : ℝ)) ∈ E})
    (Ev : {M : PartialMatching n // M.pairs.card=d+1} → Set (Fin n × Fin n → Bool × ℝ × ℝ))
    (δ : ENNReal)
    (hEv : ∀ M : {M : PartialMatching n // M.pairs.card=d+1},
      (Measure.pi fun _ : Fin n × Fin n=>f24 p) (Ev M) ≤
        δ*c57 M.val.pairs.card (n - M.val.pairs.card) p (b94 B)) :
    (∑ M : {M : PartialMatching n // M.pairs.card=d+1},
      (Measure.pi fun _ : Fin n × Fin n=>f24 p) (Ev M)) ≤
      δ*(((n.choose (n-(d+1)) : ENNReal)^2*((d+1 : ℕ) : ENNReal)) *
        ∫⁻ z in E ∩ Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2),e9 (p:=(p : ℝ)) (d+1) n z):=by
  classical
  let u:=n-(d+1)
  have hu : d+1+u=n:=Nat.add_sub_of_le hn
  let BE : Set (ℝ × ℝ):={xy | (p : ℝ)*(xy.1+u)*(xy.2+u) ∈ E}
  have hfac : ((d+1).factorial : ENNReal)*ENNReal.ofReal ((d.factorial : ℝ)⁻¹) =
      ((d+1 : ℕ) : ENNReal):=by
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_natCast]
    congr 1
    rw [Nat.factorial_succ,Nat.cast_mul,mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
  have h1:=a21 p hp d u n hu E hE
  have h2:=e17 p d u hBE
  calc
    _ ≤ ∑ _M : {M : PartialMatching n // M.pairs.card=d+1},
        δ*(ENNReal.ofReal (p : ℝ)^(d+1)*d12 d u p B):=by
      apply Finset.sum_le_sum
      intro M _
      have h:=hEv M
      rw [M.2] at h
      exact h.trans (mul_le_mul' le_rfl (a10 p d u B hB))
    _=δ*(((n.choose u : ENNReal)^2*((d+1).factorial : ENNReal)) *
          (ENNReal.ofReal (p : ℝ)^(d+1)*d12 d u p B)):=by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,d92,
        Nat.choose_symm hn,pow_two,Nat.cast_mul,Nat.cast_mul]
      ring
    _ ≤ δ*(((n.choose u : ENNReal)^2*((d+1).factorial : ENNReal)) *
          (ENNReal.ofReal ((d.factorial : ℝ)⁻¹)*d49 d u n p E)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl ((mul_le_mul' le_rfl h2).trans h1))
    _ ≤ δ*(((n.choose u : ENNReal)^2*((d+1).factorial : ENNReal)) *
          (ENNReal.ofReal ((d.factorial : ℝ)⁻¹)*∫⁻ z in E ∩ Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2),
            e9 (p:=(p : ℝ)) (d+1) n z)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl
        (a37 d u n p E)))
    _=_:=by
      rw [← hfac]; ring
lemma e94 (x : ℝ) (hx : 0 ≤ x) :
    ENNReal.ofReal (2*x)+ENNReal.ofReal (2*x)=ENNReal.ofReal (2*(2*x)):=by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring
def f5 (p : unitInterval) (n m : ℕ) : Set (ℝ × ℝ) :=
  {xy | 0 ≤ xy.1 ∧ 0 ≤ xy.2 ∧
    (p : ℝ)*(xy.1+((n-m : ℕ) : ℝ))*(xy.2+((n-m : ℕ) : ℝ)) ≤ (1+1/2)*(m : ℝ)}
lemma b50 (p : unitInterval) (n m : ℕ) :
    MeasurableSet (f5 p n m):=by
  have h1 : Measurable (fun xy : ℝ × ℝ=>(p : ℝ)*(xy.1+((n-m : ℕ) : ℝ))*(xy.2+((n-m : ℕ) : ℝ))):=by
    fun_prop
  exact (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le h1 measurable_const))
lemma e30 (p : unitInterval) (hp : 0 < (p : ℝ)) {n d : ℕ} (hn : d+1 ≤ n)
    (hn2 : n ≤ 2*(d+1)) (hd : 3 ≤ d)
    [Fintype (PartialMatching n)]
    [DecidablePred (fun M : PartialMatching n=>M.pairs.card=d+1)]
    {w : ℝ} (hw : 4*(n : ℝ) < w) :
    (∑ M : {M : PartialMatching n // M.pairs.card=d+1},
      (Measure.pi fun _ : Fin n × Fin n=>f24 p)
        ((e13 M.val (f5 p n (d+1)) ∩
          {z | w ≤ |(totalWifeRank (c18 z).1 (c18 z).2 M.val : ℝ) -
            (p : ℝ)*M.val.pairs.card*∑ e ∈ M.val.pairs,(z e).2.1|}) ∪
         (e13 M.val (f5 p n (d+1)) ∩
          {z | w ≤ |(totalHusbandRank (c18 z).1 (c18 z).2 M.val : ℝ) -
            (p : ℝ)*M.val.pairs.card*∑ e ∈ M.val.pairs,(z e).2.2|}))) ≤
      ENNReal.ofReal (2*(2*Real.exp (-(w-4*n)^2/(4*((p : ℝ)*((d+1 : ℕ) : ℝ)^2+(w-4*n)))))) *
        (((n.choose (n-(d+1)) : ENNReal)^2*((d+1 : ℕ) : ENNReal)) *
          ENNReal.ofReal (b86*Real.log (n : ℝ))):=by
  classical
  have hv : 0 < w - 4*n:=by linarith
  have hnpos : (0 : ℝ) < n:=by exact_mod_cast (show 0 < n by omega)
  have hBreg : ∀ xy ∈ f5 p n (d+1),(p : ℝ)*xy.1*xy.2 ≤ 2*n:=by
    rintro ⟨x,y⟩ ⟨hx,hy,hz⟩
    have hu : (0 : ℝ) ≤ ((n-(d+1) : ℕ) : ℝ):=Nat.cast_nonneg _
    have hmle : ((d+1 : ℕ) : ℝ) ≤ n:=by exact_mod_cast hn
    have hp0:=hp.le
    show (p : ℝ)*x*y ≤ 2*n
    nlinarith [mul_nonneg (mul_nonneg hp0 hx) hu,mul_nonneg (mul_nonneg hp0 hu) hy,
      mul_nonneg (mul_nonneg hp0 hu) hu]
  have hmeas:=b50 p n (d+1)
  refine (e90 p hp n d hn (Set.Iic ((1+1/2)*((d+1 : ℕ) : ℝ))) measurableSet_Iic
    (f5 p n (d+1)) hmeas (fun xy hxy=>hxy.2.2) _
    (ENNReal.ofReal (2*(2*Real.exp (-(w-4*n)^2/(4*((p : ℝ)*((d+1 : ℕ) : ℝ)^2+(w-4*n))))))) ?_).trans ?_
  · intro M
    have h1:=b72 p M.val _ hmeas hBreg hw
    have h2:=a22 p M.val _ hmeas hBreg hw
    have hmc : M.val.pairs.card=d+1:=M.2
    refine (measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_)
    have hW:=e59 M.val.pairs.card (n - M.val.pairs.card) p (f5 p n (d+1)) hmeas hv
    have hH:=d53 M.val.pairs.card (n - M.val.pairs.card) p (f5 p n (d+1)) hmeas hv
    rw [hmc] at hW hH ⊢
    refine (add_le_add hW hH).trans_eq ?_
    rw [← add_mul,e94 _ (Real.exp_nonneg _)]
  · refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ((lintegral_mono_set Set.inter_subset_right).trans ?_))
    exact b85 (m:=d+1) (n:=n) (by omega) (by omega) ⟨hp,p.2.2⟩
lemma d44 {n : ℕ} (hn : 0 < n) (p : unitInterval) (w : ℝ)
    (hh : ∀ M : PartialMatching n,
      ((n-M.pairs.card : ℕ) : ℝ) ≤ (n : ℝ)*((p : ℝ)*n)^(-(1/4 : ℝ)) →
        n ≤ 2*M.pairs.card)
    (z : d51 n)
    (hZ : (∀ i j,(z (i,j)).2.1 ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ j i,(z (i,j)).2.2 ∈ Set.Icc (0 : ℝ) 1))
    (hz : ∃ M : PartialMatching n,
      IsPartialStable (c18 z).1 (c18 z).2 M ∧
      (w ≤ |(totalWifeRank (c18 z).1 (c18 z).2 M : ℝ) -
          (p : ℝ)*M.pairs.card*∑ e ∈ M.pairs,(z e).2.1| ∨
       w ≤ |(totalHusbandRank (c18 z).1 (c18 z).2 M : ℝ) -
          (p : ℝ)*M.pairs.card*∑ e ∈ M.pairs,(z e).2.2|)) :
    z ∈ (d13 n p ∪ c6 n p (1/2)) ∪
      ⋃ m ∈ e23 n p,⋃ M : {M : PartialMatching n // M.pairs.card=m},
        ((e13 M.val (f5 p n m) ∩
          {z | w ≤ |(totalWifeRank (c18 z).1 (c18 z).2 M.val : ℝ) -
            (p : ℝ)*M.val.pairs.card*∑ e ∈ M.val.pairs,(z e).2.1|}) ∪
         (e13 M.val (f5 p n m) ∩
          {z | w ≤ |(totalHusbandRank (c18 z).1 (c18 z).2 M.val : ℝ) -
            (p : ℝ)*M.val.pairs.card*∑ e ∈ M.val.pairs,(z e).2.2|})):=by
  obtain ⟨M,hM,hdev⟩:=hz
  by_cases h : z ∈ d13 n p
  · exact Or.inl (Or.inl h)
  have hu : ((n-M.pairs.card : ℕ) : ℝ) ≤ (n : ℝ)*((p : ℝ)*n)^(-(1/4 : ℝ)):=by
    by_contra! ha
    exact h ⟨M,hM,ha⟩
  have hm:=hh M hu
  have hm_le:=d34 M
  have hwin : M.pairs.card ∈ e23 n p:=Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),by omega,hm,hu⟩
  by_cases hzr : (p : ℝ)*(∑ e ∈ M.pairs,(z e).2.1+(n-M.pairs.card : ℕ))*
      (∑ e ∈ M.pairs,(z e).2.2+(n-M.pairs.card : ℕ)) ≤ (1+1/2)*(M.pairs.card : ℝ)
  · have hX : 0 ≤ ∑ e ∈ M.pairs,(z e).2.1:=Finset.sum_nonneg fun e _=>(hZ.1 e.1 e.2).1
    have hY : 0 ≤ ∑ e ∈ M.pairs,(z e).2.2:=Finset.sum_nonneg fun e _=>(hZ.2 e.2 e.1).1
    refine Or.inr (Set.mem_iUnion.mpr ⟨M.pairs.card,Set.mem_iUnion.mpr ⟨hwin,
      Set.mem_iUnion.mpr ⟨⟨M,rfl⟩,?_⟩⟩⟩)
    rcases hdev with hd | hd
    · exact Or.inl ⟨⟨hM,hX,hY,hzr⟩,hd⟩
    · exact Or.inr ⟨⟨hM,hX,hY,hzr⟩,hd⟩
  · refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨M.pairs.card,Set.mem_iUnion.mpr ⟨⟨M,rfl⟩,?_⟩⟩))
    exact ⟨hM,Or.inl (not_le.mp hzr)⟩
lemma c92 {a n s K : ℝ} (ha : 0 < a) (hn : 0 < n) (hs : a/2 ≤ s)
    (hs2 : 4 ≤ (a/2)*s) (hK : K ≤ n*s^2) (hK0 : 0 ≤ K) :
    (a^2/32)*n ≤ (a*n*s-4*n)^2/(4*(K+(a*n*s-4*n))):=by
  set v:=a*n*s-4*n with hv
  have hv0 : (a/2)*n*s ≤ v:=by
    rw [hv]; nlinarith [mul_le_mul_of_nonneg_left hs2 hn.le]
  have hs0 : 0 < s:=lt_of_lt_of_le (by positivity) hs
  have hvpos : 0 < v:=lt_of_lt_of_le (by positivity) hv0
  rw [le_div_iff₀ (by positivity)]
  have h1 : 0 ≤ (v - (a/2)*n*s)*(v+(a/2)*n*s - (a^2/8)*n):=by
    apply mul_nonneg (by linarith)
    nlinarith [mul_pos ha hn,mul_le_mul_of_nonneg_left hs ha.le]
  have h2 : 0 ≤ a^2*n^2*s*(2*s-a):=by
    apply mul_nonneg (by positivity); linarith
  nlinarith [mul_le_mul_of_nonneg_left hK (show 0 ≤ (a^2/8)*n by positivity)]
lemma d64 (n : ℕ) (hn : 8 ≤ n) (p : unitInterval) (hp : 0 < (p : ℝ)) {a : ℝ}
    (ha : 0 < a) (hs : a/2 ≤ Real.sqrt ((p : ℝ)*n))
    (hs2 : 4 ≤ (a/2)*Real.sqrt ((p : ℝ)*n))
    (hhalf : ∀ M : PartialMatching n,
      ((n-M.pairs.card : ℕ) : ℝ) ≤ (n : ℝ)*((p : ℝ)*n)^(-(1/4 : ℝ)) → n ≤ 2*M.pairs.card)
    (hchoose : ∀ m ∈ e23 n p,
      ((n.choose (n-m) : ℕ) : ℝ)^2 ≤ Real.exp ((a^2/64)*n)) :
    e45 n p {z : d51 n | ∃ M : PartialMatching n,
      IsPartialStable (c18 z).1 (c18 z).2 M ∧
      (a*((n : ℝ)*Real.sqrt ((p : ℝ)*n)) ≤
          |(totalWifeRank (c18 z).1 (c18 z).2 M : ℝ) -
            (p : ℝ)*M.pairs.card*∑ e ∈ M.pairs,(z e).2.1| ∨
       a*((n : ℝ)*Real.sqrt ((p : ℝ)*n)) ≤
          |(totalHusbandRank (c18 z).1 (c18 z).2 M : ℝ) -
            (p : ℝ)*M.pairs.card*∑ e ∈ M.pairs,(z e).2.2|)} ≤
      (e45 n p (d13 n p) +
        e45 n p (c6 n p (1/2))) +
      ENNReal.ofReal (8*b86*(n : ℝ)^3*Real.exp (-(a^2/64)*n)):=by
  classical
  have : Finite (PartialMatching n):=(e66 n p 0).2.1
  letI : Fintype (PartialMatching n):=Fintype.ofFinite _
  set w:=a*((n : ℝ)*Real.sqrt ((p : ℝ)*n)) with hw
  set s:=Real.sqrt ((p : ℝ)*n) with hsdef
  have hnR : (0 : ℝ) < n:=by exact_mod_cast (show 0 < n by omega)
  have hA : 0 ≤ b86:=by unfold b86; positivity
  have hL : 0 ≤ Real.log (n : ℝ):=Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hs0 : 0 < s:=lt_of_lt_of_le (by positivity) hs
  have hsq : s^2=(p : ℝ)*n:=Real.sq_sqrt (by positivity)
  have hw4 : 4*(n : ℝ) < w:=by
    rw [hw]; nlinarith [mul_le_mul_of_nonneg_left hs2 hnR.le]
  set S:=e23 n p with hS
  have hterm (m : ℕ) (hm : m ∈ S) :
      (∑ M : {M : PartialMatching n // M.pairs.card=m},
        e45 n p ((e13 M.val (f5 p n m) ∩
          {z | w ≤ |(totalWifeRank (c18 z).1 (c18 z).2 M.val : ℝ) -
            (p : ℝ)*M.val.pairs.card*∑ e ∈ M.val.pairs,(z e).2.1|}) ∪
         (e13 M.val (f5 p n m) ∩
          {z | w ≤ |(totalHusbandRank (c18 z).1 (c18 z).2 M.val : ℝ) -
            (p : ℝ)*M.val.pairs.card*∑ e ∈ M.val.pairs,(z e).2.2|}))) ≤
      ENNReal.ofReal (4*(n : ℝ)*(b86*Real.log (n : ℝ))*Real.exp (-(a^2/64)*n)):=by
    obtain ⟨hmr,hm0,hmhalf,hmu⟩:=Finset.mem_filter.mp hm
    have hmn : m ≤ n:=by have:=Finset.mem_range.mp hmr; omega
    obtain ⟨d,rfl⟩ : ∃ d,m=d+1:=⟨m-1,by omega⟩
    have h1:=e30 p hp (n:=n) (d:=d) hmn hmhalf (by omega) hw4
    refine h1.trans ?_
    set v:=w - 4*(n : ℝ) with hv
    have hmR : ((d+1 : ℕ) : ℝ) ≤ n:=by exact_mod_cast hmn
    have hK : (p : ℝ)*((d+1 : ℕ) : ℝ)^2 ≤ (n : ℝ)*s^2:=by
      rw [hsq]
      have : ((d+1 : ℕ) : ℝ)^2 ≤ (n : ℝ)^2:=pow_le_pow_left₀ (Nat.cast_nonneg _) hmR 2
      nlinarith [mul_le_mul_of_nonneg_left this hp.le]
    have hexp:=c92 (a:=a) (n:=(n : ℝ)) (s:=s) (K:=(p : ℝ)*((d+1 : ℕ) : ℝ)^2)
      ha hnR hs hs2 hK (by positivity)
    have hvdef : a*(n : ℝ)*s - 4*n=v:=by rw [hv,hw]; ring
    rw [hvdef] at hexp
    have hdelta : ENNReal.ofReal (2*(2*Real.exp (-v^2/(4*((p : ℝ)*((d+1 : ℕ) : ℝ)^2+v))))) ≤
        ENNReal.ofReal (2*(2*Real.exp (-((a^2/32)*n)))):=by
      apply ENNReal.ofReal_le_ofReal
      have : -v^2/(4*((p : ℝ)*((d+1 : ℕ) : ℝ)^2+v)) ≤ -((a^2/32)*n):=by
        rw [neg_div]; exact neg_le_neg hexp
      nlinarith [Real.exp_le_exp.mpr this]
    have hC : ((n.choose (n-(d+1)) : ℕ) : ENNReal)^2 ≤ ENNReal.ofReal (Real.exp ((a^2/64)*n)):=by
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_pow (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hchoose _ hm)
    have hmE : ((d+1 : ℕ) : ENNReal) ≤ ENNReal.ofReal (n : ℝ):=by
      rw [ENNReal.ofReal_natCast]; exact_mod_cast hmn
    calc
      _ ≤ ENNReal.ofReal (2*(2*Real.exp (-((a^2/32)*n)))) *
          ((ENNReal.ofReal (Real.exp ((a^2/64)*n))*ENNReal.ofReal (n : ℝ)) *
            ENNReal.ofReal (b86*Real.log (n : ℝ))) :=
        mul_le_mul' hdelta (mul_le_mul' (mul_le_mul' hC hmE) le_rfl)
      _=ENNReal.ofReal (2*(2*Real.exp (-((a^2/32)*n)))*((Real.exp ((a^2/64)*n)*n) *
            (b86*Real.log (n : ℝ)))):=by
        rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
      _=_:=by
        congr 1
        have : Real.exp (-((a^2/32)*n))*Real.exp ((a^2/64)*n)=Real.exp (-(a^2/64)*n):=by
          rw [← Real.exp_add]; congr 1; ring
        calc _=4*(n : ℝ)*(b86*Real.log (n : ℝ)) *
              (Real.exp (-((a^2/32)*n))*Real.exp ((a^2/64)*n)):=by ring
          _=_:=by rw [this]
  set U : Set (d51 n):=((d13 n p ∪ c6 n p (1/2)) ∪
      ⋃ m ∈ S,⋃ M : {M : PartialMatching n // M.pairs.card=m},
        ((e13 M.val (f5 p n m) ∩
          {z | w ≤ |(totalWifeRank (c18 z).1 (c18 z).2 M.val : ℝ) -
            (p : ℝ)*M.val.pairs.card*∑ e ∈ M.val.pairs,(z e).2.1|}) ∪
         (e13 M.val (f5 p n m) ∩
          {z | w ≤ |(totalHusbandRank (c18 z).1 (c18 z).2 M.val : ℝ) -
            (p : ℝ)*M.val.pairs.card*∑ e ∈ M.val.pairs,(z e).2.2|}))) with hU
  have hsub : {z : d51 n | ∃ M : PartialMatching n,
      IsPartialStable (c18 z).1 (c18 z).2 M ∧
      (w ≤ |(totalWifeRank (c18 z).1 (c18 z).2 M : ℝ) -
            (p : ℝ)*M.pairs.card*∑ e ∈ M.pairs,(z e).2.1| ∨
       w ≤ |(totalHusbandRank (c18 z).1 (c18 z).2 M : ℝ) -
            (p : ℝ)*M.pairs.card*∑ e ∈ M.pairs,(z e).2.2|)} ≤ᵐ[e45 n p] U:=by
    filter_upwards [b65 n p] with z hZ hzs
    exact d44 (by omega) p w hhalf z ⟨hZ.1.2,hZ.2.2⟩ hzs
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) ?_))
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ m ∈ S,ENNReal.ofReal (4*(n : ℝ)*(b86*Real.log (n : ℝ))*
        Real.exp (-(a^2/64)*n)):=Finset.sum_le_sum fun m hm =>
      (measure_iUnion_fintype_le _ _).trans (hterm m hm)
    _=(S.card : ENNReal)*ENNReal.ofReal (4*(n : ℝ)*(b86*Real.log (n : ℝ))*
        Real.exp (-(a^2/64)*n)):=by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ((n+1 : ℕ) : ENNReal)*ENNReal.ofReal (4*(n : ℝ)*(b86*Real.log (n : ℝ))*
        Real.exp (-(a^2/64)*n)):=by
      apply mul_le_mul' _ le_rfl
      exact_mod_cast (show S.card ≤ n+1 by
        rw [hS]; unfold e23
        exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _))
    _=ENNReal.ofReal (((n : ℝ)+1)*(4*(n : ℝ)*(b86*Real.log (n : ℝ))*
        Real.exp (-(a^2/64)*n))):=by
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),Nat.cast_add,Nat.cast_one]
    _ ≤ _:=by
      apply ENNReal.ofReal_le_ofReal
      have hlog : Real.log (n : ℝ) ≤ n:=(Real.log_le_sub_one_of_pos hnR).trans (by linarith)
      have hn1 : (n : ℝ)+1 ≤ 2*n:=by
        have : (1 : ℝ) ≤ n:=by exact_mod_cast (show 1 ≤ n by omega)
        linarith
      have he:=Real.exp_nonneg (-(a^2/64)*n)
      calc _ ≤ (2*(n : ℝ))*(4*(n : ℝ)*(b86*(n : ℝ))*Real.exp (-(a^2/64)*n)):=by
            apply mul_le_mul hn1 _ (by positivity) (by positivity)
            apply mul_le_mul_of_nonneg_right _ he
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hA) (by positivity)
        _=_:=by ring
lemma e21 {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) (p : ∀ i,unitInterval)
    (hc : Tendsto (fun i=>(p i : ℝ)*(ns i : ℝ)) atTop atTop) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun i=>e45 (ns i) (p i) {z : d51 (ns i) |
      ∃ M : PartialMatching (ns i),
        IsPartialStable (c18 z).1 (c18 z).2 M ∧
        (a*((ns i : ℝ)*Real.sqrt ((p i : ℝ)*(ns i : ℝ))) ≤
            |(totalWifeRank (c18 z).1 (c18 z).2 M : ℝ) -
              (p i : ℝ)*M.pairs.card*∑ e ∈ M.pairs,(z e).2.1| ∨
         a*((ns i : ℝ)*Real.sqrt ((p i : ℝ)*(ns i : ℝ))) ≤
            |(totalHusbandRank (c18 z).1 (c18 z).2 M : ℝ) -
              (p i : ℝ)*M.pairs.card*∑ e ∈ M.pairs,(z e).2.2|)}) atTop (𝓝 0):=by
  have h₀:=c37 hns p hc
  have h₁:=b68 hns p hc (θ:=1/2) (by norm_num) (by norm_num)
  have ha2 : 0 < a^2/64:=by positivity
  have hA : 0 ≤ b86:=by unfold b86; positivity
  have hlim:=((a35 (a^2/64) ha2 3).comp hns).const_mul
    (8*b86)
  have hG : Tendsto (fun i=>ENNReal.ofReal (8*b86*(ns i : ℝ)^3*
      Real.exp (-(a^2/64)*(ns i : ℝ)))) atTop (𝓝 0):=by
    simpa [mul_assoc] using ENNReal.tendsto_ofReal hlim
  have hsum:=(h₀.add h₁).add hG
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _=>bot_le) ?_
  filter_upwards [hns.eventually_ge_atTop 8,
    hc.eventually_ge_atTop ((a/2)^2+(8/a)^2+1),a71 p hc,
    a9 hns p hc (a^2/64) ha2] with i hni hci hhalf hch
  have hcpos : 0 < (p i : ℝ)*(ns i : ℝ):=by
    have : (0 : ℝ) < (a/2)^2+(8/a)^2+1:=by positivity
    linarith
  have hp : 0 < (p i : ℝ):=pos_of_mul_pos_left hcpos (Nat.cast_nonneg _)
  have hs : a/2 ≤ Real.sqrt ((p i : ℝ)*(ns i : ℝ)) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (8/a)])
  have hs2 : 4 ≤ (a/2)*Real.sqrt ((p i : ℝ)*(ns i : ℝ)):=by
    have h8 : 8/a ≤ Real.sqrt ((p i : ℝ)*(ns i : ℝ)) :=
      Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (a/2)])
    have : 8 ≤ a*Real.sqrt ((p i : ℝ)*(ns i : ℝ)):=by
      rwa [div_le_iff₀ ha,mul_comm] at h8
    linarith
  exact d64 (ns i) hni (p i) hp ha hs hs2 hhalf hch
lemma c29 (m u : ℕ) (p : unitInterval) :
    Measurable (fun ζ : b56 m u =>
      f12 (e97 ∘ ζ.1.1) (e97 ∘ ζ.1.2) ζ.2.2) ∧
    Measurable (fun ζ : b56 m u =>
      e55 (e97 ∘ ζ.1.1) (e97 ∘ ζ.1.2) ζ.2.2) ∧
    Measurable (fun ζ : b56 m u =>
      f18 p (e97 ∘ ζ.1.1) (e97 ∘ ζ.1.2)) ∧
    Measurable (fun ζ : b56 m u =>
      e84 p (e97 ∘ ζ.1.1) (e97 ∘ ζ.1.2)):=by
  classical
  have hc1 (i : Fin m) : Measurable (fun ζ : b56 m u =>
      ((e97 (ζ.1.1 i) : unitInterval) : ℝ)) :=
    b52.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))
  have hc2 (i : Fin m) : Measurable (fun ζ : b56 m u =>
      ((e97 (ζ.1.2 i) : unitInterval) : ℝ)) :=
    b52.comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))
  have hw (e : d30 m u) : Measurable (fun ζ : b56 m u=>ζ.2.2 e) :=
    (measurable_pi_apply e).comp (measurable_snd.comp measurable_snd)
  have hwm (e : d30 m u) : MeasurableSet {ζ : b56 m u |
      (ζ.2.2 e).1=true}:=(measurable_fst.comp (hw e)) (measurableSet_singleton true)
  have hwx (e : d30 m u) : Measurable (fun ζ : b56 m u =>
      (ζ.2.2 e).2.1):=measurable_fst.comp (measurable_snd.comp (hw e))
  have hwy (e : d30 m u) : Measurable (fun ζ : b56 m u =>
      (ζ.2.2 e).2.2):=measurable_snd.comp (measurable_snd.comp (hw e))
  have hcountW : Measurable (fun ζ : b56 m u =>
      f12 (e97 ∘ ζ.1.1) (e97 ∘ ζ.1.2) ζ.2.2):=by
    unfold f12
    refine Finset.measurable_sum _ fun k _=>?_
    have : (fun ζ : b56 m u=>e10
        (e64 ((e97 ∘ ζ.1.1) k.1.1) ((e97 ∘ ζ.1.2) k.1.2))
        (ζ.2.2 (f26 k.1.1 k.1.2 k.2)))=fun ζ=>if ((ζ.2.2 (f26 k.1.1 k.1.2 k.2)).1=true ∧
          (ζ.2.2 (f26 k.1.1 k.1.2 k.2)).2.1 < ((e97 (ζ.1.1 k.1.1) : unitInterval) : ℝ) ∧
          ((e97 (ζ.1.2 k.1.2) : unitInterval) : ℝ) ≤ (ζ.2.2 (f26 k.1.1 k.1.2 k.2)).2.2)
          then (1 : ℝ) else 0:=by
      ext ζ
      simp only [e10,Set.indicator_apply,e64,Set.mem_prod,
        Set.mem_singleton_iff,Set.mem_Iio,Set.mem_Ici,Function.comp_apply]
    rw [this]
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (hwm _).inter ((measurableSet_lt (hwx _) (hc1 _)).inter (measurableSet_le (hc2 _) (hwy _)))
  have hcountH : Measurable (fun ζ : b56 m u =>
      e55 (e97 ∘ ζ.1.1) (e97 ∘ ζ.1.2) ζ.2.2):=by
    unfold e55
    refine Finset.measurable_sum _ fun k _=>?_
    have : (fun ζ : b56 m u=>e10
        (d77 ((e97 ∘ ζ.1.1) k.1.2) ((e97 ∘ ζ.1.2) k.1.1))
        (ζ.2.2 (f26 k.1.2 k.1.1 k.2.symm)))=fun ζ=>if ((ζ.2.2 (f26 k.1.2 k.1.1 k.2.symm)).1=true ∧
          ((e97 (ζ.1.1 k.1.2) : unitInterval) : ℝ) ≤ (ζ.2.2 (f26 k.1.2 k.1.1 k.2.symm)).2.1 ∧
          (ζ.2.2 (f26 k.1.2 k.1.1 k.2.symm)).2.2 < ((e97 (ζ.1.2 k.1.1) : unitInterval) : ℝ))
          then (1 : ℝ) else 0:=by
      ext ζ
      simp only [e10,Set.indicator_apply,d77,Set.mem_prod,
        Set.mem_singleton_iff,Set.mem_Iio,Set.mem_Ici,Function.comp_apply]
    rw [this]
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (hwm _).inter ((measurableSet_le (hc1 _) (hwx _)).inter (measurableSet_lt (hwy _) (hc2 _)))
  have hmeanW : Measurable (fun ζ : b56 m u =>
      f18 p (e97 ∘ ζ.1.1) (e97 ∘ ζ.1.2)):=by
    unfold f18
    refine Finset.measurable_sum _ fun i _=>Finset.measurable_sum _ fun j _=>?_
    exact ((measurable_const.mul (hc1 i)).mul (measurable_const.sub (hc2 j))).div
      (measurable_const.sub ((measurable_const.mul (hc1 i)).mul (hc2 j)))
  have hmeanH : Measurable (fun ζ : b56 m u =>
      e84 p (e97 ∘ ζ.1.1) (e97 ∘ ζ.1.2)):=by
    unfold e84
    refine Finset.measurable_sum _ fun i _=>Finset.measurable_sum _ fun j _=>?_
    exact ((measurable_const.mul (measurable_const.sub (hc1 j))).mul (hc2 i)).div
      (measurable_const.sub ((measurable_const.mul (hc1 j)).mul (hc2 i)))
  exact ⟨hcountW,hcountH,hmeanW,hmeanH⟩
def e99 (m u : ℕ) (p : unitInterval) (n : ℕ) (a K : ℝ) :
    Set (b56 m u) :=
  {ζ | K ≤ (p : ℝ)*∑ i,((e97 (ζ.1.1 i) : unitInterval) : ℝ) ∧
    a*((p : ℝ)*n*∑ i,((e97 (ζ.1.1 i) : unitInterval) : ℝ)) - 4*n ≤
      |f12 (e97 ∘ ζ.1.1) (e97 ∘ ζ.1.2) ζ.2.2 -
        f18 p (e97 ∘ ζ.1.1) (e97 ∘ ζ.1.2)|}
def e42 (m u : ℕ) (p : unitInterval) (n : ℕ) (a K : ℝ) :
    Set (b56 m u) :=
  {ζ | K ≤ (p : ℝ)*∑ i,((e97 (ζ.1.2 i) : unitInterval) : ℝ) ∧
    a*((p : ℝ)*n*∑ i,((e97 (ζ.1.2 i) : unitInterval) : ℝ)) - 4*n ≤
      |e55 (e97 ∘ ζ.1.1) (e97 ∘ ζ.1.2) ζ.2.2 -
        e84 p (e97 ∘ ζ.1.1) (e97 ∘ ζ.1.2)|}
lemma c98 (m u : ℕ) (p : unitInterval) (n : ℕ) (a K : ℝ) :
    MeasurableSet (e99 m u p n a K) ∧ MeasurableSet (e42 m u p n a K):=by
  obtain ⟨hcW,hcH,hmW,hmH⟩:=c29 m u p
  have hc1 (i : Fin m) : Measurable (fun ζ : b56 m u =>
      ((e97 (ζ.1.1 i) : unitInterval) : ℝ)) :=
    b52.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))
  have hc2 (i : Fin m) : Measurable (fun ζ : b56 m u =>
      ((e97 (ζ.1.2 i) : unitInterval) : ℝ)) :=
    b52.comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))
  have hX : Measurable (fun ζ : b56 m u =>
      ∑ i,((e97 (ζ.1.1 i) : unitInterval) : ℝ)):=Finset.measurable_sum _ fun i _=>hc1 i
  have hY : Measurable (fun ζ : b56 m u =>
      ∑ i,((e97 (ζ.1.2 i) : unitInterval) : ℝ)):=Finset.measurable_sum _ fun i _=>hc2 i
  refine ⟨(measurableSet_le measurable_const (measurable_const.mul hX)).inter
      (measurableSet_le ((measurable_const.mul ((measurable_const.mul measurable_const).mul hX)).sub
        measurable_const) (continuous_abs.measurable.comp (hcW.sub hmW))),
    (measurableSet_le measurable_const (measurable_const.mul hY)).inter
      (measurableSet_le ((measurable_const.mul ((measurable_const.mul measurable_const).mul hY)).sub
        measurable_const) (continuous_abs.measurable.comp (hcH.sub hmH)))⟩
lemma e52 {a n K Λ μ : ℝ} (ha : 0 < a) (hn : 0 < n) (hK : 8 ≤ a*K)
    (hΛ : n*K ≤ Λ) (hμ0 : 0 ≤ μ) (hμ : μ ≤ Λ) :
    (a^2*K/(16+8*a))*n ≤ (a*Λ-4*n)^2/(4*(μ+(a*Λ-4*n))):=by
  have hK0 : 0 < K:=by
    by_contra h; push_neg at h; nlinarith
  have hΛ8 : 8*n ≤ a*Λ:=by nlinarith [mul_le_mul_of_nonneg_left hΛ ha.le]
  have hΛ0 : 0 < Λ:=by nlinarith [mul_pos hn hK0]
  set v:=a*Λ-4*n with hv
  have hv0 : (a/2)*Λ ≤ v:=by rw [hv]; nlinarith
  have hvpos : 0 < v:=lt_of_lt_of_le (by positivity) hv0
  have hD : 0 < 16+8*a:=by positivity
  rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hD]
  have h1 : a^2*K*n ≤ a^2*Λ:=by nlinarith [mul_le_mul_of_nonneg_left hΛ (sq_nonneg a)]
  have h2 : a^2*K*n*(4*(μ+v)) ≤ a^2*Λ*(4*(Λ+v)) :=
    mul_le_mul h1 (by linarith) (by positivity) (by positivity)
  have ht : 0 ≤ v - (a/2)*Λ:=by linarith
  have h3 : 0 ≤ (v - (a/2)*Λ)*(2*(4+2*a)*(a/2)*Λ - a^2*Λ):=by
    apply mul_nonneg ht; nlinarith [mul_pos ha hΛ0]
  nlinarith [mul_nonneg ht ht]
lemma e48 (m u n : ℕ) (hmn : m ≤ n) (hn : 0 < n) (p : unitInterval)
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) {a K : ℝ} (ha : 0 < a) (hK : 8 ≤ a*K) :
    c57 m u p (b94 B ∩ e99 m u p n a K) ≤
      ENNReal.ofReal (2*Real.exp (-((a^2*K/(16+8*a))*n))) *
        c57 m u p (b94 B):=by
  refine b91 p B hB _ (c98 m u p n a K).1 _
    ENNReal.ofReal_ne_top fun xy _=>?_
  by_cases hvalid : K ≤ (p : ℝ)*∑ i,((e97 (xy.1 i) : unitInterval) : ℝ)
  · set Xc:=∑ i,((e97 (xy.1 i) : unitInterval) : ℝ) with hXc
    have hnR : (0 : ℝ) < n:=by exact_mod_cast hn
    have hK0 : 0 < K:=by by_contra h; push_neg at h; nlinarith
    have hΛ : (n : ℝ)*K ≤ (p : ℝ)*n*Xc:=by nlinarith [mul_le_mul_of_nonneg_left hvalid hnR.le]
    have hbnd : f18 p (e97 ∘ xy.1) (e97 ∘ xy.2) ≤ (p : ℝ)*m*Xc :=
      (d50 p (e97 ∘ xy.1) (e97 ∘ xy.2)).2
    have hμle : f18 p (e97 ∘ xy.1) (e97 ∘ xy.2) ≤ (p : ℝ)*n*Xc:=by
      refine hbnd.trans ?_
      have hX0 : 0 ≤ Xc:=Finset.sum_nonneg fun i _=>(e97 (xy.1 i)).2.1
      have hmR : (m : ℝ) ≤ n:=by exact_mod_cast hmn
      have:=mul_le_mul_of_nonneg_right hmR (mul_nonneg p.2.1 hX0)
      nlinarith
    have hμ0:=d52 p (e97 ∘ xy.1) (e97 ∘ xy.2)
    have hexp:=e52 (a:=a) (n:=(n : ℝ)) (K:=K) (Λ:=(p : ℝ)*n*Xc) ha hnR hK hΛ hμ0 hμle
    have hvpos : 0 < a*((p : ℝ)*n*Xc) - 4*n:=by nlinarith [mul_le_mul_of_nonneg_left hΛ ha.le]
    have hset : {off | (xy,((fun _ : Fin m=>true),off)) ∈ e99 m u p n a K} =
        {off | a*((p : ℝ)*n*Xc) - 4*n ≤ |f12 (e97 ∘ xy.1) (e97 ∘ xy.2) off -
          f18 p (e97 ∘ xy.1) (e97 ∘ xy.2)|} :=
      Set.ext fun off=>⟨fun h=>h.2,fun h=>⟨hvalid,h⟩⟩
    rw [hset,Set.inter_comm]
    refine (e11 p (e97 ∘ xy.1) (e97 ∘ xy.2) hvpos).trans ?_
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have : -(a*((p : ℝ)*n*Xc) - 4*n)^2/(4*(f18 p (e97 ∘ xy.1) (e97 ∘ xy.2) +
        (a*((p : ℝ)*n*Xc) - 4*n))) ≤ -((a^2*K/(16+8*a))*n):=by
      rw [neg_div]; exact neg_le_neg hexp
    nlinarith [Real.exp_le_exp.mpr this]
  · have hset : {off | (xy,((fun _ : Fin m=>true),off)) ∈ e99 m u p n a K}=∅ :=
      Set.eq_empty_of_forall_notMem fun off h=>hvalid h.1
    rw [hset]; simp
lemma d68 (m u n : ℕ) (hmn : m ≤ n) (hn : 0 < n) (p : unitInterval)
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) {a K : ℝ} (ha : 0 < a) (hK : 8 ≤ a*K) :
    c57 m u p (b94 B ∩ e42 m u p n a K) ≤
      ENNReal.ofReal (2*Real.exp (-((a^2*K/(16+8*a))*n))) *
        c57 m u p (b94 B):=by
  refine b91 p B hB _ (c98 m u p n a K).2 _
    ENNReal.ofReal_ne_top fun xy _=>?_
  by_cases hvalid : K ≤ (p : ℝ)*∑ i,((e97 (xy.2 i) : unitInterval) : ℝ)
  · set Yc:=∑ i,((e97 (xy.2 i) : unitInterval) : ℝ) with hYc
    have hnR : (0 : ℝ) < n:=by exact_mod_cast hn
    have hK0 : 0 < K:=by by_contra h; push_neg at h; nlinarith
    have hΛ : (n : ℝ)*K ≤ (p : ℝ)*n*Yc:=by nlinarith [mul_le_mul_of_nonneg_left hvalid hnR.le]
    have hbnd : f18 p (e97 ∘ xy.2) (e97 ∘ xy.1) ≤ (p : ℝ)*m*Yc :=
      (d50 p (e97 ∘ xy.2) (e97 ∘ xy.1)).2
    have hμle : e84 p (e97 ∘ xy.1) (e97 ∘ xy.2) ≤ (p : ℝ)*n*Yc:=by
      rw [d94]
      refine hbnd.trans ?_
      have hY0 : 0 ≤ Yc:=Finset.sum_nonneg fun i _=>(e97 (xy.2 i)).2.1
      have hmR : (m : ℝ) ≤ n:=by exact_mod_cast hmn
      have:=mul_le_mul_of_nonneg_right hmR (mul_nonneg p.2.1 hY0)
      nlinarith
    have hμ0 : 0 ≤ e84 p (e97 ∘ xy.1) (e97 ∘ xy.2):=by
      rw [d94]; exact d52 _ _ _
    have hexp:=e52 (a:=a) (n:=(n : ℝ)) (K:=K) (Λ:=(p : ℝ)*n*Yc) ha hnR hK hΛ hμ0 hμle
    have hvpos : 0 < a*((p : ℝ)*n*Yc) - 4*n:=by nlinarith [mul_le_mul_of_nonneg_left hΛ ha.le]
    have hset : {off | (xy,((fun _ : Fin m=>true),off)) ∈ e42 m u p n a K} =
        {off | a*((p : ℝ)*n*Yc) - 4*n ≤ |e55 (e97 ∘ xy.1) (e97 ∘ xy.2) off -
          e84 p (e97 ∘ xy.1) (e97 ∘ xy.2)|} :=
      Set.ext fun off=>⟨fun h=>h.2,fun h=>⟨hvalid,h⟩⟩
    rw [hset,Set.inter_comm]
    refine (c78 p (e97 ∘ xy.1) (e97 ∘ xy.2) hvpos).trans ?_
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have : -(a*((p : ℝ)*n*Yc) - 4*n)^2/(4*(e84 p (e97 ∘ xy.1) (e97 ∘ xy.2) +
        (a*((p : ℝ)*n*Yc) - 4*n))) ≤ -((a^2*K/(16+8*a))*n):=by
      rw [neg_div]; exact neg_le_neg hexp
    nlinarith [Real.exp_le_exp.mpr this]
  · have hset : {off | (xy,((fun _ : Fin m=>true),off)) ∈ e42 m u p n a K}=∅ :=
      Set.eq_empty_of_forall_notMem fun off h=>hvalid h.1
    rw [hset]; simp
lemma a50 {n : ℕ} (p : unitInterval) (M : PartialMatching n)
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) (hBreg : ∀ xy ∈ B,(p : ℝ)*xy.1*xy.2 ≤ 2*n)
    {a K : ℝ} :
    (Measure.pi fun _ : Fin n × Fin n=>f24 p)
      (e13 M B ∩ {z | K ≤ (p : ℝ)*∑ e ∈ M.pairs,(z e).2.1 ∧
        a*((p : ℝ)*n*∑ e ∈ M.pairs,(z e).2.1) ≤ |(totalWifeRank (c18 z).1
        (c18 z).2 M : ℝ) - (p : ℝ)*M.pairs.card*∑ e ∈ M.pairs,(z e).2.1|}) ≤
      c57 M.pairs.card (n - M.pairs.card) p
        (b94 B ∩ e99 M.pairs.card (n - M.pairs.card) p n a K):=by
  classical
  obtain ⟨f,g,hlabels,hF⟩:=e80 n p M
  have h:=(a7 (m:=M.pairs.card) (u:=n - M.pairs.card) hB).inter
    (c98 M.pairs.card (n - M.pairs.card) p n a K).1
  rw [← hF.measure_preimage h.nullMeasurableSet]
  apply measure_mono_ae
  filter_upwards [b65 n p] with z hZ hz
  refine ⟨a68 M f g hlabels B z hZ.1.1 hZ.2.1 hZ.1.2 hZ.2.2 hz.1,?_⟩
  have hM:=hz.1.1
  have hWf:=d7 M f g hlabels z hZ.1.1 hZ.2.1 hZ.1.2 hZ.2.2 hM
  have hXs:=e51 M f g hlabels (fun e=>(z e).2.1)
  have hYs:=e51 M f g hlabels (fun e=>(z e).2.2)
  show K ≤ (p : ℝ)*∑ i : Fin M.pairs.card,((e97 ((z (f.symm (.inl i),g.symm (.inl i))).2.1) : unitInterval) : ℝ) ∧
    a*((p : ℝ)*n*∑ i : Fin M.pairs.card,((e97 ((z (f.symm (.inl i),g.symm (.inl i))).2.1) : unitInterval) : ℝ)) - 4*n ≤
    |f12 (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1)
        (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2)
        (fun e=>z (f.symm e.val.1,g.symm e.val.2)) -
      f18 p (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1)
        (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2)|
  have hbnd:=d50 p (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1)
    (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2)
  have hcx : ∑ i : Fin M.pairs.card,(((e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1) i : unitInterval) : ℝ) =
      ∑ e ∈ M.pairs,(z e).2.1:=by
    rw [hXs]
    refine Finset.sum_congr rfl fun i _=>?_
    exact e19 (hZ.1.2 _ _)
  have hcy : ∑ i : Fin M.pairs.card,(((e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2) i : unitInterval) : ℝ) =
      ∑ e ∈ M.pairs,(z e).2.2:=by
    rw [hYs]
    refine Finset.sum_congr rfl fun i _=>?_
    exact e19 (hZ.2.2 _ _)
  dsimp only at hbnd
  rw [hcx,hcy] at hbnd
  have hbnd' : (p : ℝ)*M.pairs.card*(∑ e ∈ M.pairs,(z e).2.1) - (p : ℝ)*(∑ e ∈ M.pairs,(z e).2.1) -
      (p : ℝ)*(∑ e ∈ M.pairs,(z e).2.1)*(∑ e ∈ M.pairs,(z e).2.2) ≤
      f18 p (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1)
        (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2) ∧
      f18 p (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1)
        (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2) ≤
        (p : ℝ)*M.pairs.card*(∑ e ∈ M.pairs,(z e).2.1):=hbnd
  have hcx' : ∑ i : Fin M.pairs.card,((e97 ((z (f.symm (.inl i),g.symm (.inl i))).2.1) : unitInterval) : ℝ) =
      ∑ e ∈ M.pairs,(z e).2.1:=hcx
  rw [hcx']
  set cnt:=f12 (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1)
        (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2)
        (fun e=>z (f.symm e.val.1,g.symm e.val.2)) with hcnt
  set μ:=f18 p (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1)
        (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2) with hμ
  set Xs:=∑ e ∈ M.pairs,(z e).2.1 with hXsd
  set Ys:=∑ e ∈ M.pairs,(z e).2.2 with hYsd
  have hXsm : Xs ≤ M.pairs.card:=by
    rw [hXs]
    calc _ ≤ ∑ _i : Fin M.pairs.card,(1 : ℝ):=Finset.sum_le_sum fun i _=>(hZ.1.2 _ _).2
      _=_:=by simp
  have hXs0 : 0 ≤ Xs:=by rw [hXsd]; exact Finset.sum_nonneg fun e _=>(hZ.1.2 e.1 e.2).1
  have hmn : (M.pairs.card : ℝ) ≤ n:=by exact_mod_cast d34 M
  have hreg : (p : ℝ)*Xs*Ys ≤ 2*n:=hBreg _ hz.1.2
  have hp0:=p.2.1
  have hp1:=p.2.2
  have hpX : (p : ℝ)*Xs ≤ n:=(mul_le_of_le_one_left hXs0 hp1).trans (hXsm.trans hmn)
  have hW : a*((p : ℝ)*n*Xs) ≤ |(totalWifeRank (c18 z).1 (c18 z).2 M : ℝ) -
      (p : ℝ)*M.pairs.card*Xs|:=hz.2.2
  rw [hWf] at hW
  refine ⟨hz.2.1,?_⟩
  by_contra hcon
  push_neg at hcon
  have ht : |(M.pairs.card : ℝ)+cnt - (p : ℝ)*M.pairs.card*Xs| < a*((p : ℝ)*n*Xs):=by
    rw [abs_lt] at hcon ⊢
    constructor <;> nlinarith [hbnd'.1,hbnd'.2,hcon.1,hcon.2,hreg,hpX,hXsm,hmn,Nat.cast_nonneg (α:=ℝ) M.pairs.card]
  exact absurd hW (not_le.mpr ht)
lemma a23 {n : ℕ} (p : unitInterval) (M : PartialMatching n)
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) (hBreg : ∀ xy ∈ B,(p : ℝ)*xy.1*xy.2 ≤ 2*n)
    {a K : ℝ} :
    (Measure.pi fun _ : Fin n × Fin n=>f24 p)
      (e13 M B ∩ {z | K ≤ (p : ℝ)*∑ e ∈ M.pairs,(z e).2.2 ∧
        a*((p : ℝ)*n*∑ e ∈ M.pairs,(z e).2.2) ≤ |(totalHusbandRank (c18 z).1
        (c18 z).2 M : ℝ) - (p : ℝ)*M.pairs.card*∑ e ∈ M.pairs,(z e).2.2|}) ≤
      c57 M.pairs.card (n - M.pairs.card) p
        (b94 B ∩ e42 M.pairs.card (n - M.pairs.card) p n a K):=by
  classical
  obtain ⟨f,g,hlabels,hF⟩:=e80 n p M
  have h:=(a7 (m:=M.pairs.card) (u:=n - M.pairs.card) hB).inter
    (c98 M.pairs.card (n - M.pairs.card) p n a K).2
  rw [← hF.measure_preimage h.nullMeasurableSet]
  apply measure_mono_ae
  filter_upwards [b65 n p] with z hZ hz
  refine ⟨a68 M f g hlabels B z hZ.1.1 hZ.2.1 hZ.1.2 hZ.2.2 hz.1,?_⟩
  have hM:=hz.1.1
  have hWf:=c20 M f g hlabels z hZ.1.1 hZ.2.1 hZ.1.2 hZ.2.2 hM
  have hXs:=e51 M f g hlabels (fun e=>(z e).2.1)
  have hYs:=e51 M f g hlabels (fun e=>(z e).2.2)
  show K ≤ (p : ℝ)*∑ i : Fin M.pairs.card,((e97 ((z (f.symm (.inl i),g.symm (.inl i))).2.2) : unitInterval) : ℝ) ∧
    a*((p : ℝ)*n*∑ i : Fin M.pairs.card,((e97 ((z (f.symm (.inl i),g.symm (.inl i))).2.2) : unitInterval) : ℝ)) - 4*n ≤
    |e55 (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1)
        (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2)
        (fun e=>z (f.symm e.val.1,g.symm e.val.2)) -
      e84 p (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1)
        (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2)|
  have hbnd:=d50 p (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2)
    (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1)
  have hcx : ∑ i : Fin M.pairs.card,(((e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1) i : unitInterval) : ℝ) =
      ∑ e ∈ M.pairs,(z e).2.1:=by
    rw [hXs]
    refine Finset.sum_congr rfl fun i _=>?_
    exact e19 (hZ.1.2 _ _)
  have hcy : ∑ i : Fin M.pairs.card,(((e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2) i : unitInterval) : ℝ) =
      ∑ e ∈ M.pairs,(z e).2.2:=by
    rw [hYs]
    refine Finset.sum_congr rfl fun i _=>?_
    exact e19 (hZ.2.2 _ _)
  dsimp only at hbnd
  rw [hcx,hcy] at hbnd
  have hbnd' : (p : ℝ)*M.pairs.card*(∑ e ∈ M.pairs,(z e).2.2) - (p : ℝ)*(∑ e ∈ M.pairs,(z e).2.2) -
      (p : ℝ)*(∑ e ∈ M.pairs,(z e).2.2)*(∑ e ∈ M.pairs,(z e).2.1) ≤
      e84 p (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1)
        (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2) ∧
      e84 p (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1)
        (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2) ≤
        (p : ℝ)*M.pairs.card*(∑ e ∈ M.pairs,(z e).2.2):=by
    rw [d94]; exact hbnd
  have hcy' : ∑ i : Fin M.pairs.card,((e97 ((z (f.symm (.inl i),g.symm (.inl i))).2.2) : unitInterval) : ℝ) =
      ∑ e ∈ M.pairs,(z e).2.2:=hcy
  rw [hcy']
  set cnt:=e55 (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1)
        (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2)
        (fun e=>z (f.symm e.val.1,g.symm e.val.2)) with hcnt
  set μ:=e84 p (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.1)
        (e97 ∘ fun i=>(z (f.symm (.inl i),g.symm (.inl i))).2.2) with hμ
  set Xs:=∑ e ∈ M.pairs,(z e).2.1 with hXsd
  set Ys:=∑ e ∈ M.pairs,(z e).2.2 with hYsd
  have hXsm : Xs ≤ M.pairs.card:=by
    rw [hXs]
    calc _ ≤ ∑ _i : Fin M.pairs.card,(1 : ℝ):=Finset.sum_le_sum fun i _=>(hZ.1.2 _ _).2
      _=_:=by simp
  have hXs0 : 0 ≤ Xs:=by rw [hXsd]; exact Finset.sum_nonneg fun e _=>(hZ.1.2 e.1 e.2).1
  have hYsm : Ys ≤ M.pairs.card:=by
    rw [hYs]
    calc _ ≤ ∑ _i : Fin M.pairs.card,(1 : ℝ):=Finset.sum_le_sum fun i _=>(hZ.2.2 _ _).2
      _=_:=by simp
  have hYs0 : 0 ≤ Ys:=by rw [hYsd]; exact Finset.sum_nonneg fun e _=>(hZ.2.2 e.2 e.1).1
  have hmn : (M.pairs.card : ℝ) ≤ n:=by exact_mod_cast d34 M
  have hreg : (p : ℝ)*Xs*Ys ≤ 2*n:=hBreg _ hz.1.2
  have hp0:=p.2.1
  have hp1:=p.2.2
  have hpX : (p : ℝ)*Ys ≤ n:=(mul_le_of_le_one_left hYs0 hp1).trans (hYsm.trans hmn)
  have hW : a*((p : ℝ)*n*Ys) ≤ |(totalHusbandRank (c18 z).1 (c18 z).2 M : ℝ) -
      (p : ℝ)*M.pairs.card*Ys|:=hz.2.2
  rw [hWf] at hW
  refine ⟨hz.2.1,?_⟩
  by_contra hcon
  push_neg at hcon
  have ht : |(M.pairs.card : ℝ)+cnt - (p : ℝ)*M.pairs.card*Ys| < a*((p : ℝ)*n*Ys):=by
    rw [abs_lt] at hcon ⊢
    constructor <;> nlinarith [hbnd'.1,hbnd'.2,hcon.1,hcon.2,hreg,hpX,hYsm,hmn,Nat.cast_nonneg (α:=ℝ) M.pairs.card]
  exact absurd hW (not_le.mpr ht)
lemma f20 {W D a : ℝ} (hD : 0 < D) (h : a < |W/D - 1|) : a*D < |W - D|:=by
  have e : W/D - 1=(W - D)/D:=by field_simp
  rw [e,abs_div,abs_of_pos hD,lt_div_iff₀ hD] at h
  exact h
lemma a52 {n : ℕ} (hn : 0 < n) (p : unitInterval) {a K θ : ℝ}
    (ha : 0 < a) (hθ : θ ≤ 1/2) (hθa : θ ≤ a) (hK : 0 < K)
    (z : d51 n)
    (hZ : (∀ i j,(z (i,j)).2.1 ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ j i,(z (i,j)).2.2 ∈ Set.Icc (0 : ℝ) 1))
    (hz : ∃ M : PartialMatching n,
      IsPartialStable (c18 z).1 (c18 z).2 M ∧
      M.pairs.card=n ∧
      ¬ (0 < ∑ e ∈ M.pairs,(z e).2.1 ∧ 0 < ∑ e ∈ M.pairs,(z e).2.2 ∧
        |(totalWifeRank (c18 z).1 (c18 z).2 M : ℝ) /
          ((p : ℝ)*n*∑ e ∈ M.pairs,(z e).2.1) - 1| ≤ a ∧
        |(totalHusbandRank (c18 z).1 (c18 z).2 M : ℝ) /
          ((p : ℝ)*n*∑ e ∈ M.pairs,(z e).2.2) - 1| ≤ a ∧
        |(p : ℝ)*(∑ e ∈ M.pairs,(z e).2.1)*(∑ e ∈ M.pairs,(z e).2.2) / n - 1| ≤ a)) :
    z ∈ ({z : d51 n | ∃ M : PartialMatching n,
        IsPartialStable (c18 z).1 (c18 z).2 M ∧
          M.pairs.card=n ∧
          ((p : ℝ)*∑ e ∈ M.pairs,(z e).2.1 ≤ K ∨ (p : ℝ)*∑ e ∈ M.pairs,(z e).2.2 ≤ K)} ∪
      c6 n p θ) ∪
      ⋃ M : {M : PartialMatching n // M.pairs.card=n},
        ((e13 M.val (f5 p n n) ∩
          {z | K ≤ (p : ℝ)*∑ e ∈ M.val.pairs,(z e).2.1 ∧
            a*((p : ℝ)*n*∑ e ∈ M.val.pairs,(z e).2.1) ≤
            |(totalWifeRank (c18 z).1 (c18 z).2 M.val : ℝ) -
              (p : ℝ)*M.val.pairs.card*∑ e ∈ M.val.pairs,(z e).2.1|}) ∪
         (e13 M.val (f5 p n n) ∩
          {z | K ≤ (p : ℝ)*∑ e ∈ M.val.pairs,(z e).2.2 ∧
            a*((p : ℝ)*n*∑ e ∈ M.val.pairs,(z e).2.2) ≤
            |(totalHusbandRank (c18 z).1 (c18 z).2 M.val : ℝ) -
              (p : ℝ)*M.val.pairs.card*∑ e ∈ M.val.pairs,(z e).2.2|})):=by
  obtain ⟨M,hM,hcard,hbad⟩:=hz
  have hnR : (0 : ℝ) < n:=by exact_mod_cast hn
  have hcR : (M.pairs.card : ℝ)=n:=by exact_mod_cast hcard
  set Xs:=∑ e ∈ M.pairs,(z e).2.1 with hXs
  set Ys:=∑ e ∈ M.pairs,(z e).2.2 with hYs
  have hX0 : 0 ≤ Xs:=Finset.sum_nonneg fun e _=>(hZ.1 e.1 e.2).1
  have hY0 : 0 ≤ Ys:=Finset.sum_nonneg fun e _=>(hZ.2 e.2 e.1).1
  by_cases hsmall : (p : ℝ)*Xs ≤ K ∨ (p : ℝ)*Ys ≤ K
  · exact Or.inl (Or.inl ⟨M,hM,hcard,hsmall⟩)
  push_neg at hsmall
  have hpX : 0 < (p : ℝ)*Xs:=hK.trans hsmall.1
  have hpY : 0 < (p : ℝ)*Ys:=hK.trans hsmall.2
  have hp0 : 0 < (p : ℝ):=by
    rcases (p.2.1).eq_or_lt with h | h
    · rw [← h] at hpX; simp at hpX
    · exact h
  have hXpos : 0 < Xs:=pos_of_mul_pos_right hpX hp0.le
  have hYpos : 0 < Ys:=pos_of_mul_pos_right hpY hp0.le
  by_cases htail : |(p : ℝ)*Xs*Ys / n - 1| ≤ θ
  · have hzone : |(p : ℝ)*Xs*Ys / n - 1| ≤ a:=htail.trans hθa
    have hpn : 0 < (p : ℝ)*n*Xs:=by positivity
    have hpn' : 0 < (p : ℝ)*n*Ys:=by positivity
    have hT : (p : ℝ)*Xs*Ys ≤ (1+1/2)*n:=by
      have h1:=(abs_le.mp htail).2
      have h2 : (p : ℝ)*Xs*Ys / n ≤ 1+θ:=by linarith
      rw [div_le_iff₀ hnR] at h2
      nlinarith
    have hreg : (Xs,Ys) ∈ f5 p n n:=⟨hX0,hY0,by simpa using hT⟩
    have hmem : ∀ T : Set (d51 n),z ∈ T →
        z ∈ ⋃ M : {M : PartialMatching n // M.pairs.card=n},T:=fun T hT'=>by
      exact Set.mem_iUnion.mpr ⟨⟨M,hcard⟩,hT'⟩
    refine Or.inr (Set.mem_iUnion.mpr ⟨⟨M,hcard⟩,?_⟩)
    by_cases hW : |(totalWifeRank (c18 z).1 (c18 z).2 M : ℝ) /
          ((p : ℝ)*n*Xs) - 1| ≤ a
    · have hH : ¬ |(totalHusbandRank (c18 z).1 (c18 z).2 M : ℝ) /
          ((p : ℝ)*n*Ys) - 1| ≤ a:=fun hH=>hbad ⟨hXpos,hYpos,hW,hH,hzone⟩
      refine Or.inr ⟨⟨hM,hreg⟩,hsmall.2.le,?_⟩
      push_neg at hH
      rw [hcR]
      exact (f20 hpn' hH).le
    · push_neg at hW
      refine Or.inl ⟨⟨hM,hreg⟩,hsmall.1.le,?_⟩
      rw [hcR]
      exact (f20 hpn hW).le
  · push_neg at htail
    refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨⟨M,hcard⟩,hM,?_⟩⟩))
    simp only [Nat.sub_self,Nat.cast_zero,add_zero]
    show (1+θ)*(n : ℝ) < _ ∨ _ < (1-θ)*(n : ℝ)
    rcases lt_abs.mp htail with h | h
    · left
      have : 1+θ < (p : ℝ)*Xs*Ys / n:=by linarith
      rwa [lt_div_iff₀ hnR] at this
    · right
      have : (p : ℝ)*Xs*Ys / n < 1 - θ:=by linarith
      rwa [div_lt_iff₀ hnR] at this
lemma d46 (p : unitInterval) {n m : ℕ} (hmn : m ≤ n) :
    ∀ xy ∈ f5 p n m,(p : ℝ)*xy.1*xy.2 ≤ 2*n:=by
  rintro ⟨x,y⟩ ⟨hx,hy,hz⟩
  have hu : (0 : ℝ) ≤ ((n-m : ℕ) : ℝ):=Nat.cast_nonneg _
  have hmle : (m : ℝ) ≤ n:=by exact_mod_cast hmn
  have hp0:=p.2.1
  show (p : ℝ)*x*y ≤ 2*n
  nlinarith [mul_nonneg (mul_nonneg hp0 hx) hu,mul_nonneg (mul_nonneg hp0 hu) hy,
    mul_nonneg (mul_nonneg hp0 hu) hu]
lemma b61 (n : ℕ) (hn : 4 ≤ n) (p : unitInterval) (hp : 0 < (p : ℝ))
    {a K θ : ℝ} (ha : 0 < a) (hK8 : 8 ≤ a*K) (hθ : θ ≤ 1/2) (hθa : θ ≤ a) :
    e45 n p {z : d51 n | ∃ M : PartialMatching n,
      IsPartialStable (c18 z).1 (c18 z).2 M ∧
      M.pairs.card=n ∧
      ¬ (0 < ∑ e ∈ M.pairs,(z e).2.1 ∧ 0 < ∑ e ∈ M.pairs,(z e).2.2 ∧
        |(totalWifeRank (c18 z).1 (c18 z).2 M : ℝ) /
          ((p : ℝ)*n*∑ e ∈ M.pairs,(z e).2.1) - 1| ≤ a ∧
        |(totalHusbandRank (c18 z).1 (c18 z).2 M : ℝ) /
          ((p : ℝ)*n*∑ e ∈ M.pairs,(z e).2.2) - 1| ≤ a ∧
        |(p : ℝ)*(∑ e ∈ M.pairs,(z e).2.1)*(∑ e ∈ M.pairs,(z e).2.2) / n - 1| ≤ a)} ≤
      (e45 n p {z : d51 n | ∃ M : PartialMatching n,
          IsPartialStable (c18 z).1 (c18 z).2 M ∧
          M.pairs.card=n ∧
          ((p : ℝ)*∑ e ∈ M.pairs,(z e).2.1 ≤ K ∨ (p : ℝ)*∑ e ∈ M.pairs,(z e).2.2 ≤ K)} +
        e45 n p (c6 n p θ)) +
      ENNReal.ofReal (4*b86*(n : ℝ)^2*Real.exp (-((a^2*K/(16+8*a))*n))):=by
  classical
  have hK : 0 < K:=by by_contra h; push_neg at h; nlinarith
  have : Finite (PartialMatching n):=(e66 n p 0).2.1
  letI : Fintype (PartialMatching n):=Fintype.ofFinite _
  have hnR : (0 : ℝ) < n:=by exact_mod_cast (show 0 < n by omega)
  set Ev : {M : PartialMatching n // M.pairs.card=n} → Set (d51 n):=fun M =>
    ((e13 M.val (f5 p n n) ∩
          {z | K ≤ (p : ℝ)*∑ e ∈ M.val.pairs,(z e).2.1 ∧
            a*((p : ℝ)*n*∑ e ∈ M.val.pairs,(z e).2.1) ≤
            |(totalWifeRank (c18 z).1 (c18 z).2 M.val : ℝ) -
              (p : ℝ)*M.val.pairs.card*∑ e ∈ M.val.pairs,(z e).2.1|}) ∪
         (e13 M.val (f5 p n n) ∩
          {z | K ≤ (p : ℝ)*∑ e ∈ M.val.pairs,(z e).2.2 ∧
            a*((p : ℝ)*n*∑ e ∈ M.val.pairs,(z e).2.2) ≤
            |(totalHusbandRank (c18 z).1 (c18 z).2 M.val : ℝ) -
              (p : ℝ)*M.val.pairs.card*∑ e ∈ M.val.pairs,(z e).2.2|})) with hEv
  refine (measure_mono_ae (t:=({z : d51 n | ∃ M : PartialMatching n,
          IsPartialStable (c18 z).1 (c18 z).2 M ∧
          M.pairs.card=n ∧
          ((p : ℝ)*∑ e ∈ M.pairs,(z e).2.1 ≤ K ∨ (p : ℝ)*∑ e ∈ M.pairs,(z e).2.2 ≤ K)} ∪
        c6 n p θ) ∪ ⋃ M : {M : PartialMatching n // M.pairs.card=n},Ev M) ?_).trans
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) ?_))
  · filter_upwards [b65 n p] with z hZ hzs
    exact a52 (by omega) p ha hθ hθa hK z ⟨hZ.1.2,hZ.2.2⟩ hzs
  · refine (measure_iUnion_fintype_le _ _).trans ?_
    obtain ⟨d,rfl⟩ : ∃ d,n=d+1:=⟨n-1,by omega⟩
    have hmeas:=b50 p (d+1) (d+1)
    refine (e90 p hp (d+1) d le_rfl (Set.Iic ((1+1/2)*((d+1 : ℕ) : ℝ))) measurableSet_Iic
      (f5 p (d+1) (d+1)) hmeas (fun xy hxy=>hxy.2.2) Ev
      (ENNReal.ofReal (2*(2*Real.exp (-((a^2*K/(16+8*a))*((d+1 : ℕ) : ℝ)))))) ?_).trans ?_
    · intro M
      have hmle : M.val.pairs.card ≤ d+1:=d34 M.val
      have h1:=a50 p M.val _ hmeas
        (d46 p le_rfl) (a:=a) (K:=K)
      have h2:=a23 p M.val _ hmeas
        (d46 p le_rfl) (a:=a) (K:=K)
      refine (measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_)
      have hW:=e48 M.val.pairs.card (d+1 - M.val.pairs.card) (d+1) hmle (by omega) p
        (f5 p (d+1) (d+1)) hmeas ha hK8
      have hH:=d68 M.val.pairs.card (d+1 - M.val.pairs.card) (d+1) hmle (by omega) p
        (f5 p (d+1) (d+1)) hmeas ha hK8
      refine (add_le_add hW hH).trans_eq ?_
      rw [← add_mul,e94 _ (Real.exp_nonneg _)]
    · have hlg:=b85 (m:=d+1) (n:=d+1) (by omega) (by omega) (p:=(p : ℝ)) ⟨hp,p.2.2⟩
      refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl
        ((lintegral_mono_set Set.inter_subset_right).trans hlg))).trans ?_
      simp only [Nat.sub_self,Nat.choose_zero_right,Nat.cast_one,one_pow,one_mul]
      have hA : 0 ≤ b86:=by unfold b86; positivity
      have hL : 0 ≤ Real.log ((d+1 : ℕ) : ℝ):=Real.log_nonneg (by exact_mod_cast (show 1 ≤ d+1 by omega))
      have hlog : Real.log ((d+1 : ℕ) : ℝ) ≤ ((d+1 : ℕ) : ℝ) :=
        (Real.log_le_sub_one_of_pos hnR).trans (by linarith)
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have he:=Real.exp_nonneg (-((a^2*K/(16+8*a))*((d+1 : ℕ) : ℝ)))
      calc 2*(2*Real.exp (-((a^2*K/(16+8*a))*((d+1 : ℕ) : ℝ)))) *
          (((d+1 : ℕ) : ℝ)*(b86*Real.log ((d+1 : ℕ) : ℝ))) ≤
          2*(2*Real.exp (-((a^2*K/(16+8*a))*((d+1 : ℕ) : ℝ)))) *
          (((d+1 : ℕ) : ℝ)*(b86*((d+1 : ℕ) : ℝ))):=by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hA) (by positivity)
        _=_:=by ring
lemma c28 {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) (p : ∀ i,unitInterval)
    (hc : Tendsto (fun i=>(p i : ℝ)*(ns i : ℝ)) atTop atTop) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun i=>e45 (ns i) (p i) {z : d51 (ns i) |
      ∃ M : PartialMatching (ns i),
      IsPartialStable (c18 z).1 (c18 z).2 M ∧
      M.pairs.card=ns i ∧
      ¬ (0 < ∑ e ∈ M.pairs,(z e).2.1 ∧ 0 < ∑ e ∈ M.pairs,(z e).2.2 ∧
        |(totalWifeRank (c18 z).1 (c18 z).2 M : ℝ) /
          ((p i : ℝ)*(ns i : ℝ)*∑ e ∈ M.pairs,(z e).2.1) - 1| ≤ a ∧
        |(totalHusbandRank (c18 z).1 (c18 z).2 M : ℝ) /
          ((p i : ℝ)*(ns i : ℝ)*∑ e ∈ M.pairs,(z e).2.2) - 1| ≤ a ∧
        |(p i : ℝ)*(∑ e ∈ M.pairs,(z e).2.1)*(∑ e ∈ M.pairs,(z e).2.2) / (ns i : ℝ) - 1| ≤ a)})
      atTop (𝓝 0):=by
  set K:=8/a with hKdef
  have hK : 0 < K:=by positivity
  have hK8 : 8 ≤ a*K:=by
    have : a*K=8:=by rw [hKdef]; field_simp
    exact this.ge
  set θ:=min a (1/2) with hθdef
  have hθ0 : 0 < θ:=lt_min ha (by norm_num)
  have hθ1 : θ < 1:=(min_le_right _ _).trans_lt (by norm_num)
  have hE0 : 0 < a^2*K/(16+8*a):=by positivity
  have h₀:=d4 hns p hc hK
  have h₁:=b68 hns p hc hθ0 hθ1
  have hA : 0 ≤ b86:=by unfold b86; positivity
  have hlim:=((a35 (a^2*K/(16+8*a)) hE0 2).comp hns).const_mul
    (4*b86)
  have hG : Tendsto (fun i=>ENNReal.ofReal (4*b86*(ns i : ℝ)^2*
      Real.exp (-((a^2*K/(16+8*a))*(ns i : ℝ))))) atTop (𝓝 0):=by
    have:=ENNReal.tendsto_ofReal hlim
    simp only [Function.comp_apply,mul_zero,ENNReal.ofReal_zero] at this
    refine this.congr fun i=>?_
    congr 1
    rw [neg_mul]; ring
  have hsum:=(h₀.add h₁).add hG
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _=>bot_le) ?_
  filter_upwards [hns.eventually_ge_atTop 4,hc.eventually_ge_atTop 1] with i hni hci
  have hp : 0 < (p i : ℝ):=pos_of_mul_pos_left (by linarith [hci]) (Nat.cast_nonneg _)
  exact b61 (ns i) hni (p i) hp ha hK8 (min_le_right _ _) (min_le_left _ _)
lemma e87 {g Δ : ℝ} {N : ℕ} (hΔ : 0 < Δ) (hg : 0 < g) (hgN : g ≤ N*Δ) :
    ∃ k ∈ Finset.range N,(k : ℝ)*Δ < g ∧ g ≤ ((k : ℝ)+1)*Δ:=by
  have hq : 0 < g/Δ:=div_pos hg hΔ
  have hqN : g/Δ ≤ N:=by rw [div_le_iff₀ hΔ]; linarith
  have hc : 0 < ⌈g/Δ⌉₊:=Nat.ceil_pos.mpr hq
  refine ⟨⌈g/Δ⌉₊ - 1,Finset.mem_range.mpr (by have:=Nat.ceil_le.mpr hqN; omega),?_,?_⟩
  · have h1:=Nat.ceil_lt_add_one hq.le
    have h2 : ((⌈g/Δ⌉₊ - 1 : ℕ) : ℝ)=(⌈g/Δ⌉₊ : ℝ) - 1:=by
      rw [Nat.cast_sub (by omega)]; simp
    rw [h2]
    have : (⌈g/Δ⌉₊ : ℝ) - 1 < g/Δ:=by linarith
    rw [lt_div_iff₀ hΔ] at this
    exact this
  · have h2 : ((⌈g/Δ⌉₊ - 1 : ℕ) : ℝ)+1=(⌈g/Δ⌉₊ : ℝ):=by
      rw [Nat.cast_sub (by omega)]; simp
    rw [h2]
    have:=Nat.le_ceil (g/Δ)
    rw [div_le_iff₀ hΔ] at this
    exact this
lemma d86 {κ : Type*} (x : unitInterval) (y : κ → unitInterval)
    (j : κ) (N : ℕ) (hN : 0 < N) (hx : (x : ℝ) < 1) (row : κ → Bool × ℝ × ℝ)
    (hrow : d59 x y row j) (hle : (row j).2.1 ≤ 1) :
    ∃ k ∈ Finset.range N,row j ∈ e24 x (y j)
        (Set.Ioc ((k : ℝ)*((1-(x : ℝ))/N)) (((k : ℝ)+1)*((1-(x : ℝ))/N))) ∧
      ∀ l,l ≠ j → row l ∉ e24 x (y l) (Set.Ioc 0 ((k : ℝ)*((1-(x : ℝ))/N))):=by
  have hNR : (0 : ℝ) < N:=by exact_mod_cast hN
  have hΔ : 0 < (1-(x : ℝ))/N:=div_pos (by linarith) hNR
  obtain ⟨⟨h1,⟨h2,_⟩,h4⟩,hmin⟩:=hrow
  have hg : 0 < (row j).2.1 - x:=by linarith
  have hgN : (row j).2.1 - x ≤ N*((1-(x : ℝ))/N):=by
    rw [mul_div_cancel₀ _ hNR.ne']; linarith
  obtain ⟨k,hk,hk1,hk2⟩:=e87 hΔ hg hgN
  refine ⟨k,hk,⟨h1,⟨h2,⟨hk1,hk2⟩⟩,h4⟩,fun l hl hmem=>?_⟩
  obtain ⟨hm1,⟨hm2,hm3⟩,hm4⟩:=hmem
  have:=hmin l ⟨hm1,⟨hm2,Set.mem_univ _⟩,hm4⟩
  have h5 : (row l).2.1 - x ≤ k*((1-(x : ℝ))/N):=hm3.2
  linarith
lemma d0 {s : ℝ} (hs : 0 ≤ s) :
    1 - ENNReal.ofReal s ≤ ENNReal.ofReal (Real.exp (-s)):=by
  by_cases h : s ≤ 1
  · rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ hs]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-s)])
  · push_neg at h
    rw [tsub_eq_zero_of_le (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h.le)]
    exact zero_le'
lemma d90 {κ : Type*} [Fintype κ] [DecidableEq κ] (p : unitInterval)
    (x : unitInterval) (y : κ → unitInterval) (hpos : ∀ l,0 < 1-(p : ℝ)*(x : ℝ)*(y l : ℝ))
    (j : κ) (N k : ℕ) (hN : 0 < N) (hx : (x : ℝ) < 1) (hk : k < N) :
    (Measure.pi (fun l : κ=>c10 p x (y l)))
      (Set.univ.pi fun l=>if l=j then
        e24 x (y j) (Set.Ioc ((k : ℝ)*((1-(x : ℝ))/N)) (((k : ℝ)+1)*((1-(x : ℝ))/N)))
        else (e24 x (y l) (Set.Ioc 0 ((k : ℝ)*((1-(x : ℝ))/N))))ᶜ) ≤
      ENNReal.ofReal ((p : ℝ)*(y j : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y j : ℝ))*((1-(x : ℝ))/N) *
        Real.exp (-(k*((1-(x : ℝ))/N))*∑ l ∈ Finset.univ.erase j,
          (p : ℝ)*(y l : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y l : ℝ)))):=by
  classical
  have:=b76
  have hNR : (0 : ℝ) < N:=by exact_mod_cast hN
  have hΔ : 0 < (1-(x : ℝ))/N:=div_pos (by linarith) hNR
  have hkN : ((k : ℝ)+1) ≤ N:=by exact_mod_cast hk
  have hkΔ : (k : ℝ)*((1-(x : ℝ))/N) ≤ 1-(x : ℝ):=by
    rw [← mul_div_assoc,div_le_iff₀ hNR]; nlinarith
  have hk1Δ : ((k : ℝ)+1)*((1-(x : ℝ))/N) ≤ 1-(x : ℝ):=by
    rw [← mul_div_assoc,div_le_iff₀ hNR]; nlinarith
  have hk0 : 0 ≤ (k : ℝ)*((1-(x : ℝ))/N):=by positivity
  have hprob (l : κ):=a5 p x (y l) (hpos l)
  rw [Measure.pi_pi,← Finset.mul_prod_erase _ _ (Finset.mem_univ j),if_pos rfl]
  have hj : c10 p x (y j)
      (e24 x (y j) (Set.Ioc ((k : ℝ)*((1-(x : ℝ))/N)) (((k : ℝ)+1)*((1-(x : ℝ))/N)))) =
      ENNReal.ofReal ((p : ℝ)*(y j : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y j : ℝ))) *
        ENNReal.ofReal ((1-(x : ℝ))/N):=by
    rw [c10,b20 p x (y j) (hpos j) measurableSet_Ioc
      (Set.Ioc_subset_Ioc hk0 hk1Δ),Real.volume_Ioc]
    congr 2
    ring
  have hl (l : κ) (hl : l ∈ Finset.univ.erase j) :
      c10 p x (y l) ((e24 x (y l) (Set.Ioc 0 ((k : ℝ)*((1-(x : ℝ))/N))))ᶜ) ≤
        ENNReal.ofReal (Real.exp (-((p : ℝ)*(y l : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y l : ℝ)) *
          ((k : ℝ)*((1-(x : ℝ))/N))))):=by
    rw [measure_compl (a60 x (y l) measurableSet_Ioc) (measure_ne_top _ _),
      measure_univ,c48 p x (y l) (hpos l) hk0 hkΔ]
    exact d0 (by
      have:=hpos l
      have : 0 ≤ (p : ℝ)*(y l : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y l : ℝ)) :=
        div_nonneg (mul_nonneg p.2.1 (y l).2.1) (hpos l).le
      positivity)
  rw [hj]
  have ha0 : 0 ≤ (p : ℝ)*(y j : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y j : ℝ)) :=
    div_nonneg (mul_nonneg p.2.1 (y j).2.1) (hpos j).le
  calc
    _ ≤ (ENNReal.ofReal ((p : ℝ)*(y j : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y j : ℝ))) *
          ENNReal.ofReal ((1-(x : ℝ))/N)) *
        ∏ l ∈ Finset.univ.erase j,ENNReal.ofReal (Real.exp (-((p : ℝ)*(y l : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y l : ℝ)) *
          ((k : ℝ)*((1-(x : ℝ))/N))))) :=
      mul_le_mul' le_rfl (Finset.prod_le_prod' fun l hl'=>by
        rw [if_neg (Finset.ne_of_mem_erase hl')]; exact hl l hl')
    _=_:=by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _=>Real.exp_nonneg _),← Real.exp_sum,
        ← ENNReal.ofReal_mul ha0,← ENNReal.ofReal_mul (mul_nonneg ha0 hΔ.le)]
      have key : ∑ l ∈ Finset.univ.erase j,-((p : ℝ)*(y l : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y l : ℝ)) *
          ((k : ℝ)*((1-(x : ℝ))/N)))=-((k : ℝ)*((1-(x : ℝ))/N))*∑ l ∈ Finset.univ.erase j,
          (p : ℝ)*(y l : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y l : ℝ)):=by
        rw [Finset.sum_neg_distrib,← Finset.sum_mul]; ring
      rw [key]
lemma e63 {A Δ : ℝ} (hA : 0 < A) (hΔ : 0 < Δ) (N : ℕ) :
    Δ*∑ k ∈ Finset.range N,Real.exp (-((k : ℝ)*Δ)*A) ≤ 1/A+Δ:=by
  set s:=A*Δ with hs
  have hs0 : 0 < s:=mul_pos hA hΔ
  set r:=Real.exp (-s) with hr
  have hr0 : 0 < r:=Real.exp_pos _
  have hr1 : r < 1:=by rw [hr,Real.exp_lt_one_iff]; linarith
  have hterm (k : ℕ) : Real.exp (-((k : ℝ)*Δ)*A)=r^k:=by
    rw [hr,← Real.exp_nat_mul]; congr 1; rw [hs]; ring
  simp_rw [hterm]
  have hgeo : ∑ k ∈ Finset.range N,r^k ≤ 1/(1-r):=by
    have:=geom_sum_Ico_le_of_lt_one (m:=0) (n:=N) hr0.le hr1
    rwa [← Finset.range_eq_Ico,pow_zero] at this
  have hr' : r ≤ 1/(1+s):=by
    rw [le_div_iff₀ (by linarith),hr]
    have:=Real.add_one_le_exp s
    calc Real.exp (-s)*(1+s) ≤ Real.exp (-s)*Real.exp s :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
      _=1:=by rw [← Real.exp_add]; simp
  have h1r : s/(1+s) ≤ 1 - r:=by
    have : r ≤ 1/(1+s):=hr'
    have e : 1 - 1/(1+s)=s/(1+s):=by field_simp; ring
    linarith
  calc Δ*∑ k ∈ Finset.range N,r^k ≤ Δ*(1/(1-r)) :=
        mul_le_mul_of_nonneg_left hgeo hΔ.le
    _ ≤ Δ*((1+s)/s):=by
        apply mul_le_mul_of_nonneg_left _ hΔ.le
        rw [div_le_div_iff₀ (by linarith) hs0]
        have:=mul_le_mul_of_nonneg_left h1r (by linarith : (0:ℝ) ≤ 1+s)
        have e : (1+s)*(s/(1+s))=s:=by field_simp
        nlinarith
    _=1/A+Δ:=by rw [hs]; field_simp
lemma b29 (p : unitInterval) (x y : unitInterval)
    (hpos : 0 < 1-(p : ℝ)*(x : ℝ)*(y : ℝ)) :
    c10 p x y {r | 1 < r.2.1}=0:=by
  have:=b76
  have : IsProbabilityMeasure (f24 p):=by unfold f24; infer_instance
  have hNB : MeasurableSet (d83 (some x) (some y)):=a49 _ _
  have hT : MeasurableSet {r : Bool × ℝ × ℝ | 1 < r.2.1} :=
    measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)
  have h0 : f24 p {r : Bool × ℝ × ℝ | 1 < r.2.1}=0:=by
    have : {r : Bool × ℝ × ℝ | 1 < r.2.1}=Set.univ ×ˢ (Set.Ioi (1 : ℝ) ×ˢ Set.univ):=by
      ext r; simp
    rw [this,f24,Measure.prod_prod,Measure.prod_prod]
    have : f6 (Set.Ioi 1)=0:=by
      rw [f6,Measure.restrict_apply measurableSet_Ioi]
      have : Set.Ioi (1 : ℝ) ∩ Set.Icc 0 1=∅:=by
        ext t; simp only [Set.mem_inter_iff,Set.mem_Ioi,Set.mem_Icc,Set.mem_empty_iff_false,
          iff_false,not_and,not_le]; intro h1 h2; linarith
      rw [this]; simp
    rw [this]; simp
  rw [c10,ProbabilityTheory.cond_apply hNB]
  rw [measure_mono_null Set.inter_subset_right h0]; simp
lemma e16 {κ : Type*} [Fintype κ] [DecidableEq κ] (p : unitInterval)
    (x : unitInterval) (y : κ → unitInterval) (hpos : ∀ l,0 < 1-(p : ℝ)*(x : ℝ)*(y l : ℝ))
    (hx : (x : ℝ) < 1) (j : κ)
    (hA : 0 < ∑ l ∈ Finset.univ.erase j,(p : ℝ)*(y l : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y l : ℝ))) :
    (Measure.pi (fun l : κ=>c10 p x (y l)))
      {row | d59 x y row j} ≤
      ENNReal.ofReal ((p : ℝ)*(y j : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y j : ℝ)) /
        ∑ l ∈ Finset.univ.erase j,(p : ℝ)*(y l : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y l : ℝ))):=by
  classical
  have:=b76
  have hprob (l : κ):=a5 p x (y l) (hpos l)
  set μ:=Measure.pi (fun l : κ=>c10 p x (y l)) with hμ
  set a:=(p : ℝ)*(y j : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y j : ℝ)) with ha
  set A:=∑ l ∈ Finset.univ.erase j,(p : ℝ)*(y l : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y l : ℝ)) with hAdef
  have ha0 : 0 ≤ a:=div_nonneg (mul_nonneg p.2.1 (y j).2.1) (hpos j).le
  have hT : MeasurableSet {r : Bool × ℝ × ℝ | 1 < r.2.1} :=
    measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)
  have hbad : μ {row | 1 < (row j).2.1}=0:=by
    have : {row : κ → Bool × ℝ × ℝ | 1 < (row j).2.1}=Function.eval j ⁻¹' {r | 1 < r.2.1}:=rfl
    rw [this,(measurePreserving_eval (fun l : κ=>c10 p x (y l)) j).measure_preimage
      hT.nullMeasurableSet]
    exact b29 p x (y j) (hpos j)
  have hN : ∀ N : ℕ,0 < N → μ {row | d59 x y row j} ≤
      ENNReal.ofReal (a*(1/A+(1-(x : ℝ))/N)):=by
    intro N hN
    have hNR : (0 : ℝ) < N:=by exact_mod_cast hN
    have hΔ : 0 < (1-(x : ℝ))/N:=div_pos (by linarith) hNR
    set S : ℕ → Set (κ → Bool × ℝ × ℝ):=fun k=>Set.univ.pi fun l=>if l=j then
        e24 x (y j) (Set.Ioc ((k : ℝ)*((1-(x : ℝ))/N)) (((k : ℝ)+1)*((1-(x : ℝ))/N)))
        else (e24 x (y l) (Set.Ioc 0 ((k : ℝ)*((1-(x : ℝ))/N))))ᶜ with hS
    have hsub : {row | d59 x y row j} ⊆
        (⋃ k ∈ Finset.range N,S k) ∪ {row | 1 < (row j).2.1}:=by
      intro row hrow
      by_cases hle : (row j).2.1 ≤ 1
      · obtain ⟨k,hk,h1,h2⟩:=d86 x y j N hN hx row hrow hle
        refine Or.inl (Set.mem_iUnion₂.mpr ⟨k,hk,?_⟩)
        intro l _
        by_cases hl : l=j
        · subst hl; simpa using h1
        · simpa [hl] using h2 l hl
      · exact Or.inr (not_le.mp hle)
    calc
      _ ≤ μ ((⋃ k ∈ Finset.range N,S k) ∪ {row | 1 < (row j).2.1}):=measure_mono hsub
      _ ≤ μ (⋃ k ∈ Finset.range N,S k)+μ {row | 1 < (row j).2.1}:=measure_union_le _ _
      _=μ (⋃ k ∈ Finset.range N,S k):=by rw [hbad,add_zero]
      _ ≤ ∑ k ∈ Finset.range N,μ (S k):=measure_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ Finset.range N,ENNReal.ofReal (a*((1-(x : ℝ))/N) *
          Real.exp (-((k : ℝ)*((1-(x : ℝ))/N))*A)) :=
        Finset.sum_le_sum fun k hk=>d90 p x y hpos j N k hN hx (Finset.mem_range.mp hk)
      _=ENNReal.ofReal (∑ k ∈ Finset.range N,a*((1-(x : ℝ))/N) *
          Real.exp (-((k : ℝ)*((1-(x : ℝ))/N))*A)):=by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro k _
        have:=Real.exp_nonneg (-((k : ℝ)*((1-(x : ℝ))/N))*A)
        positivity
      _ ≤ _:=by
        apply ENNReal.ofReal_le_ofReal
        have:=e63 hA hΔ N
        rw [← Finset.mul_sum] at *
        calc a*((1-(x : ℝ))/N)*∑ k ∈ Finset.range N,Real.exp (-((k : ℝ)*((1-(x : ℝ))/N))*A) ≤
            a*(1/A+(1-(x : ℝ))/N):=by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith [this]) ha0
          _=_:=rfl
  have hlim : Tendsto (fun N : ℕ=>a*(1/A+(1-(x : ℝ))/((N+1 : ℕ) : ℝ))) atTop (𝓝 (a*(1/A+0))):=by
    refine Tendsto.const_mul _ (tendsto_const_nhds.add ?_)
    exact tendsto_const_div_atTop_nhds_zero_nat (1-(x : ℝ)) |>.comp (tendsto_add_atTop_nat 1)
  have e : a*(1/A+0)=a/A:=by ring
  rw [e] at hlim
  have h:=(ENNReal.tendsto_ofReal hlim)
  refine ge_of_tendsto' h fun N=>hN (N+1) (Nat.succ_pos _) |>.trans_eq ?_
  rfl
lemma b12 {κ : Type*} [Fintype κ] [DecidableEq κ] (p : unitInterval)
    (hp : 0 < (p : ℝ)) (x : unitInterval) (y : κ → unitInterval)
    (hpos : ∀ l,0 < 1-(p : ℝ)*(x : ℝ)*(y l : ℝ)) {k₀ : ℝ} (hk₀ : (x : ℝ) ≤ k₀) (hk₀1 : k₀ < 1)
    (j : κ) {T : ℝ} (hT : 1 < T) (hY : T ≤ ∑ l,(y l : ℝ)) :
    (Measure.pi (fun l : κ=>c10 p x (y l)))
      {row | d59 x y row j} ≤
      ENNReal.ofReal ((y j : ℝ) / ((1-k₀)*(T-1))):=by
  classical
  have hx1 : (x : ℝ) < 1:=lt_of_le_of_lt hk₀ hk₀1
  have hyj : (y j : ℝ) ≤ 1:=(y j).2.2
  have hsum : T - 1 ≤ ∑ l ∈ Finset.univ.erase j,(y l : ℝ):=by
    have:=Finset.sum_erase_add Finset.univ (fun l=>(y l : ℝ)) (Finset.mem_univ j)
    linarith
  have hAge : (p : ℝ)*(T-1) ≤ ∑ l ∈ Finset.univ.erase j,
      (p : ℝ)*(y l : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y l : ℝ)):=by
    calc (p : ℝ)*(T-1) ≤ (p : ℝ)*∑ l ∈ Finset.univ.erase j,(y l : ℝ) :=
          mul_le_mul_of_nonneg_left hsum hp.le
      _=∑ l ∈ Finset.univ.erase j,(p : ℝ)*(y l : ℝ):=by rw [Finset.mul_sum]
      _ ≤ _:=Finset.sum_le_sum fun l _=>by
          have hd:=hpos l
          have hd1 : 1-(p : ℝ)*(x : ℝ)*(y l : ℝ) ≤ 1:=by
            nlinarith [mul_nonneg (mul_nonneg p.2.1 x.2.1) (y l).2.1]
          rw [le_div_iff₀ hd]
          nlinarith [mul_nonneg p.2.1 (y l).2.1]
  have hApos : 0 < ∑ l ∈ Finset.univ.erase j,(p : ℝ)*(y l : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y l : ℝ)) :=
    lt_of_lt_of_le (mul_pos hp (by linarith)) hAge
  refine (e16 p x y hpos hx1 j hApos).trans (ENNReal.ofReal_le_ofReal ?_)
  have haj : (p : ℝ)*(y j : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y j : ℝ)) ≤ (p : ℝ)*(y j : ℝ)/(1-k₀):=by
    apply div_le_div_of_nonneg_left (mul_nonneg p.2.1 (y j).2.1) (by linarith)
    have : (p : ℝ)*(x : ℝ)*(y j : ℝ) ≤ (x : ℝ):=by
      nlinarith [mul_le_mul p.2.2 (y j).2.2 (y j).2.1 zero_le_one,x.2.1,p.2.1,(y j).2.1,
        mul_nonneg x.2.1 (y j).2.1,mul_nonneg p.2.1 x.2.1]
    linarith
  have h1k : 0 < 1-k₀:=by linarith
  have hT1 : 0 < T-1:=by linarith
  calc _ ≤ ((p : ℝ)*(y j : ℝ)/(1-k₀)) / ((p : ℝ)*(T-1)) :=
        div_le_div₀ (div_nonneg (mul_nonneg p.2.1 (y j).2.1) h1k.le) haj
          (mul_pos hp hT1) hAge
    _=_:=by field_simp
lemma d11 {n : ℕ} (x : Fin n → unitInterval) {c : ℝ} (hc : 0 < c)
    (hX : ∑ i,(x i : ℝ) ≤ 3*n/Real.sqrt c) :
    (((Finset.univ.filter fun i=>c^(-(1/4 : ℝ)) < (x i : ℝ)).card : ℕ) : ℝ) ≤
      3*n*c^(-(1/4 : ℝ)):=by
  set B:=Finset.univ.filter fun i=>c^(-(1/4 : ℝ)) < (x i : ℝ) with hB
  have hk : 0 < c^(-(1/4 : ℝ)):=Real.rpow_pos_of_pos hc _
  have h1 : (B.card : ℝ)*c^(-(1/4 : ℝ)) ≤ ∑ i,(x i : ℝ):=by
    calc (B.card : ℝ)*c^(-(1/4 : ℝ))=∑ _i ∈ B,c^(-(1/4 : ℝ)):=by simp [mul_comm]
      _ ≤ ∑ i ∈ B,(x i : ℝ):=Finset.sum_le_sum fun i hi=>(Finset.mem_filter.mp hi).2.le
      _ ≤ ∑ i,(x i : ℝ):=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _=>(x i).2.1)
  have hs : Real.sqrt c=c^(1/2 : ℝ):=Real.sqrt_eq_rpow c
  have hk2 : (c^(-(1/4 : ℝ)))^2=(Real.sqrt c)⁻¹:=by
    rw [← Real.rpow_natCast,← Real.rpow_mul hc.le,hs,← Real.rpow_neg hc.le]; norm_num
  have h3 : (B.card : ℝ)*c^(-(1/4 : ℝ)) ≤ 3*n*c^(-(1/4 : ℝ))*c^(-(1/4 : ℝ)):=by
    calc _ ≤ 3*n/Real.sqrt c:=h1.trans hX
      _=3*n*(c^(-(1/4 : ℝ)))^2:=by rw [hk2,div_eq_mul_inv]
      _=_:=by ring
  exact le_of_mul_le_mul_right h3 hk
lemma d60 {n : ℕ} {Ω : Fin n → Type*} [∀ i,MeasurableSpace (Ω i)] (μ : ∀ i,Measure (Ω i))
    [∀ i,IsProbabilityMeasure (μ i)] (D : ∀ i,Ω i → ℝ) (hD : ∀ i,Measurable (D i))
    {l : ℝ} (hl : 0 ≤ l) (hint : ∀ i,Integrable (fun ω=>Real.exp (l*D i ω)) (μ i))
    (hmgf : ∀ i,∫ ω,Real.exp (l*D i ω) ∂μ i ≤ 2) (S : Finset (Fin n)) (t : ℝ) :
    (Measure.pi μ).real {ω | t ≤ ∑ i ∈ S,D i (ω i)} ≤ Real.exp (-l*t)*2^S.card:=by
  classical
  let P:=Measure.pi μ
  have hY (i : Fin n) : Measurable (fun ω : (i : Fin n) → Ω i=>D i (ω i)):=(hD i).comp (measurable_pi_apply i)
  have hind : ProbabilityTheory.iIndepFun (fun i (ω : (i : Fin n) → Ω i)=>D i (ω i)) P :=
    ProbabilityTheory.iIndepFun_pi (fun i=>(hD i).aemeasurable)
  have hintP (i : Fin n) : Integrable (fun ω : (i : Fin n) → Ω i=>Real.exp (l*D i (ω i))) P:=by
    have:=(measurePreserving_eval μ i).integrable_comp_of_integrable (hint i)
    exact this
  have hsum : (∑ i ∈ S,fun ω : (i : Fin n) → Ω i=>D i (ω i))=fun ω=>∑ i ∈ S,D i (ω i):=by
    ext ω; simp
  have hI:=hind.integrable_exp_mul_sum (t:=l) hY (s:=S) (fun i _=>hintP i)
  have hch:=ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ:=P)
    (X:=∑ i ∈ S,fun ω : (i : Fin n) → Ω i=>D i (ω i)) t hl hI
  rw [hsum] at hch
  refine hch.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _))
  have:=hind.mgf_sum (t:=l) hY S
  rw [hsum] at this
  rw [this]
  calc ∏ i ∈ S,ProbabilityTheory.mgf (fun ω : (i : Fin n) → Ω i=>D i (ω i)) P l ≤ ∏ _i ∈ S,(2 : ℝ):=by
        apply Finset.prod_le_prod
        · intro i _
          exact integral_nonneg fun _=>(Real.exp_pos _).le
        · intro i _
          unfold ProbabilityTheory.mgf
          have h:=integral_map (μ:=P) (measurable_pi_apply i).aemeasurable
            (f:=fun x=>Real.exp (l*D i x))
            ((hint i).1.mono_measure (by rw [(measurePreserving_eval μ i).map_eq]))
          rw [(measurePreserving_eval μ i).map_eq] at h
          rw [← h]
          exact hmgf i
    _=2^S.card:=by simp
lemma c51 (d : ℝ) (hd : 0 < d) :
    ∃ ρ > 0,ρ ≤ d/96 ∧ ∀ n u : ℕ,0 < n → u ≤ n → (u : ℝ)/n ≤ ρ →
      (n.choose u : ℝ)^2 ≤ Real.exp ((d/24)*n):=by
  obtain ⟨ρ,hρ,h⟩:=a75 (d/24) (by positivity)
  exact ⟨min ρ (d/96),lt_min hρ (by positivity),min_le_right _ _,fun n u hn hu hr =>
    h n u hn hu (hr.trans (min_le_left _ _))⟩
lemma d87 {n : ℕ} (hn : 0 < n) {Ω : Fin n → Type*} [∀ i,MeasurableSpace (Ω i)]
    (μ : ∀ i,Measure (Ω i)) [∀ i,IsProbabilityMeasure (μ i)] (D : ∀ i,Ω i → ℝ)
    (hD : ∀ i,Measurable (D i)) {d ρ l t : ℝ} (hd : 0 < d) (hρ : 0 < ρ) (hρd : ρ ≤ d/96)
    (hch : ∀ n u : ℕ,0 < n → u ≤ n → (u : ℝ)/n ≤ ρ → (n.choose u : ℝ)^2 ≤ Real.exp ((d/24)*n))
    (hl : 0 ≤ l) (hint : ∀ i,Integrable (fun ω=>Real.exp (l*D i ω)) (μ i))
    (hmgf : ∀ i,∫ ω,Real.exp (l*D i ω) ∂μ i ≤ 2) (hlt : d*n/24 ≤ l*t) :
    (Measure.pi μ).real {ω | ∃ S : Finset (Fin n),(S.card : ℝ) ≤ ρ*n ∧
      t ≤ ∑ i ∈ S,D i (ω i)} ≤ ((n : ℝ)+1)*Real.exp (-(d*n/96)):=by
  classical
  let P:=Measure.pi μ
  let F : Finset (Finset (Fin n)):=Finset.univ.filter fun S=>(S.card : ℝ) ≤ ρ*n
  have hsets : {ω : (i : Fin n) → Ω i | ∃ S : Finset (Fin n),(S.card : ℝ) ≤ ρ*n ∧ t ≤ ∑ i ∈ S,D i (ω i)} =
      ⋃ S ∈ F,{ω | t ≤ ∑ i ∈ S,D i (ω i)}:=by
    ext ω; simp [F]
  have hnR : (0 : ℝ) < n:=by exact_mod_cast hn
  have hterm (S : Finset (Fin n)) (hS : S ∈ F) :
      P.real {ω | t ≤ ∑ i ∈ S,D i (ω i)} ≤ Real.exp (-(d*n/24)+d*n/96):=by
    have hSc : (S.card : ℝ) ≤ ρ*n:=(Finset.mem_filter.mp hS).2
    refine (d60 μ D hD hl hint hmgf S t).trans ?_
    have h2 : (2 : ℝ)^S.card ≤ Real.exp (d*n/96):=by
      calc (2 : ℝ)^S.card ≤ (Real.exp 1)^S.card:=by
            apply pow_le_pow_left₀ (by norm_num)
            have:=Real.add_one_le_exp (1:ℝ); linarith [Real.exp_one_gt_d9]
        _=Real.exp (S.card):=by rw [← Real.exp_nat_mul]; simp
        _ ≤ Real.exp (d*n/96):=Real.exp_le_exp.mpr (by nlinarith)
    calc Real.exp (-l*t)*2^S.card ≤ Real.exp (-(d*n/24))*Real.exp (d*n/96) :=
          mul_le_mul (Real.exp_le_exp.mpr (by linarith)) h2 (by positivity) (Real.exp_nonneg _)
      _=_:=by rw [← Real.exp_add]
  have hcard : (F.card : ℝ) ≤ ((n : ℝ)+1)*Real.exp (d*n/48):=by
    have hF : F ⊆ ((Finset.range (n+1)).filter (fun k : ℕ=>(k : ℝ) ≤ ρ*n)).biUnion
        (fun k=>Finset.powersetCard k (Finset.univ : Finset (Fin n))):=by
      intro S hS
      simp only [Finset.mem_biUnion,Finset.mem_filter,Finset.mem_range,Finset.mem_powersetCard]
      refine ⟨S.card,⟨by have:=Finset.card_le_univ S; simp at this; omega,(Finset.mem_filter.mp hS).2⟩,
        Finset.subset_univ _,rfl⟩
    have h1:=Finset.card_le_card hF
    refine (Nat.cast_le.mpr (h1.trans Finset.card_biUnion_le)).trans ?_
    push_cast
    calc ∑ k ∈ (Finset.range (n+1)).filter (fun k : ℕ=>(k : ℝ) ≤ ρ*n),
          ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).card : ℝ)
        ≤ ∑ _k ∈ (Finset.range (n+1)).filter (fun k : ℕ=>(k : ℝ) ≤ ρ*n),Real.exp (d*n/48):=by
          apply Finset.sum_le_sum
          intro k hk
          obtain ⟨hk1,hk2⟩:=Finset.mem_filter.mp hk
          rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
          have:=hch n k hn (by have:=Finset.mem_range.mp hk1; omega)
            (by rw [div_le_iff₀ hnR]; linarith)
          have h2 : (n.choose k : ℝ) ≤ Real.exp (d*n/48):=by
            apply le_of_sq_le_sq _ (Real.exp_nonneg _)
            calc (n.choose k : ℝ)^2 ≤ Real.exp ((d/24)*n):=this
              _=(Real.exp (d*n/48))^2:=by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          exact h2
      _ ≤ ((n : ℝ)+1)*Real.exp (d*n/48):=by
          rw [Finset.sum_const,nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          have : ((Finset.range (n+1)).filter (fun k : ℕ=>(k : ℝ) ≤ ρ*n)).card ≤ n+1 :=
            (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
          exact_mod_cast this
  rw [hsets]
  calc P.real (⋃ S ∈ F,{ω | t ≤ ∑ i ∈ S,D i (ω i)}) ≤ ∑ S ∈ F,P.real {ω | t ≤ ∑ i ∈ S,D i (ω i)} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _S ∈ F,Real.exp (-(d*n/24)+d*n/96):=Finset.sum_le_sum hterm
    _=(F.card : ℝ)*Real.exp (-(d*n/24)+d*n/96):=by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (((n : ℝ)+1)*Real.exp (d*n/48))*Real.exp (-(d*n/24)+d*n/96) :=
        mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)
    _=_:=by rw [mul_assoc,← Real.exp_add]; congr 2; ring
lemma d42 (d : ℝ) (hd : 0 < d) :
    ∃ ρ > 0,∀ {n : ℕ},144 ≤ n → ∀ (p : unitInterval),0 < (p : ℝ) →
      ∀ (x y : Fin n → unitInterval),
      (∀ i,∀ j ∈ Finset.univ.erase i,0 < 1-(p : ℝ)*(x i : ℝ)*(y j : ℝ)) →
      (n : ℝ)/(6*Real.sqrt ((p : ℝ)*n)) ≤ ∑ j,(y j : ℝ) →
      (Measure.pi (fun i : Fin n=>e83 p (x i)
          (fun j : (Finset.univ.erase i : Finset (Fin n))=>y j))).real
        {rows | ∃ S : Finset (Fin n),(S.card : ℝ) ≤ ρ*n ∧
          d*n/Real.sqrt ((p : ℝ)*n) ≤ ∑ i ∈ S,e79 (x i)
            (fun j : (Finset.univ.erase i : Finset (Fin n))=>y j) (rows i)} ≤
        ((n : ℝ)+1)*Real.exp (-(d*n/96)):=by
  obtain ⟨ρ,hρ,hρd,hch⟩:=c51 d hd
  refine ⟨ρ,hρ,fun {n} hn p hp x y hpos hY=>?_⟩
  have hn0 : 0 < n:=by omega
  have hnR : (0 : ℝ) < n:=by exact_mod_cast hn0
  have hs : 0 < Real.sqrt ((p : ℝ)*n):=Real.sqrt_pos.mpr (by positivity)
  set z:=fun (i : Fin n) (j : (Finset.univ.erase i : Finset (Fin n)))=>(y j : unitInterval) with hz
  have hprob (i : Fin n) : IsProbabilityMeasure (e83 p (x i) (z i)):=by
    have (j : (Finset.univ.erase i : Finset (Fin n))) :
        IsProbabilityMeasure (c10 p (x i) (z i j)) :=
      a5 p (x i) (z i j) (hpos i j j.2)
    unfold e83; infer_instance
  set r:=(p : ℝ)*((∑ j,(y j : ℝ))-1) with hr
  have hbig:=c11 hn p hp hY
  have hr0 : 0 ≤ r/2:=by
    have : 0 < Real.sqrt ((p : ℝ)*n)/24:=by positivity
    rw [hr]; linarith
  have hint (i : Fin n) : Integrable (fun ω=>Real.exp (r/2*e79 (x i) (z i) ω))
      (e83 p (x i) (z i)) ∧
      ∫ ω,Real.exp (r/2*e79 (x i) (z i) ω) ∂e83 p (x i) (z i) ≤ 2:=by
    have hm:=(e41 hn p hp (x i) y i (hpos i) hY).2
    have hmeas : Measurable (fun ω=>Real.exp (r/2*e79 (x i) (z i) ω)) :=
      (Real.measurable_exp.comp ((b2 (x i) (z i)).const_mul _))
    have hnn : 0 ≤ᵐ[e83 p (x i) (z i)] fun ω=>Real.exp (r/2*e79 (x i) (z i) ω) :=
      Filter.Eventually.of_forall fun _=>(Real.exp_pos _).le
    have hfin : HasFiniteIntegral (fun ω=>Real.exp (r/2*e79 (x i) (z i) ω))
        (e83 p (x i) (z i)):=by
      rw [hasFiniteIntegral_iff_ofReal hnn]
      exact lt_of_le_of_lt hm (by norm_num)
    refine ⟨⟨hmeas.aestronglyMeasurable,hfin⟩,?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (hm.trans (by norm_num))
  refine (d87 hn0 (fun i=>e83 p (x i) (z i))
    (fun i=>e79 (x i) (z i)) (fun i=>b2 (x i) (z i))
    hd hρ hρd hch hr0 (fun i=>(hint i).1) (fun i=>(hint i).2) ?_)
  have : d*n/24=(Real.sqrt ((p : ℝ)*n)/24)*(d*n/Real.sqrt ((p : ℝ)*n)):=by field_simp
  rw [this]
  exact mul_le_mul (by rw [hr]; linarith) le_rfl (by positivity) hr0
def f19 : Prop :=
  ∀ δ : ℝ,0 < δ → ∀ ε : ℝ,0 < ε → ∀ {ns : ℕ → ℕ},Tendsto ns atTop atTop →
    ∀ (p : ∀ i,unitInterval),
      (∀ᶠ i in atTop,(9/4 : ℝ)*(1+δ)*(Real.log (ns i))^2 ≤ (p i : ℝ)*(ns i : ℝ)) →
      Tendsto (fun i=>marketLaw (ns i) (p i) (hyperbolaEvent (ns i) (p i) ε)ᶜ) atTop (𝓝 0)
lemma d75 (n : ℕ) (p : unitInterval) (π : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun r : Fin n → Bool × ℝ × ℝ=>fun w=>r (π w))
      (Measure.pi fun _ : Fin n=>f24 p) (Measure.pi fun _ : Fin n=>f24 p):=by
  have:=b76
  have : IsProbabilityMeasure (f24 p):=by unfold f24; infer_instance
  refine ⟨measurable_pi_iff.mpr fun _=>measurable_pi_apply _,?_⟩
  have h:=Measure.map_infinitePi_infinitePi_of_inj
    (P:=fun _ : Fin n=>f24 p) π.injective
  simpa only [Measure.infinitePi_eq_pi] using h
lemma c84 (n : ℕ) (p : unitInterval) (π : Equiv.Perm (Fin n))
    (E : Set (Fin n → Bool × ℝ × ℝ)) (hE : MeasurableSet E) :
    (Measure.pi fun _ : Fin n=>f24 p) ((fun r=>fun w=>r (π w)) ⁻¹' E) =
      (Measure.pi fun _ : Fin n=>f24 p) E :=
  (d75 n p π).measure_preimage hE.nullMeasurableSet
def e37 {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Fin n → Bool) : List (Fin n) :=
  (List.ofFn σ).filter A
noncomputable def e96 {n : ℕ} (r : Fin n → Bool × ℝ × ℝ) : List (Fin n) :=
  e37 (Tuple.sort fun w=>(r w).2.1) (fun w=>(r w).1)
lemma c21 {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Fin n → Bool) :
    (e37 σ A).Nodup :=
  (List.nodup_ofFn_ofInjective σ.injective).filter _
lemma c66 {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Fin n → Bool) (w : Fin n) :
    w ∈ e37 σ A ↔ A w=true:=by
  simp [e37,σ.surjective w]
lemma b33 {n : ℕ} [MeasurableSpace (List (Fin n))] :
    Measurable (@e96 n):=by
  let : MeasurableSpace (Equiv.Perm (Fin n)):=⊤
  have hS : Measurable (fun r : Fin n → Bool × ℝ × ℝ=>Tuple.sort fun w=>(r w).2.1) :=
    (d70 n).comp (measurable_pi_iff.mpr fun _ =>
      measurable_fst.comp (measurable_snd.comp (measurable_pi_apply _)))
  have hA : Measurable (fun r : Fin n → Bool × ℝ × ℝ=>fun w=>(r w).1) :=
    measurable_pi_iff.mpr fun _=>measurable_fst.comp (measurable_pi_apply _)
  have hF : Measurable (fun z : Equiv.Perm (Fin n) × (Fin n → Bool) =>
      e37 z.1 z.2):=Measurable.of_discrete
  exact hF.comp (hS.prodMk hA)
lemma c24 {n : ℕ} (r : Fin n → Bool × ℝ × ℝ)
    (π : Equiv.Perm (Fin n)) (hr : Function.Injective (fun w=>(r w).2.1)) :
    e96 (fun w=>r (π w))=(e96 r).map π.symm:=by
  let x : Fin n → ℝ:=fun w=>(r w).2.1
  let A : Fin n → Bool:=fun w=>(r w).1
  have hs : Tuple.sort (x ∘ π)=(Tuple.sort x).trans π.symm:=by
    apply Equiv.ext
    intro i
    apply π.injective
    apply hr
    simpa only [Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply] using
      congrFun (Tuple.comp_perm_comp_sort_eq_comp_sort (f:=x) (σ:=π)) i
  change e37 (Tuple.sort (x ∘ π)) (A ∘ π) =
    (e37 (Tuple.sort x) A).map π.symm
  rw [hs]
  change (List.ofFn (π.symm ∘ Tuple.sort x)).filter (A ∘ π) =
    ((List.ofFn (Tuple.sort x)).filter A).map π.symm
  rw [← List.map_ofFn,List.filter_map]
  congr 1
  simp [Function.comp_def]
lemma c89 (n : ℕ) (p : unitInterval) :
    ∀ᵐ r : Fin n → Bool × ℝ × ℝ ∂Measure.pi (fun _ : Fin n=>f24 p),
      Function.Injective (fun w=>(r w).2.1):=by
  have:=b76
  have : NullSingletonClass f6:=⟨b87⟩
  have : IsProbabilityMeasure (f24 p):=by unfold f24; infer_instance
  have hproj : MeasurePreserving (fun z : Bool × ℝ × ℝ=>z.2.1) (f24 p) f6 :=
    (measurePreserving_fst (μ:=f6) (ν:=f6)).comp
      (by unfold f24; exact measurePreserving_snd)
  have hrow : MeasurePreserving (fun r : Fin n → Bool × ℝ × ℝ=>fun w=>(r w).2.1)
      (Measure.pi fun _ : Fin n=>f24 p) (Measure.pi fun _ : Fin n=>f6) :=
    measurePreserving_pi _ _ fun _=>hproj
  exact hrow.quasiMeasurePreserving.ae (d91 f6)
noncomputable def d54 (p : unitInterval) : Measure (Bool × ℝ) :=
  (ProbabilityTheory.bernoulliMeasure true false p).prod f6
lemma b11 {n : ℕ} [MeasurableSpace (List (Fin n))] :
    Measurable (fun r : Fin n → Bool × ℝ =>
      e37 (Tuple.sort fun j=>(r j).2) (fun j=>(r j).1)):=by
  change Measurable (e96 ∘ fun r : Fin n → Bool × ℝ=>fun j =>
    ((r j).1,(r j).2,(0 : ℝ)))
  exact b33.comp (measurable_pi_iff.mpr fun j =>
    ((measurable_pi_apply j).fst).prodMk (((measurable_pi_apply j).snd).prodMk measurable_const))
lemma c15 {n : ℕ} (p : unitInterval)
    [MeasurableSpace (List (Fin n))] (S : Fin n → Set (List (Fin n)))
    (hS : ∀ i,MeasurableSet (S i)) (H : Set (Fin n → Fin n → ℝ)) (hH : MeasurableSet H) :
    e45 n p
      {z | (∀ i,e96 (fun j=>z (i,j)) ∈ S i) ∧
        (fun j i=>(z (i,j)).2.2) ∈ H} =
        (∏ i,(Measure.pi fun _ : Fin n=>f24 p) (e96 ⁻¹' S i)) *
          f11 n H:=by
  have:=b76
  have : IsProbabilityMeasure (d54 p):=by unfold d54; infer_instance
  have : IsProbabilityMeasure (f11 n):=by unfold f11; infer_instance
  let I:=Fin n × Fin n
  let e : (Bool × ℝ) × ℝ ≃ᵐ Bool × ℝ × ℝ:=MeasurableEquiv.prodAssoc
  have h₁ : MeasurePreserving e.symm (f24 p) ((d54 p).prod f6) :=
    MeasurePreserving.symm e (measurePreserving_prodAssoc _ _ _)
  have h₂:=measurePreserving_pi (ι:=I) (fun _=>f24 p)
    (fun _=>(d54 p).prod f6) (fun _=>h₁)
  have h₃:=measurePreserving_arrowProdEquivProdArrow (Bool × ℝ) ℝ I
    (fun _=>d54 p) (fun _=>f6)
  have h₄:=(c2 n).comp (c39 n)
  let L : (I → Bool × ℝ) → Fin n → List (Fin n):=fun z i =>
    e37 (Tuple.sort fun j=>(z (i,j)).2) (fun j=>(z (i,j)).1)
  have hm : Measurable L:=by
    apply measurable_pi_iff.mpr
    intro i
    exact b11.comp (measurable_pi_iff.mpr fun j =>
      measurable_pi_apply (i,j))
  let A:=L ⁻¹' Set.univ.pi S
  have hA : MeasurableSet A:=hm (MeasurableSet.univ_pi hS)
  have h:=((MeasurePreserving.id _).prod h₄).comp (h₃.comp h₂)
  calc
    _=((Measure.pi fun _ : I=>d54 p).prod (f11 n)) (A ×ˢ H):=by
      rw [← h.measure_preimage (hA.prod hH).nullMeasurableSet]
      congr 1
      ext z
      simp only [Set.mem_preimage,Set.mem_prod,A,Set.mem_univ_pi,Set.mem_ofPred_eq]
      rfl
    _=(Measure.pi fun _ : I=>d54 p) A*f11 n H:=Measure.prod_prod A H
    _=_:=by
      congr 1
      have hrow (i : Fin n) : (Measure.pi fun _ : Fin n=>f24 p)
          (e96 ⁻¹' S i)=(Measure.pi fun _ : Fin n=>d54 p)
          ((fun r=>e37 (Tuple.sort fun j=>(r j).2) (fun j=>(r j).1)) ⁻¹' S i):=by
        have hp:=measurePreserving_pi (ι:=Fin n) _ _ fun _ =>
          (measurePreserving_fst (μ:=d54 p) (ν:=f6)).comp h₁
        rw [← hp.measure_preimage]
        · rfl
        · exact (b11 (hS i)).nullMeasurableSet
      let μ:=Measure.pi fun _ : Fin n=>d54 p
      let F (i : Fin n):=(fun r : Fin n → Bool × ℝ =>
        e37 (Tuple.sort fun j=>(r j).2) (fun j=>(r j).1)) ⁻¹' S i
      have hF (i : Fin n) : MeasurableSet (F i) :=
        b11 (hS i)
      have hc : MeasurePreserving (MeasurableEquiv.curry (Fin n) (Fin n) (Bool × ℝ))
          (Measure.pi fun _ : I=>d54 p) (Measure.pi fun _ : Fin n=>μ):=by
        refine ⟨(MeasurableEquiv.curry _ _ _).measurable,?_⟩
        have h':=Measure.infinitePi_map_curry (fun (_ _ : Fin n)=>d54 p)
        simpa only [Measure.infinitePi_eq_pi] using h'
      rw [← show (MeasurableEquiv.curry (Fin n) (Fin n) (Bool × ℝ)) ⁻¹' Set.univ.pi F=A by
        ext z; simp [A,F,L,MeasurableEquiv.curry,Equiv.curry]]
      rw [hc.measure_preimage (MeasurableSet.univ_pi hF).nullMeasurableSet,Measure.pi_pi]
      exact Finset.prod_congr rfl fun i _=>(hrow i).symm
def e43 {n : ℕ} (P : Profile n) (A : Admissibility n)
    (i : Fin n) : List (Fin n) :=
  e37 (P.manRank i).symm (fun j=>A (i,j))
lemma a57 {n : ℕ} (z : d51 n) (i : Fin n) :
    e43 (c18 z).1 (c18 z).2 i =
      e96 (fun j=>z (i,j)):=rfl
def e28 {ι : Type*} (B : Finset ι) [DecidableEq ι] : List ι → List ι
  | i :: j :: rest =>
    if i ∈ B then e28 B (j :: rest) else j :: e28 B (j :: rest)
  | _=>[]
lemma c59 {ι : Type*} [DecidableEq ι] (B : Finset ι) :
    ∀ l : List ι,List.Sublist (e28 B l) l.tail
  | []=>.slnil
  | [i]=>.slnil
  | i :: j :: rest=>by
    rw [e28,List.tail_cons]
    by_cases hi : i ∈ B
    · rw [if_pos hi]
      exact (c59 B (j :: rest)).cons j
    · rw [if_neg hi]
      exact (c59 B (j :: rest)).cons_cons j
lemma c85 {ι : Type*} [DecidableEq ι] (B : Finset ι) :
    ∀ l : List ι,(e28 B l).length+(l.dropLast.filter (· ∈ B)).length =
      l.length - 1
  | []=>by simp [e28]
  | [i]=>by simp [e28]
  | i :: j :: rest=>by
    have ih:=c85 B (j :: rest)
    rw [e28]
    by_cases hi : i ∈ B
    · simp [hi] at *
      omega
    · simp [hi] at *
      omega
lemma d37 {ι : Type*} [DecidableEq ι] (B : Finset ι) {l : List ι}
    (hl : l.Nodup) :
    l.length - 1 - B.card ≤ (e28 B l).length:=by
  have hsub : (l.dropLast.filter (· ∈ B)).toFinset ⊆ B:=by
    intro x hx
    simpa using (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
  have hn : (l.dropLast.filter (· ∈ B)).Nodup:=((List.dropLast_sublist l).nodup hl).filter _
  have hc:=Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hn] at hc
  have h:=c85 B l
  omega
def c54 {ι : Type*} (B : Finset ι) (d : ι → Option ι) (l : List ι) : Prop :=
  l.IsChain (fun i j=>i ∈ B → d i=some j)
lemma a94 {ι : Type*} [DecidableEq ι] (B : Finset ι)
    (d : ι → Option ι) (s : ι) (l m : List ι) (word : List ι)
    (hlen : l.length=m.length)
    (hl : c54 B d (s :: l)) (hm : c54 B d (s :: m))
    (h₁ : e28 B (s :: l) <+: word) (h₂ : e28 B (s :: m) <+: word) :
    l=m:=by
  induction l generalizing m s word with
  | nil=>exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons a l ih =>
    cases m with
    | nil=>simp at hlen
    | cons b m =>
      have hlen' : l.length=m.length:=Nat.succ.inj hlen
      simp only [c54,List.isChain_cons_cons] at hl hm
      rw [e28] at h₁ h₂
      by_cases hs : s ∈ B
      · rw [if_pos hs] at h₁ h₂
        have hab:=Option.some.inj ((hl.1 hs).symm.trans (hm.1 hs))
        subst b
        rw [ih a m word hlen' hl.2 hm.2 h₁ h₂]
      · rw [if_neg hs] at h₁ h₂
        cases word with
        | nil=>simp at h₁
        | cons w ws =>
          simp only [List.cons_prefix_cons] at h₁ h₂
          have hab:=h₁.1.trans h₂.1.symm
          subst b
          rw [ih a m ws hlen' hl.2 hm.2 h₁.2 h₂.2]
noncomputable def d80 {ι : Type*} (a : ι → ι → ENNReal) : List ι → ENNReal
  | i :: j :: rest=>a i j*d80 a (j :: rest)
  | _=>1
open Classical in
lemma a72 {ι : Type*} [DecidableEq ι]
    (B : Finset ι) (d : ι → Option ι) (π : ι → ENNReal) (l : List ι) :
    d80 (fun i j=>if i ∈ B then if d i=some j then 1 else 0 else π j) l =
      if c54 B d l then (e28 B l |>.map π).prod else 0:=by
  classical
  induction l with
  | nil=>simp [d80,c54,e28]
  | cons i l ih =>
    cases l with
    | nil=>simp [d80,c54,e28]
    | cons j l =>
      rw [d80,ih,e28]
      have he : c54 B d (i :: j :: l) ↔
          (i ∈ B → d i=some j) ∧ c54 B d (j :: l) :=
        List.isChain_cons_cons
      by_cases hi : i ∈ B
      · by_cases hj : d i=some j <;> simp [hi,hj,he]
      · by_cases h : c54 B d (j :: l) <;> simp [hi,h,he]
lemma b35 {ι : Type*} (a : ι → ι → ENNReal) :
    ∀ {k : ℕ} (path : Fin (k+1) → ι),
      d80 a (List.ofFn path) =
        ∏ i : Fin k,a (path i.castSucc) (path i.succ):=by
  intro k
  induction k with
  | zero =>
    intro path
    simp [List.ofFn_succ,d80]
  | succ k ih =>
    intro path
    rw [Fin.prod_univ_succ,List.ofFn_succ]
    conv_lhs=>arg 2; arg 2; rw [List.ofFn_succ]
    let tail : Fin (k+1) → ι:=fun i=>path i.succ
    rw [d80,show path (Fin.succ 0) :: List.ofFn (fun i : Fin k=>path i.succ.succ) =
      List.ofFn tail from (List.ofFn_succ (f:=tail)).symm,ih]
    rfl
lemma b80 {ι : Type*} [DecidableEq ι] (B : Finset ι)
    {l word : List ι} (hl : l.Nodup)
    (hword : e28 B l <+: word) {J : ℕ} (hJ : J ≤ l.length - 1 - B.card) :
    (word.take J).Nodup:=by
  have hsub:=c59 B l
  have hd : (e28 B l).Nodup:=hsub.nodup (hl.sublist (List.tail_sublist _))
  obtain ⟨rest,rfl⟩:=hword
  have hle:=hJ.trans (d37 B hl)
  rw [List.take_append_of_le_length hle]
  exact (List.take_sublist _ _).nodup hd
lemma d58 {ι : Type*} {j k : ℕ} (h : j ≤ k) (word : Fin k → ι) :
    (List.ofFn word).take j=List.ofFn (fun i : Fin j=>word (Fin.castLE h i)):=by
  apply List.ext_getElem
  · simp [Nat.min_eq_left h]
  · intro n hn hn'
    simp
lemma b73 {ι : Type*} [MeasurableSpace ι] (ν : Measure ι)
    [IsProbabilityMeasure ν] {j k : ℕ} (h : j ≤ k) :
    MeasurePreserving (fun x : Fin k → ι=>fun i : Fin j=>x (Fin.castLE h i))
      (Measure.pi fun _ : Fin k=>ν) (Measure.pi fun _ : Fin j=>ν):=by
  refine ⟨measurable_pi_iff.mpr fun _=>measurable_pi_apply _,?_⟩
  have hh:=Measure.map_infinitePi_infinitePi_of_inj (P:=fun _ : Fin k=>ν)
    (Fin.castLE_injective h)
  simpa only [Measure.infinitePi_eq_pi] using hh
lemma b31 {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ν : Measure ι) [IsProbabilityMeasure ν] (k : ℕ) (l : List ι) (hl : l.length ≤ k) :
    (Measure.pi fun _ : Fin k=>ν) {w | l <+: List.ofFn w}=(l.map (fun i=>ν {i})).prod:=by
  rw [show {w : Fin k → ι | l <+: List.ofFn w} =
      (fun w : Fin k → ι=>fun i : Fin l.length=>w (Fin.castLE hl i)) ⁻¹' {l.get} by
    ext w
    simp only [Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_singleton_iff,
      List.prefix_iff_eq_take,d58 hl]
    constructor
    · intro h
      apply List.ofFn_injective
      rw [List.ofFn_get,← h]
    · intro h
      rw [h,List.ofFn_get]]
  rw [(b73 ν hl).measure_preimage (measurableSet_singleton _).nullMeasurableSet,
    Measure.pi_singleton]
  conv_rhs=>rw [← List.ofFn_get l,List.map_ofFn,List.prod_ofFn]
  rfl
open Classical in
lemma a45 {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [DecidableEq ι]
    (μ : Measure Ω) (ν : Measure ι) [IsProbabilityMeasure ν]
    (B : Finset ι) (d : ι → Option ι) (dest : ι → Ω → Option ι)
    (s : ι) (k : ℕ) (C : ENNReal)
    (hcmp : ∀ f : Fin (k+1) ↪ ι,
      μ (c81 dest f) ≤ C *
        d80 (fun i j=>if i ∈ B then if d i=some j then 1 else 0 else ν {j})
          (List.ofFn f)) :
    μ (⋃ f : {f : Fin (k+1) ↪ ι // f 0=s},c81 dest f.1) ≤
      C*(Measure.pi fun _ : Fin (k - B.card)=>ν) {w | Function.Injective w}:=by
  let J:=k - B.card
  let F:={f : Fin (k+1) ↪ ι // f 0=s}
  let wordLaw:=Measure.pi fun _ : Fin k=>ν
  let G (f : F):=if c54 B d (List.ofFn f.1) then
      {w : Fin k → ι | e28 B (List.ofFn f.1) <+: List.ofFn w} else ∅
  have hGm (f : F) : MeasurableSet (G f):=(Set.to_countable _).measurableSet
  have hmass (f : F) : μ (c81 dest f.1) ≤ C*wordLaw (G f):=by
    refine (hcmp f.1).trans ?_
    rw [a72]
    by_cases h : c54 B d (List.ofFn f.1)
    · simp only [if_pos h,G]
      rw [b31]
      simpa using (c59 B (List.ofFn f.1)).length_le
    · simp only [G,if_neg h,measure_empty,mul_zero,le_refl]
  have hdis : Pairwise (fun f g : F=>Disjoint (G f) (G g)):=by
    intro f g hfg
    apply Set.disjoint_left.mpr
    intro w hf hg
    have hf' : c54 B d (List.ofFn f.1):=by
      by_contra hn; simp only [G,if_neg hn,Set.mem_empty_iff_false] at hf
    have hg' : c54 B d (List.ofFn g.1):=by
      by_contra hn; simp only [G,if_neg hn,Set.mem_empty_iff_false] at hg
    simp only [G,if_pos hf'] at hf
    simp only [G,if_pos hg'] at hg
    rw [List.ofFn_succ,f.2] at hf hf'
    rw [List.ofFn_succ,g.2] at hg hg'
    have he:=a94 B d s _ _ (List.ofFn w)
      (by simp) hf' hg' hf hg
    apply hfg
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    exact Fin.cases (f.2.trans g.2.symm) (congrFun (List.ofFn_injective he)) i
  have hsub : (⋃ f : F,G f) ⊆
      (fun w : Fin k → ι=>fun i : Fin J=>w (Fin.castLE (Nat.sub_le k B.card) i)) ⁻¹'
        {w | Function.Injective w}:=by
    intro w hw
    obtain ⟨f,hf⟩:=Set.mem_iUnion.mp hw
    have hf' : c54 B d (List.ofFn f.1):=by
      by_contra hn; simp only [G,if_neg hn,Set.mem_empty_iff_false] at hf
    simp only [G,if_pos hf'] at hf
    have hd:=b80 B (List.nodup_ofFn_ofInjective f.1.injective)
      (show e28 B (List.ofFn f.1) <+: List.ofFn w from hf) (J:=J) (by simp [J])
    rw [d58 (Nat.sub_le k B.card),List.nodup_ofFn] at hd
    exact hd
  calc
    _ ≤ ∑ f : F,μ (c81 dest f.1):=measure_iUnion_fintype_le _ _
    _ ≤ ∑ f : F,C*wordLaw (G f):=Finset.sum_le_sum fun f _=>hmass f
    _=C*wordLaw (⋃ f : F,G f):=by rw [measure_iUnion hdis hGm,tsum_fintype,Finset.mul_sum]
    _ ≤ _:=by
      refine mul_le_mul' le_rfl ((measure_mono hsub).trans_eq ?_)
      exact (b73 ν (Nat.sub_le k B.card)).measure_preimage
        ((Set.to_countable _).measurableSet.nullMeasurableSet)
open Classical in
lemma b44 {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace (Option ι)]
    [MeasurableSingletonClass (Option ι)]
    (μ : ι → Measure (Option ι)) [∀ i,IsProbabilityMeasure (μ i)]
    (ν : Measure ι) [IsProbabilityMeasure ν] (B : Finset ι) (d : ι → Option ι)
    (hB : ∀ i ∈ B,μ i {d i} ≠ 0) (C : ENNReal) (hC : 1 ≤ C)
    (hgood : ∀ i ∉ B,∀ j,μ i {some j} ≤ C*ν {j}) (s : ι) (k : ℕ) :
    ProbabilityTheory.cond (Measure.pi μ)
      (Set.univ.pi fun i=>if i ∈ B then {d i} else Set.univ)
      (⋃ f : {f : Fin (k+1) ↪ ι // f 0=s},c81 (fun i z=>z i) f.1) ≤
      C ^ k*(Measure.pi fun _ : Fin (k - B.card)=>ν) {w | Function.Injective w}:=by
  let E (i : ι) : Set (Option ι):=if i ∈ B then {d i} else Set.univ
  have hE (i : ι) : MeasurableSet (E i):=by by_cases h : i ∈ B <;> simp [E,h]
  let η (i : ι):=ProbabilityTheory.cond (μ i) (E i)
  have hη (i : ι) : IsProbabilityMeasure (η i):=by
    apply ProbabilityTheory.cond_isProbabilityMeasure
    by_cases hi : i ∈ B
    · simpa [E,hi] using hB i hi
    · simp [E,hi]
  rw [d16 μ E hE]
  refine a45 _ ν B d _ s k _ ?_
  intro f
  have hi : ProbabilityTheory.iIndepFun (fun i (z : ι → Option ι)=>z i) (Measure.pi η) :=
    ProbabilityTheory.iIndepFun_pi (fun _=>aemeasurable_id)
  have hpow : C ^ k=∏ _ : Fin k,C:=by simp
  rw [c67 hi f f.injective,b35,hpow,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod' fun a _=>?_
  let i:=f a.castSucc
  let j:=f a.succ
  change (Measure.pi η) (Function.eval i ⁻¹' {some j}) ≤
    C*(if i ∈ B then if d i=some j then 1 else 0 else ν {j})
  rw [(measurePreserving_eval η i).measure_preimage (measurableSet_singleton _).nullMeasurableSet]
  by_cases hb : i ∈ B
  · rw [if_pos hb]
    change ProbabilityTheory.cond (μ i) (E i) {some j} ≤ _
    simp only [E,if_pos hb]
    by_cases hj : d i=some j
    · rw [if_pos hj,mul_one,← hj,ProbabilityTheory.cond_apply_self (hB i hb) (measure_ne_top _ _)]
      exact hC
    · rw [if_neg hj,mul_zero,ProbabilityTheory.cond_apply (measurableSet_singleton _),
        Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton.mpr hj),measure_empty,mul_zero]
  · rw [if_neg hb]
    simpa [η,E,hb] using hgood i hb j
lemma a93 {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace (Option ι)]
    [MeasurableSingletonClass (Option ι)]
    (μ : ι → Measure (Option ι)) [∀ i,IsProbabilityMeasure (μ i)]
    (ν : Measure ι) [IsProbabilityMeasure ν] (B : Finset ι)
    (C : ENNReal) (hC : 1 ≤ C) (hgood : ∀ i ∉ B,∀ j,μ i {some j} ≤ C*ν {j}) (k : ℕ) :
    (Measure.pi μ) (⋃ f : Fin (k+1) ↪ ι,c81 (fun i z=>z i) f) ≤
      (Fintype.card ι : ENNReal)*(C ^ k *
        (Measure.pi fun _ : Fin (k - B.card)=>ν) {w | Function.Injective w}):=by
  classical
  let rowLaw:=Measure.pi μ
  let T (s : ι):=⋃ f : {f : Fin (k+1) ↪ ι // f 0=s},
    c81 (fun i (z : ι → Option ι)=>z i) f.1
  let D:=B → Option ι
  let d (g : D) (i : ι):=if h : i ∈ B then g ⟨i,h⟩ else none
  let E (g : D):=Set.univ.pi fun i=>if i ∈ B then {d g i} else Set.univ
  let L:=C ^ k*(Measure.pi fun _ : Fin (k - B.card)=>ν) {w | Function.Injective w}
  have hE (g : D) : MeasurableSet (E g):=.univ_pi fun i=>by
    by_cases h : i ∈ B <;> simp [h]
  have hmem (g : D) (z : ι → Option ι) :
      z ∈ E g ↔ (fun i : B=>z i)=g:=by
    constructor
    · intro hz
      funext i
      simpa [E,d,i.2] using (Set.mem_univ_pi.mp hz) i
    · intro h
      apply Set.mem_univ_pi.mpr
      intro i
      by_cases hi : i ∈ B
      · simpa [d,hi] using congrFun h ⟨i,hi⟩
      · simp [hi]
  have hcover : (⋃ g : D,E g)=Set.univ:=by
    ext z
    exact ⟨fun _=>trivial,fun _=>Set.mem_iUnion.mpr ⟨_,(hmem _ _).2 rfl⟩⟩
  have hd : Pairwise (fun g h : D=>Disjoint (E g) (E h)):=by
    intro g h hne
    exact Set.disjoint_left.mpr fun z hg hh=>hne (((hmem _ _).mp hg).symm.trans ((hmem _ _).mp hh))
  have hT (s : ι) : rowLaw (T s) ≤ L:=by
    have hpart : T s=⋃ g : D,E g ∩ T s:=by
      rw [← Set.iUnion_inter,hcover,Set.univ_inter]
    have hp (g : D) : rowLaw (E g ∩ T s) ≤ L*rowLaw (E g):=by
      by_cases hzero : rowLaw (E g)=0
      · rw [measure_inter_null_of_null_left,hzero,mul_zero]
        exact hzero
      · have hB (i : ι) (hi : i ∈ B) : μ i {d g i} ≠ 0:=by
          intro hz
          apply hzero
          change (Measure.pi μ) (Set.univ.pi fun i=>if i ∈ B then {d g i} else Set.univ)=0
          rw [Measure.pi_pi]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [hi] using hz)
        rw [← ProbabilityTheory.cond_mul_eq_inter (hE g) (T s) rowLaw]
        exact mul_le_mul' (b44 μ ν B (d g) hB C hC hgood s k) le_rfl
    calc
      _=rowLaw (⋃ g : D,E g ∩ T s):=congrArg rowLaw hpart
      _ ≤ ∑ g : D,rowLaw (E g ∩ T s):=measure_iUnion_fintype_le rowLaw _
      _ ≤ ∑ g : D,L*rowLaw (E g):=Finset.sum_le_sum fun g _=>hp g
      _=L:=by
        have ht : ∑ g : D,rowLaw (E g)=1:=by
          calc
            _=∑' g : D,rowLaw (E g):=(tsum_fintype _).symm
            _=rowLaw (⋃ g : D,E g):=(measure_iUnion hd hE).symm
            _=1:=by rw [hcover,measure_univ]
        rw [← Finset.mul_sum,ht,mul_one]
  change rowLaw _ ≤ _
  rw [show (⋃ f : Fin (k+1) ↪ ι,c81 (fun i z=>z i) f)=⋃ s,T s by
    ext z
    simp only [T,Set.mem_iUnion,Subtype.exists]
    exact ⟨fun ⟨f,hf⟩=>⟨f 0,f,rfl,hf⟩,fun ⟨_,f,_,hf⟩=>⟨f,hf⟩⟩]
  exact (measure_iUnion_fintype_le _ _).trans (by
    calc
      _ ≤ ∑ _ : ι,L:=Finset.sum_le_sum fun s _=>hT s
      _=_:=by simp [nsmul_eq_mul,L])
lemma c34 {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : k ≤ n)
    [MeasurableSpace (Fin n)] [MeasurableSingletonClass (Fin n)]
    [MeasurableSpace (Option (Fin n))] [MeasurableSingletonClass (Option (Fin n))]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (dest : Fin n → Ω → Option (Fin n))
    (hd : ∀ i,Measurable (dest i)) (hi : ProbabilityTheory.iIndepFun dest μ)
    (B : Finset (Fin n)) (ν : Measure (Fin n)) [IsProbabilityMeasure ν]
    {ρ C : ℝ} (hρ : 0 < ρ) (hC : 1 ≤ C) (hCe : C ≤ Real.exp (ρ^2/24))
    (h₁ : ρ*n/2 ≤ ((k-B.card : ℕ) : ℝ)) (h₂ : ρ*n/3 ≤ ((k-B.card : ℕ) : ℝ)-1)
    (hgood : ∀ i ∉ B,∀ j,μ (dest i ⁻¹' {some j}) ≤ ENNReal.ofReal C*ν {j}) :
    μ (⋃ f : Fin (k+1) ↪ Fin n,c81 dest f) ≤
      ENNReal.ofReal ((n : ℝ)*Real.exp (-(ρ^2*(n : ℝ)/24))):=by
  let law (i : Fin n):=μ.map (dest i)
  have hl (i : Fin n) : IsProbabilityMeasure (law i) :=
    Measure.isProbabilityMeasure_map (hd i).aemeasurable
  let F (z : Ω) (i : Fin n):=dest i z
  have hF : MeasurePreserving F μ (Measure.pi law) :=
    ⟨measurable_pi_iff.mpr hd,hi.map_fun_eq_pi_map (fun i=>(hd i).aemeasurable)⟩
  let G:=⋃ f : Fin (k+1) ↪ Fin n,c81 (fun i (z : Fin n → Option (Fin n))=>z i) f
  have hG : MeasurableSet G:=(Set.to_countable _).measurableSet
  have he : (⋃ f : Fin (k+1) ↪ Fin n,c81 dest f)=F ⁻¹' G:=by
    ext z
    simp [G,F,c81]
  rw [he,hF.measure_preimage hG.nullMeasurableSet]
  refine (a93 law ν B (ENNReal.ofReal C)
    (by simpa using ENNReal.ofReal_le_ofReal hC) (fun i hbi j=>by
      change μ.map (dest i) {some j} ≤ _
      rw [Measure.map_apply (hd i) (measurableSet_singleton _)]
      exact hgood i hbi j) k).trans ?_
  have htail:=b58 (k-B.card) n hn ((Nat.sub_le _ _).trans hk) hρ h₁ h₂ ν
  have hCnon : 0 ≤ C:=zero_le_one.trans hC
  have hpow : C ^ k ≤ Real.exp (ρ^2*(n : ℝ)/24):=by
    calc
      _ ≤ Real.exp (ρ^2/24)^k:=pow_le_pow_left₀ hCnon hCe _
      _=Real.exp ((k : ℝ)*(ρ^2/24)):=(Real.exp_nat_mul _ _).symm
      _ ≤ _:=Real.exp_le_exp.mpr (by
        have hh : (k : ℝ) ≤ n:=by exact_mod_cast hk
        nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg ρ)])
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl htail)).trans ?_
  rw [Fintype.card_fin,← ENNReal.ofReal_pow hCnon,← ENNReal.ofReal_mul (pow_nonneg hCnon _),
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  calc
    _ ≤ Real.exp (ρ^2*(n : ℝ)/24)*Real.exp (-(ρ^2*(n : ℝ)/12)) :=
      mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
    _=_:=by rw [← Real.exp_add]; congr 1; ring
noncomputable def e62 {n : ℕ} [MeasurableSpace (Fin n)] (y : Fin n → unitInterval) :
    Measure (Fin n) :=
  ∑ i,ENNReal.ofReal ((y i : ℝ) / ∑ j,(y j : ℝ)) • Measure.dirac i
lemma d57 {n : ℕ} [MeasurableSpace (Fin n)] [MeasurableSingletonClass (Fin n)]
    (y : Fin n → unitInterval) (i : Fin n) :
    e62 y {i}=ENNReal.ofReal ((y i : ℝ) / ∑ j,(y j : ℝ)):=by
  classical
  rw [e62,Measure.finsetSum_apply]
  simp only [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_apply,Set.mem_singleton_iff,mul_ite,Pi.one_apply,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
    if_true]
lemma b47 {n : ℕ} [MeasurableSpace (Fin n)]
    (y : Fin n → unitInterval) (hY : 0 < ∑ j,(y j : ℝ)) :
    IsProbabilityMeasure (e62 y):=by
  constructor
  simp only [e62,Measure.finsetSum_apply,
    Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_of_mem (Set.mem_univ _),Pi.one_apply,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _=>div_nonneg (y i).2.1 hY.le),
    ← Finset.sum_div,div_self hY.ne',ENNReal.ofReal_one]
noncomputable def b13 {n : ℕ} (i : Fin n) (x : unitInterval)
    (y : Fin n → unitInterval) (row : {j : Fin n // j ≠ i} → Bool × ℝ × ℝ) : Option (Fin n) :=
  open Classical in
  if h : ∃ j,d59 x (fun k : {j : Fin n // j ≠ i}=>y k) row j
  then some h.choose.val else none
lemma b1 {n : ℕ} (i : Fin n) (x : unitInterval)
    (y : Fin n → unitInterval) (row : {j : Fin n // j ≠ i} → Bool × ℝ × ℝ) (j : Fin n)
    (hj : b13 i x y row=some j) :
    ∃ h : j ≠ i,d59 x (fun k : {j : Fin n // j ≠ i}=>y k) row ⟨j,h⟩:=by
  classical
  unfold b13 at hj
  split at hj
  next h =>
    have he:=Option.some.inj hj
    subst j
    exact ⟨h.choose.property,h.choose_spec⟩
  next=>contradiction
lemma a29 {n : ℕ} [MeasurableSpace (Option (Fin n))]
    (i : Fin n) (x : unitInterval) (y : Fin n → unitInterval) :
    Measurable (b13 i x y):=by
  classical
  let κ:={j : Fin n // j ≠ i}
  let Z (row : κ → Bool × ℝ × ℝ) (j : κ):=d59 x (fun k : κ=>y k) row j
  have hZ : Measurable Z:=by
    apply measurable_pi_iff.mpr
    intro j
    apply measurable_to_prop
    simpa only [Set.preimage_singleton_true] using a32 x _ j
  let f (z : κ → Prop) : Option (Fin n):=if h : ∃ j,z j then some h.choose.val else none
  have hf : Measurable f:=fun t _=>(Set.to_countable (f ⁻¹' t)).measurableSet
  exact hf.comp hZ
lemma b24 {n : ℕ} (y : Fin n → unitInterval) (i : Fin n) :
    (∑ j : Fin n,(y j : ℝ)) - 1 ≤ ∑ j : {j : Fin n // j ≠ i},(y j : ℝ):=by
  classical
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase i,(y j : ℝ):=by
      have he:=Finset.sum_erase_add Finset.univ (fun j=>(y j : ℝ)) (Finset.mem_univ i)
      linarith [(y i).2.2]
    _=_:=by
      symm
      refine Finset.sum_bij (fun j _=>j.val) (fun j _=>by simp [j.2])
        (fun j _ v _ h=>Subtype.ext h) ?_ (fun _ _=>rfl)
      intro j hj
      exact ⟨⟨j,Finset.ne_of_mem_erase hj⟩,Finset.mem_univ _,rfl⟩
noncomputable def c74 {n : ℕ} (p : unitInterval)
    (x : Fin n → unitInterval) (y : Fin n → unitInterval) (i : Fin n) :
    Measure ({j : Fin n // j ≠ i} → Bool × ℝ × ℝ) :=
  Measure.pi fun j=>c10 p (x i) (y j)
lemma a4 {n : ℕ} (p : unitInterval) (hp : 0 < (p : ℝ))
    (x y : Fin n → unitInterval) (i j : Fin n)
    (hpos : ∀ v : {j : Fin n // j ≠ i},0 < 1-(p : ℝ)*(x i : ℝ)*(y v : ℝ))
    {u : ℝ} (hu : u < 1) (hx : (x i : ℝ) ≤ u) (hY : 2 < ∑ j,(y j : ℝ)) :
    c74 p x y i {row | b13 i (x i) y row=some j} ≤
      ENNReal.ofReal ((y j : ℝ)/((1-u)*((∑ j,(y j : ℝ))-2))):=by
  by_cases hij : j=i
  · rw [show {row | b13 i (x i) y row=some j}=∅ by
      ext row
      exact ⟨fun h=>((b1 i (x i) y row j h).choose hij).elim,
        fun h=>h.elim⟩,measure_empty]
    exact bot_le
  · have hsub : {row | b13 i (x i) y row=some j} ⊆
        {row | d59 (x i) (fun v : {j : Fin n // j ≠ i}=>y v) row ⟨j,hij⟩}:=by
      intro row hr
      exact (b1 i (x i) y row j hr).choose_spec
    refine (measure_mono hsub).trans ?_
    have hb:=b12 p hp (x i) (fun v : {j : Fin n // j ≠ i}=>y v)
      hpos hx hu ⟨j,hij⟩ (T:=(∑ j,(y j : ℝ))-1) (by linarith)
      (b24 y i)
    rw [show (∑ j,(y j : ℝ)) - 1 - 1=(∑ j,(y j : ℝ)) - 2 by ring] at hb
    exact hb
noncomputable def b98 {n : ℕ} (p : unitInterval)
    (x y : Fin n → unitInterval) : Measure ((i : Fin n) → {j : Fin n // j ≠ i} → Bool × ℝ × ℝ) :=
  Measure.pi (c74 p x y)
lemma a24 {n : ℕ} (hn : 0 < n) (p : unitInterval) (hp : 0 < (p : ℝ))
    (x y : Fin n → unitInterval)
    (hpos : ∀ (i : Fin n) (j : {j : Fin n // j ≠ i}),0 < 1-(p : ℝ)*(x i : ℝ)*(y j : ℝ))
    {u ρ : ℝ} (hu : u < 1) (hρ : 0 < ρ) (hY : 2 < ∑ j,(y j : ℝ))
    (hC : (∑ j,(y j : ℝ))/((1-u)*((∑ j,(y j : ℝ))-2)) ≤ Real.exp (ρ^2/24))
    (k : ℕ) (hk : k ≤ n) (B : Finset (Fin n)) (hx : ∀ i ∉ B,(x i : ℝ) ≤ u)
    (h₁ : ρ*n/2 ≤ ((k-B.card : ℕ) : ℝ)) (h₂ : ρ*n/3 ≤ ((k-B.card : ℕ) : ℝ)-1) :
    b98 p x y
      (⋃ f : Fin (k+1) ↪ Fin n,
        c81 (fun i z=>b13 i (x i) y (z i)) f) ≤
      ENNReal.ofReal ((n : ℝ)*Real.exp (-(ρ^2*(n : ℝ)/24))):=by
  let : MeasurableSpace (Fin n):=⊤
  let : MeasurableSpace (Option (Fin n)):=⊤
  let Y:=∑ j,(y j : ℝ)
  let ν:=e62 y
  have : IsProbabilityMeasure ν:=b47 y (by linarith only [hY])
  have hpr (i : Fin n) (j : {j : Fin n // j ≠ i}) :
      IsProbabilityMeasure (c10 p (x i) (y j)) :=
    a5 p (x i) (y j) (hpos i j)
  have hr (i : Fin n) : IsProbabilityMeasure (c74 p x y i):=by
    unfold c74
    infer_instance
  have : IsProbabilityMeasure (b98 p x y):=by
    unfold b98
    infer_instance
  have hmeas (i : Fin n) : Measurable (b13 i (x i) y) :=
    a29 i (x i) y
  have hind : ProbabilityTheory.iIndepFun
      (fun i z=>b13 i (x i) y (z i)) (b98 p x y) :=
    ProbabilityTheory.iIndepFun_pi fun i=>(hmeas i).aemeasurable
  refine c34 hn k hk _ _ (fun i=>(hmeas i).comp (measurable_pi_apply i))
    hind B ν hρ (Real.one_le_exp (by positivity)) le_rfl h₁ h₂ ?_
  intro i hi j
  change b98 p x y
    (Function.eval i ⁻¹' {row | b13 i (x i) y row=some j}) ≤ _
  have hE : MeasurableSet {row | b13 i (x i) y row=some j} :=
    hmeas i (measurableSet_singleton _)
  unfold b98
  rw [(measurePreserving_eval (c74 p x y) i).measure_preimage hE.nullMeasurableSet]
  refine (a4 p hp x y i j (hpos i) hu (hx i hi) hY).trans ?_
  change _ ≤ ENNReal.ofReal _*e62 y {j}
  rw [d57,← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  change (y j : ℝ)/((1-u)*(Y-2)) ≤ _
  have hpY : 0 < Y:=by linarith only [hY]
  calc
    _=(Y/((1-u)*(Y-2)))*((y j : ℝ)/Y):=by field_simp
    _ ≤ _:=mul_le_mul_of_nonneg_right hC (div_nonneg (y j).2.1 hpY.le)
lemma d26 {n b : ℕ} {ρ : ℝ} (hρ : ρ ≤ 1)
    (hn : 12 ≤ ρ*n) (hb : (b : ℝ) ≤ ρ*n / 4) :
    let k:=⌈ρ*n⌉₊ - 1
    k ≤ n ∧ ρ*n/2 ≤ ((k-b : ℕ) : ℝ) ∧ ρ*n/3 ≤ ((k-b : ℕ) : ℝ)-1:=by
  let z:=⌈ρ*n⌉₊
  have hz : ρ*n ≤ (z : ℝ):=Nat.le_ceil _
  have hz₁ : 1 ≤ z:=by exact_mod_cast (show (1 : ℝ) ≤ z by linarith)
  have hz₂ : z ≤ n:=Nat.ceil_le.mpr (show ρ*(n : ℝ) ≤ n from
    mul_le_of_le_one_left (Nat.cast_nonneg n) hρ)
  have hzb : b ≤ z - 1:=by
    rw [Nat.le_sub_iff_add_le hz₁]
    exact_mod_cast (show (b : ℝ)+1 ≤ z by linarith)
  have hc : ((z-1-b : ℕ) : ℝ)=(z : ℝ)-1-b:=by
    rw [Nat.cast_sub hzb,Nat.cast_sub hz₁,Nat.cast_one]
  change z - 1 ≤ n ∧ _ ∧ _
  exact ⟨(Nat.sub_le _ _).trans hz₂,by rw [hc]; linarith,by rw [hc]; linarith⟩
lemma c86 {u Y ρ : ℝ} (hY : 2 < Y)
    (hu : u ≤ 1 - Real.exp (-(ρ^2/48))) (hY' : 2/Y ≤ 1 - Real.exp (-(ρ^2/48))) :
    Y/((1-u)*(Y-2)) ≤ Real.exp (ρ^2/24):=by
  have ha : 0 < Real.exp (-(ρ^2/48)):=Real.exp_pos _
  have hu' : 0 < 1-u:=by linarith
  have hYN : 0 < Y:=by linarith
  have hmul : Real.exp (-(ρ^2/48))*Real.exp (-(ρ^2/48)) ≤
      (1-u)*(1 - 2/Y):=mul_le_mul (by linarith) (by linarith)
      ha.le hu'.le
  have he : (1-u)*(Y-2)=((1-u)*(1-2/Y))*Y:=by field_simp
  apply (div_le_iff₀ (mul_pos hu' (by linarith))).2
  rw [he,← mul_assoc]
  refine le_mul_of_one_le_left hYN.le ?_
  calc
    1=Real.exp (ρ^2/24)*(Real.exp (-(ρ^2/48))*Real.exp (-(ρ^2/48))):=by
      rw [← Real.exp_add,← Real.exp_add,show ρ^2/24+(-(ρ^2/48)+-(ρ^2/48))=0 by ring,Real.exp_zero]
    _ ≤ _:=mul_le_mul_of_nonneg_left hmul (Real.exp_nonneg _)
lemma d73 {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    (p : ℕ → unitInterval) (hc : Tendsto (fun i=>(p i : ℝ)*(ns i : ℝ)) atTop atTop)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∀ᶠ i in atTop,∀ x y : Fin (ns i) → unitInterval,
      (∑ j,(x j : ℝ)) ≤ 3*(ns i : ℝ) / Real.sqrt ((p i : ℝ)*ns i) →
      (ns i : ℝ) / (6*Real.sqrt ((p i : ℝ)*ns i)) ≤ (∑ j,(y j : ℝ)) →
      (∀ (m : Fin (ns i)) (j : {j : Fin (ns i) // j ≠ m}),
         0 < 1 - (p i : ℝ)*(x m : ℝ)*(y j : ℝ)) →
      b98 (p i) x y
        (⋃ f : Fin (⌈ρ*(ns i : ℝ)⌉₊ - 1+1) ↪ Fin (ns i),
          c81 (fun m z=>b13 m (x m) y (z m)) f) ≤
        ENNReal.ofReal ((ns i : ℝ)*Real.exp (-(ρ^2*(ns i : ℝ)/24))):=by
  let a:=1 - Real.exp (-(ρ^2/48))
  have ha : 0 < a:=sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (neg_neg_of_pos (by positivity)))
  have hu:=(tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/4)).comp hc
  have hn : Tendsto (fun i=>(ns i : ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.comp hns
  have hs:=Real.tendsto_sqrt_atTop.comp hn
  filter_upwards [(tendsto_order.mp hu).2 a ha,
    (tendsto_order.mp hu).2 (ρ/12) (by positivity),
    (tendsto_atTop.mp hs) (max 18 (12/a)),
    (tendsto_atTop.mp (hn.const_mul_atTop hρ)) 12,
    (tendsto_atTop.mp hc) 1] with i hiu hiu' his hin hic x y hX hY hpos
  let n:=ns i
  let c : ℝ:=(p i : ℝ)*n
  let u:=c^(-(1/4 : ℝ))
  let B:=Finset.univ.filter fun m=>u < (x m : ℝ)
  let Y:=∑ j,(y j : ℝ)
  have hcp : 0 < c:=zero_lt_one.trans_le hic
  have hcn : c ≤ n:=mul_le_of_le_one_left (Nat.cast_nonneg n) (p i).2.2
  have hnp : 0 < (n : ℝ):=hcp.trans_le hcn
  have hp : 0 < (p i : ℝ):=(mul_pos_iff_of_pos_right hnp).mp hcp
  have hsY : Real.sqrt n / 6 ≤ Y:=by
    refine le_trans ?_ hY
    apply (le_div_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos_of_pos hcp))).mpr
    calc
      _=Real.sqrt n*Real.sqrt c:=by ring
      _ ≤ Real.sqrt n*Real.sqrt n :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcn) (Real.sqrt_nonneg _)
      _=_:=Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hY₂ : 2 < Y:=by
    have hh:=le_max_left (18 : ℝ) (12/a) |>.trans his
    change 18 ≤ Real.sqrt n at hh
    linarith
  have hYa : 2 / Y ≤ a:=by
    have hsn:=le_max_right (18 : ℝ) (12/a) |>.trans his
    change 12 / a ≤ Real.sqrt n at hsn
    have hh:=(div_le_iff₀ ha).mp hsn
    apply (div_le_iff₀ (by linarith : 0 < Y)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hsY ha.le]
  have hB : (B.card : ℝ) ≤ ρ*n/4:=by
    have h:=d11 x hcp hX
    change (B.card : ℝ) ≤ 3*n*u at h
    refine h.trans ?_
    change u < ρ / 12 at hiu'
    nlinarith [mul_le_mul_of_nonneg_left hiu'.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  obtain ⟨hk,h₁,h₂⟩:=d26 hρ'.le hin hB
  have hu₁ : u < 1:=by
    change u < a at hiu
    exact hiu.trans (by dsimp [a]; linarith [Real.exp_pos (-(ρ^2/48))])
  exact a24 (by exact_mod_cast hnp) (p i) hp x y hpos hu₁ hρ hY₂
    (c86 hY₂ hiu.le hYa) _ hk B
    (fun m hm=>le_of_not_gt fun hh=>hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)) h₁ h₂
lemma a64 {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    (dest : ι → Ω → Option ι) {z : Ω} (σ : Equiv.Perm ι) (hσ : σ.IsCycle)
    (hnext : ∀ i ∈ σ.support,dest i z=some (σ i)) (k : ℕ) (hk : k+1 ≤ σ.support.card) :
    z ∈ ⋃ f : Fin (k+1) ↪ ι,c81 dest f:=by
  obtain ⟨x,hx⟩:=hσ.nonempty_support
  let path : Fin (k+1) → ι:=fun i=>(σ ^ (i : ℕ)) x
  have hinj : Function.Injective path:=by
    intro i j he
    have hp : σ ^ (i : ℕ)=σ ^ (j : ℕ):=hσ.pow_eq_pow_iff.mpr
      ⟨x,Equiv.Perm.mem_support.mp hx,he⟩
    apply Fin.ext
    rw [pow_inj_mod] at hp
    rw [Nat.mod_eq_of_lt (i.isLt.trans_le (hk.trans_eq hσ.orderOf.symm)),
      Nat.mod_eq_of_lt (j.isLt.trans_le (hk.trans_eq hσ.orderOf.symm))] at hp
    exact hp
  refine Set.mem_iUnion.mpr ⟨⟨path,hinj⟩,?_⟩
  intro i
  have he : σ (path i.castSucc)=path i.succ:=by
    change σ ((σ ^ (i : ℕ)) x)=(σ ^ ((i : ℕ)+1)) x
    rw [pow_succ',Equiv.Perm.mul_apply]
  change dest (path i.castSucc) z=some (path i.succ)
  rw [← he]
  exact hnext _ (Equiv.Perm.pow_apply_mem_support.mpr hx)
lemma a92 {Ω : Type*} {n : ℕ} (ρ : ℝ) (hρ : 0 < ρ) (hn : 0 < n)
    (dest : Fin n → Ω → Option (Fin n)) :
    {z | ∃ σ : Equiv.Perm (Fin n),σ.IsCycle ∧ ρ*(n : ℝ) ≤ (σ.support.card : ℝ) ∧
       ∀ i ∈ σ.support,dest i z=some (σ i)} ⊆
      ⋃ f : Fin (⌈ρ*(n : ℝ)⌉₊-1+1) ↪ Fin n,c81 dest f:=by
  intro z hz
  obtain ⟨σ,hσ,hcard,hnext⟩:=hz
  have hceil : ⌈ρ*(n : ℝ)⌉₊ ≤ σ.support.card:=Nat.ceil_le.mpr hcard
  have h₀ : 1 ≤ ⌈ρ*(n : ℝ)⌉₊:=Nat.one_le_ceil_iff.mpr
    (mul_pos hρ (by exact_mod_cast hn))
  exact a64 dest σ hσ hnext _ (by omega)
lemma a33 {κ : Type*} [Fintype κ] (x : unitInterval)
    (y : κ → unitInterval) (row : κ → Bool × ℝ × ℝ) (j : κ)
    (hj : d59 x y row j) :
    e79 x y row=(row j).2.1 - (x : ℝ):=by
  classical
  let S:=e49 x y row
  have hm : (row j).2.1-(x : ℝ) ∈ S:=(c61 x y row _).2 ⟨j,hj.1,rfl⟩
  have hS : S.Nonempty:=⟨_,hm⟩
  change (if h : S.Nonempty then S.min' h else 0)=_
  rw [dif_pos hS]
  apply le_antisymm (Finset.min'_le _ _ hm)
  obtain ⟨l,hl,he⟩:=(c61 x y row _).mp (Finset.min'_mem S hS)
  exact he ▸ sub_le_sub_right (hj.2 _ hl) _
lemma a20 {n : ℕ} (i : Fin n) (x : unitInterval)
    (y : Fin n → unitInterval) (row : {j : Fin n // j ≠ i} → Bool × ℝ × ℝ)
    (hinj : Function.Injective fun j=>(row j).2.1) (j : {j : Fin n // j ≠ i})
    (hj : d59 x (fun l : {j : Fin n // j ≠ i}=>y l) row j) :
    b13 i x y row=some j.val:=by
  classical
  unfold b13
  split
  next h =>
    rw [a80 x _ row hinj h.choose_spec hj]
  next h=>exact (h ⟨j,hj⟩).elim
def d45 {n : ℕ} (z : d51 n) (M : Matching n)
    (i : Fin n) (j : {j : Fin n // j ≠ i}) : Bool × ℝ × ℝ :=
  z (i,M j)
lemma a79 {n : ℕ} (z : d51 n) (M : Matching n)
    (hX : ∀ m,Function.Injective fun w=>(z (m,w)).2.1)
    (hY : ∀ w,Function.Injective fun m=>(z (m,w)).2.2)
    (hcX : ∀ m,(z (m,M m)).2.1 ∈ Set.Icc 0 1)
    (hcY : ∀ m,(z (m,M m)).2.2 ∈ Set.Icc 0 1)
    (i j : Fin n) :
    c95 (c18 z).1 (c18 z).2 M i (M j) ↔
      z (i,M j) ∈ e24 (e97 (z (i,M i)).2.1)
        (e97 (z (j,M j)).2.2) Set.univ:=by
  have hx:=d39 (fun w=>(z (i,w)).2.1) (hX i) (M i) (M j)
  have hy:=d39 (fun m=>(z (m,M j)).2.2) (hY (M j)) i j
  simp only [c95,c18,e65,
    Equiv.symm_apply_apply,hx,hy,e24,Set.mem_prod,Set.mem_singleton_iff,
    Set.mem_univ,and_true,Set.mem_Iio,Set.mem_ofPred_eq,e19 (hcX i),
    e19 (hcY j)]
lemma a31 {W W' X X' c n a : ℝ} (hc : 0 < c) (hn : 0 < n)
    (hW : |W-c*X| ≤ (a/4)*n*Real.sqrt c)
    (hW' : |W'-c*X'| ≤ (a/4)*n*Real.sqrt c)
    (hX : X'-X ≤ (a/2)*n/Real.sqrt c) :
    W'/(n*Real.sqrt c) - W/(n*Real.sqrt c) ≤ a:=by
  have hs : 0 < Real.sqrt c:=Real.sqrt_pos.mpr hc
  have hh : c*(X'-X) ≤ (a/2)*n*Real.sqrt c:=by
    calc
      _ ≤ c*((a/2)*n/Real.sqrt c):=mul_le_mul_of_nonneg_left hX hc.le
      _=(Real.sqrt c)^2*((a/2)*n/Real.sqrt c):=by rw [Real.sq_sqrt hc.le]
      _=_:=by field_simp
  rw [← sub_div,div_le_iff₀ (mul_pos hn hs)]
  have hleft:=neg_le_of_abs_le hW
  have hright:=le_of_abs_le hW'
  linarith
lemma a78 {n : ℕ} (z : d51 n) (M : Matching n)
    (hX : ∀ m,Function.Injective fun w=>(z (m,w)).2.1)
    (hY : ∀ w,Function.Injective fun m=>(z (m,w)).2.2)
    (hcX : ∀ m,(z (m,M m)).2.1 ∈ Set.Icc 0 1)
    (hcY : ∀ m,(z (m,M m)).2.2 ∈ Set.Icc 0 1)
    {i j : Fin n}
    (h : d1 (c18 z).1 (c18 z).2 M i=some j) :
    ∃ hj : j ≠ i,d59 (e97 (z (i,M i)).2.1)
      (fun v : {v : Fin n // v ≠ i}=>e97 (z (v,M v)).2.2)
      (d45 z M i) ⟨j,hj⟩:=by
  obtain ⟨hcan,hbest⟩:=((c56 _ _ M i).2 j).mp h
  have hne : j ≠ i:=by rintro rfl; exact lt_irrefl _ hcan.2.1
  refine ⟨hne,(a79 z M hX hY hcX hcY i j).mp hcan,?_⟩
  intro l hl
  have hl':=(a79 z M hX hY hcX hcY i l).mpr hl
  have hle:=hbest (M l) hl'
  change (z (i,M j)).2.1 ≤ (z (i,M l)).2.1
  apply le_of_not_gt
  intro hlt
  exact (not_lt_of_ge hle) ((d39 _ (hX i) (M l) (M j)).mpr hlt)
lemma b0 {n : ℕ} (z : d51 n) (M : Matching n)
    (σ : Equiv.Perm (Fin n))
    (hX : ∀ m,Function.Injective fun w=>(z (m,w)).2.1)
    (hY : ∀ w,Function.Injective fun m=>(z (m,w)).2.2)
    (hcX : ∀ m,(z (m,M m)).2.1 ∈ Set.Icc 0 1)
    (hcY : ∀ m,(z (m,M m)).2.2 ∈ Set.Icc 0 1)
    (h : ∀ i ∈ σ.support,
       d1 (c18 z).1 (c18 z).2 M i=some (σ i)) :
    let x:=fun i=>e97 (z (i,M i)).2.1
    let y:=fun i=>e97 (z (i,M i)).2.2
    (∀ i ∈ σ.support,b13 i (x i) y (d45 z M i)=some (σ i)) ∧
      (∑ e ∈ (Matching.toPartialMatching (σ.trans M)).pairs,(z e).2.1) -
      (∑ e ∈ M.toPartialMatching.pairs,(z e).2.1) =
        ∑ i ∈ σ.support,e79 (x i) (fun j : {j : Fin n // j ≠ i}=>y j)
          (d45 z M i):=by
  let x:=fun i=>e97 (z (i,M i)).2.1
  let y:=fun i=>e97 (z (i,M i)).2.2
  have hm (i : Fin n) (hi : i ∈ σ.support) :
      ∃ hv : σ i ≠ i,d59 (x i)
        (fun j : {j : Fin n // j ≠ i}=>y j) (d45 z M i) ⟨σ i,hv⟩ :=
    a78 z M hX hY hcX hcY (h i hi)
  constructor
  · intro i hi
    obtain ⟨hv,hm⟩:=hm i hi
    exact a20 i (x i) y _ ((hX i).comp (M.injective.comp Subtype.val_injective))
      ⟨σ i,hv⟩ hm
  · simp only [Matching.toPartialMatching,Finset.sum_map,Function.Embedding.coeFn_mk,Equiv.trans_apply,
      ← Finset.sum_sub_distrib]
    calc
      _=∑ i ∈ σ.support,((z (i,M (σ i))).2.1 - (z (i,M i)).2.1):=by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        rw [Equiv.Perm.mem_support,not_ne_iff] at hi
        rw [hi,sub_self]
      _=_:=by
        apply Finset.sum_congr rfl
        intro i hi
        obtain ⟨hv,hm⟩:=hm i hi
        rw [a33 _ _ _ _ hm]
        change _=(z (i,M (σ i))).2.1 - ((x i : unitInterval) : ℝ)
        rw [show ((x i : unitInterval) : ℝ)=(z (i,M i)).2.1 from e19 (hcX i)]
lemma b75 {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (x : unitInterval) (y : κ → unitInterval) (row : κ → Bool × ℝ × ℝ) :
    e79 x (y ∘ e) (row ∘ e)=e79 x y row:=by
  classical
  have h : e49 x (y ∘ e) (row ∘ e)=e49 x y row:=by
    ext v
    rw [c61,c61]
    constructor
    · rintro ⟨j,hj,he⟩
      exact ⟨e j,hj,he⟩
    · rintro ⟨j,hj,he⟩
      obtain ⟨i,rfl⟩:=e.surjective j
      exact ⟨i,hj,he⟩
  unfold e79
  rw [h]
def d72 {n : ℕ} (i : Fin n) :
    (Finset.univ.erase i : Finset (Fin n)) ≃ {j : Fin n // j ≠ i} :=
  Equiv.subtypeEquivRight (fun j=>by simp)
lemma b16 {n : ℕ} (p : unitInterval) (x y : Fin n → unitInterval)
    (h : ∀ (i : Fin n) (j : {j : Fin n // j ≠ i}),0 < 1-(p : ℝ)*(x i : ℝ)*(y j : ℝ)) :
    MeasurePreserving (fun z (i : Fin n) (j : (Finset.univ.erase i : Finset (Fin n)))=>z i (d72 i j))
      (b98 p x y)
      (Measure.pi fun i : Fin n=>e83 p (x i) (fun j : (Finset.univ.erase i : Finset (Fin n))=>y j)):=by
  have hh (i : Fin n) (j : {j : Fin n // j ≠ i}) :
      IsProbabilityMeasure (c10 p (x i) (y j)) :=
    a5 p (x i) (y j) (h i j)
  have hh' (i : Fin n) (j : (Finset.univ.erase i : Finset (Fin n))) :
      IsProbabilityMeasure (c10 p (x i) (y j)):=hh i (d72 i j)
  have hi (i : Fin n) :
      IsProbabilityMeasure (e83 p (x i) (fun j : (Finset.univ.erase i : Finset (Fin n))=>y j)):=by
    unfold e83
    infer_instance
  unfold b98
  refine measurePreserving_pi _ _ (f:=fun (i : Fin n)
    (z : {j : Fin n // j ≠ i} → Bool × ℝ × ℝ) (j : (Finset.univ.erase i : Finset (Fin n))) =>
      z (d72 i j)) ?_
  intro i
  have he:=measurePreserving_piCongrLeft (α:=fun _ : (Finset.univ.erase i : Finset (Fin n)) =>
      Bool × ℝ × ℝ) (fun j=>c10 p (x i) (y j)) (d72 i).symm
  convert he using 1
  · funext z j
    exact (MeasurableEquiv.piCongrLeft_apply_apply
      (β:=fun _=>Bool × ℝ × ℝ) (d72 i).symm z (d72 i j)).symm.trans
        (by simp)
  · rfl
  · rfl
def b82 {n : ℕ} (x y : Fin n → unitInterval) (ρ t : ℝ) :
    Set ((i : Fin n) → {j : Fin n // j ≠ i} → Bool × ℝ × ℝ) :=
  {rows | ∃ S : Finset (Fin n),(S.card : ℝ) ≤ ρ*n ∧
    t ≤ ∑ i ∈ S,e79 (x i) (fun j : {j : Fin n // j ≠ i}=>y j) (rows i)}
lemma a42 (d : ℝ) (hd : 0 < d) :
    ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,∀ {n : ℕ},144 ≤ n → ∀ (p : unitInterval),0 < (p : ℝ) →
      ∀ (x y : Fin n → unitInterval),
      (∀ (i : Fin n) (j : {j : Fin n // j ≠ i}),0 < 1-(p : ℝ)*(x i : ℝ)*(y j : ℝ)) →
      (n : ℝ)/(6*Real.sqrt ((p : ℝ)*n)) ≤ ∑ j,(y j : ℝ) →
      b98 p x y
        (b82 x y ρ (d*n/Real.sqrt ((p : ℝ)*n))) ≤
      ENNReal.ofReal (((n : ℝ)+1)*Real.exp (-(d*n/96))):=by
  classical
  obtain ⟨R,hR,h⟩:=d42 d hd
  let ρ:=min R (1/2)
  have hρ : ρ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min hR (by norm_num),(min_le_right _ _).trans_lt (by norm_num)⟩
  refine ⟨ρ,hρ,?_⟩
  intro n hn p hp x y hpos hY
  let rowLaw:=Measure.pi fun i : Fin n=>e83 p (x i)
          (fun j : (Finset.univ.erase i : Finset (Fin n))=>y j)
  have hpr (i : Fin n) (j : (Finset.univ.erase i : Finset (Fin n))) :
      IsProbabilityMeasure (c10 p (x i) (y j)) :=
    a5 p (x i) (y j) (hpos i (d72 i j))
  have hrow (i : Fin n) :
      IsProbabilityMeasure (e83 p (x i) (fun j : (Finset.univ.erase i : Finset (Fin n))=>y j)):=by
    unfold e83
    infer_instance
  have : IsProbabilityMeasure rowLaw:=by unfold rowLaw; infer_instance
  let K (i : Fin n):=↥(Finset.univ.erase i : Finset (Fin n))
  let E:={rows : (i : Fin n) → K i → Bool × ℝ × ℝ |
      ∃ S : Finset (Fin n),(S.card : ℝ) ≤ R*n ∧ d*n/Real.sqrt ((p : ℝ)*n) ≤
        ∑ i ∈ S,e79 (x i) (fun j : (Finset.univ.erase i : Finset (Fin n))=>y j) (rows i)}
  have hE : MeasurableSet E:=by
    have hterm (i : Fin n) : Measurable (fun rows : (i : Fin n) → K i → Bool × ℝ × ℝ =>
        e79 (x i) (fun j : (Finset.univ.erase i : Finset (Fin n))=>y j) (rows i)) :=
      (b2 _ _).comp (measurable_pi_apply i)
    rw [show E=⋃ S : {S : Finset (Fin n) // (S.card : ℝ) ≤ R*n},
        {rows | d*n/Real.sqrt ((p : ℝ)*n) ≤
          ∑ i ∈ S.1,e79 (x i) (fun j : (Finset.univ.erase i : Finset (Fin n))=>y j) (rows i)}
        by ext rows; simp [E]]
    exact MeasurableSet.iUnion fun S=>measurableSet_le measurable_const
      (Finset.measurable_sum _ (fun i _=>hterm i))
  have hpE:=b16 p x y hpos
  refine (measure_mono (t:=(fun z i j=>z i (d72 i j)) ⁻¹' E) ?_).trans ?_
  · rintro z ⟨S,hS,hval⟩
    refine ⟨S,hS.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)),?_⟩
    refine hval.trans_eq (Finset.sum_congr rfl (fun i _=>?_))
    exact (b75 (d72 i) (x i) _ (z i)).symm
  · rw [hpE.measure_preimage hE.nullMeasurableSet]
    change rowLaw E ≤ _
    rw [← ENNReal.ofReal_toReal (measure_ne_top rowLaw E)]
    exact ENNReal.ofReal_le_ofReal (h hn p hp x y (fun i j hj=>hpos i (d72 i ⟨j,hj⟩)) hY)
def b83 {n : ℕ} (x y : Fin n → unitInterval) (t : ℝ) :
    Set ((i : Fin n) → {j : Fin n // j ≠ i} → Bool × ℝ × ℝ) :=
  {z | ∃ σ : Equiv.Perm (Fin n),σ.IsCycle ∧
    (∀ i ∈ σ.support,b13 i (x i) y (z i)=some (σ i)) ∧
    t ≤ ∑ i ∈ σ.support,e79 (x i) (fun j : {j : Fin n // j ≠ i}=>y j) (z i)}
lemma a39 {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    (p : ℕ → unitInterval) (hc : Tendsto (fun i=>(p i : ℝ)*(ns i : ℝ)) atTop atTop)
    (d : ℝ) (hd : 0 < d) :
    ∃ ρ > 0,∀ᶠ i in atTop,∀ x y : Fin (ns i) → unitInterval,
      (∑ j,(x j : ℝ)) ≤ 3*(ns i : ℝ) / Real.sqrt ((p i : ℝ)*ns i) →
      (ns i : ℝ) / (6*Real.sqrt ((p i : ℝ)*ns i)) ≤ (∑ j,(y j : ℝ)) →
      (∀ (m : Fin (ns i)) (j : {j : Fin (ns i) // j ≠ m}),
         0 < 1 - (p i : ℝ)*(x m : ℝ)*(y j : ℝ)) →
      b98 (p i) x y
        (b83 x y (d*ns i/Real.sqrt ((p i : ℝ)*ns i))) ≤
        ENNReal.ofReal ((ns i : ℝ)*Real.exp (-(ρ^2*(ns i : ℝ)/24))) +
          ENNReal.ofReal (((ns i : ℝ)+1)*Real.exp (-(d*(ns i : ℝ)/96))):=by
  obtain ⟨ρ,hρ,hsmall⟩:=a42 d hd
  refine ⟨ρ,hρ.1,?_⟩
  filter_upwards [d73 hns p hc hρ.1 hρ.2,(tendsto_atTop.mp hns) 144,
    (tendsto_atTop.mp hc) 1] with i hlong hni hci x y hX hY hpos
  let n:=ns i
  have hn : 0 < n:=by omega
  have hp : 0 < (p i : ℝ):=(mul_pos_iff_of_pos_right (Nat.cast_pos.mpr hn)).mp
    (zero_lt_one.trans_le hci)
  let t:=d*n/Real.sqrt ((p i : ℝ)*n)
  let B:=b82 x y ρ t
  let dest:=fun m (z : (i : Fin n) → {j : Fin n // j ≠ i} → Bool × ℝ × ℝ) =>
    b13 m (x m) y (z m)
  let A:=⋃ f : Fin (⌈ρ*(n : ℝ)⌉₊-1+1) ↪ Fin n,c81 dest f
  have hsub : b83 x y t ⊆ A ∪ B:=by
    rintro z ⟨σ,hσ,hnext,hsum⟩
    by_cases hlarge : ρ*(n : ℝ) ≤ (σ.support.card : ℝ)
    · exact Or.inl (a92 ρ hρ.1 hn dest ⟨σ,hσ,hlarge,hnext⟩)
    · exact Or.inr ⟨σ.support,(lt_of_not_ge hlarge).le,hsum⟩
  refine ((measure_mono hsub).trans (measure_union_le _ _)).trans ?_
  exact add_le_add (hlong x y hX hY hpos) (hsmall hni (p i) hp x y hpos hY)
noncomputable def b78 (n : ℕ) :
    (Σ i : Fin n,{j : Fin n // j ≠ i}) ≃ d30 n 0 :=
  Equiv.ofBijective (fun e=>f26 e.1 e.2 e.2.2.symm) (by
    constructor
    · rintro ⟨i,j,hj⟩ ⟨u,v,hv⟩ he
      have hr:=congrArg Subtype.val he
      simp only [f26,Prod.mk.injEq,Sum.inl.injEq] at hr
      obtain ⟨rfl,rfl⟩:=hr
      rfl
    · rintro ⟨⟨i | i,j | j⟩,he⟩
      · have hn : j ≠ i:=by
          rintro rfl
          exact he ⟨_,rfl⟩
        exact ⟨⟨i,j,hn⟩,rfl⟩
      · exact j.elim0
      · exact i.elim0
      · exact i.elim0)
noncomputable def c68 {n : ℕ} (off : d30 n 0 → Bool × ℝ × ℝ)
    (i : Fin n) (j : {j : Fin n // j ≠ i}) : Bool × ℝ × ℝ :=
  off (b78 n ⟨i,j⟩)
lemma b17 {n : ℕ} (p : unitInterval) (x y : Fin n → unitInterval)
    (hpos : ∀ (i : Fin n) (j : {j : Fin n // j ≠ i}),0 < 1-(p : ℝ)*(x i : ℝ)*(y j : ℝ)) :
    MeasurePreserving (@c68 n)
      (ProbabilityTheory.cond (Measure.pi fun _ : d30 n 0=>f24 p)
        (Set.univ.pi fun e=>d99 x y e.val))
      (b98 p x y):=by
  have:=b76
  have : IsProbabilityMeasure (f24 p):=by unfold f24; infer_instance
  rw [d16 (fun _ : d30 n 0=>f24 p)
    (fun e=>d99 x y e.val) (fun e=>a61 x y e.val)]
  let P (i : Fin n) (j : {j : Fin n // j ≠ i}):=c10 p (x i) (y j)
  have hP (i : Fin n) (j : {j : Fin n // j ≠ i}) : IsProbabilityMeasure (P i j) :=
    a5 p (x i) (y j) (hpos i j)
  let e:=b78 n
  have h₁:=measurePreserving_piCongrLeft (α:=fun _ : (Σ i : Fin n,{j : Fin n // j ≠ i}) =>
    Bool × ℝ × ℝ) (fun q=>P q.1 q.2) e.symm
  have h₂ : MeasurePreserving (MeasurableEquiv.piCurry
      (fun (i : Fin n) (_ : {j : Fin n // j ≠ i})=>Bool × ℝ × ℝ))
      (Measure.pi fun q : Σ i : Fin n,{j : Fin n // j ≠ i}=>P q.1 q.2)
      (b98 p x y):=by
    refine ⟨(MeasurableEquiv.piCurry _).measurable,?_⟩
    change _=Measure.pi (fun i : Fin n=>Measure.pi (fun j : {j : Fin n // j ≠ i}=>P i j))
    simpa only [Measure.infinitePi_eq_pi] using Measure.infinitePi_map_piCurry P
  have hEq (q : Σ i : Fin n,{j : Fin n // j ≠ i}) :
      ProbabilityTheory.cond (f24 p) (d99 x y (e q).val)=P q.1 q.2:=by
    rcases q with ⟨i,j,hj⟩
    simp [e,b78,Equiv.ofBijective,f26,d99,
      hj.symm,P,c10]
  convert h₂.comp h₁ using 1
  · funext z i j
    change z (e ⟨i,j⟩)=_
    have h:=(MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _=>Bool × ℝ × ℝ)
      e.symm z (e ⟨i,j⟩)).symm
    change z (e ⟨i,j⟩)=(MeasurableEquiv.piCongrLeft
      (fun _=>Bool × ℝ × ℝ) e.symm) z ⟨i,j⟩
    simpa using h
  · congr 1
    funext q
    simpa using hEq (e.symm q)
lemma a3 {n : ℕ} (x y : Fin n → unitInterval) (t : ℝ) :
    MeasurableSet (b83 x y t):=by
  let : MeasurableSpace (Option (Fin n)):=⊤
  let K (i : Fin n):={j : Fin n // j ≠ i}
  let E (σ : Equiv.Perm (Fin n)) :=
    {z : (i : Fin n) → K i → Bool × ℝ × ℝ |
      ∀ i ∈ σ.support,b13 i (x i) y (z i)=some (σ i)}
  let G (σ : Equiv.Perm (Fin n)) :=
    {z : (i : Fin n) → K i → Bool × ℝ × ℝ |
      t ≤ ∑ i ∈ σ.support,e79 (x i) (fun j : K i=>y j) (z i)}
  have hE (σ : Equiv.Perm (Fin n)) : MeasurableSet (E σ):=by
    rw [show E σ=⋂ i : Fin n,⋂ (_ : i ∈ σ.support),
        {z | b13 i (x i) y (z i)=some (σ i)} by ext z; simp [E]]
    exact MeasurableSet.iInter fun i=>MeasurableSet.iInter fun _ =>
      ((a29 i (x i) y).comp (measurable_pi_apply i))
        (measurableSet_singleton _)
  have hG (σ : Equiv.Perm (Fin n)) : MeasurableSet (G σ) :=
    measurableSet_le measurable_const (Finset.measurable_sum _ (fun i _ =>
      (b2 (x i) (fun j : K i=>y j)).comp (measurable_pi_apply i)))
  rw [show b83 x y t =
      ⋃ σ : {σ : Equiv.Perm (Fin n) // σ.IsCycle},E σ ∩ G σ by
    ext z
    simp only [b83,E,G,Set.mem_ofPred_eq,Set.mem_iUnion,
      Set.mem_inter_iff,Subtype.exists]
    exact ⟨fun ⟨σ,hσ,hE,hG⟩=>⟨σ,hσ,hE,hG⟩,fun ⟨σ,hσ,hE,hG⟩=>⟨σ,hσ,hE,hG⟩⟩]
  exact MeasurableSet.iUnion fun σ=>(hE σ).inter (hG σ)
lemma a27 {n : ℕ} (p : unitInterval) (x y : Fin n → unitInterval)
    (hpos : ∀ (i : Fin n) (j : {j : Fin n // j ≠ i}),0 < 1-(p : ℝ)*(x i : ℝ)*(y j : ℝ))
    (t : ℝ) (δ : ENNReal)
    (hδ : b98 p x y (b83 x y t) ≤ δ) :
    let μ:=Measure.pi fun _ : d30 n 0=>f24 p
    let E:=Set.univ.pi fun e=>d99 x y e.val
    μ (E ∩ c68 ⁻¹' b83 x y t) ≤ δ*μ E:=by
  have:=b76
  have : IsProbabilityMeasure (f24 p):=by unfold f24; infer_instance
  let μ:=Measure.pi fun _ : d30 n 0=>f24 p
  let E:=Set.univ.pi fun e : d30 n 0=>d99 x y e.val
  have hE : MeasurableSet E:=.univ_pi fun e=>a61 x y e.val
  change μ (E ∩ c68 ⁻¹' b83 x y t) ≤ δ*μ E
  rw [← ProbabilityTheory.cond_mul_eq_inter hE _ μ,
    (b17 p x y hpos).measure_preimage
      (a3 x y t).nullMeasurableSet]
  exact mul_le_mul' hδ le_rfl
lemma a26 {n : ℕ} (hn : 4 ≤ n) (p : unitInterval) (hp : 0 < (p : ℝ))
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B)
    (F : {M : PartialMatching n // M.pairs.card=n} → Set (d51 n))
    (δ : ENNReal)
    (hF : ∀ M,e45 n p (F M) ≤
      δ*c57 n 0 p (b94 B)) :
    e45 n p (⋃ M,F M) ≤
      δ*ENNReal.ofReal (b86*(n : ℝ)^2):=by
  classical
  obtain ⟨d,rfl⟩ : ∃ d,n=d+1:=⟨n-1,by omega⟩
  have : Finite (PartialMatching (d+1)):=(e66 (d+1) p 0).2.1
  let : Fintype (PartialMatching (d+1)):=Fintype.ofFinite _
  refine (measure_iUnion_fintype_le _ _).trans ?_
  refine (e90 p hp (d+1) d le_rfl Set.univ MeasurableSet.univ
    B hB (fun _ _=>trivial) F δ ?_).trans ?_
  · intro M
    rw [M.2,Nat.sub_self]
    exact hF M
  · rw [Set.univ_inter,Nat.sub_self,Nat.choose_zero_right,Nat.cast_one,one_pow,one_mul]
    have hlg:=b85 (m:=d+1) (n:=d+1) (by omega) (by omega)
      (p:=(p : ℝ)) ⟨hp,p.2.2⟩
    refine mul_le_mul' le_rfl ((mul_le_mul' le_rfl hlg).trans ?_)
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hN : 0 < ((d+1 : ℕ) : ℝ):=by positivity
    have hlog : Real.log ((d+1 : ℕ) : ℝ) ≤ ((d+1 : ℕ) : ℝ) :=
      (Real.log_le_sub_one_of_pos hN).trans (by linarith)
    have hA : 0 ≤ b86:=by unfold b86; positivity
    change ((d+1 : ℕ) : ℝ) *
      (b86*Real.log ((d+1 : ℕ) : ℝ)) ≤ _
    calc
      _ ≤ ((d+1 : ℕ) : ℝ)*(b86*((d+1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hA) hN.le
      _=_:=by ring
lemma a6 {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    (p : ℕ → unitInterval) {c : ℝ} (hc : 0 < c)
    (hp : ∀ᶠ i in atTop,0 < (p i : ℝ))
    (B : ∀ i,Set (ℝ × ℝ)) (hB : ∀ i,MeasurableSet (B i))
    (F : ∀ i,{M : PartialMatching (ns i) // M.pairs.card=ns i} → Set (d51 (ns i)))
    (hF : ∀ᶠ i in atTop,∀ M : {M : PartialMatching (ns i) // M.pairs.card=ns i},
      e45 (ns i) (p i) (F i M) ≤
        ENNReal.ofReal (Real.exp (-c*ns i)) *
          c57 (ns i) 0 (p i) (b94 (B i))) :
    Tendsto (fun i=>e45 (ns i) (p i) (⋃ M,F i M)) atTop (𝓝 0):=by
  have hlim : Tendsto (fun i=>ENNReal.ofReal (b86 *
      ((ns i : ℝ)^2*Real.exp (-c*ns i)))) atTop (𝓝 0):=by
    simpa using ENNReal.tendsto_ofReal (((a35 c hc 2).comp hns).const_mul
      b86)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _=>bot_le) ?_
  filter_upwards [hp,hF,(tendsto_atTop.mp hns) 4] with i hpi hFi hni
  refine (a26 hni (p i) hpi (B i) (hB i) (F i) _ hFi).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  congr 1
  ring
noncomputable def f30 {n : ℕ} (p : unitInterval) (ω : Profile n × Admissibility n)
    (M : PartialMatching n) : ℝ :=
  (totalWifeRank ω.1 ω.2 M : ℝ) / Real.sqrt ((p : ℝ)*(n : ℝ)^3)
lemma d65 {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    (p : ℕ → unitInterval) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ i in atTop,(9/4 : ℝ)*(1+δ)*(Real.log (ns i))^2 ≤ (p i : ℝ)*(ns i : ℝ)) :
    Tendsto (fun i=>(p i : ℝ)*(ns i : ℝ)) atTop atTop:=by
  have hl:=Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hns)
  refine tendsto_atTop_mono' _ h ?_
  exact (((tendsto_pow_atTop (two_ne_zero)).comp hl).const_mul_atTop
    (by positivity : (0 : ℝ) < (9/4)*(1+δ))).congr fun i=>by simp [mul_assoc]
lemma a73 {n : ℕ} (M : PartialMatching n) (hM : M.pairs.card=n) :
    ∃ N : Matching n,N.toPartialMatching=M:=by
  classical
  have hmen : M.pairs.image Prod.fst=Finset.univ:=by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn M.left_inj,hM,Fintype.card_fin]
  have hW (m : Fin n) : ∃ w,(m,w) ∈ M.pairs:=by
    have hm : m ∈ M.pairs.image Prod.fst:=hmen ▸ Finset.mem_univ m
    obtain ⟨⟨u,w⟩,hw,he⟩:=Finset.mem_image.mp hm
    exact ⟨w,he ▸ hw⟩
  choose f hf using hW
  have hfi : Function.Injective f:=fun u v huv=>congrArg Prod.fst (M.right_inj (hf u) (hf v) huv)
  let N : Matching n:=Equiv.ofBijective f ⟨hfi,Finite.surjective_of_injective hfi⟩
  refine ⟨N,?_⟩
  apply PartialMatching.ext
  ext ⟨m,w⟩
  rw [mem_toPartialMatching_pairs]
  exact ⟨fun h=>h ▸ hf m,fun h=>congrArg Prod.snd (M.left_inj (hf m) h rfl)⟩
def d82 {n : ℕ} (p : unitInterval) (a : ℝ) : Set (Profile n × Admissibility n) :=
  {ω | ∃ M N : Matching n,IsPartialStable ω.1 ω.2 M.toPartialMatching ∧
    f30 p ω M.toPartialMatching ≤ 2 ∧ e57 ω.1 ω.2 M N ∧
    a < f30 p ω N.toPartialMatching - f30 p ω M.toPartialMatching}
def c96 : Prop :=
  ∀ {ns : ℕ → ℕ},Tendsto ns atTop atTop → ∀ (p : ℕ → unitInterval) (δ : ℝ),0 < δ →
    (∀ᶠ i in atTop,(9/4 : ℝ)*(1+δ)*(Real.log (ns i))^2 ≤ (p i : ℝ)*(ns i : ℝ)) →
    ∀ a > 0,Tendsto (fun i=>marketLaw (ns i) (p i) (d82 (p i) a)) atTop (𝓝 0)
lemma a47 {Ω : Type*} [MeasurableSpace Ω]
    (x y : Ω → ℝ) (z : Ω → Bool × ℝ × ℝ) (hx : Measurable x) (hy : Measurable y)
    (hz : Measurable z) :
    MeasurableSet {w | z w ∈ e24 (e97 (x w))
      (e97 (y w)) Set.univ}:=by
  have h₁ : MeasurableSet {w | (z w).1=true}:=hz.fst (measurableSet_singleton true)
  have h₂:=measurableSet_lt (b52.comp hx) hz.snd.fst
  have h₃:=measurableSet_lt hz.snd.snd (b52.comp hy)
  convert h₁.inter (h₂.inter h₃) using 1
  ext w
  simp [e24]
lemma a15 {Ω κ : Type*} [MeasurableSpace Ω] [Countable κ]
    (x : Ω → ℝ) (y : κ → Ω → ℝ) (z : κ → Ω → Bool × ℝ × ℝ)
    (hx : Measurable x) (hy : ∀ l,Measurable (y l)) (hz : ∀ l,Measurable (z l)) (j : κ) :
    MeasurableSet {w | d59 (e97 (x w))
      (fun l=>e97 (y l w)) (fun l=>z l w) j}:=by
  let A (l : κ):={w | z l w ∈ e24 (e97 (x w))
    (e97 (y l w)) Set.univ}
  let B (l : κ):={w | (z j w).2.1 ≤ (z l w).2.1}
  have hA (l : κ) : MeasurableSet (A l):=a47 _ _ _ hx (hy l) (hz l)
  have hB (l : κ) : MeasurableSet (B l):=measurableSet_le (hz j).snd.fst (hz l).snd.fst
  convert (hA j).inter (MeasurableSet.iInter fun l=>(hA l).compl.union (hB l)) using 1
  ext w
  simp [d59,A,B,imp_iff_not_or]
lemma a14 {Ω κ : Type*} [MeasurableSpace Ω] [Countable κ]
    (z : κ → Ω → ℝ) (hz : ∀ l,Measurable (z l)) :
    MeasurableSet {w | Function.Injective (fun l=>z l w)}:=by
  classical
  convert MeasurableSet.iInter (fun j=>MeasurableSet.iInter (fun l =>
    (measurableSet_eq_fun (hz j) (hz l)).compl.union
      (show MeasurableSet {_w : Ω | j=l} by exact MeasurableSet.const _))) using 1
  ext w
  simp [Function.Injective,imp_iff_not_or]
def e91 {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : σ.support) :
    {j : Fin n // j ≠ i.val} :=
  ⟨σ i.val,Equiv.Perm.mem_support.mp i.property⟩
def d28 {n : ℕ} (t : ℝ) : Set (b56 n 0) :=
  {z | (∀ i,z.1.1 i ∈ Set.Icc 0 1 ∧ z.1.2 i ∈ Set.Icc 0 1) ∧
    ∃ σ : Equiv.Perm (Fin n),σ.IsCycle ∧
      (∀ i : σ.support,Function.Injective (fun j=>(c68 z.2.2 i j).2.1) ∧
        d59 (e97 (z.1.1 i)) (fun j : {j : Fin n // j ≠ i.val}=>e97 (z.1.2 j))
          (c68 z.2.2 i) (e91 σ i)) ∧
      t ≤ ∑ i ∈ σ.support.attach,((c68 z.2.2 i (e91 σ i)).2.1 -
        (e97 (z.1.1 i) : ℝ))}
lemma a16 {n : ℕ} (t : ℝ) :
    MeasurableSet (d28 (n:=n) t):=by
  classical
  let Z:=b56 n 0
  have hx (i : Fin n) : Measurable (fun z : Z=>z.1.1 i):=by fun_prop
  have hy (i : Fin n) : Measurable (fun z : Z=>z.1.2 i):=by fun_prop
  have hr (i : Fin n) (j : {j : Fin n // j ≠ i}) :
      Measurable (fun z : Z=>c68 z.2.2 i j):=by
    unfold c68
    fun_prop
  let U:=⋂ i : Fin n,(fun z : Z=>z.1.1 i) ⁻¹' Set.Icc 0 1 ∩
    (fun z : Z=>z.1.2 i) ⁻¹' Set.Icc 0 1
  let V (σ : Equiv.Perm (Fin n)) (i : σ.support) :=
    {z : Z | Function.Injective (fun j=>(c68 z.2.2 i j).2.1) ∧
      d59 (e97 (z.1.1 i)) (fun j : {j : Fin n // j ≠ i.val}=>e97 (z.1.2 j))
        (c68 z.2.2 i) (e91 σ i)}
  let W (σ : Equiv.Perm (Fin n)) :=
    {z : Z | t ≤ ∑ i ∈ σ.support.attach,((c68 z.2.2 i (e91 σ i)).2.1 -
      (e97 (z.1.1 i) : ℝ))}
  have hU : MeasurableSet U:=.iInter fun i=>((hx i) measurableSet_Icc).inter ((hy i) measurableSet_Icc)
  have hV (σ : Equiv.Perm (Fin n)) (i : σ.support) : MeasurableSet (V σ i) :=
    (a14 _ (fun j=>(hr i j).snd.fst)).inter
      (a15 _ _ _ (hx i) (fun j : {j : Fin n // j ≠ i.val}=>hy j) (hr i) (e91 σ i))
  have hW (σ : Equiv.Perm (Fin n)) : MeasurableSet (W σ) :=
    measurableSet_le measurable_const (Finset.measurable_sum _ (fun i _ =>
      (hr i (e91 σ i)).snd.fst.sub (b52.comp (hx i))))
  rw [show d28 (n:=n) t =
      U ∩ ⋃ σ : {σ : Equiv.Perm (Fin n) // σ.IsCycle},(⋂ i,V σ.val i) ∩ W σ.val by
    ext z
    simp only [d28,U,V,W,Set.mem_ofPred_eq,Set.mem_inter_iff,
      Set.mem_iInter,Set.mem_preimage,Set.mem_iUnion,Subtype.exists]
    exact and_congr_right fun _ =>
      ⟨fun ⟨σ,hσ,hm,hsum⟩=>⟨σ,hσ,hm,hsum⟩,
        fun ⟨σ,hσ,hm,hsum⟩=>⟨σ,hσ,hm,hsum⟩⟩]
  exact hU.inter (MeasurableSet.iUnion fun σ =>
    (MeasurableSet.iInter (hV σ.val)).inter (hW σ.val))
lemma a69 {n : ℕ} (xy : (Fin n → ℝ) × (Fin n → ℝ))
    (t : ℝ) (a : Fin n → Bool) :
    {off | (xy,(a,off)) ∈ d28 t} ⊆
      c68 ⁻¹' b83 (e97 ∘ xy.1)
        (e97 ∘ xy.2) t:=by
  rintro off ⟨_,σ,hσ,hmin,ht⟩
  let x:=e97 ∘ xy.1
  let y:=e97 ∘ xy.2
  let row:=c68 off
  refine ⟨σ,hσ,fun i hi=>?_,?_⟩
  · exact a20 i (x i) y (row i) (hmin ⟨i,hi⟩).1
      (e91 σ ⟨i,hi⟩) (hmin ⟨i,hi⟩).2
  · change t ≤ ∑ i ∈ σ.support,e79 (x i) (fun j : {j : Fin n // j ≠ i}=>y j) (row i)
    rw [← Finset.sum_attach]
    refine ht.trans_eq (Finset.sum_congr rfl fun i _=>?_)
    exact (a33 _ _ _ _ (hmin i).2).symm
def c26 (n : ℕ) (p : unitInterval) : Set (ℝ × ℝ) :=
  {xy | xy.1 ≤ 3*(n : ℝ)/Real.sqrt ((p : ℝ)*n) ∧
    (n : ℝ)/(6*Real.sqrt ((p : ℝ)*n)) ≤ xy.2}
lemma a8 (n : ℕ) (p : unitInterval) :
    MeasurableSet (c26 n p) :=
  (measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_le measurable_const measurable_snd)
lemma a13 {n : ℕ} (p : unitInterval)
    (xy : (Fin n → ℝ) × (Fin n → ℝ)) (hxy : (∑ i,xy.1 i,∑ i,xy.2 i) ∈ c26 n p)
    (t : ℝ) (δ : ENNReal)
    (hδ : ∀ x y : Fin n → unitInterval,
      (∑ i,(x i : ℝ),∑ i,(y i : ℝ)) ∈ c26 n p →
      (∀ i (j : {j : Fin n // j ≠ i}),0 < 1-(p : ℝ)*(x i : ℝ)*(y j : ℝ)) →
      b98 p x y (b83 x y t) ≤ δ) :
    let μ:=Measure.pi fun _ : d30 n 0=>f24 p
    let E:=Set.univ.pi fun e : d30 n 0 =>
      d99 (e97 ∘ xy.1) (e97 ∘ xy.2) e.val
    μ ({off | (xy,((fun _=>true),off)) ∈ d28 t} ∩ E) ≤ δ*μ E:=by
  classical
  have:=b76
  have : IsProbabilityMeasure (f24 p):=by unfold f24; infer_instance
  let x:=e97 ∘ xy.1
  let y:=e97 ∘ xy.2
  let μ:=Measure.pi fun _ : d30 n 0=>f24 p
  let E:=Set.univ.pi fun e : d30 n 0=>d99 x y e.val
  let D:={off | (xy,((fun _=>true),off)) ∈ d28 t}
  change μ (D ∩ E) ≤ δ*μ E
  by_cases hU : ∀ i,xy.1 i ∈ Set.Icc 0 1 ∧ xy.2 i ∈ Set.Icc 0 1
  · by_cases hpos : ∀ i (j : {j : Fin n // j ≠ i}),0 < 1-(p : ℝ)*(x i : ℝ)*(y j : ℝ)
    · have hX : ∑ i,(x i : ℝ)=∑ i,xy.1 i :=
        Finset.sum_congr rfl fun i _=>e19 (hU i).1
      have hY : ∑ i,(y i : ℝ)=∑ i,xy.2 i :=
        Finset.sum_congr rfl fun i _=>e19 (hU i).2
      have hreg : (∑ i,(x i : ℝ),∑ i,(y i : ℝ)) ∈ c26 n p:=by
        rwa [hX,hY]
      rw [Set.inter_comm D E]
      exact (measure_mono (Set.inter_subset_inter_right E
        (a69 xy t (fun _=>true)))).trans
          (a27 p x y hpos t δ (hδ x y hreg hpos))
    · push Not at hpos
      obtain ⟨i,j,hj⟩:=hpos
      let e : d30 n 0:=f26 i j j.property.symm
      have he : f24 p (d99 x y e.val)=0:=by
        simp only [e,f26,d99,j.property.symm,if_false,
          c16,d88]
        exact ENNReal.ofReal_eq_zero.mpr hj
      have hE : μ E=0:=by
        dsimp [μ,E]
        rw [Measure.pi_pi]
        exact Finset.prod_eq_zero (Finset.mem_univ e) he
      rw [measure_mono_null Set.inter_subset_right hE]
      exact bot_le
  · have hD : D=∅:=Set.eq_empty_iff_forall_notMem.mpr (fun _ h=>hU h.1)
    simp [hD]
def e12 {n : ℕ} (M : Matching n) (z : d51 n) :
    b56 n 0 :=
  let f:=(Equiv.sumEmpty (Fin n) (Fin 0))
  a96 (fun e=>z (f e.1,M (f e.2)))
lemma c13 {n : ℕ} (p : unitInterval) (M : Matching n) :
    MeasurePreserving (e12 M) (e45 n p) (c57 n 0 p):=by
  have:=b76
  have : IsProbabilityMeasure (f24 p):=by unfold f24; infer_instance
  let f:=Equiv.sumEmpty (Fin n) (Fin 0)
  let e:=f.prodCongr (f.trans M)
  have hG : MeasurePreserving (fun (z : d51 n) (i : d89 n 0) =>
      z (f i.1,M (f i.2)))
      (e45 n p) (Measure.pi fun _ : d89 n 0=>f24 p):=by
    unfold e45
    convert measurePreserving_piCongrLeft (α:=fun _ : d89 n 0=>Bool × ℝ × ℝ)
      (fun _=>f24 p) e.symm using 1
    funext z i
    have he:=(MeasurableEquiv.piCongrLeft_apply_apply
      (β:=fun _=>Bool × ℝ × ℝ) e.symm z (e i)).symm
    rw [Equiv.symm_apply_apply] at he
    exact he
  exact (a11 n 0 p).comp hG
lemma b21 {n : ℕ} (M : Matching n) (B : Set (ℝ × ℝ))
    (z : d51 n)
    (hX : ∀ m,Function.Injective fun w=>(z (m,w)).2.1)
    (hY : ∀ w,Function.Injective fun m=>(z (m,w)).2.2)
    (hx : ∀ m w,(z (m,w)).2.1 ∈ Set.Icc 0 1)
    (hy : ∀ w m,(z (m,w)).2.2 ∈ Set.Icc 0 1)
    (h : z ∈ e13 M.toPartialMatching B) :
    e12 M z ∈ b94 B:=by
  let f:=(Equiv.sumEmpty (Fin n) (Fin 0)).symm
  let g:=M.symm.trans f
  have hl (a b : Fin n) : (a,b) ∈ M.toPartialMatching.pairs ↔
      ∃ i,f a=.inl i ∧ g b=.inl i:=by
    change (a,b) ∈ M.toPartialMatching.pairs ↔
      ∃ i,Sum.inl a=Sum.inl i ∧ Sum.inl (M.symm b)=Sum.inl i
    rw [mem_toPartialMatching_pairs]
    simp only [Sum.inl.injEq,exists_eq_left']
    exact ⟨fun he=>M.symm_apply_eq.mpr he.symm,fun he=>M.symm_apply_eq.mp he |>.symm⟩
  exact a68 M.toPartialMatching f g hl B z hX hY hx hy h
lemma b55 {n : ℕ} (M : Matching n) (z : d51 n) :
    c68 (e12 M z).2.2=d45 z M:=by
  funext i j
  rfl
lemma a76 {n : ℕ} (M N : Matching n) (z : d51 n)
    (hX : ∀ m,Function.Injective fun w=>(z (m,w)).2.1)
    (hY : ∀ w,Function.Injective fun m=>(z (m,w)).2.2)
    (hx : ∀ m w,(z (m,w)).2.1 ∈ Set.Icc 0 1)
    (hy : ∀ w m,(z (m,w)).2.2 ∈ Set.Icc 0 1)
    (hrot : e57 (c18 z).1 (c18 z).2 M N)
    {t : ℝ} (ht : t ≤ (∑ e ∈ N.toPartialMatching.pairs,(z e).2.1) -
      (∑ e ∈ M.toPartialMatching.pairs,(z e).2.1)) :
    e12 M z ∈ d28 t:=by
  obtain ⟨σ,hσ,_,hn,rfl⟩:=hrot
  let x:=fun i=>e97 (z (i,M i)).2.1
  let y:=fun i=>e97 (z (i,M i)).2.2
  have hσnext (i : Fin n) (hi : i ∈ σ.support) :
      d1 (c18 z).1 (c18 z).2 M i =
        some (σ i):=hn i (Equiv.Perm.mem_support.mp hi)
  have hm (i : σ.support) : d59 (x i)
      (fun j : {j : Fin n // j ≠ i.val}=>y j) (d45 z M i) (e91 σ i):=by
    obtain ⟨hne,hi⟩:=a78 z M hX hY (fun m=>hx m (M m))
      (fun m=>hy (M m) m) (hσnext i i.property)
    exact hi
  have hgap:=(b0 z M σ hX hY
    (fun m=>hx m (M m)) (fun m=>hy (M m) m) hσnext).2
  rw [hgap,← Finset.sum_attach] at ht
  simp only [Set.mem_ofPred_eq,d28,b55]
  refine ⟨fun i=>⟨hx i (M i),hy (M i) i⟩,σ,hσ,fun i=>⟨
    (hX i).comp (M.injective.comp Subtype.val_injective),hm i⟩,?_⟩
  exact ht.trans_eq (Finset.sum_congr rfl fun i _=>a33 _ _ _ _ (hm i))
lemma a18 {n : ℕ} :
    Function.Injective (@Matching.toPartialMatching n):=by
  intro M N h
  ext i
  have hi : (i,M i) ∈ N.toPartialMatching.pairs:=h ▸
    (mem_toPartialMatching_pairs M i (M i)).mpr rfl
  exact congrArg Fin.val ((mem_toPartialMatching_pairs N i (M i)).mp hi).symm
def e5 {n : ℕ} (p : unitInterval) (d : ℝ) (U : PartialMatching n) :
    Set (d51 n) :=
  {z | z ∈ e13 U (c26 n p) ∧
    ∃ M N : Matching n,M.toPartialMatching=U ∧
      e57 (c18 z).1 (c18 z).2 M N ∧
      d*(n : ℝ)/Real.sqrt ((p : ℝ)*n) ≤
        (∑ e ∈ N.toPartialMatching.pairs,(z e).2.1) - ∑ e ∈ U.pairs,(z e).2.1}
lemma a30 {n : ℕ} (p : unitInterval) (d : ℝ)
    (U : PartialMatching n) (hU : U.pairs.card=n) (Δ : ENNReal) (hΔ : Δ ≠ ⊤)
    (hδ : ∀ x y : Fin n → unitInterval,
      (∑ i,(x i : ℝ),∑ i,(y i : ℝ)) ∈ c26 n p →
      (∀ i (j : {j : Fin n // j ≠ i}),0 < 1-(p : ℝ)*(x i : ℝ)*(y j : ℝ)) →
      b98 p x y
        (b83 x y (d*n/Real.sqrt ((p : ℝ)*n))) ≤ Δ) :
    e45 n p (e5 p d U) ≤
      Δ*c57 n 0 p (b94 (c26 n p)):=by
  obtain ⟨M,hM⟩:=a73 U hU
  let B:=c26 n p
  let t:=d*(n : ℝ)/Real.sqrt ((p : ℝ)*n)
  have hB:=a8 n p
  have hS:=(a7 (m:=n) (u:=0) hB).inter
    (a16 t)
  refine le_trans ?_ (b91 p B hB (d28 t)
    (a16 t) Δ hΔ
    (fun xy hxy=>a13 p xy hxy t Δ hδ))
  rw [← (c13 p M).measure_preimage hS.nullMeasurableSet]
  apply measure_mono_ae
  filter_upwards [b65 n p] with z hz hbad
  rcases hbad with ⟨hst,M',N,hM',hrot,ht⟩
  have he : M'=M:=a18 (hM'.trans hM.symm)
  subst M'
  rw [← hM] at hst ht
  exact ⟨b21 M B z hz.1.1 hz.2.1 hz.1.2 hz.2.2 hst,
    a76 M N z hz.1.1 hz.2.1 hz.1.2 hz.2.2 hrot ht⟩
lemma b59 {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    (p : ℕ → unitInterval) (hc : Tendsto (fun i=>(p i : ℝ)*(ns i : ℝ)) atTop atTop)
    (d : ℝ) (hd : 0 < d) :
    ∃ γ > 0,∀ᶠ i in atTop,∀ x y : Fin (ns i) → unitInterval,
      (∑ j,(x j : ℝ),∑ j,(y j : ℝ)) ∈ c26 (ns i) (p i) →
      (∀ m (j : {j : Fin (ns i) // j ≠ m}),0 < 1-(p i : ℝ)*(x m : ℝ)*(y j : ℝ)) →
      b98 (p i) x y
        (b83 x y (d*ns i/Real.sqrt ((p i : ℝ)*ns i))) ≤
          ENNReal.ofReal (Real.exp (-γ*(ns i : ℝ))):=by
  obtain ⟨ρ,hρ,h⟩:=a39 hns p hc d hd
  let α : ℝ:=ρ^2/24
  let β : ℝ:=d/96
  let γ:=min α β / 2
  have hγ : 0 < γ:=half_pos (lt_min (by dsimp [α]; positivity) (by dsimp [β]; positivity))
  have hγeq : 2*γ=min α β:=by dsimp [γ]; ring
  have hα : 0 < α-γ:=by linarith [min_le_left α β]
  have hβ : 0 < β-γ:=by linarith [min_le_right α β]
  have h1 : Tendsto (fun i=>(ns i : ℝ)*Real.exp (-(α-γ)*(ns i : ℝ))) atTop (𝓝 0):=by
    simpa [Function.comp_def] using (a35 (α-γ) hα 1).comp hns
  have h2 : Tendsto (fun i=>((ns i : ℝ)+1)*Real.exp (-(β-γ)*(ns i : ℝ))) atTop (𝓝 0):=by
    have h':=((a35 (β-γ) hβ 1).comp hns).add
      ((a35 (β-γ) hβ 0).comp hns)
    simpa [add_mul,Function.comp_def] using h'
  have h3 : ∀ᶠ i in atTop,(ns i : ℝ)*Real.exp (-(α-γ)*(ns i : ℝ)) +
      ((ns i : ℝ)+1)*Real.exp (-(β-γ)*(ns i : ℝ)) ≤ 1:=by
    exact ((tendsto_order.mp (h1.add h2)).2 1 (by norm_num)).mono fun i hi=>hi.le
  refine ⟨γ,hγ,?_⟩
  filter_upwards [h,h3] with i hi hsum x y hxy hpos
  refine (hi x y hxy.1 hxy.2 hpos).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [show -(ρ^2*(ns i : ℝ)/24)=-α*(ns i : ℝ) by dsimp [α]; ring,
    show -(d*(ns i : ℝ)/96)=-β*(ns i : ℝ) by dsimp [β]; ring]
  calc
    _=((ns i : ℝ)*Real.exp (-(α-γ)*(ns i : ℝ)) +
        ((ns i : ℝ)+1)*Real.exp (-(β-γ)*(ns i : ℝ)))*Real.exp (-γ*(ns i : ℝ)):=by
      have he (b : ℝ) : Real.exp (-b*(ns i : ℝ)) =
          Real.exp (-(b-γ)*(ns i : ℝ))*Real.exp (-γ*(ns i : ℝ)):=by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [he α,he β]
      ring
    _ ≤ _:=by simpa using mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le
lemma a95 {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    (p : ℕ → unitInterval) (hc : Tendsto (fun i=>(p i : ℝ)*(ns i : ℝ)) atTop atTop)
    (d : ℝ) (hd : 0 < d) :
    Tendsto (fun i=>e45 (ns i) (p i)
      (⋃ U : {U : PartialMatching (ns i) // U.pairs.card=ns i},e5 (p i) d U.val))
      atTop (𝓝 0):=by
  obtain ⟨γ,hγ,hrow⟩:=b59 hns p hc d hd
  have hp : ∀ᶠ i in atTop,0 < (p i : ℝ):=by
    filter_upwards [hc.eventually_ge_atTop (1 : ℝ)] with i hi
    exact pos_of_mul_pos_left (zero_lt_one.trans_le hi) (Nat.cast_nonneg _)
  apply a6 hns p hγ hp
    (fun i=>c26 (ns i) (p i)) (fun i=>a8 _ _)
  filter_upwards [hrow] with i hi U
  exact a30 (p i) d U.val U.property _ ENNReal.ofReal_ne_top hi
def c30 {n : ℕ} (p : unitInterval) (a : ℝ) : Set (d51 n) :=
  {z | ∃ M : PartialMatching n,IsPartialStable (c18 z).1
    (c18 z).2 M ∧
    (a*((n : ℝ)*Real.sqrt ((p : ℝ)*n)) ≤
      |(totalWifeRank (c18 z).1 (c18 z).2 M : ℝ) -
        (p : ℝ)*M.pairs.card*∑ e ∈ M.pairs,(z e).2.1| ∨
    a*((n : ℝ)*Real.sqrt ((p : ℝ)*n)) ≤
      |(totalHusbandRank (c18 z).1 (c18 z).2 M : ℝ) -
        (p : ℝ)*M.pairs.card*∑ e ∈ M.pairs,(z e).2.2|)}
def c46 {n : ℕ} (p : unitInterval) (a : ℝ) : Set (d51 n) :=
  {z | ∃ M : PartialMatching n,IsPartialStable (c18 z).1
    (c18 z).2 M ∧ M.pairs.card=n ∧
    ¬ (0 < ∑ e ∈ M.pairs,(z e).2.1 ∧ 0 < ∑ e ∈ M.pairs,(z e).2.2 ∧
      |(totalWifeRank (c18 z).1 (c18 z).2 M : ℝ) /
        ((p : ℝ)*n*∑ e ∈ M.pairs,(z e).2.1) - 1| ≤ a ∧
      |(totalHusbandRank (c18 z).1 (c18 z).2 M : ℝ) /
        ((p : ℝ)*n*∑ e ∈ M.pairs,(z e).2.2) - 1| ≤ a ∧
      |(p : ℝ)*(∑ e ∈ M.pairs,(z e).2.1)*(∑ e ∈ M.pairs,(z e).2.2)/n - 1| ≤ a)}
lemma b92 {n : ℕ} (M : Matching n) : M.toPartialMatching.pairs.card=n:=by
  simp [Matching.toPartialMatching]
lemma a46 {n : ℕ} (hn : 0 < n) (p : unitInterval) (hp : 0 < (p : ℝ))
    (z : d51 n) (M : Matching n)
    (hM : IsPartialStable (c18 z).1 (c18 z).2 M.toPartialMatching)
    (hq : f30 p (c18 z) M.toPartialMatching ≤ 2)
    (hbad : z ∉ c46 p (1/3)) :
    z ∈ e13 M.toPartialMatching (c26 n p):=by
  let U:=M.toPartialMatching
  let X:=∑ e ∈ U.pairs,(z e).2.1
  let Y:=∑ e ∈ U.pairs,(z e).2.2
  let W : ℝ:=totalWifeRank (c18 z).1 (c18 z).2 U
  let c:=(p : ℝ)*(n : ℝ)
  have hn' : 0 < (n : ℝ):=Nat.cast_pos.mpr hn
  have hc : 0 < c:=mul_pos hp hn'
  have h : 0 < X ∧ 0 < Y ∧ |W/(c*X)-1| ≤ (1/3 : ℝ) ∧
      |(totalHusbandRank (c18 z).1 (c18 z).2 U : ℝ) /
        (c*Y)-1| ≤ (1/3 : ℝ) ∧ |(p : ℝ)*X*Y/n-1| ≤ (1/3 : ℝ):=by
    by_contra ht
    exact hbad ⟨U,hM,b92 M,ht⟩
  have hq' : W/(n*Real.sqrt c) ≤ 2:=by
    simpa only [f30,c12] using hq
  have hW : 2/3 ≤ W/(c*X):=by linarith [neg_le_of_abs_le h.2.2.1]
  have hXY : (n : ℝ)/2 ≤ (c/n)*X*Y:=by
    have h0 : (1/2 : ℝ) ≤ (p : ℝ)*X*Y/n:=by linarith [neg_le_of_abs_le h.2.2.2.2]
    have h1:=(le_div_iff₀ hn').mp h0
    rw [show c/n=(p : ℝ) by dsimp [c]; field_simp]
    linarith
  exact ⟨hM,c70 hc hn' h.1 hq' hW hXY⟩
lemma b34 {n : ℕ} (p : unitInterval) (a : ℝ) (z : d51 n)
    (hgood : z ∉ c30 p (a/4)) (M : Matching n)
    (hM : IsPartialStable (c18 z).1 (c18 z).2 M.toPartialMatching) :
    |(totalWifeRank (c18 z).1 (c18 z).2 M.toPartialMatching : ℝ) -
      ((p : ℝ)*n)*(∑ e ∈ M.toPartialMatching.pairs,(z e).2.1)| ≤
      (a/4)*(n : ℝ)*Real.sqrt ((p : ℝ)*n):=by
  apply le_of_not_ge
  intro he
  apply hgood
  refine ⟨M.toPartialMatching,hM,Or.inl ?_⟩
  rw [b92]
  simpa only [mul_assoc] using he
lemma c27 {n : ℕ} (hn : 0 < n) (p : unitInterval) (hp : 0 < (p : ℝ)) (a : ℝ) :
    c18 ⁻¹' d82 p a ⊆
      (c30 p (a/4) ∪ c46 p (1/3)) ∪
      (⋃ U : {U : PartialMatching n // U.pairs.card=n},e5 p (a/2) U.val):=by
  rintro z ⟨M,N,hM,hq,hrot,hjump⟩
  by_contra hbad
  have ha : z ∉ c30 p (a/4):=fun h=>hbad (Or.inl (Or.inl h))
  have hb : z ∉ c46 p (1/3):=fun h=>hbad (Or.inl (Or.inr h))
  have hN : IsPartialStable (c18 z).1 (c18 z).2 N.toPartialMatching:=by
    obtain ⟨σ,_,hne,hnext,rfl⟩:=hrot
    exact (d66 hM σ hnext hne).1
  have hscore:=a46 hn p hp z M hM hq hb
  have hW:=b34 p a z ha M hM
  have hW':=b34 p a z ha N hN
  have hlarge : a/2*(n : ℝ)/Real.sqrt ((p : ℝ)*n) ≤
      (∑ e ∈ N.toPartialMatching.pairs,(z e).2.1) -
      (∑ e ∈ M.toPartialMatching.pairs,(z e).2.1):=by
    apply le_of_not_ge
    intro hs
    have ht:=a31 (mul_pos hp (Nat.cast_pos.mpr hn))
      (Nat.cast_pos.mpr hn) hW hW' hs
    exact (not_lt_of_ge ht) (by simpa only [f30,c12] using hjump)
  exact hbad (Or.inr (Set.mem_iUnion.mpr
    ⟨⟨M.toPartialMatching,b92 M⟩,hscore,M,N,rfl,hrot,hlarge⟩))
lemma e39 : c96:=by
  intro ns hns p δ hδ h a ha
  have hc:=d65 hns p hδ h
  have hA : Tendsto (fun i=>e45 (ns i) (p i)
      (c30 (p i) (a/4))) atTop (𝓝 0) :=
    e21 hns p hc (by positivity)
  have hB : Tendsto (fun i=>e45 (ns i) (p i)
      (c46 (p i) (1/3))) atTop (𝓝 0) :=
    c28 hns p hc (by norm_num)
  have hC:=a95 hns p hc (a/2) (by positivity)
  have ht:=(hA.add hB).add hC
  simp only [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _=>bot_le) ?_
  filter_upwards [hns.eventually_ge_atTop 1,hc.eventually_ge_atTop (1 : ℝ)] with i hn hi
  have hp : 0 < (p i : ℝ):=pos_of_mul_pos_left (zero_lt_one.trans_le hi) (Nat.cast_nonneg _)
  rw [← (a40 (ns i) (p i)).measure_preimage
    (MeasurableSet.of_discrete : MeasurableSet (d82 (p i) a)).nullMeasurableSet]
  exact (measure_mono (c27 (by omega) (p i) hp a)).trans
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
lemma b79 {n : ℕ} {P : Profile n} {A : Admissibility n}
    {s : Finset (Fin n × Fin n)} (hs : e72 P A s) (m w v : Fin n)
    (hw : f27 P s m w) (hv : (m,v) ∈ s) :
    P.manRank m v ≤ P.manRank m w:=by
  induction hs with
  | refl=>simp [f27] at hw
  | @tail s t hs ht ih =>
    obtain ⟨i,j,he,rfl⟩:=ht
    have hsub : s ⊆ insert (i,j) s:=Finset.subset_insert _ _
    by_cases hwold : (m,w) ∈ s
    · have hw':=d21 hsub hw hwold
      rcases Finset.mem_insert.mp hv with hvnew | hvold
      · have : m=i:=congrArg Prod.fst hvnew
        subst i
        exact (he.1 w hw').elim
      · exact ih hw' hvold
    · have hwnew:=(Finset.mem_insert.mp hw.1).resolve_right hwold
      have : m=i:=congrArg Prod.fst hwnew
      subst i
      rcases Finset.mem_insert.mp hv with hvnew | hvold
      · have h : v=w:=congrArg Prod.snd (hvnew.trans hwnew.symm)
        rw [h]
      · by_contra! hlt
        exact hwold ((e32 hs).2.2 m v w hvold
          (by
            have h : w=j:=congrArg Prod.snd hwnew
            rw [h]
            exact he.2.1) hlt)
lemma c72 {n : ℕ} {P : Profile n} {A : Admissibility n}
    {s : Finset (Fin n × Fin n)} (hs : e72 P A s) {m w : Fin n}
    (hw : f27 P s m w) :
    wifeRank P A m w=(s.filter (fun e=>e.1=m)).card:=by
  classical
  let V:=Finset.univ.filter fun v : Fin n=>A (m,v) ∧ P.manRank m v < P.manRank m w
  have hn : w ∉ V:=by simp [V]
  have h:=e32 hs
  have he : s.filter (fun e=>e.1=m) =
      (insert w V).map ⟨fun v=>(m,v),fun u v huv=>congrArg Prod.snd huv⟩:=by
    ext ⟨i,v⟩
    constructor
    · intro he
      obtain ⟨hv,hi⟩:=Finset.mem_filter.mp he
      change i=m at hi
      subst i
      refine Finset.mem_map.mpr ⟨v,Finset.mem_insert.mpr ?_,rfl⟩
      rcases (b79 hs m w v hw hv).lt_or_eq with hlt | he
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1 _ hv,hlt⟩)
      · exact Or.inl ((P.manRank m).injective he)
    · intro he
      obtain ⟨j,hj,heq⟩:=Finset.mem_map.mp he
      change (m,j)=(i,v) at heq
      obtain ⟨rfl,rfl⟩:=Prod.mk.inj heq
      apply Finset.mem_filter.mpr
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨hw.1,rfl⟩
      · have hv:=(Finset.mem_filter.mp hj).2
        exact ⟨h.2.2 m w j hw.1 hv.1 hv.2,rfl⟩
  rw [he,Finset.card_map,Finset.card_insert_of_notMem hn]
  simp [wifeRank,V,Nat.add_comm]
lemma c93 {n : ℕ} {P : Profile n} {A : Admissibility n}
    {s : Finset (Fin n × Fin n)} (hs : e72 P A s) (M : Matching n)
    (hM : M.toPartialMatching=f1 P A s hs) :
    totalWifeRank P A M.toPartialMatching=s.card:=by
  classical
  simp only [totalWifeRank,Matching.toPartialMatching,Finset.sum_map]
  rw [Finset.card_eq_sum_card_fiberwise (s:=s) (t:=Finset.univ) (f:=Prod.fst)
    (fun _ _=>Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun m _=>c72 hs ?_
  apply (d71 hs m (M m)).mp
  rw [← hM]
  exact (mem_toPartialMatching_pairs M _ _).mpr rfl
lemma a56 {n : ℕ} {P : Profile n} {A : Admissibility n}
    {s : Finset (Fin n × Fin n)} (hs : e72 P A s)
    (hseen : s.image Prod.snd=Finset.univ) :
    ∀ t,¬f25 P A s t:=by
  classical
  have h (w : Fin n) : ∃ m,f27 P s m w:=by
    have hw : w ∈ s.image Prod.snd:=hseen ▸ Finset.mem_univ _
    obtain ⟨⟨m,v⟩,hm,rfl⟩:=Finset.mem_image.mp hw
    exact e7 hm
  choose f hf using h
  have hinj : Function.Injective f:=fun u v huv =>
    (e32 hs).2.1 (f u) u v (hf u) (huv ▸ hf v)
  have hsurj:=Finite.surjective_of_injective hinj
  rintro t ⟨m,w,hem,_⟩
  obtain ⟨u,rfl⟩:=hsurj m
  exact hem.1 u (hf u)
lemma c62 {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    {ζ : ℝ} (hζ : 0 < ζ) :
    Tendsto (fun i=>ENNReal.ofReal ((ns i : ℝ) *
      Real.exp (-(⌊(1+ζ)*(ns i : ℝ)*Real.log (ns i : ℝ)⌋₊ : ℝ) / (ns i : ℝ))))
      atTop (𝓝 0):=by
  have hn : Tendsto (fun i=>(ns i : ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.comp hns
  have hl : Tendsto (fun i=>Real.log (ns i : ℝ)) atTop atTop:=Real.tendsto_log_atTop.comp hn
  have hpos : ∀ᶠ i in atTop,(1 : ℝ) ≤ ns i:=(tendsto_atTop.mp hn) 1
  have hl' : ∀ᶠ i in atTop,2 / ζ ≤ Real.log (ns i : ℝ):=(tendsto_atTop.mp hl) _
  have hdom : ∀ᶠ i in atTop,(ns i : ℝ) *
      Real.exp (-(⌊(1+ζ)*(ns i : ℝ)*Real.log (ns i : ℝ)⌋₊ : ℝ) / (ns i : ℝ)) ≤
        Real.exp (-(ζ/2*Real.log (ns i : ℝ))):=by
    filter_upwards [hpos,hl'] with i hi hj
    let N : ℝ:=ns i
    let L:=⌊(1+ζ)*N*Real.log N⌋₊
    have hN : 0 < N:=zero_lt_one.trans_le hi
    have hlog : 0 ≤ Real.log N:=Real.log_nonneg hi
    have hfloor : (1+ζ)*N*Real.log N < (L : ℝ)+1:=Nat.lt_floor_add_one _
    have hscale : 2 ≤ ζ*Real.log N:=by
      rw [mul_comm]
      exact (div_le_iff₀ hζ).mp hj
    have hscale' : 1 ≤ (ζ / 2*Real.log N)*N:=by
      have : 1 ≤ ζ / 2*Real.log N:=by linarith
      exact one_le_mul_of_one_le_of_one_le this hi
    have hL : (1+ζ/2)*N*Real.log N ≤ (L : ℝ):=by nlinarith
    change N*Real.exp (-(L : ℝ) / N) ≤ _
    rw [show N*Real.exp (-(L : ℝ) / N)=Real.exp (Real.log N+-(L : ℝ) / N) by
      rw [Real.exp_add,Real.exp_log hN],Real.exp_le_exp]
    have hL' : (1+ζ/2)*Real.log N ≤ (L : ℝ) / N:=by
      apply (le_div_iff₀ hN).2
      simpa only [mul_right_comm] using hL
    rw [neg_div]
    linarith
  have hlim:=ENNReal.tendsto_ofReal
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hl.const_mul_atTop (by positivity : 0 < ζ/2))))
  simp only [ENNReal.ofReal_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun _=>bot_le) (hdom.mono fun _ h=>ENNReal.ofReal_le_ofReal h)
lemma c3 {n : ℕ} (p : unitInterval) (past : List (Fin n))
    (ℓ : ℕ) {a b : Fin n} (ha : a ∉ past) (hb : b ∉ past) :
    let μ:=Measure.pi fun _ : Fin n=>f24 p
    μ {r | let l:=e96 r
      l.length=ℓ ∧ l.take past.length=past ∧ l[past.length]?=some a} =
    μ {r | let l:=e96 r
      l.length=ℓ ∧ l.take past.length=past ∧ l[past.length]?=some b}:=by
  classical
  let : MeasurableSpace (List (Fin n)):=⊤
  let π:=Equiv.swap a b
  let E (j : Fin n):={r : Fin n → Bool × ℝ × ℝ | let l:=e96 r
    l.length=ℓ ∧ l.take past.length=past ∧ l[past.length]?=some j}
  have hE : MeasurableSet (E a):=b33
    (t:={l | l.length=ℓ ∧ l.take past.length=past ∧ l[past.length]?=some a}) (by trivial)
  have hfix : past.map π=past:=by
    calc
      _=past.map id:=by
        apply List.map_congr_left
        intro j hj
        change Equiv.swap a b j=j
        exact Equiv.swap_apply_of_ne_of_ne (fun h=>ha (h ▸ hj)) (fun h=>hb (h ▸ hj))
      _=_:=List.map_id _
  change (Measure.pi fun _ : Fin n=>f24 p) (E a) =
    (Measure.pi fun _ : Fin n=>f24 p) (E b)
  rw [← c84 n p π (E a) hE]
  apply measure_congr
  filter_upwards [c89 n p] with r hr
  apply propext
  change (let l:=e96 (fun w=>r (π w))
    l.length=ℓ ∧ l.take past.length=past ∧ l[past.length]?=some a) ↔
    (let l:=e96 r
    l.length=ℓ ∧ l.take past.length=past ∧ l[past.length]?=some b)
  rw [c24 r π hr]
  dsimp only
  rw [Equiv.symm_swap,List.length_map,← List.map_take,List.getElem?_map]
  have hmap : ∀ l : List (Fin n),l.map π=past ↔ l=past:=by
    intro l
    constructor
    · intro hl
      have h:=congrArg (List.map π) hl
      rw [hfix,List.map_map] at h
      simpa [π,Function.comp_def] using h
    · rintro rfl
      exact hfix
  rw [hmap]
  have hopt : ∀ o : Option (Fin n),o.map π=some a ↔ o=some b:=by
    intro o
    cases o with
    | none=>simp
    | some v =>
      simp only [Option.map_some,Option.some.injEq]
      exact ⟨fun h=>π.injective (h.trans (Equiv.swap_apply_right a b).symm),
        fun h=>h.symm ▸ Equiv.swap_apply_right a b⟩
  rw [hopt]
def b6 {n : ℕ} (ω : Profile n × Admissibility n) (ζ : ℝ) : Prop :=
  ∃ M N : Matching n,IsPartialStable ω.1 ω.2 M.toPartialMatching ∧
    IsPartialStable ω.1 ω.2 N.toPartialMatching ∧
    (totalWifeRank ω.1 ω.2 M.toPartialMatching : ℝ) ≤ (1+ζ)*(n : ℝ)*Real.log n ∧
    (totalHusbandRank ω.1 ω.2 N.toPartialMatching : ℝ) ≤ (1+ζ)*(n : ℝ)*Real.log n ∧
    ∀ K : Matching n,IsPartialStable ω.1 ω.2 K.toPartialMatching → ∀ w,
      ω.1.womanRank w (N.symm w) ≤ ω.1.womanRank w (K.symm w)
def c36 : Prop :=
  ∀ {ns : ℕ → ℕ},Tendsto ns atTop atTop →
    ∀ (p : ℕ → unitInterval) (ζ : ℝ),0 < ζ →
      Tendsto (fun i=>marketLaw (ns i) (p i) {ω |
        (∀ M : PartialMatching (ns i),IsPartialStable ω.1 ω.2 M → M.pairs.card=ns i) ∧
        ¬ b6 ω ζ}) atTop (𝓝 0)
lemma d61 {n : ℕ} (P : Profile n) (A : Admissibility n) (M : PartialMatching n) :
    totalHusbandRank P A (e54 M) =
      totalWifeRank (e76 P) (d2 A) M:=by
  simp only [totalWifeRank,totalHusbandRank,e54,Finset.sum_map]
  rfl
lemma b22 {n : ℕ} (ω : Profile n × Admissibility n) (ζ : ℝ)
    (hcomp : ∀ M : PartialMatching n,IsPartialStable ω.1 ω.2 M → M.pairs.card=n)
    {s t : Finset (Fin n × Fin n)}
    (hs : e72 ω.1 ω.2 s) (hs' : ∀ u,¬f25 ω.1 ω.2 s u)
    (ht : e72 (e76 ω.1) (d2 ω.2) t)
    (ht' : ∀ u,¬f25 (e76 ω.1) (d2 ω.2) t u)
    (hbS : (s.card : ℝ) ≤ (1+ζ)*n*Real.log n)
    (hbT : (t.card : ℝ) ≤ (1+ζ)*n*Real.log n) :
    b6 ω ζ:=by
  let Q:=e76 ω.1
  let A:=d2 ω.2
  let U:=f1 ω.1 ω.2 s hs
  let V:=f1 Q A t ht
  have hU : IsPartialStable ω.1 ω.2 U:=f7 hs hs'
  have hV : IsPartialStable Q A V:=f7 ht ht'
  have hV' : IsPartialStable ω.1 ω.2 (e54 V):=by
    rcases ω with ⟨⟨_,_⟩,_⟩
    exact e67 hV
  obtain ⟨M,hM⟩:=a73 U (hcomp _ hU)
  obtain ⟨N,hN⟩:=a73 (e54 V) (hcomp _ hV')
  obtain ⟨N',hN'⟩:=a73 V
    (show V.pairs.card=n by simpa only [e54,Finset.card_map] using hcomp _ hV')
  refine ⟨M,N,hM.symm ▸ hU,hN.symm ▸ hV',?_,?_,?_⟩
  · exact_mod_cast (c93 hs M hM) ▸ hbS
  · rw [hN,d61,← hN',c93 ht N' hN']
    exact hbT
  · intro K hK w
    have he : (w,K.symm w) ∈ (e54 K.toPartialMatching).pairs :=
      (f15 _ _ _).2 ((mem_toPartialMatching_pairs K _ _).2 (K.apply_symm_apply w))
    obtain ⟨v,hv,hr⟩:=f0 ht ht' (e67 hK) w (K.symm w) he
    have hv' : (v,w) ∈ N.toPartialMatching.pairs:=hN.symm ▸ (f15 _ _ _).2 hv
    have heq : v=N.symm w:=N.eq_symm_apply.mpr ((mem_toPartialMatching_pairs N v w).mp hv')
    exact heq ▸ hr
def e60 {n : ℕ} (q : Fin n → List (Fin n)) (m w : Fin n) :
    Fin n → List (Fin n) :=
  Function.update q m (q m ++ [w])
lemma b30 {α : Type*} (l q : List α) (w : α) :
    l.take (q.length+1)=q ++ [w] ↔ l.take q.length=q ∧ l[q.length]?=some w:=by
  constructor
  · intro he
    have h₁:=congrArg (List.take q.length) he
    have h₂:=congrArg (fun v : List α=>v[q.length]?) he
    exact ⟨by simpa [List.take_take] using h₁,
      by simpa [List.getElem?_take_of_succ] using h₂⟩
  · rintro ⟨h₁,h₂⟩
    simp [List.take_add_one,h₁,h₂]
noncomputable def f2 {n : ℕ} (z : d51 n) (m : Fin n) :=
  e96 (fun j=>z (m,j))
def d96 {n : ℕ} (ℓ : Fin n → ℕ) (q : Fin n → List (Fin n))
    (H : Set (Fin n → Fin n → ℝ)) : Set (d51 n) :=
  {z | (∀ i,(f2 z i).length=ℓ i ∧
    (f2 z i).take (q i).length=q i) ∧ (fun j i=>(z (i,j)).2.2) ∈ H}
lemma a48 {n : ℕ} (ℓ : Fin n → ℕ) (q : Fin n → List (Fin n))
    {H : Set (Fin n → Fin n → ℝ)} (hH : MeasurableSet H) :
    MeasurableSet (d96 ℓ q H):=by
  letI : MeasurableSpace (List (Fin n)):=⊤
  have hR (i : Fin n) : Measurable (fun z : d51 n=>f2 z i) :=
    b33.comp (measurable_pi_iff.mpr fun j=>measurable_pi_apply (i,j))
  have hW : Measurable (fun (z : d51 n) j i=>(z (i,j)).2.2):=by fun_prop
  rw [show d96 ℓ q H=(⋂ i : Fin n,(fun z=>f2 z i) ⁻¹'
      {l | l.length=ℓ i ∧ l.take (q i).length=q i}) ∩
      (fun (z : d51 n) j i=>(z (i,j)).2.2) ⁻¹' H by
    ext z
    simp [d96]]
  exact (MeasurableSet.iInter fun i=>(hR i) (by trivial)).inter (hW hH)
lemma b39 {n : ℕ} (ℓ : Fin n → ℕ) (q : Fin n → List (Fin n))
    (H : Set (Fin n → Fin n → ℝ)) (m w : Fin n) :
    d96 ℓ (e60 q m w) H =
      d96 ℓ q H ∩ {z | (f2 z m)[(q m).length]?=some w}:=by
  ext z
  simp only [d96,Set.mem_inter_iff,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h,hH⟩
    have h₁:=h m
    rw [e60,Function.update_self,List.length_append,List.length_singleton,
      b30] at h₁
    refine ⟨⟨fun i=>?_,hH⟩,h₁.2.2⟩
    by_cases hi : i=m
    · subst i
      exact ⟨h₁.1,h₁.2.1⟩
    · simpa [e60,Function.update_of_ne hi] using h i
  · rintro ⟨⟨h,hH⟩,hn⟩
    refine ⟨fun i=>?_,hH⟩
    by_cases hi : i=m
    · subst i
      simp only [e60,Function.update_self,List.length_append,
        List.length_singleton,b30]
      exact ⟨(h m).1,(h m).2,hn⟩
    · simpa [e60,Function.update_of_ne hi] using h i
lemma a12 {n : ℕ} (p : unitInterval)
    (ℓ : Fin n → ℕ) (q : Fin n → List (Fin n))
    {H : Set (Fin n → Fin n → ℝ)} (hH : MeasurableSet H) (m : Fin n)
    {a b : Fin n} (ha : a ∉ q m) (hb : b ∉ q m) :
    e45 n p (d96 ℓ (e60 q m a) H) =
      e45 n p (d96 ℓ (e60 q m b) H):=by
  letI : MeasurableSpace (List (Fin n)):=⊤
  let T (w i : Fin n):={l : List (Fin n) | l.length=ℓ i ∧
    l.take (e60 q m w i).length=e60 q m w i}
  have hh (w : Fin n):=c15 p (T w) (fun _=>by trivial) H hH
  rw [show e45 n p (d96 ℓ (e60 q m a) H)=_ from hh a,
    show e45 n p (d96 ℓ (e60 q m b) H)=_ from hh b]
  congr 1
  refine Finset.prod_congr rfl fun i _=>?_
  by_cases hi : i=m
  · subst i
    simpa [T,e60,Set.preimage,List.length_append,List.length_singleton,
      b30,e96,and_assoc] using
      c3 p (q m) (ℓ m) ha hb
  · simp [T,e60,Function.update_of_ne hi]
lemma c87 {α : Type*} {l q : List α} {w : α} (hl : l.Nodup)
    (hq : l.take q.length=q) (hw : l[q.length]?=some w) :
    w ∉ q:=by
  have h:=(List.take_sublist (q.length+1) l).nodup hl
  rw [(b30 l q w).mpr ⟨hq,hw⟩] at h
  intro hm
  exact h.disjoint hm (by simp)
lemma a63 {n : ℕ} (ℓ : Fin n → ℕ) (q : Fin n → List (Fin n))
    (H : Set (Fin n → Fin n → ℝ)) (m : Fin n) (hm : (q m).length < ℓ m) :
    d96 ℓ q H=⋃ j : Fin n,d96 ℓ (e60 q m j) H:=by
  ext z
  simp only [Set.mem_iUnion,b39,Set.mem_inter_iff,Set.mem_ofPred_eq]
  constructor
  · intro hz
    have hlen : (q m).length < (f2 z m).length:=by rw [(hz.1 m).1]; exact hm
    exact ⟨(f2 z m)[(q m).length],hz,List.getElem?_eq_getElem hlen⟩
  · rintro ⟨j,hz,_⟩
    exact hz
lemma b42 {n : ℕ} (ℓ : Fin n → ℕ) (q : Fin n → List (Fin n))
    (H : Set (Fin n → Fin n → ℝ)) (m : Fin n) :
    Pairwise (fun a b : Fin n=>Disjoint (d96 ℓ (e60 q m a) H)
      (d96 ℓ (e60 q m b) H)):=by
  intro a b hab
  rw [b39,b39,Set.disjoint_left]
  intro z ha hb
  exact hab (Option.some.inj (ha.2.symm.trans hb.2))
lemma a44 {n : ℕ} (hn : 0 < n) (p : unitInterval)
    (ℓ : Fin n → ℕ) (q : Fin n → List (Fin n))
    {H : Set (Fin n → Fin n → ℝ)} (hH : MeasurableSet H) (m w : Fin n)
    (hm : (q m).length < ℓ m) (hw : w ∉ q m) :
    ∑ j ∈ Finset.univ.erase w,
        (e45 n p).real (d96 ℓ (e60 q m j) H) ≤
      (1-1/(n : ℝ))*(e45 n p).real (d96 ℓ q H):=by
  classical
  have:=b76
  have : IsProbabilityMeasure (f24 p):=by unfold f24; infer_instance
  let μ:=e45 n p
  have : IsProbabilityMeasure μ:=by unfold μ e45; infer_instance
  let C:=d96 ℓ q H
  let D j:=d96 ℓ (e60 q m j) H
  have hle (j : Fin n) : μ.real (D j) ≤ μ.real (D w):=by
    by_cases hj : j ∈ q m
    · have he : D j=∅:=by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro z hz
        have hz':=hz
        change z ∈ d96 ℓ (e60 q m j) H at hz'
        rw [b39] at hz'
        exact c87 (c21 _ _) (hz'.1.1 m).2 hz'.2 hj
      simp [he,measureReal_nonneg]
    · exact le_of_eq (congrArg ENNReal.toReal
        (a12 p ℓ q hH m hj hw))
  have hsplit : μ.real C=∑ j : Fin n,μ.real (D j):=by
    change μ.real (d96 ℓ q H)=_
    rw [a63 ℓ q H m hm,measureReal_iUnion_fintype (μ:=μ)
      (b42 ℓ q H m) (fun _=>a48 ℓ _ hH)
      (fun _=>measure_ne_top _ _)]
  have hhit : μ.real C / (n : ℝ) ≤ μ.real (D w):=by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
    rw [hsplit]
    calc
      _ ≤ ∑ _j : Fin n,μ.real (D w):=Finset.sum_le_sum fun _ _=>hle _
      _=_:=by simp [mul_comm]
  have hs : (∑ j ∈ Finset.univ.erase w,μ.real (D j))+μ.real (D w)=μ.real C:=by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ w),hsplit]
  change (∑ j ∈ Finset.univ.erase w,μ.real (D j)) ≤ (1-1/(n : ℝ))*μ.real C
  rw [sub_mul,one_mul,div_mul_eq_mul_div,one_mul]
  linarith
def e68 {n : ℕ} (q : Fin n → List (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e=>e.2 ∈ q e.1
lemma d35 {n : ℕ} (q : Fin n → List (Fin n)) (m w : Fin n) :
    (m,w) ∈ e68 q ↔ w ∈ q m:=by simp [e68]
lemma c40 {n : ℕ} (q : Fin n → List (Fin n)) (m w : Fin n) :
    e68 (e60 q m w)=insert (m,w) (e68 q):=by
  ext ⟨i,v⟩
  by_cases hi : i=m
  · subst i
    simp [d35,e60,or_comm,eq_comm]
  · simp [d35,e60,Function.update_of_ne hi,hi]
def b66 {n : ℕ} (Q : Fin n → Equiv.Perm (Fin n)) : Profile n :=
  ⟨fun _=>Equiv.refl _,Q⟩
def e46 {n : ℕ} (Q : Fin n → Equiv.Perm (Fin n)) (ℓ : Fin n → ℕ)
    (q : Fin n → List (Fin n)) (m : Fin n) : Prop :=
  (q m).length < ℓ m ∧ ∀ v,¬f27 (b66 Q) (e68 q) m v
noncomputable def e98 {n : ℕ} (Q : Fin n → Equiv.Perm (Fin n)) (ℓ : Fin n → ℕ)
    (q : Fin n → List (Fin n)) : Option (Fin n):=by
  classical
  exact if h : ∃ m,e46 Q ℓ q m then some h.choose else none
lemma d36 {n : ℕ} (Q : Fin n → Equiv.Perm (Fin n)) (ℓ : Fin n → ℕ)
    (q : Fin n → List (Fin n)) (m : Fin n) (h : e98 Q ℓ q=some m) :
    e46 Q ℓ q m:=by
  unfold e98 at h
  split at h
  · rename_i he
    exact (Option.some.inj h) ▸ he.choose_spec
  · contradiction
lemma d18 {n : ℕ} (Q : Fin n → Equiv.Perm (Fin n)) (ℓ : Fin n → ℕ)
    (q : Fin n → List (Fin n)) (h : e98 Q ℓ q=none) :
    ∀ m,¬e46 Q ℓ q m:=by
  unfold e98 at h
  split at h
  · contradiction
  · rename_i he
    exact fun m hm=>he ⟨m,hm⟩
def e47 {n : ℕ} (Q : Fin n → Equiv.Perm (Fin n)) (ℓ : Fin n → ℕ) (w : Fin n)
    (R : Fin n → List (Fin n)) : ℕ → (Fin n → List (Fin n)) → Prop
  | 0,_=>True
  | k+1,q =>
    match e98 Q ℓ q with
    | none=>False
    | some m=>∃ j,j ≠ w ∧ (R m)[(q m).length]?=some j ∧
      e47 Q ℓ w R k (e60 q m j)
lemma b40 {n : ℕ} (hn : 0 < n) (p : unitInterval)
    (Q : Fin n → Equiv.Perm (Fin n)) (ℓ : Fin n → ℕ) (w : Fin n)
    {H : Set (Fin n → Fin n → ℝ)} (hH : MeasurableSet H) (k : ℕ)
    (q : Fin n → List (Fin n)) (hw : ∀ i,w ∉ q i) :
    (e45 n p).real (d96 ℓ q H ∩
      {z | e47 Q ℓ w (f2 z) k q}) ≤
        (1-1/(n : ℝ))^k*(e45 n p).real (d96 ℓ q H):=by
  classical
  have:=b76
  have : IsProbabilityMeasure (f24 p):=by unfold f24; infer_instance
  let μ:=e45 n p
  have : IsProbabilityMeasure μ:=by unfold μ e45; infer_instance
  let r : ℝ:=1-1/(n : ℝ)
  have hr : 0 ≤ r:=sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast hn))
  induction k generalizing q with
  | zero=>simp [e47]
  | succ k ih =>
    cases hm : e98 Q ℓ q with
    | none =>
      simp only [e47,hm,Set.ofPred_false,Set.inter_empty,measureReal_empty]
      exact mul_nonneg (pow_nonneg hr _) measureReal_nonneg
    | some m =>
      let D j:=d96 ℓ (e60 q m j) H
      let V j:={z | e47 Q ℓ w (f2 z) k (e60 q m j)}
      have he : d96 ℓ q H ∩ {z | e47 Q ℓ w (f2 z) (k+1) q} =
          ⋃ j ∈ Finset.univ.erase w,D j ∩ V j:=by
        ext z
        simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,e47,hm,
          Set.mem_iUnion,Finset.mem_erase,Finset.mem_univ,and_true,D,V,
          b39]
        aesop
      rw [he]
      change μ.real _ ≤ r^(k+1)*μ.real (d96 ℓ q H)
      calc
        _ ≤ ∑ j ∈ Finset.univ.erase w,μ.real (D j ∩ V j):=measureReal_biUnion_finset_le _ _
        _ ≤ ∑ j ∈ Finset.univ.erase w,r^k*μ.real (D j):=by
          refine Finset.sum_le_sum fun j hj=>ih (e60 q m j) (fun i=>?_)
          by_cases hi : i=m
          · subst i
            simp [e60,hw m,(Finset.ne_of_mem_erase hj).symm]
          · simpa [e60,Function.update_of_ne hi] using hw i
        _ ≤ _:=by
          rw [← Finset.mul_sum,pow_succ,mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (a44 hn p ℓ q hH m w (d36 Q ℓ q m hm).1 (hw m))
            (pow_nonneg hr _)
lemma b51 {n : ℕ} (P : Profile n) (A : Admissibility n) (m : Fin n) :
    (e43 P A m).Pairwise (fun u v=>P.manRank m u < P.manRank m v):=by
  unfold e43 e37
  apply List.Pairwise.filter
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa using hij
lemma b45 {n : ℕ} (P : Profile n) (A : Admissibility n)
    (ℓ : Fin n → ℕ) (q : Fin n → List (Fin n))
    (hl : ∀ i,(e43 P A i).length=ℓ i)
    (hq : ∀ i,(e43 P A i).take (q i).length=q i)
    (m : Fin n) (hm : e46 P.womanRank ℓ q m) :
    ∃ j,(e43 P A m)[(q m).length]?=some j ∧ j ∉ q m ∧
      (∀ i,(e43 P A i).take (e60 q m j i).length =
        e60 q m j i) ∧
      f25 P A (e68 q) (e68 (e60 q m j)):=by
  let l:=e43 P A m
  let k:=(q m).length
  have hk : k < l.length:=(hl m).symm ▸ hm.1
  let j:=l[k]
  have hj : l[k]?=some j:=List.getElem?_eq_getElem hk
  have hqj : j ∉ q m:=c87 (c21 _ _) (hq m) hj
  refine ⟨j,hj,hqj,fun i=>?_,m,j,⟨hm.2,?_,?_,?_⟩,c40 q m j⟩
  · by_cases hi : i=m
    · subst i
      simpa only [e60,Function.update_self,List.length_append,List.length_singleton] using
        (b30 l (q m) j).mpr ⟨hq m,hj⟩
    · simpa [e60,Function.update_of_ne hi] using hq i
  · exact (c66 _ _ _).mp (List.mem_iff_getElem.mpr ⟨k,hk,rfl⟩)
  · exact fun h=>hqj ((d35 q m j).mp h)
  · intro v hv hn
    have hv' : v ∈ l:=(c66 _ _ _).mpr hv
    obtain ⟨i,hi,hir⟩:=List.mem_iff_getElem.mp hv'
    have hki : k ≤ i:=by
      by_contra! hlt
      apply hn
      rw [d35,← hq m]
      have hz : i < (l.take k).length:=by rw [List.length_take]; omega
      exact List.mem_iff_getElem.mpr ⟨i,hz,by simpa using hir⟩
    rcases hki.eq_or_lt with he | hlt
    · subst i
      exact hir ▸ le_rfl
    · exact (hir ▸ (List.pairwise_iff_getElem.mp (b51 P A m) _ _ hk hi hlt)).le
lemma a87 {n : ℕ} (P : Profile n) (A : Admissibility n)
    (ℓ : Fin n → ℕ) (q : Fin n → List (Fin n))
    (hl : ∀ i,(e43 P A i).length=ℓ i)
    (hq : ∀ i,(e43 P A i).take (q i).length=q i)
    (hm : e98 P.womanRank ℓ q=none) :
    ∀ t,¬f25 P A (e68 q) t:=by
  rintro t ⟨m,j,hj,_⟩
  apply d18 _ _ _ hm m
  refine ⟨?_,hj.1⟩
  by_contra! hle
  have hq' : q m=e43 P A m:=(hq m).symm.trans
    (List.take_of_length_le (by rwa [hl m]))
  exact hj.2.2.1 ((d35 q m j).mpr
    (hq'.symm ▸ (c66 _ _ _).mpr hj.2.1))
lemma c17 {n : ℕ} (P : Profile n) (A : Admissibility n)
    (ℓ : Fin n → ℕ) (L : ℕ) (q : Fin n → List (Fin n))
    (hl : ∀ i,(e43 P A i).length=ℓ i)
    (hq : ∀ i,(e43 P A i).take (q i).length=q i)
    (hs : e72 P A (e68 q)) :
    ∃ q' : Fin n → List (Fin n),e72 P A (e68 q') ∧
      (e68 q) ⊆ (e68 q') ∧
      (e68 q').card ≤ (e68 q).card+L ∧
      ((∀ t,¬f25 P A (e68 q') t) ∨
        ∀ w,(∀ m,w ∉ q' m) → e47 P.womanRank ℓ w (e43 P A) L q):=by
  induction L generalizing q with
  | zero=>exact ⟨q,hs,Finset.Subset.refl _,by simp,Or.inr (fun _ _=>trivial)⟩
  | succ L ih =>
    cases hm : e98 P.womanRank ℓ q with
    | none=>exact ⟨q,hs,Finset.Subset.refl _,by omega,
        Or.inl (a87 P A ℓ q hl hq hm)⟩
    | some m =>
      obtain ⟨j,hj,hfresh,hq',hstep⟩:=b45 P A ℓ q hl hq m
        (d36 _ _ _ m hm)
      let u:=e60 q m j
      have hsub : e68 q ⊆ e68 u:=by
        rw [c40]
        exact Finset.subset_insert _ _
      have hc : (e68 u).card=(e68 q).card+1:=by
        rw [c40,Finset.card_insert_of_notMem
          (fun h=>hfresh ((d35 q m j).mp h))]
      obtain ⟨q',hs',hqsub,hct,hend⟩:=ih u hq' (hs.tail hstep)
      refine ⟨q',hs',hsub.trans hqsub,by omega,hend.imp id (fun hv w hw=>?_)⟩
      have hmem : (m,j) ∈ e68 q':=hqsub (by rw [c40]; exact Finset.mem_insert_self _ _)
      have hne : j ≠ w:=fun h=>hw m (h ▸ (d35 q' m j).mp hmem)
      simpa only [e47,hm] using (show ∃ x,x ≠ w ∧
        (e43 P A m)[(q m).length]?=some x ∧
        e47 P.womanRank ℓ w (e43 P A) L (e60 q m x)
        from ⟨j,hne,hj,hv w hw⟩)
def d14 {n : ℕ} (L : ℕ) : Set (Profile n × Admissibility n) :=
  {ω | ¬ ∃ s,e72 ω.1 ω.2 s ∧ (∀ t,¬f25 ω.1 ω.2 s t) ∧ s.card ≤ L}
lemma a58 {n : ℕ} (P : Profile n) (A : Admissibility n)
    (ℓ : Fin n → ℕ) (hl : ∀ i,(e43 P A i).length=ℓ i) (L : ℕ)
    (hb : (P,A) ∈ d14 L) :
    ∃ w,e47 P.womanRank ℓ w (e43 P A) L (fun _=>[]):=by
  classical
  let q : Fin n → List (Fin n):=fun _=>[]
  have hq : e68 q=∅:=by ext ⟨m,w⟩; simp [d35,q]
  have hs : e72 P A (e68 q):=hq.symm ▸ Relation.ReflTransGen.refl
  obtain ⟨q',hs',_,hc,hend⟩:=c17 P A ℓ L q hl (by simp [q]) hs
  have hc' : (e68 q').card ≤ L:=by simpa [hq] using hc
  have hnt : ¬∀ t,¬f25 P A (e68 q') t:=fun ht=>hb ⟨_,hs',ht,hc'⟩
  have hw : ∃ w : Fin n,∀ m,w ∉ q' m:=by
    by_contra! hno
    apply hnt
    apply a56 hs'
    ext w
    obtain ⟨m,hm⟩:=hno w
    simpa only [Finset.mem_univ,iff_true] using
      (Finset.mem_image_of_mem Prod.snd ((d35 q' m w).mpr hm) :
        w ∈ (e68 q').image Prod.snd)
  obtain ⟨w,hw⟩:=hw
  exact ⟨w,(hend.resolve_left hnt) w hw⟩
def b26 {n : ℕ} (Q : Fin n → Equiv.Perm (Fin n)) :
    Set (Fin n → Fin n → ℝ) :=
  {y | ∀ w,(Tuple.sort (y w)).symm=Q w}
lemma a2 {n : ℕ} (Q : Fin n → Equiv.Perm (Fin n)) :
    MeasurableSet (b26 Q):=by
  letI : MeasurableSpace (Equiv.Perm (Fin n)):=⊤
  rw [show b26 Q=⋂ w : Fin n,
    (fun y=>Tuple.sort (y w)) ⁻¹' {(Q w).symm} by
      ext y
      simp only [b26,Set.mem_ofPred_eq,Set.mem_iInter,
        Set.mem_preimage,Set.mem_singleton_iff]
      apply forall_congr'
      intro w
      exact ⟨fun h=>by rw [← h,Equiv.symm_symm],
        fun h=>by rw [h,Equiv.symm_symm]⟩]
  exact MeasurableSet.iInter fun w=>((d70 n).comp (measurable_pi_apply w)) (by trivial)
lemma b27 {n : ℕ} (hn : 0 < n) (p : unitInterval) (L : ℕ)
    (Q : Fin n → Equiv.Perm (Fin n)) (ℓ : Fin n → ℕ) :
    let μ:=e45 n p
    let C:=d96 ℓ (fun _=>[]) (b26 Q)
    μ.real (C ∩ c18 ⁻¹' d14 L) ≤
      ((n : ℝ)*(1-1/(n : ℝ))^L)*μ.real C:=by
  classical
  have:=b76
  have : IsProbabilityMeasure (f24 p):=by unfold f24; infer_instance
  let μ:=e45 n p
  have : IsProbabilityMeasure μ:=by unfold μ e45; infer_instance
  let H:=b26 Q
  let C:=d96 ℓ (fun _=>[]) H
  let U (w : Fin n):=C ∩ {z | e47 Q ℓ w (f2 z) L (fun _=>[])}
  have hsub : C ∩ c18 ⁻¹' d14 L ⊆ ⋃ w,U w:=by
    rintro z ⟨hz,hbad⟩
    let ω:=c18 z
    have hR (i : Fin n) : e43 ω.1 ω.2 i=f2 z i :=
      a57 z i
    have hQ : ω.1.womanRank=Q:=funext hz.2
    obtain ⟨w,hw⟩:=a58 ω.1 ω.2 ℓ
      (fun i=>(hR i).symm ▸ (hz.1 i).1) L hbad
    rw [hQ,show e43 ω.1 ω.2=f2 z from funext hR] at hw
    exact Set.mem_iUnion.mpr ⟨w,hz,hw⟩
  change μ.real (C ∩ c18 ⁻¹' d14 L) ≤
    ((n : ℝ)*(1-1/(n : ℝ))^L)*μ.real C
  calc
    _ ≤ ∑ w : Fin n,μ.real (U w):=(measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)
    _ ≤ ∑ _w : Fin n,(1-1/(n : ℝ))^L*μ.real C:=Finset.sum_le_sum fun w _ =>
      b40 hn p Q ℓ w (a2 Q) L _ (by simp)
    _=_:=by simp [mul_assoc]
abbrev e86 (n : ℕ):=(Fin n → Equiv.Perm (Fin n)) × (Fin n → Fin (n+1))
def e20 {n : ℕ} (u : e86 n) : Set (d51 n) :=
  d96 (fun i=>(u.2 i).val) (fun _=>[]) (b26 u.1)
lemma b60 (n : ℕ) :
    (⋃ u : e86 n,e20 u)=Set.univ:=by
  apply Set.eq_univ_of_forall
  intro z
  let ω:=c18 z
  have hr (i : Fin n) : (f2 z i).length ≤ n:=by
    let l:=f2 z i
    have h : l.Nodup:=c21 _ _
    rw [← List.toFinset_card_of_nodup h]
    simpa using Finset.card_le_univ l.toFinset
  let u : e86 n:=(ω.1.womanRank,fun i=>⟨(f2 z i).length,by have:=hr i; omega⟩)
  exact Set.mem_iUnion.mpr ⟨u,fun i=>⟨rfl,by simp⟩,fun _=>rfl⟩
lemma b71 (n : ℕ) :
    Pairwise (fun a b : e86 n=>Disjoint (e20 a) (e20 b)):=by
  intro a b h
  rw [Set.disjoint_left]
  intro z ha hb
  apply h
  apply Prod.ext
  · exact funext fun w=>(ha.2 w).symm.trans (hb.2 w)
  · exact funext fun i=>Fin.ext ((ha.1 i).1.symm.trans (hb.1 i).1)
lemma b23 {n : ℕ} (hn : 0 < n) (p : unitInterval) (L : ℕ) :
    marketLaw n p (d14 L) ≤
      ENNReal.ofReal ((n : ℝ)*Real.exp (-(L : ℝ)/n)):=by
  classical
  have:=b76
  have : IsProbabilityMeasure (f24 p):=by unfold f24; infer_instance
  let μ:=e45 n p
  have : IsProbabilityMeasure μ:=by unfold μ e45; infer_instance
  let D:=c18 ⁻¹' (d14 (n:=n) L)
  let C:=@e20 n
  have hp : ∑ u : e86 n,μ.real (C u)=1:=by
    rw [← measureReal_iUnion_fintype (μ:=μ) (b71 n)
      (fun u=>a48 _ _ (a2 u.1))
      (fun _=>measure_ne_top _ _),b60,probReal_univ]
  have hcover : D ⊆ ⋃ u : e86 n,C u ∩ D:=by
    intro z hz
    have he : z ∈ ⋃ u : e86 n,C u:=by rw [b60]; trivial
    obtain ⟨u,hu⟩:=Set.mem_iUnion.mp he
    exact Set.mem_iUnion.mpr ⟨u,hu,hz⟩
  have hr : μ.real D ≤ (n : ℝ)*Real.exp (-(L : ℝ)/n):=calc
    _ ≤ ∑ u : e86 n,μ.real (C u ∩ D) :=
      (measureReal_mono hcover).trans (measureReal_iUnion_fintype_le _)
    _ ≤ ∑ u : e86 n,((n : ℝ)*(1-1/(n : ℝ))^L)*μ.real (C u) :=
      Finset.sum_le_sum fun u _=>b27 hn p L u.1 (fun i=>(u.2 i).val)
    _=(n : ℝ)*(1-1/(n : ℝ))^L:=by rw [← Finset.mul_sum,hp,mul_one]
    _ ≤ _:=by
      have hn' : 0 < (n : ℝ):=Nat.cast_pos.mpr hn
      have h₀ : (0 : ℝ) ≤ 1-1/(n : ℝ) :=
        sub_nonneg.mpr ((div_le_one hn').mpr (by exact_mod_cast hn))
      have h₁ : (1-1/(n : ℝ)) ≤ Real.exp (-1/(n : ℝ)):=by
        simpa [sub_eq_add_neg,add_comm,neg_div] using Real.add_one_le_exp (-1/(n : ℝ))
      apply mul_le_mul_of_nonneg_left _ hn'.le
      simpa only [← Real.exp_nat_mul,show (L : ℝ)*(-1/(n : ℝ))=-(L : ℝ)/n by ring] using
        pow_le_pow_left₀ h₀ h₁ L
  rw [← (a40 n p).measure_preimage
    (MeasurableSet.of_discrete : MeasurableSet (d14 (n:=n) L)).nullMeasurableSet]
  exact (ENNReal.ofReal_toReal (measure_ne_top μ D)).symm.le.trans (ENNReal.ofReal_le_ofReal hr)
def d17 {n : ℕ} (ω : Profile n × Admissibility n) : Profile n × Admissibility n :=
  (e76 ω.1,d2 ω.2)
def e44 {n : ℕ} (z : d51 n) : d51 n :=
  fun e=>((z e.swap).1,(z e.swap).2.swap)
lemma c32 (n : ℕ) (p : unitInterval) :
    MeasurePreserving (@e44 n) (e45 n p) (e45 n p):=by
  have:=b76
  have : IsProbabilityMeasure (f24 p):=by unfold f24; infer_instance
  let I:=Fin n × Fin n
  let f (z : Bool × ℝ × ℝ):=(z.1,z.2.swap)
  have hf : MeasurePreserving f (f24 p) (f24 p) :=
    (MeasurePreserving.id _).prod (Measure.measurePreserving_swap)
  have h:=measurePreserving_pi (ι:=I) (fun _=>f24 p) (fun _=>f24 p) (fun _=>hf)
  let g (z : d51 n) : d51 n:=fun e=>z e.swap
  have hg : MeasurePreserving g (e45 n p) (e45 n p):=by
    refine ⟨measurable_pi_iff.mpr fun _=>measurable_pi_apply _,?_⟩
    simpa only [Measure.infinitePi_eq_pi,e45,g,I] using
      (Measure.map_infinitePi_infinitePi_of_inj (P:=fun _ : I=>f24 p) Prod.swap_injective)
  exact h.comp hg
lemma b49 {n : ℕ} (z : d51 n) :
    c18 (e44 z)=d17 (c18 z):=by
  rfl
lemma b19 {n : ℕ} (p : unitInterval) (S : Set (Profile n × Admissibility n)) :
    marketLaw n p (d17 ⁻¹' S)=marketLaw n p S:=by
  have hm:=a40 n p
  rw [← hm.measure_preimage (MeasurableSet.of_discrete (s:=d17 ⁻¹' S)).nullMeasurableSet,
    ← hm.measure_preimage (MeasurableSet.of_discrete (s:=S)).nullMeasurableSet]
  have he : c18 ⁻¹' (d17 ⁻¹' S) =
      e44 ⁻¹' (c18 ⁻¹' S):=by
    ext z
    simp [b49]
  rw [he]
  exact (c32 n p).measure_preimage (hm.measurable MeasurableSet.of_discrete).nullMeasurableSet
lemma a53 {n : ℕ} (hn : 0 < n) (ζ : ℝ) (hζ : 0 < ζ) :
    {ω : Profile n × Admissibility n |
      (∀ M : PartialMatching n,IsPartialStable ω.1 ω.2 M → M.pairs.card=n) ∧
      ¬ b6 ω ζ} ⊆
    d14 ⌊(1+ζ)*(n : ℝ)*Real.log n⌋₊ ∪
      d17 ⁻¹' d14 ⌊(1+ζ)*(n : ℝ)*Real.log n⌋₊:=by
  intro ω hω
  by_contra hbad
  let L:=⌊(1+ζ)*(n : ℝ)*Real.log n⌋₊
  have h₁ : ω ∉ d14 L:=fun h=>hbad (Or.inl h)
  have h₂ : d17 ω ∉ d14 L:=fun h=>hbad (Or.inr h)
  have h₁' : ¬ ¬ ∃ s,e72 ω.1 ω.2 s ∧
      (∀ t,¬f25 ω.1 ω.2 s t) ∧ s.card ≤ L:=h₁
  let ω':=d17 ω
  have h₂' : ¬ ¬ ∃ s,e72 ω'.1 ω'.2 s ∧
      (∀ t,¬f25 ω'.1 ω'.2 s t) ∧ s.card ≤ L:=h₂
  obtain ⟨s,hs,ht,hsL⟩:=not_not.mp h₁'
  obtain ⟨u,hu,hv,huL⟩:=not_not.mp h₂'
  have hlog : 0 ≤ Real.log (n : ℝ):=Real.log_nonneg (by exact_mod_cast hn)
  have hL : (L : ℝ) ≤ (1+ζ)*(n : ℝ)*Real.log n:=Nat.floor_le (by positivity)
  exact hω.2 (b22 ω ζ hω.1 hs ht hu hv
    ((Nat.cast_le.mpr hsL).trans hL) ((Nat.cast_le.mpr huL).trans hL))
lemma f13 : c36:=by
  intro ns hns p ζ hζ
  have hl:=c62 hns hζ
  have hh:=hl.add hl
  simp only [add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _=>bot_le) ?_
  filter_upwards [hns.eventually_ge_atTop 1] with i hn
  refine ((measure_mono (a53 (by omega) ζ hζ)).trans
    (measure_union_le _ _)).trans ?_
  rw [b19]
  have hb:=b23 (by omega : 0 < ns i) (p i)
    ⌊(1+ζ)*(ns i : ℝ)*Real.log (ns i)⌋₊
  exact add_le_add hb hb
noncomputable def f16 {n : ℕ} (p : unitInterval) (ω : Profile n × Admissibility n)
    (M : PartialMatching n) : ℝ :=
  (totalHusbandRank ω.1 ω.2 M : ℝ) / Real.sqrt ((p : ℝ)*(n : ℝ)^3)
lemma d10 {α : Type*} {R : α → α → Prop} (ok : α → Prop) (q : α → ℝ)
    (a t : ℝ) (ht : t ≤ 2) {M N : α}
    (hchain : Relation.ReflTransGen R M N)
    (hstep : ∀ {U V},R U V → ok V ∧ (q U ≤ 2 → q V - q U ≤ a))
    (hM : q M < t) (hN : t ≤ q N) :
    ∃ V,ok V ∧ t ≤ q V ∧ q V ≤ t+a:=by
  induction hchain with
  | refl=>exact (not_lt_of_ge hN hM).elim
  | @tail U V hMU hUV ih =>
    by_cases hU : t ≤ q U
    · exact ih hU
    · have hu : q U < t:=lt_of_not_ge hU
      have hh:=hstep hUV
      exact ⟨V,hh.1,hN,by linarith [hh.2 (hu.le.trans ht)]⟩
lemma a66 {q r t η a : ℝ} (ht : 2/3 ≤ t)
    (hq : t ≤ q) (hQa : q ≤ t+a) (hp : |q*r-1| ≤ η) :
    |r-t⁻¹| ≤ (3/2)*η+(9/4)*a:=by
  have ht' : 0 < t:=(by norm_num : (0:ℝ) < 2/3).trans_le ht
  have hq' : 0 < q:=ht'.trans_le hq
  have hqinv : q⁻¹ ≤ 3/2:=by rw [← one_div]; exact (div_le_iff₀ hq').2 (by linarith)
  have htinv : t⁻¹ ≤ 3/2:=by rw [← one_div]; exact (div_le_iff₀ ht').2 (by linarith)
  have hinv : (q*t)⁻¹ ≤ 9/4:=by
    rw [mul_inv]
    calc
      _ ≤ (3/2 : ℝ)*(3/2):=mul_le_mul hqinv htinv (inv_nonneg.mpr ht'.le) (by norm_num)
      _=_:=by norm_num
  have he : r-t⁻¹=(q*r-1)*q⁻¹+(t-q)*(q*t)⁻¹:=by field_simp; ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (inv_pos.mpr hq'),
    abs_of_pos (inv_pos.mpr (mul_pos hq' ht')),abs_of_nonpos (sub_nonpos.mpr hq)]
  exact add_le_add (by
    have hh:=mul_le_mul hp hqinv (inv_nonneg.mpr hq'.le) ((abs_nonneg _).trans hp)
    simpa [mul_comm] using hh) (by
      have hh:=mul_le_mul (show -(t-q) ≤ a by linarith) hinv
        (inv_nonneg.mpr (mul_pos hq' ht').le) (by linarith)
      simpa [mul_comm] using hh)
lemma a28 {n : ℕ} (hn : 0 < n) (p : unitInterval) (hp : 0 < (p : ℝ))
    (ω : Profile n × Admissibility n) {ε η a : ℝ} (hη : η ≤ ε)
    (ha : a ≤ ε) (hclose : (3/2)*η+(9/4)*a ≤ ε)
    (hprod : ∀ M : PartialMatching n,IsPartialStable ω.1 ω.2 M →
      |f30 p ω M*f16 p ω M - 1| ≤ η)
    (hjump : ∀ M N : Matching n,IsPartialStable ω.1 ω.2 M.toPartialMatching →
      f30 p ω M.toPartialMatching ≤ 2 → e57 ω.1 ω.2 M N →
      f30 p ω N.toPartialMatching - f30 p ω M.toPartialMatching ≤ a)
    {M N : Matching n} (hM : f30 p ω M.toPartialMatching < 2/3)
    (hN : 3/2 < f30 p ω N.toPartialMatching)
    (hchain : Relation.ReflTransGen
      (fun M N=>IsPartialStable ω.1 ω.2 M.toPartialMatching ∧
        IsPartialStable ω.1 ω.2 N.toPartialMatching ∧ e57 ω.1 ω.2 M N) M N) :
    ω ∈ hyperbolaEvent n p ε:=by
  refine ⟨hn,hp,fun U hU=>(hprod U hU).trans hη,?_⟩
  intro t ht
  let q (U : Matching n):=f30 p ω U.toPartialMatching
  obtain ⟨V,hV,htV,hVt⟩:=d10 (fun U =>
    IsPartialStable ω.1 ω.2 U.toPartialMatching) q a t (ht.2.trans (by norm_num))
    hchain (fun {U W} hUW=>⟨hUW.2.1,fun hq=>hjump U W hUW.1 hq hUW.2.2⟩)
    (hM.trans_le ht.1) (ht.2.trans hN.le)
  refine ⟨V.toPartialMatching,hV,max_le ?_ ?_⟩
  · change |q V - t| ≤ ε
    rw [abs_of_nonneg (sub_nonneg.mpr htV)]
    linarith
  · exact (a66 ht.1 htV hVt (hprod _ hV)).trans hclose
def d62 {n : ℕ} (p : unitInterval) (η : ℝ) : Set (Profile n × Admissibility n) :=
  {ω | ∃ M : PartialMatching n,IsPartialStable ω.1 ω.2 M ∧
    η < |f30 p ω M*f16 p ω M - 1|}
lemma a74 {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    (p : ℕ → unitInterval) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ i in atTop,(9/4 : ℝ)*(1+δ)*(Real.log (ns i))^2 ≤ (p i : ℝ)*(ns i : ℝ))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun i=>marketLaw (ns i) (p i) (d62 (p i) η)) atTop (𝓝 0):=by
  let a : ℝ:=min (1/2) (η/8)
  have ha : 0 < a:=lt_min (by norm_num) (by positivity)
  have hc:=d65 hns p hδ h
  have hbad₁:=e26 hns p hδ h
  have hbad₂:=c28 hns p hc ha
  have hb:=hbad₁.add hbad₂
  simp only [add_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _=>bot_le) ?_
  filter_upwards [hns.eventually_ge_atTop 1,hc.eventually_ge_atTop (1 : ℝ)] with i hn hi
  let μ:=e45 (ns i) (p i)
  let U:={ω : Profile (ns i) × Admissibility (ns i) |
    ∃ M : PartialMatching (ns i),IsPartialStable ω.1 ω.2 M ∧ M.pairs.card ≠ ns i}
  have hM:=a40 (ns i) (p i)
  have hU : MeasurableSet U:=MeasurableSet.of_discrete
  have hp : 0 < (p i : ℝ):=(mul_pos_iff_of_pos_right (by exact_mod_cast hn : (0 : ℝ) < ns i)).mp
    (zero_lt_one.trans_le hi)
  rw [← hM.measure_preimage (MeasurableSet.of_discrete : MeasurableSet (d62 (p i) η)).nullMeasurableSet]
  let V:={z : d51 (ns i) | ∃ M : PartialMatching (ns i),
    IsPartialStable (c18 z).1 (c18 z).2 M ∧
    M.pairs.card=ns i ∧
      ¬ (0 < ∑ e ∈ M.pairs,(z e).2.1 ∧ 0 < ∑ e ∈ M.pairs,(z e).2.2 ∧
        |(totalWifeRank (c18 z).1 (c18 z).2 M : ℝ) /
          ((p i : ℝ)*(ns i : ℝ)*∑ e ∈ M.pairs,(z e).2.1) - 1| ≤ a ∧
        |(totalHusbandRank (c18 z).1 (c18 z).2 M : ℝ) /
          ((p i : ℝ)*(ns i : ℝ)*∑ e ∈ M.pairs,(z e).2.2) - 1| ≤ a ∧
        |(p i : ℝ)*(∑ e ∈ M.pairs,(z e).2.1)*(∑ e ∈ M.pairs,(z e).2.2) / (ns i : ℝ) - 1| ≤ a)}
  refine (measure_mono (t:=(c18 ⁻¹' U) ∪ V) ?_).trans
    ((measure_union_le _ _).trans_eq ?_)
  · rintro z ⟨M,hs,hbad⟩
    by_cases hcard : M.pairs.card=ns i
    · apply Or.inr
      refine ⟨M,hs,hcard,?_⟩
      rintro ⟨hX,hY,hW,hH,hXY⟩
      exact (not_lt_of_ge (e35 hp (by exact_mod_cast hn) hX hY hW hH hXY)) hbad
    · exact Or.inl ⟨M,hs,hcard⟩
  · rw [hM.measure_preimage hU.nullMeasurableSet]
    rfl
lemma a36 {n : ℕ} {P : Profile n} {A : Admissibility n} {M N : Matching n}
    (hM : IsPartialStable P A M.toPartialMatching)
    (hchain : Relation.ReflTransGen
      (fun U V=>e57 P A U V ∧ IsPartialStable P A V.toPartialMatching ∧
        totalWifeRank P A U.toPartialMatching < totalWifeRank P A V.toPartialMatching) M N) :
    Relation.ReflTransGen (fun U V=>IsPartialStable P A U.toPartialMatching ∧
      IsPartialStable P A V.toPartialMatching ∧ e57 P A U V) M N:=by
  suffices hs : IsPartialStable P A N.toPartialMatching ∧
      Relation.ReflTransGen (fun U V=>IsPartialStable P A U.toPartialMatching ∧
        IsPartialStable P A V.toPartialMatching ∧ e57 P A U V) M N from hs.2
  induction hchain with
  | refl=>exact ⟨hM,.refl⟩
  | tail _ hUV ih=>exact ⟨hUV.2.1,ih.2.tail ⟨ih.1,hUV.2.1,hUV.1⟩⟩
lemma d33 {n : ℕ} (hn : 1 < n) (p : unitInterval)
    (ω : Profile n × Admissibility n) {δ ζ b η a ε : ℝ} (hδ : 0 < δ) (hζ : 0 < ζ)
    (hb : b=2*(1+ζ)/(3*Real.sqrt (1+δ))) (hb₀ : 0 < b) (hb₁ : b < 2/3)
    (hc : (9/4)*(1+δ)*(Real.log (n : ℝ))^2 ≤ (p : ℝ)*(n : ℝ))
    (hη₀ : 0 ≤ η) (hη₁ : η < 1-(3/2)*b) (hη : η ≤ ε) (ha : a ≤ ε)
    (herr : (3/2)*η+(9/4)*a ≤ ε)
    (hend : b6 ω ζ)
    (hprod : ω ∉ d62 p η) (hjump : ω ∉ d82 p a) :
    ω ∈ hyperbolaEvent n p ε:=by
  have hnR : (1 : ℝ) < n:=by exact_mod_cast hn
  have hlog:=Real.log_pos hnR
  have hcpos : 0 < (p : ℝ)*(n : ℝ):=(by positivity : 0 <
    (9/4 : ℝ)*(1+δ)*(Real.log (n : ℝ))^2).trans_le hc
  have hp : 0 < (p : ℝ):=pos_of_mul_pos_left hcpos (Nat.cast_nonneg n)
  obtain ⟨M,N,hM,hN,hW,hH,hbest⟩:=hend
  have hprod' (U : PartialMatching n) (hU : IsPartialStable ω.1 ω.2 U) :
      |f30 p ω U*f16 p ω U - 1| ≤ η :=
    le_of_not_gt (fun h=>hprod ⟨U,hU,h⟩)
  have hqdefs (U : PartialMatching n) :
      f30 p ω U=(totalWifeRank ω.1 ω.2 U : ℝ)/(n*Real.sqrt ((p : ℝ)*n)):=by
    rw [f30,c12]
  have hrdefs (U : PartialMatching n) :
      f16 p ω U=(totalHusbandRank ω.1 ω.2 U : ℝ)/(n*Real.sqrt ((p : ℝ)*n)):=by
    rw [f16,c12]
  have hbprod : |b⁻¹*b - 1| ≤ η:=by rw [inv_mul_cancel₀ hb₀.ne',sub_self,abs_zero]; exact hη₀
  obtain ⟨hW',hH',_⟩:=d79 hδ hζ hnR hc hb hb₀ hW hH hbprod hb₀ le_rfl hη₁
  have hqM : f30 p ω M.toPartialMatching < 2/3:=by rw [hqdefs]; exact hW'.trans_lt hb₁
  have hrN : f16 p ω N.toPartialMatching ≤ b:=by rw [hrdefs]; exact hH'
  have hrpos : 0 < f16 p ω N.toPartialMatching:=by
    have hnon : 0 ≤ f16 p ω N.toPartialMatching:=by rw [hrdefs]; positivity
    by_contra hnot
    have he : f16 p ω N.toPartialMatching=0:=le_antisymm (le_of_not_gt hnot) hnon
    have hh:=hprod' N.toPartialMatching hN
    rw [he,mul_zero,zero_sub,abs_neg,abs_one] at hh
    linarith
  have hqN:=(d79 hδ hζ hnR hc hb hb₀ hW hH
    (hprod' _ hN) hrpos hrN hη₁).2.2
  exact a28 (by omega) p hp ω hη ha herr hprod'
    (fun U V hU hq hrot=>le_of_not_gt fun h=>hjump ⟨U,V,hU,hq,hrot,h⟩)
    hqM hqN (a36 hM (e6 hN hbest M hM))
lemma d9 (hCoupon : c36) (hJump : c96) :
    f19:=by
  intro δ hδ ε hε ns hns p hc
  obtain ⟨ζ,b,hζ,hb₀,hb₁,hb⟩:=a97 hδ
  let η:=min (ε/8) ((1-(3/2)*b)/2)
  let a:=ε/8
  have hη₀ : 0 < η:=lt_min (by positivity) (by linarith)
  have hη₁ : η < 1-(3/2)*b:=(min_le_right _ _).trans_lt (by linarith)
  have hη : η ≤ ε:=(min_le_left _ _).trans (by linarith)
  have ha₀ : 0 < a:=by positivity
  have ha : a ≤ ε:=by dsimp [a]; linarith
  have herr : (3/2)*η+(9/4)*a ≤ ε:=by
    dsimp [a]
    linarith [min_le_left (ε/8) ((1-(3/2)*b)/2)]
  let A i:=d62 (n:=ns i) (p i) η
  let B i:=d82 (n:=ns i) (p i) a
  let C i:={ω : Profile (ns i) × Admissibility (ns i) |
    ∃ M : PartialMatching (ns i),IsPartialStable ω.1 ω.2 M ∧ M.pairs.card ≠ ns i}
  let D i:={ω : Profile (ns i) × Admissibility (ns i) |
    (∀ M : PartialMatching (ns i),IsPartialStable ω.1 ω.2 M → M.pairs.card=ns i) ∧
      ¬ b6 ω ζ}
  have hA:=a74 hns p hδ hc hη₀
  have hB:=hJump hns p δ hδ hc a ha₀
  have hC:=e26 hns p hδ hc
  have hD:=hCoupon hns p ζ hζ
  have htotal : Tendsto (fun i =>
      (marketLaw (ns i) (p i) (A i)+marketLaw (ns i) (p i) (B i)) +
      (marketLaw (ns i) (p i) (C i)+marketLaw (ns i) (p i) (D i))) atTop (𝓝 0):=by
    simpa only [add_zero] using (hA.add hB).add (hC.add hD)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htotal
    (Eventually.of_forall fun _=>bot_le) ?_
  filter_upwards [hc,hns.eventually_ge_atTop 2] with i hci hni
  refine (measure_mono (t:=(A i ∪ B i) ∪ (C i ∪ D i)) ?_).trans
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) (measure_union_le _ _)))
  intro ω hω
  by_contra hz
  have hpA : ω ∉ A i:=fun hh=>hz (Or.inl (Or.inl hh))
  have hpB : ω ∉ B i:=fun hh=>hz (Or.inl (Or.inr hh))
  have hpC : ω ∉ C i:=fun hh=>hz (Or.inr (Or.inl hh))
  have hpD : ω ∉ D i:=fun hh=>hz (Or.inr (Or.inr hh))
  have hcomp (M : PartialMatching (ns i)) (hM : IsPartialStable ω.1 ω.2 M) :
      M.pairs.card=ns i:=by
    by_contra hnot
    exact hpC ⟨M,hM,hnot⟩
  have hend : b6 ω ζ:=by
    by_contra hnot
    exact hpD ⟨hcomp,hnot⟩
  exact hω (d33 (by omega) (p i) ω hδ hζ hb hb₀ hb₁ hci hη₀.le
    hη₁ hη ha herr hend hpA hpB)
lemma aux_upper_sequence : f19 :=
  d9 f13 e39

end PittelHyperbola

theorem OMA.solution : OMA.R_Arxiv_2406_10319_pittel_hyperbola_threshold_R1.H1 := by
  intro η hη ε hε
  refine PittelHyperbola.aux_sequence_to_isup
    (fun n (p : {p : unitInterval // (9 / 4 : ℝ) * (1 + η) * (Real.log n) ^ 2 / n ≤ (p : ℝ)}) =>
      Arxiv.«2406.10319».marketLaw n p.1 (Arxiv.«2406.10319».hyperbolaEvent n p.1 ε)ᶜ) ?_
  intro ns hns p
  have hns' : Filter.Tendsto ns Filter.atTop Filter.atTop := hns.tendsto_atTop
  refine PittelHyperbola.aux_upper_sequence η hη ε hε hns' (fun i => (p i).1) ?_
  filter_upwards [hns'.eventually (Filter.eventually_gt_atTop 0)] with i hi
  have hni : (0 : ℝ) < (ns i : ℝ) := by exact_mod_cast hi
  exact (div_le_iff₀ hni).mp (p i).2
