import OMAStatements.S_kahn_neiman_normalized_matching_interval_urns

/-!
Proof strategy: establish log-concavity and odds monotonicity by marking a ball.
Then simultaneously induct on the count-vector comparison and insertion comparison.
The latter uses a scalar transport between truncated adjacent rank laws. Finally
compare increasing label tests through their conditional expectation on each
outside count vector, and pass to nonnegative weights by continuity.
-/

open Finset
open scoped BigOperators
namespace UrnCore
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
noncomputable def count (f : I→J) (j : J) : ℤ := ∑ i, if f i=j then 1 else 0
def delta (j : J) (v : J) : ℤ := if j=v then 1 else 0
noncomputable def weight (p : I→J→ℝ) (f : I→J) := ∏ i,p i (f i)
def InBox (lo hi : J→ℤ) (f : I→J) : Prop := ∀ j, lo j ≤ count f j ∧ count f j ≤ hi j
noncomputable instance (lo hi : J→ℤ) (f : I→J) : Decidable (InBox lo hi f) := by unfold InBox; infer_instance
noncomputable def mass (p : I→J→ℝ) (lo hi : J→ℤ) (F : (I→J)→ℝ) : ℝ :=
  ∑ f, if InBox lo hi f then weight p f * F f else 0
noncomputable def total (p : I→J→ℝ) (lo hi : J→ℤ) := mass p lo hi (fun _=>1)
noncomputable def avg (p : I→J→ℝ) (lo hi : J→ℤ) (F : (I→J)→ℝ) := mass p lo hi F / total p lo hi
def insertAt (i : I) (j : J) (f : {a : I // a≠i}→J) : I→J := (Equiv.funSplitAt i J).symm (j,f)
def trim (i : I) (p : I→J→ℝ) : {a : I // a≠i}→J→ℝ := fun a=>p a
lemma insert_same (i : I) (j : J) (f : {a : I // a≠i}→J) : insertAt i j f i=j := by simp [insertAt,Equiv.funSplitAt]
lemma insert_other (i : I) (j : J) (f : {a : I // a≠i}→J) (a : {a : I // a≠i}) :
    insertAt i j f a=f a := by
  simp [insertAt,Equiv.funSplitAt,a.property]
lemma sum_split (g : I→ℤ) (i : I) : ∑ a,g a = g i + ∑ a : {a : I // a≠i},g a := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),add_comm]
  rw [Finset.sum_subtype] 
  simp
lemma product_split (g : I→ℝ) (i : I) : ∏ a,g a = g i * ∏ a : {a : I // a≠i},g a := by
  classical
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),mul_comm]
  rw [Finset.prod_subtype]
  simp
lemma count_insert (i : I) (j : J) (f : {a : I // a≠i}→J) (v : J) :
    count (insertAt i j f) v=count f v+delta j v := by
  unfold count delta
  rw [sum_split (fun a=>if insertAt i j f a=v then (1:ℤ) else 0) i,insert_same]
  simp_rw [insert_other]
  ring
lemma weight_insert (p : I→J→ℝ) (i : I) (j : J) (f : {a : I // a≠i}→J) :
    weight p (insertAt i j f)=p i j*weight (trim i p) f := by
  unfold weight trim
  rw [product_split (fun a=>p a (insertAt i j f a)) i,insert_same]
  simp_rw [insert_other]
lemma box_insert (i : I) (j : J) (f : {a : I // a≠i}→J) (lo hi : J→ℤ) :
    InBox lo hi (insertAt i j f) ↔ InBox (lo-delta j) (hi-delta j) f := by
  unfold InBox
  simp_rw [count_insert,Pi.sub_apply]
  constructor <;> intro h v <;> obtain ⟨h1,h2⟩ := h v <;> constructor <;> omega
lemma mass_split (p : I→J→ℝ) (lo hi : J→ℤ) (F : (I→J)→ℝ) (i : I) :
    mass p lo hi F = ∑ j,p i j * mass (trim i p) (lo-delta j) (hi-delta j) (fun f=>F (insertAt i j f)) := by
  classical
  unfold mass
  let E := Equiv.funSplitAt i J
  rw [← (Fintype.sum_equiv E.symm _ _ (fun _=>rfl)),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f hf
  change (if InBox lo hi (insertAt i j f) then weight p (insertAt i j f)*F (insertAt i j f) else 0) = _
  by_cases h : InBox (lo-delta j) (hi-delta j) f
  · rw [if_pos ((box_insert i j f lo hi).mpr h),if_pos h,weight_insert]; ring
  · rw [if_neg (fun H=>h ((box_insert i j f lo hi).mp H)),if_neg h,mul_zero]
lemma mass_nonneg (p : I→J→ℝ) (hp : ∀ i j,0 ≤ p i j) (lo hi : J→ℤ) (F : (I→J)→ℝ)
    (hF : ∀ f,0 ≤ F f) : 0 ≤ mass p lo hi F := by
  unfold mass
  apply Finset.sum_nonneg
  intro f hf
  split
  · exact mul_nonneg (Finset.prod_nonneg fun i hi=>hp i _) (hF f)
  · norm_num
lemma total_nonneg (p : I→J→ℝ) (hp : ∀ i j,0 ≤ p i j) (lo hi : J→ℤ) : 0 ≤ total p lo hi :=
  mass_nonneg p hp lo hi _ fun _=>by norm_num
lemma mass_congr (p : I→J→ℝ) (lo hi : J→ℤ) {F G : (I→J)→ℝ}
    (h : ∀ f, InBox lo hi f → F f=G f) : mass p lo hi F=mass p lo hi G := by
  unfold mass
  apply Finset.sum_congr rfl
  intro f hf
  split
  · rw [h f ‹_›]
  · rfl
lemma mass_mono (p : I→J→ℝ) (hp : ∀ i j,0 ≤ p i j) (lo hi : J→ℤ) {F G : (I→J)→ℝ}
    (h : ∀ f, InBox lo hi f → F f ≤ G f) : mass p lo hi F ≤ mass p lo hi G := by
  unfold mass
  apply Finset.sum_le_sum
  intro f hf
  split
  · exact mul_le_mul_of_nonneg_left (h f ‹_›) (Finset.prod_nonneg fun i hi=>hp i _)
  · rfl
lemma mass_mark (p : I→J→ℝ) (lo hi : J→ℤ) (F : (I→J)→ℝ) (j : J) (k : ℤ)
    (hlo : lo j=k) (hhi : hi j=k) :
    (k:ℝ)*mass p lo hi F = ∑ i,p i j * mass (trim i p) (lo-delta j) (hi-delta j) (fun f=>F (insertAt i j f)) := by
  classical
  have he (i : I) : p i j * mass (trim i p) (lo-delta j) (hi-delta j) (fun f=>F (insertAt i j f)) =
      mass p lo hi (fun f=>if f i=j then F f else 0) := by
    rw [mass_split _ _ _ _ i]
    rw [Finset.sum_eq_single j]
    · simp only [insert_same,if_true]
    · intro v hv hvj
      simp only [insert_same,if_neg hvj,mul_ite,mul_zero]
      unfold mass
      simp
    · simp
  simp_rw [he]
  unfold mass
  rw [Finset.mul_sum,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f hf
  by_cases h : InBox lo hi f
  · simp only [if_pos h]
    have hc : count f j=k := by have hh := h j; rw [hlo,hhi] at hh; omega
    have hcast : (∑ i, if f i=j then (1:ℝ) else 0)=(k:ℝ) := by
      have hh := congrArg (fun x : ℤ=>(x:ℝ)) hc
      unfold count at hh
      push_cast at hh
      simpa using hh
    calc
      _=(∑ i,if f i=j then (1:ℝ) else 0)*(weight p f*F f) := by rw [hcast]
      _=_ := by rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i hi; split <;> ring
  · simp [h]
end UrnCore

open Finset
open scoped BigOperators
namespace UrnScalar
def cdf (p : ℕ→ℝ) (k : ℕ) := ∑ i∈range k,p i
def a (p q : ℕ→ℝ) (k : ℕ) := cdf p (k+1)-cdf q k
def b (p q : ℕ→ℝ) (k : ℕ) := cdf q k-cdf p k
lemma cdf_succ (p : ℕ→ℝ) (k : ℕ) : cdf p (k+1)=cdf p k+p k := sum_range_succ p k
lemma a_nonneg {p q : ℕ→ℝ} (h : ∀ k,cdf q k ≤ cdf p (k+1)) (k : ℕ) : 0 ≤ a p q k := sub_nonneg.mpr (h k)
lemma b_nonneg {p q : ℕ→ℝ} (h : ∀ k,cdf p k ≤ cdf q k) (k : ℕ) : 0 ≤ b p q k := sub_nonneg.mpr (h k)
lemma row (p q : ℕ→ℝ) (k : ℕ) : p k=a p q k+b p q k := by unfold a b; rw [cdf_succ]; ring
lemma col (p q : ℕ→ℝ) (k : ℕ) : q k=a p q k+b p q (k+1) := by unfold a b; rw [cdf_succ q]; ring
lemma b_zero (p q : ℕ→ℝ) : b p q 0=0 := by simp [b,cdf]
lemma b_end {p q : ℕ→ℝ} {N : ℕ} (h : cdf p N=cdf q N) : b p q N=0 := by unfold b; rw [h,sub_self]
theorem transport {p q F G : ℕ→ℝ} {N : ℕ}
    (ha : ∀ k,cdf q k ≤ cdf p (k+1))
    (hb : ∀ k,cdf p k ≤ cdf q k)
    (hN : cdf p N=cdf q N)
    (h1 : ∀ k∈range N, 0<a p q k → F k ≤ G k)
    (h2 : ∀ k∈range N, 0<b p q k → F k ≤ G (k-1)) :
    (∑ k∈range N,p k*F k) ≤ ∑ k∈range N,q k*G k := by
  have ha' := a_nonneg ha
  have hb' := b_nonneg hb
  have hh1 (k) (hk : k∈range N) : a p q k*F k ≤ a p q k*G k := by
    rcases eq_or_lt_of_le (ha' k) with he|he
    · rw [← he,zero_mul,zero_mul]
    · exact mul_le_mul_of_nonneg_left (h1 k hk he) (ha' k)
  have hh2 (k) (hk : k∈range N) : b p q k*F k ≤ b p q k*G (k-1) := by
    rcases eq_or_lt_of_le (hb' k) with he|he
    · rw [← he,zero_mul,zero_mul]
    · exact mul_le_mul_of_nonneg_left (h2 k hk he) (hb' k)
  have hshift : (∑ k∈range N,b p q k*G (k-1))=∑ k∈range N,b p q (k+1)*G k := by
    cases N with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ',Finset.sum_range_succ]
      simp only [b_zero,zero_mul,add_zero,Nat.add_sub_cancel]
      rw [b_end hN,zero_mul,add_zero]
  calc
    _=∑ k∈range N,(a p q k*F k+b p q k*F k) := by apply sum_congr rfl; intro k hk; rw [row p q k]; ring
    _ ≤ ∑ k∈range N,(a p q k*G k+b p q k*G (k-1)) := sum_le_sum fun k hk=>add_le_add (hh1 k hk) (hh2 k hk)
    _=_ := by rw [sum_add_distrib,hshift,← sum_add_distrib]; apply sum_congr rfl; intro k hk; rw [col p q k]; ring
end UrnScalar
namespace UrnScalar
/-- Monotone likelihood-ratio comparison implies cumulative-distribution comparison. -/
lemma cdf_of_cross {p q : ℕ→ℝ} {N : ℕ}
    (hp : cdf p N=1) (hq : cdf q N=1)
    (h : ∀ x y, x<y → y<N → q x*p y ≤ p x*q y)
    {k : ℕ} (hk : k ≤ N) : cdf q k ≤ cdf p k := by
  have hsum : (∑ x∈range k, q x)*(∑ y∈Ico k N,p y) ≤ 
      (∑ x∈range k,p x)*(∑ y∈Ico k N,q y) := by
    simp_rw [Finset.sum_mul_sum]
    apply sum_le_sum
    intro x hx
    apply sum_le_sum
    intro y hy
    exact h x y ((mem_range.mp hx).trans_le (mem_Ico.mp hy).1) (mem_Ico.mp hy).2
  have hp' : (∑ y∈Ico k N,p y)=1-cdf p k := by
    have h := sum_range_add_sum_Ico p hk
    unfold cdf at hp ⊢
    linarith
  have hq' : (∑ y∈Ico k N,q y)=1-cdf q k := by
    have h := sum_range_add_sum_Ico q hk
    unfold cdf at hq ⊢
    linarith
  rw [hp',hq'] at hsum
  change cdf q k*(1-cdf p k) ≤ cdf p k*(1-cdf q k) at hsum
  nlinarith
end UrnScalar

open Finset
open scoped BigOperators
namespace UrnMix
open UrnCore
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
lemma weight_nonneg {p : I→J→ℝ} (hp : ∀ i j,0 ≤ p i j) (f : I→J) : 0 ≤ weight p f := by
  unfold weight
  exact Finset.prod_nonneg fun i hi=>hp i _
lemma total_zero_mass_zero {p : I→J→ℝ} (hp : ∀ i j,0 ≤ p i j) {lo hi : J→ℤ}
    (hz : total p lo hi=0) (F : (I→J)→ℝ) : mass p lo hi F=0 := by
  classical
  unfold total mass at hz
  simp only [mul_one] at hz
  have he (f : I→J) (hf : InBox lo hi f) : weight p f=0 := by
    have hle : (if InBox lo hi f then weight p f else 0) ≤ 
        ∑ g : I→J,if InBox lo hi g then weight p g else 0 :=
      Finset.single_le_sum (f:=fun g : I→J=>if InBox lo hi g then weight p g else 0)
        (fun g hg=>by split; exact weight_nonneg hp g; norm_num) (Finset.mem_univ f)
    rw [hz,if_pos hf] at hle
    exact le_antisymm hle (weight_nonneg hp f)
  unfold mass
  apply Finset.sum_eq_zero
  intro f hf
  split
  · rw [he f ‹_›,zero_mul]
  · rfl
lemma avg_le_iff_mass_le {p : I→J→ℝ} {lo hi : J→ℤ} {F : (I→J)→ℝ} {c : ℝ}
    (hz : 0<total p lo hi) : avg p lo hi F ≤ c ↔ mass p lo hi F ≤ c*total p lo hi := by
  unfold avg; exact div_le_iff₀ hz
lemma le_avg_iff_le_mass {p : I→J→ℝ} {lo hi : J→ℤ} {F : (I→J)→ℝ} {c : ℝ}
    (hz : 0<total p lo hi) : c ≤ avg p lo hi F ↔ c*total p lo hi ≤ mass p lo hi F := by
  unfold avg; exact le_div_iff₀ hz
lemma avg_eq_cross {p : I→J→ℝ} {lo hi : J→ℤ} {F : (I→J)→ℝ} {c : ℝ}
    (hz : 0<total p lo hi) : avg p lo hi F=c ↔ mass p lo hi F=c*total p lo hi := by
  unfold avg; exact div_eq_iff (ne_of_gt hz)
lemma total_split (p : I→J→ℝ) (lo hi : J→ℤ) (i : I) :
    total p lo hi = ∑ j,p i j * total (trim i p) (lo-delta j) (hi-delta j) := by
  unfold total
  exact mass_split p lo hi _ i
lemma total_mark (p : I→J→ℝ) (lo hi : J→ℤ) (j : J) (k : ℤ) (hlo : lo j=k) (hhi : hi j=k) :
    (k:ℝ)*total p lo hi = ∑ i,p i j * total (trim i p) (lo-delta j) (hi-delta j) := by
  unfold total
  exact mass_mark p lo hi _ j k hlo hhi
lemma avg_split_le {p : I→J→ℝ} (hp : ∀ i j,0 ≤ p i j) {lo hi : J→ℤ}
    (hz : 0<total p lo hi) (i : I) (F : (I→J)→ℝ) (c : ℝ)
    (h : ∀ j, 0<p i j → 0<total (trim i p) (lo-delta j) (hi-delta j) →
        avg (trim i p) (lo-delta j) (hi-delta j) (fun f=>F (insertAt i j f)) ≤ c) :
    avg p lo hi F ≤ c := by
  rw [avg_le_iff_mass_le hz,mass_split _ _ _ _ i,total_split _ _ _ i,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  by_cases hpi : p i j=0
  · simp [hpi]
  have hp' : 0<p i j := lt_of_le_of_ne (hp i j) (Ne.symm hpi)
  have hpt : ∀ (a : {a : I // a≠i}) j,0 ≤ trim i p a j := fun a j=>hp a j
  have htn := total_nonneg (trim i p) hpt (lo-delta j) (hi-delta j)
  rcases eq_or_lt_of_le htn with hh|hh
  · rw [← hh,total_zero_mass_zero hpt hh.symm]; simp
  · have hc := (avg_le_iff_mass_le hh).mp (h j hp' hh)
    calc
      _ ≤ p i j*(c*total (trim i p) (lo-delta j) (hi-delta j)) := mul_le_mul_of_nonneg_left hc (hp _ _)
      _=_ := by ring
lemma le_avg_mark {p : I→J→ℝ} (hp : ∀ i j,0 ≤ p i j) {lo hi : J→ℤ}
    (hz : 0<total p lo hi) (j : J) {k : ℤ} (hk : 0<k) (hlo : lo j=k) (hhi : hi j=k)
    (F : (I→J)→ℝ) (c : ℝ)
    (h : ∀ i, 0<p i j → 0<total (trim i p) (lo-delta j) (hi-delta j) →
        c ≤ avg (trim i p) (lo-delta j) (hi-delta j) (fun f=>F (insertAt i j f))) :
    c ≤ avg p lo hi F := by
  rw [le_avg_iff_le_mass hz]
  apply le_of_mul_le_mul_left _ (show 0<(k:ℝ) by exact_mod_cast hk)
  rw [mul_left_comm,total_mark _ _ _ _ _ hlo hhi,mass_mark _ _ _ _ _ _ hlo hhi,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hmem
  by_cases hpi : p i j=0
  · simp [hpi]
  have hp' : 0<p i j := lt_of_le_of_ne (hp i j) (Ne.symm hpi)
  have hpt : ∀ (a : {a : I // a≠i}) j,0 ≤ trim i p a j := fun a j=>hp a j
  have htn := total_nonneg (trim i p) hpt (lo-delta j) (hi-delta j)
  rcases eq_or_lt_of_le htn with hh|hh
  · rw [← hh,total_zero_mass_zero hpt hh.symm]; simp
  · have hc := (le_avg_iff_le_mass hh).mp (h i hp' hh)
    calc
      _=p i j*(c*total (trim i p) (lo-delta j) (hi-delta j)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (hp _ _)
lemma mass_neg (p : I→J→ℝ) (lo hi : J→ℤ) (F : (I→J)→ℝ) :
    mass p lo hi (fun f=> -F f)= -mass p lo hi F := by
  unfold mass
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro f hf
  split <;> ring
lemma avg_neg (p : I→J→ℝ) (lo hi : J→ℤ) (F : (I→J)→ℝ) :
    avg p lo hi (fun f=> -F f)= -avg p lo hi F := by unfold avg; rw [mass_neg,neg_div]
lemma le_avg_split {p : I→J→ℝ} (hp : ∀ i j,0 ≤ p i j) {lo hi : J→ℤ}
    (hz : 0<total p lo hi) (i : I) (F : (I→J)→ℝ) (c : ℝ)
    (h : ∀ j, 0<p i j → 0<total (trim i p) (lo-delta j) (hi-delta j) →
        c ≤ avg (trim i p) (lo-delta j) (hi-delta j) (fun f=>F (insertAt i j f))) :
    c ≤ avg p lo hi F := by
  have he := avg_split_le hp hz i (fun f=> -F f) (-c) (fun j hj ht=>by rw [avg_neg]; exact neg_le_neg (h j hj ht))
  rw [avg_neg] at he
  linarith
lemma avg_mark_le {p : I→J→ℝ} (hp : ∀ i j,0 ≤ p i j) {lo hi : J→ℤ}
    (hz : 0<total p lo hi) (j : J) {k : ℤ} (hk : 0<k) (hlo : lo j=k) (hhi : hi j=k)
    (F : (I→J)→ℝ) (c : ℝ)
    (h : ∀ i, 0<p i j → 0<total (trim i p) (lo-delta j) (hi-delta j) →
        avg (trim i p) (lo-delta j) (hi-delta j) (fun f=>F (insertAt i j f)) ≤ c) :
    avg p lo hi F ≤ c := by
  have he := le_avg_mark hp hz j hk hlo hhi (fun f=> -F f) (-c) (fun i hi ht=>by rw [avg_neg]; exact neg_le_neg (h i hi ht))
  rw [avg_neg] at he
  linarith
end UrnMix

open Finset
open scoped BigOperators
namespace UrnSupport
open UrnCore
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
lemma allocation_aux (lo hi : J→ℕ) (m d : ℕ) (hd : m-(∑ j,lo j)=d) (hle : ∀ j,lo j ≤ hi j)
    (hlo : ∑ j,lo j ≤ m) (hhi : m ≤ ∑ j,hi j) :
    ∃ c : J→ℕ, (∀ j,lo j ≤ c j ∧ c j ≤ hi j) ∧ ∑ j,c j=m := by
  induction d generalizing lo with
  | zero =>
    exact ⟨lo,fun j=>⟨le_rfl,hle j⟩,by omega⟩
  | succ d ih =>
    have hlt : ∑ j,lo j < ∑ j,hi j := by omega
    have hj : ∃ j,lo j<hi j := by
      by_contra hn
      push Not at hn
      exact (not_le_of_gt hlt) (Finset.sum_le_sum (fun j _=>hn j))
    obtain ⟨j,hj⟩:=hj
    let lo' := Function.update lo j (lo j+1)
    have hsum : ∑ x,lo' x=(∑ x,lo x)+1 := by
      rw [← Finset.sum_erase_add Finset.univ lo' (Finset.mem_univ j),← Finset.sum_erase_add Finset.univ lo (Finset.mem_univ j)]
      have he : (∑ x∈Finset.univ.erase j,lo' x) = ∑ x∈Finset.univ.erase j,lo x := by
        apply Finset.sum_congr rfl
        intro x hx
        simp [lo',Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      rw [he]
      simp [lo']
      omega
    have hle' (x : J) : lo' x ≤ hi x := by
      by_cases h:x=j
      · subst x; simpa [lo'] using hj
      · simpa [lo',Function.update_of_ne h] using hle x
    have hlo' : ∑ x,lo' x ≤ m := by omega
    obtain ⟨c,hc,hs⟩ := ih lo' (by omega) hle' hlo'
    refine ⟨c,fun x=>⟨?_,(hc x).2⟩,hs⟩
    apply le_trans _ (hc x).1
    by_cases h:x=j
    · subst x; simp [lo']
    · simp [lo',Function.update_of_ne h]
lemma allocation (lo hi : J→ℕ) (m : ℕ) (hle : ∀ j,lo j ≤ hi j)
    (hlo : ∑ j,lo j ≤ m) (hhi : m ≤ ∑ j,hi j) :
    ∃ c : J→ℕ, (∀ j,lo j ≤ c j ∧ c j ≤ hi j) ∧ ∑ j,c j=m :=
  allocation_aux lo hi m _ rfl hle hlo hhi
lemma realize (c : J→ℕ) (h : ∑ j,c j=Fintype.card I) :
    ∃ f : I→J, ∀ j,count f j=(c j:ℤ) := by
  classical
  let E : I ≃ Σ j : J,Fin (c j) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma,h])
  refine ⟨fun i=>(E i).1,?_⟩
  intro j
  unfold count
  rw [Fintype.sum_equiv E _ (fun x : Σ j : J,Fin (c j)=> if x.1=j then 1 else (0:ℤ)) (fun i=>rfl),Fintype.sum_sigma]
  rw [Finset.sum_eq_single j]
  · simp
  · intro x hx hxj; simp [hxj]
  · simp
lemma count_nonneg (f : I→J) (j : J) : 0 ≤ count f j := by
  unfold count
  exact Finset.sum_nonneg fun i _=>by split <;> decide
lemma count_sum (f : I→J) : ∑ j,count f j=(Fintype.card I:ℤ) := by
  classical
  unfold count
  rw [Finset.sum_comm]
  simp
lemma positive_iff (p : I→J→ℝ) (hp : ∀ i j,0<p i j) (lo hi : J→ℤ) :
    0<total p lo hi ↔ ∃ f : I→J, InBox lo hi f := by
  classical
  constructor
  · intro h
    by_contra H
    push Not at H
    simp [total,mass,H] at h
  · rintro ⟨f,hf⟩
    unfold total mass
    apply lt_of_lt_of_le _ (Finset.single_le_sum (f:=fun g : I→J => if InBox lo hi g then weight p g * 1 else 0) (fun g _=>by split; exact mul_nonneg (Finset.prod_nonneg fun i _=>(hp i _).le) zero_le_one; exact le_rfl) (Finset.mem_univ f))
    rw [if_pos hf,mul_one]
    exact Finset.prod_pos fun i _=>hp i _
lemma feasible_iff (lo hi : J→ℤ) :
    (∃ f : I→J, InBox lo hi f) ↔
    (∀ j,max 0 (lo j) ≤ hi j) ∧ (∑ j,max 0 (lo j)) ≤ (Fintype.card I:ℤ) ∧
    (Fintype.card I:ℤ) ≤ ∑ j,hi j := by
  constructor
  · rintro ⟨f,hf⟩
    have hc (j : J) : max 0 (lo j) ≤ count f j := max_le (count_nonneg f j) (hf j).1
    refine ⟨fun j=>(hc j).trans (hf j).2,?_,?_⟩
    · rw [← count_sum f]
      exact Finset.sum_le_sum fun j _=>hc j
    · rw [← count_sum f]
      exact Finset.sum_le_sum fun j _=>(hf j).2
  · rintro ⟨hle,hlo,hhi⟩
    let L : J→ℕ := fun j=>(max 0 (lo j)).toNat
    let H : J→ℕ := fun j=>(hi j).toNat
    have hL (j : J) : (L j:ℤ)=max 0 (lo j) := Int.toNat_of_nonneg (le_max_left _ _)
    have hH (j : J) : (H j:ℤ)=hi j := Int.toNat_of_nonneg ((le_max_left _ _).trans (hle j))
    have hh (j : J) : L j ≤ H j := by exact_mod_cast (show (L j:ℤ) ≤ (H j:ℤ) by rw [hL,hH];exact hle j)
    have hl : ∑ j,L j ≤ Fintype.card I := by
      exact_mod_cast (show ((∑ j,L j:ℕ):ℤ) ≤ (Fintype.card I:ℤ) by push_cast; simp_rw [hL]; exact hlo)
    have hu : Fintype.card I ≤ ∑ j,H j := by
      exact_mod_cast (show (Fintype.card I:ℤ) ≤ ((∑ j,H j:ℕ):ℤ) by push_cast; simp_rw [hH]; exact hhi)
    obtain ⟨c,hc,hs⟩:=allocation L H _ hh hl hu
    obtain ⟨f,hf⟩:=realize (I:=I) c hs
    refine ⟨f,fun j=>?_⟩
    rw [hf]
    have ha : (L j:ℤ) ≤ (c j:ℤ) := by exact_mod_cast (hc j).1
    have hb : (c j:ℤ) ≤ (H j:ℤ) := by exact_mod_cast (hc j).2
    rw [hL] at ha
    rw [hH] at hb
    exact ⟨(le_max_right _ _).trans ha,hb⟩
noncomputable def rankMass (p : I→J→ℝ) (lo hi : J→ℤ) (j : J) (k : ℤ) :=
  total p (Function.update lo j k) (Function.update hi j k)
lemma rank_nonneg (p : I→J→ℝ) (hp : ∀ i j,0 ≤ p i j) (lo hi : J→ℤ) (j : J) (k : ℤ) :
    0 ≤ rankMass p lo hi j k := total_nonneg p hp _ _
lemma update_sum (g : J→ℤ) (j : J) (k : ℤ) :
    ∑ v,Function.update g j k v=k+∑ v∈univ.erase j,g v := by
  rw [← Finset.sum_erase_add _ _ (mem_univ j)]
  have he : (∑ v∈univ.erase j,Function.update g j k v)=(∑ v∈univ.erase j,g v) := by
    apply sum_congr rfl
    intro v hv
    simp [Function.update_of_ne (ne_of_mem_erase hv)]
  rw [he,Function.update_self,add_comm]
lemma rank_positive (p : I→J→ℝ) (hp : ∀ i j,0<p i j) (lo hi : J→ℤ) (j : J) (k : ℤ) :
    0<rankMass p lo hi j k ↔
    (∀ v, v≠j → max 0 (lo v) ≤ hi v) ∧
    max 0 ((Fintype.card I:ℤ)-∑ v∈univ.erase j,hi v) ≤ k ∧
    k ≤ (Fintype.card I:ℤ)-∑ v∈univ.erase j,max 0 (lo v) := by
  unfold rankMass
  rw [positive_iff p hp,feasible_iff]
  have hh : (∀ v,max 0 (Function.update lo j k v) ≤ Function.update hi j k v) ↔
      0 ≤ k ∧ ∀ v,v≠j → max 0 (lo v) ≤ hi v := by
    constructor
    · intro H
      refine ⟨?_,fun v hv=>?_⟩
      · simpa using H j
      · simpa [Function.update_of_ne hv] using H v
    · rintro ⟨hk,H⟩ v
      by_cases hv:v=j
      · subst v; simpa using hk
      · simpa [Function.update_of_ne hv] using H v hv
  rw [hh,update_sum]
  have hl : (fun v=>max 0 (Function.update lo j k v))=
      Function.update (fun v=>max 0 (lo v)) j (max 0 k) := by
    funext v
    by_cases hv:v=j
    · subst v; simp
    · simp [Function.update_of_ne hv]
  rw [hl,update_sum]
  constructor
  · rintro ⟨⟨hk,H⟩,h1,h2⟩
    rw [max_eq_right hk] at h1
    exact ⟨H,max_le hk (by omega),by omega⟩
  · rintro ⟨H,h1,h2⟩
    have hk : 0 ≤ k := (le_max_left _ _).trans h1
    have hl := (le_max_right _ _).trans h1
    exact ⟨⟨hk,H⟩,by rw [max_eq_right hk]; omega,by omega⟩
lemma rank_gap (p : I→J→ℝ) (hp : ∀ i j,0<p i j) (lo hi : J→ℤ) (j : J) {k l r : ℤ}
    (hk : 0<rankMass p lo hi j k) (hl : 0<rankMass p lo hi j l) (hkr : k ≤ r) (hrl : r ≤ l) :
    0<rankMass p lo hi j r := by
  rw [rank_positive p hp] at hk hl ⊢
  exact ⟨hk.1,hk.2.1.trans hkr,hrl.trans hl.2.2⟩
end UrnSupport

open Finset
open scoped BigOperators
namespace UrnRatio
open UrnCore UrnSupport
lemma ratio_chain (w : ℤ→ℝ) (hn : ∀ k,0 ≤ w k)
    (hg : ∀ k l r, 0<w k → 0<w l → k ≤ r → r ≤ l → 0<w r)
    (hlc : ∀ k,w (k+1)*w (k-1) ≤ w k*w k) :
    ∀ k l,k ≤ l → w k*w (l+1) ≤ w (k+1)*w l := by
  intro k l hkl
  by_cases h : 0<w k*w (l+1)
  · have hk : 0<w k := by nlinarith [hn k,hn (l+1)]
    have hl : 0<w (l+1) := by nlinarith [hn k,hn (l+1)]
    have hh : ∀ d : ℕ, k+(d:ℤ) ≤ l → w (k+(d:ℤ)+1)/w (k+(d:ℤ)) ≤ w (k+1)/w k := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        intro hd
        have hds : (d:ℤ) ≥ 0 := by positivity
        have h0 : 0<w (k+(d:ℤ)) := hg k (l+1) _ hk hl (by omega) (by omega)
        have h1 : 0<w (k+(d:ℤ)+1) := hg k (l+1) _ hk hl (by omega) (by omega)
        have he := hlc (k+(d:ℤ)+1)
        have hE : w (k+(d:ℤ)+1+1)/w (k+(d:ℤ)+1) ≤ w (k+(d:ℤ)+1)/w (k+(d:ℤ)) := by
          apply (div_le_div_iff₀ h1 h0).mpr
          simpa only [add_sub_cancel_right] using he
        have hi := ih (by omega)
        simpa only [Nat.cast_succ,← add_assoc] using hE.trans hi
    have hr := hh (l-k).toNat (by omega)
    have ha : k+((l-k).toNat:ℤ)=l := by omega
    rw [ha] at hr
    have hpos : 0<w l := hg k (l+1) l hk hl hkl (by omega)
    have hcross := (div_le_div_iff₀ hpos hk).mp hr
    nlinarith
  · exact (le_of_not_gt h).trans (mul_nonneg (hn _) (hn _))
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
def BoxLE (lo hi lo' hi' : J→ℤ) : Prop := lo ≤ lo' ∧ hi ≤ hi'
def OddsMono (p : I→J→ℝ) : Prop :=
  ∀ lo hi lo' hi' j k, BoxLE lo hi lo' hi' →
    rankMass p lo hi j k * rankMass p lo' hi' j (k+1)  ≤ 
    rankMass p lo hi j (k+1) * rankMass p lo' hi' j k
def LC (p : I→J→ℝ) : Prop :=
  ∀ lo hi j k, rankMass p lo hi j (k+1)*rankMass p lo hi j (k-1) ≤ 
    rankMass p lo hi j k*rankMass p lo hi j k
def Combined (p : I→J→ℝ) : Prop :=
  ∀ lo hi lo' hi' j k l, BoxLE lo hi lo' hi' → k ≤ l →
    rankMass p lo hi j k * rankMass p lo' hi' j (l+1)  ≤ 
    rankMass p lo hi j (k+1) * rankMass p lo' hi' j l
lemma combined_of (p : I→J→ℝ) (hp : ∀ i j,0<p i j) (hm : OddsMono p) (hc : LC p) :
    Combined p := by
  intro lo hi lo' hi' j k l hbox hkl
  let w:=rankMass p lo hi j
  let z:=rankMass p lo' hi' j
  change w k*z (l+1) ≤ w (k+1)*z l
  have hpn : ∀ i j,0 ≤ p i j := fun i j=>(hp i j).le
  have wn := rank_nonneg p hpn lo hi j
  have zn := rank_nonneg p hpn lo' hi' j
  by_cases h : 0<w k*z (l+1)
  · have hk : 0<w k := by nlinarith [wn k,zn (l+1)]
    have hl : 0<z (l+1) := by nlinarith [wn k,zn (l+1)]
    have hlo : ∑ v∈univ.erase j,max 0 (lo v)  ≤  ∑ v∈univ.erase j,max 0 (lo' v) :=
      sum_le_sum fun v _=>max_le_max le_rfl (hbox.1 v)
    have hhi : ∑ v∈univ.erase j,hi v  ≤  ∑ v∈univ.erase j,hi' v :=
      sum_le_sum fun v _=>hbox.2 v
    have hK := (rank_positive p hp lo hi j k).mp hk
    have hL := (rank_positive p hp lo' hi' j (l+1)).mp hl
    have hwL : 0<w (l+1) := (rank_positive p hp lo hi j (l+1)).mpr
      ⟨hK.1,by omega,by omega⟩
    have hw : 0<w l := rank_gap p hp lo hi j hk hwL hkl (by omega)
    have hz : 0<z l := (rank_positive p hp lo' hi' j l).mpr
      ⟨hL.1,by
          have ha : max 0 ((Fintype.card I:ℤ)-∑ v∈univ.erase j,hi' v) ≤ 
              max 0 ((Fintype.card I:ℤ)-∑ v∈univ.erase j,hi v) :=
            max_le_max le_rfl (by omega)
          exact ha.trans (hK.2.1.trans hkl),by omega⟩
    have hr := ratio_chain w wn (fun a b c=>rank_gap p hp lo hi j) (hc lo hi j) k l hkl
    have hh := hm lo hi lo' hi' j l hbox
    have h1 : w (l+1)/w l ≤ w (k+1)/w k := (div_le_div_iff₀ hw hk).mpr (by linarith)
    have h2 : z (l+1)/z l ≤ w (l+1)/w l := (div_le_div_iff₀ hz hw).mpr (by linarith)
    have ht := (div_le_div_iff₀ hz hk).mp (h2.trans h1)
    linarith
  · exact (le_of_not_gt h).trans (mul_nonneg (wn _) (zn _))
end UrnRatio

open Finset
open scoped BigOperators
namespace UrnRatioInd
open UrnCore UrnMix UrnSupport UrnRatio
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
lemma update_sub_delta (lo : J→ℤ) (j v : J) (k : ℤ) :
    Function.update lo j k - delta v = Function.update (lo-delta v) j (k-delta v j) := by
  funext x
  by_cases hx:x=j
  · subst x; simp
  · simp [Function.update_of_ne hx]
lemma rank_split (p : I→J→ℝ) (lo hi : J→ℤ) (j : J) (k : ℤ) (i : I) :
    rankMass p lo hi j k = ∑ v,p i v*rankMass (trim i p) (lo-delta v) (hi-delta v) j (k-delta v j) := by
  unfold rankMass
  rw [total_split _ _ _ i]
  simp_rw [update_sub_delta]
lemma rank_mark (p : I→J→ℝ) (lo hi : J→ℤ) (j : J) (k : ℤ) :
    (k:ℝ)*rankMass p lo hi j k = ∑ i,p i j*rankMass (trim i p) lo hi j (k-1) := by
  unfold rankMass
  rw [total_mark _ _ _ j k (by simp) (by simp)]
  apply sum_congr rfl
  intro i hi'
  congr 1
  rw [update_sub_delta,update_sub_delta]
  congr 1 <;> funext v <;> by_cases hv:v=j
  all_goals first | subst v; simp [delta] | simp [delta,Function.update_of_ne hv,Ne.symm hv]
lemma delta_nonneg (v j : J) : 0 ≤ delta v j := by
  unfold delta
  split <;> omega
lemma delta_le_one (v j : J) : delta v j ≤ 1 := by
  unfold delta
  split <;> omega
lemma shifted_box (lo hi : J→ℤ) (v : J) : BoxLE (lo-delta v) (hi-delta v) lo hi := by
  constructor <;> intro x <;> simp only [Pi.sub_apply] <;> linarith [delta_nonneg v x]
lemma lc_step (p : I→J→ℝ) (hp : ∀ i j,0<p i j)
    (ih : ∀ i : I, Combined (trim i p)) : LC p := by
  intro lo hi j k
  have hn : ∀ i j,0 ≤ p i j := fun i j=>(hp i j).le
  let w:=rankMass p lo hi j
  change w (k+1)*w (k-1) ≤ w k*w k
  have nn := rank_nonneg p hn lo hi j
  by_cases hk:0<k
  · have comp (i : I) :
        w (k-1)*rankMass (trim i p) lo hi j k  ≤  w k*rankMass (trim i p) lo hi j (k-1) := by
      dsimp [w]
      rw [rank_split p lo hi j (k-1) i, rank_split p lo hi j k i,sum_mul,sum_mul]
      apply sum_le_sum
      intro v hv
      have h := ih i (lo-delta v) (hi-delta v) lo hi j (k-1-delta v j) (k-1)
        (shifted_box lo hi v) (by linarith [delta_nonneg v j])
      have he1 : k-1-delta v j+1=k-delta v j := by ring
      have he2 : k-1+1=k := by ring
      rw [he1,he2] at h
      calc
        _=p i v*(rankMass (trim i p) (lo-delta v) (hi-delta v) j (k-1-delta v j)*rankMass (trim i p) lo hi j k) := by ring
        _ ≤ p i v*(rankMass (trim i p) (lo-delta v) (hi-delta v) j (k-delta v j)*rankMass (trim i p) lo hi j (k-1)) := mul_le_mul_of_nonneg_left h (hn _ _)
        _=_ := by ring
    have hsum : (∑ i,p i j*rankMass (trim i p) lo hi j k)*w (k-1) ≤ 
        (∑ i,p i j*rankMass (trim i p) lo hi j (k-1))*w k := by
      rw [sum_mul,sum_mul]
      apply sum_le_sum
      intro i hmem
      have h := mul_le_mul_of_nonneg_left (comp i) (hn i j)
      linarith
    have h1 := rank_mark p lo hi j (k+1)
    have h2 := rank_mark p lo hi j k
    rw [show k+1-1=k by ring] at h1
    change ((k+1:ℤ):ℝ)*w (k+1)=_ at h1
    change (k:ℝ)*w k=_ at h2
    rw [← h1,← h2] at hsum
    push_cast at hsum
    have hpos : 0<(k:ℝ) := by exact_mod_cast hk
    have hnon := mul_nonneg (nn (k+1)) (nn (k-1))
    apply le_of_mul_le_mul_left _ hpos
    nlinarith
  · have hz : w (k-1)=0 := by
      apply le_antisymm _ (nn _)
      apply le_of_not_gt
      intro hpos
      have h := (rank_positive p hp lo hi j (k-1)).mp hpos
      have h0 := (le_max_left _ _).trans h.2.1
      omega
    rw [hz,mul_zero]
    exact mul_nonneg (nn _) (nn _)
lemma rank_mark_other (p : I→J→ℝ) (lo hi : J→ℤ) (j q : J) (hjq : j≠q) (k t : ℤ) :
    (t:ℝ)*rankMass p (Function.update lo q t) (Function.update hi q t) j k =
    ∑ i,p i q*rankMass (trim i p) (Function.update (lo-delta q) q (t-1))
      (Function.update (hi-delta q) q (t-1)) j k := by
  unfold rankMass
  rw [total_mark _ _ _ q t (by simp [Function.update_of_ne (Ne.symm hjq)]) (by simp [Function.update_of_ne (Ne.symm hjq)])]
  apply sum_congr rfl
  intro i hi'
  congr 1
  rw [update_sub_delta,update_sub_delta,update_sub_delta,update_sub_delta]
  simp [delta,hjq,Ne.symm hjq]
lemma shifted_exact_box (lo hi : J→ℤ) (q v : J) (s t : ℤ) (hst : s<t) :
    BoxLE (Function.update lo q s-delta v) (Function.update hi q s-delta v)
      (Function.update (lo-delta q) q (t-1)) (Function.update (hi-delta q) q (t-1)) := by
  constructor <;> intro x <;> by_cases hx:x=q
  all_goals simp only [Pi.sub_apply]
  · subst x; simp; linarith [delta_nonneg v q]
  · simp [Function.update_of_ne hx,delta,Ne.symm hx]; split <;> omega
  · subst x; simp; linarith [delta_nonneg v q]
  · simp [Function.update_of_ne hx,delta,Ne.symm hx]; split <;> omega
lemma odds_exact_step (p : I→J→ℝ) (hp : ∀ i j,0<p i j)
    (ih : ∀ i : I, Combined (trim i p)) (lo hi : J→ℤ) (j q : J) (hjq : j≠q) (k s t : ℤ)
    (hst : s ≤ t) :
    rankMass p (Function.update lo q s) (Function.update hi q s) j k *
    rankMass p (Function.update lo q t) (Function.update hi q t) j (k+1)  ≤ 
    rankMass p (Function.update lo q s) (Function.update hi q s) j (k+1) *
    rankMass p (Function.update lo q t) (Function.update hi q t) j k := by
  by_cases he : s=t
  · subst s; exact le_of_eq (mul_comm _ _)
  have hst' : s<t := lt_of_le_of_ne hst he
  let L := rankMass p (Function.update lo q s) (Function.update hi q s) j
  let U := rankMass p (Function.update lo q t) (Function.update hi q t) j
  let lo' := Function.update (lo-delta q) q (t-1)
  let hi' := Function.update (hi-delta q) q (t-1)
  have hpn : ∀ i j,0 ≤ p i j := fun i j=>(hp i j).le
  change L k*U (k+1) ≤ L (k+1)*U k
  by_cases ht:0<t
  · have comp (i : I) : L k*rankMass (trim i p) lo' hi' j (k+1) ≤ 
        L (k+1)*rankMass (trim i p) lo' hi' j k := by
      dsimp [L]
      rw [rank_split _ _ _ _ k i,rank_split _ _ _ _ (k+1) i,sum_mul,sum_mul]
      apply sum_le_sum
      intro v hv
      have hh := ih i (Function.update lo q s-delta v) (Function.update hi q s-delta v) lo' hi' j
        (k-delta v j) k (shifted_exact_box lo hi q v s t hst') (by linarith [delta_nonneg v j])
      rw [show k-delta v j+1=k+1-delta v j by ring] at hh
      have he := mul_le_mul_of_nonneg_left hh (hpn i v)
      linarith
    have hsum : L k*(∑ i,p i q*rankMass (trim i p) lo' hi' j (k+1)) ≤ 
        L (k+1)*(∑ i,p i q*rankMass (trim i p) lo' hi' j k) := by
      rw [mul_sum,mul_sum]
      apply sum_le_sum
      intro i _
      have he := mul_le_mul_of_nonneg_left (comp i) (hpn i q)
      linarith
    have h1 := rank_mark_other p lo hi j q hjq (k+1) t
    have h2 := rank_mark_other p lo hi j q hjq k t
    change (t:ℝ)*U (k+1)=∑ i,p i q*rankMass (trim i p) lo' hi' j (k+1) at h1
    change (t:ℝ)*U k=∑ i,p i q*rankMass (trim i p) lo' hi' j k at h2
    rw [← h1,← h2] at hsum
    apply le_of_mul_le_mul_left _ (show 0<(t:ℝ) by exact_mod_cast ht)
    linarith
  · have hz (r : ℤ) : L r=0 := by
      apply le_antisymm _ (rank_nonneg p hpn _ _ _ _)
      apply le_of_not_gt
      intro hpos
      have hp' := (rank_positive p hp _ _ _ _).mp hpos
      have hh := hp'.1 q (Ne.symm hjq)
      simp at hh
      omega
    rw [hz,hz,zero_mul,zero_mul]
end UrnRatioInd

open Finset
open scoped BigOperators
namespace UrnIntervals
open UrnCore UrnMix UrnSupport UrnRatio UrnRatioInd
lemma sum_cross {A B : Finset ℤ} (a b : ℤ→ℝ)
    (h : ∀ s∈A,∀ t∈B,s ≤ t → a s*b t ≤ b s*a t)
    (hab : ∀ s∈A,∀ t∈B,s>t → s∈B ∧ t∈A) :
    (∑ s∈A,a s)*(∑ t∈B,b t) ≤ (∑ s∈A,b s)*(∑ t∈B,a t) := by
  classical
  let C:=A∩B
  let D:=A\B
  let E:=B\A
  have hA : D∪C=A := by ext x; simp [D,C]; tauto
  have hB : C∪E=B := by ext x; simp [C,E]; tauto
  have hd : Disjoint D C := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp [D,C] at hx hy
    tauto
  have he : Disjoint C E := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp [C,E] at hx hy
    tauto
  have cross (X Y : Finset ℤ) (hx : X⊆A) (hy : Y⊆B) (hlt : ∀ s∈X,∀ t∈Y,s ≤ t) :
      (∑ s∈X,a s)*(∑ t∈Y,b t) ≤ (∑ s∈X,b s)*(∑ t∈Y,a t) := by
    simp_rw [sum_mul,mul_sum]
    apply sum_le_sum
    intro s hs
    apply sum_le_sum
    intro t ht
    exact h s (hx hs) t (hy ht) (hlt s hs t ht)
  have hDC := cross D C (by intro x hx; exact (mem_sdiff.mp hx).1)
      (by intro x hx; exact (mem_inter.mp hx).2) (by
        intro s hs t ht
        by_contra H
        exact (mem_sdiff.mp hs).2 (hab s (mem_sdiff.mp hs).1 t (mem_inter.mp ht).2 (by omega)).1)
  have hDE := cross D E (by intro x hx; exact (mem_sdiff.mp hx).1)
      (by intro x hx; exact (mem_sdiff.mp hx).1) (by
        intro s hs t ht
        by_contra H
        exact (mem_sdiff.mp hs).2 (hab s (mem_sdiff.mp hs).1 t (mem_sdiff.mp ht).1 (by omega)).1)
  have hCE := cross C E (by intro x hx; exact (mem_inter.mp hx).1)
      (by intro x hx; exact (mem_sdiff.mp hx).1) (by
        intro s hs t ht
        by_contra H
        exact (mem_sdiff.mp ht).2 (hab s (mem_inter.mp hs).1 t (mem_sdiff.mp ht).1 (by omega)).2)
  rw [← hA,← hB]
  simp only [sum_union hd,sum_union he]
  linarith
lemma interval_cross (a b : ℤ→ℝ) (l h l' h' : ℤ) (hl : l ≤ l') (hh : h ≤ h')
    (H : ∀ s t,s ≤ t → a s*b t ≤ b s*a t) :
    (∑ s∈Icc l h,a s)*(∑ t∈Icc l' h',b t) ≤ 
    (∑ s∈Icc l h,b s)*(∑ t∈Icc l' h',a t) := by
  apply sum_cross a b (fun s _ t _=>H s t)
  intro s hs t ht hst
  rw [mem_Icc] at hs ht
  simp only [mem_Icc]
  omega
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
lemma mass_interval (p : I→J→ℝ) (lo hi : J→ℤ) (F : (I→J)→ℝ) (q : J) :
    mass p lo hi F = ∑ t∈Icc (lo q) (hi q),mass p (Function.update lo q t) (Function.update hi q t) F := by
  classical
  unfold mass
  rw [sum_comm]
  apply sum_congr rfl
  intro f hf
  have hbox (t : ℤ) : InBox (Function.update lo q t) (Function.update hi q t) f ↔
      count f q=t ∧ (∀ v,v≠q → lo v ≤ count f v ∧ count f v ≤ hi v) := by
    constructor
    · intro h
      refine ⟨?_,fun v hv=>?_⟩
      · have hq:=h q
        simp at hq
        omega
      · simpa [Function.update_of_ne hv] using h v
    · rintro ⟨h1,h2⟩ v
      by_cases hv:v=q
      · subst v; simp [h1]
      · simpa [Function.update_of_ne hv] using h2 v hv
  by_cases h : InBox lo hi f
  · rw [if_pos h,sum_eq_single (count f q)]
    · exact (if_pos ((hbox _).mpr ⟨rfl,fun v _=>h v⟩)).symm
    · intro t ht hne
      rw [if_neg (fun hh=>hne ((hbox t).mp hh).1.symm)]
    · intro hne
      exfalso
      apply hne
      exact mem_Icc.mpr (h q)
  · rw [if_neg h]
    symm
    apply sum_eq_zero
    intro t ht
    apply if_neg
    intro ht'
    apply h
    intro v
    by_cases hv:v=q
    · subst v
      rw [(hbox t).mp ht' |>.1]
      exact mem_Icc.mp ht
    · exact ((hbox t).mp ht').2 v hv
lemma rank_interval (p : I→J→ℝ) (lo hi : J→ℤ) (j q : J) (hjq : j≠q) (k : ℤ) :
    rankMass p lo hi j k =
     ∑ t∈Icc (lo q) (hi q),rankMass p (Function.update lo q t) (Function.update hi q t) j k := by
  unfold rankMass total
  rw [mass_interval _ _ _ _ q]
  simp only [Function.update_of_ne (Ne.symm hjq)]
  apply sum_congr rfl
  intro t ht
  congr 1 <;> funext v <;> by_cases h:v=j <;> by_cases h':v=q
  all_goals simp_all
lemma local_odds (p : I→J→ℝ) (hp : ∀ i j,0<p i j)
    (ih : ∀ i : I, Combined (trim i p)) (lo hi : J→ℤ) (j q : J)
    (k l' h' : ℤ) (hl : lo q ≤ l') (hh : hi q ≤ h') :
    rankMass p lo hi j k*rankMass p (Function.update lo q l') (Function.update hi q h') j (k+1) ≤ 
    rankMass p lo hi j (k+1)*rankMass p (Function.update lo q l') (Function.update hi q h') j k := by
  by_cases h:q=j
  · subst q
    unfold rankMass
    simp only [Function.update_idem]
    exact le_of_eq (mul_comm _ _)
  · have hjq : j≠q := Ne.symm h
    rw [rank_interval p lo hi j q hjq k,rank_interval p lo hi j q hjq (k+1),
      rank_interval p (Function.update lo q l') (Function.update hi q h') j q hjq (k+1),
      rank_interval p (Function.update lo q l') (Function.update hi q h') j q hjq k]
    simp only [Function.update_self,Function.update_idem]
    exact interval_cross _ _ _ _ _ _ hl hh (fun s t=>odds_exact_step p hp ih lo hi j q hjq k s t)
end UrnIntervals

open Finset
open scoped BigOperators
namespace UrnGlobalOdds
open UrnCore UrnMix UrnSupport UrnRatio UrnRatioInd UrnIntervals
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
def patch (S : Finset J) (a b : J→ℤ) : J→ℤ := fun v=>if v∈S then b v else a v
lemma patch_insert (S : Finset J) (a b : J→ℤ) (q : J) :
    patch (insert q S) a b = Function.update (patch S a b) q (b q) := by
  funext v
  by_cases h:v=q
  · subst v; simp [patch]
  · simp [patch,h,Function.update_of_ne h]
lemma patch_bounds (S : Finset J) (a b : J→ℤ) (h : a ≤ b) : a ≤ patch S a b ∧ patch S a b ≤ b := by
  constructor <;> intro v <;> unfold patch <;> split
  all_goals first | exact h v | exact le_rfl
lemma odds_step (p : I→J→ℝ) (hp : ∀ i j,0<p i j)
    (ih : ∀ i : I, Combined (trim i p)) : OddsMono p := by
  intro lo hi lo' hi' j k hbox
  have hn : ∀ i j,0 ≤ p i j := fun i j=>(hp i j).le
  by_cases h : 0<rankMass p lo hi j k*rankMass p lo' hi' j (k+1)
  · have hk : 0<rankMass p lo hi j k := by
      nlinarith [rank_nonneg p hn lo hi j k,rank_nonneg p hn lo' hi' j (k+1)]
    have hl : 0<rankMass p lo' hi' j (k+1) := by
      nlinarith [rank_nonneg p hn lo hi j k,rank_nonneg p hn lo' hi' j (k+1)]
    have hK := (rank_positive p hp lo hi j k).mp hk
    have hL := (rank_positive p hp lo' hi' j (k+1)).mp hl
    have hpos (S : Finset J) (r : ℤ) (hr : k ≤ r) (hr' : r ≤ k+1) :
        0<rankMass p (patch S lo lo') (patch S hi hi') j r := by
      rw [rank_positive p hp]
      have hbound := patch_bounds S hi hi' hbox.2
      have hlo := patch_bounds S lo lo' hbox.1
      have hsum : ∑ v∈univ.erase j,hi v ≤ ∑ v∈univ.erase j,patch S hi hi' v :=
        sum_le_sum fun v _=>hbound.1 v
      have hsum' : ∑ v∈univ.erase j,max 0 (patch S lo lo' v) ≤ ∑ v∈univ.erase j,max 0 (lo' v) :=
        sum_le_sum fun v _=>max_le_max le_rfl (hlo.2 v)
      refine ⟨fun v hv=>?_,?_,?_⟩
      · by_cases hS:v∈S
        · simpa [patch,hS] using hL.1 v hv
        · simpa [patch,hS] using hK.1 v hv
      · have ha : max 0 ((Fintype.card I:ℤ)-∑ v∈univ.erase j,patch S hi hi' v) ≤ 
              max 0 ((Fintype.card I:ℤ)-∑ v∈univ.erase j,hi v) :=
            max_le_max le_rfl (by omega)
        exact ha.trans (hK.2.1.trans hr)
      · omega
    let R := fun S : Finset J => rankMass p (patch S lo lo') (patch S hi hi') j (k+1) /
        rankMass p (patch S lo lo') (patch S hi hi') j k
    have hR (S : Finset J) : R S ≤ R ∅ := by
      induction S using Finset.induction_on with
      | empty => exact le_rfl
      | insert q S hq ihS =>
        apply le_trans _ ihS
        dsimp [R]
        apply (div_le_div_iff₀ (hpos (insert q S) k le_rfl (by omega)) (hpos S k le_rfl (by omega))).mpr
        rw [patch_insert,patch_insert]
        have he := local_odds p hp ih (patch S lo lo') (patch S hi hi') j q k (lo' q) (hi' q)
          ((patch_bounds S lo lo' hbox.1).2 q) ((patch_bounds S hi hi' hbox.2).2 q)
        linarith
    have hu := hR univ
    have hpu (a b : J→ℤ) : patch univ a b=b := by funext v; simp [patch]
    have hpe (a b : J→ℤ) : patch ∅ a b=a := by funext v; simp [patch]
    have hzu := hpos univ k le_rfl (by omega)
    rw [hpu,hpu] at hzu
    dsimp [R] at hu
    rw [hpu,hpu,hpe,hpe] at hu
    have hresult := (div_le_div_iff₀ hzu hk).mp hu
    linarith
  · exact (le_of_not_gt h).trans (mul_nonneg (rank_nonneg p hn _ _ _ _) (rank_nonneg p hn _ _ _ _))
lemma delete_card_lt (i : I) : Fintype.card {a : I // a≠i}<Fintype.card I := by
  exact Fintype.card_lt_of_injective_not_surjective (fun a : {a : I // a≠i}=> (a:I))
    Subtype.val_injective (by intro h; obtain ⟨a,ha⟩:=h i; exact a.property ha)
theorem combined_all_aux (n : ℕ) :
    ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I=n →
      ∀ (p : I→J→ℝ), (∀ i j,0<p i j) → Combined p := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro I instI decI hcard p hp
    have hh (i : I) : Combined (trim i p) :=
      ih (Fintype.card {a : I // a≠i}) (by rw [← hcard]; exact delete_card_lt i) _ rfl _ (fun a j=>hp a j)
    exact combined_of p hp (odds_step p hp hh) (lc_step p hp hh)
theorem combined_all (p : I→J→ℝ) (hp : ∀ i j,0<p i j) : Combined p :=
  combined_all_aux (Fintype.card I) I rfl p hp
theorem odds_all (p : I→J→ℝ) (hp : ∀ i j,0<p i j) : OddsMono p := by
  intro lo hi lo' hi' j k h
  exact combined_all p hp lo hi lo' hi' j k k h le_rfl
theorem lc_all (p : I→J→ℝ) (hp : ∀ i j,0<p i j) : LC p :=
  lc_step p hp fun i=>combined_all (trim i p) (fun a j=>hp a j)
end UrnGlobalOdds

open Finset
open scoped BigOperators
namespace UrnTrunc
open UrnScalar
noncomputable def trunc (w : ℤ→ℝ) (l h : ℤ) (Z : ℝ) (k : ℕ) : ℝ :=
  if l ≤ (k:ℤ) ∧ (k:ℤ) ≤ h then w k/Z else 0
lemma cdf_beyond {p : ℕ→ℝ} {N : ℕ} (hz : ∀ k,N ≤ k → p k=0) {k : ℕ} (hk : N ≤ k) :
    cdf p k=cdf p N := by
  have hs := sum_range_add_sum_Ico p hk
  have hsum : ∑ i∈Ico N k,p i=0 := sum_eq_zero fun i hi=>hz i (mem_Ico.mp hi).1
  unfold cdf
  linarith
lemma shift_cdf (q : ℕ→ℝ) (k : ℕ) : cdf (fun i=>if i=0 then 0 else q (i-1)) (k+1)=cdf q k := by
  unfold cdf
  rw [sum_range_succ']
  simp
theorem trunc_transport (w : ℤ→ℝ) (wn : ∀ r,0 ≤ w r)
    (wz : w (-1)=0) (hcross : ∀ k l,k ≤ l → w k*w (l+1) ≤ w (k+1)*w l)
    (l h : ℤ) (Z Y : ℝ) (hZ : 0<Z) (hY : 0<Y) (N : ℕ)
    (hp : cdf (trunc w l h Z) N=1) (hq : cdf (trunc w (l-1) (h-1) Y) N=1)
    (hpz : ∀ k,N ≤ k → trunc w l h Z k=0)
    (hqz : ∀ k,N ≤ k → trunc w (l-1) (h-1) Y k=0) :
    (∀ k,cdf (trunc w l h Z) k ≤ cdf (trunc w (l-1) (h-1) Y) k) ∧
    (∀ k,cdf (trunc w (l-1) (h-1) Y) k ≤ cdf (trunc w l h Z) (k+1)) := by
  let p := trunc w l h Z
  let q := trunc w (l-1) (h-1) Y
  have pn (k : ℕ) : 0 ≤ p k := by unfold p trunc; split; exact div_nonneg (wn _) hZ.le; exact le_rfl
  have qn (k : ℕ) : 0 ≤ q k := by unfold q trunc; split; exact div_nonneg (wn _) hY.le; exact le_rfl
  have h1 (x y : ℕ) (hxy : x<y) : p x*q y ≤ q x*p y := by
    unfold p q trunc
    by_cases hx:l ≤ (x:ℤ) ∧ (x:ℤ) ≤ h
    · by_cases hy:l-1 ≤ (y:ℤ) ∧ (y:ℤ) ≤ h-1
      · have hx' : l-1 ≤ (x:ℤ) ∧ (x:ℤ) ≤ h-1 := by omega
        have hy' : l ≤ (y:ℤ) ∧ (y:ℤ) ≤ h := by omega
        simp only [if_pos hx,if_pos hy,if_pos hx',if_pos hy']
        ring_nf
        exact le_rfl
      · simp only [if_neg hy,mul_zero]
        split <;> split <;> (try simp only [zero_mul,mul_zero]) <;> first | exact le_rfl | exact mul_nonneg (div_nonneg (wn _) hY.le) (div_nonneg (wn _) hZ.le)
    · simp only [if_neg hx,zero_mul]
      split <;> split <;> (try simp only [zero_mul,mul_zero]) <;> first | exact le_rfl | exact mul_nonneg (div_nonneg (wn _) hY.le) (div_nonneg (wn _) hZ.le)
  let q' := fun i : ℕ=>if i=0 then (0:ℝ) else q (i-1)
  have q'form (k : ℕ) : q' k= if l ≤ (k:ℤ) ∧ (k:ℤ) ≤ h then w ((k:ℤ)-1)/Y else 0 := by
    cases k with
    | zero => simp [q',wz]
    | succ k =>
      unfold q' q trunc
      simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,Nat.cast_succ]
      split <;> split
      · congr 2 <;> omega
      · omega
      · omega
      · rfl
  have q'n (k : ℕ) : 0 ≤ q' k := by rw [q'form]; split; exact div_nonneg (wn _) hY.le; exact le_rfl
  have h2 (x y : ℕ) (hxy : x<y) : q' x*p y ≤ p x*q' y := by
    rw [q'form,q'form]
    unfold p trunc
    by_cases hx:l ≤ (x:ℤ) ∧ (x:ℤ) ≤ h <;> by_cases hy:l ≤ (y:ℤ) ∧ (y:ℤ) ≤ h
    · simp only [if_pos hx,if_pos hy,div_mul_div_comm]
      have ha := hcross ((x:ℤ)-1) ((y:ℤ)-1) (by omega)
      have he : (x:ℤ)-1+1=x := by ring
      have he' : (y:ℤ)-1+1=y := by ring
      rw [he,he'] at ha
      rw [mul_comm Z Y]
      exact div_le_div_of_nonneg_right ha (mul_nonneg hY.le hZ.le)
    · simp [hx,hy]
    · simp [hx,hy]
    · simp [hx,hy]
  constructor
  · intro k
    change cdf p k ≤ cdf q k
    by_cases hk:k ≤ N
    · exact cdf_of_cross hq hp (fun x y hxy _=>h1 x y hxy) hk
    · rw [cdf_beyond hpz (by omega),cdf_beyond hqz (by omega),hp,hq]
  · intro k
    change cdf q k ≤ cdf p (k+1)
    by_cases hk:k ≤ N
    · have hP : cdf p (N+1)=1 := by rw [cdf_succ,hp]; change 1+trunc w l h Z N=1; rw [hpz N le_rfl,add_zero]
      have hQ : cdf q' (N+1)=1 := by rw [shift_cdf q,hq]
      have hh := cdf_of_cross hP hQ (fun x y hxy _=>h2 x y hxy) (show k+1 ≤ N+1 by omega)
      rw [shift_cdf q] at hh
      exact hh
    · rw [cdf_beyond hqz (by omega),cdf_beyond hpz (by omega),hp,hq]
end UrnTrunc

open Finset
open scoped BigOperators
namespace UrnTransportSupport
open UrnScalar UrnTrunc UrnCore UrnSupport UrnMix
lemma transport_a_pos {p q : ℕ→ℝ} (ha : ∀ k,cdf q k ≤ cdf p (k+1))
    (hb : ∀ k,cdf p k ≤ cdf q k) (k : ℕ) (h : 0<a p q k) : 0<p k ∧ 0<q k := by
  have h1 := row p q k
  have h2 := col p q k
  have h3 := b_nonneg hb k
  have h4 := b_nonneg hb (k+1)
  constructor <;> linarith
lemma transport_b_pos {p q : ℕ→ℝ} (ha : ∀ k,cdf q k ≤ cdf p (k+1))
    (hb : ∀ k,cdf p k ≤ cdf q k) (k : ℕ) (h : 0<b p q k) : 0<p k ∧ 0<q (k-1) ∧ 0<k := by
  have hk : 0<k := by
    by_contra hh
    have he : k=0 := by omega
    rw [he,b_zero] at h
    exact (lt_irrefl 0 h)
  have h1 := row p q k
  have h2 := col p q (k-1)
  rw [show k-1+1=k by omega] at h2
  have h3 := a_nonneg ha k
  have h4 := a_nonneg ha (k-1)
  exact ⟨by linarith,by linarith,hk⟩
lemma trunc_positive (w : ℤ→ℝ) (l h : ℤ) (Z : ℝ) (hZ : 0<Z) (k : ℕ)
    (hp : 0<trunc w l h Z k) : 0<w k := by
  unfold trunc at hp
  split at hp
  · exact (div_pos_iff.mp hp).elim And.left (fun h=>False.elim (not_lt_of_ge hZ.le h.2))
  · linarith
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
lemma avg_mono (p : I→J→ℝ) (hp : ∀ i j,0 ≤ p i j) (lo hi : J→ℤ)
    (hz : 0<total p lo hi) (F G : (I→J)→ℝ)
    (h : ∀ f,InBox lo hi f → F f ≤ G f) : avg p lo hi F ≤ avg p lo hi G := by
  unfold avg
  exact div_le_div_of_nonneg_right (mass_mono p hp lo hi h) hz.le
lemma avg_congr (p : I→J→ℝ) (lo hi : J→ℤ) (F G : (I→J)→ℝ)
    (h : ∀ f,InBox lo hi f → F f=G f) : avg p lo hi F=avg p lo hi G := by
  unfold avg
  rw [mass_congr p lo hi h]
end UrnTransportSupport

open Finset
open scoped BigOperators
namespace UrnCountDom
open UrnCore UrnSupport UrnMix UrnRatio UrnRatioInd UrnIntervals UrnGlobalOdds
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
def CountA (p : I→J→ℝ) : Prop :=
  ∀ (lo hi : J→ℤ) (j : J) (k : ℤ) (F : (J→ℤ)→ℝ),
    (∀ x y, (∀ v,v≠j → x v ≤ y v) → F x ≤ F y) →
    0<rankMass p lo hi j k → 0<rankMass p lo hi j (k+1) →
    avg p (Function.update lo j (k+1)) (Function.update hi j (k+1)) (fun f=>F (count f))  ≤ 
    avg p (Function.update lo j k) (Function.update hi j k) (fun f=>F (count f))
def CountB (p : I→J→ℝ) : Prop :=
  ∀ (lo hi : J→ℤ) (j : J) (F : (J→ℤ)→ℝ), Monotone F →
    0<total p lo hi → 0<total p (lo-delta j) (hi-delta j) →
    avg p lo hi (fun f=>F (count f))  ≤ 
    avg p (lo-delta j) (hi-delta j) (fun f=>F (count f+delta j))
set_option maxHeartbeats 5000000 in
lemma outside_mono (j : J) (F : (J→ℤ)→ℝ)
    (hF : ∀ x y, (∀ v,v≠j → x v ≤ y v) → F x ≤ F y) : Monotone F :=
  fun x y h=>hF x y fun v _=>h v
set_option maxHeartbeats 5000000 in
lemma outside_invar (j : J) (F : (J→ℤ)→ℝ)
    (hF : ∀ x y, (∀ v,v≠j → x v ≤ y v) → F x ≤ F y) (x : J→ℤ) :
    F (x+delta j)=F x := by
  apply le_antisymm
  · apply hF
    intro v hv
    simp [delta,Ne.symm hv]
  · apply hF
    intro v hv
    simp [delta,Ne.symm hv]
set_option maxHeartbeats 5000000 in
lemma update_shift_self (lo : J→ℤ) (j : J) (k : ℤ) :
    Function.update lo j k-delta j=Function.update lo j (k-1) := by
  funext v
  by_cases hv:v=j
  · subst v; simp [delta]
  · simp [delta,Ne.symm hv,Function.update_of_ne hv]
set_option maxHeartbeats 5000000 in
lemma count_insert_fun (i : I) (j : J) (f : {a : I // a≠i}→J) :
    count (insertAt i j f)=count f+delta j := by funext v; exact count_insert i j f v
set_option maxHeartbeats 5000000 in
lemma countA_step (p : I→J→ℝ) (hp : ∀ i j,0<p i j)
    (ihA : ∀ i : I,CountA (trim i p)) (ihB : ∀ i : I,CountB (trim i p)) : CountA p := by
  intro lo hi j k F hF hl hh
  have hp' : ∀ i j,0 ≤ p i j := fun i j=>(hp i j).le
  have hk : 0<k+1 := by
    have h := (rank_positive p hp lo hi j k).mp hl
    have hh := (le_max_left _ _).trans h.2.1
    omega
  let lo' := Function.update lo j k
  let hi' := Function.update hi j k
  apply avg_mark_le hp' hh j hk (by simp) (by simp)
  intro i hpi ht
  rw [update_shift_self,update_shift_self] at ht ⊢
  simp only [add_sub_cancel_right]
  simp only [add_sub_cancel_right] at ht
  simp_rw [count_insert_fun,outside_invar j F hF]
  apply le_avg_split hp' hl i
  intro v hpv hsv
  change 0<total (trim i p) (lo'-delta v) (hi'-delta v) at hsv
  simp_rw [count_insert_fun]
  by_cases hv:v=j
  · subst v
    rw [update_shift_self,update_shift_self] at hsv ⊢
    simp_rw [outside_invar j F hF]
    have hx := ihA i lo hi j (k-1) F hF hsv (by simpa only [rankMass,sub_add_cancel] using ht)
    simpa only [sub_add_cancel] using hx
  · exact ihB i lo' hi' v F (outside_mono j F hF) ht hsv
end UrnCountDom

open Finset
open scoped BigOperators
namespace UrnCountPartition
open UrnCore UrnSupport UrnMix UrnRatio UrnRatioInd UrnIntervals UrnGlobalOdds UrnScalar UrnTrunc UrnCountDom
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
lemma count_le_card (f : I→J) (j : J) : count f j ≤ (Fintype.card I:ℤ) := by
  unfold count
  calc
    _ ≤ ∑ _ : I,(1:ℤ) := sum_le_sum fun i _=>by split <;> norm_num
    _=_ := by simp
lemma rank_zero (p : I→J→ℝ) (hp : ∀ i j,0<p i j) (lo hi : J→ℤ) (j : J) (r : ℤ)
    (hr : r<0 ∨ (Fintype.card I:ℤ)<r) : rankMass p lo hi j r=0 := by
  apply le_antisymm _ (rank_nonneg p (fun i j=>(hp i j).le) lo hi j r)
  apply le_of_not_gt
  intro h
  obtain ⟨f,hf⟩ := (positive_iff p hp _ _).mp h
  have he := hf j
  simp at he
  have hn := count_nonneg f j
  have hle := count_le_card f j
  omega
lemma mass_by_rank (p : I→J→ℝ) (lo hi : J→ℤ) (j : J) (F : (I→J)→ℝ) :
    mass p lo hi F = ∑ k∈range (Fintype.card I+1),if lo j ≤ (k:ℤ) ∧ (k:ℤ) ≤ hi j then
      mass p (Function.update lo j k) (Function.update hi j k) F else 0 := by
  classical
  unfold mass
  have he (k : ℕ) : (if lo j ≤ (k:ℤ) ∧ (k:ℤ) ≤ hi j then
       ∑ f : I→J,if InBox (Function.update lo j k) (Function.update hi j k) f then weight p f*F f else 0 else 0) =
      ∑ f : I→J,if lo j ≤ (k:ℤ) ∧ (k:ℤ) ≤ hi j then
       (if InBox (Function.update lo j k) (Function.update hi j k) f then weight p f*F f else 0) else 0 := by
    split <;> simp
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro f hf
  let c := (count f j).toNat
  have hc : (c:ℤ)=count f j := Int.toNat_of_nonneg (count_nonneg f j)
  have hcm : c∈range (Fintype.card I+1) := by
    rw [mem_range]
    have := count_le_card f j
    omega
  rw [sum_eq_single c]
  · have he : InBox lo hi f ↔ (lo j ≤ (c:ℤ) ∧ (c:ℤ) ≤ hi j) ∧
        InBox (Function.update lo j c) (Function.update hi j c) f := by
      constructor
      · intro h
        refine ⟨by rw [hc]; exact h j,fun v=>?_⟩
        by_cases hv:v=j
        · subst v; simp [hc]
        · simpa [Function.update_of_ne hv] using h v
      · rintro ⟨hj,h⟩ v
        by_cases hv:v=j
        · subst v; simpa [hc] using hj
        · simpa [Function.update_of_ne hv] using h v
    simp [he,ite_and]
  · intro k hk hne
    have he : ¬InBox (Function.update lo j (k:ℤ)) (Function.update hi j (k:ℤ)) f := by
      intro H
      have hh := H j
      simp at hh
      apply hne
      omega
    simp [he]
  · exact fun h=>False.elim (h hcm)
lemma avg_by_rank (p : I→J→ℝ) (hp : ∀ i j,0<p i j) (lo hi : J→ℤ) (j : J)
    (hz : 0<total p lo hi) (F : (I→J)→ℝ) :
    avg p lo hi F = ∑ k∈range (Fintype.card I+1),
      trunc (rankMass p lo hi j) (lo j) (hi j) (total p lo hi) k *
      avg p (Function.update lo j k) (Function.update hi j k) F := by
  rw [avg,mass_by_rank p lo hi j F,Finset.sum_div]
  apply sum_congr rfl
  intro k hk
  unfold trunc
  split
  · have hn := rank_nonneg p (fun i j=>(hp i j).le) lo hi j k
    rcases eq_or_lt_of_le hn with he|he
    · rw [← he,zero_div,zero_mul]
      have hh := total_zero_mass_zero (fun i j=>(hp i j).le) he.symm F
      rw [hh,zero_div]
    · unfold avg rankMass
      have hne : total p (Function.update lo j (k:ℤ)) (Function.update hi j (k:ℤ))≠0 := ne_of_gt he
      field_simp [hne]
  · simp
lemma trunc_sum (p : I→J→ℝ) (hp : ∀ i j,0<p i j) (lo hi : J→ℤ) (j : J)
    (hz : 0<total p lo hi) :
    cdf (trunc (rankMass p lo hi j) (lo j) (hi j) (total p lo hi)) (Fintype.card I+1)=1 := by
  unfold cdf trunc
  have hh := mass_by_rank p lo hi j (fun _=>1)
  change total p lo hi = ∑ k∈range (Fintype.card I+1),if lo j ≤ (k:ℤ) ∧ (k:ℤ) ≤ hi j then rankMass p lo hi j k else 0 at hh
  rw [← div_self (ne_of_gt hz),hh,Finset.sum_div]
  apply sum_congr rfl
  intro k hk
  split <;> simp_all
end UrnCountPartition

open Finset
open scoped BigOperators
namespace UrnCountB
open UrnCore UrnSupport UrnMix UrnRatio UrnRatioInd UrnIntervals UrnGlobalOdds UrnScalar UrnTrunc UrnCountDom UrnCountPartition UrnTransportSupport
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
lemma update_shift_ignore (lo : J→ℤ) (j : J) (r : ℤ) :
    Function.update (lo-delta j) j r=Function.update lo j r := by
  funext v
  by_cases hv:v=j
  · subst v; simp
  · simp [Function.update_of_ne hv,delta,Ne.symm hv]
lemma rankMass_shift (p : I→J→ℝ) (lo hi : J→ℤ) (j : J) (r : ℤ) :
    rankMass p (lo-delta j) (hi-delta j) j r=rankMass p lo hi j r := by
  unfold rankMass
  rw [update_shift_ignore,update_shift_ignore]
lemma update_count (f : I→J) (j : J) (r : ℤ) (h : count f j=r) :
    Function.update (count f) j r=count f := by funext v; by_cases hv:v=j <;> simp_all
lemma update_count_add (f : I→J) (j : J) (r : ℤ) (h : count f j=r-1) :
    Function.update (count f) j r=count f+delta j := by
  funext v
  by_cases hv:v=j
  · subst v; simp [h,delta]
  · simp [Function.update_of_ne hv,delta,Ne.symm hv]
lemma countB_step (p : I→J→ℝ) (hp : ∀ i j,0<p i j) (hA : CountA p) : CountB p := by
  intro lo hi j F hF hZ hY
  have hpn : ∀ i j,0 ≤ p i j := fun i j=>(hp i j).le
  let N := Fintype.card I+1
  let w := rankMass p lo hi j
  let P := trunc w (lo j) (hi j) (total p lo hi)
  let Q := trunc w (lo j-1) (hi j-1) (total p (lo-delta j) (hi-delta j))
  have hP : cdf P N=1 := trunc_sum p hp lo hi j hZ
  have hww : rankMass p (lo-delta j) (hi-delta j) j = rankMass p lo hi j := funext (rankMass_shift p lo hi j)
  have hQ : cdf Q N=1 := by
    have h := trunc_sum p hp (lo-delta j) (hi-delta j) j hY
    rw [hww] at h
    simp only [Pi.sub_apply,delta,if_true] at h
    exact h
  have hz (r : ℕ) (hr : N ≤ r) : w r=0 := rank_zero p hp lo hi j _ (Or.inr (by dsimp [N] at hr; omega))
  have hpz (r : ℕ) (hr : N ≤ r) : P r=0 := by simp [P,trunc,hz r hr]
  have hqz (r : ℕ) (hr : N ≤ r) : Q r=0 := by simp [Q,trunc,hz r hr]
  have hwz : w (-1)=0 := rank_zero p hp lo hi j _ (Or.inl (by norm_num))
  have hcross : ∀ k l,k ≤ l → w k*w (l+1) ≤ w (k+1)*w l :=
    fun k l hk=>combined_all p hp lo hi lo hi j k l ⟨le_rfl,le_rfl⟩ hk
  have ⟨hb,ha⟩ := trunc_transport w (rank_nonneg p hpn lo hi j) hwz hcross (lo j) (hi j) _ _ hZ hY N hP hQ hpz hqz
  let A := fun k : ℕ => avg p (Function.update lo j k) (Function.update hi j k) (fun f=>F (count f))
  let B := fun k : ℕ => avg p (Function.update lo j k) (Function.update hi j k) (fun f=>F (count f+delta j))
  have h1 (k : ℕ) (hk : k∈range N) (h : 0<a P Q k) : A k ≤ B k := by
    have ⟨hp',hq'⟩:=transport_a_pos ha hb k h
    have hw := trunc_positive w _ _ _ hZ k hp'
    apply UrnTransportSupport.avg_mono p hpn _ _ hw
    intro f hf
    apply hF
    intro v
    simp only [Pi.add_apply]
    linarith [delta_nonneg j v]
  have h2 (k : ℕ) (hk : k∈range N) (h : 0<b P Q k) : A k ≤ B (k-1) := by
    have ⟨hp',hq',hk'⟩:=transport_b_pos ha hb k h
    have hw := trunc_positive w _ _ _ hZ k hp'
    have hw' := trunc_positive w _ _ _ hY (k-1) hq'
    have he : ((k-1:ℕ):ℤ)=(k:ℤ)-1 := by omega
    let G : (J→ℤ)→ℝ := fun x=>F (Function.update x j (k:ℤ))
    have hG : ∀ x y, (∀ v,v≠j → x v ≤ y v) → G x ≤ G y := by
      intro x y hh
      apply hF
      intro v
      by_cases hv:v=j
      · subst v; simp
      · simpa [Function.update_of_ne hv] using hh v hv
    have hdom := hA lo hi j ((k:ℤ)-1) G hG (by simpa [← he] using hw') (by simpa using hw)
    rw [show (k:ℤ)-1+1=k by ring,← he] at hdom
    have heA : A k=avg p (Function.update lo j k) (Function.update hi j k) (fun f=>G (count f)) := by
      apply avg_congr
      intro f hf
      have hh := hf j
      simp at hh
      dsimp [G]
      rw [update_count f j _ (by omega)]
    have heB : B (k-1)=avg p (Function.update lo j (k-1:ℕ)) (Function.update hi j (k-1:ℕ)) (fun f=>G (count f)) := by
      apply avg_congr
      intro f hf
      have hh := hf j
      simp at hh
      dsimp [G]
      rw [update_count_add f j _ (by omega)]
    rw [heA,heB]
    exact hdom
  have hh := transport ha hb (hP.trans hQ.symm) h1 h2
  rw [avg_by_rank p hp lo hi j hZ,avg_by_rank p hp (lo-delta j) (hi-delta j) j hY]
  rw [hww]
  simp_rw [update_shift_ignore]
  simp only [Pi.sub_apply,delta,if_true]
  exact hh
theorem count_all_aux (n : ℕ) :
    ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I=n →
      ∀ (p : I→J→ℝ), (∀ i j,0<p i j) → CountA p ∧ CountB p := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro I instI decI hcard p hp
    have hh (i : I) : CountA (trim i p) ∧ CountB (trim i p) :=
      ih (Fintype.card {a : I // a≠i}) (by rw [← hcard]; exact delete_card_lt i) _ rfl _ (fun a j=>hp a j)
    have ha := countA_step p hp (fun i=>(hh i).1) (fun i=>(hh i).2)
    exact ⟨ha,countB_step p hp ha⟩
theorem count_all (p : I→J→ℝ) (hp : ∀ i j,0<p i j) : CountA p ∧ CountB p :=
  count_all_aux (Fintype.card I) I rfl p hp
end UrnCountB

open Finset
open scoped BigOperators
namespace UrnLabel
open UrnCore UrnMix UrnSupport UrnRatio UrnRatioInd UrnIntervals UrnGlobalOdds UrnTransportSupport
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
def LabelMono (j : J) (F : (I→J)→ℝ) : Prop :=
  ∀ f g, (∀ i, f i=j → g i=j) → F f ≤ F g
def LabelBound (p : I→J→ℝ) : Prop :=
  ∀ lo hi lo' hi' j (F : (I→J)→ℝ), BoxLE lo hi lo' hi' →
    lo j ≤ 0 → (Fintype.card I:ℤ) ≤ hi j → lo' j ≤ 0 → (Fintype.card I:ℤ) ≤ hi' j → LabelMono j F →
    0<total p lo hi → 0<total p lo' hi' →
    avg p lo' hi' F ≤ avg p lo hi F
lemma insert_label_mono (F : (I→J)→ℝ) (j q : J) (i : I) (hF : LabelMono j F) :
    LabelMono j (fun f=>F (insertAt i q f)) := by
  intro f g hh
  apply hF
  intro a ha
  by_cases h:a=i
  · subst a; simpa only [insert_same] using ha
  · let aa : {a : I // a≠i} := ⟨a,h⟩
    have H := hh aa
    change insertAt i q g aa=j
    rw [insert_other]
    apply H
    change insertAt i q f aa=j at ha
    rwa [insert_other] at ha
lemma insert_label_le (F : (I→J)→ℝ) (j q v : J) (i : I) (hjq : j≠q) (hF : LabelMono j F)
    (f : {a : I // a≠i}→J) :
    F (insertAt i q f) ≤ F (insertAt i v f) := by
  apply hF
  intro a ha
  by_cases h:a=i
  · subst a
    simp only [insert_same] at ha
    exact (hjq ha.symm).elim
  · let aa : {a : I // a≠i} := ⟨a,h⟩
    change insertAt i v f aa=j
    rw [insert_other]
    change insertAt i q f aa=j at ha
    rwa [insert_other] at ha
lemma label_exact_step (p : I→J→ℝ) (hp : ∀ i j,0<p i j)
    (ih : ∀ i : I,LabelBound (trim i p)) (lo hi : J→ℤ) (j q : J) (hjq : j≠q)
    (s t : ℤ) (hst : s ≤ t) (F : (I→J)→ℝ) (hF : LabelMono j F)
    (hl : lo j ≤ 0) (hu : (Fintype.card I:ℤ) ≤ hi j) :
    total p (Function.update lo q s) (Function.update hi q s) *
      mass p (Function.update lo q t) (Function.update hi q t) F  ≤ 
    mass p (Function.update lo q s) (Function.update hi q s) F *
      total p (Function.update lo q t) (Function.update hi q t) := by
  have hpn : ∀ i j,0 ≤ p i j := fun i j=>(hp i j).le
  let L := Function.update lo q s
  let H := Function.update hi q s
  let L' := Function.update lo q t
  let H' := Function.update hi q t
  change total p L H*mass p L' H' F ≤ mass p L H F*total p L' H'
  have hn1 := total_nonneg p hpn L H
  have hn2 := total_nonneg p hpn L' H'
  rcases eq_or_lt_of_le hn1 with hz|hz
  · rw [← hz,total_zero_mass_zero hpn hz.symm,zero_mul,zero_mul]
  rcases eq_or_lt_of_le hn2 with ht|ht
  · rw [← ht,total_zero_mass_zero hpn ht.symm,mul_zero,mul_zero]
  have hcomp : avg p L' H' F ≤ avg p L H F := by
    by_cases he:s=t
    · subst t; exact le_rfl
    have hst' : s<t := lt_of_le_of_ne hst he
    have hpos : 0<t := by
      obtain ⟨f,hf⟩ := (positive_iff p hp _ _).mp hz
      have hh := hf q
      change L q ≤ count f q ∧ count f q ≤ H q at hh
      simp [L,H] at hh
      linarith [count_nonneg f q]
    apply avg_mark_le hpn ht q hpos (by simp [L']) (by simp [H'])
    intro i hpi him
    let F' := fun f : {a : I // a≠i}→J=>F (insertAt i q f)
    have hF' := insert_label_mono F j q i hF
    apply le_avg_split hpn hz i
    intro v hpv hv
    have hbox : BoxLE (L-delta v) (H-delta v) (L'-delta q) (H'-delta q) := by
      dsimp [L,H,L',H']
      simpa [update_sub_delta,delta] using shifted_exact_box lo hi q v s t hst'
    have hc : (Fintype.card {a : I // a≠i}:ℤ)<(Fintype.card I:ℤ) := by exact_mod_cast delete_card_lt i
    have hL : (L-delta v) j ≤ 0 := by
      simp [L,Function.update_of_ne hjq]
      linarith [delta_nonneg v j]
    have hH : (Fintype.card {a : I // a≠i}:ℤ) ≤ (H-delta v) j := by
      simp only [H,Pi.sub_apply,Function.update_of_ne hjq]
      have hd := delta_le_one v j
      omega
    have hL' : (L'-delta q) j ≤ 0 := by
      simpa [L',Function.update_of_ne hjq,delta,Ne.symm hjq] using hl
    have hH' : (Fintype.card {a : I // a≠i}:ℤ) ≤ (H'-delta q) j := by
      simp only [H',Pi.sub_apply,Function.update_of_ne hjq,delta,if_neg (Ne.symm hjq),sub_zero]
      omega
    have hcomp := ih i (L-delta v) (H-delta v) (L'-delta q) (H'-delta q) j F'
      hbox hL hH hL' hH' hF' hv him
    apply hcomp.trans
    apply UrnTransportSupport.avg_mono (trim i p) (fun a v=>hpn a v) _ _ hv
    intro f hf
    exact insert_label_le F j q v i hjq hF f
  exact (by unfold avg at hcomp; have hh := (div_le_div_iff₀ ht hz).mp hcomp; linarith)
lemma count_max (f : I→J) (j : J) : count f j ≤ (Fintype.card I:ℤ) := by
  unfold count
  calc
    _ ≤ ∑ _ : I,(1:ℤ) := sum_le_sum fun i _=>by split <;> norm_num
    _=_ := by simp
lemma free_coord_mass (p : I→J→ℝ) (lo hi : J→ℤ) (j : J) (l h : ℤ)
    (hl : lo j ≤ 0) (hh : (Fintype.card I:ℤ) ≤ hi j) (hl' : l ≤ 0) (hh' : (Fintype.card I:ℤ) ≤ h)
    (F : (I→J)→ℝ) :
    mass p (Function.update lo j l) (Function.update hi j h) F=mass p lo hi F := by
  unfold mass
  apply sum_congr rfl
  intro f hf
  have he : InBox (Function.update lo j l) (Function.update hi j h) f ↔ InBox lo hi f := by
    constructor <;> intro H v <;> by_cases hv:v=j
    · subst v; exact ⟨hl.trans (count_nonneg f j),(count_max f j).trans hh⟩
    · simpa [Function.update_of_ne hv] using H v
    · subst v; simp; exact ⟨hl'.trans (count_nonneg f j),(count_max f j).trans hh'⟩
    · simpa [Function.update_of_ne hv] using H v
  simp [he]
lemma label_local (p : I→J→ℝ) (hp : ∀ i j,0<p i j)
    (ih : ∀ i : I,LabelBound (trim i p)) (lo hi : J→ℤ) (j q : J) (l h : ℤ)
    (hl : lo q ≤ l) (hh : hi q ≤ h) (hlj : lo j ≤ 0) (hhj : (Fintype.card I:ℤ) ≤ hi j)
    (hlj' : Function.update lo q l j ≤ 0) (hhj' : (Fintype.card I:ℤ) ≤ Function.update hi q h j)
    (F : (I→J)→ℝ) (hF : LabelMono j F) :
    total p lo hi*mass p (Function.update lo q l) (Function.update hi q h) F ≤ 
    mass p lo hi F*total p (Function.update lo q l) (Function.update hi q h) := by
  by_cases he : q=j
  · subst q
    simp only [Function.update_self] at hlj' hhj'
    unfold total
    rw [free_coord_mass p lo hi j l h hlj hhj hlj' hhj' F,
      free_coord_mass p lo hi j l h hlj hhj hlj' hhj' (fun _=>1)]
    exact le_of_eq (mul_comm _ _)
  · unfold total
    rw [mass_interval p lo hi (fun _=>1) q,mass_interval p lo hi F q,
      mass_interval p (Function.update lo q l) (Function.update hi q h) F q,
      mass_interval p (Function.update lo q l) (Function.update hi q h) (fun _=>1) q]
    simp only [Function.update_self,Function.update_idem]
    exact interval_cross _ _ _ _ _ _ hl hh
      (fun s t hst=>label_exact_step p hp ih lo hi j q (Ne.symm he) s t hst F hF hlj hhj)
lemma label_step (p : I→J→ℝ) (hp : ∀ i j,0<p i j) (ih : ∀ i : I,LabelBound (trim i p)) : LabelBound p := by
  intro lo hi lo' hi' j F hb hlj hhj hlj' hhj' hF hz hz'
  have hB (S : Finset J) := patch_bounds S lo lo' hb.1
  have hC (S : Finset J) := patch_bounds S hi hi' hb.2
  have hL (S : Finset J) : patch S lo lo' j ≤ 0 := ((hB S).2 j).trans hlj'
  have hH (S : Finset J) : (Fintype.card I:ℤ) ≤ patch S hi hi' j := hhj.trans ((hC S).1 j)
  have hP (S : Finset J) : 0<total p (patch S lo lo') (patch S hi hi') := by
    rw [positive_iff p hp,feasible_iff]
    have old := (feasible_iff (I:=I) lo hi).mp ((positive_iff p hp lo hi).mp hz)
    have new := (feasible_iff (I:=I) lo' hi').mp ((positive_iff p hp lo' hi').mp hz')
    refine ⟨fun v=>?_,?_,?_⟩
    · by_cases h:v∈S
      · simpa [patch,h] using new.1 v
      · simpa [patch,h] using old.1 v
    · exact (sum_le_sum fun v _=>max_le_max le_rfl ((hB S).2 v)).trans new.2.1
    · exact old.2.2.trans (sum_le_sum fun v _=>(hC S).1 v)
  let A := fun S : Finset J => avg p (patch S lo lo') (patch S hi hi') F
  have hA (S : Finset J) : A S ≤ A ∅ := by
    induction S using Finset.induction_on with
    | empty => exact le_rfl
    | insert q S hq ihS =>
      apply le_trans _ ihS
      dsimp [A]
      unfold avg
      apply (div_le_div_iff₀ (hP (insert q S)) (hP S)).mpr
      have h1 := hL (insert q S)
      have h2 := hH (insert q S)
      rw [patch_insert,patch_insert] at *
      have he := label_local p hp ih (patch S lo lo') (patch S hi hi') j q (lo' q) (hi' q)
        ((hB S).2 q) ((hC S).2 q) (hL S) (hH S) h1 h2 F hF
      linarith
  have hu := hA univ
  have hpu (a b : J→ℤ) : patch univ a b=b := by funext v; simp [patch]
  have hpe (a b : J→ℤ) : patch ∅ a b=a := by funext v; simp [patch]
  dsimp [A] at hu
  rw [hpu,hpu,hpe,hpe] at hu
  exact hu
theorem label_all_aux (n : ℕ) :
    ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I=n →
      ∀ (p : I→J→ℝ), (∀ i j,0<p i j) → LabelBound p := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro I instI decI hcard p hp
    have hh (i : I) : LabelBound (trim i p) :=
      ih (Fintype.card {a : I // a≠i}) (by rw [← hcard]; exact delete_card_lt i) _ rfl _ (fun a j=>hp a j)
    exact label_step p hp hh
theorem label_all (p : I→J→ℝ) (hp : ∀ i j,0<p i j) : LabelBound p :=
  label_all_aux (Fintype.card I) I rfl p hp
end UrnLabel

open Finset
open scoped BigOperators
namespace UrnBridge
open UrnCore UrnMix UrnSupport UrnRatio UrnRatioInd UrnIntervals UrnGlobalOdds UrnCountDom UrnCountB UrnLabel UrnTransportSupport
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

noncomputable def outside (j : J) (f : I→J) : J→ℤ := Function.update (count f) j 0
noncomputable def vectors (j : J) : Finset (J→ℤ) := Finset.univ.image (outside (I:=I) j)
noncomputable def fiberHi (j : J) (c : J→ℤ) : J→ℤ := Function.update c j (Fintype.card I:ℤ)

set_option maxHeartbeats 5000000 in
lemma outside_self (j : J) (f : I→J) : outside j f j=0 := by simp [outside]
set_option maxHeartbeats 5000000 in
lemma outside_other (j : J) (f : I→J) (v : J) (hv:v≠j) : outside j f v=count f v := by simp [outside,Function.update_of_ne hv]
set_option maxHeartbeats 5000000 in
lemma outside_mem (j : J) (f : I→J) : outside j f∈vectors (I:=I) j := by
  classical
  exact mem_image.mpr ⟨f,mem_univ _,rfl⟩
set_option maxHeartbeats 5000000 in
lemma vector_zero (j : J) (c : J→ℤ) (hc:c∈vectors (I:=I) j) : c j=0 := by
  classical
  obtain ⟨f,_,rfl⟩ := mem_image.mp hc
  exact outside_self j f
set_option maxHeartbeats 5000000 in
lemma fiber_iff (j : J) (f : I→J) (c : J→ℤ) (hc:c j=0) :
    InBox c (fiberHi (I:=I) j c) f ↔ outside j f=c := by
  constructor
  · intro h
    funext v
    by_cases hv:v=j
    · subst v; simp [outside_self,hc]
    · rw [outside_other j f v hv]
      have hh:=h v
      simp [fiberHi,Function.update_of_ne hv] at hh
      omega
  · intro h v
    by_cases hv:v=j
    · subst v
      simp [hc,fiberHi]
      exact ⟨count_nonneg f j,count_max f j⟩
    · have hh := congrFun h v
      rw [outside_other j f v hv] at hh
      simp [fiberHi,Function.update_of_ne hv,hh]
set_option maxHeartbeats 5000000 in
lemma fiber_positive (p : I→J→ℝ) (hp : ∀ i j,0<p i j) (j : J) (c : J→ℤ)
    (hc:c∈vectors (I:=I) j) : 0<total p c (fiberHi (I:=I) j c) := by
  classical
  obtain ⟨f,_,hf⟩ := mem_image.mp hc
  exact (positive_iff p hp _ _).mpr ⟨f,(fiber_iff j f c (vector_zero j c hc)).mpr hf⟩
set_option maxHeartbeats 5000000 in
lemma outside_count_eq (j : J) (f g : I→J) (h:outside j f=outside j g) : count f=count g := by
  have he (v : J) (hv:v≠j) : count f v=count g v := by
    have hh:=congrFun h v
    simpa [outside,Function.update_of_ne hv] using hh
  have hs : (∑ v∈univ.erase j,count f v)=(∑ v∈univ.erase j,count g v) :=
    sum_congr rfl fun v hv=>he v (ne_of_mem_erase hv)
  have h1:=count_sum f
  have h2:=count_sum g
  rw [← sum_erase_add _ _ (mem_univ j),hs] at h1
  rw [← sum_erase_add _ _ (mem_univ j)] at h2
  funext v
  by_cases hv:v=j
  · subst v; linarith
  · exact he v hv

noncomputable def E (p : I→J→ℝ) (j : J) (F : (I→J)→ℝ) (c : J→ℤ) : ℝ :=
  avg p c (fiberHi (I:=I) j c) F
set_option maxHeartbeats 5000000 in
lemma E_desc (p : I→J→ℝ) (hp : ∀ i j,0<p i j) (j : J) (F : (I→J)→ℝ)
    (hF : LabelMono j F) (c d : J→ℤ) (hc:c∈vectors (I:=I) j) (hd:d∈vectors (I:=I) j)
    (h : ∀ v,v≠j→c v ≤ d v) : E p j F d ≤ E p j F c := by
  have h1 : c ≤ d := by
    intro v
    by_cases hv:v=j
    · subst v; rw [vector_zero j c hc,vector_zero j d hd]
    · exact h v hv
  have h2 : fiberHi (I:=I) j c ≤ fiberHi (I:=I) j d := by
    intro v
    by_cases hv:v=j
    · subst v; simp [fiberHi]
    · simpa [fiberHi,Function.update_of_ne hv] using h v hv
  exact label_all p hp c (fiberHi (I:=I) j c) d (fiberHi (I:=I) j d) j F ⟨h1,h2⟩
    (by rw [vector_zero j c hc]) (by simp [fiberHi]) (by rw [vector_zero j d hd]) (by simp [fiberHi])
    hF (fiber_positive p hp j c hc) (fiber_positive p hp j d hd)
set_option maxHeartbeats 5000000 in
lemma E_le_one (p : I→J→ℝ) (hp : ∀ i j,0<p i j) (j : J) (F : (I→J)→ℝ)
    (hF : ∀ f,F f ≤ 1) (c : J→ℤ) (hc:c∈vectors (I:=I) j) : E p j F c ≤ 1 := by
  have ht := fiber_positive p hp j c hc
  unfold E avg
  rw [div_le_iff₀ ht,one_mul]
  exact mass_mono p (fun i j=>(hp i j).le) _ _ (fun f _=>hF f)

noncomputable def values (p : I→J→ℝ) (j : J) (F : (I→J)→ℝ) (x : J→ℤ) : Finset ℝ := by
  classical
  exact insert (-1) (((vectors (I:=I) j).filter (fun c=>∀ v,v≠j→c v ≤ x v)).image (fun c=>-E p j F c))
noncomputable def G (p : I→J→ℝ) (j : J) (F : (I→J)→ℝ) (x : J→ℤ) : ℝ :=
  (values p j F x).max' (by
    classical
    unfold values
    exact insert_nonempty _ _)
set_option maxHeartbeats 5000000 in
lemma G_mono (p : I→J→ℝ) (j : J) (F : (I→J)→ℝ) (x y : J→ℤ)
    (h:∀ v,v≠j→x v ≤ y v) : G p j F x ≤ G p j F y := by
  classical
  unfold G
  apply le_max'
  have hmem := max'_mem (values p j F x) (by unfold values; exact insert_nonempty _ _)
  have sub : values p j F x⊆values p j F y := by
    intro a ha
    simp only [values,mem_insert,mem_image,mem_filter] at ha ⊢
    rcases ha with h|⟨c,⟨hc,hcx⟩,rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨c,⟨hc,fun v hv=>(hcx v hv).trans (h v hv)⟩,rfl⟩
  exact sub hmem
set_option maxHeartbeats 5000000 in
lemma G_eq (p : I→J→ℝ) (hp : ∀ i j,0<p i j) (j : J) (F : (I→J)→ℝ)
    (hF : LabelMono j F) (h1:∀ f,F f ≤ 1) (f : I→J) :
    G p j F (count f) = -E p j F (outside j f) := by
  classical
  let c:=outside j f
  have hc:c∈vectors (I:=I) j:=outside_mem j f
  unfold G
  apply le_antisymm
  · apply max'_le
    intro a ha
    simp only [values,mem_insert,mem_image,mem_filter] at ha
    rcases ha with ha|⟨d,⟨hd,hdf⟩,rfl⟩
    · rw [ha]; linarith [E_le_one p hp j F h1 c hc]
    · apply neg_le_neg
      exact E_desc p hp j F hF d c hd hc (fun v hv=>by simpa [c,outside,Function.update_of_ne hv] using hdf v hv)
  · apply le_max'
    simp only [values,mem_insert,mem_image,mem_filter]
    exact Or.inr ⟨c,⟨hc,fun v hv=>by simp [c,outside,Function.update_of_ne hv]⟩,rfl⟩

set_option maxHeartbeats 5000000 in
lemma mass_fiber_partition (p : I→J→ℝ) (lo hi : J→ℤ) (j : J) (F : (I→J)→ℝ) :
    mass p lo hi F = ∑ c∈vectors (I:=I) j,
      ∑ f : I→J, if outside j f=c ∧ InBox lo hi f then weight p f*F f else 0 := by
  classical
  unfold mass
  rw [sum_comm]
  apply sum_congr rfl
  intro f hf
  rw [sum_eq_single (outside j f)]
  · simp
  · intro c hc hne
    simp [Ne.symm hne]
  · exact fun h=>False.elim (h (outside_mem j f))

set_option maxHeartbeats 5000000 in
lemma fiber_mass_good (p : I→J→ℝ) (lo hi : J→ℤ) (j : J) (c : J→ℤ)
    (hc:c∈vectors (I:=I) j) (F : (I→J)→ℝ)
    (hgood:∃ g : I→J,outside j g=c ∧ InBox lo hi g) :
    (∑ f : I→J, if outside j f=c ∧ InBox lo hi f then weight p f*F f else 0)=
      mass p c (fiberHi (I:=I) j c) F := by
  classical
  obtain ⟨g,hg,hbox⟩:=hgood
  unfold mass
  apply sum_congr rfl
  intro f hf
  have he : (outside j f=c ∧ InBox lo hi f) ↔ InBox c (fiberHi (I:=I) j c) f := by
    rw [fiber_iff j f c (vector_zero j c hc)]
    constructor
    · exact And.left
    · intro hh
      refine ⟨hh,?_⟩
      have hc' := outside_count_eq j f g (hh.trans hg.symm)
      unfold InBox at *
      rw [hc']
      exact hbox
  simp [he]
set_option maxHeartbeats 5000000 in
lemma fiber_mass_bad (p : I→J→ℝ) (lo hi : J→ℤ) (j : J) (c : J→ℤ)
    (F : (I→J)→ℝ) (hbad:¬∃ g : I→J,outside j g=c ∧ InBox lo hi g) :
    (∑ f : I→J, if outside j f=c ∧ InBox lo hi f then weight p f*F f else 0)=0 := by
  classical
  apply sum_eq_zero
  intro f hf
  rw [if_neg (fun h=>hbad ⟨f,h⟩)]

set_option maxHeartbeats 5000000 in
lemma mass_conditional (p : I→J→ℝ) (hp : ∀ i j,0<p i j) (lo hi : J→ℤ)
    (j : J) (F : (I→J)→ℝ) :
    mass p lo hi F=mass p lo hi (fun f=>E p j F (outside j f)) := by
  classical
  rw [mass_fiber_partition p lo hi j F,mass_fiber_partition p lo hi j]
  apply sum_congr rfl
  intro c hc
  by_cases hgood:∃ g : I→J,outside j g=c ∧ InBox lo hi g
  · rw [fiber_mass_good p lo hi j c hc F hgood,fiber_mass_good p lo hi j c hc _ hgood]
    have he : mass p c (fiberHi (I:=I) j c) (fun f=>E p j F (outside j f)) =
        E p j F c*total p c (fiberHi (I:=I) j c) := by
      unfold total mass
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro f hf
      by_cases hh:InBox c (fiberHi (I:=I) j c) f
      · simp only [if_pos hh,mul_one]
        rw [(fiber_iff j f c (vector_zero j c hc)).mp hh,mul_comm]
      · simp [hh]
    rw [he]
    unfold E avg
    field_simp [ne_of_gt (fiber_positive p hp j c hc)]
  · rw [fiber_mass_bad p lo hi j c F hgood,fiber_mass_bad p lo hi j c _ hgood]

set_option maxHeartbeats 5000000 in
lemma avg_G (p : I→J→ℝ) (hp : ∀ i j,0<p i j) (lo hi : J→ℤ) (j : J)
    (F : (I→J)→ℝ) (hF : LabelMono j F) (h1:∀ f,F f ≤ 1) :
    avg p lo hi (fun f=>G p j F (count f)) = -avg p lo hi F := by
  have he : (fun f=>G p j F (count f))=(fun f=>-E p j F (outside j f)) :=
    funext (G_eq p hp j F hF h1)
  rw [he,avg_neg]
  unfold avg
  rw [← mass_conditional p hp lo hi j F]

set_option maxHeartbeats 5000000 in
theorem adjacent (p : I→J→ℝ) (hp : ∀ i j,0<p i j) (lo hi : J→ℤ) (j : J) (k : ℤ)
    (F : (I→J)→ℝ) (hF : LabelMono j F) (h1:∀ f,F f ≤ 1)
    (hl:0<rankMass p lo hi j k) (hh:0<rankMass p lo hi j (k+1)) :
    avg p (Function.update lo j k) (Function.update hi j k) F ≤ 
    avg p (Function.update lo j (k+1)) (Function.update hi j (k+1)) F := by
  have H := (count_all p hp).1 lo hi j k (G p j F) (G_mono p j F) hl hh
  rw [avg_G p hp _ _ j F hF h1,avg_G p hp _ _ j F hF h1] at H
  linarith
set_option maxHeartbeats 5000000 in
theorem all_ranks (p : I→J→ℝ) (hp : ∀ i j,0<p i j) (lo hi : J→ℤ) (j : J) (k l : ℤ)
    (hkl:k ≤ l) (F : (I→J)→ℝ) (hF : LabelMono j F) (h1:∀ f,F f ≤ 1)
    (hk:0<rankMass p lo hi j k) (hl:0<rankMass p lo hi j l) :
    avg p (Function.update lo j k) (Function.update hi j k) F ≤ 
    avg p (Function.update lo j l) (Function.update hi j l) F := by
  have h : ∀ n : ℕ, k+(n:ℤ) ≤ l →
      avg p (Function.update lo j k) (Function.update hi j k) F ≤ 
      avg p (Function.update lo j (k+(n:ℤ))) (Function.update hi j (k+(n:ℤ))) F := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      rw [Nat.cast_succ,← add_assoc]
      have hpos1:=rank_gap p hp lo hi j hk hl (show k ≤ k+(n:ℤ) by omega) (show k+(n:ℤ) ≤ l by omega)
      have hpos2:=rank_gap p hp lo hi j hk hl (show k ≤ k+(n:ℤ)+1 by omega) (show k+(n:ℤ)+1 ≤ l by omega)
      exact (ih (by omega)).trans (adjacent p hp lo hi j (k+(n:ℤ)) F hF h1 hpos1 hpos2)
  have he:k+((l-k).toNat:ℤ)=l:=by omega
  simpa only [he] using h (l-k).toNat (by omega)
end UrnBridge

open Finset Filter
open scoped BigOperators Topology
namespace UrnLimit
open UrnCore UrnMix UrnSupport UrnRatio UrnRatioInd UrnIntervals UrnGlobalOdds UrnCountDom UrnCountB UrnLabel UrnTransportSupport UrnBridge
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
lemma total_mono_weights (p q : I→J→ℝ) (hp:∀ i j,0 ≤ p i j) (hpq:∀ i j,p i j ≤ q i j)
    (lo hi:J→ℤ) : total p lo hi ≤ total q lo hi := by
  unfold total mass
  apply sum_le_sum
  intro f hf
  split
  · simp only [mul_one]
    unfold weight
    exact prod_le_prod (fun i _=>hp i (f i)) (fun i _=>hpq i (f i))
  · rfl
lemma mass_continuous (p : I→J→ℝ) (lo hi:J→ℤ) (F:(I→J)→ℝ) :
    Continuous (fun t:ℝ=>mass (fun i j=>p i j+t) lo hi F) := by
  classical
  unfold mass
  apply continuous_finset_sum
  intro f hf
  by_cases h:InBox lo hi f
  · simp only [if_pos h,weight]
    apply Continuous.mul _ continuous_const
    exact continuous_finset_prod _ fun i _=>continuous_const.add continuous_id
  · simp only [if_neg h]
    exact continuous_const
theorem all_ranks_nonneg (p : I→J→ℝ) (hp : ∀ i j,0 ≤ p i j) (lo hi : J→ℤ) (j : J) (k l : ℤ)
    (hkl:k ≤ l) (F : (I→J)→ℝ) (hF : LabelMono j F) (h1:∀ f,F f ≤ 1)
    (hk:0<rankMass p lo hi j k) (hl:0<rankMass p lo hi j l) :
    avg p (Function.update lo j k) (Function.update hi j k) F ≤ 
    avg p (Function.update lo j l) (Function.update hi j l) F := by
  let A:=fun t:ℝ=>mass (fun i j=>p i j+t) (Function.update lo j k) (Function.update hi j k) F *
    total (fun i j=>p i j+t) (Function.update lo j l) (Function.update hi j l)
  let B:=fun t:ℝ=>mass (fun i j=>p i j+t) (Function.update lo j l) (Function.update hi j l) F *
    total (fun i j=>p i j+t) (Function.update lo j k) (Function.update hi j k)
  have hA : Continuous A := (mass_continuous p _ _ F).mul (mass_continuous p _ _ (fun _=>1))
  have hB : Continuous B := (mass_continuous p _ _ F).mul (mass_continuous p _ _ (fun _=>1))
  have hpos (t:ℝ) (ht:0<t) : A t ≤ B t := by
    let q := fun i j=>p i j+t
    have hq : ∀ i j,0<q i j := fun i j=>by dsimp [q]; linarith [hp i j]
    have hpq : ∀ i j,p i j ≤ q i j := fun i j=>by dsimp [q]; linarith
    have hK : 0<rankMass q lo hi j k := hk.trans_le (total_mono_weights p q hp hpq _ _)
    have hL : 0<rankMass q lo hi j l := hl.trans_le (total_mono_weights p q hp hpq _ _)
    exact (div_le_div_iff₀ hK hL).mp (all_ranks q hq lo hi j k l hkl F hF h1 hK hL)
  have hh : A 0 ≤ B 0 := by
    apply le_of_tendsto_of_tendsto (b:=𝓝[Set.Ioi (0:ℝ)] 0) (hA.continuousAt.continuousWithinAt) (hB.continuousAt.continuousWithinAt)
    have he : ∀ᶠ t in 𝓝[Set.Ioi (0:ℝ)] 0, t∈Set.Ioi (0:ℝ) := self_mem_nhdsWithin
    exact he.mono fun t ht=>hpos t ht
  unfold avg
  apply (div_le_div_iff₀ hk hl).mpr
  simpa [A,B,rankMass] using hh
end UrnLimit

open Finset
open scoped BigOperators
namespace OMA.S_kahn_neiman_normalized_matching_interval_urns
open UrnCore UrnSupport UrnMix UrnLabel UrnLimit UrnCountPartition

def target (n : ℕ) (hn : 0<n) : Fin n := ⟨n-1,by omega⟩
set_option maxHeartbeats 5000000 in
lemma target_iff {n : ℕ} (hn:0<n) (a:Fin n) : a=target n hn ↔ (a:ℕ)+1=n := by
  constructor
  · intro h; subst a; simp [target]; omega
  · intro h; apply Fin.ext; simp [target]; omega
set_option maxHeartbeats 5000000 in
lemma balls_eq {m n : ℕ} (hn:0<n) (f:Fin m→Fin n) :
    ballsInLastUrn f=univ.filter (fun i=>f i=target n hn) := by
  classical
  ext i
  simp [ballsInLastUrn,target_iff hn]
set_option maxHeartbeats 5000000 in
lemma count_occ {m n : ℕ} (f:Fin m→Fin n) (j:Fin n) :
    count f j=(occupancy f j:ℤ) := by
  classical
  unfold count occupancy
  rw [card_eq_sum_ones]
  push_cast
  rw [Finset.sum_filter]
def lower {n:ℕ} (d:ℕ) (l:Fin n→ℕ) : Fin n→ℤ := fun j=>if (j:ℕ)<d then (l j:ℤ) else 0
def upper {n:ℕ} (m d:ℕ) (h:Fin n→ℕ) : Fin n→ℤ := fun j=>if (j:ℕ)<d then (h j:ℤ) else m
set_option maxHeartbeats 5000000 in
lemma event_box {m n : ℕ} (d:ℕ) (l h:Fin n→ℕ) (f:Fin m→Fin n) :
    f∈eventQ m d l h ↔ InBox (lower d l) (upper m d h) f := by
  classical
  simp only [eventQ,mem_filter,mem_univ,true_and,InBox]
  constructor
  · intro H j
    by_cases hj:(j:ℕ)<d
    · have hh:=H j hj
      simp only [lower,upper,if_pos hj,count_occ]
      exact ⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2⟩
    · simp only [lower,upper,if_neg hj]
      exact ⟨count_nonneg f j,by simpa using count_le_card f j⟩
  · intro H j hj
    have hh:=H j
    simp only [lower,upper,if_pos hj,count_occ] at hh
    exact ⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2⟩
set_option maxHeartbeats 5000000 in
lemma rank_box {m n : ℕ} (d:ℕ) (hd:d<n) (l h:Fin n→ℕ) (f:Fin m→Fin n) (r:ℕ) :
    InBox (Function.update (lower d l) (target n (by omega)) (r:ℤ))
      (Function.update (upper m d h) (target n (by omega)) (r:ℤ)) f ↔
      f∈eventQ m d l h ∧ (ballsInLastUrn f).card=r := by
  let j:=target n (by omega)
  change InBox (Function.update (lower d l) j (r:ℤ)) (Function.update (upper m d h) j (r:ℤ)) f ↔ f∈eventQ m d l h ∧ (ballsInLastUrn f).card=r
  have hj : ¬(j:ℕ)<d := by dsimp [j,target]; omega
  have hc : count f j=((ballsInLastUrn f).card:ℤ) := by
    rw [balls_eq (by omega)]
    exact count_occ f j
  rw [event_box]
  constructor
  · intro H
    refine ⟨fun v=>?_,?_⟩
    · by_cases hv:v=j
      · subst v
        simp [lower,upper,hj]
        exact ⟨count_nonneg f j,by simpa using count_le_card f j⟩
      · simpa [Function.update_of_ne hv] using H v
    · have hh:=H j
      simp [hc] at hh
      omega
  · rintro ⟨H,hr⟩ v
    by_cases hv:v=j
    · subst v
      simp [hc,hr]
    · simpa [Function.update_of_ne hv] using H v
set_option maxHeartbeats 5000000 in
lemma family_sum {m n:ℕ} (p:Fin m→Fin n→ℝ) (d:ℕ) (l h:Fin n→ℕ)
    (A:Finset (Finset (Fin m))) :
    ∑ S∈A,condLaw p d l h S =
      prob p ((eventQ m d l h).filter fun f=>ballsInLastUrn f∈A) / prob p (eventQ m d l h) := by
  classical
  unfold condLaw prob
  rw [← Finset.sum_div]
  congr 1
  exact sum_fiberwise_eq_sum_filter _ _ ballsInLastUrn (fun f=>∏ i,p i (f i))
noncomputable def indicator {m n:ℕ} (F:Finset (Finset (Fin m))) (f:Fin m→Fin n) : ℝ :=
  if ballsInLastUrn f∈F then 1 else 0
set_option maxHeartbeats 5000000 in
lemma indicator_mono {m n:ℕ} (hn:0<n) (F:Finset (Finset (Fin m)))
    (hF:IsUpperSet (F:Set (Finset (Fin m)))) :
    LabelMono (target n hn) (indicator (n:=n) F) := by
  intro f g hf
  unfold indicator
  by_cases h:ballsInLastUrn f∈F
  · have hs:ballsInLastUrn f⊆ballsInLastUrn g := by
      rw [balls_eq hn,balls_eq hn]
      intro i hi
      simp only [mem_filter,mem_univ,true_and] at hi ⊢
      exact hf i hi
    have hg:ballsInLastUrn g∈F := hF hs h
    simp [h,hg]
  · simp [h]; split <;> norm_num
set_option maxHeartbeats 5000000 in
lemma indicator_le_one {m n:ℕ} (F:Finset (Finset (Fin m))) (f:Fin m→Fin n) :
    indicator F f ≤ 1 := by unfold indicator; split <;> norm_num

set_option maxHeartbeats 5000000 in
lemma mass_family {m n:ℕ} (p:Fin m→Fin n→ℝ) (d:ℕ) (hd:d<n) (l h:Fin n→ℕ)
    (F:Finset (Finset (Fin m))) (r:ℕ) :
    prob p ((eventQ m d l h).filter fun f=>ballsInLastUrn f∈F∩powersetCard r univ) =
      mass p (Function.update (lower d l) (target n (by omega)) (r:ℤ))
        (Function.update (upper m d h) (target n (by omega)) (r:ℤ)) (indicator F) := by
  classical
  unfold prob mass weight indicator
  rw [sum_filter]
  -- Expand the remaining sum over eventQ as a filtered sum over all assignments.
  unfold eventQ
  rw [sum_filter]
  apply sum_congr rfl
  intro f hf
  have he := rank_box d hd l h f r
  simp only [eventQ,mem_filter,mem_univ,true_and] at he
  simp only [mem_inter,mem_powersetCard,subset_univ,true_and]
  by_cases hb : ∀ j:Fin n,(j:ℕ)<d→l j ≤ occupancy f j ∧ occupancy f j ≤ h j
  all_goals by_cases hr:(ballsInLastUrn f).card=r
  all_goals by_cases hF:ballsInLastUrn f∈F
  all_goals simp [hb,hr,hF,he]

set_option maxHeartbeats 5000000 in
lemma total_family {m n:ℕ} (p:Fin m→Fin n→ℝ) (d:ℕ) (hd:d<n) (l h:Fin n→ℕ) (r:ℕ) :
    prob p ((eventQ m d l h).filter fun f=>ballsInLastUrn f∈powersetCard r univ) =
      rankMass p (lower d l) (upper m d h) (target n (by omega)) (r:ℤ) := by
  classical
  have he:=mass_family p d hd l h (univ:Finset (Finset (Fin m))) r
  have hE : indicator (n:=n) (univ:Finset (Finset (Fin m)))=(fun _=>1) := by
    funext f
    simp [indicator]
  rw [hE] at he
  simpa [rankMass,total] using he

set_option maxHeartbeats 5000000 in
theorem urn_solution_impl :
    ∀ (m n : ℕ) (p : Fin m → Fin n → ℝ), (∀ i j, 0  ≤  p i j) → (∀ i, ∑ j, p i j = 1) →
      ∀ d : ℕ, d < n → ∀ ℓ h : Fin n → ℕ, (∀ j : Fin n, (j : ℕ) < d → ℓ j  ≤  h j) →
        0 < prob p (eventQ m d ℓ h) →
        HasNormalizedMatching (condLaw p d ℓ h) := by
  intro m n p hp _ d hd l h _ hQ F hF a b hab ha hb
  have hn : 0<n := by omega
  let j:=target n hn
  have hA : levelMass (condLaw p d l h) a = rankMass p (lower d l) (upper m d h) j a / prob p (eventQ m d l h) := by
    unfold levelMass
    rw [family_sum,total_family p d hd]
  have hB : levelMass (condLaw p d l h) b = rankMass p (lower d l) (upper m d h) j b / prob p (eventQ m d l h) := by
    unfold levelMass
    rw [family_sum,total_family p d hd]
  have hpa : 0<rankMass p (lower d l) (upper m d h) j a := by rw [hA] at ha; exact (div_pos_iff.mp ha).elim And.left (fun h=>False.elim (not_lt_of_ge hQ.le h.2))
  have hpb : 0<rankMass p (lower d l) (upper m d h) j b := by rw [hB] at hb; exact (div_pos_iff.mp hb).elim And.left (fun h=>False.elim (not_lt_of_ge hQ.le h.2))
  rw [hA,hB,family_sum,family_sum,mass_family p d hd,mass_family p d hd]
  rw [div_div_div_cancel_right₀ (ne_of_gt hQ),div_div_div_cancel_right₀ (ne_of_gt hQ)]
  exact all_ranks_nonneg p hp (lower d l) (upper m d h) j a b (by exact_mod_cast hab.le)
    (indicator F) (indicator_mono hn F hF) (indicator_le_one F) hpa hpb
end OMA.S_kahn_neiman_normalized_matching_interval_urns

set_option maxHeartbeats 5000000 in
theorem OMA.solution : type_of% @OMA.S_kahn_neiman_normalized_matching_interval_urns.main :=
  OMA.S_kahn_neiman_normalized_matching_interval_urns.urn_solution_impl
