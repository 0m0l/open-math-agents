import OMAStatements.S_mo_428458

open OMA.S_mo_428458 Set Filter
open scoped Topology
namespace PrimeTupling

theorem sizeSucc (p k : ℕ) : size p (k+1)=size p k*p := pow_succ .. 
theorem sizePos {p : ℕ} (hp : 0 < p) (k : ℕ) : 0 < size p k := pow_pos hp _
theorem siteMod (p : ℕ) (d : ℝ) (v : ℕ → ℝ) (k : ℕ) (s : ℝ) (n : ℕ) :
    sites p d v k s (n%size p k) = sites p d v k s n := by
  cases k with
  | zero => simp [sites,size]
  | succ k => simp only [sites,Nat.mod_mod]
theorem merge (p : ℕ) (d : ℝ) (v : ℕ → ℝ) (k i : ℕ) :
    sites p d v (k+1) 0 i = sites p d v k 1 i := by
  simp only [sites,zero_mul,add_zero,sizeSucc,Nat.mod_mul_right_mod,siteMod]

theorem flatHat {a x : ℝ} (ha : 0 ≤ a) (hx : |x| ≤ a/4) : hat a x = a := by
  simp [hat,min_eq_left (by linarith : a ≤ 2*a-4*|x|),max_eq_right ha]
theorem offHat {a x : ℝ} (hx : a/2 ≤ |x|) : hat a x = 0 := by
  apply max_eq_left
  exact (min_le_right ..).trans (by linarith)
theorem hatZero (x : ℝ) : hat 0 x = 0 := offHat (by simpa using abs_nonneg x)

theorem siteCont (p : ℕ) (d : ℝ) (k i : ℕ) :
    Continuous (fun z : (ℕ → ℝ)×ℝ ↦ sites p d z.1 k z.2 i) := by
  induction k generalizing i with
  | zero => exact continuous_snd.mul ((continuous_apply _).comp continuous_fst)
  | succ k ih =>
    exact ((ih _).comp (continuous_fst.prodMk continuous_const)).add ((continuous_snd.mul continuous_const).mul continuous_const)

theorem incCont (p : ℕ) (d : ℝ) (k : ℕ) :
    Continuous (fun z : (ℕ → ℝ)×ℝ×ℝ ↦ increment p d z.1 k z.2.1 z.2.2) := by
  have v (j i : ℕ) : Continuous (fun z : (ℕ → ℝ)×ℝ×ℝ ↦ sites p d z.1 j z.2.1 i) :=
    (siteCont p d j i).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  cases k with
  | zero =>
    apply continuous_finsetSum
    intro i _
    apply ((continuous_apply _).comp continuous_fst).mul
    unfold hat
    exact continuous_const.max ((continuous_fst.comp continuous_snd).min
      ((continuous_const.mul (continuous_fst.comp continuous_snd)).sub
        (continuous_const.mul ((((continuous_snd.comp continuous_snd).sub (v 0 i)).div_const d).abs))))
  | succ k =>
    apply continuous_finsetSum
    intro i _
    apply continuous_const.mul
    unfold hat
    have cs := (continuous_fst.comp (continuous_snd (X:=ℕ → ℝ) (Y:=ℝ×ℝ))).mul
      (continuous_const (y:=step p d k))
    exact continuous_const.max (cs.min ((continuous_const.mul cs).sub
      (continuous_const.mul (((continuous_snd.comp continuous_snd).sub (v (k+1) i)).abs))))

theorem incZero (p : ℕ) (d : ℝ) (v : ℕ → ℝ) (k : ℕ) (x : ℝ) : increment p d v k 0 x = 0 := by
  cases k <;> simp [increment,hatZero]

noncomputable def stage (p : ℕ) (d : ℝ) (v : ℕ → ℝ) (k : ℕ) (s x : ℝ) :=
  ∑ j ∈ Finset.range k,increment p d v j 1 x + increment p d v k s x

theorem stageSucc (p : ℕ) (d : ℝ) (v : ℕ → ℝ) (k : ℕ) (s x : ℝ) :
    stage p d v (k+1) s x = stage p d v k 1 x+increment p d v (k+1) s x := by
  simp [stage,Finset.sum_range_succ]

theorem finiteSum (p : ℕ) (d : ℝ) (v : ℕ → ℝ) (t x : ℝ) {K : ℕ} (ht : t ≤ K) :
    family p d v t x = ∑ j ∈ Finset.range K,increment p d v j (max 0 (min 1 (t-j))) x := by
  apply tsum_eq_sum
  intro j hj
  have hK : K ≤ j := Nat.le_of_not_gt (fun h ↦ hj (Finset.mem_range.mpr h))
  have hl : t-(j:ℝ) ≤ 0 := sub_nonpos.mpr (ht.trans (by exact_mod_cast hK))
  rw [max_eq_left ((min_le_right ..).trans hl),incZero]

theorem familyCont (p : ℕ) (d : ℝ) :
    Continuous (fun z : (ℕ → ℝ)×ℝ×ℝ ↦ family p d z.1 z.2.1 z.2.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨K,hK⟩ := exists_nat_gt z.2.1
  let G (q : (ℕ → ℝ)×ℝ×ℝ) := ∑ j ∈ Finset.range K, increment p d q.1 j (max 0 (min 1 (q.2.1-j))) q.2.2
  have hc : Continuous G := by
    apply continuous_finsetSum
    intro j _
    have hq : Continuous (fun q : (ℕ → ℝ)×ℝ×ℝ ↦ (q.1,max 0 (min 1 (q.2.1-j)),q.2.2)) := by fun_prop
    exact (incCont p d j).comp hq
  apply hc.continuousAt.congr_of_eventuallyEq
  filter_upwards [(isOpen_lt (continuous_fst.comp continuous_snd)
    (continuous_const (y:=(K:ℝ)))).mem_nhds hK] with q hq
  exact finiteSum p d q.1 q.2.1 q.2.2 (le_of_lt hq)

theorem atStage (p : ℕ) (d : ℝ) (v : ℕ → ℝ) (k : ℕ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (x : ℝ) :
    family p d v (k+s) x = stage p d v k s x := by
  rw [finiteSum (K:=k+1) p d v _ x (by push_cast; linarith [hs.2]),Finset.sum_range_succ]
  have atK : max 0 (min 1 ((k:ℝ)+s-k)) = s := by
    rw [add_sub_cancel_left,min_eq_right hs.2,max_eq_right hs.1]
  rw [atK]
  unfold stage
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have lt := Finset.mem_range.mp hi
  have li : (i:ℝ)+1 ≤ k := by exact_mod_cast lt
  rw [min_eq_left (by linarith [hs.1] : 1 ≤ (k:ℝ)+s-i),max_eq_right zero_le_one]

theorem gap {p : ℕ} {v : ℕ → ℝ} (hv : ∀ i < p, ∀ j < p, i ≠ j → v i ≠ v j) :
    ∃ d : ℝ, 0 < d ∧ ∀ i < p, ∀ j < p, i ≠ j → d ≤ |v i-v j| := by
  classical
  let pairs := ((Finset.range p).product (Finset.range p)).filter (fun a ↦ a.1 ≠ a.2)
  let S := insert (1:ℝ) (pairs.image (fun a ↦ |v a.1-v a.2|))
  have hS : S.Nonempty := ⟨1,Finset.mem_insert_self ..⟩
  refine ⟨S.min' hS,?_,?_⟩
  · have hm := Finset.min'_mem S hS
    rcases Finset.mem_insert.mp hm with he|hm
    · rw [he]; norm_num
    · obtain ⟨⟨i,j⟩,hp,he⟩ := Finset.mem_image.mp hm
      obtain ⟨hij,hne⟩ := Finset.mem_filter.mp hp
      obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
      rw [← he]
      exact abs_pos.mpr (sub_ne_zero.mpr (hv i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hne))
  · intro i hi j hj hn
    apply Finset.min'_le
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi,Finset.mem_range.mpr hj⟩,hn⟩,rfl⟩

end PrimeTupling


open OMA.S_mo_428458 Set Filter
open scoped Topology
namespace PrimeTupling

def good (p : ℕ) (d : ℝ) (v : ℕ → ℝ) (k : ℕ) (s : ℝ) : Prop :=
  (∀ i < size p k, ∀ j < size p k, i ≠ j →
    4*(s*radius p d k) ≤ |sites p d v k s i-sites p d v k s j|) ∧
  (∀ i < size p k, ∀ x : ℝ, |x-sites p d v k s i| < s*radius p d k →
    stage p d v k s x = sites p d v k s (i+1))

theorem apart {a b x r : ℝ} (hr : 0 ≤ r) (ha : |x-a| < r/4) (hb : r ≤ |a-b|) :
    r/2 ≤ |x-b| := by
  have h := abs_sub_le a x b
  rw [abs_sub_comm a x] at h
  linarith

theorem baseGood {p : ℕ} {d : ℝ} {v : ℕ → ℝ} (hd : 0 < d)
    (gap : ∀ i < p, ∀ j < p, i ≠ j → d ≤ |v i-v j|)
    {s : ℝ} (hs : 0 < s) : good p d v 0 s := by
  have eq (i : ℕ) (hi : i < p) : sites p d v 0 s i = s*v i := by simp [sites,Nat.mod_eq_of_lt hi]
  have sep (i : ℕ) (hi : i < p) (j : ℕ) (hj : j < p) (hn : i ≠ j) :
      s*d ≤ |sites p d v 0 s i-sites p d v 0 s j| := by
    rw [eq i hi,eq j hj,← mul_sub,abs_mul,abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left (gap i hi j hj hn) hs.le
  constructor
  · intro i hi j hj hn
    simp [size] at hi hj
    exact (by dsimp [radius]; nlinarith [mul_pos hs hd] : 4*(s*radius p d 0) ≤ s*d).trans (sep i hi j hj hn)
  · intro i hi x hx
    simp [size] at hi
    simp only [radius] at hx
    simp only [stage,Finset.range_zero,Finset.sum_empty,zero_add,increment]
    rw [Finset.sum_eq_single i]
    · have h := flatHat hs.le (x:=(x-sites p d v 0 s i)/d) (by rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]; nlinarith [mul_pos hs hd])
      rw [h]; simp only [sites]; ring
    · intro j hj hn
      have off := apart (mul_nonneg hs.le hd.le) (by nlinarith [mul_pos hs hd] : |x-sites p d v 0 s i| < s*d/4)
        (sep i hi j (Finset.mem_range.mp hj) hn.symm)
      rw [offHat (by rw [abs_div,abs_of_pos hd,le_div_iff₀ hd]; linarith : s/2 ≤ |(x-sites p d v 0 s j)/d|),mul_zero]
    · exact fun h ↦ False.elim (h (Finset.mem_range.mpr hi))

theorem radPos (p : ℕ) {d : ℝ} (hd : 0 < d) (k : ℕ) : 0 < radius p d k := by
  induction k with
  | zero => dsimp [radius]; positivity
  | succ k ih => dsimp [radius]; positivity

theorem nextGood {p : ℕ} (hp : 0 < p) {d : ℝ} (hd : 0 < d) {v : ℕ → ℝ} (k : ℕ)
    (old : good p d v k 1) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) : good p d v (k+1) s := by
  let L := size p k
  let M := size p (k+1)
  let R := radius p d k
  let r := s*step p d k
  let a := sites p d v k 1
  let b := sites p d v (k+1) s
  have Lp : 0 < L := sizePos hp k
  have Mp : 0 < M := sizePos hp (k+1)
  have Rp : 0 < R := radPos p hd k
  have rp : 0 < r := by dsimp [r,step]; exact mul_pos hs.1 (div_pos Rp (by positivity))
  have rad : s*radius p d (k+1) = r/4 := by dsimp [r,radius,step]; field_simp <;> ring
  have small : r*((p:ℝ)+1) ≤ R/4 := by
    have eq : r*((p:ℝ)+1)=s*(R/4) := by dsimp [r,step,R]; field_simp <;> ring
    rw [eq]; exact mul_le_of_le_one_left (by positivity) hs.2
  have sm : r*((p:ℝ))+r ≤ R/4 := by linarith
  have decomp (i : ℕ) (hi : i < M) : b i = a (i%L)+r*((i/L:ℕ):ℝ) := by
    change a ((i%M)%L)+r*((i%M/L:ℕ):ℝ)=_
    rw [Nat.mod_eq_of_lt hi]
  have digit (i : ℕ) (hi : i < M) : i/L < p := by
    apply (Nat.div_lt_iff_lt_mul Lp).mpr
    simpa [M,L,sizeSucc,Nat.mul_comm] using hi
  have offset (i : ℕ) (hi : i < M) : 0 ≤ r*((i/L:ℕ):ℝ) ∧ r*((i/L:ℕ):ℝ) ≤ r*p :=
    ⟨by positivity, mul_le_mul_of_nonneg_left (by exact_mod_cast (digit i hi).le) rp.le⟩
  have sep (i : ℕ) (hi : i < M) (j : ℕ) (hj : j < M) (hne : i ≠ j) : r ≤ |b i-b j| := by
    rw [decomp i hi,decomp j hj]
    by_cases h : i%L=j%L
    · have hdigit : i/L ≠ j/L := by
        intro hq
        have eq := Nat.mod_add_div i L
        rw [h,hq,Nat.mod_add_div] at eq
        exact hne eq.symm
      rw [h,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos rp]
      have one : (1:ℝ) ≤ |((i/L:ℕ):ℝ)-((j/L:ℕ):ℝ)| := by
        rcases lt_or_gt_of_ne hdigit with lt|lt
        · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast lt.le))]; have hh : ((i/L:ℕ):ℝ)+1 ≤ (j/L:ℕ) := by exact_mod_cast lt
          linarith
        · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast lt.le))]; have hh : ((j/L:ℕ):ℝ)+1 ≤ (i/L:ℕ) := by exact_mod_cast lt
          linarith
      exact le_mul_of_one_le_right rp.le one
    · have dist := old.1 (i%L) (Nat.mod_lt _ Lp) (j%L) (Nat.mod_lt _ Lp) h
      change 4*(1*R) ≤ |a (i%L)-a (j%L)| at dist
      have oi := offset i hi
      have oj := offset j hj
      by_cases order : a (i%L) ≤ a (j%L)
      · rw [abs_of_nonpos (sub_nonpos.mpr order)] at dist
        exact (by linarith : r ≤ -((a (i%L)+r*↑(i/L))-(a (j%L)+r*↑(j/L)))).trans (neg_le_abs _)
      · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge order))] at dist
        exact (by linarith : r ≤ (a (i%L)+r*↑(i/L))-(a (j%L)+r*↑(j/L))).trans (le_abs_self _)
  constructor
  · intro i hi j hj hn
    rw [rad]
    simpa only [show 4*(r/4)=r by ring] using sep i hi j hj hn
  · intro i hi x hx
    rw [rad] at hx
    change |x-b i| < r/4 at hx
    have oi := offset i hi
    have near : |x-a (i%L)| < R := by
      have h := abs_sub_le x (b i) (a (i%L))
      have dist : |b i-a (i%L)| = r*↑(i/L) := by rw [decomp i hi,add_sub_cancel_left,abs_of_nonneg oi.1]
      rw [dist] at h
      linarith [oi.2]
    have oldvalue := old.2 (i%L) (Nat.mod_lt _ Lp) x (by simpa only [one_mul] using near)
    rw [stageSucc,oldvalue]
    simp only [increment]
    rw [Finset.sum_eq_single i]
    · change a (i%L+1)+ _*hat r (x-b i)=b (i+1)
      rw [flatHat rp.le hx.le]
      have idx : ((i+1)%M)%L=(i%L+1)%L := by
        rw [show M=L*p from sizeSucc p k,Nat.mod_mul_right_mod,Nat.mod_add_mod]
      have same : a (((i+1)%M)%L)=a (i%L+1) := by
        rw [idx]; exact siteMod p d v k 1 _
      change _ = a (((i+1)%M)%L)+r*((((i+1)%M)/L:ℕ):ℝ)
      rw [same]; ring
    · intro j hj hn
      have far := apart rp.le hx (sep i hi j (Finset.mem_range.mp hj) hn.symm)
      rw [offHat far,mul_zero]
    · exact fun h ↦ False.elim (h (Finset.mem_range.mpr hi))

end PrimeTupling


open OMA.S_mo_428458 Set Filter
open scoped Topology
namespace PrimeTupling

theorem allGood {p : ℕ} (hp : 0 < p) {d : ℝ} (hd : 0 < d) {v : ℕ → ℝ}
    (gap : ∀ i < p, ∀ j < p, i ≠ j → d ≤ |v i-v j|)
    (k : ℕ) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) : good p d v k s := by
  induction k generalizing s with
  | zero => exact baseGood hd gap hs.1
  | succ k ih => exact nextGood hp hd k (ih ⟨zero_lt_one,le_rfl⟩) hs

theorem returnLaw {M : ℕ} (hM : 0 < M) {X : ℕ → ℝ} {F : ℝ → ℝ}
    (hm : ∀ n : ℕ, X (n%M)=X n)
    (sep : ∀ i < M, ∀ j < M, i ≠ j → X i ≠ X j)
    (flat : ∀ i < M, ∃ ε : ℝ, 0 < ε ∧ ∀ x, |x-X i| < ε → F x=X (i+1)) :
    (∀ i j, X i = X j ↔ i%M = j%M) ∧
    (∀ i, ∃ ε : ℝ, 0 < ε ∧ ∀ x, |x-X i| < ε → F x = X (i+1)) ∧
    (∀ n : ℕ, F^[n] (X 0) = X n) ∧
    (∀ n : ℕ, F^[n] (X 0) = X 0 ↔ M ∣ n) := by
  have eq (i j : ℕ) : X i=X j ↔ i%M=j%M := by
    constructor
    · intro he
      by_contra ht
      exact sep (i%M) (Nat.mod_lt _ hM) (j%M) (Nat.mod_lt _ hM) ht (by simpa only [hm] using he)
    · intro he
      rw [← hm i,← hm j,he]
  have f (i : ℕ) : ∃ ε : ℝ, 0 < ε ∧ ∀ x, |x-X i| < ε → F x=X (i+1) := by
    obtain ⟨ε,hε,near⟩ := flat (i%M) (Nat.mod_lt _ hM)
    have succ : X (i%M+1)=X (i+1) := (eq ..).mpr (Nat.mod_add_mod i M 1)
    exact ⟨ε,hε,fun x hx ↦ (near x (by simpa only [hm] using hx)).trans succ⟩
  have iter (n : ℕ) : F^[n] (X 0)=X n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih]
      obtain ⟨ε,hε,h⟩ := f n
      exact h (X n) (by simpa using hε)
  exact ⟨eq,f,iter,fun n ↦ by rw [iter,eq,Nat.zero_mod,Nat.dvd_iff_mod_eq_zero]⟩

end PrimeTupling

theorem OMA.solution : type_of% @OMA.S_mo_428458.main := by
  intro p hp
  refine ⟨PrimeTupling.familyCont p,?_⟩
  intro v hv
  obtain ⟨d,hd,hgap⟩ := PrimeTupling.gap hv
  refine ⟨d,hd,?_,?_,?_,?_,?_⟩
  · intro x
    simpa using PrimeTupling.finiteSum p d v 0 x (K:=0) (by simp)
  · intro i hi
    simp [sites,Nat.mod_eq_of_lt hi]
  · intro i
    simp [sites]
  · intro k i
    exact ⟨(PrimeTupling.siteCont p d k i).comp (continuous_const.prodMk continuous_id),
      PrimeTupling.merge p d v k i⟩
  · intro k s hs
    have hg := PrimeTupling.allGood (p:=p) (by omega) hd hgap k hs
    have he := PrimeTupling.atStage p d v k (s:=s) ⟨hs.1.le,hs.2⟩
    apply PrimeTupling.returnLaw (PrimeTupling.sizePos (by omega : 0 < p) k) (PrimeTupling.siteMod p d v k s)
    · intro i hi j hj hn h
      have impossible := hg.1 i hi j hj hn
      rw [h,sub_self,abs_zero] at impossible
      exact (not_le_of_gt (mul_pos (by norm_num) (mul_pos hs.1 (PrimeTupling.radPos p hd k)))) impossible
    · intro i hi
      exact ⟨s*radius p d k,mul_pos hs.1 (PrimeTupling.radPos p hd k),
        fun x hx ↦ (he x).trans (hg.2 i hi x hx)⟩
