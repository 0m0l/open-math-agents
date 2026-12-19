import OMAStatements.S_oeis_a348352
import Mathlib

namespace OMA.Aux348352
open Finset Nat Real Filter
open scoped Topology
theorem carry {p a b : ℕ} (hp : p.Prime) (h : p ≤ a%p+b%p) : p ∣ (a+b).choose b := by
  have hf : 0 < ((a+b).choose b).factorization p := by
    rw [Nat.factorization_choose' hp (Nat.lt_succ_of_lt (Nat.lt_succ_self _))]
    apply Finset.card_pos.mpr
    exact ⟨1,by simp [Nat.add_comm, h]⟩
  exact (Nat.Prime.dvd_iff_one_le_factorization hp (Nat.choose_pos (by omega)).ne').mpr hf
theorem prim6 (m : ℕ) : primorial (6*m) ≤ 2^(11*m) := by
  let B := (6*m).choose (3*m)
  let C := (3*m).choose m
  have hp : primorial (6*m) ∣ primorial m * (B*C) := by
    apply Finset.prod_primes_dvd
    · intro p hp; exact Nat.prime_iff.mp (mem_filter.mp hp).2
    intro p hp
    obtain ⟨hl,pp⟩ := mem_filter.mp hp
    have hl' : p ≤ 6*m := by simpa using hl
    by_cases small : p ≤ m
    · exact dvd_mul_of_dvd_left (pp.dvd_primorial_iff.mpr small) _
    apply dvd_mul_of_dvd_right
    by_cases large : 3*m < p
    · apply dvd_mul_of_dvd_left
      exact pp.dvd_choose large (by omega) hl'
    by_cases med : 2*m < p
    · apply dvd_mul_of_dvd_right
      exact pp.dvd_choose (by omega) (by omega) (by omega)
    by_cases mid : 3*m < 2*p
    · apply dvd_mul_of_dvd_left
      change p ∣ (6*m).choose (3*m)
      rw [show 6*m=3*m+3*m by omega]
      apply carry pp
      rw [Nat.mod_eq_sub_mod (by omega : p ≤ 3*m), Nat.mod_eq_of_lt (by omega : 3*m-p < p)]
      omega
    · apply dvd_mul_of_dvd_right
      change p ∣ (3*m).choose m
      rw [show 3*m = 2*m+m by omega]
      apply carry pp
      rw [Nat.mod_eq_of_lt (by omega : m < p),Nat.mod_eq_sub_mod (by omega : p ≤ 2*m),Nat.mod_eq_of_lt (by omega : 2*m-p < p)]
      omega
  have hlt : 0 < primorial m * (B*C) := by
    dsimp [B,C]
    exact Nat.mul_pos (primorial_pos _) (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))
  calc
    _ ≤ _ := Nat.le_of_dvd hlt hp
    _ ≤ 4^m * (2^(6*m)*2^(3*m)) := Nat.mul_le_mul (primorial_le_four_pow _) (Nat.mul_le_mul (Nat.choose_le_two_pow _ _) (Nat.choose_le_two_pow _ _))
    _ = _ := by rw [show (4:ℕ)=2^2 from rfl,←pow_mul,←pow_add,←pow_add]; congr 1; omega
theorem primeBound : ∀ᶠ x : ℝ in atTop, (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤
    ((15/8:ℝ)*Real.log 2) * x / Real.log x := by
  have e : (0:ℝ) < Real.log 2 / 48 := by positivity
  have b := Chebyshev.integral_theta_div_log_sq_isLittleO.bound e
  filter_upwards [b,eventually_ge_atTop (600:ℝ)] with x hx hlarge
  have hp : 0 < Real.log x := Real.log_pos (by linarith)
  have h : Chebyshev.theta x ≤ ((11/6:ℝ)*x+11)*Real.log 2 := by
    let n := ⌊x⌋₊
    let m := (n+5)/6
    have hnm : n ≤ 6*m := by dsimp [m]; omega
    have hmn : 6*m ≤ n+5 := by dsimp [m]; omega
    have h' : primorial n ≤ 2^(11*m) :=
      (Nat.le_of_dvd (primorial_pos _) (primorial_dvd_primorial hnm)).trans (prim6 m)
    rw [Chebyshev.theta_eq_log_primorial]
    calc
      _ ≤ Real.log ((2:ℝ)^(11*m)) := Real.log_le_log (by exact_mod_cast primorial_pos n) (by exact_mod_cast h')
      _ = (11*(m:ℝ))*Real.log 2 := by simp [Real.log_pow]
      _ ≤ _ := by
        gcongr
        have : 6*(m:ℝ) ≤ n+5 := by exact_mod_cast hmn
        have hfloor : (n:ℝ) ≤ x := Nat.floor_le (by linarith)
        linarith
  rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral (by linarith)]
  have hInt := (le_abs_self _).trans hx
  simp only [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ x / Real.log x from div_nonneg (by linarith) hp.le)] at hInt
  apply le_trans (add_le_add (div_le_div_of_nonneg_right h hp.le) hInt)
  rw [mul_div_assoc',←add_div,div_le_div_iff_of_pos_right hp]
  nlinarith [mul_nonneg (show 0 ≤ x-600 by linarith) (Real.log_pos (by norm_num : (1:ℝ)<2)).le]
open OMA.S_oeis_a348352
abbrev W := List Bool
def words (m : ℕ) : Finset W := univ.image (List.ofFn (n:=m))
theorem memWords (v : W) (m : ℕ) : v ∈ words m ↔ v.length=m := by
  simp only [words,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨f,rfl⟩; simp
  · rintro rfl; exact ⟨v.get,by simp⟩
theorem cardWords (m : ℕ) : (words m).card=2^m := by
  rw [words,Finset.card_image_of_injective _ (fun _ _ h => List.ofFn_inj.mp h)]
  simp
def Diff (a b : W) := ∀ u v : W, a++u < b++v
theorem casesW (a b : W) : Diff a b ∨ Diff b a ∨ (∃ t, b=a++t) ∨ (∃ t, a=b++t) := by
  induction a generalizing b with
  | nil => exact Or.inr (Or.inr (Or.inl ⟨b,rfl⟩))
  | cons x a ih =>
    cases b with
    | nil => exact Or.inr (Or.inr (Or.inr ⟨_,rfl⟩))
    | cons y b =>
      by_cases h : x=y
      · subst y
        rcases ih b with h|h|⟨t,rfl⟩|⟨t,rfl⟩
        · exact Or.inl (fun u v => by simpa using h u v)
        · exact Or.inr (Or.inl (fun u v => by simpa using h u v))
        · exact Or.inr (Or.inr (Or.inl ⟨t,rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨t,rfl⟩))
      · rcases lt_or_gt_of_ne h with h|h
        · exact Or.inl (fun _ _ => List.cons_lt_cons_iff.mpr (Or.inl h))
        · exact Or.inr (Or.inl (fun _ _ => List.cons_lt_cons_iff.mpr (Or.inl h)))
theorem rotSplit {a b : W} (h : IsLyndon (a++b)) (ha : a ≠ []) (hb : b ≠ []) : a++b < b++a := by
  simpa [List.rotate_append_length_eq] using h.2 a.length (List.length_pos_iff.mpr ha) (by simp [List.length_pos_iff.mpr hb])
theorem lySuffix {a b : W} (h : IsLyndon (a++b)) (ha : a ≠ []) (hb : b ≠ []) : Diff (a++b) b := by
  rcases casesW (a++b) b with hd|hd|⟨t,ht⟩|⟨t,ht⟩
  · exact hd
  · exact False.elim ((not_lt_of_gt (rotSplit h ha hb)) (by simpa using hd a []))
  · have := congrArg List.length ht; simp at this; have := List.length_pos_iff.mpr ha; omega
  · have htlen := congrArg List.length ht
    simp only [List.length_append] at htlen
    have l : a.length=t.length := by omega
    have ht0 : t≠[] := by simpa [← List.length_pos_iff,← l] using ha
    have h₁ := rotSplit h ha hb
    rw [ht] at h₁
    have h₂ := rotSplit (ht ▸ h) hb ht0
    rw [←ht] at h₂
    have cancel (s : W) : s++t < s++a → t < a := by
      induction s with
      | nil => simp
      | cons d s ih => simpa using ih
    have t_lt_a := cancel b h₁
    rcases casesW t a with hd|hd|⟨k,hk⟩|⟨k,hk⟩
    · exact False.elim ((not_lt_of_gt h₂) (hd b b))
    · exact False.elim ((not_lt_of_gt t_lt_a) (by simpa using hd [] []))
    · have := congrArg List.length hk; simp [l] at this
      simp_all
    · have := congrArg List.length hk; simp [l] at this
      simp_all
theorem zerosBefore (L : ℕ) (t s : W) (hs : s.length ≤ L) (ht : true ∈ s) : Diff (List.replicate L false ++ t) s := by
  induction L generalizing s with
  | zero => simp_all
  | succ L ih =>
    cases s with
    | nil => simp at ht
    | cons x s =>
      cases x with
      | true => intro u v; apply List.cons_lt_cons_iff.mpr; exact Or.inl (by decide)
      | false =>
        have hh := ih s (by simpa using hs) (by simpa using ht)
        intro u v
        simpa [List.replicate_succ] using hh u v
theorem appendLy {w s : W} {L : ℕ} (hw : IsLyndon w) (hz : ∃ t, w = List.replicate L false ++ t)
    (hs : s.length ≤ L) (hend : ∃ t, s=t++[true]) : IsLyndon (w++s) := by
  refine ⟨by simp [hw.1], ?_⟩
  intro k hk hk'
  rw [List.rotate_eq_drop_append_take hk'.le]
  by_cases h : k < w.length
  · have hd : Diff w (w.drop k) := by
      have hw' : IsLyndon (w.take k ++ w.drop k) := by simpa using hw
      simpa using lySuffix hw' (by simp [List.take_eq_nil_iff,hk.ne',hw.1]) (by simp; omega)
    simpa [List.drop_append, Nat.sub_eq_zero_of_le h.le,List.append_assoc] using hd s (s++(w++s).take k)
  · rcases hz with ⟨t,ht⟩
    have hk'' : k-w.length < s.length := by simp only [List.length_append] at hk'; omega
    have hh : true ∈ s.drop (k-w.length) := by
      obtain ⟨u,rfl⟩ := hend
      simp [List.drop_append, Nat.sub_eq_zero_of_le (show k-w.length ≤ u.length by simpa using hk'')]
    have hd := zerosBefore L t (s.drop (k-w.length)) (by simp; omega) hh
    rw [← ht] at hd
    simpa [List.drop_append,List.drop_eq_nil_of_le (Nat.le_of_not_gt h)] using hd s ((w++s).take k)
def periodic (w : W) := ∃ k, 0 < k ∧ 2*k ≤ w.length ∧ w.rotate k = w
def cover (m : ℕ) : Finset W :=
  (range (m/2+1)).biUnion fun k => (words k).image fun s => List.ofFn fun i : Fin m => s[i.val%k]?.getD false
theorem periodicCover {w : W} {m : ℕ} (hm : w.length=m) (h : periodic w) : w ∈ cover m := by
  obtain ⟨k,hk,hkm,hfix⟩ := h
  refine mem_biUnion.mpr ⟨k,mem_range.mpr (by omega),mem_image.mpr ⟨w.take k,(memWords _ _).mpr (by simp; omega),?_⟩⟩
  have hi (i : ℕ) (hi : i < m) : w[i]? = w[i%k]? := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi' : i < k
      · rw [Nat.mod_eq_of_lt hi']
      have ht := congrArg (fun v : W => v[i-k]?) hfix
      rw [List.getElem?_rotate (by omega : i-k < w.length), Nat.sub_add_cancel (by omega : k ≤ i), Nat.mod_eq_of_lt (by omega : i < w.length)] at ht
      exact ht.trans ((ih (i-k) (by omega) (by omega)).trans (by rw [←Nat.mod_eq_sub_mod (by omega : k ≤ i)]))
  apply List.ext_getElem?
  intro i
  by_cases h : i < m
  · simp [h, List.getElem?_ofFn, List.getElem?_take, Nat.mod_lt _ hk, ←hi i h,List.getElem?_eq_getElem (show i<w.length by omega)]
  · simp [List.getElem?_ofFn, h, List.getElem?_eq_none (by omega : w.length ≤ i)]
theorem coverSize (m : ℕ) : (cover m).card ≤ (m+1)*2^(m/2) := by
  calc
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ k ∈ range (m/2+1), 2^(m/2) := by
      apply sum_le_sum
      intro k hk
      exact card_image_le.trans ((cardWords k) ▸ Nat.pow_le_pow_right (by decide) (by simpa using hk))
    _ ≤ _ := by simpa only [sum_const, card_range,nsmul_eq_mul,Nat.cast_id] using Nat.mul_le_mul_right (2^(m/2)) (show m/2+1 ≤ m+1 by omega)
def starts (L : ℕ) (s : W) := ∃ t, s = List.replicate L false ++ t
def hasRun (L : ℕ) (s : W) := ∃ a b : W, s=a++List.replicate L false++b
noncomputable def leaders (L m : ℕ) : Finset W := by
  classical
  exact (words m).filter (fun s => IsLyndon s ∧ starts L s)
def missed (L z : ℕ) : ℕ → Finset W
  | 0 => words z
  | j+1 => (((words L).erase (List.replicate L false)) ×ˢ (missed L z j)).image (fun p => p.1++p.2)
theorem missedSize (L z j : ℕ) : (missed L z j).card ≤ (2^L-1)^j*2^z := by
  induction j with
  | zero => simp [missed,cardWords]
  | succ j ih =>
    have hm : List.replicate L false ∈ words L := (memWords _ _).mpr (by simp)
    calc
      _ ≤ _ := card_image_le
      _ = (2^L-1)*(missed L z j).card := by simp [card_product,card_erase_of_mem hm,cardWords]
      _ ≤ _ := by rw [pow_succ]; simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_left (2^L-1) ih
theorem memMiss (w : W) (L z j : ℕ) (hw : w.length=L*j+z) (hn : ¬hasRun L w) : w ∈ missed L z j := by
  induction j generalizing w with
  | zero => exact (memWords _ _).mpr (by simpa using hw)
  | succ j ih =>
    have hl : L ≤ w.length := by rw [Nat.mul_succ] at hw; omega
    refine mem_image.mpr ⟨(w.take L,w.drop L),mem_product.mpr ⟨mem_erase.mpr ⟨?_,(memWords _ _).mpr (by simp; omega)⟩,ih _ ?_ ?_⟩,List.take_append_drop ..⟩
    · intro eqn
      exact hn ⟨[],w.drop L,by simpa [←eqn] using (List.take_append_drop L w).symm⟩
    · rw [List.length_drop,hw,Nat.mul_succ]; omega
    · rintro ⟨a,b,h⟩
      change w.drop L = a++List.replicate L false++b at h
      exact hn ⟨w.take L++a,b,by
        calc
          _ = w.take L ++ w.drop L := (List.take_append_drop ..).symm
          _ = _ := by rw [h]; simp [List.append_assoc]⟩
theorem startsOfLe {v t : W} {L : ℕ} (hl : L ≤ v.length) (h : v ≤ List.replicate L false++t) : starts L v := by
  induction L generalizing v with
  | zero => exact ⟨v,rfl⟩
  | succ L ih =>
    cases v with
    | nil => simp at hl
    | cons a v =>
      cases a with
      | true => exact False.elim ((not_lt_of_ge h) (List.cons_lt_cons_iff.mpr (Or.inl (by decide))))
      | false =>
        obtain ⟨t',ht'⟩ := ih (v:=v) (by simpa using hl) (by by_contra! hh; exact (not_lt_of_ge h) (by simpa [List.replicate_succ] using hh))
        exact ⟨t',by simp [List.replicate_succ,ht']⟩
theorem smallPeriod {w : W} {k : ℕ} (hk : 0<k) (hkm : k < w.length) (hh : w.rotate k=w) : periodic w := by
  by_cases h : 2*k ≤ w.length
  · exact ⟨k,hk,h,hh⟩
  · refine ⟨w.length-k,by omega,by omega,?_⟩
    calc
      w.rotate (w.length-k) = (w.rotate k).rotate (w.length-k) := by rw [hh]
      _ = _ := by rw [List.rotate_rotate,show k+(w.length-k)=w.length by omega,List.rotate_length]
def orbit (m : ℕ) (w : W) := (range m).image w.rotate
theorem leaderOrbit {L m : ℕ} {w : W} (hm : w.length=m) (hp : 0 < m) (hr : hasRun L w)
    (hper : ¬periodic w) : ∃ v ∈ leaders L m, w ∈ orbit m v := by
  classical
  let o := orbit m w
  have hw : w ∈ o := mem_image.mpr ⟨0,mem_range.mpr hp,List.rotate_zero w⟩
  have hn : o.Nonempty := ⟨w,hw⟩
  let v := o.min' hn
  obtain ⟨k,hk,hkv⟩ := mem_image.mp (o.min'_mem hn)
  have he : w.rotate k=v := hkv
  have hkm := mem_range.mp hk
  have hv : v.length=m := by simp [←he,hm]
  have hback : v.rotate (m-k)=w := by rw [←he,List.rotate_rotate,show k+(m-k)=w.length by omega,List.rotate_length]
  have rotMem (i : ℕ) : w.rotate i ∈ o := mem_image.mpr ⟨i%m,mem_range.mpr (Nat.mod_lt _ hp),by simp [←hm]⟩
  have ly : IsLyndon v := by
    refine ⟨by intro e; simp_all,?_⟩
    intro j hj hjm
    have mem : v.rotate j ∈ o := by rw [←he,List.rotate_rotate]; exact rotMem _
    refine lt_of_le_of_ne (o.min'_le _ mem) ?_
    intro eqn
    have back := congrArg (fun s : W => s.rotate (m-k)) eqn
    have wr : w.rotate j=w := by
      have step : (v.rotate j).rotate (m-k) = (v.rotate (m-k)).rotate j := by simp [Nat.add_comm]
      simpa only [step,hback] using back.symm
    exact hper (smallPeriod hj (by omega) wr)
  obtain ⟨a,b,hr⟩ := hr
  have le := o.min'_le _ (rotMem a.length)
  change v ≤ _ at le
  rw [hr,List.append_assoc,List.rotate_append_length_eq] at le
  have hz : starts L v := startsOfLe (by have := congrArg List.length hr; simp at this; omega) (by simpa [List.append_assoc] using le)
  refine ⟨v,mem_filter.mpr ⟨(memWords ..).mpr hv,ly,hz⟩,?_⟩
  exact mem_image.mpr ⟨(m-k)%m,mem_range.mpr (Nat.mod_lt _ hp),by simpa [←hv] using hback⟩
theorem totalWords (L j m : ℕ) (hm : L*j ≤ m) (hp : 0 < m) :
    2^m ≤ (leaders L m).card*m + (m+1)*2^(m/2) + (2^L-1)^j*2^(m-L*j) := by
  classical
  let a := (leaders L m).biUnion (orbit m)
  have h : words m ⊆ (a ∪ cover m) ∪ missed L (m-L*j) j := by
    intro w hw
    have len := (memWords ..).mp hw
    by_cases hr : hasRun L w
    · by_cases hper : periodic w
      · exact mem_union_left _ (mem_union_right _ (periodicCover len hper))
      · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr (leaderOrbit len hp hr hper)))
    · exact mem_union_right _ (memMiss w L _ j (by omega) hr)
  have h₁ : a.card ≤ (leaders L m).card*m := by
    calc
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _i ∈ leaders L m, m := sum_le_sum (fun _ _ => card_image_le.trans_eq (card_range m))
      _ = _ := by simp
  rw [←cardWords m]
  exact (card_le_card h).trans ((card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add h₁ (coverSize m))) (missedSize ..)))
theorem many (L : ℕ) : ∃ M : ℕ, ∀ m ≥ M, 99*2^m ≤ 100*((leaders L m).card*m) := by
  let b : ℕ := 2^L
  have hb : 0<b := by dsimp [b]; positivity
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (show 0 < (1:ℝ)/200 by norm_num)
    (show ((b-1:ℕ):ℝ) / b < 1 by rw [div_lt_one (by positivity)]; exact_mod_cast (show b-1<b by omega))
  have hj' : 200*(b-1)^j ≤ b^j := by
    rw [div_pow,div_lt_div_iff₀ (by positivity) (by norm_num)] at hj
    exact_mod_cast (show (200:ℝ)*((b-1:ℕ):ℝ)^j ≤ (b:ℝ)^j by linarith)
  refine ⟨max (L*j) 40,?_⟩
  intro m hm
  have hLj : L*j ≤ m := by omega
  have hbnd : 200*((2^L-1)^j*2^(m-L*j)) ≤ 2^m := by
    rw [←Nat.mul_assoc]
    calc
      _ ≤ b^j*2^(m-L*j) := Nat.mul_le_mul_right _ hj'
      _ = _ := by dsimp [b]; rw [←pow_mul,←pow_add, Nat.add_sub_cancel' hLj]
  have hpow : ∀ q : ℕ, 20 ≤ q → 400*(q+1) ≤ 2^q := by
    intro q hq
    induction q,hq using Nat.le_induction with
    | base => decide
    | succ q hq ih => rw [pow_succ]; omega
  have hsmall : 200*((m+1)*2^(m/2)) ≤ 2^m := by
    rw [←Nat.mul_assoc]
    calc
      _ ≤ 2^(m/2)*2^(m/2) := Nat.mul_le_mul_right _ (by have := hpow (m/2) (by omega); omega)
      _ ≤ _ := by rw [←pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have htot := totalWords L j m hLj (by omega)
  omega

def enc (w : W) (q : ℕ) : ℕ := w.foldr Nat.bit q
theorem encForm (w : W) (q : ℕ) : enc w q = enc w 0 + 2^w.length*q := by
  induction w with
  | nil => simp [enc]
  | cons b w ih =>
    change Nat.bit b (enc w q) = Nat.bit b (enc w 0)+2^(w.length+1)*q
    rw [ih,pow_succ]; cases b <;> simp [Nat.bit] <;> ring
theorem encLt (w : W) : enc w 0 < 2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih => change Nat.bit b (enc w 0) < 2^(w.length+1); rw [pow_succ]; cases b <;> simp [Nat.bit] <;> omega
theorem bitsEnc (w : W) (q : ℕ) (hq : 0<q) : (enc w q).bits = w++q.bits := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change (Nat.bit b (enc w q)).bits = _
    rw [Nat.bits_append_bit,ih]
    · rfl
    · have : 0 < enc w q := by rw [encForm]; positivity
      omega
theorem lastLy {w : W} (h : IsLyndon w) (h2 : 2 ≤ w.length) : ∃ t, w=t++[true] := by
  induction w using List.reverseRecOn with
  | nil => simp at h2
  | append_singleton w b ih =>
    cases b with
    | true => exact ⟨w,rfl⟩
    | false =>
      have ht := lySuffix h (by intro e; simp [e] at h2) (by decide)
      have h' : w++[false] < [false] := by simpa using ht [] []
      cases w with
      | nil => simp at h2
      | cons a w =>
        cases a <;> simp [List.cons_lt_cons_iff] at h'
        exact False.elim ((by decide : ¬true < false) h')
theorem bitsEnd (q : ℕ) (hq : 0<q) : ∃ t, q.bits=t++[true] := by
  induction q using Nat.binaryRec with
  | zero => omega
  | bit b q ih =>
    by_cases h : q=0
    · subst q; cases b <;> simp_all [Nat.bit]
    · obtain ⟨t,ht⟩ := ih (by omega)
      exact ⟨b::t,by rw [Nat.bits_append_bit q b (by tauto),ht]; rfl⟩
theorem encAppend (a b : W) (q : ℕ) : enc (a++b) q = enc a (enc b q) := by simp [enc,List.foldr_append]
theorem encBits {w : W} (h : ∃ t, w=t++[true]) : (enc w 0).bits=w := by
  obtain ⟨t,rfl⟩ := h
  rw [encAppend]
  exact bitsEnc t 1 (by decide)
noncomputable def vals (m q j : ℕ) : Finset ℕ :=
  (leaders 16 (m-j)).image (fun w => enc w 0 + 2^m*q)
theorem valsFacts {m q j n : ℕ} (hm : 10 ≤ m) (hj : j<7) (hq : 0 < q) (hq' : q<256)
    (h : n ∈ vals m q j) : n / 2^m=q ∧ (n%2^m).bits.length=m-j ∧ IsA328596 n := by
  classical
  obtain ⟨w,hw,rfl⟩ := mem_image.mp h
  have ⟨hw',hly,hst⟩ := mem_filter.mp hw
  have len := (memWords ..).mp hw'
  have ee := encBits (lastLy hly (by omega))
  have lw : enc w 0 < 2^m := (encLt w).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨by simp [Nat.add_mul_div_left, Nat.div_eq_of_lt lw, pow_pos],by simp [Nat.mod_eq_of_lt lw,ee,len],?_⟩
  let t := List.replicate j false ++ q.bits
  have ht : ∃ s, t=s++[true] := by obtain ⟨s,hs⟩ := bitsEnd q hq; exact ⟨List.replicate j false++s,by simp [t,hs]⟩
  have hl : t.length ≤ 16 := by
    have := Nat.size_le.mpr (show q < 2^8 by omega)
    simp only [t,List.length_append,List.length_replicate,Nat.size_eq_bits_len]; omega
  have hz : ∀ j : ℕ, enc (List.replicate j false) q = 2^j*q := by
    intro k; induction k with
    | zero => simp [enc]
    | succ k ih => change 2*enc (List.replicate k false) q = 2^(k+1)*q; rw [ih,pow_succ]; ring
  have eqn : enc (w++List.replicate j false) q=enc w 0+2^m*q := by
    rw [encAppend]
    rw [encForm,hz,len,←Nat.mul_assoc,←pow_add, Nat.sub_add_cancel (by omega)]
  change IsLyndon (enc w 0+2^m*q).bits
  rw [←eqn,bitsEnc _ _ hq,List.append_assoc]
  exact appendLy hly hst hl ht
theorem valsSize {m j : ℕ} (q : ℕ) (hm : 10 ≤ m) (hj : j<7) : (vals m q j).card=(leaders 16 (m-j)).card := by
  classical
  apply Finset.card_image_of_injOn
  intro a ha b hb e
  have ha' := mem_filter.mp ha
  have hb' := mem_filter.mp hb
  have al := (memWords ..).mp ha'.1
  have bl := (memWords ..).mp hb'.1
  have aeq := encBits (lastLy ha'.2.1 (by omega))
  have beq := encBits (lastLy hb'.2.1 (by omega))
  change enc a 0+_ = enc b 0+_ at e
  exact aeq.symm.trans ((congrArg Nat.bits (Nat.add_right_cancel e)).trans beq)
theorem batch {m : ℕ} (hm : 10 ≤ m) (h : ∀ j < 7, 99*2^(m-j) ≤ 100*((leaders 16 (m-j)).card*(m-j))) :
    195*2^m ≤ 100*m*∑ j ∈ range 7, (leaders 16 (m-j)).card := by
  have core (j : ℕ) (hj : j<7) : 99*2^m ≤ (2^j)*(100*m*(leaders 16 (m-j)).card) := by
    have h' := Nat.mul_le_mul_right (2^j) (h j hj)
    rw [Nat.mul_assoc (99:ℕ),←pow_add, Nat.sub_add_cancel (show j ≤ m by omega)] at h'
    calc
      _ ≤ _ := h'
      _ ≤ 100*((leaders 16 (m-j)).card*m)*2^j := by gcongr; omega
      _ = _ := by ring
  simp only [Finset.mul_sum]
  have h0 := core 0 (by decide)
  have h1 := core 1 (by decide)
  have h2 := core 2 (by decide)
  have h3 := core 3 (by decide)
  have h4 := core 4 (by decide)
  have h5 := core 5 (by decide)
  have h6 := core 6 (by decide)
  norm_num [Finset.sum_range_succ] at h0 h1 h2 h3 h4 h5 h6 ⊢
  omega
theorem blockCount {p m Q : ℕ} (hm : 10 ≤ m) (hQ : Q=p/2^m) (hu : Q≤256) :
    (Q-1)*(∑ j ∈ range 7, (leaders 16 (m-j)).card) ≤
      @Nat.count IsA328596 (Classical.decPred _) p := by
  classical
  let blocks := fun q : ℕ => (range 7).biUnion (vals m q)
  let qs := Ico 1 Q
  have hb (q : ℕ) (hq : q ∈ qs) : (blocks q).card = ∑ j ∈ range 7,(leaders 16 (m-j)).card := by
    obtain ⟨hql,hqu⟩ := mem_Ico.mp hq
    rw [show blocks q=(range 7).biUnion (vals m q) from rfl,card_biUnion]
    · apply sum_congr rfl; intro j hj; exact valsSize q hm (mem_range.mp hj)
    · intro i hi j hj hn
      apply Finset.disjoint_left.mpr
      intro n hni hnj
      have hi' := mem_range.mp hi
      have hj' := mem_range.mp hj
      have h1 := (valsFacts hm (mem_range.mp hi) (by omega : 0<q) (by omega) hni).2.1
      have h2 := (valsFacts hm (mem_range.mp hj) (by omega : 0<q) (by omega) hnj).2.1
      omega
  have sub : qs.biUnion blocks ⊆ (range p).filter IsA328596 := by
    intro n hn
    obtain ⟨q,hq,j,hj,hn⟩ := (show ∃ q ∈ qs, ∃ j ∈ range 7, n ∈ vals m q j from by simpa [blocks] using hn)
    obtain ⟨hql,hqu⟩ := mem_Ico.mp hq
    have hf := valsFacts hm (mem_range.mp hj) (by omega : 0<q) (by omega) hn
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ?_,hf.2.2⟩
    by_contra! he
    have hdiv := Nat.div_le_div_right (c:=2^m) he
    omega
  have dis : (qs : Set ℕ).PairwiseDisjoint blocks := by
    intro q hq r hr hne
    apply Finset.disjoint_left.mpr
    intro n hqn hrn
    obtain ⟨i,hi,hni⟩ := mem_biUnion.mp hqn
    obtain ⟨j,hj,hnj⟩ := mem_biUnion.mp hrn
    have hq' := mem_Ico.mp (show q∈qs from hq)
    have hr' := mem_Ico.mp (show r∈qs from hr)
    exact hne ((valsFacts hm (mem_range.mp hi) (by omega) (by omega) hni).1.symm.trans
      (valsFacts hm (mem_range.mp hj) (by omega) (by omega) hnj).1)
  have hh := card_le_card sub
  rw [card_biUnion dis, sum_congr rfl hb] at hh
  simpa [qs,Nat.count_eq_card_filter_range] using hh
theorem exceeds : ∀ᶠ p : ℕ in atTop, p.primeCounting < @Nat.count IsA328596 (Classical.decPred _) p := by
  classical
  obtain ⟨M,hM⟩ := many 16
  have hp := tendsto_natCast_atTop_atTop.eventually primeBound
  filter_upwards [hp,eventually_ge_atTop (2^(M+17))] with p hprime hlarge
  rw [Nat.floor_natCast] at hprime
  let m := Nat.log 2 p - 7
  have hl : M+17 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide) hlarge
  have hm : 10 ≤ m := by dsimp [m]; omega
  have hm' : m+7 = Nat.log 2 p := by dsimp [m]; omega
  have pp : 0 < p := lt_of_lt_of_le (by positivity) hlarge
  have lo : 2^m*128 ≤ p := by simpa [←hm',pow_add] using Nat.pow_log_le_self 2 pp.ne'
  have hi : p < 2^m*256 := by simpa [←hm',pow_add,pow_succ,mul_assoc] using Nat.lt_pow_succ_log_self (by decide : 1<2) p
  let Q := p/2^m
  have bpos : 0 < 2^m := by positivity
  have qlo : 128 ≤ Q := (Nat.le_div_iff_mul_le bpos).mpr (by simpa [Nat.mul_comm] using lo)
  have qhi : Q < 256 := (Nat.div_lt_iff_lt_mul bpos).mpr (by simpa [Nat.mul_comm] using hi)
  have upperP : p < (Q+1)*2^m := by simpa [Q,Nat.mul_comm] using Nat.lt_mul_div_succ p bpos
  have bb := batch hm (fun j hj => hM (m-j) (by dsimp [m]; omega))
  have bc := blockCount hm (Q:=Q) rfl qhi.le
  have bd : 195*2^m*(Q-1) ≤ 100*m*(@Nat.count IsA328596 (Classical.decPred _) p) := by
    calc
      _ ≤ _ := Nat.mul_le_mul_right (Q-1) bb
      _ = 100*m*((Q-1)*∑ j ∈ range 7, (leaders 16 (m-j)).card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ bc
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lpow : (m:ℝ)*Real.log 2 ≤ Real.log p := by
    rw [←Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show 2^m ≤ p by omega)
  have lpp : 0 < Real.log (p:ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < p by omega)
  have upper : (m:ℝ)*p.primeCounting ≤ (15/8:ℝ)*p := by
    have hh := (le_div_iff₀ lpp).mp hprime
    have uu := mul_le_mul_of_nonneg_left lpow (show (0:ℝ) ≤ p.primeCounting by positivity)
    apply le_of_mul_le_mul_right (a:=Real.log 2) _ l2
    simpa [mul_comm,mul_left_comm,mul_assoc] using uu.trans hh
  by_contra! contra
  have con : 195*2^m*(Q-1) ≤ 100*m*p.primeCounting := bd.trans (Nat.mul_le_mul_left _ contra)
  have hn : 8*(m*p.primeCounting) ≤ 15*p := by exact_mod_cast (show (8:ℝ)*((m:ℝ)*p.primeCounting) ≤ 15*p by linarith)
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le qlo
  rw [hv,show 128+v-1=127+v by omega] at con
  rw [hv] at upperP
  nlinarith [Nat.zero_le (v * 2^m)]
end OMA.Aux348352

open OMA.S_oeis_a348352 OMA.Aux348352 Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a348352.main) := by
  classical
  intro h
  obtain ⟨p,hp,hpr,hbig⟩ := ((Nat.frequently_atTop_iff_infinite.mpr h).and_eventually (exceeds.and (eventually_ge_atTop 3))).exists
  rcases hp with ⟨k,hk,hk'⟩
  have hcnt := Nat.count_nth (Nat.lt_card_toFinset_of_nth_ne_zero (p:=IsA328596) (show Nat.nth IsA328596 k ≠ 0 by omega))
  have hpn := Nat.count_nth (Nat.lt_card_toFinset_of_nth_ne_zero (p:=Nat.Prime) (show Nat.nth Nat.Prime k ≠ 0 by omega))
  rw [hk'] at hcnt
  rw [hk] at hpn
  have hmem := Nat.nth_mem_of_ne_zero (show Nat.nth Nat.Prime k ≠ 0 by omega)
  rw [hk] at hmem
  have ht : p.primeCounting=k+1 := by simp [Nat.primeCounting,Nat.primeCounting',Nat.count_succ,hmem,hpn]
  have : @Nat.count IsA328596 (Classical.decPred _) p ≤ k+1 := by
    nth_rw 1 [show p=p-1+1 by omega]
    rw [Nat.count_succ]; split <;> omega
  omega
