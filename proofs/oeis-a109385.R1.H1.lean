import OMAReductions.R_oeis_a109385_R1

/-!
# Growth of the symmetric prime-implicant maximum

A symmetric truth set is specified by the weights it accepts. A maximal face
selects a maximal run [a,b] of accepted weights and has a fixed true
coordinates, b-a free coordinates, and n-b fixed false coordinates.

Duplicate one weight level, or add a false level at either end. Across these
n+3 new words the images of each old run contribute 3(n+1) times its original
number of faces. For n ≥ 3 the average gives the doubling bound. Direct
finite evaluation covers one and two variables.

The symmetric-function counting interpretation is given in OEIS A109385 and
Knuth, The Art of Computer Programming, Volume 4A, §7.1.1, Exercise 116.
-/


open Finset OMA.S_oeis_a109385
namespace SymmetricBelts

abbrev rankSet (f : TruthSet n) := f.image card
def truth (n : ℕ) (w : Finset ℕ) : TruthSet n := (assignments n).filter fun s => s.card∈w

@[simp] theorem mem_assign (s : Assignment n) : s∈assignments n := by simp [assignments]
@[simp] theorem mem_truth {s : Assignment n} : s∈truth n w ↔ s.card∈w := by simp [truth]

theorem sym_truth (n : ℕ) (w : Finset ℕ) : symmetric (truth n w)=true := by
  rw [symmetric,decide_eq_true_eq]
  intro x _ y _ h
  simp [h]

theorem word_rep {f : TruthSet n} (hf : symmetric f=true) : truth n (rankSet f)=f := by
  rw [symmetric,decide_eq_true_eq] at hf
  ext x
  rw [mem_truth]
  exact ⟨fun h => by obtain ⟨y,hy,he⟩ := mem_image.mp h; exact (hf y (mem_assign _) x (mem_assign _) he).mp hy,
    fun h => mem_image.mpr ⟨x,h,rfl⟩⟩

def run (w : Finset ℕ) (a b : ℕ) : Prop :=
  a≤b ∧ (∀ k, a≤k → k≤b → k∈w) ∧ (0<a → a-1∉w) ∧ b+1∉w

noncomputable instance (w : Finset ℕ) (a b : ℕ) : Decidable (run w a b) := Classical.propDecidable _

theorem bounded_word {f : TruthSet n} {k} (h : k∈rankSet f) : k≤n := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  simpa using card_le_univ x

private theorem intermediate {lo hi : Assignment n} (h : lo⊆hi) {k : ℕ}
    (hk : lo.card≤k) (hK : k≤hi.card) : ∃ s, lo⊆s ∧ s⊆hi ∧ s.card=k := by
  have cc := card_sdiff_of_subset h
  obtain ⟨u,hs,hu⟩ := exists_subset_card_eq (by omega : k-lo.card≤(hi\lo).card)
  have hd : Disjoint lo u := disjoint_left.mpr (fun x hx hxu => (mem_sdiff.mp (hs hxu)).2 hx)
  exact ⟨lo∪u,subset_union_left,union_subset h (hs.trans sdiff_subset),
    by rw [card_union_of_disjoint hd,hu]; omega⟩

private theorem imp_iff {lo hi : Assignment n} (h : lo⊆hi) :
    implicant (truth n w) lo hi=true ↔ ∀ k, lo.card≤k → k≤hi.card → k∈w := by
  simp only [implicant,decide_eq_true_eq,mem_powerset,mem_truth]
  constructor
  · intro a k hk hK
    obtain ⟨s,ls,sh,rfl⟩ := intermediate h hk hK
    exact a.2 s sh ls
  · exact fun a => ⟨h, fun s sh ls => a _ (card_le_card ls) (card_le_card sh)⟩

theorem maximal_iff {lo hi : Assignment n} {w : Finset ℕ} (hw : ∀ k∈w,k≤n) (h : lo⊆hi) :
    (implicant (truth n w) lo hi=true ∧
      (∀ i∈lo, implicant (truth n w) (lo.erase i) hi=false) ∧
      (∀ i∈univ \ hi, implicant (truth n w) lo (insert i hi)=false)) ↔
    run w lo.card hi.card := by
  have lt := card_le_card h
  rw [imp_iff h]
  constructor
  · rintro ⟨mid,lower,upper⟩
    refine ⟨lt,mid,?_,?_⟩
    · intro hp hm
      obtain ⟨i,hi'⟩ := card_pos.mp hp
      have z := lower i hi'
      have one : implicant (truth n w) (lo.erase i) hi=true := by
        apply (imp_iff ((erase_subset i lo).trans h)).mpr
        rw [card_erase_of_mem hi']
        intro k hk hK
        by_cases e : k=lo.card-1
        · simpa [e] using hm
        · exact mid _ (by omega) hK
      simp_all
    · intro hm
      have hc := hw _ hm
      have lt' : hi.card < (univ : Assignment n).card := by simpa using hc
      obtain ⟨i,_,out⟩ := exists_mem_notMem_of_card_lt_card lt'
      have z := upper i (by simp [out])
      have one : implicant (truth n w) lo (insert i hi)=true := by
        apply (imp_iff (h.trans (subset_insert ..))).mpr
        rw [card_insert_of_notMem out]
        intro k hk hK
        by_cases e : k=hi.card+1
        · simpa [e] using hm
        · exact mid _ hk (by omega)
      simp_all
  · rintro ⟨_,mid,lower,upper⟩
    refine ⟨mid,?_,?_⟩
    · intro i hi'
      apply Bool.eq_false_iff.mpr
      intro use
      have cl := card_pos.mpr (show lo.Nonempty from ⟨i,hi'⟩)
      have all := (imp_iff ((erase_subset i lo).trans h)).mp use
      rw [card_erase_of_mem hi'] at all
      exact lower cl (all _ le_rfl (by omega))
    · intro i hi'
      have out := (mem_sdiff.mp hi').2
      apply Bool.eq_false_iff.mpr
      intro use
      have all := (imp_iff (h.trans (subset_insert i hi))).mp use
      rw [card_insert_of_notMem out] at all
      exact upper (all _ (by omega) le_rfl)

end SymmetricBelts

open Finset OMA.S_oeis_a109385
namespace SymmetricBelts

noncomputable def belts (n : ℕ) (w : Finset ℕ) :=
  (((range (n+1)) ×ˢ (range (n+1))).filter (fun p : ℕ × ℕ => run w p.1 p.2))
def weight (n : ℕ) (p : ℕ × ℕ) := n.choose p.2 * p.2.choose p.1

theorem mem_belts {n a b : ℕ} {w : Finset ℕ} :
    (a,b)∈belts n w ↔ a≤n ∧ b≤n ∧ run w a b := by
  simp only [belts,mem_filter,mem_product,mem_range,Nat.lt_succ_iff]; tauto

private theorem card_lower (hi : Assignment n) {w : Finset ℕ} (hw : ∀ k∈w,k≤n) :
    (hi.powerset.filter (fun lo =>
      implicant (truth n w) lo hi=true ∧
      (∀ i∈lo, implicant (truth n w) (lo.erase i) hi=false) ∧
      (∀ i∈univ \ hi, implicant (truth n w) lo (insert i hi)=false))).card =
    ∑ a∈range (n+1), if run w a hi.card then hi.card.choose a else 0 := by
  classical
  have eq : (hi.powerset.filter (fun lo =>
      implicant (truth n w) lo hi=true ∧
      (∀ i∈lo, implicant (truth n w) (lo.erase i) hi=false) ∧
      (∀ i∈univ \ hi, implicant (truth n w) lo (insert i hi)=false))) =
      hi.powerset.filter (fun lo => run w lo.card hi.card) := by
    ext lo
    simp only [mem_filter,mem_powerset]
    exact and_congr_right (fun h => maximal_iff hw h)
  rw [eq,card_filter,sum_powerset]
  have part (a) : (∑ T∈hi.powersetCard a, if run w T.card hi.card then 1 else 0 : ℕ) =
      if run w a hi.card then hi.card.choose a else 0 := by
    rw [sum_powersetCard a hi (fun k => if run w k hi.card then (1:ℕ) else 0)]
    split <;> simp
  simp_rw [part]
  apply sum_subset
  · exact range_mono (Nat.succ_le_succ (by simpa using card_le_univ hi))
  · intro a ha hb
    simp only [mem_range] at hb
    simp [Nat.choose_eq_zero_of_lt (by omega : hi.card<a)]

theorem count_belts (n : ℕ) (w : Finset ℕ) (hw : ∀k∈w,k≤n) :
    primeCount (truth n w) = ∑ p∈belts n w,weight n p := by
  classical
  rw [primeCount]
  simp_rw [card_lower _ hw]
  rw [assignments,sum_powerset]
  have part (b) : (∑ T∈(univ : Assignment n).powersetCard b,
      ∑ a∈range (n+1), if run w a T.card then T.card.choose a else 0) =
      ∑ a∈range (n+1), if run w a b then n.choose b*b.choose a else 0 := by
    rw [sum_powersetCard b (univ : Assignment n)
      (fun k => ∑ a∈range (n+1), if run w a k then k.choose a else 0)]
    simp only [card_univ,Fintype.card_fin,nsmul_eq_mul,mul_sum]
    apply sum_congr rfl
    intro a _
    split <;> simp_all
  simp_rw [part]
  rw [belts,sum_filter,sum_product,card_univ]
  simp only [Fintype.card_fin,weight]
  exact sum_comm

end SymmetricBelts

open Finset
namespace SymmetricBelts

/-- Cut 0 prepends a false level and cut n+2 appends one; an intermediate cut duplicates
the preceding weight level. -/
def extendWord (w : Finset ℕ) (k : ℕ) : Finset ℕ :=
  (w.filter (· < k)) ∪ ((w.filter (fun t => k≤t+1)).image (·+1))

theorem mem_extend : t ∈ extendWord w k ↔ (t<k ∧ t∈w) ∨ (k≤t ∧ 0<t ∧ t-1∈w) := by
  simp only [extendWord,mem_union,mem_filter,mem_image]
  constructor
  · rintro (⟨ht,h⟩|⟨i,⟨hi,hle⟩,rfl⟩)
    · exact Or.inl ⟨h,ht⟩
    · exact Or.inr ⟨hle,by omega,by simpa using hi⟩
  · rintro (⟨h,ht⟩|⟨hle,hp,hmem⟩)
    · exact Or.inl ⟨ht,h⟩
    · exact Or.inr ⟨t-1,⟨hmem,by omega⟩,by omega⟩

theorem bounded_extend (h : ∀ t∈w,t≤n) : ∀ t∈extendWord w k,t≤n+1 := by
  intro t ht
  rcases mem_extend.mp ht with ⟨_,ht⟩|⟨_,_,ht⟩
  · exact (h _ ht).trans (by omega)
  · have := h _ ht; omega

def shiftBelt (k : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (if k≤p.1 then p.1+1 else p.1, if k≤p.2+1 then p.2+1 else p.2)

private theorem shift_run {a b : ℕ} (h : run w a b) (k : ℕ) :
    run (extendWord w k) (shiftBelt k (a,b)).1 (shiftBelt k (a,b)).2 := by
  obtain ⟨hab,inside,left,right⟩ := h
  simp only [shiftBelt,run,mem_extend]
  by_cases h1 : k≤a
  · simp only [if_pos h1,if_pos (show k≤b+1 by omega)]
    refine ⟨by omega,fun t hat htb => Or.inr ⟨by omega,by omega,inside _ (by omega) (by omega)⟩,?_,?_⟩
    · intro _ ht
      rcases ht with ⟨hk,_⟩|⟨_,hp,hm⟩
      · omega
      · exact left (by omega) (by simpa using hm)
    · rintro (⟨hk,_⟩|⟨_,_,hm⟩)
      · omega
      · exact right (by simpa using hm)
  · by_cases h2 : k≤b+1
    · simp only [if_neg h1,if_pos h2]
      refine ⟨by omega,?_,?_,?_⟩
      · intro t hat htb
        by_cases hv : t<k
        · exact Or.inl ⟨hv,inside _ hat (by omega)⟩
        · exact Or.inr ⟨by omega,by omega,inside _ (by omega) (by omega)⟩
      · rintro hp (⟨_,hm⟩|⟨hk,_⟩)
        · exact left hp hm
        · omega
      · rintro (⟨hk,_⟩|⟨_,_,hm⟩)
        · omega
        · exact right (by simpa using hm)
    · simp only [if_neg h1,if_neg h2]
      refine ⟨hab,fun t hat htb => Or.inl ⟨by omega,inside _ hat htb⟩,?_,?_⟩
      · rintro hp (⟨_,hm⟩|⟨hk,_⟩)
        · exact left hp hm
        · omega
      · rintro (⟨_,hm⟩|⟨hk,_⟩)
        · exact right hm
        · omega

theorem shift_mem (k : ℕ) : ∀ p∈belts n w, shiftBelt k p∈belts (n+1) (extendWord w k) := by
  rintro ⟨a,b⟩ hp
  obtain ⟨ha,hb,hr⟩ := mem_belts.mp hp
  apply mem_belts.mpr
  exact ⟨by dsimp only;split <;> omega, by dsimp only;split <;> omega,
    shift_run hr k⟩

theorem shift_inj (k : ℕ) : Function.Injective (shiftBelt k) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ eq
  have f := congrArg Prod.fst eq
  have s := congrArg Prod.snd eq
  simp only [shiftBelt] at f s
  apply Prod.ext <;> split_ifs at f s <;> omega

end SymmetricBelts

open Finset OMA.S_oeis_a109385
namespace SymmetricBelts

private theorem grow_left (n a b : ℕ) :
    (a+1) * weight (n+1) (a+1,b+1) = (n+1)*weight n (a,b) := by
  unfold weight
  calc
    _ = (n+1).choose (b+1) * ((b+1).choose (a+1)*(a+1)) := by ring
    _ = (n+1).choose (b+1) * ((b+1)*b.choose a) := by rw [Nat.add_one_mul_choose_eq b a]
    _ = ((n+1).choose (b+1)*(b+1))*b.choose a := by ring
    _ = _ := by rw [←Nat.add_one_mul_choose_eq];ring

private theorem grow_mid (n a b : ℕ) :
    (b+1-a) * weight (n+1) (a,b+1) = (n+1)*weight n (a,b) := by
  unfold weight
  calc
    _ = (n+1).choose (b+1) * ((b+1).choose a*(b+1-a)) := by ring
    _ = (n+1).choose (b+1) * (b.choose a*(b+1)) := by rw [Nat.choose_mul_succ_eq b a]
    _ = ((n+1).choose (b+1)*(b+1))*b.choose a := by ring
    _ = _ := by rw [←Nat.add_one_mul_choose_eq];ring

private theorem grow_right (n a b : ℕ) :
    (n+1-b) * weight (n+1) (a,b) = (n+1)*weight n (a,b) := by
  unfold weight
  calc
    _ = ((n+1).choose b * (n+1-b))*b.choose a := by ring
    _ = _ := by rw [←Nat.choose_mul_succ_eq n b];ring

theorem belt_average (hab : a≤b) (hbn : b≤n) :
    (∑ k∈range (n+3), weight (n+1) (shiftBelt k (a,b))) =
    3*(n+1)*weight n (a,b) := by
  let v := fun k => weight (n+1) (shiftBelt k (a,b))
  change (∑ k∈range (n+3),v k) = _
  have part1 : (∑ k∈range (a+1),v k) = (a+1)*weight (n+1) (a+1,b+1) := by
    have eq := sum_const_nat (s:=range (a+1)) (m:=weight (n+1) (a+1,b+1))
      (f:=v) (fun k h => by
        have hka : k≤a := by simpa using h
        simp [v,shiftBelt,hka,show k≤b+1 by omega])
    simpa using eq
  have part2 : (∑ k∈Ico (a+1) (b+2),v k) = (b+1-a)*weight (n+1) (a,b+1) := by
    have eq := sum_const_nat (s:=Ico (a+1) (b+2)) (m:=weight (n+1) (a,b+1))
      (f:=v) (fun k hk => by
        obtain ⟨lo,hi⟩ := mem_Ico.mp hk
        simp [v,shiftBelt,show ¬ k≤a by omega,show k≤b+1 by omega])
    simpa [Nat.card_Ico,show b+2-(a+1)=b+1-a by omega] using eq
  have part3 : (∑ k∈Ico (b+2) (n+3),v k) = (n+1-b)*weight (n+1) (a,b) := by
    have eq := sum_const_nat (s:=Ico (b+2) (n+3)) (m:=weight (n+1) (a,b))
      (f:=v) (fun k hk => by
        obtain ⟨lo,hi⟩ := mem_Ico.mp hk
        simp [v,shiftBelt,show ¬ k≤a by omega,show ¬k≤b+1 by omega])
    simpa [Nat.card_Ico,show n+3-(b+2)=n+1-b by omega] using eq
  rw [←sum_range_add_sum_Ico v (show b+2≤n+3 by omega),
    ←sum_range_add_sum_Ico v (show a+1≤b+2 by omega),part1,part2,part3,
    grow_left,grow_mid,grow_right]
  ring

theorem total_growth (n : ℕ) (w : Finset ℕ) (hw : ∀k∈w,k≤n) :
    3*(n+1)*primeCount (truth n w) ≤
    ∑ k∈range (n+3),primeCount (truth (n+1) (extendWord w k)) := by
  classical
  rw [count_belts _ _ hw,mul_sum]
  calc
    _ = ∑ p∈belts n w, ∑ k∈range (n+3),weight (n+1) (shiftBelt k p) := by
      apply sum_congr rfl
      rintro ⟨a,b⟩ hp
      obtain ⟨_,hbn,hab,_,_,_⟩ := mem_belts.mp hp
      exact (belt_average hab hbn).symm
    _ = ∑ k∈range (n+3),∑ p∈belts n w,weight (n+1) (shiftBelt k p) := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro k _
      rw [count_belts _ _ (bounded_extend hw)]
      have hs : (belts n w).image (shiftBelt k) ⊆ belts (n+1) (extendWord w k) := by
        rintro _ h;obtain ⟨p,hp,rfl⟩:=mem_image.mp h;exact shift_mem k p hp
      have v := sum_le_sum_of_subset (f:=weight (n+1)) hs
      rwa [sum_image (shift_inj k).injOn] at v

end SymmetricBelts

open Finset OMA.S_oeis_a109385
namespace SymmetricBelts

def best (n : ℕ) := ((functionsOn n).filter (fun f => symmetric f=true)).sup primeCount

private theorem small_one : 2*best 1≤best 2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 3000000 in
private theorem small_two : 2*best 2≤best 3 := by decide +kernel

theorem small {n : ℕ} (hn : 1≤n) (h : n<3) : 2*best n≤best (n+1) := by
  interval_cases n
  · exact small_one
  · exact small_two

end SymmetricBelts

open Finset OMA.S_oeis_a109385
namespace SymmetricBelts
private theorem truth_in (n : ℕ) (w : Finset ℕ) :
    truth n w∈(functionsOn n).filter (fun f => symmetric f=true) := by
  apply mem_filter.mpr
  exact ⟨mem_powerset.mpr (filter_subset _ _),sym_truth ..⟩

theorem max_growth (n : ℕ) : 3*(n+1)*best n ≤ (n+3)*best (n+1) := by
  classical
  let m := (functionsOn n).filter (fun f => symmetric f=true)
  obtain ⟨f,hf,eq⟩ := exists_mem_eq_sup m ⟨_,truth_in n ∅⟩ primeCount
  have val : best n=primeCount f := eq
  let w := rankSet f
  have rep := word_rep (mem_filter.mp hf).2
  have av := total_growth n w (fun _ hk => bounded_word hk)
  change 3*(n+1)*primeCount (truth n (rankSet f)) ≤ _ at av
  rw [rep,←val] at av
  have bound (k : ℕ) : primeCount (truth (n+1) (extendWord w k)) ≤ best (n+1) :=
    le_sup (f:=primeCount) (truth_in ..)
  have up := sum_le_sum (s:=range (n+3)) fun k _ => bound k
  simp only [sum_const,card_range,nsmul_eq_mul] at up
  exact_mod_cast av.trans up

theorem doubling (n : ℕ) (hn : 1≤n) : 2*best n≤best (n+1) := by
  by_cases smallN : n<3
  · exact small hn smallN
  have coef : 2*(n+3) ≤ 3*(n+1) := by omega
  have conclude := (Nat.mul_le_mul_right (best n) coef).trans (max_growth n)
  rw [Nat.mul_right_comm 2 (n+3) (best n),Nat.mul_comm (n+3) (best (n+1))] at conclude
  exact Nat.le_of_mul_le_mul_right conclude (by omega)

end SymmetricBelts

theorem OMA.solution : OMA.R_oeis_a109385_R1.H1 := by
  exact SymmetricBelts.doubling
