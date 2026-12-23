import OMAReductions.R_oeis_a134466_R1
import Mathlib

namespace OMA.Aux134466
open OMA.S_oeis_a134466
abbrev W := List Bool
def win (w : W) (k i : ℕ) := (w.drop i).take k
def wins (w : W) (k : ℕ) : Finset W :=
  (Finset.range (w.length+1-k)).image (win w k)
def words (k : ℕ) : Finset W := Finset.univ.image (List.ofFn (α:=Bool) (n:=k))
lemma mem_words {v : W} {k : ℕ} : v ∈ words k ↔ v.length=k := by
  simp [words];exact ⟨by rintro ⟨f,rfl⟩;simp,by rintro rfl;exact ⟨_,List.ofFn_getElem⟩⟩
lemma size_words (k : ℕ) : (words k).card=2^k := by
  rw [words,Finset.card_image_of_injective _ List.ofFn_injective];simp
lemma mem_wins {w v : W} {k : ℕ} : v∈wins w k ↔ ∃ i<w.length+1-k, win w k i=v := by simp [wins]
lemma wins_sub (w : W) (k : ℕ) : wins w k ⊆ words k := fun v hv => by
  obtain ⟨i,hi,rfl⟩ := mem_wins.1 hv;exact mem_words.2 (by simp [win];omega)
lemma wins_bound (w : W) (k : ℕ) : (wins w k).card ≤ min (2^k) (w.length+1-k) :=
  le_min ((Finset.card_le_card (wins_sub ..)).trans_eq (size_words k)) (Finset.card_image_le.trans (by simp))
lemma counts (w : W) : nblocks w=∑ k∈Finset.range (w.length+1),(wins w k).card := by
  rw [nblocks,show blocks w=(Finset.range (w.length+1)).biUnion (wins w) by
    ext v;simp [blocks,Finset.product_eq_sprod,mem_wins,win]
    exact ⟨fun ⟨i,j,⟨⟨hi,hj⟩,hij⟩,e⟩ => ⟨j-i,by omega,i,by omega,e⟩,
      fun ⟨k,hk,i,hi,e⟩ => ⟨i,i+k,⟨⟨by omega,by omega⟩,by omega⟩,by simpa using e⟩⟩,Finset.card_biUnion]
  exact fun i _ j _ hn => Finset.disjoint_left.2 fun x h1 h2 =>
    hn ((mem_words.1 (wins_sub _ _ h1)).symm.trans (mem_words.1 (wins_sub _ _ h2)))
def bound (n : ℕ) := ∑ k∈Finset.range (n+1),min (2^k) (n+1-k)
@[simp] lemma word_len (n m : ℕ) : (word n m).length=n := by simp [word]
lemma total_bound (n m : ℕ) : nblocks (word n m) ≤ bound n := by
  simpa [bound] using (counts _).trans_le (Finset.sum_le_sum fun k _ => wins_bound (word n m) k)
lemma tight_iff (w : W) : nblocks w=bound w.length ↔
    ∀ k≤w.length, (wins w k).card=min (2^k) (w.length+1-k) := by
  rw [counts,bound,Finset.sum_eq_sum_iff_of_le (fun i _ => wins_bound w i)];simp
def covers (w : W) (k : ℕ) := words k ⊆ wins w k
def uniqueWin (w : W) (k : ℕ) := Set.InjOn (win w k) (Finset.range (w.length+1-k))
lemma full_iff (w : W) (k : ℕ) : (wins w k).card=2^k ↔ covers w k := by
  rw [← size_words];exact ⟨fun h => (Finset.eq_of_subset_of_card_le (wins_sub w k) h.ge).ge,
    fun h => congrArg _ ((wins_sub w k).antisymm h)⟩
lemma distinct_iff (w : W) (k : ℕ) : (wins w k).card=w.length+1-k ↔ uniqueWin w k := by
  rw [wins,uniqueWin,← Finset.card_image_iff,Finset.card_range]
lemma shorter {w : W} {j k : ℕ} (h : covers w k) (hjk : j≤k) : covers w j := fun v hv => by
  have hv := mem_words.1 hv
  obtain ⟨i,hi,e⟩ := mem_wins.1 (h (mem_words.2 (by simp [hv];omega : (v++List.replicate (k-j) false).length=k)))
  exact mem_wins.2 ⟨i,by omega,by simpa [win,List.take_take,← hv,Nat.min_eq_left (hv ▸ hjk)] using congrArg (List.take j) e⟩
lemma longer {w : W} {j k : ℕ} (h : uniqueWin w k) (hkj : k≤j) : uniqueWin w j := fun i hi l hl he =>
  h (by simp at hi ⊢;omega) (by simp at hl ⊢;omega) (by simpa [win,List.take_take,Nat.min_eq_left hkj] using congrArg (List.take k) he)
lemma two_levels {w : W} {k : ℕ} (hc : covers w k) (hu : uniqueWin w (k+1)) :
    nblocks w=bound w.length := (tight_iff _).2 fun j _ => by
  have := wins_bound w j
  rcases Nat.lt_or_ge k j with h|h <;> [have := (distinct_iff w j).2 (longer hu h);have := (full_iff w j).2 (shorter hc h)] <;> omega
lemma word_get {n m i : ℕ} (hi : i<n) :
    (word n m)[i]'(by simpa using hi)=m.testBit (n-1-i) := by
  simp [word,Nat.testBit_eq_decide_div_mod_eq,Bool.beq_eq_decide_eq]
lemma wsucc {n m : ℕ} (h : m<2^n) : word (n+1) m=false::word n m := by
  simp [word,List.range_succ_eq_map,Nat.div_eq_of_lt h,Nat.sub_add_eq,Nat.sub_right_comm]
lemma word_pad {m b : ℕ} (h : m<2^b) (a : ℕ) : word (a+b) m=List.replicate a false++word b m := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.add_right_comm,wsucc (h.trans_le (Nat.pow_le_pow_right two_pos (by omega))),ih];rfl
def number (w : W) := (BitVec.ofBoolListBE w).toNat
lemma word_number {w : W} {n : ℕ} (h : w.length=n) : word n (number w)=w := by
  subst h
  exact List.ext_getElem (by simp) fun i h h' => by
    rw [word_get (by simpa using h)];simp [number,BitVec.testBit_toNat,show w.length-1-(w.length-1-i)=i by omega,show w.length-1-i<w.length by omega]
def draw (s : ℕ → Bool) (n : ℕ) : W := List.ofFn fun i : Fin n => s i
lemma draw_win {s : ℕ → Bool} {n k i : ℕ} {f : Fin k → Bool} (hi : i+k ≤ n) (h : ∀ j : Fin k, s (i+j) = f j) :
    win (draw s n) k i = List.ofFn f :=
  List.ext_getElem (by simp [win,draw];omega) fun j _ _ => by simp [win,draw,← h]
lemma number_zero {s : ℕ → Bool} {t d : ℕ} (h : ∀ j<t, s j=false) : number (draw s (t+d))<2^d :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by
    by_cases h1 : i<t+d <;> simp [number,draw,BitVec.testBit_toNat,h1];exact h _ (by omega)
def best (n r : ℕ) := (List.range r).foldl (scan n) (0,0)
lemma best_spec (n r : ℕ) : (best n r).2 ≤ r ∧ (best n r).1 ≤ nblocks (word n (best n r).2) ∧
    ∀ i<r, nblocks (word n i) ≤ (best n r).1 ∧ (nblocks (word n i)=(best n r).1 → (best n r).2 ≤ i) := by
  induction r with
  | zero => simp [best]
  | succ r ih =>
    obtain ⟨h1,h2,h3⟩ := ih
    rw [show best n (r+1)=scan n (best n r) r by simp [best,List.range_succ]];unfold scan
    split <;> refine ⟨by omega,by simp [h2],fun i hi => ?_⟩ <;> rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi|rfl
    · have := h3 i hi;omega
    · simp
    · exact h3 i hi
    · omega
lemma argmax {n i : ℕ} (hi : i<2^n) (he : nblocks (word n i)=bound n) :
    nblocks (word n (a n))=bound n ∧ a n ≤ i := by
  obtain ⟨h1,h2,h3⟩ := best_spec n (2^n)
  have h4 := total_bound n (best n (2^n)).2
  have := h3 i hi
  unfold a best at *
  omega
lemma tight_cover {n m k : ℕ} (h : nblocks (word n m)=bound n) (hk : 2^k ≤ n+1-k) : covers (word n m) k := by
  have := Nat.one_le_two_pow (n:=k)
  rw [← full_iff,(tight_iff _).1 (by simpa using h) k (by simp;omega)]
  simpa using hk
lemma opt {k d m : ℕ} (hd : 2^k=d+1) (hm : m<2^d) (hc : covers (word (k+d) m) k) :
    (covers (word (k+d) (a (k+d))) k ∧ a (k+d) ≤ m) ∧ covers (false::word (k+d) (a (k+d+1))) k ∧ a (k+d+1) ≤ m := by
  have hm2 : m<2^(k+d) := hm.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hu := (distinct_iff ..).1 (((full_iff ..).2 hc).trans (by simp;omega))
  obtain ⟨h1,h2⟩ := argmax hm2 (by simpa using two_levels hc (longer hu (by omega)))
  obtain ⟨h3,h4⟩ := argmax (n:=k+d+1) (hm2.trans (Nat.pow_lt_pow_succ one_lt_two)) (by
    rw [wsucc hm2]
    refine (two_levels (w:=false::word (k+d) m) (k:=k) (fun v hv => ?_) fun i hi j hj h => ?_).trans (by simp)
    · obtain ⟨i,hi,h⟩ := mem_wins.1 (hc hv)
      exact mem_wins.2 ⟨i+1,by simp at hi ⊢;omega,h⟩
    · exact hu (by simp at hi ⊢;omega) (by simp at hj ⊢;omega) (by simpa [win,List.drop_take] using congrArg (List.drop 1) h))
  have := tight_cover (k:=k) h3 (by omega)
  rw [wsucc (by omega : a (k+d+1)<2^(k+d))] at this
  exact ⟨⟨tight_cover h1 (by omega),h2⟩,this,h4⟩
lemma tail_full {k d m : ℕ} (hm : m<2^d) (h : covers (false::word (k+d) m) k) : covers (word (k+d) m) k := by
  rw [word_pad hm] at *
  intro v hv
  obtain ⟨_|i,hi,rfl⟩ := mem_wins.1 (h hv)
  · exact mem_wins.2 ⟨0,by simp,by simp [win];rw [← List.cons_append,← List.replicate_succ,List.take_append_of_le_length (by simp)];simp⟩
  · exact mem_wins.2 ⟨i,by simp at hi ⊢;omega,rfl⟩
abbrev F (k : ℕ) := GaloisField 2 k
lemma make_word {k d : ℕ} (hk : 0<k) (hd : 2^k=d+1) : ∃ m<2^d, covers (word (k+d) m) k := by
  classical
  letI := Fintype.ofFinite (F k)
  have hc := GaloisField.card 2 k hk.ne'
  obtain ⟨u,hu⟩ := IsCyclic.exists_generator (α:=(F k)ˣ)
  let x (i : ℕ) : F k := if i=0 then 0 else u^(i-1)
  have hp y : ∃ i<2^k, x i=y := by
    rcases eq_or_ne y 0 with rfl|h
    · exact ⟨0,Nat.two_pow_pos k,rfl⟩
    obtain ⟨m,hm,e⟩ := Finset.mem_image.1 ((IsCyclic.image_range_card hu).ge (Finset.mem_univ (Units.mk0 y h)))
    rw [Finset.mem_range,Nat.card_units,hc] at hm
    exact ⟨m+1,by omega,by simpa [x] using congrArg Units.val e⟩
  obtain ⟨⟨_,_,B,bp⟩,rfl,rfl⟩ : ∃ pb : PowerBasis (ZMod 2) (F k), pb.gen=u ∧ k=pb.dim :=
    ⟨.ofAdjoinEqTop (x:=(u:F k)) (.of_finite _ _) (top_unique fun y _ => by
      obtain ⟨_|i,-,rfl⟩ := hp y <;> simp [x];exact pow_mem (Algebra.self_mem_adjoin_singleton _ _) _),PowerBasis.ofAdjoinEqTop_gen _ _,
      (GaloisField.finrank 2 hk.ne').symm.trans (PowerBasis.finrank _)⟩
  let l := B.coord ⟨k-1,by omega⟩
  have hs : Function.Surjective fun y (j : Fin k) => l (u^j.val*y) := by
    refine ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun y z he => ?_,?_⟩).2
    · by_contra hyz
      have := LinearMap.congr_fun (B.ext (f₁ := l ∘ₗ LinearMap.mulRight (ZMod 2) (y-z)) (f₂ := 0)
        fun i => by simpa [bp,mul_sub,sub_eq_zero] using congrFun he i) (B ⟨k-1,by omega⟩/(y-z))
      simp [div_mul_cancel₀ _ (sub_ne_zero.2 hyz),l] at this
    · rw [← Nat.card_eq_fintype_card,hc];simp
  have obs (i j : ℕ) (hj : j<k) : l (x (i+j))=l (u^j*x i) := by
    rcases i with _|i <;> rcases j with _|j <;> simp [x,← pow_add,add_comm,add_left_comm]
    rw [← bp ⟨j,by omega⟩];simp [l,Finsupp.single_apply];omega
  let s (i : ℕ) := decide (l (x i)≠0)
  refine ⟨number (draw s (k+d)),number_zero fun j hj => by simpa [s,x] using obs 0 j hj,?_⟩
  rw [word_number (by simp [draw])]
  intro v hv
  obtain ⟨a,-,rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨y,hy⟩ := hs fun j => if a j then 1 else 0
  obtain ⟨i,hi,rfl⟩ := hp y
  exact mem_wins.2 ⟨i,by simp [draw];omega,draw_win (by omega) fun j => by simp [s,obs i j j.2,congrFun hy j]⟩
end OMA.Aux134466
open OMA.Aux134466 in
theorem OMA.solution : OMA.R_oeis_a134466_R1.H2 := by
  rintro n - ⟨k,hk,rfl⟩
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.two_pow_pos k).ne'
  obtain ⟨m,hm,hc⟩ := make_word hk hd
  obtain ⟨⟨A1,A2⟩,-⟩ := opt hd hm hc
  obtain ⟨-,B1,B2⟩ := opt hd (by omega) A1
  convert le_antisymm B2 (opt hd (by omega) (tail_full (by omega) B1)).1.2 using 2 <;> omega
