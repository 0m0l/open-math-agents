import OMAReductions.R_oeis_a304523_R1

/-!
# Lucas and odd squarefree representations through ten thousand
Credit: @Oceanswave

A bit mask records odd squarefree summands. Its disjointness from the
even positions and from all multiples of the possible prime squares is
checked in the kernel. Shifting by distinct Lucas values records both
coverage and double coverage.
-/
namespace LucasSieve
open OMA.S_oeis_a304523

def reps (n : ℕ) : Set (ℕ × ℕ) := {t | P n t.1 t.2}
lemma finite_reps (n : ℕ) : (reps n).Finite := by
  apply (Set.finite_Iic ((n,n) : ℕ × ℕ)).subset
  rintro ⟨x,y⟩ ⟨_,_,_,_,he⟩
  change x ≤ n ∧ y ≤ n
  dsimp at he
  omega

def positions : List ℕ → ℕ
  | [] => 0
  | k :: ks => (1 <<< k) ||| positions ks

lemma position_mem {xs : List ℕ} {n : ℕ} (h : (positions xs).testBit n = true) : n ∈ xs := by
  induction xs with
  | nil => simp [positions] at h
  | cons k ks ih =>
    simp only [positions,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    rcases h with ⟨_,_⟩ | ht
    · exact List.mem_cons.mpr (Or.inl (by omega))
    · exact List.mem_cons_of_mem _ (ih ht)




lemma bit_of_mem {xs : List ℕ} {n : ℕ} (h : n ∈ xs) : (positions xs).testBit n = true := by
  induction xs with
  | nil => simp at h
  | cons k ks ih =>
    rcases List.mem_cons.mp h with rfl|h
    · simp [positions,Nat.testBit_or,Nat.testBit_shiftLeft]
    · simp [positions,Nat.testBit_or,ih h]

def mask : ℕ := 0x2aaa8a22a2aaa0aaaa0aaa8aaaa2aaa0aaaa28aa8aa8a2aaa8aaaa2a2a8aaa22aaa88aaa2aaa8aaaa2aaa88aaa28a88aaaa2aaa82a2a2a228aa8a28aa8aaaa2aaa82aaa0aaa8aaa82aa88aaaa2aa28aa2a2aaa8a8a82aaa82aaa22aa8aa282aaa8aaaa2aaa8aaa22a2a8aaaa2a8a8aaaa2aaa8a2a82aaa8aaaa0aaa8aaa82aaa0a2a02aaa8aa8a2aaa8aaaa2a288aaaa2aa888aaa2aaa8aaaa22aa8aaaa2aa88aaaa2aaa8aa0a2aaa8aaaa28a28aaaa22aa82aaa2aaa8aaa82aaa8aaaa2a828aaaa2aaa8a0aa2a8a8aaa822aa8aa8a2aaa8aaaa22aa8a8a22aaa8aaaa2a8a8aaaa2aaa0a2aa2aaa8aaaa0aaa82aaa28aa0aaaa2aaa8aa8a2aaa8aaa22a2a8aaaa22a2888aa2aaa88aaa2a8a8aaaa2aa88aaaa2aa28aa2a2aaa8aaaa28aa8aaaa0aaa82aaa2aaa8aaa82aaa8aa2a28a28aaaa2aaa8a8aa2aaa8aaaa22aa8aaaa2aaa8aaaa2a2a8a8a22aaa8aaaa2a8a8aaa82aaa8a2a22aaa8aaaa0aaa8a2aa2aaa0aaaa2aaa0aa8a2aa88aaaa2a2a8aaaa2aaa88aaa22aa8aaaa2aaa8aaaa2a888aa8a28a88a82a2a2a88aaa28aa82aaa2aaa82aaa2aaa8aaa02a8a8aaaa2aa28aaa222aa8a0aa2aaa8a2aa22aa8aaaa2aaa8a8aa2aaa8aaa22aaa8aaaa2a8a08aaa2aaa8a2aa2aaa8aaaa08aa8aaaa2aaa0aaaa0aa88aa822aaa8aaaa2a228aaaa2a8a88aaa2aaa8aaaa28aa8aaaa2aa08aaaa2aaa8aa2a2aaa8aaaa08aa0aaaa2a2a82aaa2aaa8aa2822aa8aaaa2aa28aaaa2aaa8a8aa2aaa8aa2a22aa8aaaa2a2a8aaaa2aaa8aa822aaa8a2a82a8a8aaaa2a2a8a2aa2aaa8a2aa0aa28aaaa2aaa0aaaa2aa88a88a2aaa8aaaa2a2a8aaaa222a88aaa2a2a8aaaa2aaa8aa8a2aa88aaaa2aaa8aa2a2aaa820aa28aa8aaaa2aaa82aa82a8a8aaa82a8a88aaa2aa28aaaa2aaa8a8aa2a8a8aaaa22aa8a8aa2aaa8a2aa2aa88aaa22aaa0aaaa2a8a8aaaa2aaa8a2aa28aa8aaaa0aaa8aaaa0aa80aaa22aaa8aa8a2aaa8aaaa2a2a88aaa2aa288aaa2aaa8aaaa2aa28aaaa22a88aaa82aaa8aa2a0aaa8aaaa28aa8a2aa2aaa82a2a2aaa8aaa82aaa8aa8a2aa20aaaa2aaa8a8aa2aaa8aa2a222a8aaaa2aaa8aaaa2aaa8aaa02aa882aaa2a888aaa22aaa8a2aa2aaa8aaaa0aaa8aaaa2aa80aaaa28aa8aa8a2a8a8aaaa022a8aaaa2aaa88aaa2aaa8aa8a2aaa8aaaa2aa88aaaa2aaa82a2a2aaa8aaaa28aa82aaa2a8a02aaa2aaa8aaa82aaa8aaaa2aa28aaaa2aaa8a8aa2aaa8a8aa22aa8aaaa2aaa8aaaa2aaa0a2a02aaa8aaaa2a8a8a8aa28aa0a2aa2aaa8aaaa0aaa8aaa22aaa0aaaa2a8a8aa8a2aaa88aaa2a2a8aaaa28a2802aa2aa28aaaa2aaa8aaaa2aa88aaaa0aaa8aa2a2aaa8aaaa28aa8aa222aaa82aaa2aaa8aaa82aa88a8aa2aa28aaaa2aaa8a8aa2a2a8aaaa22aa88aaa2aaa82aa82aaa8aaa22aaa8aaaa2a8a8a2aa2aaa8a2aa22a88aaaa0aa088aaa2aaa0aaaa2aaa8aa8a22aa8aaaa0a2a8aaaa2aaa88a8a2aaa8a2aa0aaa8aaaa2aa882aaa2aaa8aa2a2aaa88aaa288a8aaaa2aaa828aa2aaa8aa282aaa8aaaa2aa28aaaa2aaa8a8aa2aaa8aaa222aa8aaaa2aaa0aaaa2aaa8a2a22aaa8aaaa288a8aaaa2aaa8a2aa0aaa8aaa20aaa8aaaa2aaa0a2aa2a0888a8a2aaa8aaaa2a2a8aaaa2aa288aaa2aaa8aaaa2aaa8aaaa0aa88aaa82aaa8aa2a2aaa8aa2a08aa8a2aa2aaa82aaa2aaa8aaa82aaa8aaaa2aa28a0aa2a2a8a8aa2aaa8a8aa22aa8aaa82aaa8aaaa2aaa8aaa20aaa8a2aa2a888aaaa2aaa8a2aa2aa88aaaa0aaa8aa
def multiples (d : ℕ) := positions ((List.range (10000/d+1)).map (fun k => d*k))

lemma overlaps {n d : ℕ} (hn : n ≤ 10000) (hd : 0 < d) (h : d ∣ n) :
    (multiples d).testBit n = true := by
  obtain ⟨k,rfl⟩ := h
  apply bit_of_mem
  apply List.mem_map.mpr
  refine ⟨k,List.mem_range.mpr ?_,rfl⟩
  have hk := (Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm] using hn : k*d ≤ 10000)
  omega

lemma exclude {b n : ℕ} (hc : mask &&& b = 0) (hm : mask.testBit n = true) :
    b.testBit n ≠ true := by
  intro hh
  have he := congrArg (fun x : ℕ => x.testBit n) hc
  simp [Nat.testBit_and,hm,hh] at he

set_option maxRecDepth 65536 in
lemma even_check : mask &&& multiples 2 = 0 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
lemma square_checks : ∀ i : Fin 99, mask &&& multiples ((i.val+2)*(i.val+2)) = 0 := by
  decide +kernel

lemma valid {n : ℕ} (hn : n ≤ 10000) (hm : mask.testBit n = true) :
    0 < n ∧ Odd n ∧ Squarefree n := by
  have ne : ¬2 ∣ n := fun h => exclude even_check hm (overlaps hn (by decide) h)
  have odd : Odd n := Nat.not_even_iff_odd.mp (fun h => ne (even_iff_two_dvd.mp h))
  have pos : 0 < n := by by_contra! hz; exact ne (by simp [show n=0 by omega])
  refine ⟨pos,odd,Nat.squarefree_iff_prime_squarefree.mpr ?_⟩
  intro q hp hd
  have le := Nat.le_of_dvd pos hd
  have lq := hp.two_le
  have uq : q ≤ 100 := by nlinarith
  let i : Fin 99 := ⟨q-2,by omega⟩
  have hi : i.val+2=q := by dsimp [i]; omega
  have hc := square_checks i
  rw [hi] at hc
  exact exclude hc hm (overlaps hn (by positivity) hd)

def labels := (List.range 20).map luc
def label (l : ℕ) := mask <<< l

lemma witness {l n : ℕ} (hl : l ∈ labels) (hn : n ≤ 10000) (hb : (label l).testBit n = true) :
    (l,n-l) ∈ reps n := by
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hl
  simp only [label,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hb
  obtain ⟨pos,odd,sq⟩ := valid (n := n-luc k) (by omega) hb.2
  exact ⟨⟨k,rfl⟩,pos,odd,sq,by dsimp; omega⟩

def hits {α : Type*} (bits : α → ℕ) : List α → ℕ × ℕ
  | [] => (0,0)
  | x::xs =>
    let rest := hits bits xs
    (bits x ||| rest.1, (bits x &&& rest.1) ||| rest.2)

lemma single {α : Type*} (bits : α → ℕ) (xs : List α) (n : ℕ)
    (h : (hits bits xs).1.testBit n = true) : ∃ x ∈ xs, (bits x).testBit n = true := by
  induction xs with
  | nil => simp [hits] at h
  | cons x xs ih =>
    simp only [hits,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with hx|ht
    · exact ⟨x,List.mem_cons_self,hx⟩
    · obtain ⟨y,hy,hb⟩ := ih ht
      exact ⟨y,List.mem_cons_of_mem _ hy,hb⟩

lemma double_hit {α : Type*} (bits : α → ℕ) (xs : List α) (n : ℕ) (hd : xs.Nodup)
    (h : (hits bits xs).2.testBit n = true) :
    ∃ x ∈ xs, ∃ y ∈ xs, x ≠ y ∧ (bits x).testBit n = true ∧ (bits y).testBit n = true := by
  induction xs with
  | nil => simp [hits] at h
  | cons x xs ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp hd
    simp only [hits,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true] at h
    rcases h with ⟨hx,ht⟩|h₂
    · obtain ⟨y,hy,hb⟩ := single bits xs n ht
      exact ⟨x,List.mem_cons_self,y,List.mem_cons_of_mem _ hy,fun eq => fresh (eq ▸ hy),hx,hb⟩
    · obtain ⟨y,hy,z,hz,ne,by',bz⟩ := ih distinct h₂
      exact ⟨y,List.mem_cons_of_mem _ hy,z,List.mem_cons_of_mem _ hz,ne,by',bz⟩




def exceptions : List ℕ := [0,1,2,3,11,13,27,29,67,139,193,247,851]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
lemma certificate :
    labels.Nodup ∧
    ((hits label labels).1 ||| positions [0,1]) % (1 <<< 10001) = (1 <<< 10001)-1 ∧
    ((hits label labels).2 ||| positions exceptions) % (1 <<< 10001) = (1 <<< 10001)-1 := by
  decide +kernel

lemma extract {b n size : ℕ} (hn : n < size) (h : b % (1 <<< size) = (1 <<< size)-1) :
    b.testBit n = true := by
  rw [Nat.shiftLeft_eq, one_mul] at h
  have v := congrArg (fun t => Nat.testBit t n) h
  simpa [hn] using v




lemma at_one : a 1 = 0 := by
  have luc_pos (k : ℕ) : 0 < luc k := by
    induction k using Nat.twoStepInduction with
    | zero => decide
    | one => decide
    | more k hk hk' => rw [luc]; omega
  have he : reps 1 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨l,y⟩ ⟨⟨k,hk⟩,hy,_,_,hs⟩
    dsimp at hk hy hs
    have := luc_pos k
    omega
  change (reps 1).ncard = 0
  simp [he]

end LucasSieve

open LucasSieve OMA.S_oeis_a304523 in
theorem OMA.solution : OMA.R_oeis_a304523_R1.H1 := by
  intro n hn limit
  by_cases e : n=1
  · subst n; simp [at_one]
  obtain ⟨hd,h₁,h₂⟩ := certificate
  have sm : n < 10001 := by omega
  constructor
  · intro _
    have hb := extract sm h₁
    rw [Nat.testBit_or,Bool.or_eq_true] at hb
    rcases hb with hit|exception
    · obtain ⟨l,hl,hb⟩ := single _ _ _ hit
      exact (Set.ncard_pos (finite_reps n)).mpr ⟨_,witness hl limit hb⟩
    · have := position_mem exception
      simp [hn.ne',e] at this
  · intro unique
    have hb := extract sm h₂
    rw [Nat.testBit_or,Bool.or_eq_true] at hb
    rcases hb with hit|exception
    · obtain ⟨l,hl,k,hk,ne,hb,hc⟩ := double_hit _ _ _ hd hit
      have bd := (Set.one_lt_ncard (finite_reps n)).mpr ⟨_,witness hl limit hb,_,witness hk limit hc,
        fun he => ne (congrArg Prod.fst he)⟩
      exact ((Nat.ne_of_gt bd) unique).elim
    · simpa [exceptions,hn.ne',e] using position_mem exception
