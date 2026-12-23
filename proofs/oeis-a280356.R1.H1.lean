import OMAReductions.R_oeis_a280356_R1

/-!
# Additive representations with a positive power of two through 10000
Credit: @Oceanswave

Each label fixes the fourth-power base, cube base, and positive binary exponent.
A shifted square gives a witness. Distinct labels give distinct representations.
-/
namespace BinaryPowers
open OMA.S_oeis_a280356
abbrev Tuple := ℕ × ℕ × ℕ × ℕ
def reps (n : ℕ) : Set Tuple := {t | P n t.1 t.2.1 t.2.2.1 t.2.2.2}

lemma finite_reps (n : ℕ) : (reps n).Finite := by
  apply (Set.finite_Iic ((n,n,n,n) : Tuple)).subset
  rintro ⟨x,y,z,k⟩ ⟨_,he⟩
  change x≤n ∧ y≤n ∧ z≤n ∧ k≤n
  dsimp at he
  have hx : x≤x^4 := Nat.le_self_pow (by decide) _
  have hy : y≤y^3 := Nat.le_self_pow (by decide) _
  have hz : z≤z^2 := Nat.le_self_pow (by decide) _
  have hk := Nat.lt_two_pow_self (n := k)
  omega

lemma one_count : a 1 = 0 := by
  have empty : reps 1 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,y,z,k⟩ ⟨hk,he⟩
    dsimp at hk he
    have hb := Nat.lt_two_pow_self (n := k)
    omega
  change (reps 1).ncard = 0
  rw [empty,Set.ncard_empty]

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



def decode (i : ℕ) := (i%11,i/11%22,i/11/22)
def offset (i : ℕ) := (decode i).1^4 + (decode i).2.1^3 + 2^((decode i).2.2+1)
def squares := positions ((List.range 101).map fun z => z^2)
def label (i : ℕ) := squares <<< offset i
def assemble (i z : ℕ) : Tuple := ((decode i).1,(decode i).2.1,z,(decode i).2.2+1)
def index (t : Tuple) := t.1+11*(t.2.1+22*(t.2.2.2-1))
lemma recover (i z : ℕ) : index (assemble i z) = i := by simp [index,assemble,decode,Nat.mod_add_div]

lemma translate {i n : ℕ} (h : (label i).testBit n = true) : ∃ z, assemble i z ∈ reps n := by
  simp only [label,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨z,_,hz⟩ := List.mem_map.mp (position_mem h.2)
  refine ⟨z,Nat.zero_lt_succ _,?_⟩
  change (decode i).1^4 + (decode i).2.1^3 + z^2 + 2^((decode i).2.2+1)=n
  have le := h.1
  dsimp [offset] at le hz
  omega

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



def labels := List.range (11*22*13)
def exceptions : List ℕ := [0,1,2,23,1135,6415,6471]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
lemma certificate :
    ((hits label labels).1 ||| positions [0,1]) % (1 <<< 10001) = (1 <<< 10001)-1 ∧
    ((hits label labels).2 ||| positions exceptions) % (1 <<< 10001) = (1 <<< 10001)-1 := by
  decide +kernel
lemma extract {b n size : ℕ} (hn : n < size) (h : b % (1 <<< size) = (1 <<< size)-1) :
    b.testBit n = true := by
  rw [Nat.shiftLeft_eq, one_mul] at h
  have v := congrArg (fun t => Nat.testBit t n) h
  simpa [hn] using v



end BinaryPowers

open BinaryPowers in
theorem OMA.solution : OMA.R_oeis_a280356_R1.H1 := by
  intro n hn limit
  by_cases eq : n=1
  · subst n
    simp [one_count]
  have gt : 1 < n := by omega
  have small : n < 10001 := by omega
  have hd : labels.Nodup := List.nodup_range
  obtain ⟨c₁,c₂⟩ := certificate
  constructor
  · intro _
    have h := extract small c₁
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with hit | tiny
    · obtain ⟨i,_,hb⟩ := single _ _ n hit
      obtain ⟨q,hq⟩ := translate hb
      exact (Set.ncard_pos (finite_reps n)).mpr ⟨_,hq⟩
    · have m := position_mem tiny
      simp [hn.ne',eq] at m
  · intro unique
    have h := extract small c₂
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with many | exceptional
    · obtain ⟨i,_,j,_,ne,bi,bj⟩ := double_hit _ _ n hd many
      obtain ⟨u,hu⟩ := translate bi
      obtain ⟨v,hv⟩ := translate bj
      have distinct : assemble i u ≠ assemble j v := fun e => ne (by simpa only [recover] using congrArg index e)
      have bound := (Set.one_lt_ncard (finite_reps n)).mpr ⟨_,hu,_,hv,distinct⟩
      exact False.elim ((Nat.ne_of_gt bound) unique)
    · simpa [exceptions,hn.ne',eq] using position_mem exceptional
