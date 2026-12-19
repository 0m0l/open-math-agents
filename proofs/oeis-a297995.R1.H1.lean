import OMAReductions.R_oeis_a297995_R1

/-!
# Square, cube, fourth and eighth power representations up to 100000
Credit: @Oceanswave

Each label encodes the four coordinates other than the positive square root v.
For fixed coordinates, the represented integers form a translate of the positive
squares. Two distinct labels hitting the same integer yield two distinct tuples.
-/
namespace MixedPowers
open OMA.S_oeis_a297995
abbrev Tuple := ℕ × ℕ × ℕ × ℕ × ℕ
def reps (n : ℕ) : Set Tuple := {t | P n t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2}

lemma finite_reps (n : ℕ) : (reps n).Finite := by
  apply (Set.finite_Iic ((n,n,n,n,n) : Tuple)).subset
  rintro ⟨u,v,x,y,z⟩ ⟨_,_,he⟩
  change u ≤ n ∧ v ≤ n ∧ x ≤ n ∧ y ≤ n ∧ z ≤ n
  have bound (a e : ℕ) (h : e ≠ 0) := Nat.le_self_pow h a
  dsimp at he
  exact ⟨by omega, (bound v 2 (by decide)).trans (by omega),
    (bound x 3 (by decide)).trans (by omega), (bound y 4 (by decide)).trans (by omega),
    (bound z 8 (by decide)).trans (by omega)⟩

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


def decode (i : ℕ) := (i%2,i/2%47,i/2/47%18,i/2/47/18)
def assemble (i v : ℕ) : Tuple := ((decode i).1,v,(decode i).2)
def index (t : Tuple) := t.1+2*(t.2.2.1+47*(t.2.2.2.1+18*t.2.2.2.2))
lemma recover (i v : ℕ) : index (assemble i v) = i := by simp [index,assemble,decode,Nat.mod_add_div]
def offset (q : ℕ × ℕ × ℕ × ℕ) := 4*q.1+q.2.1^3+q.2.2.1^4+2*q.2.2.2^8
def squares := positions ((List.range 316).map fun j => (j+1)^2)
def label (i : ℕ) := squares <<< offset (decode i)

lemma translate {i n : ℕ} (h : (label i).testBit n = true) : ∃ v, assemble i v ∈ reps n := by
  simp only [label,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨j,_,hj⟩ := List.mem_map.mp (position_mem h.2)
  refine ⟨j+1,?_,Nat.zero_lt_succ _,?_⟩
  · change i%2 ≤ 1
    omega
  · change 4*(decode i).1+(j+1)^2+(decode i).2.1^3+(decode i).2.2.1^4+2*(decode i).2.2.2^8=n
    have le := h.1
    dsimp [offset] at le hj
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



def labels := List.range (2*47*18*4)
def exceptions : List ℕ := [0, 1, 398, 496, 498, 500, 1507, 6419, 7843, 7983, 8688,
  8947, 9175, 9251, 12923, 12976, 48381]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
lemma certificate :
    ((hits label labels).1 ||| 1) % (1 <<< 100001) = (1 <<< 100001)-1 ∧
    ((hits label labels).2 ||| positions exceptions) % (1 <<< 100001) = (1 <<< 100001)-1 := by
  decide +kernel

lemma extract {b n size : ℕ} (hn : n < size) (h : b % (1 <<< size) = (1 <<< size)-1) :
    b.testBit n = true := by
  rw [Nat.shiftLeft_eq, one_mul] at h
  have v := congrArg (fun t => Nat.testBit t n) h
  simpa [hn] using v

end MixedPowers

open MixedPowers in
theorem OMA.solution : OMA.R_oeis_a297995_R1.H1 := by
  intro n hn hu
  have nz : n ≠ 0 := by omega
  have small : n < 100001 := by omega
  have hd : labels.Nodup := List.nodup_range
  obtain ⟨c₁,c₂⟩ := certificate
  have h₁ := extract small c₁
  simp [Nat.testBit_one_eq_true_iff_self_eq_zero,nz] at h₁
  obtain ⟨i,_,hi⟩ := single _ _ n h₁
  obtain ⟨u,hu'⟩ := translate hi
  refine ⟨(Set.ncard_pos (finite_reps n)).mpr ⟨_,hu'⟩,?_⟩
  intro unique
  have h₂ := extract small c₂
  rw [Nat.testBit_or,Bool.or_eq_true] at h₂
  rcases h₂ with many | exceptional
  · obtain ⟨i,_,j,_,ne,hi,hj⟩ := double_hit _ _ n hd many
    obtain ⟨u,hu'⟩ := translate hi
    obtain ⟨v,hv'⟩ := translate hj
    have distinct : assemble i u ≠ assemble j v := by
      intro e
      exact ne (by simpa only [recover] using congrArg index e)
    have bound := (Set.one_lt_ncard (finite_reps n)).mpr ⟨_,hu',_,hv',distinct⟩
    exact False.elim ((Nat.ne_of_gt bound) unique)
  · simpa [exceptions,nz] using position_mem exceptional
