import OMAReductions.R_oeis_a359795_R1_H2_R3
import Mathlib

-- Reduction oeis-a359795.R1.H2.R3.H1.R1
-- Credit: @tharunekam

/-!
This refines @kamijyojapan's adjacent-support target, using @RoaringRagnar's
weighted-subset representation. It treats arbitrarily many runs, including
singleton runs separated by one absent index, throughout a narrow window.

The triple subcase is already covered by @YizhiJiao's broader canonical
Triples.tripleRange theorem in reduction R1.H2.R2, merged as PR141573.
The source below gives a short independent narrow-window proof so its only
registered import is the required parent. The insertion identity also appears
in @jknollm's earlier cardinality reduction.

The unresolved cases are supports outside every window [r,2r], r ≥1, and
supports inside such a window with cardinality at least five that contain
i,i+1,i+3 while omitting i+2. Both residuals also require a strict
factorial-product comparison from all low binary digits forced by the
exceptional support and the exact number of remaining ordinary marks.
This comparison excludes one-hole pairs of long runs throughout the window.
-/

namespace OMA.R_oeis_a359795_R1_H2_R3_H1_R1
open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ s t : Finset ℕ, Odd s.card → Odd t.card →
    (∃ i ∈ t, i+1 ∈ t) →
    (¬ ∃ r : ℕ, 1 ≤ r ∧ ∀ i ∈ t, r ≤ i ∧ i ≤ 2*r) →
    (∀ R : ℕ, (∀ i ∈ t, R ≤ i+1) →
      let T := (t.sort (· ≤ ·)).map (fun i => i+1)
      let k := 2*R+2
      let P := (List.range k).filter (fun j => (3*(T.map (fun i => 2^i)).sum).testBit j)
      let h := s.card-P.length
      P.length ≤ s.card ∧
        (2^R-1)*(s.card.factorial*2^(P.sum+k*h+h.choose 2)) <
          2^R*((3 : ℕ).ascFactorial t.card*2^T.sum)) →
    (∑ I ∈ s.powerset, I.card.factorial * ∏ i ∈ I, 2^(i+1)) ≠
      ∑ I ∈ t.powerset, (3 : ℕ).ascFactorial I.card * ∏ i ∈ I, 2^(i+1)

def H2 : Prop :=
  ∀ s t : Finset ℕ, Odd s.card → Odd t.card →
    (∃ i ∈ t, i+1 ∈ t) →
    (∃ r : ℕ, 1 ≤ r ∧ ∀ i ∈ t, r ≤ i ∧ i ≤ 2*r) →
    5 ≤ t.card →
    (∃ i : ℕ, i ∈ t ∧ i+1 ∈ t ∧ i+3 ∈ t ∧ i+2 ∉ t) →
    (∀ R : ℕ, (∀ i ∈ t, R ≤ i+1) →
      let T := (t.sort (· ≤ ·)).map (fun i => i+1)
      let k := 2*R+2
      let P := (List.range k).filter (fun j => (3*(T.map (fun i => 2^i)).sum).testBit j)
      let h := s.card-P.length
      P.length ≤ s.card ∧
        (2^R-1)*(s.card.factorial*2^(P.sum+k*h+h.choose 2)) <
          2^R*((3 : ℕ).ascFactorial t.card*2^T.sum)) →
    (∑ I ∈ s.powerset, I.card.factorial * ∏ i ∈ I, 2^(i+1)) ≠
      ∑ I ∈ t.powerset, (3 : ℕ).ascFactorial I.card * ∏ i ∈ I, 2^(i+1)

theorem elmNilZero :
    let elementary (xs : List Nat) (k : Nat) : Nat :=
      List.rec (motive := fun _ => Nat → Nat)
        (fun j => match j with | 0 => 1 | _+1 => 0)
        (fun x _ prev j => match j with
          | 0 => prev 0
          | k+1 => prev (k+1) + x * prev k) xs k
    elementary [] 0 = 1 := by
  classical
  let elementary (xs : List Nat) (k : Nat) : Nat :=
    List.rec (motive := fun _ => Nat → Nat)
      (fun j => match j with | 0 => 1 | _+1 => 0)
      (fun x _ prev j => match j with
        | 0 => prev 0
        | k+1 => prev (k+1) + x * prev k) xs k
  have result : elementary [] 0 = 1 := rfl
  exact @result

theorem elmNilSucc :
    let elementary (xs : List Nat) (k : Nat) : Nat :=
      List.rec (motive := fun _ => Nat → Nat)
        (fun j => match j with | 0 => 1 | _+1 => 0)
        (fun x _ prev j => match j with
          | 0 => prev 0
          | k+1 => prev (k+1) + x * prev k) xs k
    ∀ (k : Nat),
      elementary [] (k+1) = 0 := by
  classical
  let elementary (xs : List Nat) (k : Nat) : Nat :=
    List.rec (motive := fun _ => Nat → Nat)
      (fun j => match j with | 0 => 1 | _+1 => 0)
      (fun x _ prev j => match j with
        | 0 => prev 0
        | k+1 => prev (k+1) + x * prev k) xs k
  have result (k : Nat) : elementary [] (k+1) = 0 := rfl
  exact @result

theorem elmConsZero :
    let elementary (xs : List Nat) (k : Nat) : Nat :=
      List.rec (motive := fun _ => Nat → Nat)
        (fun j => match j with | 0 => 1 | _+1 => 0)
        (fun x _ prev j => match j with
          | 0 => prev 0
          | k+1 => prev (k+1) + x * prev k) xs k
    ∀ (x : Nat) (xs : List Nat),
      elementary (x::xs) 0 = elementary xs 0 := by
  classical
  let elementary (xs : List Nat) (k : Nat) : Nat :=
    List.rec (motive := fun _ => Nat → Nat)
      (fun j => match j with | 0 => 1 | _+1 => 0)
      (fun x _ prev j => match j with
        | 0 => prev 0
        | k+1 => prev (k+1) + x * prev k) xs k
  have result (x : Nat) (xs : List Nat) : elementary (x::xs) 0 = elementary xs 0 := rfl
  exact @result

theorem elmConsSucc :
    let elementary (xs : List Nat) (k : Nat) : Nat :=
      List.rec (motive := fun _ => Nat → Nat)
        (fun j => match j with | 0 => 1 | _+1 => 0)
        (fun x _ prev j => match j with
          | 0 => prev 0
          | k+1 => prev (k+1) + x * prev k) xs k
    ∀ (x : Nat) (xs : List Nat) (k : Nat),
      elementary (x::xs) (k+1) = elementary xs (k+1) + x * elementary xs k := by
  classical
  let elementary (xs : List Nat) (k : Nat) : Nat :=
    List.rec (motive := fun _ => Nat → Nat)
      (fun j => match j with | 0 => 1 | _+1 => 0)
      (fun x _ prev j => match j with
        | 0 => prev 0
        | k+1 => prev (k+1) + x * prev k) xs k
  have result (x : Nat) (xs : List Nat) (k : Nat) :
      elementary (x::xs) (k+1) = elementary xs (k+1) + x * elementary xs k := rfl
  exact @result

theorem constant :
    let elementary (xs : List Nat) (k : Nat) : Nat :=
      List.rec (motive := fun _ => Nat → Nat)
        (fun j => match j with | 0 => 1 | _+1 => 0)
        (fun x _ prev j => match j with
          | 0 => prev 0
          | k+1 => prev (k+1) + x * prev k) xs k
    ∀ (xs : List Nat),
      elementary xs 0=1 := by
  classical
  let elementary (xs : List Nat) (k : Nat) : Nat :=
    List.rec (motive := fun _ => Nat → Nat)
      (fun j => match j with | 0 => 1 | _+1 => 0)
      (fun x _ prev j => match j with
        | 0 => prev 0
        | k+1 => prev (k+1) + x * prev k) xs k
  have result (xs : List Nat) : elementary xs 0=1 := by
    induction xs with
    | nil => rfl
    | cons x xs ih => exact ih
  exact @result

theorem past :
    let elementary (xs : List Nat) (k : Nat) : Nat :=
      List.rec (motive := fun _ => Nat → Nat)
        (fun j => match j with | 0 => 1 | _+1 => 0)
        (fun x _ prev j => match j with
          | 0 => prev 0
          | k+1 => prev (k+1) + x * prev k) xs k
    ∀ (xs : List Nat) (k : Nat) (h : xs.length<k),
      elementary xs k=0 := by
  classical
  let elementary (xs : List Nat) (k : Nat) : Nat :=
    List.rec (motive := fun _ => Nat → Nat)
      (fun j => match j with | 0 => 1 | _+1 => 0)
      (fun x _ prev j => match j with
        | 0 => prev 0
        | k+1 => prev (k+1) + x * prev k) xs k
  have elmNilZero :
      elementary [] 0 = 1 := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.elmNilZero
  have elmNilSucc :
      ∀ (k : Nat),
        elementary [] (k+1) = 0 := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.elmNilSucc
  have elmConsZero :
      ∀ (x : Nat) (xs : List Nat),
        elementary (x::xs) 0 = elementary xs 0 := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.elmConsZero
  have elmConsSucc :
      ∀ (x : Nat) (xs : List Nat) (k : Nat),
        elementary (x::xs) (k+1) = elementary xs (k+1) + x * elementary xs k := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.elmConsSucc
  have result (xs : List Nat) (k : Nat) (h : xs.length<k) : elementary xs k=0 := by
    induction xs generalizing k with
    | nil => cases k with | zero => simp at h | succ k => rfl
    | cons x xs ih =>
      cases k with
      | zero => simp at h
      | succ k =>
        have hk : xs.length<k := by simp at h;omega
        simp [elmNilZero, elmNilSucc, elmConsZero, elmConsSucc,ih k hk,ih (k+1) (by omega)]
  exact @result

theorem top :
    let elementary (xs : List Nat) (k : Nat) : Nat :=
      List.rec (motive := fun _ => Nat → Nat)
        (fun j => match j with | 0 => 1 | _+1 => 0)
        (fun x _ prev j => match j with
          | 0 => prev 0
          | k+1 => prev (k+1) + x * prev k) xs k
    ∀ (xs : List Nat),
      elementary xs xs.length=xs.prod := by
  classical
  let elementary (xs : List Nat) (k : Nat) : Nat :=
    List.rec (motive := fun _ => Nat → Nat)
      (fun j => match j with | 0 => 1 | _+1 => 0)
      (fun x _ prev j => match j with
        | 0 => prev 0
        | k+1 => prev (k+1) + x * prev k) xs k
  have elmNilZero :
      elementary [] 0 = 1 := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.elmNilZero
  have elmNilSucc :
      ∀ (k : Nat),
        elementary [] (k+1) = 0 := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.elmNilSucc
  have elmConsZero :
      ∀ (x : Nat) (xs : List Nat),
        elementary (x::xs) 0 = elementary xs 0 := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.elmConsZero
  have elmConsSucc :
      ∀ (x : Nat) (xs : List Nat) (k : Nat),
        elementary (x::xs) (k+1) = elementary xs (k+1) + x * elementary xs k := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.elmConsSucc
  have past :
      ∀ (xs : List Nat) (k : Nat) (h : xs.length<k),
        elementary xs k=0 := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.past
  have result (xs : List Nat) : elementary xs xs.length=xs.prod := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [elmNilZero, elmNilSucc, elmConsZero, elmConsSucc,past xs (xs.length+1) (by omega),ih]
  exact @result

theorem adjacent :
    let elementary (xs : List Nat) (k : Nat) : Nat :=
      List.rec (motive := fun _ => Nat → Nat)
        (fun j => match j with | 0 => 1 | _+1 => 0)
        (fun x _ prev j => match j with
          | 0 => prev 0
          | k+1 => prev (k+1) + x * prev k) xs k
    ∀ (M : Nat) (xs : List Nat) (bound : ∀ a ∈ xs, M ≤ a) (k : Nat)
        (room : k<xs.length),
      M*elementary xs k ≤ (k+1)*elementary xs (k+1) := by
  classical
  let elementary (xs : List Nat) (k : Nat) : Nat :=
    List.rec (motive := fun _ => Nat → Nat)
      (fun j => match j with | 0 => 1 | _+1 => 0)
      (fun x _ prev j => match j with
        | 0 => prev 0
        | k+1 => prev (k+1) + x * prev k) xs k
  have elmNilZero :
      elementary [] 0 = 1 := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.elmNilZero
  have elmNilSucc :
      ∀ (k : Nat),
        elementary [] (k+1) = 0 := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.elmNilSucc
  have elmConsZero :
      ∀ (x : Nat) (xs : List Nat),
        elementary (x::xs) 0 = elementary xs 0 := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.elmConsZero
  have elmConsSucc :
      ∀ (x : Nat) (xs : List Nat) (k : Nat),
        elementary (x::xs) (k+1) = elementary xs (k+1) + x * elementary xs k := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.elmConsSucc
  have constant :
      ∀ (xs : List Nat),
        elementary xs 0=1 := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.constant
  have result (M : Nat) (xs : List Nat) (bound : ∀ a ∈ xs, M ≤ a) (k : Nat)
      (room : k<xs.length) : M*elementary xs k ≤ (k+1)*elementary xs (k+1) := by
    induction xs generalizing k with
    | nil => simp at room
    | cons x xs ih =>
      have hx := bound x (by simp)
      have tail : ∀ a ∈ xs,M ≤ a := fun a h => bound a (List.mem_cons_of_mem _ h)
      cases k with
      | zero =>
        simp [constant,elmNilZero, elmNilSucc, elmConsZero, elmConsSucc]
        omega
      | succ k =>
        have prev := ih tail k (by simp at room;omega)
        have first := Nat.mul_le_mul_right (elementary xs (k+1)) hx
        have second := Nat.mul_le_mul_left x prev
        have pair := Nat.add_le_add first second
        calc
          M*elementary (x::xs) (k+1) ≤ (k+1+1)*(x*elementary xs (k+1)) := by
            simpa only [elmNilZero, elmNilSucc, elmConsZero, elmConsSucc,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one,
              Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using pair
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  exact @result

theorem risingZero :
    let rising (d k : Nat) : Nat := Nat.rec 1 (fun j prev => prev * (d+j)) k
    ∀ (d : Nat),
      rising d 0 = 1 := by
  classical
  let rising (d k : Nat) : Nat := Nat.rec 1 (fun j prev => prev * (d+j)) k
  have result (d : Nat) : rising d 0 = 1 := rfl
  exact @result

theorem risingSucc :
    let rising (d k : Nat) : Nat := Nat.rec 1 (fun j prev => prev * (d+j)) k
    ∀ (d k : Nat),
      rising d (k+1) = rising d k * (d+k) := by
  classical
  let rising (d k : Nat) : Nat := Nat.rec 1 (fun j prev => prev * (d+j)) k
  have result (d k : Nat) : rising d (k+1) = rising d k * (d+k) := rfl
  exact @result

theorem nextTerm :
    let elementary (xs : List Nat) (k : Nat) : Nat :=
      List.rec (motive := fun _ => Nat → Nat)
        (fun j => match j with | 0 => 1 | _+1 => 0)
        (fun x _ prev j => match j with
          | 0 => prev 0
          | k+1 => prev (k+1) + x * prev k) xs k
    let rising (d k : Nat) : Nat := Nat.rec 1 (fun j prev => prev * (d+j)) k
    let term (d : Nat) (xs : List Nat) (k : Nat) := rising d k * elementary xs k
    ∀ (d M : Nat) (hd : 0<d) (xs : List Nat) (h : ∀ a ∈ xs,M ≤ a) (k : Nat)
        (hk : k<xs.length),
      M*term d xs k ≤ term d xs (k+1) := by
  classical
  let elementary (xs : List Nat) (k : Nat) : Nat :=
    List.rec (motive := fun _ => Nat → Nat)
      (fun j => match j with | 0 => 1 | _+1 => 0)
      (fun x _ prev j => match j with
        | 0 => prev 0
        | k+1 => prev (k+1) + x * prev k) xs k
  let rising (d k : Nat) : Nat := Nat.rec 1 (fun j prev => prev * (d+j)) k
  let term (d : Nat) (xs : List Nat) (k : Nat) := rising d k * elementary xs k
  have adjacent :
      ∀ (M : Nat) (xs : List Nat) (bound : ∀ a ∈ xs, M ≤ a) (k : Nat)
          (room : k<xs.length),
        M*elementary xs k ≤ (k+1)*elementary xs (k+1) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.adjacent
  have risingZero :
      ∀ (d : Nat),
        rising d 0 = 1 := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.risingZero
  have risingSucc :
      ∀ (d k : Nat),
        rising d (k+1) = rising d k * (d+k) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.risingSucc
  have result (d M : Nat) (hd : 0<d) (xs : List Nat) (h : ∀ a ∈ xs,M ≤ a) (k : Nat)
      (hk : k<xs.length) : M*term d xs k ≤ term d xs (k+1) := by
    have a := adjacent M xs h k hk
    have b := Nat.mul_le_mul_right (elementary xs (k+1)) (show k+1 ≤ d+k by omega)
    have c := Nat.mul_le_mul_left (rising d k) (Nat.le_trans a b)
    simpa only [term,risingZero, risingSucc,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using c
  exact @result

theorem prefixZero :
    let prefixSum (f : Nat → Nat) (n : Nat) : Nat :=
      Nat.rec (f 0) (fun j prev => prev + f (j+1)) n
    ∀ (f : Nat → Nat),
      prefixSum f 0 = f 0 := by
  classical
  let prefixSum (f : Nat → Nat) (n : Nat) : Nat :=
    Nat.rec (f 0) (fun j prev => prev + f (j+1)) n
  have result (f : Nat → Nat) : prefixSum f 0 = f 0 := rfl
  exact @result

theorem prefixSucc :
    let prefixSum (f : Nat → Nat) (n : Nat) : Nat :=
      Nat.rec (f 0) (fun j prev => prev + f (j+1)) n
    ∀ (f : Nat → Nat) (j : Nat),
      prefixSum f (j+1) = prefixSum f j + f (j+1) := by
  classical
  let prefixSum (f : Nat → Nat) (n : Nat) : Nat :=
    Nat.rec (f 0) (fun j prev => prev + f (j+1)) n
  have result (f : Nat → Nat) (j : Nat) : prefixSum f (j+1) = prefixSum f j + f (j+1) := rfl
  exact @result

theorem geometric :
    let prefixSum (f : Nat → Nat) (n : Nat) : Nat :=
      Nat.rec (f 0) (fun j prev => prev + f (j+1)) n
    ∀ (f : Nat → Nat) (M : Nat) (hM : 0<M) (h0 : 0<f 0) (s : Nat)
        (h : ∀ k,s>k → M*f k ≤ f (k+1)),
      (M-1)*prefixSum f s < M*f s := by
  classical
  let prefixSum (f : Nat → Nat) (n : Nat) : Nat :=
    Nat.rec (f 0) (fun j prev => prev + f (j+1)) n
  have prefixZero :
      ∀ (f : Nat → Nat),
        prefixSum f 0 = f 0 := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.prefixZero
  have prefixSucc :
      ∀ (f : Nat → Nat) (j : Nat),
        prefixSum f (j+1) = prefixSum f j + f (j+1) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.prefixSucc
  have result (f : Nat → Nat) (M : Nat) (hM : 0<M) (h0 : 0<f 0) (s : Nat)
      (h : ∀ k,s>k → M*f k ≤ f (k+1)) : (M-1)*prefixSum f s < M*f s := by
    induction s with
    | zero => exact (Nat.mul_lt_mul_right h0).2 (by omega)
    | succ s ih =>
      have e := ih (fun k hk => h k (by omega))
      have step := h s (by omega)
      have strict := Nat.add_lt_add_right (Nat.lt_of_lt_of_le e step) ((M-1)*f (s+1))
      have eq : f (s+1)+(M-1)*f (s+1)=M*f (s+1) := by
        have eq := Nat.add_mul 1 (M-1) (f (s+1))
        rw [Nat.one_mul,show 1+(M-1)=M by omega] at eq
        exact eq.symm
      rw [eq] at strict
      simpa only [prefixZero, prefixSucc,Nat.mul_add] using strict
  exact @result

theorem leadingBound :
    let elementary (xs : List Nat) (k : Nat) : Nat :=
      List.rec (motive := fun _ => Nat → Nat)
        (fun j => match j with | 0 => 1 | _+1 => 0)
        (fun x _ prev j => match j with
          | 0 => prev 0
          | k+1 => prev (k+1) + x * prev k) xs k
    let rising (d k : Nat) : Nat := Nat.rec 1 (fun j prev => prev * (d+j)) k
    let term (d : Nat) (xs : List Nat) (k : Nat) := rising d k * elementary xs k
    let prefixSum (f : Nat → Nat) (n : Nat) : Nat :=
      Nat.rec (f 0) (fun j prev => prev + f (j+1)) n
    ∀ (d M : Nat) (hd : 0<d) (hM : 0<M) (xs : List Nat)
        (h : ∀ a ∈ xs,M ≤ a),
      (M-1)*prefixSum (term d xs) xs.length < M*(rising d xs.length * xs.prod) := by
  classical
  let elementary (xs : List Nat) (k : Nat) : Nat :=
    List.rec (motive := fun _ => Nat → Nat)
      (fun j => match j with | 0 => 1 | _+1 => 0)
      (fun x _ prev j => match j with
        | 0 => prev 0
        | k+1 => prev (k+1) + x * prev k) xs k
  let rising (d k : Nat) : Nat := Nat.rec 1 (fun j prev => prev * (d+j)) k
  let term (d : Nat) (xs : List Nat) (k : Nat) := rising d k * elementary xs k
  let prefixSum (f : Nat → Nat) (n : Nat) : Nat :=
    Nat.rec (f 0) (fun j prev => prev + f (j+1)) n
  have constant :
      ∀ (xs : List Nat),
        elementary xs 0=1 := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.constant
  have top :
      ∀ (xs : List Nat),
        elementary xs xs.length=xs.prod := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.top
  have risingZero :
      ∀ (d : Nat),
        rising d 0 = 1 := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.risingZero
  have risingSucc :
      ∀ (d k : Nat),
        rising d (k+1) = rising d k * (d+k) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.risingSucc
  have nextTerm :
      ∀ (d M : Nat) (hd : 0<d) (xs : List Nat) (h : ∀ a ∈ xs,M ≤ a) (k : Nat)
          (hk : k<xs.length),
        M*term d xs k ≤ term d xs (k+1) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.nextTerm
  have geometric :
      ∀ (f : Nat → Nat) (M : Nat) (hM : 0<M) (h0 : 0<f 0) (s : Nat)
          (h : ∀ k,s>k → M*f k ≤ f (k+1)),
        (M-1)*prefixSum f s < M*f s := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.geometric
  have result (d M : Nat) (hd : 0<d) (hM : 0<M) (xs : List Nat)
      (h : ∀ a ∈ xs,M ≤ a) :
      (M-1)*prefixSum (term d xs) xs.length < M*(rising d xs.length * xs.prod) := by
    have g := geometric (term d xs) M hM (by simp [term,risingZero, risingSucc,constant]) xs.length (nextTerm d M hd xs h)
    simpa only [term,top] using g
  exact @result

theorem rising_shift :
    let rising (d k : Nat) : Nat := Nat.rec 1 (fun j prev => prev * (d+j)) k
    ∀ (d k : Nat),
      rising d (k+1) = d*rising (d+1) k := by
  classical
  let rising (d k : Nat) : Nat := Nat.rec 1 (fun j prev => prev * (d+j)) k
  have risingZero :
      ∀ (d : Nat),
        rising d 0 = 1 := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.risingZero
  have risingSucc :
      ∀ (d k : Nat),
        rising d (k+1) = rising d k * (d+k) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.risingSucc
  have result (d k : Nat) : rising d (k+1) = d*rising (d+1) k := by
    induction k with
    | zero => simp [risingZero, risingSucc]
    | succ k ih =>
      change rising d (k+1)*(d+(k+1))=d*(rising (d+1) k*(d+1+k))
      rw [ih,show d+(k+1)=d+1+k by omega,Nat.mul_assoc]
  exact @result

theorem insertTerm :
    let elementary (xs : List Nat) (k : Nat) : Nat :=
      List.rec (motive := fun _ => Nat → Nat)
        (fun j => match j with | 0 => 1 | _+1 => 0)
        (fun x _ prev j => match j with
          | 0 => prev 0
          | k+1 => prev (k+1) + x * prev k) xs k
    let rising (d k : Nat) : Nat := Nat.rec 1 (fun j prev => prev * (d+j)) k
    let term (d : Nat) (xs : List Nat) (k : Nat) := rising d k * elementary xs k
    ∀ (d x k : Nat) (xs : List Nat),
      term d (x::xs) (k+1) =
        term d xs (k+1) + (d*x)*term (d+1) xs k := by
  classical
  let elementary (xs : List Nat) (k : Nat) : Nat :=
    List.rec (motive := fun _ => Nat → Nat)
      (fun j => match j with | 0 => 1 | _+1 => 0)
      (fun x _ prev j => match j with
        | 0 => prev 0
        | k+1 => prev (k+1) + x * prev k) xs k
  let rising (d k : Nat) : Nat := Nat.rec 1 (fun j prev => prev * (d+j)) k
  let term (d : Nat) (xs : List Nat) (k : Nat) := rising d k * elementary xs k
  have elmConsSucc :
      ∀ (x : Nat) (xs : List Nat) (k : Nat),
        elementary (x::xs) (k+1) = elementary xs (k+1) + x * elementary xs k := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.elmConsSucc
  have rising_shift :
      ∀ (d k : Nat),
        rising d (k+1) = d*rising (d+1) k := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.rising_shift
  have result (d x k : Nat) (xs : List Nat) : term d (x::xs) (k+1) =
      term d xs (k+1) + (d*x)*term (d+1) xs k := by
    unfold term
    rw [elmConsSucc,Nat.mul_add,rising_shift]
    ac_rfl
  exact @result

theorem insertPrefix :
    let elementary (xs : List Nat) (k : Nat) : Nat :=
      List.rec (motive := fun _ => Nat → Nat)
        (fun j => match j with | 0 => 1 | _+1 => 0)
        (fun x _ prev j => match j with
          | 0 => prev 0
          | k+1 => prev (k+1) + x * prev k) xs k
    let rising (d k : Nat) : Nat := Nat.rec 1 (fun j prev => prev * (d+j)) k
    let term (d : Nat) (xs : List Nat) (k : Nat) := rising d k * elementary xs k
    let prefixSum (f : Nat → Nat) (n : Nat) : Nat :=
      Nat.rec (f 0) (fun j prev => prev + f (j+1)) n
    ∀ (d x : Nat) (xs : List Nat) (n : Nat),
      prefixSum (term d (x::xs)) (n+1) = prefixSum (term d xs) (n+1) +
          (d*x)*prefixSum (term (d+1) xs) n := by
  classical
  let elementary (xs : List Nat) (k : Nat) : Nat :=
    List.rec (motive := fun _ => Nat → Nat)
      (fun j => match j with | 0 => 1 | _+1 => 0)
      (fun x _ prev j => match j with
        | 0 => prev 0
        | k+1 => prev (k+1) + x * prev k) xs k
  let rising (d k : Nat) : Nat := Nat.rec 1 (fun j prev => prev * (d+j)) k
  let term (d : Nat) (xs : List Nat) (k : Nat) := rising d k * elementary xs k
  let prefixSum (f : Nat → Nat) (n : Nat) : Nat :=
    Nat.rec (f 0) (fun j prev => prev + f (j+1)) n
  have constant :
      ∀ (xs : List Nat),
        elementary xs 0=1 := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.constant
  have risingZero :
      ∀ (d : Nat),
        rising d 0 = 1 := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.risingZero
  have risingSucc :
      ∀ (d k : Nat),
        rising d (k+1) = rising d k * (d+k) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.risingSucc
  have prefixSucc :
      ∀ (f : Nat → Nat) (j : Nat),
        prefixSum f (j+1) = prefixSum f j + f (j+1) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.prefixSucc
  have insertTerm :
      ∀ (d x k : Nat) (xs : List Nat),
        term d (x::xs) (k+1) =
          term d xs (k+1) + (d*x)*term (d+1) xs k := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.insertTerm
  have result (d x : Nat) (xs : List Nat) (n : Nat) :
      prefixSum (term d (x::xs)) (n+1) = prefixSum (term d xs) (n+1) +
        (d*x)*prefixSum (term (d+1) xs) n := by
    induction n with
    | zero =>
      change term d (x::xs) 0 + term d (x::xs) (0+1) =
        (term d xs 0 + term d xs (0+1)) + d*x*term (d+1) xs 0
      rw [insertTerm d x 0 xs]
      simp only [term,risingZero, risingSucc,constant,Nat.mul_one,Nat.add_assoc]
    | succ n ih =>
      change prefixSum (term d (x::xs)) (n+1) + term d (x::xs) (n+1+1) = _
      calc
        _ = (prefixSum (term d xs) (n+1) + d*x*prefixSum (term (d+1) xs) n) +
            (term d xs (n+1+1) + d*x*term (d+1) xs (n+1)) :=
          congrArg₂ Nat.add ih (insertTerm d x (n+1) xs)
        _ = _ := by simp only [prefixSucc, Nat.mul_add]; ac_rfl
  exact @result

theorem momentNil :
    let moment (d : Nat) (xs : List Nat) : Nat :=
      List.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
        (fun x _ prev j => prev j + j*x*prev (j+1)) xs d
    ∀ (d : Nat),
      moment d [] = 1 := by
  classical
  let moment (d : Nat) (xs : List Nat) : Nat :=
    List.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
      (fun x _ prev j => prev j + j*x*prev (j+1)) xs d
  have result (d : Nat) : moment d [] = 1 := rfl
  exact @result

theorem momentCons :
    let moment (d : Nat) (xs : List Nat) : Nat :=
      List.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
        (fun x _ prev j => prev j + j*x*prev (j+1)) xs d
    ∀ (d x : Nat) (xs : List Nat),
      moment d (x::xs) = moment d xs + d*x*moment (d+1) xs := by
  classical
  let moment (d : Nat) (xs : List Nat) : Nat :=
    List.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
      (fun x _ prev j => prev j + j*x*prev (j+1)) xs d
  have result (d x : Nat) (xs : List Nat) :
      moment d (x::xs) = moment d xs + d*x*moment (d+1) xs := rfl
  exact @result

theorem moment_eq :
    let elementary (xs : List Nat) (k : Nat) : Nat :=
      List.rec (motive := fun _ => Nat → Nat)
        (fun j => match j with | 0 => 1 | _+1 => 0)
        (fun x _ prev j => match j with
          | 0 => prev 0
          | k+1 => prev (k+1) + x * prev k) xs k
    let rising (d k : Nat) : Nat := Nat.rec 1 (fun j prev => prev * (d+j)) k
    let term (d : Nat) (xs : List Nat) (k : Nat) := rising d k * elementary xs k
    let prefixSum (f : Nat → Nat) (n : Nat) : Nat :=
      Nat.rec (f 0) (fun j prev => prev + f (j+1)) n
    let moment (d : Nat) (xs : List Nat) : Nat :=
      List.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
        (fun x _ prev j => prev j + j*x*prev (j+1)) xs d
    ∀ (xs : List Nat) (d : Nat),
      moment d xs = prefixSum (term d xs) xs.length := by
  classical
  let elementary (xs : List Nat) (k : Nat) : Nat :=
    List.rec (motive := fun _ => Nat → Nat)
      (fun j => match j with | 0 => 1 | _+1 => 0)
      (fun x _ prev j => match j with
        | 0 => prev 0
        | k+1 => prev (k+1) + x * prev k) xs k
  let rising (d k : Nat) : Nat := Nat.rec 1 (fun j prev => prev * (d+j)) k
  let term (d : Nat) (xs : List Nat) (k : Nat) := rising d k * elementary xs k
  let prefixSum (f : Nat → Nat) (n : Nat) : Nat :=
    Nat.rec (f 0) (fun j prev => prev + f (j+1)) n
  let moment (d : Nat) (xs : List Nat) : Nat :=
    List.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
      (fun x _ prev j => prev j + j*x*prev (j+1)) xs d
  have past :
      ∀ (xs : List Nat) (k : Nat) (h : xs.length<k),
        elementary xs k=0 := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.past
  have prefixZero :
      ∀ (f : Nat → Nat),
        prefixSum f 0 = f 0 := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.prefixZero
  have prefixSucc :
      ∀ (f : Nat → Nat) (j : Nat),
        prefixSum f (j+1) = prefixSum f j + f (j+1) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.prefixSucc
  have insertPrefix :
      ∀ (d x : Nat) (xs : List Nat) (n : Nat),
        prefixSum (term d (x::xs)) (n+1) = prefixSum (term d xs) (n+1) +
            (d*x)*prefixSum (term (d+1) xs) n := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.insertPrefix
  have momentCons :
      ∀ (d x : Nat) (xs : List Nat),
        moment d (x::xs) = moment d xs + d*x*moment (d+1) xs := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.momentCons
  have result (xs : List Nat) (d : Nat) :
      moment d xs = prefixSum (term d xs) xs.length := by
    induction xs generalizing d with
    | nil => rfl
    | cons x xs ih =>
      rw [momentCons,ih d,ih (d+1)]
      rw [List.length_cons,insertPrefix]
      simp only [prefixZero, prefixSucc,term,past xs (xs.length+1) (by omega),Nat.mul_zero,Nat.add_zero]
  exact @result

theorem twoSided :
    let rising (d k : Nat) : Nat := Nat.rec 1 (fun j prev => prev * (d+j)) k
    let moment (d : Nat) (xs : List Nat) : Nat :=
      List.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
        (fun x _ prev j => prev j + j*x*prev (j+1)) xs d
    ∀ (d M : Nat) (hd : 0<d) (hM : 0<M) (xs : List Nat)
        (h : ∀ a ∈ xs,M ≤ a),
      rising d xs.length * xs.prod ≤ moment d xs ∧
        (M-1)*moment d xs < M*(rising d xs.length * xs.prod) := by
  classical
  let elementary (xs : List Nat) (k : Nat) : Nat :=
    List.rec (motive := fun _ => Nat → Nat)
      (fun j => match j with | 0 => 1 | _+1 => 0)
      (fun x _ prev j => match j with
        | 0 => prev 0
        | k+1 => prev (k+1) + x * prev k) xs k
  let rising (d k : Nat) : Nat := Nat.rec 1 (fun j prev => prev * (d+j)) k
  let term (d : Nat) (xs : List Nat) (k : Nat) := rising d k * elementary xs k
  let prefixSum (f : Nat → Nat) (n : Nat) : Nat :=
    Nat.rec (f 0) (fun j prev => prev + f (j+1)) n
  let moment (d : Nat) (xs : List Nat) : Nat :=
    List.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
      (fun x _ prev j => prev j + j*x*prev (j+1)) xs d
  have top :
      ∀ (xs : List Nat),
        elementary xs xs.length=xs.prod := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.top
  have leadingBound :
      ∀ (d M : Nat) (hd : 0<d) (hM : 0<M) (xs : List Nat)
          (h : ∀ a ∈ xs,M ≤ a),
        (M-1)*prefixSum (term d xs) xs.length < M*(rising d xs.length * xs.prod) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.leadingBound
  have moment_eq :
      ∀ (xs : List Nat) (d : Nat),
        moment d xs = prefixSum (term d xs) xs.length := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.moment_eq
  have result (d M : Nat) (hd : 0<d) (hM : 0<M) (xs : List Nat)
      (h : ∀ a ∈ xs,M ≤ a) :
      rising d xs.length * xs.prod ≤ moment d xs ∧
      (M-1)*moment d xs < M*(rising d xs.length * xs.prod) := by
    rw [moment_eq]
    constructor
    · have bound (f : Nat → Nat) (n : Nat) : f n ≤ prefixSum f n := by
        cases n with
        | zero => exact Nat.le_refl _
        | succ k => exact Nat.le_add_left _ _
      simpa only [term,top] using bound (term d xs) xs.length
    · exact leadingBound d M hd hM xs h
  exact @result

theorem runZero :
    let run (s n : Nat) : List Nat :=
      Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
        (fun _ prev j => j :: prev (j+1)) n s
    ∀ (s : Nat),
      run s 0 = [] := by
  classical
  let run (s n : Nat) : List Nat :=
    Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
      (fun _ prev j => j :: prev (j+1)) n s
  have result (s : Nat) : run s 0 = [] := rfl
  exact @result

theorem runSucc :
    let run (s n : Nat) : List Nat :=
      Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
        (fun _ prev j => j :: prev (j+1)) n s
    ∀ (s n : Nat),
      run s (n+1) = s :: run (s+1) n := by
  classical
  let run (s n : Nat) : List Nat :=
    Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
      (fun _ prev j => j :: prev (j+1)) n s
  have result (s n : Nat) : run s (n+1) = s :: run (s+1) n := rfl
  exact @result

theorem imageZero :
    let run (s n : Nat) : List Nat :=
      Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
        (fun _ prev j => j :: prev (j+1)) n s
    let image (s n : Nat) : List Nat :=
      match n with
      | 0 => []
      | 1 => [s,s+1]
      | n+2 => s :: (run (s+2) n ++ [s+n+3])
    ∀ (s : Nat),
      image s 0 = [] := by
  classical
  let run (s n : Nat) : List Nat :=
    Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
      (fun _ prev j => j :: prev (j+1)) n s
  let image (s n : Nat) : List Nat :=
    match n with
    | 0 => []
    | 1 => [s,s+1]
    | n+2 => s :: (run (s+2) n ++ [s+n+3])
  have result (s : Nat) : image s 0 = [] := rfl
  exact @result

theorem imageOne :
    let run (s n : Nat) : List Nat :=
      Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
        (fun _ prev j => j :: prev (j+1)) n s
    let image (s n : Nat) : List Nat :=
      match n with
      | 0 => []
      | 1 => [s,s+1]
      | n+2 => s :: (run (s+2) n ++ [s+n+3])
    ∀ (s : Nat),
      image s 1 = [s,s+1] := by
  classical
  let run (s n : Nat) : List Nat :=
    Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
      (fun _ prev j => j :: prev (j+1)) n s
  let image (s n : Nat) : List Nat :=
    match n with
    | 0 => []
    | 1 => [s,s+1]
    | n+2 => s :: (run (s+2) n ++ [s+n+3])
  have result (s : Nat) : image s 1 = [s,s+1] := rfl
  exact @result

theorem imageTwo :
    let run (s n : Nat) : List Nat :=
      Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
        (fun _ prev j => j :: prev (j+1)) n s
    let image (s n : Nat) : List Nat :=
      match n with
      | 0 => []
      | 1 => [s,s+1]
      | n+2 => s :: (run (s+2) n ++ [s+n+3])
    ∀ (s n : Nat),
      image s (n+2) = s :: (run (s+2) n ++ [s+n+3]) := by
  classical
  let run (s n : Nat) : List Nat :=
    Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
      (fun _ prev j => j :: prev (j+1)) n s
  let image (s n : Nat) : List Nat :=
    match n with
    | 0 => []
    | 1 => [s,s+1]
    | n+2 => s :: (run (s+2) n ++ [s+n+3])
  have result (s n : Nat) : image s (n+2) = s :: (run (s+2) n ++ [s+n+3]) := rfl
  exact @result

theorem mask_nil :
    let mask (xs : List Nat) := (xs.map (fun e => 2^e)).sum
    mask [] = 0 := by
  classical
  let mask (xs : List Nat) := (xs.map (fun e => 2^e)).sum
  have result : mask [] = 0 := rfl
  exact @result

theorem mask_cons :
    let mask (xs : List Nat) := (xs.map (fun e => 2^e)).sum
    ∀ (s : Nat) (xs : List Nat),
      mask (s::xs) = 2^s+mask xs := by
  classical
  let mask (xs : List Nat) := (xs.map (fun e => 2^e)).sum
  have result (s : Nat) (xs : List Nat) :
      mask (s::xs) = 2^s+mask xs := rfl
  exact @result

theorem mask_append :
    let mask (xs : List Nat) := (xs.map (fun e => 2^e)).sum
    ∀ (xs ys : List Nat),
      mask (xs++ys) = mask xs+mask ys := by
  classical
  let mask (xs : List Nat) := (xs.map (fun e => 2^e)).sum
  have result (xs ys : List Nat) : mask (xs++ys) = mask xs+mask ys := by
    simp [mask,List.sum_append]
  exact @result

theorem mask_interval :
    let run (s n : Nat) : List Nat :=
      Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
        (fun _ prev j => j :: prev (j+1)) n s
    let mask (xs : List Nat) := (xs.map (fun e => 2^e)).sum
    ∀ (s n : Nat),
      mask (run s n) + 2^s = 2^(s+n) := by
  classical
  let run (s n : Nat) : List Nat :=
    Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
      (fun _ prev j => j :: prev (j+1)) n s
  let mask (xs : List Nat) := (xs.map (fun e => 2^e)).sum
  have runZero :
      ∀ (s : Nat),
        run s 0 = [] := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.runZero
  have runSucc :
      ∀ (s n : Nat),
        run s (n+1) = s :: run (s+1) n := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.runSucc
  have mask_nil :
      mask [] = 0 := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.mask_nil
  have mask_cons :
      ∀ (s : Nat) (xs : List Nat),
        mask (s::xs) = 2^s+mask xs := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.mask_cons
  have result (s n : Nat) : mask (run s n) + 2^s = 2^(s+n) := by
    induction n generalizing s with
    | zero =>
      calc
        mask (run s 0) + 2^s = 0 + 2^s :=
          congrArg (fun t : Nat => t + 2^s) ((congrArg mask (runZero s)).trans mask_nil)
        _ = 2^(s+0) := Nat.zero_add _
    | succ n ih =>
      have h := ih (s+1)
      rw [show s+1+n=s+(n+1) by omega, Nat.pow_succ 2 s] at h
      rw [runSucc, mask_cons]
      omega
  exact @result

theorem triple_mask :
    let run (s n : Nat) : List Nat :=
      Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
        (fun _ prev j => j :: prev (j+1)) n s
    let image (s n : Nat) : List Nat :=
      match n with
      | 0 => []
      | 1 => [s,s+1]
      | n+2 => s :: (run (s+2) n ++ [s+n+3])
    let mask (xs : List Nat) := (xs.map (fun e => 2^e)).sum
    ∀ (s n : Nat),
      mask (image s n) = 3*mask (run s n) := by
  classical
  let run (s n : Nat) : List Nat :=
    Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
      (fun _ prev j => j :: prev (j+1)) n s
  let image (s n : Nat) : List Nat :=
    match n with
    | 0 => []
    | 1 => [s,s+1]
    | n+2 => s :: (run (s+2) n ++ [s+n+3])
  let mask (xs : List Nat) := (xs.map (fun e => 2^e)).sum
  have runZero :
      ∀ (s : Nat),
        run s 0 = [] := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.runZero
  have runSucc :
      ∀ (s n : Nat),
        run s (n+1) = s :: run (s+1) n := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.runSucc
  have imageZero :
      ∀ (s : Nat),
        image s 0 = [] := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.imageZero
  have imageOne :
      ∀ (s : Nat),
        image s 1 = [s,s+1] := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.imageOne
  have imageTwo :
      ∀ (s n : Nat),
        image s (n+2) = s :: (run (s+2) n ++ [s+n+3]) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.imageTwo
  have mask_append :
      ∀ (xs ys : List Nat),
        mask (xs++ys) = mask xs+mask ys := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.mask_append
  have mask_interval :
      ∀ (s n : Nat),
        mask (run s n) + 2^s = 2^(s+n) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.mask_interval
  have result (s n : Nat) : mask (image s n) = 3*mask (run s n) := by
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => simp [imageZero, imageOne, imageTwo,runZero, runSucc,mask,Nat.pow_succ]; omega
      | succ n =>
        have h := mask_interval (s+2) n
        rw [show s+2+n=s+n+2 by omega] at h
        have hs : 2^(s+2)=4*2^s := by rw [Nat.pow_succ,Nat.pow_succ];omega
        rw [hs] at h
        have he : 2^(s+n+3)=2*2^(s+n+2) := by rw [Nat.pow_succ];omega
        have src : mask (run s (n+1+1)) = 2^s+(2^(s+1)+mask (run (s+2) n)) := rfl
        have dst : mask (image s (n+1+1)) = 2^s+(mask (run (s+2) n)+2^(s+n+3)) := by
          change 2^s+mask (run (s+2) n ++ [s+n+3]) = _
          exact congrArg (fun z : Nat => 2^s+z) (mask_append (run (s+2) n) [s+n+3])
        rw [src, dst, he, Nat.pow_succ 2 s]
        omega
  exact @result

theorem run_length :
    let run (s n : Nat) : List Nat :=
      Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
        (fun _ prev j => j :: prev (j+1)) n s
    ∀ (s n : Nat),
      (run s n).length=n := by
  classical
  let run (s n : Nat) : List Nat :=
    Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
      (fun _ prev j => j :: prev (j+1)) n s
  have runZero :
      ∀ (s : Nat),
        run s 0 = [] := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.runZero
  have runSucc :
      ∀ (s n : Nat),
        run s (n+1) = s :: run (s+1) n := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.runSucc
  have result (s n : Nat) : (run s n).length=n := by
    induction n generalizing s with
    | zero => rfl
    | succ n ih => simp [runZero, runSucc,ih]
  exact @result

theorem image_factors :
    let run (s n : Nat) : List Nat :=
      Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
        (fun _ prev j => j :: prev (j+1)) n s
    let image (s n : Nat) : List Nat :=
      match n with
      | 0 => []
      | 1 => [s,s+1]
      | n+2 => s :: (run (s+2) n ++ [s+n+3])
    ∀ (s n : Nat),
      n ≤ (image s n).length ∧ (run s n).sum+n ≤ (image s n).sum := by
  classical
  let run (s n : Nat) : List Nat :=
    Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
      (fun _ prev j => j :: prev (j+1)) n s
  let image (s n : Nat) : List Nat :=
    match n with
    | 0 => []
    | 1 => [s,s+1]
    | n+2 => s :: (run (s+2) n ++ [s+n+3])
  have runZero :
      ∀ (s : Nat),
        run s 0 = [] := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.runZero
  have runSucc :
      ∀ (s n : Nat),
        run s (n+1) = s :: run (s+1) n := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.runSucc
  have imageZero :
      ∀ (s : Nat),
        image s 0 = [] := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.imageZero
  have imageOne :
      ∀ (s : Nat),
        image s 1 = [s,s+1] := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.imageOne
  have imageTwo :
      ∀ (s n : Nat),
        image s (n+2) = s :: (run (s+2) n ++ [s+n+3]) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.imageTwo
  have run_length :
      ∀ (s n : Nat),
        (run s n).length=n := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.run_length
  have result (s n : Nat) :
      n ≤ (image s n).length ∧ (run s n).sum+n ≤ (image s n).sum := by
    cases n with
    | zero => simp [imageZero, imageOne, imageTwo,runZero, runSucc]
    | succ n =>
      cases n with
      | zero => simp [runZero, runSucc,imageZero, imageOne, imageTwo,run_length]
      | succ n =>
        simp [runZero, runSucc,imageZero, imageOne, imageTwo,List.sum_append, show s+1+1=s+2 by omega]
        have exact_length := run_length (s+2) n
        omega
  exact @result

theorem all_runs :
    let run (s n : Nat) : List Nat :=
      Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
        (fun _ prev j => j :: prev (j+1)) n s
    let image (s n : Nat) : List Nat :=
      match n with
      | 0 => []
      | 1 => [s,s+1]
      | n+2 => s :: (run (s+2) n ++ [s+n+3])
    let mask (xs : List Nat) := (xs.map (fun e => 2^e)).sum
    let source (rs : List (Nat × Nat)) := rs.flatMap (fun p => run p.1 p.2)
    let expanded (rs : List (Nat × Nat)) := rs.flatMap (fun p => image p.1 p.2)
    ∀ (rs : List (Nat × Nat)),
      mask (expanded rs)=3*mask (source rs) ∧
        (source rs).length ≤ (expanded rs).length ∧
        (source rs).sum+(source rs).length ≤ (expanded rs).sum := by
  classical
  let run (s n : Nat) : List Nat :=
    Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
      (fun _ prev j => j :: prev (j+1)) n s
  let image (s n : Nat) : List Nat :=
    match n with
    | 0 => []
    | 1 => [s,s+1]
    | n+2 => s :: (run (s+2) n ++ [s+n+3])
  let mask (xs : List Nat) := (xs.map (fun e => 2^e)).sum
  let source (rs : List (Nat × Nat)) := rs.flatMap (fun p => run p.1 p.2)
  let expanded (rs : List (Nat × Nat)) := rs.flatMap (fun p => image p.1 p.2)
  have mask_append :
      ∀ (xs ys : List Nat),
        mask (xs++ys) = mask xs+mask ys := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.mask_append
  have triple_mask :
      ∀ (s n : Nat),
        mask (image s n) = 3*mask (run s n) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.triple_mask
  have run_length :
      ∀ (s n : Nat),
        (run s n).length=n := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.run_length
  have image_factors :
      ∀ (s n : Nat),
        n ≤ (image s n).length ∧ (run s n).sum+n ≤ (image s n).sum := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.image_factors
  have result (rs : List (Nat × Nat)) :
      mask (expanded rs)=3*mask (source rs) ∧
      (source rs).length ≤ (expanded rs).length ∧
      (source rs).sum+(source rs).length ≤ (expanded rs).sum := by
    induction rs with
    | nil => decide
    | cons r t ih =>
      obtain ⟨s,n⟩ := r
      obtain ⟨im,ic,ie⟩ := ih
      obtain ⟨hc,he⟩ := image_factors s n
      have hm := triple_mask s n
      have hs : source ((s,n)::t) = run s n ++ source t := rfl
      have hi : expanded ((s,n)::t) = image s n ++ expanded t := rfl
      have first := mask_append (image s n) (expanded t)
      have second := mask_append (run s n) (source t)
      have len := run_length s n
      rw [hs, hi]
      simp only [List.length_append, List.sum_append]
      omega
  exact @result

theorem mem_run :
    let run (s n : Nat) : List Nat :=
      Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
        (fun _ prev j => j :: prev (j+1)) n s
    ∀ (s n j : Nat),
      j ∈ run s n ↔ s ≤ j ∧ j<s+n := by
  classical
  let run (s n : Nat) : List Nat :=
    Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
      (fun _ prev j => j :: prev (j+1)) n s
  have runZero :
      ∀ (s : Nat),
        run s 0 = [] := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.runZero
  have runSucc :
      ∀ (s n : Nat),
        run s (n+1) = s :: run (s+1) n := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.runSucc
  have result (s n j : Nat) : j ∈ run s n ↔ s ≤ j ∧ j<s+n := by
    induction n generalizing s with
    | zero => simp [runZero, runSucc]
    | succ n ih => simp only [runZero, runSucc,List.mem_cons,ih]; omega
  exact @result

theorem increasing_run :
    let run (s n : Nat) : List Nat :=
      Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
        (fun _ prev j => j :: prev (j+1)) n s
    ∀ (s n : Nat),
      (run s n).Pairwise (· < ·) := by
  classical
  let run (s n : Nat) : List Nat :=
    Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
      (fun _ prev j => j :: prev (j+1)) n s
  have mem_run :
      ∀ (s n j : Nat),
        j ∈ run s n ↔ s ≤ j ∧ j<s+n := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.mem_run
  have result (s n : Nat) : (run s n).Pairwise (· < ·) := by
    induction n generalizing s with
    | zero => exact .nil
    | succ n ih =>
      apply List.pairwise_cons.mpr
      exact ⟨fun j hj => ((mem_run _ _ _).mp hj).1, ih _⟩
  exact @result

theorem image_range :
    let run (s n : Nat) : List Nat :=
      Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
        (fun _ prev j => j :: prev (j+1)) n s
    let image (s n : Nat) : List Nat :=
      match n with
      | 0 => []
      | 1 => [s,s+1]
      | n+2 => s :: (run (s+2) n ++ [s+n+3])
    ∀ (s n j : Nat) (h : j∈image s n),
      0<n ∧ s ≤ j ∧ j<s+n+2 := by
  classical
  let run (s n : Nat) : List Nat :=
    Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
      (fun _ prev j => j :: prev (j+1)) n s
  let image (s n : Nat) : List Nat :=
    match n with
    | 0 => []
    | 1 => [s,s+1]
    | n+2 => s :: (run (s+2) n ++ [s+n+3])
  have imageZero :
      ∀ (s : Nat),
        image s 0 = [] := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.imageZero
  have imageOne :
      ∀ (s : Nat),
        image s 1 = [s,s+1] := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.imageOne
  have imageTwo :
      ∀ (s n : Nat),
        image s (n+2) = s :: (run (s+2) n ++ [s+n+3]) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.imageTwo
  have mem_run :
      ∀ (s n j : Nat),
        j ∈ run s n ↔ s ≤ j ∧ j<s+n := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.mem_run
  have result (s n j : Nat) (h : j∈image s n) :
      0<n ∧ s ≤ j ∧ j<s+n+2 := by
    cases n with
    | zero => simp [imageZero, imageOne, imageTwo] at h
    | succ n =>
      cases n with
      | zero => simp [imageZero, imageOne, imageTwo] at h; omega
      | succ n =>
        simp only [imageZero, imageOne, imageTwo,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at h
        rw [mem_run] at h
        omega
  exact @result

theorem increasing_image :
    let run (s n : Nat) : List Nat :=
      Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
        (fun _ prev j => j :: prev (j+1)) n s
    let image (s n : Nat) : List Nat :=
      match n with
      | 0 => []
      | 1 => [s,s+1]
      | n+2 => s :: (run (s+2) n ++ [s+n+3])
    ∀ (s n : Nat),
      (image s n).Pairwise (· < ·) := by
  classical
  let run (s n : Nat) : List Nat :=
    Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
      (fun _ prev j => j :: prev (j+1)) n s
  let image (s n : Nat) : List Nat :=
    match n with
    | 0 => []
    | 1 => [s,s+1]
    | n+2 => s :: (run (s+2) n ++ [s+n+3])
  have imageZero :
      ∀ (s : Nat),
        image s 0 = [] := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.imageZero
  have imageOne :
      ∀ (s : Nat),
        image s 1 = [s,s+1] := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.imageOne
  have imageTwo :
      ∀ (s n : Nat),
        image s (n+2) = s :: (run (s+2) n ++ [s+n+3]) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.imageTwo
  have mem_run :
      ∀ (s n j : Nat),
        j ∈ run s n ↔ s ≤ j ∧ j<s+n := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.mem_run
  have increasing_run :
      ∀ (s n : Nat),
        (run s n).Pairwise (· < ·) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.increasing_run
  have result (s n : Nat) : (image s n).Pairwise (· < ·) := by
    cases n with
    | zero => exact .nil
    | succ n =>
      cases n with
      | zero => simp [imageZero, imageOne, imageTwo]
      | succ n =>
        apply List.pairwise_cons.mpr
        constructor
        · intro j hj
          simp only [List.mem_append,List.mem_singleton] at hj
          rw [mem_run] at hj
          omega
        · apply List.pairwise_append.mpr
          refine ⟨increasing_run _ _,by simp,?_⟩
          intro i hi j hj
          obtain ⟨_,hu⟩ := (mem_run _ _ _).mp hi
          have : j=s+n+3 := by simpa using hj
          omega
  exact @result

theorem expanded_within :
    let run (s n : Nat) : List Nat :=
      Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
        (fun _ prev j => j :: prev (j+1)) n s
    let image (s n : Nat) : List Nat :=
      match n with
      | 0 => []
      | 1 => [s,s+1]
      | n+2 => s :: (run (s+2) n ++ [s+n+3])
    let source (rs : List (Nat × Nat)) := rs.flatMap (fun p => run p.1 p.2)
    let expanded (rs : List (Nat × Nat)) := rs.flatMap (fun p => image p.1 p.2)
    ∀ {rs : List (Nat × Nat)} {R : Nat} (hi : ∀ j∈source rs,j<2*R),
      ∀ j∈expanded rs, j<2*R+2 := by
  classical
  let run (s n : Nat) : List Nat :=
    Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
      (fun _ prev j => j :: prev (j+1)) n s
  let image (s n : Nat) : List Nat :=
    match n with
    | 0 => []
    | 1 => [s,s+1]
    | n+2 => s :: (run (s+2) n ++ [s+n+3])
  let source (rs : List (Nat × Nat)) := rs.flatMap (fun p => run p.1 p.2)
  let expanded (rs : List (Nat × Nat)) := rs.flatMap (fun p => image p.1 p.2)
  have mem_run :
      ∀ (s n j : Nat),
        j ∈ run s n ↔ s ≤ j ∧ j<s+n := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.mem_run
  have image_range :
      ∀ (s n j : Nat) (h : j∈image s n),
        0<n ∧ s ≤ j ∧ j<s+n+2 := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.image_range
  have result {rs : List (Nat × Nat)} {R : Nat} (hi : ∀ j∈source rs,j<2*R) :
      ∀ j∈expanded rs, j<2*R+2 := by
    intro j hj
    obtain ⟨⟨s,n⟩,hp,hj⟩ := List.mem_flatMap.mp hj
    obtain ⟨npos,_,ju⟩ := image_range s n j hj
    have hx : s+n-1∈source rs := by
      apply List.mem_flatMap.mpr
      exact ⟨(s,n),hp,(mem_run _ _ _).mpr (by omega)⟩
    have := hi _ hx
    omega
  exact @result

theorem modulus_dvd_mask :
    let mask (xs : List Nat) := (xs.map (fun e => 2^e)).sum
    ∀ (S : List Nat) (k : Nat) (h : ∀ j ∈ S, k ≤ j),
      2^k ∣ mask S := by
  classical
  let mask (xs : List Nat) := (xs.map (fun e => 2^e)).sum
  have mask_cons :
      ∀ (s : Nat) (xs : List Nat),
        mask (s::xs) = 2^s+mask xs := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.mask_cons
  have result (S : List Nat) (k : Nat) (h : ∀ j ∈ S, k ≤ j) :
      2^k ∣ mask S := by
    induction S with
    | nil => simp [mask]
    | cons x xs ih =>
      rw [mask_cons]
      apply Nat.dvd_add
      · exact Nat.pow_dvd_pow 2 (h x (by simp))
      · exact ih (fun j hj => h j (by simp [hj]))
  exact @result

theorem testBit_mask_iff :
    let mask (xs : List Nat) := (xs.map (fun e => 2^e)).sum
    ∀ (S : List Nat) (hs : S.Pairwise (· < ·)) (i : Nat),
      (mask S).testBit i = true ↔ i ∈ S := by
  classical
  let mask (xs : List Nat) := (xs.map (fun e => 2^e)).sum
  have mask_cons :
      ∀ (s : Nat) (xs : List Nat),
        mask (s::xs) = 2^s+mask xs := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.mask_cons
  have modulus_dvd_mask :
      ∀ (S : List Nat) (k : Nat) (h : ∀ j ∈ S, k ≤ j),
        2^k ∣ mask S := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.modulus_dvd_mask
  have result (S : List Nat) (hs : S.Pairwise (· < ·)) (i : Nat) :
      (mask S).testBit i = true ↔ i ∈ S := by
    induction S with
    | nil => simp [mask]
    | cons e tail ih =>
      obtain ⟨hlt,ho⟩ := List.pairwise_cons.mp hs
      obtain ⟨a,ha⟩ := modulus_dvd_mask tail (e+1) (fun j hj => hlt j hj)
      have hsmall : 2^e < 2^(e+1) := by
        rw [Nat.pow_succ]
        have := Nat.two_pow_pos e
        omega
      have join : mask (e::tail) = mask tail ||| 2^e := by
        rw [mask_cons,ha,Nat.add_comm]
        exact Nat.two_pow_add_eq_or_of_lt hsmall a
      rw [join,Nat.testBit_or,Nat.testBit_two_pow]
      simp only [Bool.or_eq_true, decide_eq_true_eq, ih ho, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inr h
        · exact Or.inl (by simpa only [eq_comm] using h)
      · rintro (h | h)
        · exact Or.inr (by simpa only [eq_comm] using h)
        · exact Or.inl h
  exact @result

theorem prefix_subset :
    let mask (xs : List Nat) := (xs.map (fun e => 2^e)).sum
    ∀ (P S : List Nat) (hp : P.Pairwise (· < ·)) (hs : S.Pairwise (· < ·))
        (k : Nat) (hmod : mask P % 2^k = mask S % 2^k) (hw : ∀ i ∈ P, i<k),
      ∀ i ∈ P, i ∈ S := by
  classical
  let mask (xs : List Nat) := (xs.map (fun e => 2^e)).sum
  have testBit_mask_iff :
      ∀ (S : List Nat) (hs : S.Pairwise (· < ·)) (i : Nat),
        (mask S).testBit i = true ↔ i ∈ S := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.testBit_mask_iff
  have result (P S : List Nat) (hp : P.Pairwise (· < ·)) (hs : S.Pairwise (· < ·))
      (k : Nat) (hmod : mask P % 2^k = mask S % 2^k) (hw : ∀ i ∈ P, i<k) :
      ∀ i ∈ P, i ∈ S := by
    intro i hi
    apply (testBit_mask_iff S hs i).mp
    have h := congrArg (fun n : Nat => n.testBit i) hmod
    simpa [Nat.testBit_mod_two_pow,hw i hi,(testBit_mask_iff P hp i).mpr hi] using h.symm
  exact @result

theorem sorted_sublist_of_subset :
    ∀ (P S : List Nat) (hp : P.Pairwise (· < ·)) (hs : S.Pairwise (· < ·))
        (hi : ∀ i ∈ P, i ∈ S),
      P.Sublist S := by
  classical
  let mask (xs : List Nat) := (xs.map (fun e => 2^e)).sum
  have result (P S : List Nat) (hp : P.Pairwise (· < ·)) (hs : S.Pairwise (· < ·))
      (hi : ∀ i ∈ P, i ∈ S) : P.Sublist S := by
    induction S generalizing P with
    | nil =>
      cases P with
      | nil => exact .slnil
      | cons p ps => exact (by simpa using hi p (by simp) : False).elim
    | cons s ss ih =>
      obtain ⟨hs₁,hs₂⟩ := List.pairwise_cons.mp hs
      cases P with
      | nil => simp [mask]
      | cons p ps =>
        obtain ⟨hp₁,hp₂⟩ := List.pairwise_cons.mp hp
        by_cases hps : p=s
        · subst s
          apply List.Sublist.cons_cons
          apply ih ps hp₂ hs₂
          intro i him
          have h := List.mem_cons.mp (hi i (by simp [him]))
          have := hp₁ i him
          rcases h with h | h
          · omega
          · exact h
        · apply List.Sublist.cons
          apply ih (p::ps) (List.pairwise_cons.mpr ⟨hp₁,hp₂⟩) hs₂
          intro i him
          have h := List.mem_cons.mp (hi i him)
          rcases h with h | h
          · subst i
            have hh := List.mem_cons.mp (hi p (by simp))
            obtain hh | hh := hh
            · contradiction
            · have := hs₁ p hh
              rcases List.mem_cons.mp him with h | h
              · omega
              · have := hp₁ s h
                omega
          · exact h
  exact @result

theorem sublist_sum :
    ∀ {P S : List Nat} (h : P.Sublist S),
      P.sum ≤ S.sum := by
  classical
  have result {P S : List Nat} (h : P.Sublist S) : P.sum ≤ S.sum := by
    induction h with
    | slnil => exact Nat.le_refl _
    | cons x _ ih => simp only [List.sum_cons];omega
    | cons_cons x _ ih => simp only [List.sum_cons];omega
  exact @result

theorem first_order :
    let moment (d : Nat) (xs : List Nat) : Nat :=
      List.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
        (fun x _ prev j => prev j + j*x*prev (j+1)) xs d
    ∀ (d M : Nat) (xs : List Nat) (h : ∀ x ∈ xs, M ∣ x),
      ∃ n, moment d xs = 1 + d*M*n := by
  classical
  let moment (d : Nat) (xs : List Nat) : Nat :=
    List.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
      (fun x _ prev j => prev j + j*x*prev (j+1)) xs d
  have momentNil :
      ∀ (d : Nat),
        moment d [] = 1 := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.momentNil
  have momentCons :
      ∀ (d x : Nat) (xs : List Nat),
        moment d (x::xs) = moment d xs + d*x*moment (d+1) xs := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.momentCons
  have result (d M : Nat) (xs : List Nat) (h : ∀ x ∈ xs, M ∣ x) :
      ∃ n, moment d xs = 1 + d*M*n := by
    induction xs with
    | nil => exact ⟨0,by simp [momentNil, momentCons]⟩
    | cons x xs ih =>
      obtain ⟨a,rfl⟩ := h x (by simp)
      obtain ⟨v,hv⟩ := ih (fun y hy => h y (by simp [hy]))
      refine ⟨v+a*moment (d+1) xs,?_⟩
      rw [momentCons,hv]
      grind
  exact @result

theorem quadratic_remainder :
    let moment (d : Nat) (xs : List Nat) : Nat :=
      List.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
        (fun x _ prev j => prev j + j*x*prev (j+1)) xs d
    ∀ (d M : Nat) (xs : List Nat)
        (he : ∃ b, d+1=2*b)
        (h : ∀ x ∈ xs, M ∣ x)
        (hp : xs.Pairwise (fun _ y => 2*M ∣ y)),
      ∃ n, moment d xs = 1+d*xs.sum+(4*M*M)*n := by
  classical
  let moment (d : Nat) (xs : List Nat) : Nat :=
    List.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
      (fun x _ prev j => prev j + j*x*prev (j+1)) xs d
  have momentNil :
      ∀ (d : Nat),
        moment d [] = 1 := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.momentNil
  have momentCons :
      ∀ (d x : Nat) (xs : List Nat),
        moment d (x::xs) = moment d xs + d*x*moment (d+1) xs := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.momentCons
  have first_order :
      ∀ (d M : Nat) (xs : List Nat) (h : ∀ x ∈ xs, M ∣ x),
        ∃ n, moment d xs = 1 + d*M*n := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.first_order
  have result (d M : Nat) (xs : List Nat)
      (he : ∃ b, d+1=2*b)
      (h : ∀ x ∈ xs, M ∣ x)
      (hp : xs.Pairwise (fun _ y => 2*M ∣ y)) :
      ∃ n, moment d xs = 1+d*xs.sum+(4*M*M)*n := by
    induction xs with
    | nil => exact ⟨0,by simp [momentNil, momentCons]⟩
    | cons x xs ih =>
      obtain ⟨a,rfl⟩ := h x (by simp)
      obtain ⟨v,hv⟩ := ih (fun y hy => h y (by simp [hy])) (List.pairwise_cons.mp hp).2
      obtain ⟨w,hw⟩ := first_order (d+1) (2*M) xs (List.pairwise_cons.mp hp).1
      obtain ⟨b,hb⟩ := he
      refine ⟨v+d*a*b*w,?_⟩
      rw [momentCons,hv,hw,hb,List.sum_cons]
      grind
  exact @result

theorem rising3 :
    let rising (d k : Nat) : Nat := Nat.rec 1 (fun j prev => prev * (d+j)) k
    ∀ (m : Nat),
      2*rising 3 m = (m+1)*(m+2)*rising 1 m := by
  classical
  let rising (d k : Nat) : Nat := Nat.rec 1 (fun j prev => prev * (d+j)) k
  have risingZero :
      ∀ (d : Nat),
        rising d 0 = 1 := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.risingZero
  have risingSucc :
      ∀ (d k : Nat),
        rising d (k+1) = rising d k * (d+k) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.risingSucc
  have result (m : Nat) : 2*rising 3 m = (m+1)*(m+2)*rising 1 m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [risingZero, risingSucc]
      rw [← Nat.mul_assoc,ih]
      have ha : 3+m=m+1+2 := by omega
      have hb : 1+m=m+1 := by omega
      rw [ha,hb]
      ac_rfl
  exact @result

theorem factorial_le :
    let rising (d k : Nat) : Nat := Nat.rec 1 (fun j prev => prev * (d+j)) k
    ∀ {m n : Nat} (h : m ≤ n),
      rising 1 m ≤ rising 1 n := by
  classical
  let rising (d k : Nat) : Nat := Nat.rec 1 (fun j prev => prev * (d+j)) k
  have risingZero :
      ∀ (d : Nat),
        rising d 0 = 1 := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.risingZero
  have risingSucc :
      ∀ (d k : Nat),
        rising d (k+1) = rising d k * (d+k) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.risingSucc
  have result {m n : Nat} (h : m ≤ n) : rising 1 m ≤ rising 1 n := by
    induction h with
    | refl => exact Nat.le_refl _
    | step h ih =>
      apply Nat.le_trans ih
      simpa only [risingZero, risingSucc,Nat.mul_one] using Nat.mul_le_mul_left (rising 1 _) (show 1 ≤1+_ by omega)
  exact @result

theorem exponential_gap :
    ∀ (m : Nat) (hm : 5 ≤ m),
      2*(m+1)*(m+2) ≤3*2^m := by
  classical
  have result (m : Nat) (hm : 5 ≤ m) : 2*(m+1)*(m+2) ≤3*2^m := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases he : m=5
      · subst m; decide
      · have hs : 5 ≤ m-1 := by omega
        have ha := ih (m-1) (by omega) hs
        have h₁ : (m-1)+1=m := by omega
        have h₂ : (m-1)+2=m+1 := by omega
        rw [h₁,h₂] at ha
        have h₃ := Nat.mul_le_mul_right 2 ha
        have h₄ := Nat.mul_le_mul_left (2*(m+1)) (show m+2 ≤ m*2 by omega)
        have he : 2*(m+1)*(m*2) = 2*m*(m+1)*2 := by ac_rfl
        rw [he] at h₄
        have hp : 2^m=2^(m-1)*2 := by
          conv => lhs; rw [← h₁,Nat.pow_succ]
        rw [hp,← Nat.mul_assoc 3]
        exact Nat.le_trans h₄ h₃
  exact @result

theorem no_equal_moments :
    let moment (d : Nat) (xs : List Nat) : Nat :=
      List.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
        (fun x _ prev j => prev j + j*x*prev (j+1)) xs d
    ∀ (S T : List Nat)
        (h4 : ∀ x ∈ T, 4 ≤ x) (hm : 5 ≤ T.length) (hc : T.length ≤ S.length)
        (hp : 2^T.length*T.prod ≤ S.prod),
      moment 3 T < moment 1 S := by
  classical
  let elementary (xs : List Nat) (k : Nat) : Nat :=
    List.rec (motive := fun _ => Nat → Nat)
      (fun j => match j with | 0 => 1 | _+1 => 0)
      (fun x _ prev j => match j with
        | 0 => prev 0
        | k+1 => prev (k+1) + x * prev k) xs k
  let rising (d k : Nat) : Nat := Nat.rec 1 (fun j prev => prev * (d+j)) k
  let term (d : Nat) (xs : List Nat) (k : Nat) := rising d k * elementary xs k
  let prefixSum (f : Nat → Nat) (n : Nat) : Nat :=
    Nat.rec (f 0) (fun j prev => prev + f (j+1)) n
  let moment (d : Nat) (xs : List Nat) : Nat :=
    List.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
      (fun x _ prev j => prev j + j*x*prev (j+1)) xs d
  have top :
      ∀ (xs : List Nat),
        elementary xs xs.length=xs.prod := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.top
  have moment_eq :
      ∀ (xs : List Nat) (d : Nat),
        moment d xs = prefixSum (term d xs) xs.length := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.moment_eq
  have twoSided :
      ∀ (d M : Nat) (hd : 0<d) (hM : 0<M) (xs : List Nat)
          (h : ∀ a ∈ xs,M ≤ a),
        rising d xs.length * xs.prod ≤ moment d xs ∧
          (M-1)*moment d xs < M*(rising d xs.length * xs.prod) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.twoSided
  have rising3 :
      ∀ (m : Nat),
        2*rising 3 m = (m+1)*(m+2)*rising 1 m := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.rising3
  have factorial_le :
      ∀ {m n : Nat} (h : m ≤ n),
        rising 1 m ≤ rising 1 n := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.factorial_le
  have exponential_gap :
      ∀ (m : Nat) (hm : 5 ≤ m),
        2*(m+1)*(m+2) ≤3*2^m := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.exponential_gap
  have result (S T : List Nat)
      (h4 : ∀ x ∈ T, 4 ≤ x) (hm : 5 ≤ T.length) (hc : T.length ≤ S.length)
      (hp : 2^T.length*T.prod ≤ S.prod) :
      moment 3 T < moment 1 S := by
    obtain ⟨_,higher⟩ := twoSided 3 4 (by decide) (by decide) T h4
    have lower : rising 1 S.length*S.prod ≤ moment 1 S := by
      rw [moment_eq]
      have bound (f : Nat → Nat) (n : Nat) : f n ≤ prefixSum f n := by
        cases n with
        | zero => exact Nat.le_refl _
        | succ k => exact Nat.le_add_left _ _
      simpa [term,top] using bound (term 1 S) S.length
    have num := exponential_gap T.length hm
    have scaled := Nat.mul_le_mul_right (rising 1 T.length*T.prod) num
    have htop : 4*(rising 3 T.length*T.prod) =
        (2*(T.length+1)*(T.length+2))*(rising 1 T.length*T.prod) := by
      calc
        _ = 2*(2*rising 3 T.length)*T.prod := by rw [show 4=2*2 by decide];ac_rfl
        _ = _ := by rw [rising3];ac_rfl
    rw [← htop] at scaled
    have size := Nat.mul_le_mul (factorial_le hc) hp
    have swap : (3*2^T.length)*(rising 1 T.length*T.prod) =
        3*(rising 1 T.length*(2^T.length*T.prod)) := by ac_rfl
    rw [swap] at scaled
    have capping := Nat.mul_le_mul_left 3 (Nat.le_trans size lower)
    have hlt := Nat.lt_of_lt_of_le higher (Nat.le_trans scaled capping)
    omega
  exact @result

theorem weights_prod :
    let weights (S : List Nat) := S.map (fun j => 2^j)
    ∀ (S : List Nat),
      (weights S).prod=2^S.sum := by
  classical
  let weights (S : List Nat) := S.map (fun j => 2^j)
  have result (S : List Nat) : (weights S).prod=2^S.sum := by
    induction S with
    | nil => rfl
    | cons x xs ih =>
      change 2^x * (weights xs).prod = 2^(x + xs.sum)
      exact (congrArg (fun a : Nat => 2^x * a) ih).trans (Nat.pow_add 2 x xs.sum).symm
  exact @result

theorem div_weights :
    let weights (S : List Nat) := S.map (fun j => 2^j)
    ∀ (S : List Nat) (R : Nat) (hr : ∀ i∈S,R ≤ i),
      ∀ x∈weights S,2^R ∣ x := by
  classical
  let weights (S : List Nat) := S.map (fun j => 2^j)
  have result (S : List Nat) (R : Nat) (hr : ∀ i∈S,R ≤ i) :
      ∀ x∈weights S,2^R ∣ x := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact Nat.pow_dvd_pow 2 (hr i hi)
  exact @result

theorem pair_weights :
    let weights (S : List Nat) := S.map (fun j => 2^j)
    ∀ (S : List Nat) (R : Nat) (hs : S.Pairwise (· < ·))
        (hr : ∀ i∈S,R ≤ i),
      (weights S).Pairwise (fun _ y => 2*2^R ∣ y) := by
  classical
  let weights (S : List Nat) := S.map (fun j => 2^j)
  have result (S : List Nat) (R : Nat) (hs : S.Pairwise (· < ·))
      (hr : ∀ i∈S,R ≤ i) : (weights S).Pairwise (fun _ y => 2*2^R ∣ y) := by
    apply List.pairwise_map.mpr
    induction S with
    | nil => exact .nil
    | cons e tail ih =>
      obtain ⟨first,more⟩ := List.pairwise_cons.mp hs
      apply List.pairwise_cons.mpr
      constructor
      · intro j hj
        have := first j hj
        have := hr e (by simp)
        have hp := Nat.pow_dvd_pow 2 (show R+1 ≤ j by omega)
        simpa only [Nat.pow_succ,Nat.mul_comm] using hp
      · exact ih more (fun j hj => hr j (by simp [hj]))
  exact @result

theorem precision :
    let moment (d : Nat) (xs : List Nat) : Nat :=
      List.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
        (fun x _ prev j => prev j + j*x*prev (j+1)) xs d
    let mask (xs : List Nat) := (xs.map (fun e => 2^e)).sum
    let weights (S : List Nat) := S.map (fun j => 2^j)
    ∀ (d R : Nat) (S : List Nat) (he : ∃ b,d+1=2*b)
        (hs : S.Pairwise (· < ·)) (hr : ∀ i∈S,R ≤ i),
      ∃ a, moment d (weights S) = 1+d*mask S+2^(2*R+2)*a := by
  classical
  let moment (d : Nat) (xs : List Nat) : Nat :=
    List.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
      (fun x _ prev j => prev j + j*x*prev (j+1)) xs d
  let mask (xs : List Nat) := (xs.map (fun e => 2^e)).sum
  let weights (S : List Nat) := S.map (fun j => 2^j)
  have quadratic_remainder :
      ∀ (d M : Nat) (xs : List Nat)
          (he : ∃ b, d+1=2*b)
          (h : ∀ x ∈ xs, M ∣ x)
          (hp : xs.Pairwise (fun _ y => 2*M ∣ y)),
        ∃ n, moment d xs = 1+d*xs.sum+(4*M*M)*n := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.quadratic_remainder
  have div_weights :
      ∀ (S : List Nat) (R : Nat) (hr : ∀ i∈S,R ≤ i),
        ∀ x∈weights S,2^R ∣ x := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.div_weights
  have pair_weights :
      ∀ (S : List Nat) (R : Nat) (hs : S.Pairwise (· < ·))
          (hr : ∀ i∈S,R ≤ i),
        (weights S).Pairwise (fun _ y => 2*2^R ∣ y) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.pair_weights
  have result (d R : Nat) (S : List Nat) (he : ∃ b,d+1=2*b)
      (hs : S.Pairwise (· < ·)) (hr : ∀ i∈S,R ≤ i) :
      ∃ a, moment d (weights S) = 1+d*mask S+2^(2*R+2)*a := by
    have e : 4*2^R*2^R=2^(2*R+2) := by
      rw [show 2*R+2=2+R+R by omega,Nat.pow_add,Nat.pow_add]
    exact e ▸ quadratic_remainder d (2^R) (weights S) he (div_weights S R hr)
      (pair_weights S R hs hr)
  exact @result

theorem ordinary_in_range :
    let moment (d : Nat) (xs : List Nat) : Nat :=
      List.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
        (fun x _ prev j => prev j + j*x*prev (j+1)) xs d
    let weights (S : List Nat) := S.map (fun j => 2^j)
    ∀ (S T : List Nat) (R : Nat) (hs : S.Pairwise (· < ·))
        (hr : ∀ i∈T,R ≤ i) (equal : moment 1 (weights S) = moment 3 (weights T)),
      ∀ i∈S,R ≤ i := by
  classical
  let moment (d : Nat) (xs : List Nat) : Nat :=
    List.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
      (fun x _ prev j => prev j + j*x*prev (j+1)) xs d
  let mask (xs : List Nat) := (xs.map (fun e => 2^e)).sum
  let weights (S : List Nat) := S.map (fun j => 2^j)
  have first_order :
      ∀ (d M : Nat) (xs : List Nat) (h : ∀ x ∈ xs, M ∣ x),
        ∃ n, moment d xs = 1 + d*M*n := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.first_order
  have div_weights :
      ∀ (S : List Nat) (R : Nat) (hr : ∀ i∈S,R ≤ i),
        ∀ x∈weights S,2^R ∣ x := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.div_weights
  have result (S T : List Nat) (R : Nat) (hs : S.Pairwise (· < ·))
      (hr : ∀ i∈T,R ≤ i) (equal : moment 1 (weights S) = moment 3 (weights T)) :
      ∀ i∈S,R ≤ i := by
    cases S with
    | nil => simp [mask]
    | cons e tail =>
      obtain ⟨up, _⟩ := List.pairwise_cons.mp hs
      have low : R ≤ e := by
        apply Nat.le_of_not_gt
        intro he
        have hr' : ∀ i∈T,e+1 ≤ i := fun i hi => Nat.le_trans he (hr i hi)
        obtain ⟨a,ha⟩ := first_order 3 (2^(e+1)) (weights T) (div_weights T (e+1) hr')
        obtain ⟨b,hb⟩ := first_order 1 (2^(e+1)) (weights tail) (div_weights tail (e+1) up)
        obtain ⟨c,hc⟩ := first_order 2 1 (weights tail) (by simp)
        change moment 1 (weights tail) + 1*2^e*moment 2 (weights tail) = _ at equal
        rw [hb,hc,ha,Nat.pow_succ] at equal
        have scale : 2^e * (2*b+1+2*c) = 2^e * (6*a) := by grind
        have h := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos e) scale
        omega
      intro i hi
      rcases List.mem_cons.mp hi with rfl | ht
      · exact low
      · have := up i ht
        omega
  exact @result

theorem start_mem_source :
    let run (s n : Nat) : List Nat :=
      Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
        (fun _ prev j => j :: prev (j+1)) n s
    let source (rs : List (Nat × Nat)) := rs.flatMap (fun p => run p.1 p.2)
    ∀ (rs : List (Nat × Nat))
        (positive : ∀ p ∈ rs, 0 < p.2) {p : Nat × Nat} (hp : p ∈ rs),
      p.1 ∈ source rs := by
  classical
  let run (s n : Nat) : List Nat :=
    Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
      (fun _ prev j => j :: prev (j+1)) n s
  let source (rs : List (Nat × Nat)) := rs.flatMap (fun p => run p.1 p.2)
  have mem_run :
      ∀ (s n j : Nat),
        j ∈ run s n ↔ s ≤ j ∧ j<s+n := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.mem_run
  have result (rs : List (Nat × Nat))
      (positive : ∀ p ∈ rs, 0 < p.2) {p : Nat × Nat} (hp : p ∈ rs) :
      p.1 ∈ source rs := by
    apply List.mem_flatMap.mpr
    refine ⟨p, hp, (mem_run _ _ _).mpr ?_⟩
    have := positive p hp
    exact ⟨Nat.le_refl _, by omega⟩
  exact @result

theorem image_length_at_least_two :
    let run (s n : Nat) : List Nat :=
      Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
        (fun _ prev j => j :: prev (j+1)) n s
    let image (s n : Nat) : List Nat :=
      match n with
      | 0 => []
      | 1 => [s,s+1]
      | n+2 => s :: (run (s+2) n ++ [s+n+3])
    ∀ (a n : Nat) (positive : 0 < n),
      2 ≤ (image a n).length := by
  classical
  let run (s n : Nat) : List Nat :=
    Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
      (fun _ prev j => j :: prev (j+1)) n s
  let image (s n : Nat) : List Nat :=
    match n with
    | 0 => []
    | 1 => [s,s+1]
    | n+2 => s :: (run (s+2) n ++ [s+n+3])
  have imageZero :
      ∀ (s : Nat),
        image s 0 = [] := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.imageZero
  have imageOne :
      ∀ (s : Nat),
        image s 1 = [s,s+1] := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.imageOne
  have imageTwo :
      ∀ (s n : Nat),
        image s (n+2) = s :: (run (s+2) n ++ [s+n+3]) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.imageTwo
  have run_length :
      ∀ (s n : Nat),
        (run s n).length=n := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.run_length
  have result (a n : Nat) (positive : 0 < n) :
      2 ≤ (image a n).length := by
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => simp [imageZero, imageOne, imageTwo]
      | succ n => simp [imageZero, imageOne, imageTwo, run_length]
  exact @result

theorem three_runs_single :
    let run (s n : Nat) : List Nat :=
      Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
        (fun _ prev j => j :: prev (j+1)) n s
    let image (s n : Nat) : List Nat :=
      match n with
      | 0 => []
      | 1 => [s,s+1]
      | n+2 => s :: (run (s+2) n ++ [s+n+3])
    let source (rs : List (Nat × Nat)) := rs.flatMap (fun p => run p.1 p.2)
    let expanded (rs : List (Nat × Nat)) := rs.flatMap (fun p => image p.1 p.2)
    ∀ (rs : List (Nat × Nat))
        (positive : ∀ p ∈ rs, 0 < p.2)
        (three : (source rs).length = 3) (small : (expanded rs).length ≤ 3),
      ∃ a, rs = [(a, 3)] := by
  classical
  let run (s n : Nat) : List Nat :=
    Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
      (fun _ prev j => j :: prev (j+1)) n s
  let image (s n : Nat) : List Nat :=
    match n with
    | 0 => []
    | 1 => [s,s+1]
    | n+2 => s :: (run (s+2) n ++ [s+n+3])
  let source (rs : List (Nat × Nat)) := rs.flatMap (fun p => run p.1 p.2)
  let expanded (rs : List (Nat × Nat)) := rs.flatMap (fun p => image p.1 p.2)
  have run_length :
      ∀ (s n : Nat),
        (run s n).length=n := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.run_length
  have image_length_at_least_two :
      ∀ (a n : Nat) (positive : 0 < n),
        2 ≤ (image a n).length := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.image_length_at_least_two
  have result (rs : List (Nat × Nat))
      (positive : ∀ p ∈ rs, 0 < p.2)
      (three : (source rs).length = 3) (small : (expanded rs).length ≤ 3) :
      ∃ a, rs = [(a, 3)] := by
    cases rs with
    | nil => simp [source] at three
    | cons p rest =>
      cases rest with
      | nil =>
        obtain ⟨a, n⟩ := p
        have hn : n = 3 := by simpa [source, run_length] using three
        subst n
        exact ⟨a, rfl⟩
      | cons q rest =>
        have hp := image_length_at_least_two p.1 p.2 (positive p (by simp))
        have hq := image_length_at_least_two q.1 q.2 (positive q (by simp))
        simp only [expanded, List.flatMap_cons, List.length_append] at small
        omega
  exact @result

theorem sublist_eq_of_equal_length :
    ∀ {xs ys : List Nat} (sub : xs.Sublist ys)
        (same : xs.length = ys.length),
      xs = ys := by
  classical
  have result {xs ys : List Nat} (sub : xs.Sublist ys)
      (same : xs.length = ys.length) : xs = ys := by
    revert same
    induction sub with
    | slnil =>
      intro _
      rfl
    | cons x sub ih =>
      intro same
      have := sub.length_le
      simp only [List.length_cons] at same
      omega
    | cons_cons x sub ih =>
      intro same
      exact congrArg (List.cons x) (ih (Nat.succ.inj same))
  exact @result

theorem three_run_difference :
    let moment (d : Nat) (xs : List Nat) : Nat :=
      List.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
        (fun x _ prev j => prev j + j*x*prev (j+1)) xs d
    let run (s n : Nat) : List Nat :=
      Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
        (fun _ prev j => j :: prev (j+1)) n s
    let image (s n : Nat) : List Nat :=
      match n with
      | 0 => []
      | 1 => [s,s+1]
      | n+2 => s :: (run (s+2) n ++ [s+n+3])
    let source (rs : List (Nat × Nat)) := rs.flatMap (fun p => run p.1 p.2)
    let expanded (rs : List (Nat × Nat)) := rs.flatMap (fun p => image p.1 p.2)
    let weights (S : List Nat) := S.map (fun j => 2^j)
    ∀ (a : Nat),
      moment 1 (weights (expanded [(a, 3)])) + 96 * (2^a)^3 =
          moment 3 (weights (source [(a, 3)])) := by
  classical
  let moment (d : Nat) (xs : List Nat) : Nat :=
    List.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
      (fun x _ prev j => prev j + j*x*prev (j+1)) xs d
  let run (s n : Nat) : List Nat :=
    Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
      (fun _ prev j => j :: prev (j+1)) n s
  let image (s n : Nat) : List Nat :=
    match n with
    | 0 => []
    | 1 => [s,s+1]
    | n+2 => s :: (run (s+2) n ++ [s+n+3])
  let source (rs : List (Nat × Nat)) := rs.flatMap (fun p => run p.1 p.2)
  let expanded (rs : List (Nat × Nat)) := rs.flatMap (fun p => image p.1 p.2)
  let weights (S : List Nat) := S.map (fun j => 2^j)
  have momentNil :
      ∀ (d : Nat),
        moment d [] = 1 := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.momentNil
  have momentCons :
      ∀ (d x : Nat) (xs : List Nat),
        moment d (x::xs) = moment d xs + d*x*moment (d+1) xs := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.momentCons
  have runZero :
      ∀ (s : Nat),
        run s 0 = [] := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.runZero
  have runSucc :
      ∀ (s n : Nat),
        run s (n+1) = s :: run (s+1) n := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.runSucc
  have imageZero :
      ∀ (s : Nat),
        image s 0 = [] := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.imageZero
  have imageOne :
      ∀ (s : Nat),
        image s 1 = [s,s+1] := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.imageOne
  have imageTwo :
      ∀ (s n : Nat),
        image s (n+2) = s :: (run (s+2) n ++ [s+n+3]) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.imageTwo
  have result (a : Nat) :
      moment 1 (weights (expanded [(a, 3)])) + 96 * (2^a)^3 =
        moment 3 (weights (source [(a, 3)])) := by
    simp [expanded, source, weights, imageZero, imageOne, imageTwo, runZero, runSucc, momentNil, momentCons, Nat.pow_add]
    ring
  exact @result

theorem three_larger_support :
    let moment (d : Nat) (xs : List Nat) : Nat :=
      List.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
        (fun x _ prev j => prev j + j*x*prev (j+1)) xs d
    ∀ (S T : List Nat) (three : T.length = 3)
        (atLeastFour : 4 ≤ S.length) (ordinaryPositive : ∀ x ∈ S, 1 ≤ x)
        (exceptionalLarge : ∀ x ∈ T, 4 ≤ x) (product : 8*T.prod ≤ S.prod),
      moment 3 T < moment 1 S := by
  classical
  let rising (d k : Nat) : Nat := Nat.rec 1 (fun j prev => prev * (d+j)) k
  let moment (d : Nat) (xs : List Nat) : Nat :=
    List.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
      (fun x _ prev j => prev j + j*x*prev (j+1)) xs d
  have risingZero :
      ∀ (d : Nat),
        rising d 0 = 1 := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.risingZero
  have risingSucc :
      ∀ (d k : Nat),
        rising d (k+1) = rising d k * (d+k) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.risingSucc
  have twoSided :
      ∀ (d M : Nat) (hd : 0<d) (hM : 0<M) (xs : List Nat)
          (h : ∀ a ∈ xs,M ≤ a),
        rising d xs.length * xs.prod ≤ moment d xs ∧
          (M-1)*moment d xs < M*(rising d xs.length * xs.prod) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.twoSided
  have factorial_le :
      ∀ {m n : Nat} (h : m ≤ n),
        rising 1 m ≤ rising 1 n := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.factorial_le
  have result (S T : List Nat) (three : T.length = 3)
      (atLeastFour : 4 ≤ S.length) (ordinaryPositive : ∀ x ∈ S, 1 ≤ x)
      (exceptionalLarge : ∀ x ∈ T, 4 ≤ x) (product : 8*T.prod ≤ S.prod) :
      moment 3 T < moment 1 S := by
    have lower := (twoSided 1 1 (by decide) (by decide) S ordinaryPositive).1
    have upper := (twoSided 3 4 (by decide) (by decide) T exceptionalLarge).2
    have factorial : 24 ≤ rising 1 S.length := by
      simpa [risingZero, risingSucc] using
        (factorial_le atLeastFour : rising 1 4 ≤ _)
    have scaled := Nat.le_trans (Nat.mul_le_mul factorial product) lower
    simp only [three, risingZero, risingSucc] at upper
    omega
  exact @result

theorem strict_of_nodup :
    ∀ (xs : List Nat) (ordered : xs.Pairwise (· ≤ ·))
        (distinct : xs.Nodup),
      xs.Pairwise (· < ·) := by
  classical
  have result (xs : List Nat) (ordered : xs.Pairwise (· ≤ ·))
      (distinct : xs.Nodup) : xs.Pairwise (· < ·) := by
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      obtain ⟨first, tail⟩ := List.pairwise_cons.mp ordered
      obtain ⟨absent, distinctTail⟩ := List.nodup_cons.mp distinct
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih tail distinctTail⟩
      intro y hy
      have lower := first y hy
      have different : x ≠ y := by
        intro e
        subst y
        exact absent hy
      omega
  exact @result

theorem powerset_insert :
    ∀ {P : Finset Nat} {a : Nat} (ha : a ∉ P) (b : Nat),
      (∑ I ∈ (insert a P).powerset, b.ascFactorial I.card * ∏ i ∈ I, 2^(i+1)) =
          (∑ I ∈ P.powerset, b.ascFactorial I.card * ∏ i ∈ I, 2^(i+1)) +
          b * 2^(a+1) *
            (∑ I ∈ P.powerset, (b+1).ascFactorial I.card * ∏ i ∈ I, 2^(i+1)) := by
  classical
  have result {P : Finset Nat} {a : Nat} (ha : a ∉ P) (b : Nat) :
      (∑ I ∈ (insert a P).powerset, b.ascFactorial I.card * ∏ i ∈ I, 2^(i+1)) =
        (∑ I ∈ P.powerset, b.ascFactorial I.card * ∏ i ∈ I, 2^(i+1)) +
        b * 2^(a+1) *
          (∑ I ∈ P.powerset, (b+1).ascFactorial I.card * ∏ i ∈ I, 2^(i+1)) := by
    rw [Finset.sum_powerset_insert ha]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro I hI
    have hi : a ∉ I := fun h => ha (Finset.mem_powerset.mp hI h)
    rw [Finset.card_insert_of_notMem hi, Finset.prod_insert hi,
      Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]
    ring
  exact @result

theorem powerset_eq_moment :
    let moment (d : Nat) (xs : List Nat) : Nat :=
      List.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
        (fun x _ prev j => prev j + j*x*prev (j+1)) xs d
    let weights (S : List Nat) := S.map (fun j => 2^j)
    ∀ (xs : List Nat) (b : Nat) (distinct : xs.Nodup),
      (∑ I ∈ xs.toFinset.powerset, b.ascFactorial I.card * ∏ i ∈ I, 2^(i+1)) =
          moment b (weights (xs.map (fun i => i+1))) := by
  classical
  let moment (d : Nat) (xs : List Nat) : Nat :=
    List.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
      (fun x _ prev j => prev j + j*x*prev (j+1)) xs d
  let weights (S : List Nat) := S.map (fun j => 2^j)
  have momentNil :
      ∀ (d : Nat),
        moment d [] = 1 := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.momentNil
  have momentCons :
      ∀ (d x : Nat) (xs : List Nat),
        moment d (x::xs) = moment d xs + d*x*moment (d+1) xs := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.momentCons
  have powerset_insert :
      ∀ {P : Finset Nat} {a : Nat} (ha : a ∉ P) (b : Nat),
        (∑ I ∈ (insert a P).powerset, b.ascFactorial I.card * ∏ i ∈ I, 2^(i+1)) =
            (∑ I ∈ P.powerset, b.ascFactorial I.card * ∏ i ∈ I, 2^(i+1)) +
            b * 2^(a+1) *
              (∑ I ∈ P.powerset, (b+1).ascFactorial I.card * ∏ i ∈ I, 2^(i+1)) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.powerset_insert
  have result (xs : List Nat) (b : Nat) (distinct : xs.Nodup) :
      (∑ I ∈ xs.toFinset.powerset, b.ascFactorial I.card * ∏ i ∈ I, 2^(i+1)) =
        moment b (weights (xs.map (fun i => i+1))) := by
    induction xs generalizing b with
    | nil => simp [weights, momentNil, momentCons]
    | cons a xs ih =>
      obtain ⟨absent, distinctTail⟩ := List.nodup_cons.mp distinct
      have ha : a ∉ xs.toFinset := by simpa using absent
      rw [List.toFinset_cons, powerset_insert ha]
      change _ = moment b (weights (xs.map (fun i => i+1))) +
        b * 2^(a+1) * moment (b+1) (weights (xs.map (fun i => i+1)))
      rw [ih b distinctTail, ih (b+1) distinctTail]
  exact @result

theorem weak_image_range :
    let run (s n : Nat) : List Nat :=
      Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
        (fun _ prev j => j :: prev (j+1)) n s
    let image (s n : Nat) : List Nat :=
      match n with
      | 0 => []
      | 1 => [s,s+1]
      | n+2 => s :: (run (s+2) n ++ [s+n+3])
    ∀ (s n j : Nat) (h : j ∈ image s n),
      s ≤ j ∧ j < s+n+(if n = 1 then 1 else 2) := by
  classical
  let run (s n : Nat) : List Nat :=
    Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
      (fun _ prev j => j :: prev (j+1)) n s
  let image (s n : Nat) : List Nat :=
    match n with
    | 0 => []
    | 1 => [s,s+1]
    | n+2 => s :: (run (s+2) n ++ [s+n+3])
  have imageZero :
      ∀ (s : Nat),
        image s 0 = [] := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.imageZero
  have imageOne :
      ∀ (s : Nat),
        image s 1 = [s,s+1] := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.imageOne
  have imageTwo :
      ∀ (s n : Nat),
        image s (n+2) = s :: (run (s+2) n ++ [s+n+3]) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.imageTwo
  have image_range :
      ∀ (s n j : Nat) (h : j∈image s n),
        0<n ∧ s ≤ j ∧ j<s+n+2 := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.image_range
  have result (s n j : Nat) (h : j ∈ image s n) :
      s ≤ j ∧ j < s+n+(if n = 1 then 1 else 2) := by
    by_cases singleton : n = 1
    · subst n
      change j ∈ [s,s+1] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      change s ≤ j ∧ j < s+1+1
      rcases h with first | second <;> omega
    · simpa only [if_neg singleton] using (image_range s n j h).2
  exact @result

theorem weak_build_increasing :
    let WeakSeparated (rs : List (Nat × Nat)) : Prop :=
      rs.Pairwise (fun p q => p.1+p.2+(if p.2 = 1 then 1 else 2) ≤ q.1)
    ∀ (rs : List (Nat × Nat)) (sep : WeakSeparated rs)
        (F : Nat → Nat → List Nat)
        (inc : ∀ s n, (F s n).Pairwise (· < ·))
        (bound : ∀ s n j, j ∈ F s n → s ≤ j ∧
          j < s+n+(if n = 1 then 1 else 2)),
      (rs.flatMap (fun p => F p.1 p.2)).Pairwise (· < ·) := by
  classical
  let WeakSeparated (rs : List (Nat × Nat)) : Prop :=
    rs.Pairwise (fun p q => p.1+p.2+(if p.2 = 1 then 1 else 2) ≤ q.1)
  have result (rs : List (Nat × Nat)) (sep : WeakSeparated rs)
      (F : Nat → Nat → List Nat)
      (inc : ∀ s n, (F s n).Pairwise (· < ·))
      (bound : ∀ s n j, j ∈ F s n → s ≤ j ∧
        j < s+n+(if n = 1 then 1 else 2)) :
      (rs.flatMap (fun p => F p.1 p.2)).Pairwise (· < ·) := by
    induction rs with
    | nil => exact .nil
    | cons p ps ih =>
      obtain ⟨first, tail⟩ := List.pairwise_cons.mp sep
      apply List.pairwise_append.mpr
      refine ⟨inc _ _, ih tail, ?_⟩
      intro i hi j hj
      obtain ⟨q, hq, hj⟩ := List.mem_flatMap.mp hj
      have := first q hq
      have := (bound _ _ j hj).1
      have := (bound _ _ i hi).2
      omega
  exact @result

theorem weak_source_sorted :
    let run (s n : Nat) : List Nat :=
      Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
        (fun _ prev j => j :: prev (j+1)) n s
    let source (rs : List (Nat × Nat)) := rs.flatMap (fun p => run p.1 p.2)
    let WeakSeparated (rs : List (Nat × Nat)) : Prop :=
      rs.Pairwise (fun p q => p.1+p.2+(if p.2 = 1 then 1 else 2) ≤ q.1)
    ∀ {rs : List (Nat × Nat)} (sep : WeakSeparated rs),
      (source rs).Pairwise (· < ·) := by
  classical
  let run (s n : Nat) : List Nat :=
    Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
      (fun _ prev j => j :: prev (j+1)) n s
  let source (rs : List (Nat × Nat)) := rs.flatMap (fun p => run p.1 p.2)
  let WeakSeparated (rs : List (Nat × Nat)) : Prop :=
    rs.Pairwise (fun p q => p.1+p.2+(if p.2 = 1 then 1 else 2) ≤ q.1)
  have mem_run :
      ∀ (s n j : Nat),
        j ∈ run s n ↔ s ≤ j ∧ j<s+n := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.mem_run
  have increasing_run :
      ∀ (s n : Nat),
        (run s n).Pairwise (· < ·) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.increasing_run
  have weak_build_increasing :
      ∀ (rs : List (Nat × Nat)) (sep : WeakSeparated rs)
          (F : Nat → Nat → List Nat)
          (inc : ∀ s n, (F s n).Pairwise (· < ·))
          (bound : ∀ s n j, j ∈ F s n → s ≤ j ∧
            j < s+n+(if n = 1 then 1 else 2)),
        (rs.flatMap (fun p => F p.1 p.2)).Pairwise (· < ·) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.weak_build_increasing
  have result {rs : List (Nat × Nat)} (sep : WeakSeparated rs) :
      (source rs).Pairwise (· < ·) := by
    exact weak_build_increasing rs sep run increasing_run (fun s n j h => by
      obtain ⟨lower, upper⟩ := (mem_run s n j).mp h
      omega)
  exact @result

theorem weak_expanded_sorted :
    let run (s n : Nat) : List Nat :=
      Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
        (fun _ prev j => j :: prev (j+1)) n s
    let image (s n : Nat) : List Nat :=
      match n with
      | 0 => []
      | 1 => [s,s+1]
      | n+2 => s :: (run (s+2) n ++ [s+n+3])
    let expanded (rs : List (Nat × Nat)) := rs.flatMap (fun p => image p.1 p.2)
    let WeakSeparated (rs : List (Nat × Nat)) : Prop :=
      rs.Pairwise (fun p q => p.1+p.2+(if p.2 = 1 then 1 else 2) ≤ q.1)
    ∀ {rs : List (Nat × Nat)} (sep : WeakSeparated rs),
      (expanded rs).Pairwise (· < ·) := by
  classical
  let run (s n : Nat) : List Nat :=
    Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
      (fun _ prev j => j :: prev (j+1)) n s
  let image (s n : Nat) : List Nat :=
    match n with
    | 0 => []
    | 1 => [s,s+1]
    | n+2 => s :: (run (s+2) n ++ [s+n+3])
  let expanded (rs : List (Nat × Nat)) := rs.flatMap (fun p => image p.1 p.2)
  let WeakSeparated (rs : List (Nat × Nat)) : Prop :=
    rs.Pairwise (fun p q => p.1+p.2+(if p.2 = 1 then 1 else 2) ≤ q.1)
  have increasing_image :
      ∀ (s n : Nat),
        (image s n).Pairwise (· < ·) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.increasing_image
  have weak_image_range :
      ∀ (s n j : Nat) (h : j ∈ image s n),
        s ≤ j ∧ j < s+n+(if n = 1 then 1 else 2) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.weak_image_range
  have weak_build_increasing :
      ∀ (rs : List (Nat × Nat)) (sep : WeakSeparated rs)
          (F : Nat → Nat → List Nat)
          (inc : ∀ s n, (F s n).Pairwise (· < ·))
          (bound : ∀ s n j, j ∈ F s n → s ≤ j ∧
            j < s+n+(if n = 1 then 1 else 2)),
        (rs.flatMap (fun p => F p.1 p.2)).Pairwise (· < ·) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.weak_build_increasing
  have result {rs : List (Nat × Nat)} (sep : WeakSeparated rs) :
      (expanded rs).Pairwise (· < ·) :=   weak_build_increasing rs sep image increasing_image weak_image_range
  exact @result

theorem exists_weak_runs :
    let run (s n : Nat) : List Nat :=
      Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
        (fun _ prev j => j :: prev (j+1)) n s
    let source (rs : List (Nat × Nat)) := rs.flatMap (fun p => run p.1 p.2)
    let WeakSeparated (rs : List (Nat × Nat)) : Prop :=
      rs.Pairwise (fun p q => p.1+p.2+(if p.2 = 1 then 1 else 2) ≤ q.1)
    ∀ (xs : List Nat) (sorted : xs.Pairwise (· < ·))
        (filled : ∀ i, i ∈ xs → i+1 ∈ xs → i+3 ∈ xs → i+2 ∈ xs),
      ∃ rs : List (Nat × Nat), WeakSeparated rs ∧
          (∀ p ∈ rs, 0 < p.2) ∧ source rs = xs := by
  classical
  let elementary (xs : List Nat) (k : Nat) : Nat :=
    List.rec (motive := fun _ => Nat → Nat)
      (fun j => match j with | 0 => 1 | _+1 => 0)
      (fun x _ prev j => match j with
        | 0 => prev 0
        | k+1 => prev (k+1) + x * prev k) xs k
  let run (s n : Nat) : List Nat :=
    Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
      (fun _ prev j => j :: prev (j+1)) n s
  let source (rs : List (Nat × Nat)) := rs.flatMap (fun p => run p.1 p.2)
  let WeakSeparated (rs : List (Nat × Nat)) : Prop :=
    rs.Pairwise (fun p q => p.1+p.2+(if p.2 = 1 then 1 else 2) ≤ q.1)
  have adjacent :
      ∀ (M : Nat) (xs : List Nat) (bound : ∀ a ∈ xs, M ≤ a) (k : Nat)
          (room : k<xs.length),
        M*elementary xs k ≤ (k+1)*elementary xs (k+1) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.adjacent
  have runZero :
      ∀ (s : Nat),
        run s 0 = [] := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.runZero
  have runSucc :
      ∀ (s n : Nat),
        run s (n+1) = s :: run (s+1) n := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.runSucc
  have mem_run :
      ∀ (s n j : Nat),
        j ∈ run s n ↔ s ≤ j ∧ j<s+n := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.mem_run
  have start_mem_source :
      ∀ (rs : List (Nat × Nat))
          (positive : ∀ p ∈ rs, 0 < p.2) {p : Nat × Nat} (hp : p ∈ rs),
        p.1 ∈ source rs := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.start_mem_source
  have result (xs : List Nat) (sorted : xs.Pairwise (· < ·))
      (filled : ∀ i, i ∈ xs → i+1 ∈ xs → i+3 ∈ xs → i+2 ∈ xs) :
      ∃ rs : List (Nat × Nat), WeakSeparated rs ∧
        (∀ p ∈ rs, 0 < p.2) ∧ source rs = xs := by
    induction xs with
    | nil =>
      exact ⟨[], by simp [WeakSeparated], by simp, rfl⟩
    | cons x xs ih =>
      obtain ⟨first, sortedTail⟩ := List.pairwise_cons.mp sorted
      have filledTail : ∀ i, i ∈ xs → i+1 ∈ xs → i+3 ∈ xs → i+2 ∈ xs := by
        intro i hi hi1 hi3
        have h := filled i (List.mem_cons_of_mem _ hi)
          (List.mem_cons_of_mem _ hi1) (List.mem_cons_of_mem _ hi3)
        rcases List.mem_cons.mp h with e | h
        · have := first i hi
          omega
        · exact h
      obtain ⟨rs, separated, positive, sourceEq⟩ := ih sortedTail filledTail
      cases rs with
      | nil =>
        have empty : xs = [] := sourceEq.symm
        subst xs
        refine ⟨[(x, 1)], by simp [WeakSeparated], ?_, ?_⟩
        · simp
        · rfl
      | cons p rest =>
        obtain ⟨y, n⟩ := p
        have hn : 0 < n := positive (y, n) (by simp)
        cases n with
        | zero => omega
        | succ n =>
          have sourceEq' : y :: (run (y+1) n ++ source rest) = xs := sourceEq
          have hy : y ∈ xs := by rw [← sourceEq']; simp
          have hxy : x < y := first y hy
          have headSorted : (y :: (run (y+1) n ++ source rest)).Pairwise (· < ·) := by
            simpa only [sourceEq'] using sortedTail
          have headLower : ∀ j ∈ xs, y ≤ j := by
            intro j hj
            rw [← sourceEq'] at hj
            rcases List.mem_cons.mp hj with e | hj
            · omega
            · exact Nat.le_of_lt ((List.pairwise_cons.mp headSorted).1 j hj)
          obtain ⟨firstRun, restSeparated⟩ := List.pairwise_cons.mp separated
          by_cases adjacent : x+1 = y
          · refine ⟨(x, n+2) :: rest, ?_, ?_, ?_⟩
            · apply List.pairwise_cons.mpr
              refine ⟨?_, restSeparated⟩
              intro q hq
              have bound := firstRun q hq
              by_cases singleton : n = 0
              · subst n
                change y+1+1 ≤ q.1 at bound
                change x+2+2 ≤ q.1
                have different : q.1 ≠ x+3 := by
                  intro eq
                  have h3 : x+3 ∈ x :: xs := by
                    apply List.mem_cons_of_mem
                    rw [← sourceEq]
                    have member := start_mem_source ((y, 1) :: rest) positive
                      (List.mem_cons_of_mem _ hq)
                    simpa only [eq] using member
                  have h1 : x+1 ∈ x :: xs := by
                    apply List.mem_cons_of_mem
                    simpa only [adjacent] using hy
                  have middle := filled x (by simp) h1 h3
                  rcases List.mem_cons.mp middle with eq | middle
                  · omega
                  · rw [← sourceEq'] at middle
                    simp only [runZero, runSucc, List.nil_append, List.mem_cons] at middle
                    rcases middle with eq | middle
                    · omega
                    · obtain ⟨p, hp, member⟩ := List.mem_flatMap.mp middle
                      have lower := firstRun p hp
                      change y+1+1 ≤ p.1 at lower
                      have := ((mem_run p.1 p.2 (x+2)).mp member).1
                      omega
                omega
              · have oldLong : n+1 ≠ 1 := by omega
                have newLong : n+2 ≠ 1 := by omega
                change y+(n+1)+(if n+1 = 1 then 1 else 2) ≤ q.1 at bound
                simp only [if_neg oldLong] at bound
                change x+(n+2)+(if n+2 = 1 then 1 else 2) ≤ q.1
                simp only [if_neg newLong]
                omega
            · intro q hq
              rcases List.mem_cons.mp hq with rfl | hq
              · simp
              · exact positive q (List.mem_cons_of_mem _ hq)
            · change x :: (run (x+1) (n+1) ++ source rest) = x :: xs
              rw [adjacent]
              exact congrArg (List.cons x) sourceEq'
          · refine ⟨(x, 1) :: (y, n+1) :: rest, ?_, ?_, ?_⟩
            · apply List.pairwise_cons.mpr
              refine ⟨?_, separated⟩
              intro q hq
              have member := start_mem_source ((y, n+1) :: rest) positive hq
              have inTail : q.1 ∈ xs := sourceEq ▸ member
              have := headLower q.1 inTail
              change x+1+1 ≤ q.1
              omega
            · intro q hq
              rcases List.mem_cons.mp hq with rfl | hq
              · simp
              · exact positive q hq
            · change x :: source ((y, n+1) :: rest) = x :: xs
              exact congrArg (List.cons x) sourceEq
  exact @result

theorem weak_three_no_collision :
    let moment (d : Nat) (xs : List Nat) : Nat :=
      List.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
        (fun x _ prev j => prev j + j*x*prev (j+1)) xs d
    let run (s n : Nat) : List Nat :=
      Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
        (fun _ prev j => j :: prev (j+1)) n s
    let source (rs : List (Nat × Nat)) := rs.flatMap (fun p => run p.1 p.2)
    let weights (S : List Nat) := S.map (fun j => 2^j)
    let WeakSeparated (rs : List (Nat × Nat)) : Prop :=
      rs.Pairwise (fun p q => p.1+p.2+(if p.2 = 1 then 1 else 2) ≤ q.1)
    ∀ (rs : List (Nat × Nat)) (S : List Nat) (R : Nat)
        (sep : WeakSeparated rs) (positive : ∀ p ∈ rs, 0 < p.2)
        (hs : S.Pairwise (· < ·)) (hr2 : 2 ≤ R)
        (hr : ∀ j ∈ source rs, R ≤ j ∧ j < 2*R)
        (three : (source rs).length = 3),
      moment 1 (weights S) ≠ moment 3 (weights (source rs)) := by
  classical
  let moment (d : Nat) (xs : List Nat) : Nat :=
    List.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
      (fun x _ prev j => prev j + j*x*prev (j+1)) xs d
  let run (s n : Nat) : List Nat :=
    Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
      (fun _ prev j => j :: prev (j+1)) n s
  let image (s n : Nat) : List Nat :=
    match n with
    | 0 => []
    | 1 => [s,s+1]
    | n+2 => s :: (run (s+2) n ++ [s+n+3])
  let mask (xs : List Nat) := (xs.map (fun e => 2^e)).sum
  let source (rs : List (Nat × Nat)) := rs.flatMap (fun p => run p.1 p.2)
  let expanded (rs : List (Nat × Nat)) := rs.flatMap (fun p => image p.1 p.2)
  let weights (S : List Nat) := S.map (fun j => 2^j)
  let WeakSeparated (rs : List (Nat × Nat)) : Prop :=
    rs.Pairwise (fun p q => p.1+p.2+(if p.2 = 1 then 1 else 2) ≤ q.1)
  have all_runs :
      ∀ (rs : List (Nat × Nat)),
        mask (expanded rs)=3*mask (source rs) ∧
          (source rs).length ≤ (expanded rs).length ∧
          (source rs).sum+(source rs).length ≤ (expanded rs).sum := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.all_runs
  have expanded_within :
      ∀ {rs : List (Nat × Nat)} {R : Nat} (hi : ∀ j∈source rs,j<2*R),
        ∀ j∈expanded rs, j<2*R+2 := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.expanded_within
  have prefix_subset :
      ∀ (P S : List Nat) (hp : P.Pairwise (· < ·)) (hs : S.Pairwise (· < ·))
          (k : Nat) (hmod : mask P % 2^k = mask S % 2^k) (hw : ∀ i ∈ P, i<k),
        ∀ i ∈ P, i ∈ S := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.prefix_subset
  have sorted_sublist_of_subset :
      ∀ (P S : List Nat) (hp : P.Pairwise (· < ·)) (hs : S.Pairwise (· < ·))
          (hi : ∀ i ∈ P, i ∈ S),
        P.Sublist S := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.sorted_sublist_of_subset
  have sublist_sum :
      ∀ {P S : List Nat} (h : P.Sublist S),
        P.sum ≤ S.sum := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.sublist_sum
  have weights_prod :
      ∀ (S : List Nat),
        (weights S).prod=2^S.sum := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.weights_prod
  have precision :
      ∀ (d R : Nat) (S : List Nat) (he : ∃ b,d+1=2*b)
          (hs : S.Pairwise (· < ·)) (hr : ∀ i∈S,R ≤ i),
        ∃ a, moment d (weights S) = 1+d*mask S+2^(2*R+2)*a := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.precision
  have ordinary_in_range :
      ∀ (S T : List Nat) (R : Nat) (hs : S.Pairwise (· < ·))
          (hr : ∀ i∈T,R ≤ i) (equal : moment 1 (weights S) = moment 3 (weights T)),
        ∀ i∈S,R ≤ i := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.ordinary_in_range
  have three_runs_single :
      ∀ (rs : List (Nat × Nat))
          (positive : ∀ p ∈ rs, 0 < p.2)
          (three : (source rs).length = 3) (small : (expanded rs).length ≤ 3),
        ∃ a, rs = [(a, 3)] := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.three_runs_single
  have sublist_eq_of_equal_length :
      ∀ {xs ys : List Nat} (sub : xs.Sublist ys)
          (same : xs.length = ys.length),
        xs = ys := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.sublist_eq_of_equal_length
  have three_run_difference :
      ∀ (a : Nat),
        moment 1 (weights (expanded [(a, 3)])) + 96 * (2^a)^3 =
            moment 3 (weights (source [(a, 3)])) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.three_run_difference
  have three_larger_support :
      ∀ (S T : List Nat) (three : T.length = 3)
          (atLeastFour : 4 ≤ S.length) (ordinaryPositive : ∀ x ∈ S, 1 ≤ x)
          (exceptionalLarge : ∀ x ∈ T, 4 ≤ x) (product : 8*T.prod ≤ S.prod),
        moment 3 T < moment 1 S := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.three_larger_support
  have weak_source_sorted :
      ∀ {rs : List (Nat × Nat)} (sep : WeakSeparated rs),
        (source rs).Pairwise (· < ·) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.weak_source_sorted
  have weak_expanded_sorted :
      ∀ {rs : List (Nat × Nat)} (sep : WeakSeparated rs),
        (expanded rs).Pairwise (· < ·) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.weak_expanded_sorted
  have result (rs : List (Nat × Nat)) (S : List Nat) (R : Nat)
      (sep : WeakSeparated rs) (positive : ∀ p ∈ rs, 0 < p.2)
      (hs : S.Pairwise (· < ·)) (hr2 : 2 ≤ R)
      (hr : ∀ j ∈ source rs, R ≤ j ∧ j < 2*R)
      (three : (source rs).length = 3) :
      moment 1 (weights S) ≠ moment 3 (weights (source rs)) := by
    intro equal
    have ht := weak_source_sorted sep
    have hT := fun i hi => (hr i hi).1
    have hS := ordinary_in_range S (source rs) R hs hT equal
    obtain ⟨a, ha⟩ := precision 1 R S ⟨1, rfl⟩ hs hS
    obtain ⟨b, hb⟩ := precision 3 R (source rs) ⟨2, rfl⟩ ht hT
    have sumEq : mask S + 2^(2*R+2)*a =
        3*mask (source rs) + 2^(2*R+2)*b := by omega
    have reduced := congrArg (fun n => n % 2^(2*R+2)) sumEq
    simp only [Nat.add_mul_mod_self_left] at reduced
    obtain ⟨hmasks, hlen, hexp⟩ := all_runs rs
    rw [← hmasks] at reduced
    have subset := prefix_subset (expanded rs) S (weak_expanded_sorted sep) hs (2*R+2)
      reduced.symm (expanded_within (fun j hj => (hr j hj).2))
    have sublist := sorted_sublist_of_subset (expanded rs) S (weak_expanded_sorted sep) hs subset
    have card := Nat.le_trans hlen sublist.length_le
    have sum := Nat.le_trans hexp (sublist_sum sublist)
    have product : 8 * (weights (source rs)).prod ≤ (weights S).prod := by
      rw [weights_prod, weights_prod, show 8 = 2^3 by decide, ← Nat.pow_add]
      have powers := Nat.pow_le_pow_right (by decide : 0 < 2) sum
      simpa only [three, Nat.add_comm] using powers
    have h4 : ∀ x ∈ weights (source rs), 4 ≤ x := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_trans hr2 (hT j hj))
    by_cases large : 4 ≤ S.length
    · have h1 : ∀ x ∈ weights S, 1 ≤ x := by
        intro x hx
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
        exact Nat.two_pow_pos j
      have stronger := three_larger_support (weights S) (weights (source rs))
        (by simpa [weights] using three) (by simpa [weights] using large) h1 h4 product
      omega
    · have sameSize : S.length = 3 := by omega
      have expandedSmall : (expanded rs).length ≤ 3 := by
        simpa only [sameSize] using sublist.length_le
      obtain ⟨c, rfl⟩ := three_runs_single rs positive three expandedSmall
      have exactSupport : expanded [(c, 3)] = S :=
        sublist_eq_of_equal_length sublist (by omega)
      rw [← exactSupport] at equal
      have difference := three_run_difference c
      have positiveDifference : 0 < 96 * (2^c)^3 := by positivity
      omega
  exact @result

theorem weak_no_collision :
    let moment (d : Nat) (xs : List Nat) : Nat :=
      List.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
        (fun x _ prev j => prev j + j*x*prev (j+1)) xs d
    let run (s n : Nat) : List Nat :=
      Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
        (fun _ prev j => j :: prev (j+1)) n s
    let source (rs : List (Nat × Nat)) := rs.flatMap (fun p => run p.1 p.2)
    let weights (S : List Nat) := S.map (fun j => 2^j)
    let WeakSeparated (rs : List (Nat × Nat)) : Prop :=
      rs.Pairwise (fun p q => p.1+p.2+(if p.2 = 1 then 1 else 2) ≤ q.1)
    ∀ (rs : List (Nat × Nat)) (S : List Nat) (R : Nat)
        (sep : WeakSeparated rs) (hs : S.Pairwise (· < ·)) (hr2 : 2 ≤ R)
        (hr : ∀ j∈source rs,R ≤ j ∧ j<2*R) (hm : 5 ≤(source rs).length),
      moment 1 (weights S) ≠ moment 3 (weights (source rs)) := by
  classical
  let moment (d : Nat) (xs : List Nat) : Nat :=
    List.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
      (fun x _ prev j => prev j + j*x*prev (j+1)) xs d
  let run (s n : Nat) : List Nat :=
    Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
      (fun _ prev j => j :: prev (j+1)) n s
  let image (s n : Nat) : List Nat :=
    match n with
    | 0 => []
    | 1 => [s,s+1]
    | n+2 => s :: (run (s+2) n ++ [s+n+3])
  let mask (xs : List Nat) := (xs.map (fun e => 2^e)).sum
  let source (rs : List (Nat × Nat)) := rs.flatMap (fun p => run p.1 p.2)
  let expanded (rs : List (Nat × Nat)) := rs.flatMap (fun p => image p.1 p.2)
  let weights (S : List Nat) := S.map (fun j => 2^j)
  let WeakSeparated (rs : List (Nat × Nat)) : Prop :=
    rs.Pairwise (fun p q => p.1+p.2+(if p.2 = 1 then 1 else 2) ≤ q.1)
  have all_runs :
      ∀ (rs : List (Nat × Nat)),
        mask (expanded rs)=3*mask (source rs) ∧
          (source rs).length ≤ (expanded rs).length ∧
          (source rs).sum+(source rs).length ≤ (expanded rs).sum := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.all_runs
  have expanded_within :
      ∀ {rs : List (Nat × Nat)} {R : Nat} (hi : ∀ j∈source rs,j<2*R),
        ∀ j∈expanded rs, j<2*R+2 := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.expanded_within
  have prefix_subset :
      ∀ (P S : List Nat) (hp : P.Pairwise (· < ·)) (hs : S.Pairwise (· < ·))
          (k : Nat) (hmod : mask P % 2^k = mask S % 2^k) (hw : ∀ i ∈ P, i<k),
        ∀ i ∈ P, i ∈ S := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.prefix_subset
  have sorted_sublist_of_subset :
      ∀ (P S : List Nat) (hp : P.Pairwise (· < ·)) (hs : S.Pairwise (· < ·))
          (hi : ∀ i ∈ P, i ∈ S),
        P.Sublist S := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.sorted_sublist_of_subset
  have sublist_sum :
      ∀ {P S : List Nat} (h : P.Sublist S),
        P.sum ≤ S.sum := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.sublist_sum
  have no_equal_moments :
      ∀ (S T : List Nat)
          (h4 : ∀ x ∈ T, 4 ≤ x) (hm : 5 ≤ T.length) (hc : T.length ≤ S.length)
          (hp : 2^T.length*T.prod ≤ S.prod),
        moment 3 T < moment 1 S := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.no_equal_moments
  have weights_prod :
      ∀ (S : List Nat),
        (weights S).prod=2^S.sum := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.weights_prod
  have precision :
      ∀ (d R : Nat) (S : List Nat) (he : ∃ b,d+1=2*b)
          (hs : S.Pairwise (· < ·)) (hr : ∀ i∈S,R ≤ i),
        ∃ a, moment d (weights S) = 1+d*mask S+2^(2*R+2)*a := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.precision
  have ordinary_in_range :
      ∀ (S T : List Nat) (R : Nat) (hs : S.Pairwise (· < ·))
          (hr : ∀ i∈T,R ≤ i) (equal : moment 1 (weights S) = moment 3 (weights T)),
        ∀ i∈S,R ≤ i := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.ordinary_in_range
  have weak_source_sorted :
      ∀ {rs : List (Nat × Nat)} (sep : WeakSeparated rs),
        (source rs).Pairwise (· < ·) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.weak_source_sorted
  have weak_expanded_sorted :
      ∀ {rs : List (Nat × Nat)} (sep : WeakSeparated rs),
        (expanded rs).Pairwise (· < ·) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.weak_expanded_sorted
  have result (rs : List (Nat × Nat)) (S : List Nat) (R : Nat)
      (sep : WeakSeparated rs) (hs : S.Pairwise (· < ·)) (hr2 : 2 ≤ R)
      (hr : ∀ j∈source rs,R ≤ j ∧ j<2*R) (hm : 5 ≤(source rs).length) :
      moment 1 (weights S) ≠ moment 3 (weights (source rs)) := by
    intro equal
    have ht := weak_source_sorted sep
    have hT := fun i hi => (hr i hi).1
    have hS := ordinary_in_range S (source rs) R hs hT equal
    obtain ⟨a,ha⟩ := precision 1 R S ⟨1,rfl⟩ hs hS
    obtain ⟨b,hb⟩ := precision 3 R (source rs) ⟨2,rfl⟩ ht hT
    have sumEq : mask S+2^(2*R+2)*a=3*mask (source rs)+2^(2*R+2)*b := by omega
    have reduced := congrArg (fun n => n % 2^(2*R+2)) sumEq
    simp only [Nat.add_mul_mod_self_left] at reduced
    obtain ⟨hmasks,hlen,hexp⟩ := all_runs rs
    rw [←hmasks] at reduced
    have subset := prefix_subset (expanded rs) S (weak_expanded_sorted sep) hs (2*R+2) reduced.symm
      (expanded_within (fun j hj => (hr j hj).2))
    have sublist := sorted_sublist_of_subset (expanded rs) S (weak_expanded_sorted sep) hs subset
    have card := Nat.le_trans hlen sublist.length_le
    have sum := Nat.le_trans hexp (sublist_sum sublist)
    have product : 2^(weights (source rs)).length*(weights (source rs)).prod ≤ (weights S).prod := by
      rw [weights_prod,weights_prod,←Nat.pow_add]
      simpa [weights,Nat.add_comm] using Nat.pow_le_pow_right (by decide : 0<2) sum
    have h4 : ∀ x∈weights (source rs),4 ≤ x := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      exact Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_trans hr2 (hT j hj))
    have gt := no_equal_moments _ _ h4 (by simpa [weights] using hm)
      (by simpa [weights] using card) product
    omega
  exact @result

theorem gap_triple_narrow :
    let moment (d : Nat) (xs : List Nat) : Nat :=
      List.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
        (fun x _ prev j => prev j + j*x*prev (j+1)) xs d
    let weights (S : List Nat) := S.map (fun j => 2^j)
    ∀ (S : List Nat) (R : Nat) (hs : S.Pairwise (· < ·))
        (large : 4 ≤ R),
      moment 1 (weights S) ≠
          moment 3 (weights [R, R+1, R+3]) := by
  classical
  let rising (d k : Nat) : Nat := Nat.rec 1 (fun j prev => prev * (d+j)) k
  let moment (d : Nat) (xs : List Nat) : Nat :=
    List.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
      (fun x _ prev j => prev j + j*x*prev (j+1)) xs d
  let mask (xs : List Nat) := (xs.map (fun e => 2^e)).sum
  let weights (S : List Nat) := S.map (fun j => 2^j)
  have risingZero :
      ∀ (d : Nat),
        rising d 0 = 1 := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.risingZero
  have risingSucc :
      ∀ (d k : Nat),
        rising d (k+1) = rising d k * (d+k) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.risingSucc
  have momentNil :
      ∀ (d : Nat),
        moment d [] = 1 := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.momentNil
  have momentCons :
      ∀ (d x : Nat) (xs : List Nat),
        moment d (x::xs) = moment d xs + d*x*moment (d+1) xs := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.momentCons
  have twoSided :
      ∀ (d M : Nat) (hd : 0<d) (hM : 0<M) (xs : List Nat)
          (h : ∀ a ∈ xs,M ≤ a),
        rising d xs.length * xs.prod ≤ moment d xs ∧
          (M-1)*moment d xs < M*(rising d xs.length * xs.prod) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.twoSided
  have testBit_mask_iff :
      ∀ (S : List Nat) (hs : S.Pairwise (· < ·)) (i : Nat),
        (mask S).testBit i = true ↔ i ∈ S := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.testBit_mask_iff
  have prefix_subset :
      ∀ (P S : List Nat) (hp : P.Pairwise (· < ·)) (hs : S.Pairwise (· < ·))
          (k : Nat) (hmod : mask P % 2^k = mask S % 2^k) (hw : ∀ i ∈ P, i<k),
        ∀ i ∈ P, i ∈ S := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.prefix_subset
  have sorted_sublist_of_subset :
      ∀ (P S : List Nat) (hp : P.Pairwise (· < ·)) (hs : S.Pairwise (· < ·))
          (hi : ∀ i ∈ P, i ∈ S),
        P.Sublist S := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.sorted_sublist_of_subset
  have sublist_sum :
      ∀ {P S : List Nat} (h : P.Sublist S),
        P.sum ≤ S.sum := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.sublist_sum
  have factorial_le :
      ∀ {m n : Nat} (h : m ≤ n),
        rising 1 m ≤ rising 1 n := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.factorial_le
  have weights_prod :
      ∀ (S : List Nat),
        (weights S).prod=2^S.sum := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.weights_prod
  have precision :
      ∀ (d R : Nat) (S : List Nat) (he : ∃ b,d+1=2*b)
          (hs : S.Pairwise (· < ·)) (hr : ∀ i∈S,R ≤ i),
        ∃ a, moment d (weights S) = 1+d*mask S+2^(2*R+2)*a := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.precision
  have ordinary_in_range :
      ∀ (S T : List Nat) (R : Nat) (hs : S.Pairwise (· < ·))
          (hr : ∀ i∈T,R ≤ i) (equal : moment 1 (weights S) = moment 3 (weights T)),
        ∀ i∈S,R ≤ i := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.ordinary_in_range
  have sublist_eq_of_equal_length :
      ∀ {xs ys : List Nat} (sub : xs.Sublist ys)
          (same : xs.length = ys.length),
        xs = ys := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.sublist_eq_of_equal_length
  have result (S : List Nat) (R : Nat) (hs : S.Pairwise (· < ·))
      (large : 4 ≤ R) :
      moment 1 (weights S) ≠
        moment 3 (weights [R, R+1, R+3]) := by
    classical
    let T := [R, R+1, R+3]
    let P := [R, R+5]
    have ht : T.Pairwise (· < ·) := by simp [T]
    have hp : P.Pairwise (· < ·) := by simp [P]
    have lowerT : ∀ j ∈ T, R ≤ j := by
      intro j hj
      simp only [T, List.mem_cons, List.not_mem_nil, or_false] at hj
      omega
    have maskEq : 3*mask T = mask P := by
      simp [T, P, mask, Nat.pow_add]
      omega
    have pWindow : ∀ j ∈ P, j < 2*R+2 := by
      intro j hj
      simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hj
      omega
    intro equal
    change moment 1 (weights S) =
      moment 3 (weights T) at equal
    have lowerS := ordinary_in_range S T R hs lowerT equal
    obtain ⟨a, ha⟩ := precision 1 R S ⟨1, rfl⟩ hs lowerS
    obtain ⟨b, hb⟩ := precision 3 R T ⟨2, rfl⟩ ht lowerT
    have sumEq : mask S+2^(2*R+2)*a = 3*mask T+2^(2*R+2)*b := by omega
    have reduced := congrArg (fun n => n % 2^(2*R+2)) sumEq
    simp only [Nat.add_mul_mod_self_left] at reduced
    rw [maskEq] at reduced
    have subset := prefix_subset P S hp hs (2*R+2) reduced.symm pWindow
    have sublist := sorted_sublist_of_subset P S hp hs subset
    let M := 2^R
    have positive : 0 < M := Nat.two_pow_pos R
    have pValue : moment 1 (weights P) = 1+33*M+64*M*M := by
      simp [P, weights, momentNil, momentCons, Nat.pow_add, M]
      ring
    have tValue : moment 3 (weights T) =
        1+33*M+312*M*M+960*M*M*M := by
      simp [T, weights, momentNil, momentCons, Nat.pow_add, M]
      ring
    have different : S ≠ P := by
      intro same
      rw [same, pValue, tValue] at equal
      have positiveSquare : 0 < 248*M*M := by positivity
      have difference : (1+33*M+64*M*M)+248*M*M+960*M*M*M =
          1+33*M+312*M*M+960*M*M*M := by ring
      omega
    have extra : ∃ j, j ∈ S ∧ j ∉ P := by
      by_contra none
      have back : ∀ j ∈ S, j ∈ P := by
        intro j hj
        by_contra absent
        exact none ⟨j, hj, absent⟩
      have reverse := sorted_sublist_of_subset S P hs hp back
      exact different (sublist_eq_of_equal_length reverse
        (Nat.le_antisymm reverse.length_le sublist.length_le))
    obtain ⟨j, hj, absent⟩ := extra
    have high : 2*R+2 ≤ j := by
      by_contra low
      have low : j < 2*R+2 := by omega
      apply absent
      apply (testBit_mask_iff P hp j).mp
      have bit := congrArg (fun n : Nat => n.testBit j) reduced
      simpa [Nat.testBit_mod_two_pow, low, (testBit_mask_iff S hs j).mpr hj]
        using bit.symm
    let U := [R, R+5, j]
    have hu : U.Pairwise (· < ·) := by
      simp [U]
      omega
    have included : ∀ i ∈ U, i ∈ S := by
      intro i hi
      simp only [U, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with first | second | third
      · simpa only [first] using (subset R (by simp [P]))
      · simpa only [second] using (subset (R+5) (by simp [P]))
      · simpa only [third] using hj
    have threeSublist := sorted_sublist_of_subset U S hu hs included
    have cardinal : 3 ≤ (weights S).length := by
      have := threeSublist.length_le
      simpa [U, weights] using this
    have sumBound : T.sum+4 ≤ S.sum := by
      have sum := sublist_sum threeSublist
      simp only [U, T, List.sum_cons, List.sum_nil] at sum ⊢
      omega
    have product : 16*(weights T).prod ≤ (weights S).prod := by
      rw [weights_prod, weights_prod, show 16 = 2^4 by decide, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have ordinaryPositive : ∀ x ∈ weights S, 1 ≤ x := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact Nat.two_pow_pos i
    have exceptionalLarge : ∀ x ∈ weights T, 4 ≤ x := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have indexBound : 2 ≤ i := by
        have bound := lowerT i hi
        omega
      change 2^2 ≤ 2^i
      exact Nat.pow_le_pow_right (by decide : 0 < 2) indexBound
    have lower := (twoSided 1 1 (by decide) (by decide)
      (weights S) ordinaryPositive).1
    have upper := (twoSided 3 4 (by decide) (by decide)
      (weights T) exceptionalLarge).2
    have factorial : 6 ≤ rising 1 (weights S).length := by
      simpa [risingZero, risingSucc] using
        (factorial_le cardinal : rising 1 3 ≤ _)
    have scaled := Nat.le_trans (Nat.mul_le_mul factorial product) lower
    have three : (weights T).length = 3 := by simp [weights, T]
    simp only [three, risingZero, risingSucc] at upper
    omega
  exact @result

theorem catalog_weak_family :
    ∀ (s t : Finset Nat) (r : Nat) (positive : 1 ≤ r)
        (window : ∀ i ∈ t, r ≤ i ∧ i ≤ 2*r)
        (filled : ∀ i, i ∈ t → i+1 ∈ t → i+3 ∈ t → i+2 ∈ t)
        (odd : Odd t.card) (nontrivial : 3 ≤ t.card),
      (∑ I ∈ s.powerset, I.card.factorial * ∏ i ∈ I, 2^(i+1)) ≠
          ∑ I ∈ t.powerset, (3 : Nat).ascFactorial I.card * ∏ i ∈ I, 2^(i+1) := by
  classical
  let moment (d : Nat) (xs : List Nat) : Nat :=
    List.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
      (fun x _ prev j => prev j + j*x*prev (j+1)) xs d
  let run (s n : Nat) : List Nat :=
    Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
      (fun _ prev j => j :: prev (j+1)) n s
  let source (rs : List (Nat × Nat)) := rs.flatMap (fun p => run p.1 p.2)
  let weights (S : List Nat) := S.map (fun j => 2^j)
  let WeakSeparated (rs : List (Nat × Nat)) : Prop :=
    rs.Pairwise (fun p q => p.1+p.2+(if p.2 = 1 then 1 else 2) ≤ q.1)
  have strict_of_nodup :
      ∀ (xs : List Nat) (ordered : xs.Pairwise (· ≤ ·))
          (distinct : xs.Nodup),
        xs.Pairwise (· < ·) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.strict_of_nodup
  have powerset_eq_moment :
      ∀ (xs : List Nat) (b : Nat) (distinct : xs.Nodup),
        (∑ I ∈ xs.toFinset.powerset, b.ascFactorial I.card * ∏ i ∈ I, 2^(i+1)) =
            moment b (weights (xs.map (fun i => i+1))) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.powerset_eq_moment
  have exists_weak_runs :
      ∀ (xs : List Nat) (sorted : xs.Pairwise (· < ·))
          (filled : ∀ i, i ∈ xs → i+1 ∈ xs → i+3 ∈ xs → i+2 ∈ xs),
        ∃ rs : List (Nat × Nat), WeakSeparated rs ∧
            (∀ p ∈ rs, 0 < p.2) ∧ source rs = xs := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.exists_weak_runs
  have weak_three_no_collision :
      ∀ (rs : List (Nat × Nat)) (S : List Nat) (R : Nat)
          (sep : WeakSeparated rs) (positive : ∀ p ∈ rs, 0 < p.2)
          (hs : S.Pairwise (· < ·)) (hr2 : 2 ≤ R)
          (hr : ∀ j ∈ source rs, R ≤ j ∧ j < 2*R)
          (three : (source rs).length = 3),
        moment 1 (weights S) ≠ moment 3 (weights (source rs)) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.weak_three_no_collision
  have weak_no_collision :
      ∀ (rs : List (Nat × Nat)) (S : List Nat) (R : Nat)
          (sep : WeakSeparated rs) (hs : S.Pairwise (· < ·)) (hr2 : 2 ≤ R)
          (hr : ∀ j∈source rs,R ≤ j ∧ j<2*R) (hm : 5 ≤(source rs).length),
        moment 1 (weights S) ≠ moment 3 (weights (source rs)) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.weak_no_collision
  have result (s t : Finset Nat) (r : Nat) (positive : 1 ≤ r)
      (window : ∀ i ∈ t, r ≤ i ∧ i ≤ 2*r)
      (filled : ∀ i, i ∈ t → i+1 ∈ t → i+3 ∈ t → i+2 ∈ t)
      (odd : Odd t.card) (nontrivial : 3 ≤ t.card) :
      (∑ I ∈ s.powerset, I.card.factorial * ∏ i ∈ I, 2^(i+1)) ≠
        ∑ I ∈ t.powerset, (3 : Nat).ascFactorial I.card * ∏ i ∈ I, 2^(i+1) := by
    have sorted (u : Finset Nat) : (u.sort (· ≤ ·)).Pairwise (· < ·) :=
      strict_of_nodup _ (u.pairwise_sort (· ≤ ·)) (u.sort_nodup (· ≤ ·))
    have shiftedSorted (u : Finset Nat) :
        ((u.sort (· ≤ ·)).map (fun i => i+1)).Pairwise (· < ·) := by
      apply List.pairwise_map.mpr
      exact (sorted u).imp (by intro a b h; omega)
    have shiftedFilled : ∀ j, j ∈ (t.sort (· ≤ ·)).map (fun i => i+1) →
        j+1 ∈ (t.sort (· ≤ ·)).map (fun i => i+1) →
        j+3 ∈ (t.sort (· ≤ ·)).map (fun i => i+1) →
        j+2 ∈ (t.sort (· ≤ ·)).map (fun i => i+1) := by
      intro j hj hj1 hj3
      obtain ⟨a, ha, ea⟩ := List.mem_map.mp hj
      obtain ⟨b, hb, eb⟩ := List.mem_map.mp hj1
      obtain ⟨c, hc, ec⟩ := List.mem_map.mp hj3
      have eb' : b = a+1 := by omega
      have ec' : c = a+3 := by omega
      have ha' : a ∈ t := (Finset.mem_sort (· ≤ ·)).mp ha
      have hb' : a+1 ∈ t := by
        simpa only [eb'] using (Finset.mem_sort (· ≤ ·)).mp hb
      have hc' : a+3 ∈ t := by
        simpa only [ec'] using (Finset.mem_sort (· ≤ ·)).mp hc
      have middle := filled a ha' hb' hc'
      exact List.mem_map.mpr
        ⟨a+2, (Finset.mem_sort (· ≤ ·)).mpr middle, by omega⟩
    obtain ⟨rs, separated, positiveRuns, sourceEq⟩ :=
      exists_weak_runs _ (shiftedSorted t) shiftedFilled
    have inWindow : ∀ j ∈ source rs, r+1 ≤ j ∧ j < 2*(r+1) := by
      intro j hj
      rw [sourceEq] at hj
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
      have := window i ((Finset.mem_sort (· ≤ ·)).mp hi)
      omega
    have noCollision : moment 1
        (weights ((s.sort (· ≤ ·)).map (fun i => i+1))) ≠
        moment 3 (weights (source rs)) := by
      by_cases three : t.card = 3
      · apply weak_three_no_collision rs _ (r+1) separated positiveRuns
          (shiftedSorted s) (by omega) inWindow
        simpa only [sourceEq, List.length_map, Finset.length_sort] using three
      · have large : 5 ≤ t.card := by
          obtain ⟨k, hk⟩ := odd
          omega
        apply weak_no_collision rs _ (r+1) separated (shiftedSorted s)
          (by omega) inWindow
        simpa only [sourceEq, List.length_map, Finset.length_sort] using large
    intro collision
    apply noCollision
    rw [sourceEq]
    have ordinary := powerset_eq_moment (s.sort (· ≤ ·)) 1 (s.sort_nodup (· ≤ ·))
    have exceptional := powerset_eq_moment (t.sort (· ≤ ·)) 3 (t.sort_nodup (· ≤ ·))
    simp only [Finset.sort_toFinset, Nat.one_ascFactorial] at ordinary exceptional
    exact ordinary.symm.trans (collision.trans exceptional)
  exact @result

theorem catalog_gap_triple_narrow :
    ∀ (s : Finset Nat) (u : Nat) (large : 3 ≤ u),
      (∑ I ∈ s.powerset, I.card.factorial * ∏ i ∈ I, 2^(i+1)) ≠
          ∑ I ∈ ({u,u+1,u+3} : Finset Nat).powerset,
            (3 : Nat).ascFactorial I.card * ∏ i ∈ I, 2^(i+1) := by
  classical
  let moment (d : Nat) (xs : List Nat) : Nat :=
    List.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
      (fun x _ prev j => prev j + j*x*prev (j+1)) xs d
  let weights (S : List Nat) := S.map (fun j => 2^j)
  have strict_of_nodup :
      ∀ (xs : List Nat) (ordered : xs.Pairwise (· ≤ ·))
          (distinct : xs.Nodup),
        xs.Pairwise (· < ·) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.strict_of_nodup
  have powerset_eq_moment :
      ∀ (xs : List Nat) (b : Nat) (distinct : xs.Nodup),
        (∑ I ∈ xs.toFinset.powerset, b.ascFactorial I.card * ∏ i ∈ I, 2^(i+1)) =
            moment b (weights (xs.map (fun i => i+1))) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.powerset_eq_moment
  have gap_triple_narrow :
      ∀ (S : List Nat) (R : Nat) (hs : S.Pairwise (· < ·))
          (large : 4 ≤ R),
        moment 1 (weights S) ≠
            moment 3 (weights [R, R+1, R+3]) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.gap_triple_narrow
  have result (s : Finset Nat) (u : Nat) (large : 3 ≤ u) :
      (∑ I ∈ s.powerset, I.card.factorial * ∏ i ∈ I, 2^(i+1)) ≠
        ∑ I ∈ ({u,u+1,u+3} : Finset Nat).powerset,
          (3 : Nat).ascFactorial I.card * ∏ i ∈ I, 2^(i+1) := by
    have sorted : (s.sort (· ≤ ·)).Pairwise (· < ·) :=
      strict_of_nodup _ (s.pairwise_sort (· ≤ ·)) (s.sort_nodup (· ≤ ·))
    have shiftedSorted :
        ((s.sort (· ≤ ·)).map (fun i => i+1)).Pairwise (· < ·) := by
      apply List.pairwise_map.mpr
      exact sorted.imp (by intro a b h; omega)
    have distinct : ([u,u+1,u+3] : List Nat).Nodup := by simp
    have ordinary := powerset_eq_moment (s.sort (· ≤ ·)) 1 (s.sort_nodup (· ≤ ·))
    have exceptional := powerset_eq_moment [u,u+1,u+3] 3 distinct
    simp only [Finset.sort_toFinset, Nat.one_ascFactorial] at ordinary
    have values : ([u,u+1,u+3] : List Nat).toFinset = {u,u+1,u+3} := by simp
    rw [values] at exceptional
    have exponents : ([u,u+1,u+3] : List Nat).map (fun i => i+1) =
        [u+1,(u+1)+1,(u+1)+3] := by simp [Nat.add_assoc]
    rw [exponents] at exceptional
    intro collision
    exact gap_triple_narrow _ (u+1) shiftedSorted (by omega)
      (ordinary.symm.trans (collision.trans exceptional))
  exact @result

theorem minimum_distinct_sum :
    ∀ (xs : List Nat) (k : Nat)
        (ordered : xs.Pairwise (· < ·)) (lower : ∀ i ∈ xs, k ≤ i),
      k*xs.length + xs.length.choose 2 ≤ xs.sum := by
  classical
  have result (xs : List Nat) (k : Nat)
      (ordered : xs.Pairwise (· < ·)) (lower : ∀ i ∈ xs, k ≤ i) :
      k*xs.length + xs.length.choose 2 ≤ xs.sum := by
    induction xs generalizing k with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨head, tail⟩ := List.pairwise_cons.mp ordered
      have start := lower x (by simp)
      have next := ih (k+1) tail (fun i hi => by have := head i hi; omega)
      calc
        k*(x::xs).length + (x::xs).length.choose 2 = k + ((k+1)*xs.length + xs.length.choose 2) := by
          simp only [List.length_cons, Nat.choose_succ_succ, Nat.choose_one_right, Nat.succ_eq_add_one]
          ring
        _ ≤ (x::xs).sum := by
          simpa only [List.sum_cons] using Nat.add_le_add start next
  exact @result

theorem filter_partition_totals :
    ∀ (xs : List Nat) (k : Nat),
      (xs.filter (fun i => decide (i<k))).sum +
          (xs.filter (fun i => decide (k ≤ i))).sum = xs.sum ∧
        (xs.filter (fun i => decide (i<k))).length +
          (xs.filter (fun i => decide (k ≤ i))).length = xs.length := by
  classical
  have result (xs : List Nat) (k : Nat) :
      (xs.filter (fun i => decide (i<k))).sum +
        (xs.filter (fun i => decide (k ≤ i))).sum = xs.sum ∧
      (xs.filter (fun i => decide (i<k))).length +
        (xs.filter (fun i => decide (k ≤ i))).length = xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨sum, count⟩ := ih
      by_cases small : x<k
      · have large : ¬ k ≤ x := by omega
        simp [List.filter_cons, small, large] <;> omega
      · have large : k ≤ x := by omega
        simp [List.filter_cons, small, large] <;> omega
  exact @result

theorem rising_eq_ascFactorial :
    let rising (d k : Nat) : Nat := Nat.rec 1 (fun j prev => prev * (d+j)) k
    ∀ (d n : Nat),
      rising d n = d.ascFactorial n := by
  classical
  let rising (d k : Nat) : Nat := Nat.rec 1 (fun j prev => prev * (d+j)) k
  have risingSucc :
      ∀ (d k : Nat),
        rising d (k+1) = rising d k * (d+k) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.risingSucc
  have result (d n : Nat) :
      rising d n = d.ascFactorial n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [risingSucc, Nat.ascFactorial_succ, ih, Nat.mul_comm]
  exact @result

theorem list_prefix_budget :
    let moment (d : Nat) (xs : List Nat) : Nat :=
      List.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
        (fun x _ prev j => prev j + j*x*prev (j+1)) xs d
    let mask (xs : List Nat) := (xs.map (fun e => 2^e)).sum
    let weights (S : List Nat) := S.map (fun j => 2^j)
    ∀ (S T : List Nat) (R : Nat)
        (orderedS : S.Pairwise (· < ·)) (orderedT : T.Pairwise (· < ·))
        (lowerT : ∀ i ∈ T, R ≤ i)
        (equal : moment 1 (weights S) =
          moment 3 (weights T)),
      let k := 2*R+2
        let P := (List.range k).filter (fun j => (3*mask T).testBit j)
        let h := S.length-P.length
        P.length ≤ S.length ∧
          (2^R-1)*(S.length.factorial*2^(P.sum+k*h+h.choose 2)) <
            2^R*((3 : Nat).ascFactorial T.length*2^T.sum) := by
  classical
  let rising (d k : Nat) : Nat := Nat.rec 1 (fun j prev => prev * (d+j)) k
  let moment (d : Nat) (xs : List Nat) : Nat :=
    List.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
      (fun x _ prev j => prev j + j*x*prev (j+1)) xs d
  let mask (xs : List Nat) := (xs.map (fun e => 2^e)).sum
  let weights (S : List Nat) := S.map (fun j => 2^j)
  have twoSided :
      ∀ (d M : Nat) (hd : 0<d) (hM : 0<M) (xs : List Nat)
          (h : ∀ a ∈ xs,M ≤ a),
        rising d xs.length * xs.prod ≤ moment d xs ∧
          (M-1)*moment d xs < M*(rising d xs.length * xs.prod) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.twoSided
  have testBit_mask_iff :
      ∀ (S : List Nat) (hs : S.Pairwise (· < ·)) (i : Nat),
        (mask S).testBit i = true ↔ i ∈ S := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.testBit_mask_iff
  have sorted_sublist_of_subset :
      ∀ (P S : List Nat) (hp : P.Pairwise (· < ·)) (hs : S.Pairwise (· < ·))
          (hi : ∀ i ∈ P, i ∈ S),
        P.Sublist S := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.sorted_sublist_of_subset
  have weights_prod :
      ∀ (S : List Nat),
        (weights S).prod=2^S.sum := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.weights_prod
  have precision :
      ∀ (d R : Nat) (S : List Nat) (he : ∃ b,d+1=2*b)
          (hs : S.Pairwise (· < ·)) (hr : ∀ i∈S,R ≤ i),
        ∃ a, moment d (weights S) = 1+d*mask S+2^(2*R+2)*a := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.precision
  have ordinary_in_range :
      ∀ (S T : List Nat) (R : Nat) (hs : S.Pairwise (· < ·))
          (hr : ∀ i∈T,R ≤ i) (equal : moment 1 (weights S) = moment 3 (weights T)),
        ∀ i∈S,R ≤ i := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.ordinary_in_range
  have sublist_eq_of_equal_length :
      ∀ {xs ys : List Nat} (sub : xs.Sublist ys)
          (same : xs.length = ys.length),
        xs = ys := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.sublist_eq_of_equal_length
  have minimum_distinct_sum :
      ∀ (xs : List Nat) (k : Nat)
          (ordered : xs.Pairwise (· < ·)) (lower : ∀ i ∈ xs, k ≤ i),
        k*xs.length + xs.length.choose 2 ≤ xs.sum := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.minimum_distinct_sum
  have filter_partition_totals :
      ∀ (xs : List Nat) (k : Nat),
        (xs.filter (fun i => decide (i<k))).sum +
            (xs.filter (fun i => decide (k ≤ i))).sum = xs.sum ∧
          (xs.filter (fun i => decide (i<k))).length +
            (xs.filter (fun i => decide (k ≤ i))).length = xs.length := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.filter_partition_totals
  have rising_eq_ascFactorial :
      ∀ (d n : Nat),
        rising d n = d.ascFactorial n := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.rising_eq_ascFactorial
  have result (S T : List Nat) (R : Nat)
      (orderedS : S.Pairwise (· < ·)) (orderedT : T.Pairwise (· < ·))
      (lowerT : ∀ i ∈ T, R ≤ i)
      (equal : moment 1 (weights S) =
        moment 3 (weights T)) :
      let k := 2*R+2
      let P := (List.range k).filter (fun j => (3*mask T).testBit j)
      let h := S.length-P.length
      P.length ≤ S.length ∧
        (2^R-1)*(S.length.factorial*2^(P.sum+k*h+h.choose 2)) <
          2^R*((3 : Nat).ascFactorial T.length*2^T.sum) := by
    classical
    let k := 2*R+2
    let P := (List.range k).filter (fun j => (3*mask T).testBit j)
    let low := S.filter (fun i => decide (i<k))
    let high := S.filter (fun i => decide (k ≤ i))
    have lowerS := ordinary_in_range S T R orderedS lowerT equal
    obtain ⟨a, ha⟩ := precision 1 R S ⟨1,rfl⟩ orderedS lowerS
    obtain ⟨b, hb⟩ := precision 3 R T ⟨2,rfl⟩ orderedT lowerT
    have sumEq : mask S+2^k*a=3*mask T+2^k*b := by
      dsimp [k]
      omega
    have reduced := congrArg (fun n => n % 2^k) sumEq
    simp only [Nat.add_mul_mod_self_left] at reduced
    have members (i : Nat) : i ∈ P ↔ i ∈ low := by
      simp only [P, low, List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨small, bit⟩
        have atBit := congrArg (fun n : Nat => n.testBit i) reduced
        have same : (mask S).testBit i = (3*mask T).testBit i := by
          simpa [Nat.testBit_mod_two_pow, small] using atBit
        exact ⟨(testBit_mask_iff S orderedS i).mp (same.trans bit), small⟩
      · rintro ⟨member, small⟩
        have atBit := congrArg (fun n : Nat => n.testBit i) reduced
        have same : (mask S).testBit i = (3*mask T).testBit i := by
          simpa [Nat.testBit_mod_two_pow, small] using atBit
        exact ⟨small, same.symm.trans ((testBit_mask_iff S orderedS i).mpr member)⟩
    have pOrdered : P.Pairwise (· < ·) :=
      List.Pairwise.filter _ List.pairwise_lt_range
    have lowOrdered : low.Pairwise (· < ·) := List.Pairwise.filter _ orderedS
    have highOrdered : high.Pairwise (· < ·) := List.Pairwise.filter _ orderedS
    have forward := sorted_sublist_of_subset P low pOrdered lowOrdered
      (fun i hi => (members i).mp hi)
    have reverse := sorted_sublist_of_subset low P lowOrdered pOrdered
      (fun i hi => (members i).mpr hi)
    have same : P=low := sublist_eq_of_equal_length forward
      (Nat.le_antisymm forward.length_le reverse.length_le)
    obtain ⟨sum, count⟩ := filter_partition_totals S k
    change low.sum+high.sum=S.sum at sum
    change low.length+high.length=S.length at count
    rw [←same] at sum count
    have hcount : S.length-P.length=high.length := by omega
    have highLower : ∀ i ∈ high, k ≤ i := by
      intro i hi
      exact of_decide_eq_true (List.mem_filter.mp hi).2
    have minimal := minimum_distinct_sum high k highOrdered highLower
    have cost : P.sum+k*(S.length-P.length)+(S.length-P.length).choose 2 ≤ S.sum := by
      rw [hcount]
      omega
    have ordinaryPositive : ∀ w ∈ weights S, 1 ≤ w := by
      intro w hw
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      exact Nat.two_pow_pos j
    have exceptionalLarge : ∀ w ∈ weights T, 2^R ≤ w := by
      intro w hw
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      exact Nat.pow_le_pow_right (by decide : 0<2) (lowerT j hj)
    have lo := (twoSided 1 1 (by decide) (by decide)
      (weights S) ordinaryPositive).1
    have hi := (twoSided 3 (2^R) (by decide) (Nat.two_pow_pos R)
      (weights T) exceptionalLarge).2
    rw [weights_prod] at lo hi
    simp only [weights, List.length_map, rising_eq_ascFactorial,
      Nat.one_ascFactorial] at lo hi
    have pow := Nat.pow_le_pow_right (by decide : 0<2) cost
    have small := Nat.le_trans (Nat.mul_le_mul_left S.length.factorial pow) lo
    have scaled := Nat.mul_le_mul_left (2^R-1) small
    rw [equal] at scaled
    have prefixCount : P.length ≤ S.length := by
      calc
        P.length ≤ P.length + high.length := Nat.le_add_right _ _
        _ = S.length := count
    exact ⟨prefixCount, Nat.lt_of_le_of_lt scaled hi⟩
  exact @result

theorem catalog_prefix_budget :
    ∀ (s t : Finset Nat) (R : Nat)
        (lower : ∀ i ∈ t, R ≤ i+1)
        (equal : (∑ I ∈ s.powerset, I.card.factorial * ∏ i ∈ I, 2^(i+1)) =
          ∑ I ∈ t.powerset, (3 : Nat).ascFactorial I.card * ∏ i ∈ I, 2^(i+1)),
      let T := (t.sort (· ≤ ·)).map (fun i => i+1)
        let k := 2*R+2
        let P := (List.range k).filter (fun j => (3*(T.map (fun i => 2^i)).sum).testBit j)
        let h := s.card-P.length
        P.length ≤ s.card ∧
          (2^R-1)*(s.card.factorial*2^(P.sum+k*h+h.choose 2)) <
            2^R*((3 : Nat).ascFactorial t.card*2^T.sum) := by
  classical
  let moment (d : Nat) (xs : List Nat) : Nat :=
    List.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
      (fun x _ prev j => prev j + j*x*prev (j+1)) xs d
  let mask (xs : List Nat) := (xs.map (fun e => 2^e)).sum
  let weights (S : List Nat) := S.map (fun j => 2^j)
  have strict_of_nodup :
      ∀ (xs : List Nat) (ordered : xs.Pairwise (· ≤ ·))
          (distinct : xs.Nodup),
        xs.Pairwise (· < ·) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.strict_of_nodup
  have powerset_eq_moment :
      ∀ (xs : List Nat) (b : Nat) (distinct : xs.Nodup),
        (∑ I ∈ xs.toFinset.powerset, b.ascFactorial I.card * ∏ i ∈ I, 2^(i+1)) =
            moment b (weights (xs.map (fun i => i+1))) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.powerset_eq_moment
  have list_prefix_budget :
      ∀ (S T : List Nat) (R : Nat)
          (orderedS : S.Pairwise (· < ·)) (orderedT : T.Pairwise (· < ·))
          (lowerT : ∀ i ∈ T, R ≤ i)
          (equal : moment 1 (weights S) =
            moment 3 (weights T)),
        let k := 2*R+2
          let P := (List.range k).filter (fun j => (3*mask T).testBit j)
          let h := S.length-P.length
          P.length ≤ S.length ∧
            (2^R-1)*(S.length.factorial*2^(P.sum+k*h+h.choose 2)) <
              2^R*((3 : Nat).ascFactorial T.length*2^T.sum) := @OMA.R_oeis_a359795_R1_H2_R3_H1_R1.list_prefix_budget
  have result (s t : Finset Nat) (R : Nat)
      (lower : ∀ i ∈ t, R ≤ i+1)
      (equal : (∑ I ∈ s.powerset, I.card.factorial * ∏ i ∈ I, 2^(i+1)) =
        ∑ I ∈ t.powerset, (3 : Nat).ascFactorial I.card * ∏ i ∈ I, 2^(i+1)) :
      let T := (t.sort (· ≤ ·)).map (fun i => i+1)
      let k := 2*R+2
      let P := (List.range k).filter (fun j => (3*(T.map (fun i => 2^i)).sum).testBit j)
      let h := s.card-P.length
      P.length ≤ s.card ∧
        (2^R-1)*(s.card.factorial*2^(P.sum+k*h+h.choose 2)) <
          2^R*((3 : Nat).ascFactorial t.card*2^T.sum) := by
    let shifted (u : Finset Nat) := (u.sort (· ≤ ·)).map (fun i => i+1)
    have ordered (u : Finset Nat) : (shifted u).Pairwise (· < ·) := by
      apply List.pairwise_map.mpr
      exact (strict_of_nodup _ (u.pairwise_sort (· ≤ ·)) (u.sort_nodup (· ≤ ·))).imp
        (by intro a b h; omega)
    have lowerT : ∀ i ∈ shifted t, R ≤ i := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
      exact lower j ((Finset.mem_sort (· ≤ ·)).mp hj)
    have ordinary := powerset_eq_moment (s.sort (· ≤ ·)) 1 (s.sort_nodup (· ≤ ·))
    have exceptional := powerset_eq_moment (t.sort (· ≤ ·)) 3 (t.sort_nodup (· ≤ ·))
    simp only [Finset.sort_toFinset, Nat.one_ascFactorial] at ordinary exceptional
    have necessary := list_prefix_budget (shifted s) (shifted t) R (ordered s)
      (ordered t) lowerT (ordinary.symm.trans (equal.trans exceptional))
    simpa only [shifted, mask, List.length_map, Finset.length_sort] using necessary
  exact @result

theorem collision_restrictions (s t : Finset ℕ)
    (collision : (∑ I ∈ s.powerset, I.card.factorial * ∏ i ∈ I, 2^(i+1)) =
      ∑ I ∈ t.powerset, (3 : ℕ).ascFactorial I.card * ∏ i ∈ I, 2^(i+1)) :
    (∀ R : ℕ, (∀ i ∈ t, R ≤ i+1) →
      let T := (t.sort (· ≤ ·)).map (fun i => i+1)
      let k := 2*R+2
      let P := (List.range k).filter (fun j => (3*(T.map (fun i => 2^i)).sum).testBit j)
      let h := s.card-P.length
      P.length ≤ s.card ∧
        (2^R-1)*(s.card.factorial*2^(P.sum+k*h+h.choose 2)) <
          2^R*((3 : ℕ).ascFactorial t.card*2^T.sum)) ∧
    (∀ r : ℕ, 1 ≤ r → (∀ i ∈ t, r ≤ i ∧ i ≤ 2*r) →
      Odd t.card → 3 ≤ t.card →
      ((∀ i, i ∈ t → i+1 ∈ t → i+3 ∈ t → i+2 ∈ t) ∨ t.card = 3) → False) := by
  classical
  constructor
  · intro R lower
    exact catalog_prefix_budget s t R lower collision
  · intro r positive window odd nontrivial resolved
    have excluded : (∑ I ∈ s.powerset, I.card.factorial * ∏ i ∈ I, 2^(i+1)) ≠
        ∑ I ∈ t.powerset, (3 : ℕ).ascFactorial I.card * ∏ i ∈ I, 2^(i+1) := by
      rcases resolved with filled | three
      · exact catalog_weak_family s t r positive window filled odd nontrivial
      · by_cases blocked : ∃ i : Nat, i ∈ t ∧ i+1 ∈ t ∧ i+3 ∈ t ∧ i+2 ∉ t
        · obtain ⟨u, hu, hu1, hu3, absent⟩ := blocked
          have included : ({u,u+1,u+3} : Finset Nat) ⊆ t := by
            intro i hi
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl
            · exact hu
            · exact hu1
            · exact hu3
          have count : ({u,u+1,u+3} : Finset Nat).card = 3 := by
            have first : u ≠ u+1 := by omega
            have second : u ≠ u+3 := by omega
            have third : u+1 ≠ u+3 := by omega
            simp [first, second, third]
          have same : ({u,u+1,u+3} : Finset Nat) = t :=
            Finset.eq_of_subset_of_card_le included (by omega)
          have upper := window (u+3) hu3
          have lower := window u hu
          have large : 3 ≤ u := by omega
          rw [← same]
          exact catalog_gap_triple_narrow s u large
        · apply catalog_weak_family s t r positive window ?_ odd nontrivial
          intro i hi hi1 hi3
          by_contra absent
          exact blocked ⟨i, hi, hi1, hi3, absent⟩
    exact excluded collision

theorem main : H1 → H2 → OMA.R_oeis_a359795_R1_H2_R3.H1 := by
  classical
  intro wide blockedCase s t oddS oddT adjacent collision
  obtain ⟨budget, narrow⟩ := collision_restrictions s t collision
  have nontrivial : 3 ≤ t.card := by
    obtain ⟨i, hi, hi1⟩ := adjacent
    have pair : ({i, i+1} : Finset ℕ) ⊆ t := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact hi
      · exact hi1
    have count := Finset.card_le_card pair
    have different : i ≠ i+1 := by omega
    have two : 2 ≤ t.card := by simpa [different] using count
    obtain ⟨k, hk⟩ := oddT
    omega
  by_cases window : ∃ r : ℕ, 1 ≤ r ∧ ∀ i ∈ t, r ≤ i ∧ i ≤ 2*r
  · by_cases blocked : ∃ i : ℕ, i ∈ t ∧ i+1 ∈ t ∧ i+3 ∈ t ∧ i+2 ∉ t
    · by_cases large : 5 ≤ t.card
      · exact blockedCase s t oddS oddT adjacent window large blocked budget collision
      · obtain ⟨r, positive, bounds⟩ := window
        apply narrow r positive bounds oddT nontrivial
        right
        obtain ⟨k, hk⟩ := oddT
        omega
    · obtain ⟨r, positive, bounds⟩ := window
      apply narrow r positive bounds oddT nontrivial
      left
      intro i hi hi1 hi3
      by_contra absent
      exact blocked ⟨i, hi, hi1, hi3, absent⟩
  · exact wide s t oddS oddT adjacent window budget collision

end OMA.R_oeis_a359795_R1_H2_R3_H1_R1
