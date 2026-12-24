import OMAStatements.S_mo_501419
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
A single interval proof for all three gates of Zhiheng Li's counterexample.
Construction adapted from Li, Counterexamples to Erdős Problem 341, revision
c1d9121, https://doi.org/10.5281/zenodo.22030579 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), with AI assistance as recorded there.
Prior Lean disproof and reduction to this recurrence by RiverMint78,
shortened by hafidh561. See https://github.com/lefttosolve2/open-math-agents/blob/de29433ad5b02882c20b28386f7b51aa3502982c/proofs/mo-501419.lean

We work with the actual quotient intervals. In each gap, one small
summand and then two nearly equal summands cover the whole gap. No
separate sumset formula or prescribed initial segment is needed.
-/

namespace Bands501419
open OMA.S_mo_501419

def W (a c n : ℕ) := ∃ k : ℕ, a * 8^k + c ≤ n+1 ∧ n < 2*(a * 8^k)
def U (n : ℕ) := n = 0 ∨ W 4 1 n
def V := W 2 0
def T := W 1 0

lemma scales (i j : ℕ) : 8 * 8^i ≤ (8:ℕ)^j ∨ 8^j ≤ (8:ℕ)^i := by
  rcases lt_or_ge i j with h|h
  · left
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) h
  · exact .inr (Nat.pow_le_pow_right (by decide) h)

lemma gate (P : ℕ → Prop) (a c m n : ℕ) (ha : 0 < a) (hn : a ≤ n)
    (hc : c ≤ 1) (hm : m ≤ 1) (h0 : P m)
    (sep : ∀ k x : ℕ, P x → m ≤ x ∧
      (2*(x+1) ≤ a*8^k ∨ 2*(a*8^k) ≤ x+m+c))
    (fill : ∀ k x : ℕ, 2*(a*8^k) ≤ x+m+c → x < 4*(a*8^k) → P x) :
    W a c n ↔ ¬ ∃ x y, P x ∧ P y ∧ x+y+c = n := by
  constructor
  · rintro ⟨k,h,l⟩ ⟨x,y,hx,hy,e⟩
    have := sep k x hx
    have := sep k y hy
    omega
  · intro no
    obtain ⟨k,h,l⟩ := exists_nat_pow_near
      (show 1 ≤ (n+1-c)/a from (Nat.le_div_iff_mul_le ha).mpr (by omega))
      (by decide : 1 < (8:ℕ))
    rw [Nat.le_div_iff_mul_le ha, mul_comm] at h
    rw [Nat.div_lt_iff_lt_mul ha, pow_succ, mul_comm _ a, ← mul_assoc] at l
    by_cases b : n < 2*(a*8^k)
    · exact ⟨k, by omega, b⟩
    exfalso
    apply no
    by_cases u : n-m-c < 4*(a*8^k)
    · exact ⟨m,n-m-c,h0,fill k _ (by omega) u,by omega⟩
    · exact ⟨(n-c)/2,n-c-(n-c)/2,fill k _ (by omega) (by omega),
        fill k _ (by omega) (by omega),by omega⟩

lemma g1 (n : ℕ) (h : 4 ≤ n) : V n ↔ ¬ ∃ x y, U x ∧ U y ∧ x+y+0=n := by
  apply gate U 2 0 0 n (by decide) (by omega) (by decide) (by decide) (.inl rfl)
  · rintro k x (rfl|⟨j,a,b⟩)
    · have hk : 0 < (8:ℕ)^k := Nat.pow_pos (by decide)
      omega
    · have := scales j k
      omega
  · exact fun k x a b => .inr ⟨k,by omega,by omega⟩

lemma g2 (n : ℕ) (h : 4 ≤ n) : T n ↔ ¬ ∃ x y, V x ∧ V y ∧ x+y+0=n := by
  apply gate V 1 0 1 n (by decide) (by omega) (by decide) (by decide)
    ⟨0,by decide,by decide⟩
  · rintro k x ⟨j,a,b⟩
    have := scales j k
    have hj : 0 < (8:ℕ)^j := Nat.pow_pos (by decide)
    omega
  · exact fun k x a b => ⟨k,by omega,by omega⟩

lemma g0 (n : ℕ) (h : 4 ≤ n) : U n ↔ ¬ ∃ x y, T x ∧ T y ∧ x+y+1=n := by
  rw [U, or_iff_right (by omega : n ≠ 0)]
  apply gate T 4 1 0 n (by decide) h (by decide) (by decide)
    ⟨0,by decide,by decide⟩
  · rintro k x ⟨j,a,b⟩
    have := scales k j
    omega
  · exact fun k x a b => ⟨k+1,by rw [pow_succ]; omega,by rw [pow_succ]; omega⟩

def D : List ℕ := [1,2,5,13,27,36,47]
def B : List ℕ := [3,22,32,40,48]
def H : List ℕ := B ++ [7,14,28]
def S (n : ℕ) := n ∈ D ∨ n%49 ∈ B ∨
  (n%49=7 ∧ U (n/49)) ∨ (n%49=14 ∧ V (n/49)) ∨ (n%49=28 ∧ T (n/49))
def Pair (n : ℕ) := ∃ x y, S x ∧ S y ∧ x+y=n

lemma on7 {n : ℕ} (e : n%49=7) : S n ↔ U (n/49) := by
  have h : n ∉ D := by simp [D]; omega
  simp [S,h,e,B]

lemma on14 {n : ℕ} (e : n%49=14) : S n ↔ V (n/49) := by
  have h : n ∉ D := by simp [D]; omega
  simp [S,h,e,B]

lemma on28 {n : ℕ} (e : n%49=28) : S n ↔ T (n/49) := by
  have h : n ∉ D := by simp [D]; omega
  simp [S,h,e,B]

lemma support {x : ℕ} (h : S x) : x%49 ∈ H ∨ (x%49 ∈ D ∧ x≤47) := by
  rcases h with d|b|⟨e,_⟩|⟨e,_⟩|⟨e,_⟩
  · have : x≤47 := by simp [D] at d; omega
    exact .inr ⟨by rw [Nat.mod_eq_of_lt (by omega : x<49)]; exact d,this⟩
  · exact .inl (List.mem_append_left _ b)
  all_goals left; simp [H,e]

set_option maxRecDepth 6000 in
lemma table : ∀ i j : Fin 49,
    (i.val ∈ H ∨ i.val ∈ D) → (j.val ∈ H ∨ j.val ∈ D) →
    (i.val ∈ H ∨ j.val ∈ H) → (i.val+j.val)%49 ∈ H →
    (i.val=7 ∧ j.val=7) ∨ (i.val=14 ∧ j.val=14) ∨ (i.val=28 ∧ j.val=28) := by
  decide +kernel

lemma collision {x y : ℕ} (hx : S x) (hy : S y) (h : 200 < x+y)
    (ht : (x+y)%49 ∈ H) :
    (x%49=7 ∧ y%49=7) ∨ (x%49=14 ∧ y%49=14) ∨ (x%49=28 ∧ y%49=28) := by
  have a := support hx
  have b := support hy
  apply table ⟨x%49,by omega⟩ ⟨y%49,by omega⟩
  · exact a.imp_right And.left
  · exact b.imp_right And.left
  · rcases a with ha|⟨_,ua⟩
    · exact .inl ha
    rcases b with hb|⟨_,ub⟩
    · exact .inr hb
    omega
  · exact (Nat.add_mod x y 49) ▸ ht

lemma cover {n : ℕ} (h : 200 < n) (ht : n%49 ∉ H) : Pair n := by
  have lookup : ∀ i : Fin 49, i.val ∈ H ∨ ∃ j : Fin 64,
      (j.val ∈ D ∨ j.val ∈ B ∨ j.val=7 ∨ j.val=63 ∨ j.val=28) ∧
      (i.val + 98 - j.val)%49 ∈ B := by decide +kernel
  obtain ⟨⟨j,hj⟩,hs,hb⟩ := (lookup ⟨n%49,by omega⟩).resolve_left ht
  refine ⟨j,n-j,?_,.inr (.inl ?_),by omega⟩
  · change j ∈ D ∨ j ∈ B ∨ j=7 ∨ j=63 ∨ j=28 at hs
    rcases hs with d|b|rfl|rfl|rfl
    · exact .inl d
    · have : j < 49 := by simp [B] at b; omega
      exact .inr (.inl (by rwa [Nat.mod_eq_of_lt this]))
    · exact (on7 (by decide)).mpr (.inl rfl)
    · exact (on14 (by decide)).mpr ⟨0,by decide,by decide⟩
    · exact (on28 (by decide)).mpr ⟨0,by decide,by decide⟩
  · rw [show (n-j)%49 = (n%49+98-j)%49 by omega]
    exact hb

lemma greedy (n : ℕ) (hn : 200<n) : S n ↔ ¬ Pair n := by
  have h : 4 ≤ n/49 := by omega
  constructor
  · rintro hs ⟨x,y,hx,hy,rfl⟩
    have hot := (support hs).resolve_right (by omega)
    rcases collision hx hy hn hot with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · exact (g1 _ h).mp ((on14 (by omega)).mp hs)
        ⟨_,_,(on7 a).mp hx,(on7 b).mp hy,by omega⟩
    · exact (g2 _ h).mp ((on28 (by omega)).mp hs)
        ⟨_,_,(on14 a).mp hx,(on14 b).mp hy,by omega⟩
    · exact (g0 _ h).mp ((on7 (by omega)).mp hs)
        ⟨_,_,(on28 a).mp hx,(on28 b).mp hy,by omega⟩
  · intro no
    have hot : n%49 ∈ H := Classical.byContradiction fun e => no (cover hn e)
    simp only [H,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hot
    rcases hot with b|a|a|a
    · exact .inr (.inl b)
    · apply (on7 a).mpr
      apply (g0 _ h).mpr
      rintro ⟨x,y,hx,hy,e⟩
      apply no
      refine ⟨49*x+28,49*y+28,(on28 (by omega)).mpr ?_,(on28 (by omega)).mpr ?_,by omega⟩
      · rwa [show (49*x+28)/49=x by omega]
      · rwa [show (49*y+28)/49=y by omega]
    · apply (on14 a).mpr
      apply (g1 _ h).mpr
      rintro ⟨x,y,hx,hy,e⟩
      apply no
      refine ⟨49*x+7,49*y+7,(on7 (by omega)).mpr ?_,(on7 (by omega)).mpr ?_,by omega⟩
      · rwa [show (49*x+7)/49=x by omega]
      · rwa [show (49*y+7)/49=y by omega]
    · apply (on28 a).mpr
      apply (g2 _ h).mpr
      rintro ⟨x,y,hx,hy,e⟩
      apply no
      refine ⟨49*x+14,49*y+14,(on14 (by omega)).mpr ?_,(on14 (by omega)).mpr ?_,by omega⟩
      · rwa [show (49*x+14)/49=x by omega]
      · rwa [show (49*y+14)/49=y by omega]

open Classical in
noncomputable def f (n : ℕ) : ℤ := if S n then 1 else -2

lemma pos {i : ℕ} (h : S i) : 0 < i := by
  by_contra e
  rw [show i=0 by omega] at h
  simp [S,B,D] at h

lemma recurrence (n : ℕ) (h : 200<n) : f n = -maximum f n := by
  classical
  have tight : ∃ i j, 0<i ∧ 0<j ∧ i+j=n ∧ f i + f j = -f n := by
    by_cases s : S n
    · have one : S 1 := .inl (by simp [D])
      have other : ¬ S (n-1) := fun y => (greedy n h).mp s ⟨1,n-1,one,y,by omega⟩
      exact ⟨1,n-1,by decide,by omega,by omega,by simp [f,s,one,other]⟩
    · obtain ⟨i,j,a,b,e⟩ := not_not.mp (mt (greedy n h).mpr s)
      exact ⟨i,j,pos a,pos b,e,by simp [f,a,b,s]⟩
  obtain ⟨i,j,a,b,e,t⟩ := tight
  have mem : -f n ∈ pairSums f n := by
    refine Finset.mem_image.mpr ⟨i-1,Finset.mem_range.mpr (by omega),?_⟩
    rw [show i-1+1=i by omega,show n-i=j by omega,t]
  have ne : (pairSums f n).Nonempty := ⟨_,mem⟩
  rw [maximum,dif_pos ne]
  suffices (pairSums f n).max' ne = -f n by omega
  apply le_antisymm _ (Finset.le_max' _ _ mem)
  apply Finset.max'_le
  intro z hz
  obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hz
  have bound : ¬ (S n ∧ S (r+1) ∧ S (n-(r+1))) := by
    rintro ⟨s,h₁,h₂⟩
    apply (greedy n h).mp s
    have := pos h₂
    exact ⟨_,_,h₁,h₂,by omega⟩
  unfold f
  split_ifs <;> first | omega | exact (bound ⟨by assumption,by assumption,by assumption⟩).elim

-- At the last point of any sufficiently long band, advancing by 49
-- periods lands strictly in the next gap on the same residue class.
theorem noPeriod (p k : ℕ) (hp : 0<p) (period : ∀ n ≥ k, f (n+p) = f n) : False := by
  have rep (m n : ℕ) (hn : k ≤ n) : f (n+m*p) = f n := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,period _ (by omega),ih]
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (k+p) (by decide : 1 < (8:ℕ))
  let q := 8 * 8^i - 1
  have eq : q+1 = 8*8^i := by unfold q; omega
  have yes : S (49*q+7) := by
    apply (on7 (by omega)).mpr
    right
    exact ⟨i,by omega,by omega⟩
  have no : ¬ S (49*q+7+49*p) := by
    intro s
    rcases (on7 (by omega : (49*q+7+49*p)%49=7)).mp s with h|⟨j,a,b⟩
    · omega
    · have := scales i j
      omega
  have bad := rep 49 (49*q+7) (by omega)
  simp [f,yes,no] at bad

end Bands501419

open Bands501419 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_501419.main) := by
  intro h
  obtain ⟨p,hp,k,e⟩ := h f ⟨200,by decide,recurrence⟩
  exact noPeriod p k hp e
