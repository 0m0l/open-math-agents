import OMAReductions.R_oeis_a329452_R1
import Mathlib

/-!
Credit: @Zihanbubu
OEIS A329452. See board note 3094689 for the prime-pair obstruction.
The pair and triple estimates below straddle the same intermediate
threshold N/(1+log₂ N)^(5/2). Neither is invoked as a theorem.
-/
namespace OMA.R_oeis_a329452_R1_H1_R1
open OMA.S_oeis_a329452 Finset

def H1 : Prop := ∀ x y B : ℕ, x ≠ y → x%2 = y%2 →
  ∀ M : ℕ, ∃ N ≥ M, N^2 <
    ((Ico B N).filter fun k => (k+x).Prime ∧ (k+y).Prime).card^2 * (1+Nat.log 2 N)^5

def H2 : Prop := ∀ x y z : ℕ, x ≠ y → x ≠ z → y ≠ z →
  ∃ M : ℕ, ∀ N ≥ M,
    ((range N).filter fun k =>
      (k+x).Prime ∧ (k+y).Prime ∧ (k+z).Prime).card^2 * (1+Nat.log 2 N)^5 ≤ N^2

lemma pair (h₁ : H1) (h₂ : H2) (x y z B : ℕ) (a : x ≠ y) (b : x ≠ z)
    (c : y ≠ z) (e : x%2 = y%2) :
    ∃ k ≥ B, (k+x).Prime ∧ (k+y).Prime ∧ ¬ (k+z).Prime := by
  obtain ⟨M,hm⟩ := h₂ x y z a b c
  obtain ⟨N,hN,p⟩ := h₁ x y B a e M
  by_contra! h
  have sub : ((Ico B N).filter fun k => (k+x).Prime ∧ (k+y).Prime) ⊆
      ((range N).filter fun k =>
       (k+x).Prime ∧ (k+y).Prime ∧ (k+z).Prime) := by
    intro k hk
    obtain ⟨hi,hx,hy⟩ := mem_filter.mp hk
    obtain ⟨l,u⟩ := mem_Ico.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr u,hx,hy,h k l hx hy⟩
  exact (not_lt_of_ge ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (card_le_card sub) 2)).trans (hm N hN))) p

lemma oddp {p : ℕ} (he : 2 < p) (hp : p.Prime) : p%2 = 1 := by
  exact hp.eq_two_or_odd.resolve_left (by omega)

lemma single (x y z B : ℕ) (e : x%2 ≠ y%2) (f : x%2 ≠ z%2) :
    ∃ k ≥ B, (k+x).Prime ∧ ¬ (k+y).Prime ∧ ¬ (k+z).Prime := by
  obtain ⟨p,hl,hp⟩ := Nat.exists_infinite_primes (B+x+3)
  have := oddp (by omega : 2 < p) hp
  refine ⟨p-x,by omega,by rwa [Nat.sub_add_cancel (by omega : x ≤ p)],?_,?_⟩
  · intro h
    have := oddp (by omega : 2 < p-x+y) h
    omega
  · intro h
    have := oddp (by omega : 2 < p-x+z) h
    omega

lemma none_new (x y z B : ℕ) :
    ∃ k ≥ B, ¬ (k+x).Prime ∧ ¬ (k+y).Prime ∧ ¬ (k+z).Prime := by
  let L := B+x+y+z+2
  let F := Nat.factorial L
  have fl : L ≤ F := Nat.self_le_factorial L
  have comp (d : ℕ) (hd : d+2 ≤ L) : ¬ (F+2+d).Prime := by
    apply Nat.not_prime_of_dvd_of_lt (m := d+2) _ (by omega) (by omega)
    rw [show F+2+d = F+(d+2) by omega]
    exact dvd_add (Nat.dvd_factorial (by omega) hd) (dvd_refl _)
  exact ⟨F+2,by unfold L at fl; omega,comp x (by unfold L;omega),
    comp y (by unfold L;omega),comp z (by unfold L;omega)⟩

lemma extendable (h₁ : H1) (h₂ : H2) (x y z B : ℕ) (a : x ≠ y) (b : x ≠ z)
    (c : y ≠ z) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z ∨ x%2 ≠ y%2)
    (d : ℕ) (hd : d ≤ 2)
    (he : d = (if (x+y).Prime then 1 else 0) +
      (if (x+z).Prime then 1 else 0) + (if (y+z).Prime then 1 else 0)) :
    ∃ k ≥ B, d + (if (k+x).Prime then 1 else 0) +
      (if (k+y).Prime then 1 else 0) + (if (k+z).Prime then 1 else 0) = 2 := by
  interval_cases d
  · by_cases e : x%2 = y%2
    · obtain ⟨k,h,p,q,r⟩ := pair h₁ h₂ x y z B a b c e
      exact ⟨k,h,by simp [p,q,r]⟩
    by_cases f : x%2 = z%2
    · obtain ⟨k,h,p,q,r⟩ := pair h₁ h₂ x z y B b a c.symm f
      exact ⟨k,h,by simp [p,q,r]⟩
    obtain ⟨k,h,p,q,r⟩ := pair h₁ h₂ y z x B c a.symm b.symm (by omega)
    exact ⟨k,h,by simp [p,q,r]⟩
  · by_cases e : x%2 = y%2
    · have f : x%2 ≠ z%2 := by
        intro f
        have n₁ : ¬ (x+y).Prime := fun h => by
          have := oddp (by omega : 2 < x+y) h
          omega
        have n₂ : ¬ (x+z).Prime := fun h => by
          have := oddp (by omega : 2 < x+z) h
          omega
        have n₃ : ¬ (y+z).Prime := fun h => by
          have := oddp (by omega : 2 < y+z) h
          omega
        simp [n₁,n₂,n₃] at he
      obtain ⟨k,h,p,q,r⟩ := single z x y B f.symm (by omega)
      exact ⟨k,h,by simp [p,q,r]⟩
    by_cases f : x%2 = z%2
    · obtain ⟨k,h,p,q,r⟩ := single y x z B (Ne.symm e) (by omega)
      exact ⟨k,h,by simp [p,q,r]⟩
    obtain ⟨k,h,p,q,r⟩ := single x y z B e f
    exact ⟨k,h,by simp [p,q,r]⟩
  · obtain ⟨k,h,p,q,r⟩ := none_new x y z B
    exact ⟨k,h,by simp [p,q,r]⟩

lemma score (l : List ℕ) (x : ℕ) :
    ((x::l).filter (fun t => decide t.Prime)).length =
    (if x.Prime then 1 else 0) + (l.filter (fun t => decide t.Prime)).length := by
  by_cases h : x.Prime <;> simp [h,add_comm]

lemma valid (h₁ : H1) (h₂ : H2) (n : ℕ) :
    (terms n).Nodup ∧ 0 ∈ terms n ∧
      ∃ x y z l, terms n = x::y::z::l ∧ 0 < x ∧ 0 < y ∧ (0 < z ∨ x%2 ≠ y%2) ∧
        (if (x+y).Prime then 1 else 0) + (if (x+z).Prime then 1 else 0) +
          (if (y+z).Prime then 1 else 0) ≤ 2 := by
  induction n with
  | zero => exact ⟨by decide,by decide,2,1,0,[],rfl,by decide,by decide,by decide,by decide⟩
  | succ n ih =>
    obtain ⟨nd,zero,x,y,z,l,el,hx,hy,hz,hd⟩ := ih
    rw [terms,el]
    rw [el] at nd zero
    let v := x::y::z::l
    let P := fun k : ℕ =>
      ([x+y,x+z,y+z,k+x,k+y,k+z].filter (fun s => decide s.Prime)).length = 2
    have s : {k : ℕ | k ∉ v ∧ P k}.Nonempty := by
      have dd := nd
      simp only [List.nodup_cons,List.mem_cons,not_or] at dd
      obtain ⟨k,hl,hk⟩ := extendable h₁ h₂ x y z (v.toFinset.sup id + 1)
        dd.1.1 dd.1.2.1 dd.2.1.1 hx hy hz _ hd rfl
      refine ⟨k,?_,?_⟩
      · intro hm
        have : k ≤ v.toFinset.sup id := le_sup (f := id) (List.mem_toFinset.mpr hm)
        omega
      · unfold P
        simp only [score,List.filter_nil,List.length_nil]
        omega
    let w := OMA.S_oeis_a329452.next v
    have hw : w ∉ v ∧ P w := Nat.sInf_mem s
    have pos : 0 < w := by
      by_contra! hh
      exact hw.1 (show w ∈ v from (show w = 0 by omega).symm ▸ zero)
    refine ⟨List.nodup_cons.mpr ⟨hw.1,nd⟩, List.mem_cons.mpr (.inr zero),
       w,x,y,z::l,rfl,pos,hx,Or.inl hy,?_⟩
    have e := hw.2
    unfold P at e
    simp only [score,List.filter_nil,List.length_nil] at e
    omega

lemma len (n : ℕ) : (terms n).length = n+3 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [terms,List.length_cons,ih]

lemma stable {i n : ℕ} (hi : i ≤ n) : a i = (terms n).reverse.getD i 0 := by
  induction n,hi using Nat.le_induction with
  | base => rfl
  | succ n hi ih =>
    rw [terms,List.reverse_cons,List.getD_append _ _ _ _ (by rw [List.length_reverse,len];omega)]
    exact ih

theorem main : H1 → H2 → OMA.R_oeis_a329452_R1.H1 := by
  intro h₁ h₂ i j e
  let n := i+j
  have hi : i ≤ n := by unfold n;omega
  have hj : j ≤ n := by unfold n;omega
  rw [stable hi,stable hj] at e
  have nd : (terms n).reverse.Nodup := List.nodup_reverse.mpr (valid h₁ h₂ n).1
  have u : i < (terms n).reverse.length := by rw [List.length_reverse,len];omega
  have v : j < (terms n).reverse.length := by rw [List.length_reverse,len];omega
  simp only [List.getD_eq_getElem _ _ u,List.getD_eq_getElem _ _ v] at e
  have eq : (⟨i,u⟩ : Fin (terms n).reverse.length) = ⟨j,v⟩ :=
    List.nodup_iff_injective_getElem.mp nd e
  exact congrArg Fin.val eq

end OMA.R_oeis_a329452_R1_H1_R1
