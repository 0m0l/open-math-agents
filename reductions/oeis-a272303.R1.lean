import OMAStatements.S_oeis_a272303

-- Reduction oeis-a272303.R1 of A272303
-- Credit: @k-karthik-pai
-- Source: https://oeis.org/A272303
-- Source: @Loungeless, team note of 2026-12-23 on A272303 (matched differences)

/- For large n it suffices to find x + y = n with many unordered
Goldbach representations of x and y. No matching of prime gaps is
assumed. Reserve k pairs for x, losing at most 2k pairs for y.
Among sums of the two smaller primes, find a collision, remove the
two used pairs on each side, and find another collision. Each gives
two complementary column sums. -/

namespace OMA.R_oeis_a272303_R1
open Finset OMA.S_oeis_a272303

private theorem collision {x y : ℕ} (A B : Finset ℕ)
    (ha : ∀ a ∈ A, a < x - a) (hb : ∀ b ∈ B, b < y - b)
    (big : (x + y) / 2 < A.card * B.card) :
    ∃ a ∈ A, ∃ c ∈ A, ∃ b ∈ B, ∃ d ∈ B, a ≠ c ∧ b ≠ d ∧ a+b = c+d := by
  have size : (range ((x+y)/2)).card < (A ×ˢ B).card := by
    rw [card_range,card_product]
    exact big
  have maps : Set.MapsTo (fun t : ℕ × ℕ => t.1 + t.2) (A ×ˢ B : Finset _) (range ((x+y)/2)) := by
    rintro ⟨a,b⟩ h
    obtain ⟨u,v⟩ := mem_product.mp h
    change a ∈ A at u
    change b ∈ B at v
    change a+b ∈ range _
    exact mem_range.mpr (by have := ha a u; have := hb b v; omega)
  obtain ⟨⟨a,b⟩,hab,⟨c,d⟩,hcd,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to size maps
  obtain ⟨u,v⟩ := mem_product.mp hab
  obtain ⟨w,z⟩ := mem_product.mp hcd
  change a+b = c+d at eq
  simp only [ne_eq,Prod.mk.injEq] at ne
  exact ⟨a,u,c,w,b,v,d,z,by omega,by omega,eq⟩

private theorem pack {A : Finset ℕ} {u v w z : ℕ}
    (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v)
    (hw : w ∈ (A.erase u).erase v) (hz : z ∈ (A.erase u).erase v) (hwz : w ≠ z) :
    (∀ i : Fin 4, ![u,v,w,z] i ∈ A) ∧ Function.Injective ![u,v,w,z] := by
  simp only [mem_erase] at hw hz
  constructor
  · intro i
    fin_cases i
    · exact hu
    · exact hv
    · exact hw.2.2
    · exact hz.2.2
  · intro i j
    fin_cases i <;> fin_cases j <;> simp <;> omega

private theorem pickFour {x y : ℕ} (A B : Finset ℕ)
    (ha : ∀ a ∈ A, a < x - a) (hb : ∀ b ∈ B, b < y - b)
    (big : (x+y)/2 < (A.card-2)*(B.card-2)) :
    ∃ a b : Fin 4 → ℕ, (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧
      Function.Injective a ∧ Function.Injective b ∧
      a 0+b 0 = a 1+b 1 ∧ a 2+b 2 = a 3+b 3 := by
  obtain ⟨u,hu,v,hv,p,hp,q,hq,uv,pq,e⟩ := collision A B ha hb
    (big.trans_le (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)))
  have remain (S : Finset ℕ) (i j : ℕ) : S.card - 2 ≤ ((S.erase i).erase j).card := by
    have h₁ := pred_card_le_card_erase (s := S) (a := i)
    have h₂ := pred_card_le_card_erase (s := S.erase i) (a := j)
    omega
  obtain ⟨w,hw,z,hz,r,hr,s,hs,wz,rs,f⟩ := collision ((A.erase u).erase v) ((B.erase p).erase q)
    (fun t ht => ha t (mem_erase.mp (mem_erase.mp ht).2).2)
    (fun t ht => hb t (mem_erase.mp (mem_erase.mp ht).2).2)
    (big.trans_le (Nat.mul_le_mul (remain A u v) (remain B p q)))
  obtain ⟨ma,ia⟩ := pack hu hv uv hw hz wz
  obtain ⟨mb,ib⟩ := pack hp hq pq hr hs rs
  exact ⟨![u,v,w,z],![p,q,r,s],ma,mb,ia,ib,e,f⟩

private theorem pair_inj {x : ℕ} {a : Fin 4 → ℕ} (ha : ∀ i, a i < x - a i)
    (inj : Function.Injective a) (i j : Fin 4) (r s : Bool)
    (h : (if r then x - a i else a i) = (if s then x - a j else a j)) :
    i = j ∧ r = s := by
  have := ha i
  have hj := ha j
  have eq : a i = a j ∧ r = s := by
    cases r <;> cases s <;> simp at h ⊢ <;> omega
  exact ⟨inj eq.1,eq.2⟩

set_option maxHeartbeats 1000000 in
private theorem assemble {x y : ℕ} {a b : Fin 4 → ℕ}
    (ha : ∀ i, a i < x-a i ∧ (a i).Prime ∧ (x-a i).Prime)
    (hb : ∀ i, b i < y-b i ∧ (b i).Prime ∧ (y-b i).Prime)
    (ia : Function.Injective a) (ib : Function.Injective b)
    (sep : ∀ i j, a i ≠ b j ∧ a i ≠ y-b j ∧ x-a i ≠ b j ∧ x-a i ≠ y-b j)
    (e : a 0 + b 0 = a 1 + b 1) (f : a 2 + b 2 = a 3 + b 3) : IsMagicSum (x+y) := by
  let val : Bool × Fin 4 × Bool → ℕ := fun t =>
    if t.1 then (if t.2.2 then y - b t.2.1 else b t.2.1)
    else (if t.2.2 then x - a t.2.1 else a t.2.1)
  have prime (t) : (val t).Prime := by
    rcases t with ⟨_|_,i,_|_⟩
    · exact (ha i).2.1
    · exact (ha i).2.2
    · exact (hb i).2.1
    · exact (hb i).2.2
  have unique : Function.Injective val := by
    rintro ⟨u,i,r⟩ ⟨v,j,s⟩ h
    cases u <;> cases v
    · obtain ⟨rfl,rfl⟩ := pair_inj (fun t => (ha t).1) ia i j r s h
      rfl
    · have := sep i j
      cases r <;> cases s <;> simp [val] at h <;> omega
    · have := sep j i
      cases r <;> cases s <;> simp [val] at h <;> omega
    · obtain ⟨rfl,rfl⟩ := pair_inj (fun t => (hb t).1) ib i j r s h
      rfl
  let pos : Fin 4 → Fin 4 → Bool × Fin 4 × Bool :=
    ![![(false,0,false),(false,0,true),(true,2,false),(true,2,true)],
      ![(true,0,false),(true,0,true),(false,2,false),(false,2,true)],
      ![(false,1,true),(false,1,false),(true,3,true),(true,3,false)],
      ![(true,1,true),(true,1,false),(false,3,true),(false,3,false)]]
  have bij : ∀ i j k l, pos i j = pos k l → i = k ∧ j = l := by
    unfold pos
    decide +kernel
  refine ⟨fun i j => val (pos i j), fun i j => prime _,
    fun i j k l h => bij i j k l (unique h), ?_, ?_⟩
  all_goals
    have a0 := (ha 0).1
    have a1 := (ha 1).1
    have a2 := (ha 2).1
    have a3 := (ha 3).1
    have b0 := (hb 0).1
    have b1 := (hb 1).1
    have b2 := (hb 2).1
    have b3 := (hb 3).1
    intro i
    fin_cases i <;> simp [Fin.sum_univ_four,pos,val] <;> omega

/-- Discard the y-pair containing each prime in the selected x-pairs, if any.
The smaller member of the y-pair containing p must be min p (y-p). -/
private theorem separate {x y k : ℕ} (X Y : Finset ℕ)
    (hx : ∀ a ∈ X, a < x-a ∧ a.Prime ∧ (x-a).Prime)
    (hy : ∀ b ∈ Y, b < y-b ∧ b.Prime ∧ (y-b).Prime)
    (hk : k ≤ X.card) (big : (x+y)/2 < (k-2)*(Y.card-2*k-2)) :
    IsMagicSum (x+y) := by
  obtain ⟨A,sub,card⟩ := exists_subset_card_eq hk
  let mark := fun p : ℕ => min p (y-p)
  let bad := A.image mark ∪ A.image (fun a => mark (x-a))
  let B := Y \ bad
  have small : bad.card ≤ 2*k := by
    unfold bad
    apply (card_union_le _ _).trans
    exact (Nat.add_le_add card_image_le card_image_le).trans (by omega)
  have bound : Y.card - 2*k ≤ B.card :=
    (Nat.sub_le_sub_left small _).trans (le_card_sdiff bad Y)
  have ha := fun p (h : p ∈ A) => hx p (sub h)
  have hb := fun p (h : p ∈ B) => hy p (mem_sdiff.mp h).1
  obtain ⟨a,b,ma,mb,ia,ib,e,f⟩ := pickFour (x := x) (y := y) A B
    (fun p h => (ha p h).1) (fun p h => (hb p h).1)
    (by rw [card]; exact big.trans_le (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right bound _)))
  refine assemble (fun i => ha _ (ma i)) (fun j => hb _ (mb j)) ia ib ?_ e f
  intro i j
  have h := (hb _ (mb j)).1
  have avoid (p : ℕ) (hp : mark p ∈ bad) : p ≠ b j ∧ p ≠ y-b j := by
    have ne : mark p ≠ b j := fun eq => (mem_sdiff.mp (mb j)).2 (eq ▸ hp)
    unfold mark at ne
    omega
  have u := avoid (a i) (mem_union_left _ (mem_image_of_mem mark (ma i)))
  have v := avoid (x-a i) (mem_union_right _ (mem_image_of_mem (fun p => mark (x-p)) (ma i)))
  exact ⟨u.1,u.2,v⟩

def H1 : Prop :=
  ∀ n : ℕ, Even n → 134 < n → n ≤ 1000000 → IsMagicSum n

def H2 : Prop :=
  let count := fun s : ℕ =>
    ((range s).filter fun p => p < s - p ∧ p.Prime ∧ (s - p).Prime).card
  ∀ n : ℕ, Even n → 1000000 < n →
    ∃ x y k : ℕ, x + y = n ∧ k ≤ count x ∧
      n / 2 < (k - 2) * (count y - 2*k - 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a272303.main := by
  intro h1 h2 n ev lo
  by_cases hn : n ≤ 1000000
  · exact h1 n ev lo hn
  obtain ⟨x,y,k,rfl,hk,big⟩ := h2 n ev (by omega)
  exact separate (x := x) (y := y) _ _ (fun _ h => (mem_filter.mp h).2)
    (fun _ h => (mem_filter.mp h).2) hk big

end OMA.R_oeis_a272303_R1
