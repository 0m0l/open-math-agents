import OMAReductions.R_oeis_a268913_R1

-- Reduction oeis-a268913.R1.H2.R1 of step oeis-a268913.R1.H2
-- Credit: @k-karthik-pai
-- Source: https://oeis.org/A268913
-- Source: reductions/oeis-a268913.R1.lean by @1468mikasa

/- Count ordered ternary representations by starts of three-term prime
progressions, with repetitions allowed. For fixed first start x, an
intersecting second progression starts at x + k*d - 2*d with k < 5.
The sum specifies the remaining start. Three cyclic placements of
this pair therefore rule out at most 15 * |S| representations. -/

namespace OMA.R_oeis_a268913_R1_H2_R1
open Finset

private theorem offset {x y d : ℕ} (i j : Fin 3)
    (e : x + i.val*d = y + j.val*d) :
    ∃ k < 5, x + k*d = y + 2*d := by
  refine ⟨2+i.val-j.val,by omega,?_⟩
  fin_cases i <;> fin_cases j <;> simp at e ⊢ <;> omega

private theorem distinct {x y z d : ℕ} (hd : 0 < d)
    (xy : ∀ i j : Fin 3, x + i.val*d ≠ y + j.val*d)
    (yz : ∀ i j : Fin 3, y + i.val*d ≠ z + j.val*d)
    (zx : ∀ i j : Fin 3, z + i.val*d ≠ x + j.val*d) :
    Function.Injective (fun t : Fin 3 × Fin 3 => ![x,y,z] t.1 + t.2.val*d) := by
  have same (v : ℕ) (i j : Fin 3) (h : v + i.val*d = v + j.val*d) : i = j :=
    Fin.ext (Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h))
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  fin_cases a <;> fin_cases b
  · exact Prod.ext rfl (same x i j h)
  · exact (xy i j h).elim
  · exact (zx j i h.symm).elim
  · exact (xy j i h.symm).elim
  · exact Prod.ext rfl (same y i j h)
  · exact (yz i j h).elim
  · exact (zx i j h).elim
  · exact (yz j i h.symm).elim
  · exact Prod.ext rfl (same z i j h)

set_option maxHeartbeats 700000 in
private theorem extract (S : Finset ℕ) {d n : ℕ} (hd : 0 < d)
    (hp : ∀ x ∈ S, ∀ j : Fin 3, Nat.Prime (x + j.val*d))
    (many : 15*S.card < ((S ×ˢ S ×ˢ S).filter fun t =>
      t.1 + t.2.1 + t.2.2 + 3*d = n).card) :
    ∃ a : Fin 3 → ℕ, a 0 + a 1 + a 2 + 3*d = n ∧
      (∀ i j : Fin 3, Nat.Prime (a i + j.val*d)) ∧
      Function.Injective (fun p : Fin 3 × Fin 3 => a p.1 + p.2.val*d) := by
  let code : ℕ × ℕ → ℕ × ℕ × ℕ := fun t =>
    let y := t.1 + t.2*d - 2*d
    (t.1,y,n-(t.1+y+3*d))
  let C := (S ×ˢ range 5).image code
  let left : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun t => (t.2.1,t.2.2,t.1)
  let right : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun t => (t.2.2,t.1,t.2.1)
  let bad := C ∪ C.image left ∪ C.image right
  have count : C.card ≤ S.card*5 := by
    have h := card_image_le (s := S ×ˢ range 5) (f := code)
    rwa [card_product,card_range] at h
  have small : bad.card ≤ 15*S.card := by
    have h₁ := card_union_le (C ∪ C.image left) (C.image right)
    have h₂ := card_union_le C (C.image left)
    have h₃ := card_image_le (s := C) (f := left)
    have h₄ := card_image_le (s := C) (f := right)
    unfold bad
    omega
  have encode (x y z : ℕ) (hx : x ∈ S) (total : x+y+z+3*d = n)
      (i j : Fin 3) (e : x + i.val*d = y + j.val*d) : (x,y,z) ∈ C := by
    obtain ⟨k,hk,eq⟩ := offset i j e
    refine mem_image.mpr ⟨(x,k),mem_product.mpr ⟨hx,mem_range.mpr hk⟩,?_⟩
    change (x,x+k*d-2*d,n-(x+(x+k*d-2*d)+3*d)) = (x,y,z)
    rw [eq,Nat.add_sub_cancel,show n-(x+y+3*d) = z by omega]
  obtain ⟨⟨x,y,z⟩,mem,out⟩ := exists_mem_notMem_of_card_lt_card (small.trans_lt many)
  obtain ⟨m,total⟩ := mem_filter.mp mem
  obtain ⟨hx,m'⟩ := mem_product.mp m
  obtain ⟨hy,hz⟩ := mem_product.mp m'
  change x+y+z+3*d = n at total
  refine ⟨![x,y,z],total,?_,distinct (x := x) (y := y) (z := z) hd ?_ ?_ ?_⟩
  · intro i j
    fin_cases i
    · exact hp x hx j
    · exact hp y hy j
    · exact hp z hz j
  · intro i j e
    exact out (mem_union_left _ (mem_union_left _ (encode x y z hx total i j e)))
  · intro i j e
    exact out (mem_union_right _ (mem_image_of_mem right (encode y z x hy (by omega) i j e)))
  · intro i j e
    exact out (mem_union_left _ (mem_union_right _
      (mem_image_of_mem left (encode z x y hz (by omega) i j e))))

def H1 : Prop := ∀ n : ℕ, Odd n → 195 < n → n ≤ 1000000 →
  ∃ (a : Fin 3 → ℕ) (d : ℕ), 0 < d ∧ a 0 + a 1 + a 2 + 3*d = n ∧
    (∀ i j : Fin 3, Nat.Prime (a i + j.val*d)) ∧
    Function.Injective (fun p : Fin 3 × Fin 3 => a p.1 + p.2.val*d)

def H2 : Prop := ∀ n : ℕ, Odd n → 1000000 < n →
  ∃ d : ℕ, 0 < d ∧
    let S := (range n).filter fun x => ∀ j : Fin 3, Nat.Prime (x + j.val*d)
    15*S.card < ((S ×ˢ S ×ˢ S).filter fun t => t.1 + t.2.1 + t.2.2 + 3*d = n).card

theorem main : H1 → H2 → OMA.R_oeis_a268913_R1.H2 := by
  intro small many n odd lo
  by_cases h : n ≤ 1000000
  · exact small n odd lo h
  obtain ⟨d,hd,big⟩ := many n odd (by omega)
  obtain ⟨a,total,pr,inj⟩ := extract ((range n).filter fun x =>
    ∀ j : Fin 3, Nat.Prime (x + j.val*d)) hd (fun _ h => (mem_filter.mp h).2) big
  exact ⟨a,d,hd,total,pr,inj⟩

end OMA.R_oeis_a268913_R1_H2_R1
