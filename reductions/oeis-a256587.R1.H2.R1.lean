import OMAReductions.R_oeis_a256587_R1

/-! For (1,2), one three-square representation of 16k+14 puts both 2k and
2k+1 through the parent's mixed factor screen. For the other equal-weight
pairs, positive coordinates 1 or 3 mod 8 give a sufficient square coset.
There are only finitely many missing inputs to these cosets by the
Duke–Schulze-Pillot argument and unary-support certificates at
https://github.com/kumagi/open-math-agents/tree/codex/a256587-odd-medians/research/A256587 -/
-- Credit: @kumagi. The (1,2) transformation was recorded by @thejaytang;
-- @Pixelstorm44 supplied the parent membership and shell lemmas.
namespace OMA.R_oeis_a256587_R1_H2_R1
open OMA.S_oeis_a256587
open OMA.R_oeis_a256587_R1 (floorSquare index_of_mem liftOfMem squareResidue toShell)

private lemma choose_square {x y z k : ℕ} (hs : x^2+y^2+z^2=16*k+14)
    {r : ℕ} (hr : r=1 ∨ r=9) :
    ∃ u v w : ℕ, u^2+v^2+w^2=16*k+14 ∧ w^2%16=r := by
  have hx := squareResidue x
  have hy := squareResidue y
  have hz := squareResidue z
  have h : x^2%16=r ∨ y^2%16=r ∨ z^2%16=r := by omega
  rcases h with h|h|h
  · exact ⟨y,z,x,by omega,h⟩
  · exact ⟨x,z,y,by omega,h⟩
  · exact ⟨x,y,z,hs,h⟩

private lemma mixed_screen {k n : ℕ} (hn : n=2*k ∨ n=2*k+1)
    (hs : ∃ x y z : ℕ, x^2+y^2+z^2=16*k+14) :
    ∃ i m : ℕ, n=1*m+2*((i+1)*(i+2)/4) ∧
      ∀ q ∈ (16*m+10).primeFactors, q%4=3 → Even (padicValNat q (16*m+10)) := by
  obtain ⟨x,y,z,hxyz⟩ := hs
  let r := if n=2*k then 9 else 1
  obtain ⟨u,v,w,hu,hw⟩ := choose_square hxyz (r:=r) (by dsimp [r]; split <;> simp)
  have hmem := floorSquare (x:=w) (by dsimp [r] at hw; split at hw <;> omega)
  obtain ⟨i,hi⟩ := index_of_mem hmem
  change w^2/16=(i+1)*(i+2)/4 at hi
  let m := n-2*(w^2/16)
  have h : n=m+2*(w^2/16) ∧ 16*m+10=2*(u^2+v^2) := by
    dsimp [m,r] at *
    split at hw <;> omega
  refine ⟨i,m,by omega,Nat.eq_sq_add_sq_iff.mp ?_⟩
  by_cases hv : v≤u
  · refine ⟨u+v,u-v,?_⟩
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hv
    rw [h.2,Nat.add_sub_cancel_left]; ring
  · refine ⟨v+u,v-u,?_⟩
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hv)
    rw [h.2,Nat.add_sub_cancel_left]; ring

private lemma good_floor {x : ℕ} (hx : x%8=1 ∨ x%8=3) : x^2/16∈S := by
  apply floorSquare
  have he : x=8*(x/8)+x%8 := by omega
  have h : x^2=(4*(x/8)^2+(x/8)*(x%8))*16+(x%8)^2 := by
    calc
      x^2 = (8*(x/8)+x%8)^2 := congrArg (·^2) he
      _ = _ := by ring
  rcases hx with hx|hx <;> rw [hx] at h <;> norm_num at h <;> omega

def H1 : Prop := ∀ k : ℕ, ∃ x y z : ℕ, x^2+y^2+z^2=16*k+14

def H2 : Prop :=
  let ok (x : ℕ) := x%8=1 ∨ x%8=3
  let pairs : Finset (ℕ × ℕ) := {(1,3),(1,4),(1,5),(1,6),(1,8),(1,9),(2,1)}
  ∀ ad ∈ pairs, ∀ n : ℕ, 4096<n →
    (¬∃ x y z : ℕ, ok x ∧ ok y ∧ ok z ∧ n=ad.1*(x^2/16+y^2/16)+ad.2*(z^2/16)) →
    ∃ r ∈ S, ∃ s ∈ S, ∃ t ∈ S, n=ad.1*(r+s)+ad.2*t

theorem main : H1 → H2 → OMA.R_oeis_a256587_R1.H2 := by
  intro hleg hrest
  rintro ⟨a,d⟩ had n hn noMixed
  by_cases hone : (a,d)=(1,2)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hone
    exact (noMixed (mixed_screen (k:=n/2) (by omega) (hleg _))).elim
  have hpair : (a,d)∈({(1,3),(1,4),(1,5),(1,6),(1,8),(1,9),(2,1)} : Finset (ℕ × ℕ)) := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at had ⊢
    tauto
  let ok (x : ℕ) := x%8=1 ∨ x%8=3
  have rep : ∃ r ∈ S, ∃ s ∈ S, ∃ t ∈ S, n=a*(r+s)+d*t := by
    by_cases h : ∃ x y z : ℕ, ok x ∧ ok y ∧ ok z ∧ n=a*(x^2/16+y^2/16)+d*(z^2/16)
    · obtain ⟨x,y,z,hx,hy,hz,he⟩ := h
      exact ⟨_,good_floor hx,_,good_floor hy,_,good_floor hz,he⟩
    · exact hrest (a,d) hpair n hn h
  obtain ⟨r,hr,s,hs,t,ht,he⟩ := rep
  obtain ⟨i,rfl⟩ := index_of_mem ht
  obtain ⟨x,p,hp,hx⟩ := liftOfMem hr
  obtain ⟨y,q,hq,hy⟩ := liftOfMem hs
  have eq : p=q := by
    by_contra hne
    apply noMixed
    exact ⟨i,r+s,he,Nat.eq_sq_add_sq_iff.mp ⟨x,y,by omega⟩⟩
  subst q
  exact ⟨i,r+s,p,he,hp,toShell (by omega) (by omega) hx hy (by simp) (by omega) (by omega)⟩

end OMA.R_oeis_a256587_R1_H2_R1
