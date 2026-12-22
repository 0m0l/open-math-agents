import OMAStatements.S_oeis_a291150

/-!
Prime triples for A291150. A norm with two triples supplies an entire
family by varying w. The family with norm 9 is due to @vavo (desk
#1948826). The other four use distinct primes at each norm.
H1 checks the exact converse on Sun's list. H2 asks for two distinct
square shifts hitting the ternary support off these families and list.
-/
namespace OMA.R_oeis_a291150_R2
open OMA.S_oeis_a291150

def H1 : Prop := ∀ n ∈ ({0,1,2,3,5,7,11,14,15,21,23,35,41,43,59,71,309,435} : Finset ℕ), a n = 1

def H2 : Prop :=
  ∀ n : ℕ, n ∉ ({0,1,2,3,5,7,11,14,15,21,23,35,41,43,59,71,309,435} : Finset ℕ) →
    (∀ m ∈ ({4,20,29,37,65} : Finset ℕ), ∀ w : ℕ, n ≠ m+2*w^2) →
    ∃ r s : ℕ, r ≠ s ∧
      ∀ w ∈ ({r,s} : Finset ℕ), ∃ m : ℕ, n = m+2*w^2 ∧
        ∃ x y z : ℕ, x ≤ y ∧ y ≤ z ∧ x^2+y^2+z^2 = 2*m+1 ∧
          (2^x+2^y+2^z+1).Prime

private theorem more {n : ℕ} (u v : ℕ × ℕ × ℕ × ℕ)
    (hu : P n u.1 u.2.1 u.2.2.1 u.2.2.2) (hv : P n v.1 v.2.1 v.2.2.1 v.2.2.2)
    (ne : u ≠ v) : 1 < a n := by
  have fin : {p : ℕ × ℕ × ℕ × ℕ | P n p.1 p.2.1 p.2.2.1 p.2.2.2}.Finite := by
    apply (Set.finite_Iic (2*n+1,2*n+1,2*n+1,2*n+1)).subset
    rintro ⟨x,y,z,w⟩ h
    have e : x^2+y^2+z^2+4*w^2 = 2*n+1 := h.1
    change x ≤ 2*n+1 ∧ y ≤ 2*n+1 ∧ z ≤ 2*n+1 ∧ w ≤ 2*n+1
    exact ⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩
  exact (Set.one_lt_ncard fin).mpr ⟨u,hu,v,hv,ne⟩

theorem families (m : ℕ) (hm : m ∈ ({4,20,29,37,65} : Finset ℕ)) (w : ℕ) :
    1 < a (m+2*w^2) := by
  fin_cases hm
  · apply more (1, 2, 2, w) (0, 0, 3, w)
    · exact ⟨by norm_num; ring,by norm_num,by norm_num,by norm_num⟩
    · exact ⟨by norm_num; ring,by norm_num,by norm_num,by norm_num⟩
    · simp
  · apply more (3, 4, 4, w) (1, 2, 6, w)
    · exact ⟨by norm_num; ring,by norm_num,by norm_num,by norm_num⟩
    · exact ⟨by norm_num; ring,by norm_num,by norm_num,by norm_num⟩
    · simp
  · apply more (3, 5, 5, w) (1, 3, 7, w)
    · exact ⟨by norm_num; ring,by norm_num,by norm_num,by norm_num⟩
    · exact ⟨by norm_num; ring,by norm_num,by norm_num,by norm_num⟩
    · simp
  · apply more (5, 5, 5, w) (1, 5, 7, w)
    · exact ⟨by norm_num; ring,by norm_num,by norm_num,by norm_num⟩
    · exact ⟨by norm_num; ring,by norm_num,by norm_num,by norm_num⟩
    · simp
  · apply more (5, 5, 9, w) (1, 7, 9, w)
    · exact ⟨by norm_num; ring,by norm_num,by norm_num,by norm_num⟩
    · exact ⟨by norm_num; ring,by norm_num,by norm_num,by norm_num⟩
    · simp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a291150.main := by
  intro single support n
  by_cases h : n ∈ ({0,1,2,3,5,7,11,14,15,21,23,35,41,43,59,71,309,435} : Finset ℕ)
  · exact ⟨by rw [single n h]; decide,fun _ => h⟩
  suffices hh : 1 < a n from ⟨by omega, by omega⟩
  by_cases b : ∀ m ∈ ({4,20,29,37,65} : Finset ℕ), ∀ w : ℕ, n ≠ m+2*w^2
  · obtain ⟨r,s,ne,k⟩ := support n h b
    obtain ⟨i,hi,x,y,z,l,p,e,q⟩ := k r (by simp)
    obtain ⟨j,hj,c,d,f,g,t,a',u⟩ := k s (by simp)
    apply more (x,y,z,r) (c,d,f,s)
    · exact ⟨by change x^2+y^2+z^2+4*r^2=2*n+1; omega,l,p,q⟩
    · exact ⟨by change c^2+d^2+f^2+4*s^2=2*n+1; omega,g,t,u⟩
    · simp [ne]
  · push Not at b
    obtain ⟨m,hm,w,rfl⟩ := b
    exact families m hm w

end OMA.R_oeis_a291150_R2
