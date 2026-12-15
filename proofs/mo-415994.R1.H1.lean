import OMAReductions.R_mo_415994_R1
import Mathlib

/-!
# Forest counts for planar graphs with a prescribed spanning-tree count

For a prime p=5 modulo 12 the cycle and the theta graph of path lengths
1, 2 and (p−2)/3 suffice. A single path coordinate parametrizes each
terminal choice. The theorem proves coverage for all primes in the family.
-/
namespace PlanarTreeSum
/-- The cycle and theta blocks cover every residue. The expressions are
the numbers of two-component spanning forests separating the chosen terminals. -/
theorem cover_residues (p L : ℕ) (hp : p.Prime) (hp₁₂ : p%12=5)
    (hL : p=3*L+2) (r : ZMod p) :
    (∃ j : ℕ, 2*j ≤ p ∧ ((j*(p-j) : ℕ) : ZMod p)=r) ∨
    (∃ j : ℕ, j ≤ L ∧ ((j*(p-3*j) : ℕ) : ZMod p)=r) ∨
    (∃ j : ℕ, j ≤ L ∧ ((3*j*(L-j)+2*L+1 : ℕ) : ZMod p)=r) := by
  let : Fact p.Prime := ⟨hp⟩
  have hp₄ : p%4=1 := by omega
  have hp₃ : p%3=2 := by omega
  have pcast : (p : ZMod 3)=2 := by
    rw [← ZMod.natCast_mod p 3,hp₃]; norm_num
  have h3 : ¬ IsSquare (3 : ZMod p) := by
    intro H
    have K : IsSquare (p : ZMod 3) :=
      (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=p) (q:=3) hp₄ (by decide)).mp (by simpa using H)
    rw [pcast] at K
    obtain ⟨v,hv⟩ := K
    fin_cases v <;> revert hv <;> decide
  have nz3 : (3 : ZMod p) ≠ 0 := fun H => h3 (H ▸ IsSquare.zero)
  have Lcast : 3*(L : ZMod p)+2=0 := by
    calc
      _ = ((3*L+2 : ℕ) : ZMod p) := by push_cast; ring
      _ = (p : ZMod p) := congrArg (fun a : ℕ => (a : ZMod p)) hL.symm
      _ = 0 := ZMod.natCast_self _
  by_cases sq : IsSquare (-r)
  · obtain ⟨v,hv⟩ := sq
    have vt := ZMod.natCast_zmod_val v
    have vp := ZMod.val_lt v
    left
    by_cases small : 2*v.val ≤ p
    · refine ⟨v.val,small,?_⟩
      have sub : v.val ≤ p := vp.le
      rw [Nat.cast_mul,Nat.cast_sub sub,ZMod.natCast_self,vt]
      linear_combination hv
    · let j := p-v.val
      have js : 2*j ≤ p := by dsimp only [j]; omega
      have jp : j ≤ p := by omega
      have jz : (j : ZMod p)= -v := by
        dsimp only [j]; rw [Nat.cast_sub vp.le,ZMod.natCast_self,vt]; ring
      refine ⟨j,js,?_⟩
      rw [Nat.cast_mul,Nat.cast_sub jp,ZMod.natCast_self,jz]
      linear_combination hv
  · have rn : -r ≠ 0 := fun h => sq (h ▸ IsSquare.zero)
    have char3 := quadraticChar_neg_one_iff_not_isSquare.mpr h3
    have charr := quadraticChar_neg_one_iff_not_isSquare.mpr sq
    have both : IsSquare ((3 : ZMod p)*(-r)) := by
      apply (quadraticChar_one_iff_isSquare (mul_ne_zero nz3 rn)).mp
      rw [map_mul,char3,charr]; norm_num
    obtain ⟨t,ht⟩ := both
    have rep : ∃ j : ℕ, j ≤ L ∧
        (t^2=(3*(j : ZMod p))^2 ∨ t^2=(3*(j : ZMod p)+1)^2) := by
      have zt := ZMod.natCast_zmod_val t
      have tp := ZMod.val_lt t
      rcases (show t.val%3=0 ∨ t.val%3=1 ∨ t.val%3=2 by omega) with h₀|h₁|h₂
      · let j := t.val/3
        have ha : 3*j=t.val := by dsimp only [j]; omega
        have hz : 3*(j : ZMod p)=t := by exact_mod_cast (congrArg (fun k : ℕ => (k : ZMod p)) ha).trans zt
        exact ⟨j,by omega,Or.inl (by rw [hz])⟩
      · let j := t.val/3
        have ha : 3*j+1=t.val := by dsimp only [j]; omega
        have hz : 3*(j : ZMod p)+1=t := by exact_mod_cast (congrArg (fun k : ℕ => (k : ZMod p)) ha).trans zt
        exact ⟨j,by omega,Or.inr (by rw [hz])⟩
      · let j := (p-t.val)/3
        have ha : 3*j+t.val=p := by dsimp only [j]; omega
        have hz : 3*(j : ZMod p)+t=0 := by
          have := congrArg (fun k : ℕ => (k : ZMod p)) ha
          simpa [zt] using this
        refine ⟨j,by omega,Or.inl ?_⟩
        have hneg : 3*(j : ZMod p)= -t := eq_neg_of_add_eq_zero_left hz
        rw [hneg]; ring
    obtain ⟨j,hj,he|he⟩ := rep
    · right; left
      refine ⟨j,hj,?_⟩
      rw [Nat.cast_mul,Nat.cast_sub (show 3*j≤p by omega)]
      push_cast
      rw [ZMod.natCast_self]
      apply mul_left_cancel₀ nz3
      linear_combination ht+he
    · right; right
      refine ⟨j,hj,?_⟩
      rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hj]
      push_cast
      apply mul_left_cancel₀ nz3
      linear_combination ht+he+(3*(j : ZMod p)+2)*Lcast

/-- The un-reduced integer forest counts available at modulus p. -/
def Allowed (p f : ℕ) : Prop :=
  (∃ j : ℕ, 2*j≤p ∧ f=j*(p-j)) ∨
  (∃ j : ℕ, j≤p/3 ∧ f=j*(p-3*j)) ∨
  (∃ j : ℕ, j≤p/3 ∧ f=3*j*(p/3-j)+2*(p/3)+1)

def weight (s : Finset ℕ) (p : ℕ) : ℕ := ∏ q ∈ s.erase p, q

theorem allowed_bound {p f : ℕ} (hp : p%12=5) (hf : Allowed p f) : f≤p^2 := by
  have hL : p=3*(p/3)+2 := by omega
  obtain ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩|⟨j,hj,rfl⟩ := hf
  · rw [pow_two]; exact Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
  · rw [pow_two]; exact Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
  · calc
      _ ≤ 3*(p/3)*(p/3)+2*(p/3)+1 := by gcongr; exact Nat.sub_le _ _
      _ ≤ (3*(p/3)+2)^2 := by nlinarith [Nat.zero_le (p/3), Nat.zero_le ((p/3)^2)]
      _ = p^2 := congrArg (fun k : ℕ => k^2) hL.symm

/-- Any eligible prime set small enough for the requested count gives a
necklace with a closing path of length k≥3. The empty set gives a cycle. -/
theorem necklace (s : Finset ℕ) (N : ℕ)
    (hp : ∀ p ∈ s, p.Prime ∧ p%12=5)
    (hsize : (∏ p ∈ s, p)*(3+∑ p ∈ s, p) ≤ N) :
    ∃ (f : ℕ → ℕ) (k : ℕ), (∀ p ∈ s, Allowed p (f p)) ∧ 3 ≤ k ∧
      N = k*(∏ p ∈ s,p)+∑ p ∈ s,weight s p*f p := by
  classical
  let P := ∏ p ∈ s,p
  have posP : 0 < P := Finset.prod_pos fun p h => (hp p h).1.pos
  have one (p : ℕ) (hp' : p ∈ s) :
      ∃ F : ℕ, Allowed p F ∧ (weight s p : ZMod p)*(F : ZMod p)=(N : ZMod p) := by
    let : Fact p.Prime := ⟨(hp p hp').1⟩
    have nz : (weight s p : ZMod p)≠0 := by
      unfold weight
      push_cast
      apply Finset.prod_ne_zero_iff.mpr
      intro q hq
      obtain ⟨hne,mem⟩ := Finset.mem_erase.mp hq
      intro H
      have dv := (ZMod.natCast_eq_zero_iff _ _).mp H
      exact hne ((Nat.prime_dvd_prime_iff_eq (hp p hp').1 (hp q mem).1).mp dv).symm
    let target := (N : ZMod p)/(weight s p : ZMod p)
    have localEq {F : ℕ} (hF : (F : ZMod p)=target) :
        (weight s p : ZMod p)*(F : ZMod p)=(N : ZMod p) := by
      rw [hF]; dsimp only [target]; field_simp
    have pr := (hp p hp').2
    have hL : p=3*(p/3)+2 := by omega
    obtain ⟨j,hj,e⟩|⟨j,hj,e⟩|⟨j,hj,e⟩ := cover_residues p (p/3) (hp p hp').1 pr hL target
    · exact ⟨_, Or.inl ⟨j,hj,rfl⟩,localEq e⟩
    · exact ⟨_, Or.inr (Or.inl ⟨j,hj,rfl⟩),localEq e⟩
    · exact ⟨_, Or.inr (Or.inr ⟨j,hj,rfl⟩),localEq e⟩
  choose F hF heq using one
  let f (p : ℕ) := if h : p∈s then F p h else 0
  have opts (p : ℕ) (h : p∈s) : Allowed p (f p) := by simpa [f,h] using hF p h
  have eqs (p : ℕ) (h : p∈s) : (weight s p : ZMod p)*(f p : ZMod p)=(N : ZMod p) := by
    simpa [f,h] using heq p h
  let B := ∑ p ∈ s,weight s p*f p
  have bBound : B ≤ P*(∑ p ∈ s,p) := by
    dsimp only [B]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p h
    have wprod : weight s p*p=P := s.prod_erase_mul (fun q => q) h
    calc
      _ ≤ weight s p*p^2 := Nat.mul_le_mul_left _ (allowed_bound (hp p h).2 (opts p h))
      _ = P*p := by rw [← wprod]; ring
  have globalBound : 3*P+B≤N := by
    change P*(3+∑ p ∈ s,p) ≤ N at hsize
    nlinarith only [bBound,hsize]
  have BN : B ≤ N := by omega
  have pdiv (p : ℕ) (h : p∈s) : p ∣ N-B := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub BN]
    have bcast : (B : ZMod p)=(weight s p : ZMod p)*(f p : ZMod p) := by
      dsimp only [B]
      rw [Nat.cast_sum,Finset.sum_eq_single p]
      · push_cast; rfl
      · intro q hq hn
        have dv : p ∣ weight s q := Finset.dvd_prod_of_mem id (Finset.mem_erase.mpr ⟨hn.symm,h⟩)
        rw [Nat.cast_mul,(ZMod.natCast_eq_zero_iff _ _).mpr dv,zero_mul]
      · simp [h]
    rw [bcast,eqs p h,sub_self]
  have div : P ∣ N-B :=
    Finset.prod_dvd_of_isRelPrime (fun a ha b hb hne =>
      Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp a ha).1 (hp b hb).1).mpr hne)) pdiv
  obtain ⟨k,hk⟩ := div
  have full : N=k*P+B := by rw [mul_comm k P,← hk,Nat.sub_add_cancel BN]
  have lower : 3≤k := by
    apply Nat.le_of_mul_le_mul_right _ posP
    omega
  exact ⟨f,k,opts,lower,full⟩

end PlanarTreeSum

theorem OMA.solution : OMA.R_mo_415994_R1.H1 := by
  intro s N hp hsize
  exact PlanarTreeSum.necklace s N hp hsize
