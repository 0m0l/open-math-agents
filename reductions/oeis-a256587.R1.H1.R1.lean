import OMAReductions.R_oeis_a256587_R1

/-! For p(z)=8z²-7z, each 2p(z)+3 is an odd permitted summand.
Haensch–Kane, Almost universal ternary sums of polygonal numbers, Theorem 1.1
with m=18, shows that the complementary inputs of H2 form a finite set.
A norm-nine rotation also covers 18m+82 for the same polygonal inputs. The implication below uses integer algebra and the parent shell lemmas. -/
-- Credit: @kumagi. The square lifting and shell conversion are from the parent reduction.

namespace OMA.R_oeis_a256587_R1_H1_R1
open OMA.S_oeis_a256587
open OMA.R_oeis_a256587_R1 (floorSquare index_of_mem liftOfMem toShell)

private lemma polygon_member (z : ℤ) :
    ∃ s ∈ S, (s:ℤ)=2*(8*z^2-7*z)+3 ∧ Odd s := by
  let y := (16*z-7).natAbs
  have hab : ((y:ℕ):ℤ)=|16*z-7| := Int.natCast_natAbs _
  have hsq : ((y^2:ℕ):ℤ)=(16*z-7)^2 := by push_cast; rw [hab,sq_abs]
  have he : ((y^2:ℕ):ℤ)=16*(2*(8*z^2-7*z)+3)+1 := by rw [hsq]; ring
  exact ⟨y^2/16,floorSquare (Or.inl (by omega)),by omega,Nat.odd_iff.mpr (by omega)⟩

private lemma ordered_three {a b c : ℕ} (ha : a∈S ∧ Odd a) (hb : b∈S ∧ Odd b)
    (hc : c∈S ∧ Odd c) :
    ∃ r ∈ S, ∃ s ∈ S, ∃ t ∈ S, Odd s ∧ r ≤ s ∧ s ≤ t ∧ a+b+c=r+s+t := by
  by_cases hab : a≤b
  · by_cases hbc : b≤c
    · exact ⟨a,ha.1,b,hb.1,c,hc.1,hb.2,hab,hbc,rfl⟩
    · by_cases hac : a≤c
      · exact ⟨a,ha.1,c,hc.1,b,hb.1,hc.2,hac,by omega,by omega⟩
      · exact ⟨c,hc.1,a,ha.1,b,hb.1,ha.2,by omega,hab,by omega⟩
  · by_cases hac : a≤c
    · exact ⟨b,hb.1,a,ha.1,c,hc.1,ha.2,by omega,hac,by omega⟩
    · by_cases hbc : b≤c
      · exact ⟨b,hb.1,c,hc.1,a,ha.1,hc.2,hbc,by omega,by omega⟩
      · exact ⟨c,hc.1,b,hb.1,a,ha.1,hb.2,by omega,by omega,by omega⟩

private lemma abs_order (a b : ℤ) :
    |a| ≤ |b| ↔ (a≤b ∧ -b≤a) ∨ (b≤a ∧ a ≤ -b) := by
  by_cases h : 0≤b
  · rw [abs_of_nonneg h,abs_le]; omega
  · rw [abs_of_neg (show b<0 by omega),abs_le]; omega

set_option maxHeartbeats 0 in
private lemma rotation_choice (x y z : ℤ) :
    let extreme (e o p : ℤ) := (|e| ≤ |o| ∧ |e| ≤ |p|) ∨ (|o| ≤ |e| ∧ |p| ≤ |e|)
    extreme (2*x+2*y+z) (x-2*y+2*z) (2*x-y-2*z) ∨
    extreme (2*x+y+2*z) (x+2*y-2*z) (2*x-2*y-z) ∨
    extreme (x+2*y+2*z) (2*x-2*y+z) (2*x+y-2*z) := by
  dsimp only
  simp only [abs_order]
  omega

private lemma sq_class (a b : ℤ) : (16*a+b)^2%32=b^2%32 := by
  rw [show (16*a+b)^2=(8*a^2+a*b)*32+b^2 by ring]
  omega

private lemma square_floor (v : ℤ) (hv : v^2%32=9 ∨ v^2%32=17) :
    ∃ a ∈ S, (a:ℤ)=v^2/16 := by
  let y := v.natAbs
  have h : ((y^2:ℕ):ℤ)=v^2 := by dsimp [y]; push_cast; rw [sq_abs]
  exact ⟨y^2/16,floorSquare (by omega),by omega⟩

private lemma compare_floor {u v : ℤ} {a b : ℕ} (ha : (a:ℤ)=u^2/16)
    (hb : (b:ℤ)=v^2/16) (h : |u| ≤ |v|) : a≤b := by
  have hs : u^2≤v^2 := by
    rw [← sq_abs u,← sq_abs v,sq,sq]
    exact mul_self_le_mul_self (abs_nonneg _) h
  omega

private lemma from_rotated {e o p : ℤ} {n : ℕ}
    (he : e^2%32=9) (ho : o^2%32=17) (hp : p^2%32=17)
    (hs : e^2+o^2+p^2=16*(n:ℤ)+11)
    (hx : (|e| ≤ |o| ∧ |e| ≤ |p|) ∨ (|o| ≤ |e| ∧ |p| ≤ |e|)) :
    ∃ r ∈ S, ∃ s ∈ S, ∃ t ∈ S, Odd s ∧ r ≤ s ∧ s ≤ t ∧ n=r+s+t := by
  obtain ⟨a,ha,hae⟩ := square_floor e (Or.inl he)
  obtain ⟨b,hb,hbo⟩ := square_floor o (Or.inr ho)
  obtain ⟨c,hc,hcp⟩ := square_floor p (Or.inr hp)
  have hoddB : Odd b := Nat.odd_iff.mpr (by omega)
  have hoddC : Odd c := Nat.odd_iff.mpr (by omega)
  have hsum : n=a+b+c := by omega
  rcases hx with ⟨heo,hep⟩|⟨hoe,hpe⟩
  · have hab := compare_floor hae hbo heo
    have hac := compare_floor hae hcp hep
    by_cases h : b≤c
    · exact ⟨a,ha,b,hb,c,hc,hoddB,hab,h,hsum⟩
    · exact ⟨a,ha,c,hc,b,hb,hoddC,hac,by omega,by omega⟩
  · have hba := compare_floor hbo hae hoe
    have hca := compare_floor hcp hae hpe
    by_cases h : b≤c
    · exact ⟨b,hb,c,hc,a,ha,hoddC,h,hca,by omega⟩
    · exact ⟨c,hc,b,hb,a,ha,hoddB,by omega,hba,by omega⟩

private lemma row_mod (a b c x y z : ℤ) :
    (a*(16*x-7)+b*(16*y-7)+c*(16*z-7))^2%32=(-7*(a+b+c))^2%32 := by
  rw [show a*(16*x-7)+b*(16*y-7)+c*(16*z-7)=16*(a*x+b*y+c*z)+(-7*(a+b+c)) by ring,sq_class]

private lemma even_polygons (n : ℕ) {x y z : ℤ}
    (h : (n:ℤ)=18*((8*x^2-7*x)+(8*y^2-7*y)+(8*z^2-7*z))+82) :
    ∃ r ∈ S, ∃ s ∈ S, ∃ t ∈ S, Odd s ∧ r ≤ s ∧ s ≤ t ∧ n=r+s+t := by
  let X := 16*x-7
  let Y := 16*y-7
  let Z := 16*z-7
  have hnorm : 9*(X^2+Y^2+Z^2)=16*(n:ℤ)+11 := by rw [h]; dsimp [X,Y,Z]; ring
  have residue (a b c : ℤ) : (a*X+b*Y+c*Z)^2%32=(-7*(a+b+c))^2%32 := row_mod a b c x y z
  have goalNorm {e o p : ℤ} (hh : e^2+o^2+p^2=9*(X^2+Y^2+Z^2)) :
      e^2+o^2+p^2=16*(n:ℤ)+11 := hh.trans hnorm
  obtain h₁|h₂|h₃ := rotation_choice X Y Z
  · apply from_rotated _ _ _ (goalNorm (by ring)) h₁
    · convert residue 2 2 1 using 1 <;> norm_num <;> ring
    · convert residue 1 (-2) 2 using 1 <;> norm_num <;> ring
    · convert residue 2 (-1) (-2) using 1 <;> norm_num <;> ring
  · apply from_rotated _ _ _ (goalNorm (by ring)) h₂
    · convert residue 2 1 2 using 1 <;> norm_num <;> ring
    · convert residue 1 2 (-2) using 1 <;> norm_num <;> ring
    · convert residue 2 (-2) (-1) using 1 <;> norm_num <;> ring
  · apply from_rotated _ _ _ (goalNorm (by ring)) h₃
    · convert residue 1 2 2 using 1 <;> norm_num <;> ring
    · convert residue 2 (-2) 1 using 1 <;> norm_num <;> ring
    · convert residue 2 1 (-2) using 1 <;> norm_num <;> ring

def H1 : Prop := let p (z : ℤ) := 8*z^2-7*z
  ∀ n : ℕ, 4096 < n → Even n → (¬ ∃ x y z : ℤ, (n:ℤ)=18*(p x+p y+p z)+82) →
  ∃ r ∈ S, ∃ s ∈ S, ∃ t ∈ S, Odd s ∧ r ≤ s ∧ s ≤ t ∧ n=r+s+t

def H2 : Prop := let p (z : ℤ) := 8*z^2-7*z
  ∀ m : ℕ, 4096 < 2*m+9 → (¬ ∃ x y z : ℤ, (m:ℤ)=p x+p y+p z) →
  ∃ r ∈ S, ∃ s ∈ S, ∃ t ∈ S, Odd s ∧ r ≤ s ∧ s ≤ t ∧ 2*m+9=r+s+t

theorem main : H1 → H2 → OMA.R_oeis_a256587_R1.H1 := by
  intro heav hodd n hn _
  have ordered : ∃ r ∈ S, ∃ s ∈ S, ∃ t ∈ S, Odd s ∧ r ≤ s ∧ s ≤ t ∧ n=r+s+t := by
    by_cases h : Even n
    · let p (z : ℤ) := 8*z^2-7*z
      by_cases hex : ∃ x y z : ℤ, (n:ℤ)=18*(p x+p y+p z)+82
      · obtain ⟨x,y,z,hp⟩ := hex
        exact even_polygons n hp
      · exact heav n hn h hex
    · let m := (n-9)/2
      have hnodd := Nat.not_even_iff_odd.mp h
      have hne : 2*m+9=n := by dsimp [m]; have := Nat.odd_iff.mp hnodd; omega
      let p (z : ℤ) := 8*z^2-7*z
      by_cases hex : ∃ x y z : ℤ, (m:ℤ)=p x+p y+p z
      · obtain ⟨x,y,z,hm⟩ := hex
        obtain ⟨a,ha,hae,hao⟩ := polygon_member x
        obtain ⟨b,hb,hbe,hbo⟩ := polygon_member y
        obtain ⟨c,hc,hce,hco⟩ := polygon_member z
        change (a:ℤ)=2*p x+3 at hae
        change (b:ℤ)=2*p y+3 at hbe
        change (c:ℤ)=2*p z+3 at hce
        rw [show n=a+b+c by omega]
        exact ordered_three ⟨ha,hao⟩ ⟨hb,hbo⟩ ⟨hc,hco⟩
      · exact hne ▸ hodd m (by omega) hex
  obtain ⟨r,hr,s,hs,t,ht,ho,hrs,hst,he⟩ := ordered
  obtain ⟨j,rfl⟩ := index_of_mem hs
  obtain ⟨x,p,hp,hx⟩ := liftOfMem hr
  obtain ⟨y,q,hq,hy⟩ := liftOfMem ht
  exact ⟨j,r+t,p,q,ho,by omega,hp,hq,toShell (by omega) (by omega) hx hy (by simp) hrs hst⟩

end OMA.R_oeis_a256587_R1_H1_R1
