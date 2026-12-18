import OMAReductions.R_oeis_a263992_R1

/-!
For a shift z with z+1 prime, a certificate records the square
factor g² and a root of -2 modulo the remaining norm m. Different
scales or roots inequivalent up to sign give distinct witnesses.
For other shifts we keep the y+1 prime test and check one square.
The parameter g then records y, so a change of g still distinguishes
witnesses. The zero remainder is allowed with g=0 and m=1.
-/
namespace OMA.R_oeis_a263992_R1_H2_R2
open OMA.S_oeis_a263992

def H1 : Prop := ∀ (m : ℕ) (r : ℤ), 0 < m → (m:ℤ) ∣ r^2+2 →
    ∃ a b : ℤ, a^2+2*b^2=m ∧ (m:ℤ) ∣ a-b*r ∧ ∃ c d : ℤ, a*c+b*d=1

def H2 : Prop := ∀ n : ℕ, 10000 < n →
  let valid := fun (z g m : ℕ) (r : ℤ) =>
    0 < z ∧ ((z+1).Prime ∧ 0 < m ∧ (m:ℤ) ∣ r^2+2 ∧ n=g^2*m+z*z.totient ∨
      ¬ (z+1).Prime ∧ (g+1).Prime ∧ n=m^2+2*g^2+z*z.totient)
  ∃ z g m Z G M : ℕ, ∃ r s : ℤ, valid z g m r ∧ valid Z G M s ∧
    (z ≠ Z ∨ g ≠ G ∨ ((z+1).Prime ∧ 0 < g ∧ m=M ∧ ¬ (m:ℤ) ∣ r-s ∧ ¬ (m:ℤ) ∣ r+s))

theorem phi_sq {z : ℕ} (hz : 0 < z) : Nat.totient (z^2) = z*z.totient := by
  have e := Nat.totient_gcd_mul_totient_mul z z
  rw [Nat.gcd_self] at e
  rw [sq]
  apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hz)
  rw [e]; ring

private lemma finite (n : ℕ) :
    {t : ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2}.Finite := by
  apply (Set.finite_Iic (n,n,n)).subset
  rintro ⟨x,y,z⟩ ⟨hz,h,_⟩
  change x^2+2*y^2+Nat.totient (z^2)=n at h
  change 0 < z at hz
  rw [phi_sq hz] at h
  change x ≤ n ∧ y ≤ n ∧ z ≤ n
  have := Nat.le_mul_of_pos_right z (Nat.totient_pos.mpr hz)
  have := Nat.le_self_pow (by decide : 2 ≠ 0) x
  have := Nat.le_self_pow (by decide : 2 ≠ 0) y
  omega

private lemma scale_dvd {g G : ℕ} {a b c d : ℤ}
    (bez : a*c+b*d=1) (ha : G ∣ g*a.natAbs) (hb : G ∣ g*b.natAbs) : G ∣ g := by
  rw [← Int.natCast_dvd_natCast] at ha hb ⊢
  simp only [Nat.cast_mul] at ha hb
  have lift (x : ℤ) (h : (G:ℤ) ∣ (g:ℤ)*x.natAbs) : (G:ℤ) ∣ (g:ℤ)*x := by
    rw [← Int.dvd_natAbs,Int.natAbs_mul]
    simpa using h
  obtain ⟨i,hi⟩ := lift a ha
  obtain ⟨j,hj⟩ := lift b hb
  exact ⟨i*c+j*d,by linear_combination c*hi + d*hj - (g:ℤ)*bez⟩

private lemma root_unique {m a b c d r s : ℤ}
    (bez : a*c+b*d=1) (h : m ∣ a-b*r) (k : m ∣ a-b*s) : m ∣ r-s := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := k
  refine ⟨(r-s)*c*i+(c*r+d)*(j-i),?_⟩
  linear_combination (r-s)*c*hi + (c*r+d)*(hj-hi) - (r-s)*bez

private lemma roots {m a b c d r s A B : ℤ}
    (bez : a*c+b*d=1) (h : m ∣ a-b*r) (k : m ∣ A-B*s)
    (ha : a.natAbs=A.natAbs) (hb : b.natAbs=B.natAbs) :
    m ∣ r-s ∨ m ∣ r+s := by
  have ea : A=a ∨ A= -a := by omega
  have eb : B=b ∨ B= -b := by omega
  rcases ea with rfl|rfl <;> rcases eb with rfl|rfl
  · exact Or.inl (root_unique bez h k)
  · right
    rw [← sub_neg_eq_add]
    apply root_unique bez h
    convert k using 1; ring
  · right
    rw [← sub_neg_eq_add]
    apply root_unique bez h
    rw [show a-B*(-s) = -(-a-B*s) by ring]; exact dvd_neg.mpr k
  · left
    apply root_unique bez h
    rw [show a-b*s = -(-a- -b*s) by ring]; exact dvd_neg.mpr k

private def Data (z g m : ℕ) (r : ℤ) (x y : ℕ) : Prop :=
  ((z+1).Prime ∧ ∃ a b c d : ℤ, x=g*a.natAbs ∧ y=g*b.natAbs ∧
    (m:ℤ) ∣ a-b*r ∧ a*c+b*d=1) ∨ (¬ (z+1).Prime ∧ y=g)

private lemma decode (lattice : H1) (n z g m : ℕ) (r : ℤ)
    (h : 0 < z ∧ ((z+1).Prime ∧ 0 < m ∧ (m:ℤ) ∣ r^2+2 ∧ n=g^2*m+z*z.totient ∨
      ¬ (z+1).Prime ∧ (g+1).Prime ∧ n=m^2+2*g^2+z*z.totient)) :
    ∃ x y : ℕ, P n x y z ∧ Data z g m r x y := by
  obtain ⟨hz,h⟩ := h
  rcases h with ⟨hp,hm,hr,hn⟩|⟨hp,hg,hn⟩
  · obtain ⟨a,b,eq,dv,c,d,bez⟩ := lattice m r hm hr
    have norm : a.natAbs^2+2*b.natAbs^2=m := by
      have e : (a.natAbs:ℤ)^2+2*(b.natAbs:ℤ)^2=m := by
        rw [Int.natAbs_sq,Int.natAbs_sq,eq]
      exact_mod_cast e
    refine ⟨_,_,⟨hz,?_,Or.inr hp⟩,Or.inl ⟨hp,a,b,c,d,rfl,rfl,dv,bez⟩⟩
    rw [phi_sq hz,hn,← norm]; ring
  · exact ⟨m,g,⟨hz,by rw [phi_sq hz,hn],Or.inl hg⟩,Or.inr ⟨hp,rfl⟩⟩

private lemma distinguish {z g m G M x y : ℕ} {r s : ℤ}
    (a : Data z g m r x y) (b : Data z G M s x y)
    (ne : g ≠ G ∨ ((z+1).Prime ∧ 0 < g ∧ m=M ∧ ¬ (m:ℤ) ∣ r-s ∧ ¬ (m:ℤ) ∣ r+s)) : False := by
  rcases a with ⟨hp,i,j,c,d,hx,hy,h,bez⟩|⟨hp,rfl⟩ <;>
    rcases b with ⟨hq,I,J,C,D,hX,hY,k,Bez⟩|⟨hq,rfl⟩
  · have ex := hx.symm.trans hX
    have ey := hy.symm.trans hY
    have eq : g=G := Nat.dvd_antisymm
      (scale_dvd Bez (by rw [← ex]; exact dvd_mul_right _ _) (by rw [← ey]; exact dvd_mul_right _ _))
      (scale_dvd bez (by rw [ex]; exact dvd_mul_right _ _) (by rw [ey]; exact dvd_mul_right _ _))
    subst G
    obtain ⟨_,hg,rfl,nd,ns⟩ := ne.resolve_left (by simp)
    exact (roots bez h k (Nat.eq_of_mul_eq_mul_left hg ex) (Nat.eq_of_mul_eq_mul_left hg ey)).elim nd ns
  · exact hq hp
  · exact hp hq
  · exact hp (ne.resolve_left (by simp)).1

theorem main : H1 → H2 → OMA.R_oeis_a263992_R1.H2 := by
  intro lattice sieve n hn
  obtain ⟨z,g,m,Z,G,M,r,s,valid,other,ne⟩ := sieve n hn
  obtain ⟨x,y,p,a⟩ := decode lattice n z g m r valid
  obtain ⟨X,Y,q,b⟩ := decode lattice n Z G M s other
  have big : 1 < OMA.S_oeis_a263992.a n := by
    apply (Set.one_lt_ncard_iff (finite n)).mpr
    refine ⟨(x,y,z),(X,Y,Z),p,q,?_⟩
    intro e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    exact distinguish a b (ne.resolve_left (by simp))
  exact ⟨fun _ => by omega,fun he => by omega⟩

end OMA.R_oeis_a263992_R1_H2_R2
