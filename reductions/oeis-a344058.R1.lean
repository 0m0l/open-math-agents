import OMAStatements.S_oeis_a344058

namespace OMA.R_oeis_a344058_R1

/-- Cover odd levels using a bounded first norm or an unrestricted second norm. -/
def H1 : Prop := ∀ n : ℕ, 3 < n → Odd n →
  (∃ k u r : ℕ, 2^k < n ∧ u < n ∧ 2*2^k < n+u ∧
    u^2+2*r^2 = n^2+2*2^k*(n-2^k)) ∨
  ∃ k u r : ℕ, u^2+12*r^2+8*(2^k)^2=9*n^2

/-- At levels missed by the first norm, find a representative of the second
norm in the residue class and open interval corresponding to positive parts. -/
def H2 : Prop := ∀ n : ℕ, 3 < n → Odd n →
  (¬ ∃ k u r : ℕ, 2^k < n ∧ u < n ∧ 2*2^k < n+u ∧
    u^2+2*r^2 = n^2+2*2^k*(n-2^k)) →
  (∃ k u r : ℕ, u^2+12*r^2+8*(2^k)^2=9*n^2) →
  ∃ (k r : ℕ) (v : ℤ), let s : ℤ := 2^k
    v^2+12*(r:ℤ)^2+8*s^2=9*(n:ℤ)^2 ∧
    0 < v+3*n-2*s ∧ v+3*n-2*s < 6*(n-s) ∧ 6 ∣ v+3*n-2*s

lemma first_norm {n k u r : ℕ} (odd : Odd n) (hs : 2^k < n) (hu : u < n)
    (lo : 2*2^k < n+u) (eq : u^2+2*r^2=n^2+2*2^k*(n-2^k)) :
    ∃ x y z : ℕ, 0<x ∧ 0<y ∧ 0<z ∧ n=x+y+z ∧
      IsSquare (x*y+2*y*z+3*z*x) ∧ ((∃ j : ℕ, x=2^j) ∨ ∃ j : ℕ, y=2^j) := by
  obtain ⟨t,ht⟩ := odd
  have ou : u%2=1 := by
    by_contra! no
    obtain ⟨b,hb⟩ : Even u := ⟨u/2,by omega⟩
    rw [hb,ht] at eq
    ring_nf at eq
    omega
  let z := (n-u)/2
  let y := n-2^k-z
  have lin : 2*z+u=n := by dsimp [z]; omega
  have ly : 2^k+y+z=n := by dsimp [y]; omega
  refine ⟨2^k,y,z,by positivity,by dsimp [y]; omega,by omega,ly.symm,⟨r,?_⟩,Or.inl ⟨k,rfl⟩⟩
  have diff : n-2^k=y+z := by omega
  rw [diff] at eq
  nlinarith [congrArg (·^2) ly,congrArg (·^2) lin,
    congrArg (fun a : ℕ => a*z) ly,congrArg (fun a : ℕ => a*z) lin]

lemma second_norm {n k r : ℕ} {v : ℤ}
    (eq : v^2+12*(r:ℤ)^2+8*((2:ℤ)^k)^2=9*(n:ℤ)^2)
    (pos : 0 < v+3*n-2*(2:ℤ)^k)
    (lt : v+3*n-2*(2:ℤ)^k < 6*((n:ℤ)-2^k)) (dvd : 6 ∣ v+3*n-2*(2:ℤ)^k) :
    ∃ x y z : ℕ, 0<x ∧ 0<y ∧ 0<z ∧ n=x+y+z ∧
      IsSquare (x*y+2*y*z+3*z*x) ∧ ((∃ j : ℕ, x=2^j) ∨ ∃ j : ℕ, y=2^j) := by
  obtain ⟨z,hz⟩ := dvd
  let x := (n:ℤ)-2^k-z
  have zp : 0<z := by omega
  have xp : 0<x := by dsimp [x]; omega
  have lin : (n:ℤ)=x+2^k+z := by dsimp [x]; ring
  have ev : v=6*z-3*(n:ℤ)+2*(2:ℤ)^k := by omega
  rw [ev,lin] at eq
  have sq : x*2^k+2*(2:ℤ)^k*z+3*z*x=(r:ℤ)*r := by nlinarith only [eq]
  refine ⟨x.toNat,2^k,z.toNat,by omega,by positivity,by omega,?_,⟨r,?_⟩,Or.inr ⟨k,rfl⟩⟩
  · exact_mod_cast (show (n:ℤ)=(x.toNat:ℤ)+(2:ℤ)^k+z.toNat by simpa [Int.toNat_of_nonneg xp.le,Int.toNat_of_nonneg zp.le] using lin)
  · zify
    simpa [Int.toNat_of_nonneg xp.le,Int.toNat_of_nonneg zp.le] using sq

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a344058.main := by
  intro cover sector n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with ⟨m,hm⟩|odd
    · by_cases small : m ≤ 3
      · have : n=4 ∨ n=6 := by omega
        rcases this with rfl|rfl
        · exact ⟨1,2,1,by decide,by decide,by decide,rfl,⟨3,rfl⟩,Or.inl ⟨0,rfl⟩⟩
        · exact ⟨3,1,2,by decide,by decide,by decide,rfl,⟨5,rfl⟩,Or.inr ⟨0,rfl⟩⟩
      obtain ⟨x,y,z,hx,hy,hz,lin,⟨r,sq⟩,pow⟩ := ih m (by omega) (by omega)
      refine ⟨2*x,2*y,2*z,by omega,by omega,by omega,by omega,⟨2*r,by nlinarith only [sq]⟩,?_⟩
      rcases pow with ⟨j,rfl⟩|⟨j,rfl⟩
      · exact Or.inl ⟨j+1,by rw [pow_succ,Nat.mul_comm]⟩
      · exact Or.inr ⟨j+1,by rw [pow_succ,Nat.mul_comm]⟩
    · by_cases first : ∃ k u r : ℕ, 2^k < n ∧ u < n ∧ 2*2^k < n+u ∧
          u^2+2*r^2=n^2+2*2^k*(n-2^k)
      · obtain ⟨k,u,r,hs,hu,lo,eq⟩ := first
        exact first_norm odd hs hu lo eq
      · obtain ⟨k,r,v,eq,hp,lt,dvd⟩ := sector n hn odd first ((cover n hn odd).resolve_left first)
        exact second_norm eq hp lt dvd

end OMA.R_oeis_a344058_R1
