import OMAReductions.R_oeis_a343950_R1

/-! Zhi-Wei Sun notes closure under doubling in https://oeis.org/A343950.
When both power coordinates coincide at 2u, factoring the difference
of squares gives (w-x)(w+x)=36u². In particular every factorization
a*b=9u², a<b gives x=b-a and w=b+a. After taking out these families
and descending by doubling, only two odd residue classes remain. -/

namespace OMA.R_oeis_a343950_R1_H2_R1

private def Diagonal (n : ℕ) : Prop :=
  ∃ k a b : ℕ, a < b ∧ a * b = 9 * (2^k)^2 ∧ n + a = 4 * 2^k + b

/-- Certificate obtained by putting d = w-x, eliminating both x and w. -/
private def Gap (n : ℕ) : Prop := ∃ y z d k : ℕ, 0 < y ∧ 0 < z ∧ y + z < n ∧
  (y = 2^(k+1) ∨ z = 2^(k+1)) ∧ d*(2*n+d) = 4*y^2 + 5*z^2 + 2*d*(y+z)

private def Rep (n : ℕ) : Prop := ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
  x+y+z=n ∧ (∃ k : ℕ, 1 ≤ k ∧ (y=2^k ∨ z=2^k)) ∧ IsSquare (x^2+4*y^2+5*z^2)

private theorem diagonal {n : ℕ} (h : Diagonal n) : Rep n := by
  obtain ⟨k,a,b,hab,hm,hn⟩ := h
  let u := 2^k
  change a*b = 9*u^2 at hm
  change n+a=4*u+b at hn
  have hp : 0 < u := by dsimp [u]; positivity
  have ha : b-a+a=b := Nat.sub_add_cancel hab.le
  refine ⟨b-a,2*u,2*u,by omega,by omega,by omega,by omega,
    ⟨k+1,by omega,Or.inl (by simp [pow_succ,u,Nat.mul_comm])⟩,b+a,?_⟩
  nlinarith only [hm, congrArg (fun t : ℕ => t*t) ha, congrArg (fun t : ℕ => t*a) ha]

private theorem fromGap {n : ℕ} (h : Gap n) : Rep n := by
  obtain ⟨y,z,d,k,hy,hz,hlt,hk,hd⟩ := h
  have he : n-(y+z)+(y+z)=n := Nat.sub_add_cancel hlt.le
  refine ⟨n-(y+z),y,z,by omega,hy,hz,by omega,⟨k+1,by omega,hk⟩,n-(y+z)+d,?_⟩
  nlinarith only [hd, congrArg (fun t : ℕ => t*d) he]

private theorem twice {n : ℕ} (h : Rep n) : Rep (2*n) := by
  obtain ⟨x,y,z,hx,hy,hz,hn,⟨k,hk,hp⟩,w,hw⟩ := h
  refine ⟨2*x,2*y,2*z,by omega,by omega,by omega,by omega,⟨k+1,by omega,?_⟩,2*w,?_⟩
  · rcases hp with h|h
    · exact Or.inl (by rw [h,pow_succ,Nat.mul_comm])
    · exact Or.inr (by rw [h,pow_succ,Nat.mul_comm])
  · nlinarith only [hw]

private theorem smallEven (n : ℕ) (hn : 7 < n) (hb : n < 16) (he : n % 2 = 0) : Rep n := by
  have cert (x y w : ℕ) (hx : 0<x) (hy : 0<y) (eq : x+y+2=n)
      (sq : x^2+4*y^2+5*2^2=w*w) : Rep n :=
    ⟨x,y,2,hx,hy,by decide,eq,⟨1,by decide,Or.inr rfl⟩,w,sq⟩
  rcases (by omega : n=8 ∨ n=10 ∨ n=12 ∨ n=14) with h|h|h|h
  · exact cert 1 5 11 (by decide) (by decide) (by omega) (by decide)
  · exact cert 4 4 10 (by decide) (by decide) (by omega) (by decide)
  · exact cert 3 7 15 (by decide) (by decide) (by omega) (by decide)
  · exact cert 7 5 13 (by decide) (by decide) (by omega) (by decide)

def H1 : Prop := ∀ n : ℕ, 7 < n → n % 4 = 1 → ¬ (∃ k a b : ℕ, a < b ∧ a * b = 9 * (2^k)^2 ∧ n + a = 4 * 2^k + b) → (∃ y z d k : ℕ, 0 < y ∧ 0 < z ∧ y + z < n ∧
  (y = 2^(k+1) ∨ z = 2^(k+1)) ∧ d*(2*n+d) = 4*y^2 + 5*z^2 + 2*d*(y+z))

def H2 : Prop := ∀ n : ℕ, 7 < n → n % 4 = 3 → ¬ (∃ k a b : ℕ, a < b ∧ a * b = 9 * (2^k)^2 ∧ n + a = 4 * 2^k + b) → (∃ y z d k : ℕ, 0 < y ∧ 0 < z ∧ y + z < n ∧
  (y = 2^(k+1) ∨ z = 2^(k+1)) ∧ d*(2*n+d) = 4*y^2 + 5*z^2 + 2*d*(y+z))

theorem main : H1 → H2 → OMA.R_oeis_a343950_R1.H2 := by
  intro h₁ h₃
  have all (n : ℕ) : 7 < n → Rep n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases even : n % 2 = 0
      · by_cases small : n < 16
        · exact smallEven n hn small even
        · have rep := twice (ih (n/2) (by omega) (by omega))
          rwa [show 2*(n/2)=n by omega] at rep
      · by_cases diag : Diagonal n
        · exact diagonal diag
        · rcases (by omega : n%4=1 ∨ n%4=3) with h|h
          · exact fromGap (h₁ n hn h diag)
          · exact fromGap (h₃ n hn h diag)
  exact fun n _ hn => all n hn

end OMA.R_oeis_a343950_R1_H2_R1
