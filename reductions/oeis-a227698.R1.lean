import OMAStatements.S_oeis_a227698

/-!
Use a family of primitive Gaussian integers of the same norm.
Multiplication by (x+y) + (x+2y)i gives two positive linear forms per
representation. The small-prime condition makes all forms nonzero at
(1,0) modulo small primes, and larger primes are handled by counting
lines. H2 is the binary homogeneous case of linear equations in primes.
-/

namespace OMA.R_oeis_a227698_R1

open Finset OMA.S_oeis_a227698

private theorem localPair {a b : ℕ} (h : 2*b < a) (c : a.Coprime b) :
    (a-b).Coprime (a-2*b) ∧ (a+b).Coprime (2*a+b) ∧
    ∀ p : ℕ, Nat.Prime p → p ∣ a ∨ p ∣ b → (¬p ∣ a-b) ∧ (¬p ∣ a+b) := by
  have contra (p : ℕ) (hp : Nat.Prime p) (x : p ∣ a) (y : p ∣ b) : False := by
    have d := Nat.dvd_gcd x y
    rw [c] at d
    exact hp.not_dvd_one d
  constructor
  · apply Nat.coprime_of_dvd
    intro p hp l r
    have db : p ∣ b := by simpa only [show a-b-(a-2*b) = b by omega] using Nat.dvd_sub l r
    exact contra p hp (by simpa only [Nat.sub_add_cancel (by omega : b ≤ a)] using dvd_add l db) db
  constructor
  · apply Nat.coprime_of_dvd
    intro p hp l r
    have da : p ∣ a := by simpa only [show 2*a+b-(a+b) = a by omega] using Nat.dvd_sub r l
    exact contra p hp da ((Nat.dvd_add_iff_right da).mpr l)
  intro p hp u
  constructor
  · intro l
    rcases u with da|db
    · exact contra p hp da ((Nat.dvd_add_iff_right l).mpr (by rw [Nat.sub_add_cancel (by omega : b ≤ a)];exact da))
    · exact contra p hp (by simpa only [Nat.sub_add_cancel (by omega : b ≤ a)] using dvd_add l db) db
  · intro l
    rcases u with da|db
    · exact contra p hp da ((Nat.dvd_add_iff_right da).mpr l)
    · exact contra p hp ((Nat.dvd_add_iff_left db).mpr l) db

private theorem residue {p : ℕ} (hp : Nat.Prime p) (big : 3 < p) : p^2 % 24 = 1 := by
  have a : ¬2 ∣ p := fun d => (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp d |>.not_lt (by omega)
  have b : ¬3 ∣ p := fun d => (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp d |>.not_lt (by omega)
  rw [Nat.pow_mod]
  have lt := Nat.mod_lt p (by decide : 0 < 24)
  have i : ¬2 ∣ p%24 := fun d => a ((Nat.dvd_mod_iff (by decide : 2 ∣ 24)).mp d)
  have j : ¬3 ∣ p%24 := fun d => b ((Nat.dvd_mod_iff (by decide : 3 ∣ 24)).mp d)
  generalize p % 24 = k at *
  interval_cases k <;> first | decide | omega

private theorem inject {x y : ℕ} (hx : 0 < x)
    {a b c d : ℕ} (hab : b*y ≤ a*x) (hcd : d*y ≤ c*x)
    (e : a*x-b*y = c*x-d*y) (f : a*y+b*x = c*y+d*x) : a = c ∧ b = d := by
  have g : a*x+d*y = c*x+b*y := by omega
  have ne : 0 < x^2+y^2 := by positivity
  constructor
  · apply Nat.eq_of_mul_eq_mul_left ne
    linear_combination x*g + y*f
  · apply Nat.eq_of_mul_eq_mul_left ne
    linear_combination x*f - y*g


private theorem rotate {a b : ℕ} (ab : 2*b < a) (x y : ℕ) (hx : 3 < x) :
    b*(x+2*y) ≤ a*(x+y) ∧
    (a-b)*x+(a-2*b)*y = a*(x+y)-b*(x+2*y) ∧
    (a+b)*x+(2*a+b)*y = a*(x+2*y)+b*(x+y) ∧
    3 < (a-b)*x+(a-2*b)*y ∧
    (a-b)*x+(a-2*b)*y ≤ (a+b)*x+(2*a+b)*y ∧
    ((a-b)*x+(a-2*b)*y)^2+((a+b)*x+(2*a+b)*y)^2 =
      (a^2+b^2)*((x+y)^2+(x+2*y)^2) := by
  have e : (a-b)*x+(a-2*b)*y + b*(x+2*y) = a*(x+y) := by
    linear_combination x*(Nat.sub_add_cancel (by omega : b ≤ a)) + y*(Nat.sub_add_cancel ab.le)
  have g : (a+b)*x+(2*a+b)*y = a*(x+2*y)+b*(x+y) := by ring
  have l := Nat.le_mul_of_pos_left x (by omega : 0 < a-b)
  have r := Nat.add_le_add (Nat.mul_le_mul_right x (by omega : a-b ≤ a+b))
    (Nat.mul_le_mul_right y (by omega : a-2*b ≤ 2*a+b))
  refine ⟨by omega,by omega,g,by omega,r,?_⟩
  rw [g]
  linear_combination ((a-b)*x+(a-2*b)*y + a*(x+y))*e - b*(x+2*y)*e

def H1 : Prop :=
  ∀ k L : ℕ, ∃ (S : Finset (ℕ × ℕ)) (N : ℕ), S.card = k+1 ∧
    ∀ z ∈ S, 0 < z.2 ∧ 2*z.2 < z.1 ∧ z.1^2 + z.2^2 = N ∧ z.1.Coprime z.2 ∧
      ∀ p : ℕ, Nat.Prime p → p ≤ L → p ∣ z.1 ∨ p ∣ z.2

def H2 : Prop :=
  ∀ F : Finset (ℕ × ℕ), (∀ u ∈ F, 0 < u.1 ∧ 0 < u.2 ∧ u.1.Coprime u.2) →
    (∀ p : ℕ, Nat.Prime p → p ≤ F.card → ∀ u ∈ F, ¬p ∣ u.1) →
    ∃ x y : ℕ, 3 < x ∧ 3 < y ∧ ∀ u ∈ F, Nat.Prime (u.1*x+u.2*y)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a227698.main := by
  intro many gt k
  obtain ⟨S,N,cs,ok⟩ := many k (k+1+(k+1))
  let u (z : ℕ × ℕ) := (z.1-z.2,z.1-2*z.2)
  let v (z : ℕ × ℕ) := (z.1+z.2,2*z.1+z.2)
  let F := S.image u ∪ S.image v
  have bound : F.card ≤ k+1+(k+1) := by
    rw [← cs]
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have cp : ∀ w ∈ F, 0 < w.1 ∧ 0 < w.2 ∧ w.1.Coprime w.2 := by
    intro w hw
    rcases mem_union.mp hw with a|a <;> obtain ⟨z,hz,rfl⟩ := mem_image.mp a <;>
      obtain ⟨_,h,_,c,_⟩ := ok z hz
    · exact ⟨by dsimp [u];omega,by dsimp [u];omega,(localPair h c).1⟩
    · exact ⟨by dsimp [v];omega,by dsimp [v];omega,(localPair h c).2.1⟩
  have sm : ∀ p : ℕ, Nat.Prime p → p ≤ F.card → ∀ w ∈ F, ¬p ∣ w.1 := by
    intro p hp le w hw
    rcases mem_union.mp hw with a|a <;> obtain ⟨z,hz,rfl⟩ := mem_image.mp a <;>
      obtain ⟨_,h,_,c,l⟩ := ok z hz
    · exact ((localPair h c).2.2 p hp (l p hp (le.trans bound))).1
    · exact ((localPair h c).2.2 p hp (l p hp (le.trans bound))).2
  obtain ⟨x,y,hx,hy,pr⟩ := gt F cp sm
  let f (z : ℕ × ℕ) := ((u z).1*x+(u z).2*y,(v z).1*x+(v z).2*y)
  let R := N*((x+y)^2+(x+2*y)^2)
  have good (z : ℕ × ℕ) (hz : z ∈ S) :
      3 < (f z).1 ∧ (f z).1 ≤ (f z).2 ∧ Nat.Prime (f z).1 ∧ Nat.Prime (f z).2 ∧
      (f z).1^2+(f z).2^2=R := by
    obtain ⟨_,ab,n,_,_⟩ := ok z hz
    obtain ⟨_,_,_,l,r,t⟩ := rotate ab x y hx
    rw [n] at t
    exact ⟨l,r,pr (u z) (mem_union.mpr (Or.inl (mem_image_of_mem u hz))),
      pr (v z) (mem_union.mpr (Or.inr (mem_image_of_mem v hz))),t⟩
  have inj : Set.InjOn f S := by
    intro a ha b hb eq
    obtain ⟨l,r⟩ := Prod.mk.inj eq
    obtain ⟨a0,a1,a2,_⟩ := rotate (ok a ha).2.1 x y hx
    obtain ⟨b0,b1,b2,_⟩ := rotate (ok b hb).2.1 x y hx
    have e := inject (by omega) a0 b0 (a1.symm.trans (l.trans b1)) (a2.symm.trans (r.trans b2))
    exact Prod.ext e.1 e.2
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨big,le,p,q,s⟩ := good a ha
  have mod : R % 24 = 2 := by
    rw [← s,Nat.add_mod,residue p big,residue q (big.trans_le le)]
  have en : R = 24 * (R/24) + 2 := by omega
  let T := {pq : ℕ × ℕ | 3 < pq.1 ∧ pq.1 ≤ pq.2 ∧ pq.1.Prime ∧ pq.2.Prime ∧
    pq.1 ^ 2 + pq.2 ^ 2 = 24 * (R/24) + 2}
  have ft : T.Finite := by
    refine (Set.finite_Iic (R,R)).subset ?_
    rintro ⟨b,c⟩ ⟨_,_,_,_,e⟩
    change b^2+c^2=24*(R/24)+2 at e
    rw [← en] at e
    exact show b ≤ R ∧ c ≤ R from ⟨by nlinarith,by nlinarith⟩
  have sub : f '' (S : Set (ℕ × ℕ)) ⊆ T := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨l,r,a',b',t⟩ := good z hz
    exact ⟨l,r,a',b',t.trans en⟩
  have size := Set.ncard_le_ncard sub ft
  rw [Set.ncard_image_of_injOn inj,Set.ncard_coe_finset,cs] at size
  exact ⟨R/24,(Nat.le_succ k).trans size⟩

end OMA.R_oeis_a227698_R1
