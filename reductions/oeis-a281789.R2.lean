import OMAStatements.S_oeis_a281789

-- Reduction oeis-a281789.R2 of A281789: Numbers n such that n^3-1 is a sum of cubes in 1 way and a difference of cubes in 2 ways.
-- Credit: @BlackCatAndWhiteRabbit
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a281789_R2

open OMA.S_oeis_a281789

-- For signed cubes A^3+B^3=N^3-1 the divisor d=A+B satisfies
-- (d-N)^3+1=3d(N-A)(N-B). This leaves two separated search intervals.
-- The discriminant test is classical, see also @JinhyeokYun on this desk.
-- H1 only tests the simultaneous presence of a divisor on either side.
def H1 : Prop := ∀ s : ℕ, 1 ≤ s →
  let N := (s:ℤ)^2
  (∃ q : ℤ, 1 ≤ q ∧ q + 2 ≤ N ∧ (N+q) ∣ N^3-1 ∧
      3*(N+q)*(N-q-1) ≤ q^3+1 ∧
      ∃ e : ℤ, 4*(N^3-1) = (N+q)*((N+q)^2+3*e^2)) →
  (∃ r : ℤ, 2 ≤ r ∧ r < N ∧ (N-r) ∣ N^3-1 ∧
      3*(N-r)*(N+r+1) ≤ r^3-1 ∧
      ∃ e : ℤ, 4*(N^3-1) = (N-r)*((N-r)^2+3*e^2)) →
  ∃ t : ℕ, 1 ≤ t ∧ s = 3*t^2

-- H2 and H3 bound the two sieved divisor sets separately. Only the
-- subfamily with parameter divisible by ten is needed.
def H2 : Prop := ∀ t : ℕ, 1 ≤ t →
  let N := 9*(10*(t:ℤ))^4
  Set.Subsingleton {q : ℤ | 1 ≤ q ∧ q + 2 ≤ N ∧ (N+q) ∣ N^3-1 ∧
      3*(N+q)*(N-q-1) ≤ q^3+1 ∧
      ∃ e : ℤ, 4*(N^3-1) = (N+q)*((N+q)^2+3*e^2)}

def H3 : Prop := ∀ t : ℕ, 1 ≤ t →
  let N := 9*(10*(t:ℤ))^4
  Set.Subsingleton {r : ℤ | 2 ≤ r ∧ r < N ∧ (N-r) ∣ N^3-1 ∧
      3*(N-r)*(N+r+1) ≤ r^3-1 ∧
      ∃ e : ℤ, 4*(N^3-1) = (N-r)*((N-r)^2+3*e^2)}

lemma signed (N A B : ℤ) (h : A^3+B^3 = N^3-1) :
    (A+B) ∣ N^3-1 ∧
    (A+B-N)^3+1 = 3*(A+B)*(N-A)*(N-B) ∧
    4*(N^3-1) = (A+B)*((A+B)^2+3*(B-A)^2) := by
  refine ⟨⟨A^2-A*B+B^2, ?_⟩, ?_, ?_⟩ <;> linarith only [h]

lemma fixed_sum {a b c d : ℤ} (ab : a ≤ b) (cd : c ≤ d)
    (pos : 0 < a+b) (he : a+b = c+d) (hc : a^3+b^3 = c^3+d^3) :
    a = c ∧ b = d := by
  have hm : (a+b)*((a+b)^2+3*(b-a)^2) = (c+d)*((c+d)^2+3*(d-c)^2) := by
    linarith only [hc]
  rw [← he] at hm
  have hu := mul_left_cancel₀ pos.ne' hm
  have hs : (b-a)^2 = (d-c)^2 := by linarith
  have := (pow_left_inj₀ (sub_nonneg.mpr ab) (sub_nonneg.mpr cd) (by decide : 2 ≠ 0)).mp hs
  omega

lemma high {N a b : ℤ} (ha : 1 ≤ a) (hb : a ≤ b) (hN : 1 ≤ N)
    (h : a^3+b^3 = N^3-1) :
    let q := a+b-N
    1 ≤ q ∧ q + 2 ≤ N ∧ (N+q) ∣ N^3-1 ∧
      3*(N+q)*(N-q-1) ≤ q^3+1 ∧
      ∃ e : ℤ, 4*(N^3-1) = (N+q)*((N+q)^2+3*e^2) := by
  have bn : b < N := by
    by_contra! hh
    have := pow_le_pow_left₀ (by omega : 0 ≤ N) hh 3
    linarith [show 0 < a^3 by positivity]
  obtain ⟨hd,hg,he⟩ := signed N a b h
  have bound : 3*(a+b)*(2*N-(a+b)-1) ≤ (a+b-N)^3+1 := by
    rw [hg]
    have hprod : 2*N-(a+b)-1 ≤ (N-a)*(N-b) := by
      nlinarith [mul_nonneg (by omega : 0 ≤ N-a-1) (by omega : 0 ≤ N-b-1)]
    rw [mul_assoc (3*(a+b))]
    exact mul_le_mul_of_nonneg_left hprod (by omega)
  have hq : 1 ≤ a+b-N := by
    by_contra! hh
    have neg := pow_nonneg (by omega : 0 ≤ -(a+b-N)) 3
    have := mul_le_mul_of_nonneg_left (by omega : (1:ℤ) ≤ 2*N-(a+b)-1)
      (by omega : 0 ≤ 3*(a+b))
    linarith
  dsimp only
  rw [show N+(a+b-N) = a+b by ring, show N-(a+b-N) = 2*N-(a+b) by ring]
  exact ⟨hq,by omega,hd,bound,b-a,he⟩

lemma low {N a b : ℤ} (hb : 1 ≤ b) (ba : b < a) (hN : 1 ≤ N)
    (h : a^3 = b^3+(N^3-1)) (ne : ¬ (a = N ∧ b = 1)) :
    let r := N-(a-b)
    2 ≤ r ∧ r < N ∧ (N-r) ∣ N^3-1 ∧
      3*(N-r)*(N+r+1) ≤ r^3-1 ∧
      ∃ e : ℤ, 4*(N^3-1) = (N-r)*((N-r)^2+3*e^2) := by
  have an : N < a := by
    by_contra! hh
    have am := pow_le_pow_left₀ (by omega : 0 ≤ a) hh 3
    have bm := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 1) hb 3
    have ha : a = N := (pow_left_inj₀ (by omega) (by omega) (by decide : 3 ≠ 0)).mp
      (by linarith)
    have h1 : b = 1 := (pow_left_inj₀ (by omega) (by omega) (by decide : 3 ≠ 0)).mp
      (by linarith)
    exact ne ⟨ha,h1⟩
  obtain ⟨hd,hg,he⟩ := signed N (-b) a (by linarith)
  rw [show -b+a = a-b by ring] at hd hg he
  have bound : 3*(a-b)*(2*N-(a-b)+1) ≤ (N-(a-b))^3-1 := by
    have hprod : 2*N-(a-b)+1 ≤ (N+b)*(a-N) := by
      nlinarith [mul_nonneg (by omega : 0 ≤ N+b+1) (by omega : 0 ≤ a-N-1)]
    have := mul_le_mul_of_nonneg_left hprod (by omega : 0 ≤ 3*(a-b))
    linarith only [this,hg]
  have hr : 2 ≤ N-(a-b) := by
    by_contra! hh
    have pos : 0 < 3*(a-b)*(N+b)*(a-N) := by
      have : 0 < a-b := by omega
      have : 0 < a-N := by omega
      positivity
    by_cases hz : N-(a-b) = 1
    · rw [show a-b-N = -1 by omega] at hg
      linarith only [hg,pos]
    have hh0 := pow_nonneg (by omega : 0 ≤ a-b-N) 3
    linarith only [hg,pos,hh0]
  dsimp only
  rw [show N-(N-(a-b)) = a-b by ring, show N+(N-(a-b)) = 2*N-(a-b) by ring]
  exact ⟨hr,by omega,hd,bound,a- -b,he⟩

lemma toSum {a b n : ℕ} (hn : 1 ≤ n)
    (h : a^3+b^3 = n^3-1) : (a:ℤ)^3+(b:ℤ)^3 = (n:ℤ)^3-1 := by
  have hp : 1 ≤ n^3 := Nat.one_le_pow _ _ hn
  zify [hp] at h
  exact h

lemma toDiff {a b n : ℕ} (hn : 1 ≤ n)
    (h : a^3 = b^3+(n^3-1)) : (a:ℤ)^3 = (b:ℤ)^3+((n:ℤ)^3-1) := by
  have hp : 1 ≤ n^3 := Nat.one_le_pow _ _ hn
  zify [hp] at h
  exact h

lemma classify (hc : H1) (s : ℕ) (hs : IsTerm (s^2)) :
    ∃ t : ℕ, 1 ≤ t ∧ s = 3*t^2 := by
  obtain ⟨hn,hsum,hdiff⟩ := hs
  apply hc s (by by_contra! h; have : s = 0 := (by omega); simp [this] at hn)
  · obtain ⟨⟨a,b⟩,he⟩ := Set.ncard_eq_one.mp hsum
    have hm := he.symm.subset (Set.mem_singleton (a,b))
    change 1 ≤ a ∧ a ≤ b ∧ a^3+b^3 = (s^2)^3-1 at hm
    have h := high (by exact_mod_cast hm.1 : 1 ≤ (a:ℤ)) (by exact_mod_cast hm.2.1 : (a:ℤ) ≤ b)
      (by exact_mod_cast hn : 1 ≤ ((s^2:ℕ):ℤ)) (toSum hn hm.2.2)
    rw [Nat.cast_pow] at h
    exact ⟨_,h⟩
  · obtain ⟨p,q,pq,he⟩ := Set.ncard_eq_two.mp hdiff
    obtain ⟨⟨a,b⟩,hm,ne⟩ : ∃ v ∈ ({p,q} : Set (ℕ × ℕ)), v ≠ (s^2,1) := by
      by_cases hv : p = (s^2,1)
      · exact ⟨q,by simp,fun h => pq (hv.trans h.symm)⟩
      · exact ⟨p,by simp,hv⟩
    have hu := he.symm.subset hm
    change 1 ≤ b ∧ b < a ∧ a^3 = b^3+((s^2)^3-1) at hu
    have h := low (by exact_mod_cast hu.1 : 1 ≤ (b:ℤ)) (by exact_mod_cast hu.2.1 : (b:ℤ) < a)
      (by exact_mod_cast hn : 1 ≤ ((s^2:ℕ):ℤ)) (toDiff hn hu.2.2)
      (by intro heq; apply ne; exact Prod.ext (by change a = s^2; omega) (by change b = 1; omega))
    rw [Nat.cast_pow] at h
    exact ⟨_,h⟩

lemma certify (h₂ : H2) (h₃ : H3) (t n : ℕ) (ht : 1 ≤ t) (hn : 1 ≤ n)
    (scale : (n:ℤ) = 9*(10*(t:ℤ))^4)
    (a b c d : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hs : a^3+b^3 = n^3-1)
    (hd : 1 ≤ d) (hdc : d < c) (hnc : n < c) (hf : c^3 = d^3+(n^3-1)) :
    IsTerm n := by
  have hh := h₂ t ht
  have hl := h₃ t ht
  dsimp only at hh hl
  rw [← scale] at hh hl
  have nn : 1 ≤ (n:ℤ) := by omega
  have p := toSum hn hs
  have q := toDiff hn hf
  refine ⟨hn,Set.ncard_eq_one.mpr ⟨(a,b),?_⟩,
    Set.ncard_eq_two.mpr ⟨(n,1),(c,d),by simp; omega,?_⟩⟩
  · ext ⟨x,y⟩
    change (1 ≤ x ∧ x ≤ y ∧ x^3+y^3 = n^3-1) ↔ (x,y) = (a,b)
    constructor
    · rintro ⟨hx,hxy,he⟩
      have w := toSum hn he
      have eq : (x:ℤ)+y-n = (a:ℤ)+b-n :=
        hh (high (by omega) (by omega) nn w) (high (by omega) (by omega) nn p)
      have pair := fixed_sum (show (x:ℤ) ≤ y by omega) (show (a:ℤ) ≤ b by omega)
        (by omega) (by omega) (w.trans p.symm)
      simp only [Prod.mk.injEq]
      omega
    · intro h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ⟨ha,hab,hs⟩
  · ext ⟨x,y⟩
    change (1 ≤ y ∧ y < x ∧ x^3 = y^3+(n^3-1)) ↔ (x,y) = (n,1) ∨ (x,y) = (c,d)
    constructor
    · rintro ⟨hy,hyx,he⟩
      by_cases hxy : (x,y) = (n,1)
      · exact Or.inl hxy
      right
      simp only [Prod.mk.injEq] at hxy ⊢
      have w := toDiff hn he
      have eq : (n:ℤ)-(x-y:ℤ) = (n:ℤ)-(c-d:ℤ) :=
        hl (low (by omega) (by omega) nn w (by omega))
          (low (by omega) (by omega) nn q (by omega))
      have pair := fixed_sum (show -(y:ℤ) ≤ x by omega) (show -(d:ℤ) ≤ c by omega)
        (by omega) (by omega) (by linarith only [w,q])
      omega
    · rintro (h|h)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        have := Nat.one_le_pow 3 x hn
        refine ⟨le_rfl,?_,?_⟩
        · by_contra! he
          have : x = 1 := by omega
          simp [this] at scale
          nlinarith [show (1:ℤ) ≤ (t:ℤ)^4 from one_le_pow₀ (by omega)]
        · norm_num
          omega
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact ⟨hd,hdc,hf⟩

-- Mahler's two identities, with the smaller cube written first for u ≥ 10.
lemma scaled (h₂ : H2) (h₃ : H3) (t : ℕ) (ht : 1 ≤ t) :
    IsTerm (9*(10*t)^4) := by
  let u := 10*t
  have hu : 10 ≤ u := by dsimp [u]; omega
  have u3 : 1 ≤ u^3 := Nat.one_le_pow _ _ (by omega)
  have u4 : 10*u^3 ≤ u^4 := by
    rw [show u^4 = u*u^3 by ring]
    exact Nat.mul_le_mul_right _ hu
  have le : u ≤ u^3 := Nat.le_self_pow (by decide) _
  have hn : 1 ≤ 9*u^4 := by omega
  refine certify h₂ h₃ t (9*u^4) ht hn (by dsimp [u])
    (9*u^3-1) (9*u^4-3*u) (9*u^4+3*u) (9*u^3+1)
    (by omega) (by omega) ?_ (by omega) (by omega) (by omega) ?_
  · have hm := Nat.one_le_pow 3 _ hn
    zify [show 1 ≤ 9*u^3 by omega, show 3*u ≤ 9*u^4 by omega,hm]
    ring
  · have hm := Nat.one_le_pow 3 _ hn
    zify [hm]
    ring

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a281789.main := by
  rintro h₁ h₂ h₃ n hn ⟨s,rfl⟩
  obtain ⟨t,ht,rfl⟩ := classify h₁ s hn
  rw [show 10000*(3*t^2)^2 = 9*(10*t)^4 by ring]
  exact scaled h₂ h₃ t ht

end OMA.R_oeis_a281789_R2
