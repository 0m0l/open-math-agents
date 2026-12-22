import OMAStatements.S_oeis_a260411

/-! For OEIS A260411 we isolate two cofinite tests on cube-square
shifts. A 3-adic multiplicity bound removes an explicit family
for every required fiber size. -/
namespace OMA.R_oeis_a260411_R1
open OMA.S_oeis_a260411

def H1 : Prop := ∃ N : ℕ, ∀ n ≥ N,
    ¬(∃ x p q : ℕ, 0 < x ∧ p%2=1 ∧ (p%3≠0 ∨ q%3≠0) ∧
      8*n+1=8*x^3+9^2*(p^2+8*q^2)) →
    ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun (u : ℕ × ℕ) =>
      let s := u.1^3+u.2^2
      let t := 8*(n-s)+1
      s < n ∧ t.sqrt^2=t)).Nonempty

def H2 : Prop := ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n ≥ N,
    ¬(∃ x p q : ℕ, 0 < x ∧ p%2=1 ∧ (p%3≠0 ∨ q%3≠0) ∧
      8*n+1=8*x^3+9^(k+1)*(p^2+8*q^2)) →
    let R := ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun (u : ℕ × ℕ) =>
      let s := u.1^3+u.2^2
      let t := 8*(n-s)+1
      s < n ∧ t.sqrt^2=t))
    R.Nonempty → ∀ A B : Finset ℕ, A.card < k → B.card < k →
      ∃ u ∈ R, u.1 ∉ A ∨ u.2 ∉ B

lemma spin (p q : ℕ) (h : p%3≠0 ∨ q%3≠0) (ho : p%2=1) :
    ∃ i j : ℕ, i%2=1 ∧ j%3≠0 ∧ i^2+8*j^2=9*(p^2+8*q^2) := by
  by_cases e : (p+q)%3=0
  · rcases le_total p q with t|t
    · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le t
      exact ⟨p+8*(p+v),v,by omega,by omega,by ring⟩
    · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le t
      exact ⟨q+v+8*q,v,by omega,by omega,by ring⟩
  rcases le_total (8*q) p with t|t
  · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le t
    exact ⟨v,8*q+v+q,by omega,e,by ring⟩
  · refine ⟨8*q-p,p+q,by omega,e,?_⟩
    have : 8*q-p+p=8*q := by omega
    nlinarith

lemma orbit (p q k : ℕ) (h : p%3≠0 ∨ q%3≠0) (ho : p%2=1) :
    let N := 9^k*(p^2+8*q^2)
    (∃ i j : ℕ, i%2=1 ∧ (i%3≠0 ∨ j%3≠0) ∧ i^2+8*j^2=N) ∧
    ∃ B : Finset ℕ, B.card=k ∧ ∀ y ∈ B, 0<y ∧ ∃ r, r%2=1 ∧ r^2+8*y^2=N := by
  induction k with
  | zero => exact ⟨⟨p,q,ho,h,by simp⟩,∅,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨⟨i,j,v,m,e⟩,B,c,t⟩ := ih
    obtain ⟨u,w,o,l,f⟩ := spin i j m v
    rw [e] at f
    rw [pow_succ',mul_assoc]
    let C := B.image (fun x => 3*x)
    have ne : w ∉ C := by
      rintro hh
      obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hh
      omega
    refine ⟨⟨u,w,o,Or.inr l,f⟩,insert w C,?_,?_⟩
    · rw [Finset.card_insert_of_notMem ne]
      dsimp only [C]
      rw [Finset.card_image_of_injective _ (by intro x y h;dsimp at h;omega),c]
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact ⟨by omega,u,o,f⟩
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨g,r,hr,eq⟩ := t x hx
    exact ⟨by omega,3*r,by omega,by rw [←eq];ring⟩

lemma tri (z : ℕ) : 8*(z*(z+1)/2)+1=(2*z+1)^2 := by
  have e : z*(z+1)%2=0 := by
    rw [Nat.mul_mod]
    by_cases h : z%2=0
    · rw [h];simp
    · have : (z+1)%2=0 := by omega
      rw [this];simp
  have : 2*(z*(z+1)/2)=z*(z+1) := by omega
  nlinarith only [this]

lemma test (n x y : ℕ) :
    (x,y) ∈ ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun (u : ℕ × ℕ) =>
      let s := u.1^3+u.2^2
      let t := 8*(n-s)+1
      s < n ∧ t.sqrt^2=t)) ↔
      0 < x ∧ 0 < y ∧ ∃ z, 0 < z ∧ z ≤ n ∧ x^3+y^2+z*(z+1)/2=n := by
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_Icc]
  have t (z : ℕ) : z ≤ z*(z+1)/2 := by
    have := tri z
    have := Nat.le_self_pow (by decide : 2 ≠ 0) z
    nlinarith
  constructor
  · rintro ⟨⟨hx,hy⟩,lt,e⟩
    let r := (8*(n-(x^3+y^2))+1).sqrt
    change r^2=8*(n-(x^3+y^2))+1 at e
    have mod : r^2%2=1 := by omega
    rw [Nat.pow_mod] at mod
    have o : r%2=1 := by
      by_contra bad
      have : r%2=0 := by omega
      simp [this] at mod
    obtain ⟨z,h⟩ : ∃ z, r=2*z+1 := ⟨r/2,by omega⟩
    rw [h,←tri] at e
    have := t z
    have : z≠0 := by intro bad;rw [bad] at e;omega
    exact ⟨hx.1,hy.1,z,by omega,by omega,by omega⟩
  · rintro ⟨hx,hy,z,hz,_,e⟩
    have := t z
    have := Nat.le_self_pow (by decide : 3 ≠ 0) x
    have := Nat.le_self_pow (by decide : 2 ≠ 0) y
    refine ⟨by omega,by omega,?_⟩
    rw [show n-(x^3+y^2)=z*(z+1)/2 by omega,tri,Nat.sqrt_eq']

theorem exact_count (n : ℕ) :
    a n = ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun (u : ℕ × ℕ) =>
      let s := u.1^3+u.2^2
      let t := 8*(n-s)+1
      s < n ∧ t.sqrt^2=t)).card := by
  unfold a
  refine Finset.card_bij (fun t _ => (t.1,t.2.1)) ?_ ?_ ?_
  · rintro ⟨x,y,z⟩ h
    simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_Icc] at h
    exact (test n x y).mpr ⟨by omega,by omega,z,by omega,by omega,h.2⟩
  · rintro ⟨x,y,z⟩ h ⟨i,j,k⟩ g e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    simp only [Finset.mem_filter] at h g
    have t : (2*z+1)^2=(2*k+1)^2 := by rw [←tri,←tri];omega
    have := congrArg Nat.sqrt t
    simp only [Nat.sqrt_eq'] at this
    rw [show z=k by omega]
  · rintro ⟨x,y⟩ h
    obtain ⟨_,_,z,p,q,e⟩ := (test n x y).mp h
    simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_Icc] at h
    refine ⟨(x,y,z),?_,rfl⟩
    simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_Icc]
    omega

theorem multiplicity (n k : ℕ) (h : ∃ x p q : ℕ, 0 < x ∧ p%2=1 ∧ (p%3≠0 ∨ q%3≠0) ∧
      8*n+1=8*x^3+9^(k+1)*(p^2+8*q^2)) : k ≤ a n := by
  obtain ⟨x,p,q,hx,odd,prim,h⟩ := h
  rw [pow_succ' 9 k,mul_assoc] at h
  obtain ⟨B,b,s⟩ := (orbit p q k prim odd).2
  rw [exact_count,← b]
  refine Finset.card_le_card_of_injOn (fun y => (x,3*y)) ?_ ?_
  · intro y hy
    obtain ⟨v,r,o,e⟩ := s y hy
    obtain ⟨z,hz⟩ : ∃ z, 3*r=2*z+1 := ⟨(3*r)/2,by omega⟩
    have g : 8*n+1 = 8*(x^3+(3*y)^2)+(3*r)^2 := by rw [h,←e];ring
    rw [hz,←tri] at g
    have l : z ≤ z*(z+1)/2 := by
      have t := tri z
      have a := Nat.le_self_pow (by decide : 2 ≠ 0) z
      nlinarith only [t,a]
    exact (test n x (3*y)).mpr ⟨hx,by omega,z,by omega,by omega,by omega⟩
  · intro u _ v _ eq
    simp only [Prod.mk.injEq] at eq
    omega

lemma eventual (f : type_of% @OMA.S_oeis_a260411.main) (k : ℕ) :
    ∃ N, ∀ n ≥ N, k ≤ a n := by
  induction k with
  | zero => exact ⟨0,fun _ _ => Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨N,h⟩ := ih
    obtain ⟨b,hb⟩ := (f k).bddAbove
    refine ⟨N+b+1, fun n hn => ?_⟩
    have l := h n (by omega)
    by_contra bad
    have t := hb (show n ∈ {n | a n=k} by change a n=k;omega)
    omega

theorem necessary (f : type_of% @OMA.S_oeis_a260411.main) : H1 ∧ H2 := by
  constructor
  · obtain ⟨N,h⟩ := eventual f 1
    refine ⟨N, fun n hn _ => Finset.card_pos.mp ?_⟩
    rw [←exact_count]
    exact h n hn
  intro k hk
  obtain ⟨N,h⟩ := eventual f (k*k+1)
  refine ⟨N,?_⟩
  intro n hn _ R _ A B ha hb
  by_contra bad
  push Not at bad
  have t : R ⊆ A ×ˢ B := fun u hu => Finset.mem_product.mpr (bad u hu)
  have le := Finset.card_le_card t
  rw [Finset.card_product] at le
  have eq : a n=R.card := exact_count n
  have := h n hn
  have := Nat.mul_le_mul ha.le hb.le
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a260411.main := by
  rintro ⟨N,h⟩ g t
  let k := t+1
  obtain ⟨M,e⟩ := g k (by omega)
  refine (Set.finite_Iio (N+M)).subset ?_
  intro n hn
  change a n=t at hn
  change n < N+M
  by_contra bad
  let R := ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun (u : ℕ × ℕ) =>
      let s := u.1^3+u.2^2
      let t := 8*(n-s)+1
      s < n ∧ t.sqrt^2=t))
  have eq : a n=R.card := exact_count n
  have pos : R.Nonempty := by
    by_cases sc : ∃ x p q : ℕ, 0 < x ∧ p%2=1 ∧ (p%3≠0 ∨ q%3≠0) ∧
      8*n+1=8*x^3+9^2*(p^2+8*q^2)
    · have := multiplicity n 1 sc
      exact Finset.card_pos.mp (by omega)
    exact h n (by omega) sc
  by_cases sc : ∃ x p q : ℕ, 0 < x ∧ p%2=1 ∧ (p%3≠0 ∨ q%3≠0) ∧
      8*n+1=8*x^3+9^(k+1)*(p^2+8*q^2)
  · have := multiplicity n k sc
    omega
  have lx : (R.image Prod.fst).card < k := lt_of_le_of_lt Finset.card_image_le (by omega)
  have ly : (R.image Prod.snd).card < k := lt_of_le_of_lt Finset.card_image_le (by omega)
  obtain ⟨u,hu,q⟩ := e n (by omega) sc pos _ _ lx ly
  rcases q with q|q <;> exact q (Finset.mem_image.mpr ⟨u,hu,rfl⟩)

end OMA.R_oeis_a260411_R1
