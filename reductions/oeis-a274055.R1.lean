import OMAStatements.S_oeis_a274055

-- Reduction oeis-a274055.R1 of A274055: Relative of Hofstadter Q-sequence: a(n) = n for 1 <= n <= 42; a(n) = a(n-a(n-1)) + a(n-a(n-2)) for n > 42.
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a274055_R1

-- The n+3 estimate and h growth argument were proposed by @wzwzwz9394 in desk note 2423622.

lemma total_pair :
    ∃ f g : ℕ → ℕ, f 0 = 1 ∧ f 1 = 1 ∧ g 0 = 1 ∧ g 1 = 1 ∧
      (∀ n, 1 ≤ f n ∧ 1 ≤ g n) ∧
      (∀ n, 2 ≤ n → f n = f (n - f (n-1)) + g (n-1)) ∧
      (∀ n, 2 ≤ n → g n = g (n - f n) + g (n - f (n-1))) := by
  let step (n : ℕ) (V : ∀ j : ℕ, j < n → ℕ+ × ℕ+) : ℕ+ × ℕ+ :=
    if hn : 2 ≤ n then
      let w := V (n-1) (by omega)
      let u := V (n - w.1.val) (Nat.sub_lt (by omega) w.1.pos)
      let b := u.1 + w.2
      let v := V (n - b.val) (Nat.sub_lt (by omega) b.pos)
      (b,v.2+u.2)
    else (1,1)
  let A := Nat.strongRec (motive:=fun _ => ℕ+ × ℕ+) step
  have recu (n : ℕ) : A n = step n (fun i _ => A i) := Nat.strongRec_eq step n
  refine ⟨fun i => (A i).1, fun i => (A i).2,?_,?_,?_,?_,
    fun i => ⟨(A i).1.pos,(A i).2.pos⟩,?_,?_⟩
  · dsimp only;rw [recu];rfl
  · dsimp only;rw [recu];rfl
  · dsimp only;rw [recu];rfl
  · dsimp only;rw [recu];rfl
  · intro n hn
    dsimp only
    conv_lhs => rw [recu]
    simp only [step,dif_pos hn]
    rfl
  · intro n hn
    dsimp only
    rw [recu n]
    simp only [step,dif_pos hn]
    rfl

lemma total_h (f g : ℕ → ℕ) (hp : ∀ n, 1 ≤ f n ∧ 1 ≤ g n) :
    ∃ h : ℕ → ℕ, h 0 = 1 ∧ ∀ n, 1 ≤ n → h n = h (n - f n) + h (n - g n) := by
  let step (n : ℕ) (V : ∀ j : ℕ, j < n → ℕ) :=
    if hn : 1 ≤ n then
      V (n-f n) (Nat.sub_lt hn (hp n).1) + V (n-g n) (Nat.sub_lt hn (hp n).2)
    else 1
  let h := Nat.strongRec (motive:=fun _ => ℕ) step
  have eq (n : ℕ) : h n = step n (fun i _ => h i) := Nat.strongRec_eq step n
  refine ⟨h,?_,?_⟩
  · rw [eq];rfl
  · intro n hn
    conv_lhs => rw [eq]
    simp only [step,dif_pos hn]

lemma h_bound (f g h : ℕ → ℕ) (hp : ∀ n, 1 ≤ f n ∧ 1 ≤ g n)
    (hb : ∀ n, f n + g n ≤ n+3)
    (h0 : h 0 = 1) (rh : ∀ n, 1 ≤ n → h n = h (n - f n) + h (n - g n)) :
    ∀ n, n+3 ≤ 3*h n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · simp [hn,h0]
    rw [rh n (by omega)]
    have := hb n
    have := ih _ (Nat.sub_lt (by omega : 0 < n) (hp n).1)
    have := ih _ (Nat.sub_lt (by omega : 0 < n) (hp n).2)
    omega

lemma legal (f g : ℕ → ℕ) (f0 : f 0 = 1) (f1 : f 1 = 1) (g0 : g 0 = 1) (g1 : g 1 = 1)
    (hp : ∀ n, 1 ≤ f n ∧ 1 ≤ g n)
    (F : ∀ n, 2 ≤ n → f n = f (n-f (n-1)) + g (n-1))
    (G : ∀ n, 2 ≤ n → g n = g (n-f n) + g (n-f (n-1)))
    (hb : ∀ n, f n + g n ≤ n+3) :
    ∀ n, 1 ≤ n → f n ≤ n ∧ g n ≤ n := by
  have g2 (n : ℕ) (hn : 2 ≤ n) : 2 ≤ g n := by
    rw [G n hn]
    exact Nat.add_le_add (hp _).2 (hp _).2
  have f3 (n : ℕ) (hn : 3 ≤ n) : 3 ≤ f n := by
    rw [F n (by omega)]
    exact Nat.add_le_add (hp _).1 (g2 _ (by omega))
  intro n hn
  have b := hb n
  have F2 := F 2 le_rfl
  norm_num [f1,g1] at F2
  have G2 := G 2 le_rfl
  norm_num [f1,F2,g1,g0] at G2
  have F3 := F 3 (by decide)
  norm_num [F2,G2,f1] at F3
  obtain h|h := lt_or_ge n 3
  · interval_cases n <;> omega
  have := f3 n h
  refine ⟨?_,by omega⟩
  by_contra! bad
  have hg : g n = 2 := by have := g2 n (by omega);omega
  have hf : n-1 ≤ f (n-1) := by
    by_contra! no
    have u := g2 (n-f (n-1)) (by omega)
    have v := (hp (n-f n)).2
    have := G n (by omega)
    omega
  have pl : f (n-f (n-1)) = 1 := by
    rcases (show n-f (n-1)=0 ∨ n-f (n-1)=1 by omega) with w|w <;> simp [w,f0,f1]
  have := hb (n-1)
  have := F n (by omega)
  have h3 : n = 3 := by omega
  subst n
  omega

lemma glue (b f g h : ℕ → ℕ) (g0 : g 0 = 1) (g1 : g 1 = 1) (f1 : f 1 = 1) (h0 : h 0 = 1)
    (p0 : b 24859 = 5) (p1 : b 24860 = 24860) (p2 : b 24861 = 4)
    (p3 : b 24863 = 5) (p4 : b 24864 = 5) :
    ∃ a : ℤ → ℤ,
    (∀ m : ℤ, m ≤ 24864 → a m = b m.toNat) ∧
    (∀ t : ℕ, a (24860 + 5*(t:ℤ)) = 24860*(h t:ℤ)) ∧
    (∀ t : ℕ, a (24861 + 5*(t:ℤ)) = 4) ∧
    (∀ t : ℕ, 1 ≤ t → a (24862 + 5*(t:ℤ)) = 5*(f t:ℤ)) ∧
    (∀ t : ℕ, a (24863 + 5*(t:ℤ)) = 5*(f (t+1):ℤ)) ∧
    (∀ t : ℕ, a (24859 + 5*(t:ℤ)) = 5*(g t:ℤ)) := by
  let a := fun m : ℤ =>
    if m ≤ 24864 then (b m.toNat : ℤ)
    else
      let t := (m-24860).toNat / 5
      let j := (m-24860).toNat % 5
      if j=0 then 24860*(h t:ℤ)
      else if j=1 then 4
      else if j=2 then 5*(f t:ℤ)
      else if j=3 then 5*(f (t+1):ℤ)
      else 5*(g (t+1):ℤ)
  refine ⟨a,fun m hm => if_pos hm,?_,?_,?_,?_,?_⟩
  · intro t
    by_cases ht : t=0
    · subst t;norm_num [a,show (24860:ℤ).toNat = 24860 from rfl,p1,h0]
    have hj : (24860+5*(t:ℤ)-24860).toNat % 5 = 0 := by omega
    have hi : (24860+5*(t:ℤ)-24860).toNat / 5 = t := by omega
    simp only [a,if_neg (show ¬ 24860+5*(t:ℤ) ≤ 24864 by omega),hi,hj,if_true]
  · intro t
    by_cases ht : t=0
    · subst t;norm_num [a,show (24861:ℤ).toNat = 24861 from rfl,p2]
    have hj : (24861+5*(t:ℤ)-24860).toNat % 5 = 1 := by omega
    simp only [a,if_neg (show ¬ 24861+5*(t:ℤ) ≤ 24864 by omega),hj,ite_false,ite_true,one_ne_zero]
  · intro t ht
    have hj : (24862+5*(t:ℤ)-24860).toNat % 5 = 2 := by omega
    have hi : (24862+5*(t:ℤ)-24860).toNat / 5 = t := by omega
    simp only [a,if_neg (show ¬ 24862+5*(t:ℤ) ≤ 24864 by omega),hi,hj]
    norm_num
  · intro t
    by_cases ht : t=0
    · subst t;norm_num [a,show (24863:ℤ).toNat = 24863 from rfl,p3,f1]
    have hj : (24863+5*(t:ℤ)-24860).toNat % 5 = 3 := by omega
    have hi : (24863+5*(t:ℤ)-24860).toNat / 5 = t := by omega
    simp only [a,if_neg (show ¬ 24863+5*(t:ℤ) ≤ 24864 by omega),hi,hj]
    norm_num
  · intro t
    by_cases ht : t≤1
    · interval_cases t <;> norm_num [a,show (24859:ℤ).toNat = 24859 from rfl,p0,show (24864:ℤ).toNat = 24864 from rfl,p4,g0,g1]
    have hj : (24859+5*(t:ℤ)-24860).toNat % 5 = 4 := by omega
    have hi : (24859+5*(t:ℤ)-24860).toNat / 5 + 1 = t := by omega
    simp only [a,if_neg (show ¬ 24859+5*(t:ℤ) ≤ 24864 by omega),hi,hj]
    norm_num

lemma tail (f g h : ℕ → ℕ) (a : ℤ → ℤ) (hp : ∀ n, 1 ≤ f n ∧ 1 ≤ g n)
    (leg : ∀ n, 1 ≤ n → f n ≤ n ∧ g n ≤ n)
    (F : ∀ n, 2 ≤ n → f n = f (n-f (n-1)) + g (n-1))
    (G : ∀ n, 2 ≤ n → g n = g (n-f n) + g (n-f (n-1)))
    (H : ∀ n, 1 ≤ n → h n = h (n-f n) + h (n-g n))
    (hb : ∀ n, n+3 ≤ 3*h n)
    (az : ∀ m, m ≤ 0 → a m = 0)
    (A : ∀ t : ℕ, a (24860 + 5*(t:ℤ)) = 24860*(h t:ℤ))
    (B : ∀ t : ℕ, a (24861 + 5*(t:ℤ)) = 4)
    (C : ∀ t : ℕ, 1 ≤ t → a (24862 + 5*(t:ℤ)) = 5*(f t:ℤ))
    (E : ∀ t : ℕ, a (24863 + 5*(t:ℤ)) = 5*(f (t+1):ℤ))
    (J : ∀ t : ℕ, a (24859 + 5*(t:ℤ)) = 5*(g t:ℤ))
    (m : ℤ) (hm : 24864 < m) :
    1 ≤ a (m-1) ∧ 1 ≤ a (m-2) ∧ a m = a (m-a (m-1)) + a (m-a (m-2)) := by
  let t := (m-24860).toNat / 5
  have ht : 1 ≤ t := by dsimp [t];omega
  have parts : m = 24860+5*t ∨ m = 24861+5*t ∨ m = 24862+5*t ∨ m = 24863+5*t ∨
      m = 24859+5*((t+1:ℕ):ℤ) := by dsimp [t];omega
  have pt := hp t
  have lt := leg t ht
  have bt := hb t
  rcases parts with e|e|e|e|e
  · rw [show m-1=24859+5*t by omega,J,show m-2=24863+5*((t-1:ℕ):ℤ) by omega,E,
        Nat.sub_add_cancel ht]
    refine ⟨by omega,by omega,?_⟩
    rw [show m-5*(g t:ℤ)=24860+5*((t-g t:ℕ):ℤ) by omega,A,
        show m-5*(f t:ℤ)=24860+5*((t-f t:ℕ):ℤ) by omega,A,e,A,H t ht]
    omega
  · rw [show m-1=24860+5*t by omega,A,show m-2=24859+5*t by omega,J]
    refine ⟨by omega,by omega,?_⟩
    rw [az _ (by omega : m-24860*(h t:ℤ) ≤ 0),
        show m-5*(g t:ℤ)=24861+5*((t-g t:ℕ):ℤ) by omega,B,e,B,zero_add]
  · rw [show m-1=24861+5*t by omega,B,show m-2=24860+5*t by omega,A]
    refine ⟨by omega,by omega,?_⟩
    rw [az _ (by omega : m-24860*(h t:ℤ) ≤ 0),show m-4=24863+5*((t-1:ℕ):ℤ) by omega,
        E,Nat.sub_add_cancel ht,e,C _ ht,add_zero]
  · rw [show m-1=24862+5*t by omega,C _ ht,show m-2=24861+5*t by omega,B]
    refine ⟨by omega,by omega,?_⟩
    rw [show m-5*(f t:ℤ)=24863+5*((t-f t:ℕ):ℤ) by omega,E,show m-4=24859+5*t by omega,J,e,E]
    have eq := F (t+1) (by omega)
    rw [Nat.add_sub_cancel] at eq
    rw [show t-f t+1=t+1-f t by omega]
    omega
  · have ps := hp (t+1)
    have ls := leg (t+1) (by omega)
    rw [show m-1=24863+5*t by omega,E,show m-2=24862+5*t by omega,C _ ht]
    refine ⟨by omega,by omega,?_⟩
    rw [show m-5*(f (t+1):ℤ)=24859+5*((t+1-f (t+1):ℕ):ℤ) by omega,J,
        show m-5*(f t:ℤ)=24859+5*((t+1-f t:ℕ):ℤ) by omega,J,e,J]
    have eq := G (t+1) (by omega)
    rw [Nat.add_sub_cancel] at eq
    omega

-- The finite prefix through the end of block 4972.
def H1 : Prop :=
  ∃ b : ℕ → ℕ,
    (∀ i, i ≤ 42 → b i = i) ∧
    (∀ i, 1 ≤ i → i ≤ 24864 → 1 ≤ b i) ∧
    (∀ i, 42 < i → i ≤ 24864 → b i = b (i-b (i-1)) + b (i-b (i-2))) ∧
    b 24859 = 5 ∧ b 24860 = 24860 ∧ b 24861 = 4 ∧ b 24863 = 5 ∧ b 24864 = 5

-- A single estimate on two total recurrences. Set the unused value f(0) to 1
-- so that both coordinates are always positive even under truncated subtraction.
def H2 : Prop :=
  ∀ f g : ℕ → ℕ, f 0 = 1 → f 1 = 1 → g 0 = 1 → g 1 = 1 →
    (∀ n, 1 ≤ f n ∧ 1 ≤ g n) →
    (∀ n, 2 ≤ n → f n = f (n-f (n-1)) + g (n-1)) →
    (∀ n, 2 ≤ n → g n = g (n-f n) + g (n-f (n-1))) →
    ∀ n, f n + g n ≤ n+3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a274055.main := by
  rintro ⟨b,init,bp,br,p0,p1,p2,p3,p4⟩ bound
  obtain ⟨f,g,f0,f1,g0,g1,hp,F,G⟩ := total_pair
  have hb := bound f g f0 f1 g0 g1 hp F G
  have lg := legal f g f0 f1 g0 g1 hp F G hb
  obtain ⟨h,h0,H⟩ := total_h f g hp
  have hh := h_bound f g h hp hb h0 H
  obtain ⟨a,base,A,B,C,E,J⟩ := glue b f g h g0 g1 f1 h0 p0 p1 p2 p3 p4
  have az : ∀ m : ℤ, m ≤ 0 → a m = 0 := by
    intro m hm
    rw [base m (by omega),init _ (by omega)]
    omega
  refine ⟨f,g,h,a,f1,?_,g0,g1,?_,h0,?_,az,?_,?_,?_,?_,?_,?_,?_⟩
  · intro n hn
    have := lg (n-1) (by omega)
    exact ⟨(hp _).1,by omega,F n hn⟩
  · intro n hn
    have := lg (n-1) (by omega)
    exact ⟨(hp _).1,(lg n (by omega)).1,by omega,G n hn⟩
  · intro n hn
    exact ⟨(hp _).1,(lg n hn).1,(hp _).2,(lg n hn).2,H n hn⟩
  · intro m hm he
    rw [base m (by omega),init _ (by omega)]
    omega
  · intro m hm
    by_cases hi : m ≤ 24864
    · rw [base (m-1) (by omega),base (m-2) (by omega),base m hi,
          base (m-↑(b (m-1).toNat)) (by omega),base (m-↑(b (m-2).toNat)) (by omega)]
      have := bp (m-1).toNat (by omega) (by omega)
      have := bp (m-2).toNat (by omega) (by omega)
      refine ⟨by omega,by omega,?_⟩
      rw [br m.toNat (by omega) (by omega),
        show m.toNat-1=(m-1).toNat by omega,show m.toNat-2=(m-2).toNat by omega,
        show (m-↑(b (m-1).toNat)).toNat=m.toNat-b (m-1).toNat by omega,
        show (m-↑(b (m-2).toNat)).toNat=m.toNat-b (m-2).toNat by omega,Nat.cast_add]
    · exact tail f g h a hp lg F G H hh az A B C E J m (by omega)
  · intro n hn
    rw [show 5*(n:ℤ)=24860+5*((n-4972:ℕ):ℤ) by omega,A]
  · intro n hn
    rw [show 5*(n:ℤ)+1=24861+5*((n-4972:ℕ):ℤ) by omega,B]
  · intro n hn
    rw [show 5*(n:ℤ)+2=24862+5*((n-4972:ℕ):ℤ) by omega,C _ (by omega)]
  · intro n hn
    rw [show 5*(n:ℤ)+3=24863+5*((n-4972:ℕ):ℤ) by omega,E,
        show n-4972+1=n-4971 by omega]
  · intro n hn
    rw [show 5*(n:ℤ)+4=24859+5*((n-4971:ℕ):ℤ) by omega,J]
end OMA.R_oeis_a274055_R1
