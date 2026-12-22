import OMAReductions.R_oeis_a141823_R1

-- Reduction oeis-a141823.R1.H1.R1 of step oeis-a141823.R1.H1
-- Credit: @nixhound

namespace OMA.R_oeis_a141823_R1_H1_R1

/-!
For a word with endpoints in the interval from 2 to 4, folding sends its continuant
q to t*q² for any t from 1 to 6. The normalized fold at t=1 has central digits b+1
and b-1. This is the continued-fraction folding construction used in
*Radical bound for Zaremba's conjecture*. The two binary exponent remainders for
2^a*3^b select t from 1, 2, 3, 6. A separate alternating digit identity gives
bounded words for a family of doubled denominators.
-/

private theorem continuant_duality (st : ℕ → ℕ × ℕ → ℕ × ℕ)
    (hst : ∀ a z, st a z = (a*z.1+z.2,z.1)) (w : List ℕ) (u v : ℕ × ℕ) :
    u.1*(w.foldr st v).1 + u.2*(w.foldr st v).2 =
    (w.reverse.foldr st u).1*v.1 + (w.reverse.foldr st u).2*v.2 := by
  induction w generalizing u with
  | nil => simp
  | cons a w ih =>
    simp only [List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil]
    rw [← ih (st a u), hst a u, hst a (w.foldr st v)]
    simp only
    ring

private theorem continuant_fold_square (st : ℕ → ℕ × ℕ → ℕ × ℕ)
    (hst : ∀ a z, st a z = (a*z.1+z.2,z.1)) (w : List ℕ) (a t : ℕ) (ha : 1 ≤ a) (ht : 1 ≤ t) :
    ((w ++ [a,t-1,1,a-1] ++ w.reverse).foldr st (1,0)).1 =
      t*(w.foldr st (a,1)).1^2 := by
  let z := w.reverse.foldr st (1,0)
  have he (v : ℕ × ℕ) : (w.foldr st v).1 = z.1*v.1+z.2*v.2 := by
    simpa [z] using continuant_duality st hst w (1,0) v
  simp only [List.foldr_append, List.foldr_cons, List.foldr_nil]
  change (w.foldr st (st a (st (t-1) (st 1 (st (a-1) z))))).1 = _
  rw [he, he]
  simp only [hst, one_mul, mul_one]
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le ht
  simp [hb,hs]
  ring

private theorem continuant_square_normal (st : ℕ → ℕ × ℕ → ℕ × ℕ)
    (hst : ∀ a z, st a z = (a*z.1+z.2,z.1)) (w : List ℕ) (b : ℕ) (hb : 1 ≤ b) :
    ((w ++ [b+1,b-1] ++ w.reverse).foldr st (1,0)).1 = (w.foldr st (b,1)).1^2 := by
  have h := continuant_fold_square st hst w b 1 hb (by decide)
  simp only [one_mul, Nat.sub_self, List.foldr_append, List.foldr_cons, List.foldr_nil] at h ⊢
  let z := st (b-1) (w.reverse.foldr st (1,0))
  have hz : st b (st 0 (st 1 z)) = st (b+1) z := by
    simp only [hst, zero_mul, zero_add, one_mul]
    congr 1
    ring
  change (w.foldr st (st b (st 0 (st 1 z)))).1 = _ at h
  change (w.foldr st (st (b+1) z)).1 = _
  rwa [hz] at h

private theorem continuant_extend_stable (st : ℕ → ℕ × ℕ → ℕ × ℕ)
    (hst : ∀ a z, st a z = (a*z.1+z.2,z.1)) (a b t : ℕ) (w : List ℕ)
    (hb : 2 ≤ b) (hb' : b ≤ 4) (ht : 1 ≤ t) (ht' : t ≤ 6)
    (hw : ∀ d ∈ w, 1 ≤ d ∧ d ≤ 5) :
    ∃ v : List ℕ, (∀ d ∈ v, 1 ≤ d ∧ d ≤ 5) ∧
      ((a::v).foldr st (a,1)).1 = t*((a::w).foldr st (b,1)).1^2 := by
  have he (v : List ℕ) :
      (((a::w) ++ v ++ (a::w).reverse).foldr st (1,0)).1 =
        ((a::(w++v++w.reverse)).foldr st (a,1)).1 := by
    simp [List.reverse_cons, List.foldr_append,hst]
  by_cases h : t=1
  · subst t
    refine ⟨w++[b+1,b-1]++w.reverse, ?_, ?_⟩
    · intro d hd
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_reverse] at hd
      rcases hd with (hw' | h | h) | hw' <;> first | exact hw d hw' | omega
    · rw [← he, one_mul, continuant_square_normal st hst _ _ (by omega)]
  · refine ⟨w++[b,t-1,1,b-1]++w.reverse, ?_, ?_⟩
    · intro d hd
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_reverse] at hd
      rcases hd with (hw' | h' | h' | h' | h') | hw' <;> first | exact hw d hw' | omega
    · rw [← he, continuant_fold_square st hst _ _ _ (by omega) ht]

private theorem continuant_smooth_stable (st : ℕ → ℕ × ℕ → ℕ × ℕ)
    (hst : ∀ a z, st a z = (a*z.1+z.2,z.1)) (a b : ℕ) (large : 6 ≤ 2*a+3*b) :
    ∃ x y : ℕ, 2 ≤ x ∧ x ≤ 4 ∧ 2 ≤ y ∧ y ≤ 4 ∧
      ∃ w : List ℕ, (∀ d ∈ w, 1 ≤ d ∧ d ≤ 5) ∧
        ((x::w).foldr st (y,1)).1 = 2^a*3^b := by
  generalize hsum : a+b = s
  induction s using Nat.strong_induction_on generalizing a b with
  | h s ih =>
    by_cases half : 6 ≤ 2*(a/2)+3*(b/2)
    · obtain ⟨x,y,hx,hx',hy,hy',w,hw,hn⟩ :=
        ih (a/2+b/2) (by omega) (a/2) (b/2) half rfl
      let t := 2^(a%2)*3^(b%2)
      have harr : a%2=0 ∨ a%2=1 := by omega
      have hbrr : b%2=0 ∨ b%2=1 := by omega
      have ht : 1 ≤ t ∧ t ≤ 6 := by
        rcases harr with ha | ha <;> rcases hbrr with hb | hb <;> norm_num [t,ha,hb]
      obtain ⟨v,hv,he⟩ := continuant_extend_stable st hst x y t w hy hy' ht.1 ht.2 hw
      refine ⟨x,x,hx,hx',hx,hx',v,hv,?_⟩
      rw [he,hn,mul_pow,show t * ((2^(a/2))^2*(3^(b/2))^2) =
        (2^(a%2)*(2^(a/2))^2) * (3^(b%2)*(3^(b/2))^2) by dsimp [t]; ring]
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      rw [show a%2+a/2*2 = a by omega, show b%2+b/2*2=b by omega]
    · have ha : a ≤ 5 := by omega
      have hb : b ≤ 3 := by omega
      interval_cases a <;> interval_cases b <;> try omega
      · exact ⟨4,2,by decide,by decide,by decide,by decide,[],by decide,by norm_num [hst]⟩
      · exact ⟨3,2,by decide,by decide,by decide,by decide,[2,1],by decide,by norm_num [hst]⟩
      · exact ⟨3,2,by decide,by decide,by decide,by decide,[1,1],by decide,by norm_num [hst]⟩
      · exact ⟨3,2,by decide,by decide,by decide,by decide,[5,1],by decide,by norm_num [hst]⟩
      · exact ⟨2,2,by decide,by decide,by decide,by decide,[2],by decide,by norm_num [hst]⟩
      · exact ⟨3,2,by decide,by decide,by decide,by decide,[3,1],by decide,by norm_num [hst]⟩
      · exact ⟨4,2,by decide,by decide,by decide,by decide,[1,2,3],by decide,by norm_num [hst]⟩
      · exact ⟨2,2,by decide,by decide,by decide,by decide,[1],by decide,by norm_num [hst]⟩
      · exact ⟨4,4,by decide,by decide,by decide,by decide,[1],by decide,by norm_num [hst]⟩
      · exact ⟨4,4,by decide,by decide,by decide,by decide,[4],by decide,by norm_num [hst]⟩
      · exact ⟨4,2,by decide,by decide,by decide,by decide,[2,2,4],by decide,by norm_num [hst]⟩
      · exact ⟨2,2,by decide,by decide,by decide,by decide,[3],by decide,by norm_num [hst]⟩
      · exact ⟨4,3,by decide,by decide,by decide,by decide,[2,1],by decide,by norm_num [hst]⟩
      · exact ⟨4,3,by decide,by decide,by decide,by decide,[1,1],by decide,by norm_num [hst]⟩
      · exact ⟨4,3,by decide,by decide,by decide,by decide,[5,1],by decide,by norm_num [hst]⟩

private theorem continuant_smooth (st : ℕ → ℕ × ℕ → ℕ × ℕ)
    (hst : ∀ a z, st a z = (a*z.1+z.2,z.1)) (a b : ℕ) (nontrivial : 0 < a+b) :
    ∃ last : ℕ, 2 ≤ last ∧ last ≤ 5 ∧
      ∃ w : List ℕ, (∀ d ∈ w, 1 ≤ d ∧ d ≤ 5) ∧
        (w.foldr st (last,1)).1 = 2^a*3^b := by
  by_cases large : 6 ≤ 2*a+3*b
  · obtain ⟨x,y,hx,hx',hy,hy',w,hw,hn⟩ := continuant_smooth_stable st hst a b large
    refine ⟨y,hy,by omega,x::w,?_,hn⟩
    intro d hd
    rcases (List.mem_cons.mp hd) with rfl | hd
    · omega
    · exact hw _ hd
  · have ha : a ≤ 2 := by omega
    have hb : b ≤ 1 := by omega
    interval_cases a <;> interval_cases b <;> try omega
    · exact ⟨3,by decide,by decide,[],by simp,by norm_num⟩
    · exact ⟨2,by decide,by decide,[],by simp,by norm_num⟩
    · exact ⟨5,by decide,by decide,[1],by decide,by norm_num [hst]⟩
    · exact ⟨4,by decide,by decide,[],by simp,by norm_num⟩

private theorem continuant_smooth_of_small_factors (n : ℕ) (hn : 0 < n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p < 5) : ∃ a b : ℕ, n=2^a*3^b := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => exact ⟨0,0,by norm_num⟩
  | prime p hp =>
    have h5 := h p hp (dvd_refl _)
    have h2 := hp.two_le
    interval_cases p
    · exact ⟨1,0,by norm_num⟩
    · exact ⟨0,1,by norm_num⟩
    · exact ((by decide : ¬ (4:ℕ).Prime) hp).elim
  | mul u v iu iv =>
    obtain ⟨a,b,hu⟩ := iu (Nat.pos_of_mul_pos_right hn)
      (fun p pp pd => h p pp (pd.trans (dvd_mul_right u v)))
    obtain ⟨c,d,hv⟩ := iv (Nat.pos_of_mul_pos_left hn)
      (fun p pp pd => h p pp (pd.trans (dvd_mul_left v u)))
    exact ⟨a+c,b+d,by rw [hu,hv,pow_add,pow_add]; ring⟩

private theorem zarPairScale (v : List (ℕ×ℕ)) (s c : ℕ) :
    let input := v.flatMap (fun p => [p.1,s*p.2])
    let output := v.flatMap (fun p => [s*p.1,p.2])
    let f := fun (d : ℕ) (q : ℕ×ℕ) => (d*q.1+q.2,q.1)
    output.foldr f (s*c,1) = (s*(input.foldr f (c,1)).1, (input.foldr f (c,1)).2) := by
  induction v with
  | nil => rfl
  | cons p v ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldr_cons]
    dsimp only at ih ⊢
    rw [ih]
    congr 1 <;> ring

private theorem zarScaledEven (v : List (ℕ×ℕ)) (c : ℕ) (hc : 1≤c ∧ c≤2)
    (hv : ∀ p∈v, 1≤p.1 ∧ p.1≤2 ∧ 1≤p.2 ∧ p.2≤5) :
    let n := ((v.flatMap (fun p => [p.1,2*p.2])).foldr
      (fun d (q : ℕ×ℕ) => (d*q.1+q.2,q.1)) (c,1)).1
    ∃ b : ℕ, 2≤b ∧ b≤5 ∧ ∃ w : List ℕ, (∀ a∈w, 1≤a ∧ a≤5) ∧
      (w.foldr (fun d (q : ℕ×ℕ) => (d*q.1+q.2,q.1)) (b,1)).1=2*n := by
  refine ⟨2*c,by omega,by omega,v.flatMap (fun p => [2*p.1,p.2]),?_,?_⟩
  · intro d hd
    obtain ⟨p,hp,hd⟩ := List.mem_flatMap.mp hd
    obtain ⟨h1,h2,h3,h4⟩ := hv _ hp
    simp at hd
    omega
  · exact congrArg Prod.fst (zarPairScale v 2 c)

/-- Remaining even denominators which admit no fold with multiplier at most six. -/
def H1 : Prop :=
  let step := fun (d : ℕ) (u : ℕ × ℕ) => (d*u.1+u.2,u.1)
  ∀ n : ℕ, 2 ≤ n → n % 2 = 0 →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 5 ≤ p) →
    (¬ ∃ (c : ℕ) (v : List (ℕ × ℕ)), (1 ≤ c ∧ c ≤ 2) ∧
      (∀ j ∈ v, 1 ≤ j.1 ∧ j.1 ≤ 2 ∧ 1 ≤ j.2 ∧ j.2 ≤ 5) ∧
      n = 2*((v.flatMap (fun j => [j.1,2*j.2])).foldr step (c,1)).1) →
    (¬ ∃ t q : ℕ, 1 ≤ t ∧ t ≤ 6 ∧ 2 ≤ q ∧ n=t*q^2) →
    ∃ last : ℕ, 2 ≤ last ∧ last ≤ 5 ∧ ∃ w : List ℕ,
      (∀ d ∈ w, 1 ≤ d ∧ d ≤ 5) ∧ (w.foldr step (last,1)).1 = n

/-- Remaining even denominators which admit a fold, but none from a word
whose first and last digits both lie between two and four. -/
def H2 : Prop :=
  let step := fun (d : ℕ) (u : ℕ × ℕ) => (d*u.1+u.2,u.1)
  ∀ n : ℕ, 2 ≤ n → n % 2 = 0 →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 5 ≤ p) →
    (¬ ∃ (c : ℕ) (v : List (ℕ × ℕ)), (1 ≤ c ∧ c ≤ 2) ∧
      (∀ j ∈ v, 1 ≤ j.1 ∧ j.1 ≤ 2 ∧ 1 ≤ j.2 ∧ j.2 ≤ 5) ∧
      n = 2*((v.flatMap (fun j => [j.1,2*j.2])).foldr step (c,1)).1) →
    (∃ t q : ℕ, 1 ≤ t ∧ t ≤ 6 ∧ 2 ≤ q ∧ n=t*q^2) →
    (∀ t q : ℕ, 1 ≤ t → t ≤ 6 → 2 ≤ q → n=t*q^2 →
      ¬ ∃ x y : ℕ, 2 ≤ x ∧ x ≤ 4 ∧ 2 ≤ y ∧ y ≤ 4 ∧ ∃ w : List ℕ,
        (∀ d ∈ w, 1 ≤ d ∧ d ≤ 5) ∧ ((x::w).foldr step (y,1)).1 = q) →
    ∃ last : ℕ, 2 ≤ last ∧ last ≤ 5 ∧ ∃ w : List ℕ,
      (∀ d ∈ w, 1 ≤ d ∧ d ≤ 5) ∧ (w.foldr step (last,1)).1 = n

theorem main : H1 → H2 → OMA.R_oeis_a141823_R1.H1 := by
  intro h1 h2 n hn heven
  let st := fun (d : ℕ) (u : ℕ × ℕ) => (d*u.1+u.2,u.1)
  have hst (d : ℕ) (u : ℕ × ℕ) : st d u = (d*u.1+u.2,u.1) := rfl
  by_cases hp : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 5 ≤ p
  · by_cases scaled : ∃ (c : ℕ) (v : List (ℕ × ℕ)), (1 ≤ c ∧ c ≤ 2) ∧
        (∀ j ∈ v, 1 ≤ j.1 ∧ j.1 ≤ 2 ∧ 1 ≤ j.2 ∧ j.2 ≤ 5) ∧
        n = 2*((v.flatMap (fun j => [j.1,2*j.2])).foldr st (c,1)).1
    · obtain ⟨c,v,hc,hv,hv'⟩ := scaled
      rw [hv']
      exact zarScaledEven v c hc hv
    · by_cases fold : ∃ t q : ℕ, 1 ≤ t ∧ t ≤ 6 ∧ 2 ≤ q ∧ n=t*q^2
      · by_contra hfail
        apply hfail (h2 n hn heven hp scaled fold ?_)
        intro t q ht ht' _ hnq hstrong
        obtain ⟨x,y,hx,hx',hy,hy',w,hw,hq⟩ := hstrong
        obtain ⟨v,hv,hv'⟩ := continuant_extend_stable st hst x y t w hy hy' ht ht' hw
        apply hfail
        refine ⟨x,hx,by omega,x::v,?_,?_⟩
        · intro d hd
          rcases List.mem_cons.mp hd with rfl | hd
          · omega
          · exact hv d hd
        · change ((x::v).foldr st (x,1)).1 = n
          exact hv'.trans ((congrArg (fun z => t*z^2) hq).trans hnq.symm)
      · exact h1 n hn heven hp scaled fold
  · have hsmall (p : ℕ) (hpp : p.Prime) (hd : p ∣ n) : p < 5 := by
      by_contra! h
      exact hp ⟨p,hpp,hd,h⟩
    obtain ⟨a,b,hab⟩ := continuant_smooth_of_small_factors n (by omega) hsmall
    have hpos : 0 < a+b := by
      by_contra! h
      have ha : a=0 := by omega
      have hb : b=0 := by omega
      rw [ha,hb] at hab
      norm_num at hab
      omega
    rw [hab]
    exact continuant_smooth st hst a b hpos

end OMA.R_oeis_a141823_R1_H1_R1
