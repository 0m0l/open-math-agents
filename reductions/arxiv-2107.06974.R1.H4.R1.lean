import OMAReductions.R_arxiv_2107_06974_R1

/-!
A variant of the rank and concatenation argument of Dudek, Grytczuk
and Ruciński, arXiv:2107.06974, Section 2. A direction consists of r
orders. The directions only need to cover comparisons. For example, at
r = 3 the seven lines of the Fano plane suffice for seven orders.
The target exponent requires further progress in the uncovered case.
-/

namespace OMA.R_arxiv_2107_06974_R1_H4_R1

open OMA.S_arxiv_2107_06974 Equiv Finset

/-- Each pair is comparable in some direction. Use a vector of ranks. -/
def H1 : Prop :=
  ∀ (n r q e m : ℕ) (u : Fin e → Fin r → Fin q → Fin n),
    0 < r → 0 < m → (m-1)^e < q →
    (∀ i j, i ≠ j → ∃ d, (∀ a, u d a i < u d a j) ∨ (∀ a, u d a j < u d a i)) →
    ∃ (d : Fin e) (x : Fin m → Fin q), Function.Injective x ∧
      ∀ a, StrictMono (fun i => u d a (x i))

/-- Sort a sample by value, discarding groups that cross bin boundaries. -/
def H2 : Prop :=
  ∀ (n v q w : ℕ) (π : Perm (Fin n)) (S : Finset (Fin n)),
    0 < v → 0 < w → n ≤ 2*q*w → S.card = 4*q*v →
    ∃ g : Fin q → Fin v → Fin n,
      (∀ i a, g i a ∈ S) ∧ (∀ i, Function.Injective (g i)) ∧
      (∀ i j, i < j → ∀ a b, π (g i a) < π (g j b)) ∧
      (∀ i a b, (π (g i a)).val / w = (π (g i b)).val / w)

/-- Take a prefix and discard at most m value bins at each round. -/
def H3 : Prop :=
  ∀ (n r m w D L : ℕ) (π : Perm (Fin n)), 0 < r → 0 < w →
    (D + m*w)*L ≤ n →
    (∀ S : Finset (Fin n), S.card = D →
      ∃ p : Fin r → Fin m → Fin n,
        (∀ a i, p a i ∈ S) ∧ (∀ a, StrictMono (p a)) ∧
        Function.Injective (fun u : Fin r × Fin m => p u.1 u.2) ∧
        (∀ a b i j, π (p a i) < π (p a j) ↔ π (p b i) < π (p b j)) ∧
        (∀ a b i, (π (p a i)).val / w = (π (p b i)).val / w)) →
    HasTuplet π r (m*L)

/-- Remaining case. In each direction we may choose r distinct positions
afresh in each group. A failure to cover all pairs calls for a global
tuplet, which may use positions outside the groups. -/
def H4 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ v : ℕ, r ≤ v ∧ ∀ m : ℕ, 0 < m →
    let q := m^r
    let n := 8*v * m^(2*r-1)
    let w := 4*v * m^(r-1)
    ∀ (π : Perm (Fin n)) (g : Fin q → Fin v → Fin n),
      (∀ i, Function.Injective (g i)) →
      (∀ i j, i < j → ∀ a b, π (g i a) < π (g j b)) →
      (∀ i a b, (π (g i a)).val / w = (π (g i b)).val / w) →
      (¬∃ c : Fin r → Fin q → (Fin r ↪ Fin v),
        ∀ i j, i ≠ j → ∃ d,
          (∀ a, g i (c d i a) < g j (c d j a)) ∨
          (∀ a, g j (c d j a) < g i (c d i a))) →
      HasTuplet π r q

section Bounds

private theorem coverBound (ranks : H1) (groups : H2) (glue : H3)
    (r v e : ℕ) (hr : 0 < r) (vp : 0 < v) (ep : 0 < e)
    (m : ℕ) (hm : 0 < m) (π : Perm (Fin (8*v*m^(2*e-1))))
    (step : ∀ g : Fin (m^e) → Fin v → Fin (8*v*m^(2*e-1)),
      (∀ i, Function.Injective (g i)) →
      (∀ i j, i < j → ∀ a b, π (g i a) < π (g j b)) →
      (∀ i a b, (π (g i a)).val / (4*v*m^(e-1)) = (π (g i b)).val / (4*v*m^(e-1))) →
      ∃ c : Fin e → Fin (m^e) → (Fin r ↪ Fin v),
        ∀ i j, i ≠ j → ∃ d,
          (∀ a, g i (c d i a) < g j (c d j a)) ∨
          (∀ a, g j (c d j a) < g i (c d i a))) :
    HasTuplet π r (m^e) := by
  let L := m^(e-1)
  let q := m^e
  let w := 4*v*L
  let n := 8*v*m^(2*e-1)
  have wp : 0 < w := by unfold w L; positivity
  have qm : m*L = q := by
    unfold q L
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ e)]
  have eq : n = 2*q*w := by
    unfold n w L q
    rw [show 2*e-1 = e+(e-1) by omega, pow_add]
    ring
  have budget : (4*q*v + m*w)*L ≤ n := by
    rw [eq]
    unfold w
    rw [show m*(4*v*L) = 4*v*q by rw [← qm]; ring]
    exact le_of_eq (by ring)
  change HasTuplet π r q
  rw [← qm]
  apply glue n r m w (4*q*v) L π (by omega) wp budget
  intro S hs
  obtain ⟨g,mem,gi,sep,bin⟩ := groups n v q w π S vp wp eq.le hs
  obtain ⟨c,cov⟩ := step g gi sep bin
  obtain ⟨d,x,xi,ord⟩ := ranks n r q e m (fun j a i => g i (c j i a)) (by omega) hm
    (Nat.pow_lt_pow_left (by omega : m-1 < m) (by omega : e ≠ 0)) cov
  let p := fun a i => g (x i) (c d (x i) a)
  have cmp (a b : Fin r) (i j : Fin m) (lt : i ≠ j) :
      π (p a i) < π (p b j) ↔ x i < x j := by
    rcases (xi.ne lt).lt_or_gt with u|u
    · exact iff_of_true (sep _ _ u _ _) u
    · exact iff_of_false (not_lt_of_ge (sep _ _ u _ _).le) (not_lt_of_ge u.le)
  refine ⟨p,fun _ _ => mem _ _,ord,?_,?_,fun _ _ _ => bin _ _ _⟩
  · rintro ⟨a,i⟩ ⟨b,j⟩ he
    change p a i = p b j at he
    by_cases u : i = j
    · subst j
      exact Prod.ext ((c d (x i)).injective (gi _ he)) rfl
    rcases (xi.ne u).lt_or_gt with l|l
    · exact False.elim (((cmp a b i j u).mpr l).ne (congrArg π he))
    exact False.elim (((cmp b a j i (Ne.symm u)).mpr l).ne (congrArg π he.symm))
  · intro a b i j
    by_cases u : i = j
    · simp [u]
    exact (cmp a a i j u).trans (cmp b b i j u).symm

private theorem fanoLines :
    ∃ line : Fin 7 → (Fin 3 ↪ Fin 7), ∀ color : Fin 7 → Bool,
      ∃ d : Fin 7, (∀ a, color (line d a) = true) ∨ (∀ a, color (line d a) = false) := by
  let points : Fin 7 → Fin 3 → Fin 7 :=
    ![![0,1,2],![0,3,4],![0,5,6],![1,3,5],![1,4,6],![2,3,6],![2,4,5]]
  let line (d : Fin 7) : Fin 3 ↪ Fin 7 :=
    ⟨points d, (show ∀ j i k, points j i = points j k → i = k by unfold points; decide) d⟩
  have cover (color : Fin 7 → Bool) :
      ∃ d : Fin 7, (∀ a, color (line d a) = true) ∨ (∀ a, color (line d a) = false) := by
    have check : ∀ a b c d e f g : Bool, ∃ t : Fin 7,
        (∀ i, (![a,b,c,d,e,f,g] : Fin 7 → Bool) (points t i) = true) ∨
        (∀ i, (![a,b,c,d,e,f,g] : Fin 7 → Bool) (points t i) = false) := by
      unfold points
      decide
    have eq : color = ![color 0,color 1,color 2,color 3,color 4,color 5,color 6] := by
      funext j
      fin_cases j <;> rfl
    rw [eq]
    exact check _ _ _ _ _ _ _
  exact ⟨line,cover⟩

private theorem fromEdges (ranks : H1) (groups : H2) (glue : H3)
    (r v e : ℕ) (hr : 0 < r) (vp : 0 < v) (ep : 0 < e)
    (line : Fin e → (Fin r ↪ Fin v))
    (cover : ∀ color : Fin v → Bool, ∃ d : Fin e,
      (∀ a, color (line d a) = true) ∨ (∀ a, color (line d a) = false))
    (m : ℕ) (hm : 0 < m) (π : Perm (Fin (8*v*m^(2*e-1)))) :
    HasTuplet π r (m^e) := by
  apply coverBound ranks groups glue r v e hr vp ep m hm π
  intro g _ sep _
  refine ⟨fun d _ => line d,?_⟩
  intro i j ne
  have distinct (x : Fin v) : g i x ≠ g j x := by
    rcases ne.lt_or_gt with l|l
    · exact fun h => (sep _ _ l x x).ne (congrArg π h)
    exact fun h => (sep _ _ l x x).ne (congrArg π h.symm)
  obtain ⟨d,h⟩ := cover (fun x => decide (g i x < g j x))
  refine ⟨d,?_⟩
  rcases h with t|t
  · exact Or.inl fun a => of_decide_eq_true (t a)
  exact Or.inr fun a => (lt_of_le_of_ne (le_of_not_gt (of_decide_eq_false (t a)))
    (distinct _).symm)

private theorem threeCopies (ranks : H1) (groups : H2) (glue : H3)
    (m : ℕ) (hm : 0 < m) (π : Perm (Fin (56*m^13))) : HasTuplet π 3 (m^7) := by
  obtain ⟨line,cover⟩ := fanoLines
  exact fromEdges ranks groups glue 3 7 7 (by decide) (by decide) (by decide) line cover m hm π

open Function

private theorem estimateJoin {n a b s t : ℕ} (big : 14 ≤ n)
    (eq : a+b = n) (ab : a ≤ b) (ba : b ≤ a+1)
    (S : 2*a*s ≤ 4^a) (T : 2*b*t ≤ 4^b) :
    2*n*(s*t+s*t+t*t) ≤ 4^n := by
  let z := n-1
  have zs : z*s ≤ 4^a := (Nat.mul_le_mul_right s (by unfold z; omega : z ≤ 2*a)).trans S
  have zt : z*t ≤ 4^b := (Nat.mul_le_mul_right t (by unfold z; omega : z ≤ 2*b)).trans T
  have prod : z^2*(s*t) ≤ 4^n := by
    rw [sq,mul_mul_mul_comm,← eq,pow_add]
    exact Nat.mul_le_mul zs zt
  have square : z^2*(t*t) ≤ 4^n*4 := by
    rw [sq,mul_mul_mul_comm,← pow_succ]
    exact (Nat.mul_le_mul zt zt).trans (by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega))
  have large : 2*n*6 ≤ z^2 := by
    have hz : z+1=n := by unfold z; omega
    have l : 13 ≤ z := by omega
    nlinarith [Nat.mul_le_mul_right z l]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 6 by decide)
  calc
    _ = 2*n*6*(s*t+s*t+t*t) := by ring
    _ ≤ z^2*(s*t+s*t+t*t) := Nat.mul_le_mul_right _ large
    _ ≤ 6*4^n := by rw [mul_add,mul_add]; omega


private theorem central (n : ℕ) (h : 4 ≤ n) : 4^n < n*n.centralBinom := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    rw [Nat.succ_mul_centralBinom_succ,pow_succ]
    nlinarith [Nat.zero_le n.centralBinom]

private theorem halfCentral (n : ℕ) (p : 0 < n) :
    n.centralBinom = 2 * (2*n-1).choose n := by
  cases n with
  | zero => omega
  | succ k =>
    rw [Nat.centralBinom_eq_two_mul_choose,
      show 2*(k+1)-1 = 2*k+1 by omega, show 2*(k+1) = (2*k+1)+1 by omega,
      Nat.choose_succ_succ, Nat.choose_symm_of_eq_add (show 2*k+1=k+(k+1) by omega),two_mul ((2*k+1).choose (k+1))]

/-- For every r at least three, a strictly smaller direction count than
the binomial parameter of Theorem 1.1 of arXiv:2107.06974 suffices.
Only the three proved hypotheses enter this result. -/
private theorem improved (ranks : H1) (groups : H2) (glue : H3) (r : ℕ) (hr : 3 ≤ r) :
    ∃ e v : ℕ, 0 < e ∧ 0 < v ∧ e < (2*r-1).choose r ∧
      ∀ m : ℕ, 0 < m → ∀ π : Perm (Fin (8*v*m^(2*e-1))), HasTuplet π r (m^e) := by
  let Family (r e : ℕ) : Prop :=
    ∃ (V E : Type) (_ : Nonempty V) (_ : Fintype V) (fe : Fintype E),
      @Fintype.card E fe = e ∧ ∃ line : E → (Fin r ↪ V),
        ∀ c : V → Bool, ∃ d : E, ∃ b : Bool, ∀ i, c (line d i) = b

  let mergeRows {a b k : ℕ} {V : Type} (h : k ≤ a+b) (f : Fin a ↪ V)
      (g : Fin b ↪ V) (dis : ∀ i j, f i ≠ g j) : Fin k ↪ V :=
    ((Fin.castLEEmb h).trans finSumFinEquiv.symm.toEmbedding).trans
      ⟨Sum.elim f g, Sum.elim_injective.mpr ⟨f.injective,g.injective,dis⟩⟩

  have joinMono {a b k : ℕ} {V : Type} (h : k ≤ a+b) (f : Fin a ↪ V)
      (g : Fin b ↪ V) (dis : ∀ i j, f i ≠ g j) (c : V → Bool) (x : Bool)
      (hf : ∀ i, c (f i) = x) (hg : ∀ j, c (g j) = x) :
      ∀ i, c (mergeRows h f g dis i) = x := by
    intro i
    suffices ∀ z : Fin a ⊕ Fin b, c (Sum.elim f g z) = x from this _
    exact Sum.rec hf hg

  have combine {a b s t : ℕ} (h : a ≤ b) (A : Family a s) (B : Family b t) :
      Family (a+b) (s*t+s*t+t*t) := by
    obtain ⟨U,E,hu,fu,fe,he,f,F⟩ := A
    obtain ⟨V,D,hv,fv,fd,hd,g,G⟩ := B
    let W := U ⊕ V ⊕ V
    let i : U ↪ W := Embedding.inl
    let j : V ↪ W := Embedding.inl.trans Embedding.inr
    let k : V ↪ W := Embedding.inr.trans Embedding.inr
    let ij (z : E × D) := mergeRows le_rfl ((f z.1).trans i) ((g z.2).trans j) (fun _ _ => by intro impossible; cases impossible)
    let ik (z : E × D) := mergeRows le_rfl ((f z.1).trans i) ((g z.2).trans k) (fun _ _ => by intro impossible; cases impossible)
    let jk (z : D × D) := mergeRows (show a+b ≤ b+b by omega)
      ((g z.1).trans j) ((g z.2).trans k) (fun _ _ => by simp [j,k])
    refine ⟨W,(E × D ⊕ E × D) ⊕ D × D, inferInstance,inferInstance,inferInstance,
      by simp only [Fintype.card_sum,Fintype.card_prod,he,hd],Sum.elim (Sum.elim ij ik) jk,?_⟩
    intro c
    obtain ⟨x,p,X⟩ := F (c ∘ i)
    obtain ⟨y,q,Y⟩ := G (c ∘ j)
    obtain ⟨z,u,Z⟩ := G (c ∘ k)
    rcases (show p = q ∨ p = u ∨ q = u by cases p <;> cases q <;> cases u <;> decide) with a1|a2|a3
    · subst q
      refine ⟨Sum.inl (Sum.inl (x,y)),p,?_⟩
      change ∀ l, c (ij (x,y) l) = p
      unfold ij
      exact joinMono le_rfl _ _ (fun _ _ => by intro impossible; cases impossible) c p X Y
    · subst u
      refine ⟨Sum.inl (Sum.inr (x,z)),p,?_⟩
      change ∀ l, c (ik (x,z) l) = p
      unfold ik
      exact joinMono le_rfl _ _ (fun _ _ => by intro impossible; cases impossible) c p X Z
    · subst u
      refine ⟨Sum.inr (y,z),q,?_⟩
      change ∀ l, c (jk (y,z) l) = q
      unfold jk
      exact joinMono (show a+b ≤ b+b by omega) _ _ (fun _ _ => by simp [j,k]) c q Y Z

  have oneFamily : Family 1 1 := by
    refine ⟨Fin 1,Fin 1,inferInstance,inferInstance,inferInstance,Fintype.card_fin _,
      fun _ => Embedding.refl _,fun c => ⟨0,c 0,?_⟩⟩
    intro i
    exact congrArg c (Subsingleton.elim i 0)

  have twoFamily : Family 2 3 := combine le_rfl oneFamily oneFamily

  obtain ⟨line,fano⟩ := fanoLines
  have threeFamily : Family 3 7 := by
    refine ⟨Fin 7,Fin 7,inferInstance,inferInstance,inferInstance,Fintype.card_fin _,line,?_⟩
    intro c
    obtain ⟨d,h⟩ := fano c
    exact ⟨d,h.elim (fun t => ⟨true,t⟩) (fun t => ⟨false,t⟩)⟩
  have elementary (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 13) :
      ∃ e, Family n e ∧ 2*n*e ≤ 4^n := by
    have f1 := oneFamily
    have f2 := twoFamily
    have f3 := threeFamily
    have f4 : Family 4 27 := combine (by decide : 2 ≤ 2) f2 f2
    have f5 : Family 5 91 := combine (by decide : 2 ≤ 3) f2 f3
    have f6 : Family 6 147 := combine (by decide : 3 ≤ 3) f3 f3
    have f7 : Family 7 1107 := combine (by decide : 3 ≤ 4) f3 f4
    have f8 : Family 8 2187 := combine (by decide : 4 ≤ 4) f4 f4
    have f9 : Family 9 13195 := combine (by decide : 4 ≤ 5) f4 f5
    have f10 : Family 10 24843 := combine (by decide : 5 ≤ 5) f5 f5
    have f11 : Family 11 48363 := combine (by decide : 5 ≤ 6) f5 f6
    have f12 : Family 12 64827 := combine (by decide : 6 ≤ 6) f6 f6
    have f13 : Family 13 1550907 := combine (by decide : 6 ≤ 7) f6 f7
    interval_cases n
    · exact ⟨1,f1,by decide⟩
    · exact ⟨3,f2,by decide⟩
    · exact ⟨7,f3,by decide⟩
    · exact ⟨27,f4,by decide⟩
    · exact ⟨91,f5,by decide⟩
    · exact ⟨147,f6,by decide⟩
    · exact ⟨1107,f7,by decide⟩
    · exact ⟨2187,f8,by decide⟩
    · exact ⟨13195,f9,by decide⟩
    · exact ⟨24843,f10,by decide⟩
    · exact ⟨48363,f11,by decide⟩
    · exact ⟨64827,f12,by decide⟩
    · exact ⟨1550907,f13,by decide⟩

  have smallFamily (n : ℕ) (pos : 1 ≤ n) : ∃ e, Family n e ∧ 2*n*e ≤ 4^n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases small : n ≤ 13
      · exact elementary n pos small
      let a := n/2
      let b := n-a
      have h : a+b=n := by unfold b a; omega
      obtain ⟨s,S,hs⟩ := ih a (by unfold a; omega) (by unfold a; omega)
      obtain ⟨t,T,ht⟩ := ih b (by unfold b a; omega) (by unfold b a; omega)
      have ab : a ≤ b := by unfold b a; omega
      refine ⟨s*t+s*t+t*t,by rw [← h]; exact combine ab S T,estimateJoin (by omega) h ab (by unfold b a; omega) hs ht⟩

  have fewer (r : ℕ) (hr : 3 ≤ r) : ∃ e, Family r e ∧ e < (2*r-1).choose r := by
    by_cases h : r=3
    · subst r
      exact ⟨7,threeFamily,by decide⟩
    obtain ⟨e,H,b⟩ := smallFamily r (by omega)
    refine ⟨e,H,?_⟩
    have large := central r (by omega)
    rw [halfCentral r (by omega)] at large
    apply (Nat.mul_lt_mul_left (show 0 < 2*r by omega)).mp
    rw [← mul_assoc, mul_comm r 2] at large
    exact b.trans_lt large
  obtain ⟨e,⟨V,E,hv,fv,fe,he,g,cover⟩,lt⟩ := fewer r hr
  have ep : 0 < e := by
    obtain ⟨x,_⟩ := cover (fun _ => false)
    exact he ▸ Fintype.card_pos_iff.mpr ⟨x⟩
  let v := Fintype.card V
  have vp : 0 < v := Fintype.card_pos
  let p : E ≃ Fin e := Fintype.equivFinOfCardEq he
  let t : V ≃ Fin v := Fintype.equivFin V
  let edge : Fin e → (Fin r ↪ Fin v) := fun j => (g (p.symm j)).trans t.toEmbedding
  have col (c : Fin v → Bool) : ∃ d : Fin e,
      (∀ a, c (edge d a) = true) ∨ (∀ a, c (edge d a) = false) := by
    obtain ⟨x,b,h⟩ := cover (c ∘ t)
    refine ⟨p x,?_⟩
    have same (a : Fin r) : c (edge (p x) a) = b := by
      change c (t (g (p.symm (p x)) a)) = b
      rw [p.symm_apply_apply]
      exact h a
    cases b
    · exact Or.inr same
    · exact Or.inl same
  exact ⟨e,v,ep,vp,lt,fromEdges ranks groups glue r v e (by omega) vp ep edge col⟩

end Bounds

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2107_06974_R1.H4 := by
  intro ranks groups glue residual r hr
  obtain ⟨v,hv,step⟩ := residual r hr
  have vp : 0 < v := by omega
  refine ⟨8*v,by positivity,?_⟩
  intro m hm π
  by_contra fail
  apply fail
  apply coverBound ranks groups glue r v r (by omega) vp (by omega) m hm π
  intro g gi sep bin
  exact not_not.mp (mt (step m hm π g gi sep bin) fail)

end OMA.R_arxiv_2107_06974_R1_H4_R1
