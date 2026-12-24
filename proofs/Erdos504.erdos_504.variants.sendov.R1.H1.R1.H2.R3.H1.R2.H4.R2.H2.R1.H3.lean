import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2_H4_R2_H2_R1
import Mathlib

/-! A matching of complete chains at any prescribed layer. -/
namespace SendovChains

variable {N : ℕ} (E : ℕ → Fin N → Fin N → Prop)

private def reach (k : ℕ) (x y : Fin N) : Prop :=
  ∃ f : ℕ → Fin N × Fin N, f k = (x,y) ∧
    (∀ i ≤ k, E (2*i) (f i).1 (f i).2) ∧
    (∀ i < k, (f i).2 = (f (i+1)).1 ∨ (f i).1 = (f (i+1)).2)

private lemma start {x y : Fin N} (h : E 0 x y) : reach E 0 x y := by
  refine ⟨fun _ => (x,y), rfl, ?_, ?_⟩
  · intro i hi
    have : i = 0 := by omega
    simpa [this] using h
  · intro i hi
    omega

private lemma extend {i : ℕ} {a b x y : Fin N}
    (p : reach E i a b) (h : E (2*(i+1)) x y) (link : b = x ∨ a = y) :
    reach E (i+1) x y := by
  obtain ⟨f,eq,edge,step⟩ := p
  let g (j : ℕ) := if j ≤ i then f j else (x,y)
  have old (j : ℕ) (hj : j ≤ i) : g j = f j := if_pos hj
  have last : g (i+1) = (x,y) := if_neg (by omega)
  refine ⟨g,last,?_,?_⟩
  · intro j hj
    by_cases hj' : j ≤ i
    · rw [old j hj']
      exact edge j hj'
    · rw [show j = i+1 by omega,last]
      exact h
  · intro j hj
    by_cases hj' : j < i
    · rw [old j (by omega),old (j+1) (by omega)]
      exact step j hj'
    · rw [show j = i by omega,old i le_rfl,eq,last]
      exact link


private def back (m i : ℕ) (x y : Fin N) : Prop :=
  ∃ f : ℕ → Fin N × Fin N, f i = (x,y) ∧
    (∀ j, i ≤ j → j ≤ m → E (2*j) (f j).1 (f j).2) ∧
    (∀ j, i ≤ j → j < m → (f j).2 = (f (j+1)).1 ∨ (f j).1 = (f (j+1)).2)

private lemma finish {m : ℕ} {x y : Fin N} (h : E (2*m) x y) : back E m m x y := by
  refine ⟨fun _ => (x,y), rfl, ?_, ?_⟩
  · intro j hj hj'
    rw [show j=m by omega]
    exact h
  · intro j hj hj'
    omega

private lemma prepend {m i : ℕ} {a b x y : Fin N}
    (p : back E m (i+1) x y) (h : E (2*i) a b) (link : b = x ∨ a = y) :
    back E m i a b := by
  obtain ⟨f,eq,edge,step⟩ := p
  let g (j : ℕ) := if j = i then (a,b) else f j
  have old (j : ℕ) (hj : i < j) : g j = f j := if_neg (by omega)
  have first : g i = (a,b) := if_pos rfl
  refine ⟨g,first,?_,?_⟩
  · intro j hj hj'
    rcases hj.eq_or_lt with rfl|u
    · rw [first]
      exact h
    · rw [old j u]
      exact edge j u hj'
  · intro j hj hj'
    rcases hj.eq_or_lt with rfl|u
    · rw [first,old _ (by omega),eq]
      exact link
    · rw [old j u,old _ (by omega)]
      exact step j u hj'

def through (m p : ℕ) (x y : Fin N) : Prop :=
  ∃ f : ℕ → Fin N × Fin N, f p = (x,y) ∧
    (∀ i ≤ m, E (2*i) (f i).1 (f i).2) ∧
    (∀ i < m, (f i).2 = (f (i+1)).1 ∨ (f i).1 = (f (i+1)).2)

private lemma glue {m p : ℕ} {x y : Fin N} (a : reach E p x y) (b : back E m p x y) :
    through E m p x y := by
  obtain ⟨f,hf,ef,sf⟩ := a
  obtain ⟨g,hg,eg,sg⟩ := b
  let h (j : ℕ) := if j < p then f j else g j
  have left (i : ℕ) (hi : i ≤ p) : h i = f i := by
    rcases hi.eq_or_lt with rfl|u
    · simp [h,hf,hg]
    · exact if_pos u
  have right (i : ℕ) (hi : p ≤ i) : h i = g i := if_neg (by omega)
  refine ⟨h,(left p le_rfl).trans hf,?_,?_⟩
  · intro i hi
    rcases le_total i p with u|u
    · rw [left i u]
      exact ef i u
    · rw [right i u]
      exact eg i u hi
  · intro i hi
    rcases lt_or_ge i p with u|u
    · rw [left i u.le,left (i+1) u]
      exact sf i u
    · rw [right i u,right (i+1) (by omega)]
      exact sg i u hi

private def bin (m p i : ℕ) (x y : Fin N) : Prop :=
  (E (2*i) x y ∧ (if i < p then reach E i x y else ¬back E m i x y)) ∨ E (2*i+1) x y ∨
    (E (2*(i+1)) x y ∧ (if i < p then ¬reach E (i+1) x y else back E m (i+1) x y))

private lemma separate
    (gap : ∀ i j x y z, E i x y → E j y z → i+2 ≤ j ∨ j+2 ≤ i)
    {m p i : ℕ} {x y z : Fin N} (h : bin E m p i x y) (g : bin E m p i y z) : False := by
  rcases h with ⟨a,u⟩ | b | ⟨c,q⟩ <;> rcases g with ⟨d,r⟩ | e | ⟨f,s⟩
  · have := gap _ _ _ _ _ a d
    omega
  · have := gap _ _ _ _ _ a e
    omega
  · by_cases hi : i < p
    · rw [if_pos hi] at u s
      exact s (extend E u f (.inl rfl))
    · rw [if_neg hi] at u s
      exact u (prepend E s a (.inl rfl))
  · have := gap _ _ _ _ _ b d
    omega
  · have := gap _ _ _ _ _ b e
    omega
  · have := gap _ _ _ _ _ b f
    omega
  · by_cases hi : i < p
    · rw [if_pos hi] at q r
      exact q (extend E r c (.inr rfl))
    · rw [if_neg hi] at q r
      exact r (prepend E q d (.inr rfl))
  · have := gap _ _ _ _ _ c e
    omega
  · have := gap _ _ _ _ _ c f
    omega


private lemma place {m p k : ℕ} {x y : Fin N}
    (hp : p ≤ m) (hk : k ≤ 2*m) (h : E k x y) :
    through E m p x y ∨ ∃ i : Fin m, bin E m p i.val x y := by
  let j := k / 2
  have parity : k = 2*j ∨ k = 2*j+1 := by unfold j; omega
  rcases parity with r | r
  · rw [r] at h
    have low (hj : 0 < j) (u : if j ≤ p then ¬reach E j x y else back E m j x y) :
        ∃ i : Fin m, bin E m p i.val x y := by
      refine ⟨⟨j-1,by omega⟩,.inr (.inr ?_)⟩
      simp only [Nat.sub_add_cancel hj]
      split <;> split at u <;> first | exact ⟨h,u⟩ | omega
    rcases lt_trichotomy j p with lt|eq|gt
    · right
      by_cases a : reach E j x y
      · exact ⟨⟨j,by omega⟩,.inl ⟨h,by simpa [lt] using a⟩⟩
      · apply low
        · by_contra! h0
          rw [show j=0 by omega] at h a
          exact a (start E h)
        · rw [if_pos lt.le]
          exact a
    · subst p
      by_cases a : reach E j x y
      · by_cases b : back E m j x y
        · exact .inl (glue E a b)
        · have ne : j ≠ m := by
            rintro rfl
            exact b (finish E h)
          exact .inr ⟨⟨j,by omega⟩,.inl ⟨h,by simp [b]⟩⟩
      · right
        apply low
        · by_contra! h0
          rw [show j=0 by omega] at h a
          exact a (start E h)
        · simp [a]
    · right
      by_cases b : back E m j x y
      · exact low (by omega) (by rw [if_neg (by omega)]; exact b)
      · have ne : j ≠ m := by
          rintro rfl
          exact b (finish E h)
        exact ⟨⟨j,by omega⟩,.inl ⟨h,by rw [if_neg (by simp; omega)]; exact b⟩⟩
  · rw [r] at h
    exact .inr ⟨⟨j,by omega⟩,.inr (.inl h)⟩

/-- In a layered orientation of a complete graph, choose any even layer.
At least N - 2^m vertex-disjoint edges there extend to complete chains. -/
theorem matching {m p : ℕ} (hp : p ≤ m)
    (cover : ∀ x y, x ≠ y → ∃ k ≤ 2*m, E k x y ∨ E k y x)
    (gap : ∀ i j x y z, E i x y → E j y z → i+2 ≤ j ∨ j+2 ≤ i) :
    ∃ (T : Finset (Fin N)) (f : Fin N → Fin N), N ≤ T.card + 2^m ∧
      Set.InjOn f ↑T ∧ ∀ x ∈ T, f x ∉ T ∧ through E m p x (f x) := by
  classical
  let code (x : Fin N) (i : Fin m) := decide (∃ z, bin E m p i.val x z)
  have diff (x y : Fin N) (k : ℕ) (hk : k ≤ 2*m) (h : E k x y)
      (eq : code x = code y) : through E m p x y := by
    rcases place E hp hk h with a|⟨i,hi⟩
    · exact a
    have a : code x i = true := decide_eq_true ⟨_,hi⟩
    rw [eq] at a
    obtain ⟨z,hz⟩ := of_decide_eq_true a
    exact (separate E gap hi hz).elim
  have coll (x y : Fin N) (ne : x ≠ y) (eq : code x = code y) :
      through E m p x y ∨ through E m p y x := by
    obtain ⟨k,hk,h|h⟩ := cover x y ne
    · exact .inl (diff x y k hk h eq)
    · exact .inr (diff y x k hk h eq.symm)
  let T := Finset.univ.filter fun x => ∃ y, code x = code y ∧ through E m p x y
  have mem (x : Fin N) : x ∈ T ↔ ∃ y, code x = code y ∧ through E m p x y := by
    simp [T]
  have no (x y : Fin N) (edge : through E m p x y) : y ∉ T := by
    rintro h
    obtain ⟨z,_,g,hg,eg,_⟩ := (mem y).mp h
    obtain ⟨f,hf,ef,_⟩ := edge
    have a := ef p hp
    have b := eg p hp
    rw [hf] at a
    rw [hg] at b
    have := gap _ _ _ _ _ a b
    omega
  -- Choose a mate on T and extend the function by the identity off T.
  let f (x : Fin N) := if hx : x ∈ T then Classical.choose ((mem x).mp hx) else x
  have hf (x : Fin N) (hx : x ∈ T) : code x = code (f x) ∧ through E m p x (f x) := by
    simpa only [f, dif_pos hx] using Classical.choose_spec ((mem x).mp hx)
  refine ⟨T,f,?_,?_,fun x hx => ⟨no _ _ (hf x hx).2,(hf x hx).2⟩⟩
  · have inj : Function.Injective (fun x : ↥(Tᶜ : Finset (Fin N)) => code x.val) := by
      intro x y he
      apply Subtype.ext
      by_contra ne
      rcases coll _ _ ne he with e|e
      · exact Finset.mem_compl.mp x.property ((mem _).mpr ⟨_,he,e⟩)
      · exact Finset.mem_compl.mp y.property ((mem _).mpr ⟨_,Eq.symm he,e⟩)
    have b := Fintype.card_le_of_injective _ inj
    simp only [Fintype.card_coe, Finset.card_compl, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_bool] at b
    omega
  · intro x hx y hy he
    have eq := (hf x hx).1.trans ((congrArg code he).trans (hf y hy).1.symm)
    by_contra ne
    rcases coll _ _ ne eq with e|e
    · exact no _ _ e hy
    · exact no _ _ e hx

end SendovChains

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2_H4_R2_H2_R1.H3 := by
  intro N m p E hp cover gap
  exact SendovChains.matching E hp cover gap
