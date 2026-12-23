import OMAStatements.S_mo_437082
import Mathlib

-- Problem: mo-437082
-- Upstream: https://mathoverflow.net/questions/437082
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_437082
open OMA.S_mo_437082

theorem ordered (lem : LEM) (uc : UniqueChoice.{u,u}) (X : Type u)
    (w : WellOrdering X) : ¬ AdmitsParadoxicalPartition X := by
  rintro ⟨R, _, _, h⟩
  let P (q : Quot R) (x : X) := Quot.mk R x = q ∧
    ∀ y, w.lt y x → Quot.mk R y ≠ q
  have ex (q : Quot R) : ∃ x, P q x := by
    induction q using Quot.inductionOn with
    | _ a =>
      suffices ∀ x, Quot.mk R x = Quot.mk R a → ∃ z, P (Quot.mk R a) z from this a rfl
      intro x
      induction x using w.wf.induction with
      | h x ih =>
        intro hx
        rcases lem (∃ y, w.lt y x ∧ Quot.mk R y = Quot.mk R a) with ⟨y,hy,he⟩ | hn
        · exact ih y hy he
        · exact ⟨x,hx,fun y hy he => hn ⟨y,hy,he⟩⟩
  obtain ⟨f,hf⟩ := uc (Quot R) X P (by
    intro q
    obtain ⟨x,hx⟩ := ex q
    refine ⟨x,hx,?_⟩
    intro y hy
    rcases w.trich y x with hlt | he | hgt
    · exact (hx.2 y hlt hy.1).elim
    · exact he
    · exact (hy.2 x hgt hx.1).elim)
  apply h
  refine ⟨f,fun {a b} e => ?_⟩
  exact (hf a).1.symm.trans ((congrArg (Quot.mk R) e).trans (hf b).1)

theorem eqv : IsEquivRel E0 := by
  refine ⟨fun x => ⟨0,fun _ _ => rfl⟩, ?_, ?_⟩
  · rintro x y ⟨n,h⟩
    exact ⟨n,fun i hi => (h i hi).symm⟩
  · rintro x y z ⟨m,h⟩ ⟨n,k⟩
    exact ⟨max m n,fun i hi => (h i (le_max_left _ _ |>.trans hi)).trans
      (k i (le_max_right _ _ |>.trans hi))⟩

theorem embed : ∃ f : Cantor → Quot E0, Function.Injective f := by
  let g (x : Cantor) : Cantor := fun i => x i.unpair.1
  refine ⟨fun x => Quot.mk E0 (g x), ?_⟩
  intro x y he
  let S : Setoid Cantor := ⟨E0,eqv.1,eqv.2.1,eqv.2.2⟩
  have h : E0 (g x) (g y) := @Quotient.exact _ S (g x) (g y) he
  obtain ⟨n,hn⟩ := h
  funext i
  simpa [g] using hn (Nat.pair i n) (Nat.right_le_pair i n)

theorem bern (lem : LEM) (uc : UniqueChoice.{0,0}) {A B : Type}
    {f : A → B} {g : B → A} (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ k : A → B, Function.Injective k ∧ Function.Surjective k := by
  let D (x : A) := ∀ S : A → Prop, (∀ a, (¬ ∃ b, g b = a) → S a) →
    (∀ a, S a → S (g (f a))) → S x
  have step (x) (hx : D x) : D (g (f x)) := fun S s t => t x (hx S s t)
  have back (b) (hb : D (g b)) : ∃ x, D x ∧ f x = b := by
    let T (a : A) := ∀ y, g y = a → ∃ x, D x ∧ f x = y
    apply (hb (fun a => D a ∧ T a) ?_ ?_).2 b rfl
    · exact fun a ha => ⟨fun _ s _ => s a ha,fun y hy => (ha ⟨y,hy⟩).elim⟩
    · exact fun a ha => ⟨step a ha.1,fun y hy => ⟨a,ha.1,(hg hy).symm⟩⟩
  let R (a : A) (b : B) := (D a ∧ f a = b) ∨ (¬ D a ∧ g b = a)
  obtain ⟨k,hk⟩ := uc A B R (by
    intro a
    rcases lem (D a) with ha | ha
    · refine ⟨f a,Or.inl ⟨ha,rfl⟩,?_⟩
      rintro b (⟨_,e⟩ | ⟨h,_⟩)
      · exact e.symm
      · exact (h ha).elim
    · rcases lem (∃ b, g b = a) with ⟨b,hb⟩ | hn
      · refine ⟨b,Or.inr ⟨ha,hb⟩,?_⟩
        rintro c (⟨h,_⟩ | ⟨_,e⟩)
        · exact (ha h).elim
        · exact hg (e.trans hb.symm)
      · exact (ha fun _ s _ => s a hn).elim)
  refine ⟨k,?_,?_⟩
  · intro a b e
    have h : R a (k b) := e ▸ hk a
    rcases h with ⟨ha,ea⟩ | ⟨ha,ea⟩ <;> rcases hk b with ⟨hb,eb⟩ | ⟨hb,eb⟩
    · exact hf (ea.trans eb.symm)
    · exact (hb (by rw [← eb, ← ea]; exact step a ha)).elim
    · exact (ha (by rw [← ea, ← eb]; exact step b hb)).elim
    · exact ea.symm.trans eb
  · intro b
    rcases lem (D (g b)) with h | h
    · obtain ⟨a,ha,rfl⟩ := back b h
      exact ⟨a,((hk a).resolve_right fun q => q.1 ha).2.symm⟩
    · exact ⟨g b,hg ((hk (g b)).resolve_left fun q => h q.1).2⟩

def Agree (n : ℕ) (x y : Cantor) := ∀ i, i < n → x i = y i

def Thin (A : Cantor → Prop) := ∀ n x, ∃ m y, n ≤ m ∧ Agree n y x ∧
  ∀ z, Agree m z y → ¬ A z

theorem thin {A} (h : IsNowhereDense A) : Thin A := by
  intro n x
  let s := List.ofFn (fun i : Fin n => x i)
  obtain ⟨t,ht⟩ := h s
  let y : Cantor := fun i => (s ++ t)[i]?.getD false
  have cy : cyl (s ++ t) y := by
    intro i hi
    simp [y,List.getElem?_eq_getElem hi]
  have ls : s.length = n := by simp [s]
  refine ⟨(s ++ t).length,y,by simp [ls],?_,?_⟩
  · intro i hi
    rw [cy i (by simp [ls]; omega),List.getElem_append_left (by omega)]
    simp [s]
  · exact fun z hz => ht z fun i hi => (hz i hi).trans (cy i hi)

theorem constantOutside (lem : LEM) (A : Cantor → Prop)
    (inv : ∀ x y, E0 x y → (A x ↔ A y)) (hp : HasBaireProperty A) :
    ∃ F : ℕ → Cantor → Prop, (∀ i, Thin (F i)) ∧
      ∀ x y, (∀ i, ¬ F i x) → (∀ i, ¬ F i y) → (A x ↔ A y) := by
  obtain ⟨U,hu,F,hf,cover⟩ := hp
  rcases lem (∃ x, U x) with ⟨a,ha⟩ | hn
  · obtain ⟨s,hs,us⟩ := hu a ha
    let p (x : Cantor) : Cantor := fun i => if i < s.length then a i else x i
    have good (x) (hx : ∀ i, ¬ F i (p x)) : A x := by
      apply (inv x (p x) ⟨s.length,fun i hi => by simp [p,Nat.not_lt.mpr hi]⟩).mpr
      rcases lem (A (p x)) with h | h
      · exact h
      have u : U (p x) := us _ fun i hi => by simp [p,hi,hs i hi]
      obtain ⟨i,hi⟩ := cover _ (Or.inr ⟨u,h⟩)
      exact (hx i hi).elim
    refine ⟨fun i x => F i (p x),?_,fun x y hx hy => iff_of_true (good x hx) (good y hy)⟩
    intro i n x
    obtain ⟨m,y,hm,hy,avoid⟩ := thin (hf i) (max n s.length) (p x)
    refine ⟨m,fun j => if j < n then x j else y j,by omega,?_,?_⟩
    · intro j hj
      simp [hj]
    · intro z hz
      apply avoid (p z)
      intro j hj
      by_cases h : j < s.length
      · rw [hy j (by omega)]
        simp [p,h]
      · simp only [p,if_neg h,hz j hj]
        split
        · rw [hy j (by omega)]
          simp [p,h]
        · rfl
  · have bad (x) (hx : ∀ i, ¬ F i x) : ¬ A x := by
      intro h
      obtain ⟨i,hi⟩ := cover x (Or.inl ⟨h,fun u => hn ⟨x,u⟩⟩)
      exact hx i hi
    exact ⟨F,fun i => thin (hf i),fun x y hx hy => iff_of_false (bad x hx) (bad y hy)⟩

def flipBits (x : Cantor) : Cantor := fun i => !(x i)

theorem both {A} (h : Thin A) : Thin (fun x => A x ∨ A (flipBits x)) := by
  intro n x
  obtain ⟨m,y,hm,hy,ay⟩ := h n x
  obtain ⟨k,z,hk,hz,az⟩ := h m (flipBits y)
  have he : Agree m (flipBits z) y := by
    intro i hi
    simp [flipBits,hz i hi]
  refine ⟨k,flipBits z,by omega,fun i hi => (he i (by omega)).trans (hy i hi),?_⟩
  intro w hw
  apply not_or_intro
  · exact ay w fun i hi => (hw i (by omega)).trans (he i hi)
  · apply az (flipBits w)
    intro i hi
    simp [flipBits,hw i hi]

theorem countable (dc : DependentChoice0) {B : Type} (P : ℕ → B → Prop)
    (h : ∀ i, ∃ b, P i b) : ∃ f : ℕ → B, ∀ i, P i (f i) := by
  obtain ⟨b,hb⟩ := h 0
  let R (x y : ℕ × B) := y.1 = x.1 + 1 ∧ P y.1 y.2
  obtain ⟨f,h0,hs⟩ := dc _ R (fun x => by
    obtain ⟨a,ha⟩ := h (x.1 + 1)
    exact ⟨(x.1 + 1,a),rfl,ha⟩) (0,b)
  have idx (i) : (f i).1 = i := by
    induction i with
    | zero => rw [h0]
    | succ i ih => exact (hs i).1.trans (congrArg Nat.succ ih)
  refine ⟨fun i => (f i).2,?_⟩
  rintro (_ | i)
  · simpa [h0] using hb
  · have hi := (hs i).2
    rwa [idx] at hi

theorem avoidAll (dc : DependentChoice0) (F : ℕ → Cantor → Prop)
    (h : ∀ i, Thin (F i)) : ∃ x, ∀ i, ¬ F i x := by
  let R (a b : ℕ × ℕ × Cantor) := b.1 = a.1 + 1 ∧ a.2.1 < b.2.1 ∧
    Agree a.2.1 b.2.2 a.2.2 ∧ ∀ z, Agree b.2.1 z b.2.2 → ¬ F a.1 z
  obtain ⟨f,h0,hs⟩ := dc _ R (fun a => by
    obtain ⟨m,y,hm,hy,hu⟩ := h a.1 (a.2.1 + 1) a.2.2
    exact ⟨(a.1 + 1,m,y),rfl,hm,fun i hi => hy i (by omega),hu⟩)
    (0,0,fun _ => false)
  let l (i : ℕ) := (f i).2.1
  let v (i : ℕ) := (f i).2.2
  have inc : StrictMono l := strictMono_nat_of_lt_succ fun i => (hs i).2.1
  have idx (i) : (f i).1 = i := by
    induction i with
    | zero => rw [h0]
    | succ i ih => exact (hs i).1.trans (congrArg Nat.succ ih)
  have stable (n k : ℕ) (hn : n ≤ k) : Agree (l n) (v k) (v n) := by
    induction k, hn using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ k hk ih =>
      exact fun i hi => ((hs k).2.2.1 i (hi.trans_le (inc.monotone hk))).trans (ih i hi)
  let x : Cantor := fun i => v (i+1) i
  have lim (n) : Agree (l n) x (v n) := by
    intro i hi
    rcases le_total n (i+1) with he | he
    · exact stable _ _ he i hi
    · exact (stable _ _ he i (Nat.lt_succ_self i |>.trans_le (inc.id_le _))).symm
  refine ⟨x,fun i => ?_⟩
  have hi := (hs i).2.2.2 x (lim (i+1))
  rwa [idx] at hi

theorem noReverse (dc : DependentChoice0) (lem : LEM) (bp : AllBaireProperty) :
    ¬ ∃ f : Quot E0 → Cantor, Function.Injective f := by
  rintro ⟨f,hf⟩
  let A (i : ℕ) (x : Cantor) := f (Quot.mk E0 x) i = true
  obtain ⟨F,hF⟩ := countable dc (fun i (G : ℕ → Cantor → Prop) =>
    (∀ j, Thin (G j)) ∧ ∀ x y, (∀ j, ¬ G j x) → (∀ j, ¬ G j y) → (A i x ↔ A i y))
    (fun i => constantOutside lem (A i) (fun x y e => by
      unfold A
      rw [Quot.sound e]) (bp _))
  obtain ⟨x,hx⟩ := avoidAll dc _ (fun n => both ((hF n.unpair.1).1 n.unpair.2))
  have ok (i j : ℕ) : ¬ (F i j x ∨ F i j (flipBits x)) := by
    simpa using hx (Nat.pair i j)
  have e : Quot.mk E0 x = Quot.mk E0 (flipBits x) := by
    apply hf
    funext i
    have hi := (hF i).2 x (flipBits x) (fun j h => ok i j (.inl h))
      (fun j h => ok i j (.inr h))
    unfold A at hi
    exact Bool.eq_iff_iff.mpr hi
  let S : Setoid Cantor := ⟨E0,eqv.1,eqv.2.1,eqv.2.2⟩
  have he : E0 x (flipBits x) := @Quotient.exact _ S x (flipBits x) e
  obtain ⟨n,hn⟩ := he
  have bad := hn n le_rfl
  cases h : x n <;> simp [flipBits,h] at bad

end OMA.Aux_mo_437082

open OMA.S_mo_437082 OMA.Aux_mo_437082

theorem OMA.solution : type_of% @OMA.S_mo_437082.main := by
  refine ⟨?_,embed,?_,?_⟩
  · rintro lem uc X ⟨w⟩
    exact ordered lem uc X w
  · intro lem uc
    obtain ⟨i,hi⟩ := embed
    apply bern lem uc (f := fun A q => ∃ x, i x = q ∧ A x)
      (g := fun B x => B (Quot.mk E0 x))
    · intro A B e
      funext x
      have h := congrFun e (i x)
      simpa [hi.eq_iff] using h
    · intro A B e
      funext q
      induction q using Quot.inductionOn with
      | _ x => exact congrFun e x
  · intro dc lem bp
    have h := noReverse dc lem bp
    exact ⟨h,E0,eqv,embed,h⟩
