import OMAStatements.S_mo_424586
import Mathlib
open OMA.S_mo_424586 Function Set

namespace OMA_Helpers

theorem stackTest (d : Stack) (hd : admissible d) (e : Stack) (he : admissible e) :
    sameStack d e ↔ stackNo d = stackNo e := by
  obtain ⟨a,b,x,u⟩ := d
  obtain ⟨c,d,y,v⟩ := e
  have signTest : ∀ (x y : Bool) (u v : Option Bool),
      (∃ t : Bool, let l := (x :: u.toList).map (fun z => xor t z)
                   y :: v.toList = l ∨ y :: v.toList = l.reverse) ↔
      (u = none ∧ v = none ∨ u ≠ none ∧ v ≠ none ∧ (u = some x ↔ v = some y)) := by
    decide
  unfold sameStack signs
  rw [signTest]
  simp only [admissible, stackNo] at *
  cases u <;> cases v <;> simp_all <;> split_ifs <;> grind

theorem pairedTest (F : EndPt → EndPt) (hf : paired F) :
    ∃ d, legal d ∧ ∀ x y, F (false,x) = (true,y) ↔ wire d x y := by
  obtain ⟨inv,free,a,b,hab⟩ := hf
  let p := fun x => (F (false,x)).2
  by_cases h : ∀ x, F (false,x) = (true,p x)
  · have inj : Injective p := by
      intro x y he
      have := inv.injective ((h x).trans (by rw [he, h y]))
      exact congrArg Prod.snd this
    refine ⟨.inr (Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj)), trivial, ?_⟩
    intro x y
    rw [h]
    simp [wire]
  push Not at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hij⟩ : ∃ j, F (false,i) = (false,j) := by
    unfold p at hi
    cases e : F (false,i) with
    | mk u v => cases u <;> simp_all
  have hji := inv (false,i)
  rw [hij] at hji
  have ne : i ≠ j := by grind
  have rest : ∀ i j a : Arm, i ≠ j → a ≠ i → a ≠ j →
      ∃ k : Arm, k ≠ i ∧ k ≠ j ∧ k ≠ a ∧ ∀ x : Arm, x = i ∨ x = j ∨ x = a ∨ x = k := by
    decide
  obtain ⟨k,ki,kj,ka,all⟩ := rest i j a ne (by grind) (by grind)
  have hk : F (false,k) = (true,p k) := by
    unfold p
    generalize hkv : F (false,k) = z
    obtain ⟨u,v⟩ := z
    cases u
    · have h' := inv (false,k)
      specialize all v
      grind
    · rfl
  have hinj := inv.injective
  refine ⟨.inl (a,k,b,p k), ⟨Ne.symm ka, ?_⟩, ?_⟩
  · intro e
    rw [e] at hab
    exact ka (congrArg Prod.snd (hinj (hk.trans hab.symm)))
  · intro x y
    simp only [wire]
    specialize all x
    grind

theorem cancel : ∀ a b : Arm, a ^^^ (a ^^^ b) = b := by decide

theorem comm : ∀ a b : Arm, a ^^^ b = b ^^^ a := by decide

theorem shift : ∀ a b c : Arm, (a ^^^ b) ^^^ (a ^^^ c) = b ^^^ c := by decide

theorem transSym (a : Arm) : localSym (fun x => a ^^^ x) :=
  ⟨(show Involutive (fun x => a ^^^ x) from cancel a).bijective,
   (by revert a; decide)⟩

theorem diff {s : Arm → Arm} (h : localSym s) (x y : Arm) :
    s x ^^^ s y = x ^^^ y := by
  have hs : ∀ z, s z = s 0 ^^^ z := by
    intro z
    have h1 := (h.2 0).1
    have h2 := (h.2 0).2
    have h3 := (h.2 1).2
    change s 1 = _ at h1
    change s 2 = _ at h2
    change s 3 = _ at h3
    rw [h1] at h3
    fin_cases z
    · exact (show ∀ a : Arm, a = a ^^^ 0 by decide) _
    · exact h1
    · exact h2
    · exact h3.trans ((show ∀ a : Arm, (a ^^^ 1) ^^^ 2 = a ^^^ 3 by decide) _)
  rw [hs x, hs y, shift]

theorem two (a b c d i j k l : Arm) (ab : a ≠ b) :
    direct (.inl (a,b,c,d)) (.inl (i,j,k,l)) ↔
    a ^^^ b = i ^^^ j ∧ c ^^^ d = k ^^^ l := by
  constructor
  · rintro ⟨s,t,hs,ht,h⟩
    have u := (h a c).mp (by simp [wire])
    have v := (h b d).mp (by simp [wire])
    have ne := hs.1.1.ne ab
    rw [← diff hs a b, ← diff ht c d]
    simp only [wire] at u v
    rcases u with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases v with ⟨e,f⟩ | ⟨e,f⟩ <;> grind [comm]
  · rintro ⟨h,g⟩
    have move : ∀ a b i j : Arm, a ^^^ b = i ^^^ j →
        ∀ x, ((i ^^^ a) ^^^ x = i ↔ x = a) ∧ ((i ^^^ a) ^^^ x = j ↔ x = b) := by
      decide
    refine ⟨_,_,transSym (i ^^^ a),transSym (k ^^^ c),?_⟩
    intro x y
    simp only [wire, (move a b i j h x).1, (move a b i j h x).2,
      (move c d k l g y).1, (move c d k l g y).2]

abbrev P := Equiv.Perm Arm

def N (p : P) (x : Arm) := p 0 ^^^ p x

theorem affine (p : P) (x y : Arm) : p x ^^^ p y = N p (x ^^^ y) := by
  unfold N
  have z : ∀ a : Arm, a ^^^ 0 = a ∧ 0 ^^^ a = a ∧ a ^^^ a = 0 := by decide
  by_cases hx : x = 0
  · rw [hx, (z y).2.1]
  by_cases hy : y = 0
  · rw [hy, (z x).1, comm]
  by_cases he : x = y
  · rw [he, (z y).2.2, (z (p y)).2.2, (z (p 0)).2.2]
  have aux : ∀ a b c d : Arm, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      a ^^^ b = c ^^^ d := by decide
  have h : ∀ a b : Arm, a ≠ 0 → b ≠ 0 → a ≠ b →
      a ≠ a ^^^ b ∧ b ≠ a ^^^ b ∧ 0 ≠ a ^^^ b := by decide
  specialize h x y hx hy he
  apply aux <;> simp <;> grind

theorem four (p q : P) : direct (.inr p) (.inr q) ↔ N p = N q := by
  constructor
  · rintro ⟨s,t,hs,ht,h⟩
    have e (x) : q (s x) = t (p x) := (h x (p x)).mp rfl
    funext x
    unfold N
    rw [← diff ht, ← e, ← e, affine, diff hs]
    rw [(show ∀ x : Arm, 0 ^^^ x = x by decide) x]
    rfl
  · intro h
    refine ⟨id, _, ?_, transSym (q 0 ^^^ p 0), ?_⟩
    · exact ⟨bijective_id, fun _ => ⟨rfl,rfl⟩⟩
    intro x y
    have e := congrFun h x
    unfold N at e
    have aux : ∀ a b c d y : Arm, a ^^^ b = c ^^^ d →
        (b = y ↔ d = (c ^^^ a) ^^^ y) := by decide
    exact aux _ _ _ _ _ e

def code (a b c : Arm) : ℕ :=
  if a = 1 then (if b = 2 then 6 else 7)
  else if b = 2 then 8 else if c = 3 then 9 else 10

theorem num (p : P) : levelNo (.inr p) = code (N p 1) (N p 2) (N p 3) := by
  have aux : ∀ a b c : Arm, (a ^^^ b = c) ↔ b = a ^^^ c := by decide
  simp only [levelNo, code, N, aux (p 0) (p 1) 1, aux (p 0) (p 2) 2, aux (p 0) (p 3) 3]

def good (a b c : Arm) := a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

theorem nz (p : P) : N p 0 = 0 := (show ∀ a : Arm, a ^^^ a = 0 by decide) _

theorem valid (p : P) : good (N p 1) (N p 2) (N p 3) := by
  have hi : Injective (N p) := (transSym (p 0)).1.1.comp p.injective
  unfold good
  rw [← nz p]
  exact ⟨hi.ne (by decide), hi.ne (by decide), hi.ne (by decide),
    hi.ne (by decide), hi.ne (by decide), hi.ne (by decide)⟩

def invAt (a b x : Arm) : Arm := if a = x then 1 else if b = x then 2 else 3

theorem invN (p : P) (x : Arm) (hx : x ≠ 0) :
    N p.symm x = invAt (N p 1) (N p 2) x := by
  have h (y) : N p.symm (N p y) = y := by
    change N p.symm (p 0 ^^^ p y) = y
    rw [← affine, p.symm_apply_apply, p.symm_apply_apply]
    exact (show ∀ a : Arm, 0 ^^^ a = a by decide) _
  have aux : ∀ a b c x : Arm, good a b c → x ≠ 0 → x = a ∨ x = b ∨ x = c := by
    unfold good
    decide
  have v := valid p
  have w := aux _ _ _ x v hx
  unfold good at v
  unfold invAt
  grind

theorem eqN (p q : P) : N p = N q ↔
    N p 1 = N q 1 ∧ N p 2 = N q 2 ∧ N p 3 = N q 3 := by
  constructor
  · intro h; rw [h]; simp
  · rintro ⟨a,b,c⟩
    funext x
    fin_cases x
    · exact (nz p).trans (nz q).symm
    · exact a
    · exact b
    · exact c

theorem permTest (p q : P) : sameLevel (.inr p) (.inr q) ↔
    levelNo (.inr p) = levelNo (.inr q) := by
  have test : ∀ a b c : Arm, good a b c → ∀ d e f : Arm, good d e f →
      ((a = d ∧ b = e ∧ c = f) ∨
       (invAt a b 1 = d ∧ invAt a b 2 = e ∧ invAt a b 3 = f) ↔
       code a b c = code d e f) := by
    unfold good
    decide
  simp only [sameLevel, swapEnds, four, eqN, num, invN p 1 (by decide),
    invN p 2 (by decide), invN p 3 (by decide)]
  exact test _ _ _ (valid p) _ _ _ (valid q)

theorem bounds (a b c d : Arm) : pairNo (a ^^^ b) (c ^^^ d) < 6 := by
  revert a b c d
  decide

theorem pb (p : P) : 6 ≤ levelNo (.inr p) ∧ levelNo (.inr p) < 11 := by
  rw [num]
  unfold code
  split_ifs <;> decide

theorem mixed (a b c d : Arm) (p : P) :
    ¬ direct (.inl (a,b,c,d)) (.inr p) ∧ ¬ direct (.inr p) (.inl (a,b,c,d)) := by
  have aux : ∀ a b : Arm, ∃ x : Arm, x ≠ a ∧ x ≠ b := by decide
  obtain ⟨x,ha,hb⟩ := aux a b
  constructor
  · rintro ⟨s,t,hs,ht,h⟩
    obtain ⟨y,e⟩ := ht.1.2 (p (s x))
    have := (h x y).mpr e.symm
    simp [wire,ha,hb] at this
  · rintro ⟨s,t,hs,ht,h⟩
    obtain ⟨z,e⟩ := hs.1.2 x
    have := (h z (p z)).mp rfl
    simp [wire,e,ha,hb] at this

theorem levels (u : Level) (hu : legal u) (v : Level) (hv : legal v) :
    sameLevel u v ↔ levelNo u = levelNo v := by
  rcases u with ⟨a,b,c,d⟩ | p <;> rcases v with ⟨i,j,k,l⟩ | q
  · have aux : ∀ a b c d : Arm, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
        ((a = c ∧ b = d) ∨ (b = c ∧ a = d) ↔ pairNo a b = pairNo c d) := by decide
    have ne : ∀ x y : Arm, x ≠ y → x ^^^ y ≠ 0 := by decide
    simp only [legal] at hu hv
    simp only [sameLevel, swapEnds, two a b c d i j k l hu.1,
      two c d a b i j k l hu.2, levelNo]
    exact aux _ _ _ _ (ne _ _ hu.1) (ne _ _ hu.2) (ne _ _ hv.1) (ne _ _ hv.2)
  · have h := (bounds a b c d).trans_le (pb q).1
    exact iff_of_false (not_or.mpr ⟨(mixed a b c d q).1,(mixed c d a b q).1⟩) h.ne
  · have h := (bounds i j k l).trans_le (pb p).1
    exact iff_of_false (not_or.mpr ⟨(mixed i j k l p).2,(mixed i j k l p.symm).2⟩) h.ne'
  · exact permTest p q

theorem sb (d : Stack) : stackNo d < 18 ∧ (bands d → stackNo d < 11) := by
  obtain ⟨a,b,x,u⟩ := d
  cases u <;> simp only [bands, stackNo] <;> split_ifs <;> grind

theorem sw (n : ℕ) (h : n < 18) :
    ∃ d, admissible d ∧ (n < 11 → bands d) ∧ stackNo d = n := by
  have aux : ∀ i : Fin 18, ∃ d : Stack,
      admissible d ∧ (i.val < 11 → bands d) ∧ stackNo d = i.val := by
    unfold bands admissible
    decide
  exact aux ⟨n,h⟩

theorem li : levelNo '' {d | legal d} = Iio 11 := by
  ext n
  constructor
  · rintro ⟨u,_,rfl⟩
    rcases u with ⟨a,b,c,d⟩ | p
    · exact (bounds a b c d).trans (by decide : 6 < 11)
    · exact (pb p).2
  · intro hn
    change n < 11 at hn
    interval_cases n
    · exact ⟨.inl (0,1,0,1), by change 0 ≠ (1 : Arm) ∧ 0 ≠ (1 : Arm); decide, rfl⟩
    · exact ⟨.inl (0,1,0,2), by change 0 ≠ (1 : Arm) ∧ 0 ≠ (2 : Arm); decide, rfl⟩
    · exact ⟨.inl (0,1,0,3), by change 0 ≠ (1 : Arm) ∧ 0 ≠ (3 : Arm); decide, rfl⟩
    · exact ⟨.inl (0,2,0,2), by change 0 ≠ (2 : Arm) ∧ 0 ≠ (2 : Arm); decide, rfl⟩
    · exact ⟨.inl (0,2,0,3), by change 0 ≠ (2 : Arm) ∧ 0 ≠ (3 : Arm); decide, rfl⟩
    · exact ⟨.inl (0,3,0,3), by change 0 ≠ (3 : Arm) ∧ 0 ≠ (3 : Arm); decide, rfl⟩
    · exact ⟨.inr (Equiv.refl Arm), trivial, rfl⟩
    · exact ⟨.inr (Equiv.swap 2 3), trivial, rfl⟩
    · exact ⟨.inr (Equiv.swap 1 3), trivial, rfl⟩
    · exact ⟨.inr (Equiv.swap 1 2), trivial, rfl⟩
    · exact ⟨.inr ((Equiv.swap 1 2).trans (Equiv.swap 2 3)), trivial, rfl⟩

end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_424586.main := by
  refine ⟨stackTest, ?_, ?_, pairedTest, levels, li⟩
  · ext n
    constructor
    · rintro ⟨d,h,rfl⟩
      exact (sb d).2 h
    · intro h
      obtain ⟨d,_,b,e⟩ := sw n (lt_trans h (by decide : 11 < 18))
      exact ⟨d,b h,e⟩
  · ext n
    constructor
    · rintro ⟨d,_,rfl⟩
      exact (sb d).1
    · intro h
      obtain ⟨d,a,_,e⟩ := sw n h
      exact ⟨d,a,e⟩
