import OMAStatements.S_mo_424586

/-!
# Eleven successive traces and eleven simultaneous traces
Source: https://mathoverflow.net/questions/424586/about-connected-cobordism-and-surgery
Credit: @Cameron-Lyons

Use unlabelled and unparametrized boundary components. For a single
saddle write the height locally as xy. There are four half-axes. Just
below and just above, the arcs join in two different perfect matchings.
Label so these are xor by 1 and by 2. The third matching is xor by 3.
A level-preserving map preserves both smoothings. The four allowable
permutations are realized by the identity, central inversion, swapping
coordinates, and the composite. Outside the crosses the connecting
arcs thicken to regular strips. Matching the ends suffices, since
interval diffeomorphisms fixing the ends are isotopic to the identity.
Regular collars contribute no further data.

At distinct heights each saddle is a merge, split, or twisted band
according to the outside matching. A shared boundary of two blocks
carries one gluing sign, since circle diffeomorphisms of the same
degree are isotopic. The blocks admit reflection, with either leg
selectable on a pair of pants. A single sign can be removed. With two
shared circles both blocks are pairs of pants, so only simultaneous
sign reversal and interchange are possible. Equal signs give the
orientable trace, different signs the nonorientable one. This yields
the nine ordered pairs with one join and two further split-merge
traces. With extrema allowed there are seven more single joins.

At equal heights a loop at one saddle forces exactly two through
arcs. The unordered pair of xor differences at the two ends gives
six classes. Four through arcs give a bijection of arms. Its action
on the three smoothings classifies it up to translations. Exchanging
the saddles inverts this permutation, giving five classes.
-/

namespace OMA.S_mo_424586

open Function Set
open scoped Classical

noncomputable section

/-! ## Gluing signs on the intermediate circles -/

def single (a b : Arm) : ℕ :=
  if a = 3 then 11 + b.val else if b = 3 then 15 + a.val else 3*a.val+b.val

lemma single_inj : ∀ a b c d : Arm, single a b = single c d ↔ a = c ∧ b = d := by
  unfold single
  decide

lemma single_sep : ∀ a b : Arm, single a b ≠ 9 ∧ single a b ≠ 10 := by
  unfold single
  decide

lemma sign_test : ∀ (x y : Bool) (b c : Option Bool),
    (∃ t : Bool, let l := (x :: b.toList).map (fun i => xor t i)
                 y :: c.toList = l ∨ y :: c.toList = l.reverse) ↔
    (match b,c with
     | none, none => True
     | some p, some q => (if x = p then (9:ℕ) else 10) = (if y = q then 9 else 10)
     | _,_ => False) := by
  intro x y b c
  cases b <;> cases c <;> simp only <;> decide +revert

/-! ## Classification and counts for distinct critical values -/

lemma stack_class (d : Stack) (hd : admissible d) (e : Stack) (he : admissible e) :
    sameStack d e ↔ stackNo d = stackNo e := by
  obtain ⟨a,b,x,s⟩ := d
  obtain ⟨c,f,y,t⟩ := e
  simp only [sameStack, signs, sign_test]
  cases s <;> cases t
  · change (a = c ∧ b = f ∧ True) ↔ single a b = single c f
    simp [single_inj]
  · rename_i q
    change (a = c ∧ b = f ∧ False) ↔ single a b = (if y = q then 9 else 10)
    split <;> simp [(single_sep a b).1, (single_sep a b).2]
  · rename_i q
    change (a = c ∧ b = f ∧ False) ↔ (if x = q then 9 else 10) = single c f
    split <;> simp [Ne.symm (single_sep c f).1, Ne.symm (single_sep c f).2]
  · simp [admissible] at hd he
    obtain ⟨rfl,rfl⟩ := hd
    obtain ⟨rfl,rfl⟩ := he
    simp [stackNo]

lemma stack_range :
    stackNo '' {d | bands d} = Iio 11 ∧ stackNo '' {d | admissible d} = Iio 18 := by
  have upper : ∀ d : Stack, (bands d → stackNo d < 11) ∧ (admissible d → stackNo d < 18) := by
    unfold bands admissible
    simp only [Prod.forall, Option.forall]
    decide
  have s : ∀ n : Fin 11, ∃ d : Stack, bands d ∧ stackNo d = n.val := by
    unfold bands admissible
    simp only [Prod.exists, Option.exists]
    decide
  have a : ∀ n : Fin 18, ∃ d : Stack, admissible d ∧ stackNo d = n.val := by
    unfold admissible
    simp only [Prod.exists, Option.exists]
    decide
  constructor
  · exact Subset.antisymm (image_subset_iff.mpr fun d h => (upper d).1 h)
      (fun n hn => s ⟨n,hn⟩)
  · exact Subset.antisymm (image_subset_iff.mpr fun d h => (upper d).2 h)
      (fun n hn => a ⟨n,hn⟩)

/-! ## Encoding any connected pairing of the eight ends -/

lemma arm_left : ∀ a b c : Arm, ∃ d : Arm, d ≠ a ∧ d ≠ b ∧ d ≠ c := by decide

lemma arms_four : ∀ a b c d : Arm, a ≠ b → c ≠ a → c ≠ b →
    d ≠ a → d ≠ b → d ≠ c → ∀ x : Arm, x = a ∨ x = b ∨ x = c ∨ x = d := by decide

lemma encode (F : EndPt → EndPt) (hp : paired F) :
    ∃ d, legal d ∧ ∀ x y, F (false,x) = (true,y) ↔ wire d x y := by
  obtain ⟨hi,hf,x,t,hx⟩ := hp
  have inj := hi.injective
  by_cases hall : ∀ a, ∃ b, F (false,a) = (true,b)
  · choose p he using hall
    have hpin : Injective p := by
      intro a b e
      have eq : F (false,a) = F (false,b) := by rw [he, he, e]
      exact congrArg Prod.snd (inj eq)
    let P := Equiv.ofBijective p
      ((Fintype.bijective_iff_injective_and_card p).mpr ⟨hpin,rfl⟩)
    refine ⟨.inr P, trivial, ?_⟩
    intro a b
    rw [he]
    change (true,p a) = (true,b) ↔ p a = b
    simp
  push Not at hall
  obtain ⟨a,ha⟩ := hall
  obtain ⟨b,hb⟩ : ∃ b, F (false,a) = (false,b) := by
    cases e : F (false,a) with
    | mk i b =>
      cases i
      · exact ⟨b,rfl⟩
      · exact (ha b e).elim
  have hb' : F (false,b) = (false,a) := hb ▸ hi (false,a)
  have ab : a ≠ b := fun h => hf _ (by rwa [← h] at hb)
  have xa : x ≠ a := fun h => ha t (h ▸ hx)
  have xb : x ≠ b := by rintro rfl; rw [hb'] at hx; simp at hx
  obtain ⟨y,ya,yb,yx⟩ := arm_left a b x
  have all := arms_four a b x y ab xa xb ya yb yx
  obtain ⟨u,hy⟩ : ∃ u, F (false,y) = (true,u) := by
    cases e : F (false,y) with
    | mk i c =>
      cases i
      · exfalso
        rcases all c with rfl | rfl | rfl | rfl
        · exact yb (congrArg Prod.snd (inj (e.trans hb'.symm)))
        · exact ya (congrArg Prod.snd (inj (e.trans hb.symm)))
        · have eq := hi (false,y)
          rw [e,hx] at eq
          simp at eq
        · exact hf _ e
      · exact ⟨c,rfl⟩
  have ut : u ≠ t := by
    intro e
    rw [e] at hy
    exact yx (congrArg Prod.snd (inj (hy.trans hx.symm)))
  refine ⟨.inl (x,y,t,u), ⟨yx.symm,ut.symm⟩, ?_⟩
  intro i j
  rcases all i with rfl | rfl | rfl | rfl <;>
    simp [wire,hb,hb',hx,hy,Ne.symm xa,Ne.symm xb,Ne.symm ya,Ne.symm yb,
      yx,Ne.symm yx,eq_comm]

/-! ## Coordinate changes fixing the two smoothings -/

def shift (a i : Arm) : Arm := a ^^^ i

lemma shift_cancel : ∀ a i : Arm, shift a (shift a i) = i := by decide

lemma shift_sym (a : Arm) : localSym (shift a) := by
  have h : Involutive (shift a) := shift_cancel a
  exact ⟨h.bijective, by clear h; decide +revert⟩

lemma shift_diff : ∀ a x y : Arm, (shift a x ^^^ shift a y) = (x ^^^ y) := by decide

lemma sym_value {s : Arm → Arm} (hs : localSym s) (x : Arm) :
    s x = shift (s 0) x := by
  have h1 : s 1 = s 0 ^^^ 1 := (hs.2 0).1
  have h2 : s 2 = s 0 ^^^ 2 := (hs.2 0).2
  have h3 : s 3 = s 1 ^^^ 2 := (hs.2 1).2
  have h12 : ∀ a : Arm, a ^^^ 1 ^^^ 2 = a ^^^ 3 := by decide
  fin_cases x
  · exact (Fin.xor_zero _).symm
  · exact h1
  · exact h2
  · exact h3.trans ((congrArg (fun z => z ^^^ 2) h1).trans (h12 _))

lemma sym_diff {s : Arm → Arm} (hs : localSym s) (x y : Arm) :
    (s x ^^^ s y) = (x ^^^ y) := by rw [sym_value hs x,sym_value hs y,shift_diff]

lemma match_two {a b c d : Arm} (he : (a ^^^ b) = (c ^^^ d)) :
    ∃ s : Arm → Arm, localSym s ∧ s a = c ∧ s b = d := by
  have move : ∀ a b c d : Arm, (a ^^^ b) = (c ^^^ d) →
      shift (c ^^^ a) a = c ∧ shift (c ^^^ a) b = d := by decide
  exact ⟨_, shift_sym _, move a b c d he⟩

/-! ## Two through arcs -/

lemma paired_diff {s : Arm → Arm} (hs : localSym s) {a b c d : Arm} (ne : a ≠ b)
    (ha : s a = c ∨ s a = d) (hb : s b = c ∨ s b = d) :
    (a ^^^ b) = (c ^^^ d) := by
  have hne := hs.1.1.ne ne
  rw [← sym_diff hs a b]
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact (hne (ha.trans hb.symm)).elim
  · rw [ha,hb]
  · rw [ha,hb,Fin.xor_comm]
  · exact (hne (ha.trans hb.symm)).elim

lemma direct_two {a b c d e f g h : Arm} (hab : a ≠ b) (hcd : c ≠ d) :
    direct (.inl (a,b,c,d)) (.inl (e,f,g,h)) ↔
      (a ^^^ b) = (e ^^^ f) ∧ (c ^^^ d) = (g ^^^ h) := by
  constructor
  · rintro ⟨s,t,hs,ht,hw⟩
    have h1 := (hw a c).mp (Or.inl ⟨rfl,rfl⟩)
    have h2 := (hw b d).mp (Or.inr ⟨rfl,rfl⟩)
    simp only [wire] at h1 h2
    exact ⟨paired_diff hs hab (h1.imp And.left And.left) (h2.imp And.left And.left),
      paired_diff ht hcd (h1.imp And.right And.right) (h2.imp And.right And.right)⟩
  · rintro ⟨ab,cd⟩
    obtain ⟨s,hs,rfl,rfl⟩ := match_two ab
    obtain ⟨t,ht,rfl,rfl⟩ := match_two cd
    refine ⟨s,t,hs,ht,?_⟩
    intro x y
    simp only [wire,hs.1.1.eq_iff,ht.1.1.eq_iff]

lemma mask_ne : ∀ a b : Arm, a ≠ b → (a ^^^ b) ≠ 0 := by decide

lemma pair_inj : ∀ a b c d : Arm, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
    (pairNo a b = pairNo c d ↔ a = c ∧ b = d ∨ b = c ∧ a = d) := by decide

lemma two_orbits {a b c d e f g h : Arm} (hab : a ≠ b) (hcd : c ≠ d)
    (hef : e ≠ f) (hgh : g ≠ h) :
    sameLevel (.inl (a,b,c,d)) (.inl (e,f,g,h)) ↔
    levelNo (.inl (a,b,c,d)) = levelNo (.inl (e,f,g,h)) := by
  simp only [sameLevel,swapEnds,direct_two hab hcd,direct_two hcd hab,levelNo]
  exact (pair_inj _ _ _ _ (mask_ne _ _ hab) (mask_ne _ _ hcd)
    (mask_ne _ _ hef) (mask_ne _ _ hgh)).symm

/-! ## Four through arcs and their induced action on smoothings -/

lemma xor_characterization : ∀ a b c d : Arm,
    (a ^^^ b) = (c ^^^ d) ↔ (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨
      (a = d ∧ b = c) ∨ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) := by decide

def delta (p : Equiv.Perm Arm) (a : Arm) : Arm := p 0 ^^^ p a

lemma difference (p : Equiv.Perm Arm) (a b : Arm) :
    (p a ^^^ p b) = delta p (a ^^^ b) := by
  have eq : (a ^^^ b) = (0 ^^^ (a ^^^ b)) := by rw [Fin.xor_comm 0,Fin.xor_zero]
  unfold delta
  rw [xor_characterization] at eq ⊢
  simpa only [ne_eq,p.injective.eq_iff] using eq

lemma delta_undo (p : Equiv.Perm Arm) (i : Arm) : delta p.symm (delta p i) = i := by
  change delta p.symm (p 0 ^^^ p i) = i
  rw [← difference,p.symm_apply_apply,p.symm_apply_apply,Fin.xor_comm,Fin.xor_zero]

lemma direct_full (p q : Equiv.Perm Arm) :
    direct (.inr p) (.inr q) ↔ delta p = delta q := by
  constructor
  · rintro ⟨s,t,hs,ht,hw⟩
    have e (i : Arm) : q (s i) = t (p i) := (hw i (p i)).mp rfl
    funext i
    have h := difference q (s 0) (s i)
    rw [e, e, sym_diff ht, sym_diff hs, Fin.xor_comm 0, Fin.xor_zero] at h
    exact h
  · intro he
    let t := shift (p 0 ^^^ q 0)
    have heq (i : Arm) : t (p i) = q i := by
      have h : ∀ a b c d : Arm, (a ^^^ b) = (c ^^^ d) →
          shift (a ^^^ c) b = d := by decide
      exact h _ _ _ _ (congrFun he i)
    have hi : localSym id := ⟨bijective_id,fun _ => ⟨rfl,rfl⟩⟩
    refine ⟨id,t,hi,shift_sym _,?_⟩
    intro a b
    change p a = b ↔ q a = t b
    rw [← heq]
    exact (shift_sym _).1.1.eq_iff.symm

/-! ## Six permutations of the three pairings -/

def row (a b c x : Arm) : Arm :=
  if x = 0 then 0 else if x = 1 then a else if x = 2 then b else c

def table (i : Fin 6) : Arm → Arm :=
  match i.val with
  | 0 => row 1 2 3
  | 1 => row 1 3 2
  | 2 => row 3 2 1
  | 3 => row 2 1 3
  | 4 => row 2 3 1
  | _ => row 3 1 2

def rev (i : Fin 6) := if i = 4 then (5 : Fin 6) else if i = 5 then 4 else i

def index4 (i : Fin 6) := 6 + min i.val 4

lemma table_inv : ∀ i x, table (rev i) (table i x) = x ∧ table i (table (rev i) x) = x :=
  by decide

def four (i : Fin 6) : Equiv.Perm Arm :=
  ⟨table i,table (rev i),fun x => (table_inv i x).1,fun x => (table_inv i x).2⟩

lemma table_for (p : Equiv.Perm Arm) : ∃ i, delta p = table i := by
  have h0 : delta p 0 = 0 := Fin.xor_self _
  have hi : Injective (delta p) := (show LeftInverse (delta p.symm) (delta p) from
    delta_undo p).injective
  have hn (a : Arm) (h : a ≠ 0) : delta p a ≠ 0 := fun e => h (hi (e.trans h0.symm))
  have some_table : ∀ a b c : Arm, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      a ≠ b → a ≠ c → b ≠ c →
      ∃ i, a = table i 1 ∧ b = table i 2 ∧ c = table i 3 := by decide
  obtain ⟨i,h1,h2,h3⟩ := some_table _ _ _ (hn 1 (by decide)) (hn 2 (by decide))
    (hn 3 (by decide)) (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide))
  have hz : ∀ j, table j 0 = 0 := by decide
  refine ⟨i,?_⟩
  funext x
  fin_cases x
  · exact h0.trans (hz _).symm
  · exact h1
  · exact h2
  · exact h3

lemma rev_table {p : Equiv.Perm Arm} {i : Fin 6} (h : delta p = table i) :
    delta p.symm = table (rev i) := by
  funext x
  have hd : delta p (table (rev i) x) = x := by rw [h]; exact (table_inv i x).2
  exact (congrArg (delta p.symm) hd.symm).trans (delta_undo p _)

/-! ## Identification with the inverse when exchanging the critical points -/

lemma fixed_mask (p : Equiv.Perm Arm) (a : Arm) :
    p a = p 0 ^^^ a ↔ delta p a = a := by
  have h : ∀ x y z : Arm, y = x ^^^ z ↔ (x ^^^ y) = z := by decide
  exact h _ _ _

lemma four_no {p : Equiv.Perm Arm} {i : Fin 6} (h : delta p = table i) :
    levelNo (.inr p) = index4 i := by
  simp only [levelNo,fixed_mask,h]
  clear h p
  decide +revert

lemma table_unique (i j : Fin 6) : table i = table j ↔ i = j := by
  have h : ∀ i j : Fin 6, table i 1 = table j 1 → table i 2 = table j 2 → i = j := by
    decide
  exact ⟨fun e => h _ _ (congrFun e 1) (congrFun e 2), fun e => e ▸ rfl⟩

lemma four_orbits (p q : Equiv.Perm Arm) :
    sameLevel (.inr p) (.inr q) ↔ levelNo (.inr p) = levelNo (.inr q) := by
  obtain ⟨i,hi⟩ := table_for p
  obtain ⟨j,hj⟩ := table_for q
  rw [sameLevel,swapEnds,direct_full,direct_full,four_no hi,four_no hj,
    rev_table hi,hi,hj,table_unique,table_unique]
  clear hi hj p q
  decide +revert

lemma two_lt (a b c d : Arm) : levelNo (.inl (a,b,c,d)) < 6 := by decide +revert

lemma four_range (p : Equiv.Perm Arm) : 6 ≤ levelNo (.inr p) ∧ levelNo (.inr p) < 11 := by
  obtain ⟨i,hi⟩ := table_for p
  rw [four_no hi]
  clear hi p
  decide +revert

/-! ## Separation of the two cases and all eleven representatives -/

lemma two_four (a b c d : Arm) (p : Equiv.Perm Arm) :
    ¬ direct (.inl (a,b,c,d)) (.inr p) := by
  rintro ⟨s,t,_,ht,hw⟩
  obtain ⟨u,ha,hb,_⟩ := arm_left a b a
  obtain ⟨v,hv⟩ := ht.1.2 (p (s u))
  rcases (hw u v).mpr hv.symm with h|h
  · exact ha h.1
  · exact hb h.1

lemma four_two (p : Equiv.Perm Arm) (a b c d : Arm) :
    ¬ direct (.inr p) (.inl (a,b,c,d)) := by
  rintro ⟨s,t,hs,_,hw⟩
  obtain ⟨u,ha,hb,_⟩ := arm_left a b a
  obtain ⟨v,hv⟩ := hs.1.2 u
  rcases (hw v (p v)).mp rfl with h|h
  · exact ha (hv.symm.trans h.1)
  · exact hb (hv.symm.trans h.1)

lemma level_class (d : Level) (hd : legal d) (e : Level) (he : legal e) :
    sameLevel d e ↔ levelNo d = levelNo e := by
  rcases d with ⟨a,b,c,d⟩|p <;> rcases e with ⟨i,j,k,l⟩|q
  · exact two_orbits hd.1 hd.2 he.1 he.2
  · exact iff_of_false (not_or_intro (two_four _ _ _ _ _) (two_four _ _ _ _ _))
      ((two_lt _ _ _ _).trans_le (four_range q).1).ne
  · exact iff_of_false (not_or_intro (four_two _ _ _ _ _) (four_two _ _ _ _ _))
      ((two_lt _ _ _ _).trans_le (four_range p).1).ne'
  · exact four_orbits p q

lemma all_levels : levelNo '' {d | legal d} = Iio 11 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨a,b,c,d⟩|p,_,rfl⟩
    · exact (two_lt a b c d).trans (by decide : 6 < 11)
    · exact (four_range p).2
  · intro n hn
    change n < 11 at hn
    by_cases h : n < 6
    · have sur : ∀ m : Fin 6, ∃ a b : Arm, a ≠ 0 ∧ b ≠ 0 ∧
          levelNo (.inl (0,a,0,b)) = m.val := by decide
      obtain ⟨a,b,ha,hb,hc⟩ := sur ⟨n,h⟩
      exact ⟨.inl (0,a,0,b), ⟨ha.symm,hb.symm⟩,hc⟩
    · have sur : ∀ m : Fin 5, levelNo (.inr (four m.castSucc)) = m.val + 6 := by decide
      let m : Fin 5 := ⟨n-6,by omega⟩
      exact ⟨.inr (four m.castSucc), trivial, (sur m).trans (Nat.sub_add_cancel (not_lt.mp h))⟩

end

end OMA.S_mo_424586

open OMA.S_mo_424586

theorem OMA.solution : type_of% @OMA.S_mo_424586.main :=
  ⟨stack_class, stack_range.1, stack_range.2, encode, level_class, all_levels⟩
