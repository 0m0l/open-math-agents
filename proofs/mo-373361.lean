import OMAStatements.S_mo_373361

/-! ## An explicit word that attains the whole target grade -/

namespace Strings373
open OMA.S_mo_373361 Finset
open scoped Classical
noncomputable section

variable {I B : Type} [Fintype I] [DecidableEq I] {L : I → Grade I → ℕ} {K : Crystal L B}

omit [Fintype I] [DecidableEq I] in
lemma longer (h : Strings K) (w u : List I) :
    demazure K u ⊆ demazure K (w++u) := by
  induction w with
  | nil => simp
  | cons j w ih =>
    intro x hx
    exact (h _ j _ (ih hx)).1

omit [Fintype I] [DecidableEq I] in
lemma pass (h : Strings K) {w : List I} {j : I} (hj : j ∈ w) (u : List I) {x : B}
    (hs : K.stem j x ∈ demazure K u) : x ∈ demazure K (w++u) := by
  obtain ⟨v,t,rfl⟩ := List.append_of_mem hj
  rw [List.append_assoc,List.cons_append]
  exact longer h _ _ (show x ∈ demazure K (j::(t++u)) from longer h _ _ hs)

omit [Fintype I] in
lemma stem_le (K : Crystal L B) (i : I) (x : B) : K.gr (K.stem i x) ≤ K.gr x := by
  intro j
  by_cases eq : j = i
  · subst j; exact K.lower _ _
  · exact (K.same _ _ _ eq).le

omit [Fintype I] [DecidableEq I] in
lemma smaller (K : Crystal L B) (i : I) (x : B) (h : K.stem i x ≠ x) :
    K.gr (K.stem i x) i < K.gr x i := by
  exact lt_of_le_of_ne (K.lower _ _) fun e => h (K.unique i _ _ (K.fixed i x) e)

lemma peel (K : Crystal L B) (i : I) (x : B) (ne : K.stem i x ≠ K.top) :
    ∃ j, j ≠ i ∧ 0 < K.gr x j ∧
      off i (K.gr (K.stem j (K.stem i x))) < off i (K.gr x) := by
  obtain ⟨j,drop⟩ := K.up _ ne
  have ji : j ≠ i := by rintro rfl; exact drop (K.fixed _ _)
  have less := (smaller K _ _ drop).trans_eq (K.same i x j ji)
  refine ⟨j,ji,Nat.zero_lt_of_lt less,?_⟩
  apply Finset.sum_lt_sum
  · exact fun m _ => ((stem_le K j _).trans (stem_le K i x)) m
  · exact ⟨j,mem_erase.mpr ⟨ji,mem_univ _⟩,less⟩

lemma exhaust (h : Strings K) (i : I) (w : List I) (d : ℕ) (x : B)
    (cov : covered i w (K.gr x)) (size : off i (K.gr x) ≤ d) :
    x ∈ demazure K (schedule i w d) := by
  induction d generalizing x with
  | zero =>
    change K.stem i x = K.top
    by_contra ne
    obtain ⟨j,-,-,sm⟩ := peel K i x ne
    omega
  | succ d ih =>
    change K.stem i x ∈ demazure K (w ++ schedule i w d)
    by_cases ne : K.stem i x = K.top
    · rw [ne]
      simpa using longer h (w ++ schedule i w d) [] (show K.top ∈ demazure K [] from rfl)
    obtain ⟨j,ji,pos,sm⟩ := peel K i x ne
    apply pass h (cov j ji pos)
    apply ih _ _ (by omega)
    exact fun t ti ht => cov t ti (ht.trans_le (((stem_le K j _).trans (stem_le K i x)) t))

omit [Fintype I] [DecidableEq I] in
lemma length (i : I) (w : List I) (d : ℕ) :
    (schedule i w d).length = (w.length+1) * d + 1 := by
  induction d with
  | zero => simp [schedule]
  | succ d ih => rw [schedule,List.length_cons,List.length_append,ih,Nat.mul_succ]; omega

lemma attain (h : Strings K) {i : I} {w : List I} {b : Grade I} (cov : covered i w b)
    (x : B) (hx : K.gr x = b) : x ∈ demazure K (schedule i w (off i b)) := by
  subst b
  exact exhaust h _ _ _ x cov le_rfl

lemma full_eq (h : Strings K) {i : I} {w : List I} {b : Grade I} (cov : covered i w b) :
    full K b = multiplicity K (schedule i w (off i b)) b := by
  apply Nat.card_eq_of_bijective
    (fun x => ⟨x.val,attain h cov _ x.property,x.property⟩)
  exact ⟨fun _ _ e => Subtype.ext (Subtype.mk.inj e),
    fun y => ⟨⟨y.val,y.property.2⟩,rfl⟩⟩

end
end Strings373

/-! ## Finite bands on a root line -/

namespace Strings373
open OMA.S_mo_373361 Finset
open scoped Classical
noncomputable section

variable {I B : Type} {L : I → Grade I → ℕ} {K : Crystal L B}

abbrev Slice (K : Crystal L B) (w : List I) (b : Grade I) :=
  {x // x ∈ demazure K w ∧ K.gr x = b}

def Side (K : Crystal L B) (i : I) (b : Grade I) (x : B) :=
  ∀ j, j ≠ i → K.gr x j = b j

abbrev Band (K : Crystal L B) (i : I) (w : List I) (b : Grade I) (P : ℕ → Prop) :=
  {x // x ∈ demazure K w ∧ Side K i b x ∧ P (K.gr x i)}

def width (L : I → Grade I → ℕ) (i : I) (b : Grade I) := min (b i) (L i b - b i)

abbrev Low (K : Crystal L B) (i : I) (w : List I) (b : Grade I) :=
  Band K i w b (fun t => t ≤ width L i b)

abbrev High (K : Crystal L B) (i : I) (w : List I) (b : Grade I) :=
  Band K i w b (fun t => t ≤ L i b ∧ L i b - t < width L i b)

variable {i : I} {w : List I} {b : Grade I}

instance instSliceFinite (K : Crystal L B) (w : List I) (b : Grade I) : Finite (Slice K w b) := by
  let := K.finite b
  exact Finite.of_injective (fun x : Slice K w b => (⟨x.val,x.property.2⟩ : {x // K.gr x = b}))
    (fun _ _ e => Subtype.ext (Subtype.mk.inj e))

lemma Side.transfer {x y : B} (h : Side K i b x) (s : K.stem i y = K.stem i x) :
    Side K i b y := by
  intro j ne
  rw [← K.same i y j ne,s,K.same i x j ne,h _ ne]

lemma Side.cap {x : B} (h : Side K i b x) : L i (K.gr x) = L i b :=
  K.constant i _ _ h

lemma Side.whole {x : B} (h : Side K i b x) (e : K.gr x i = b i) : K.gr x = b := by
  funext j
  by_cases ne : j = i
  · subst j; exact e
  · exact h j ne

section
variable [DecidableEq I]

lemma band_sum (K : Crystal L B) (i : I) (w : List I) (b : Grade I) (m : ℕ)
    (P : ℕ → Prop) (f : ℕ → ℕ)
    (inj : ∀ t < m, ∀ u < m, f t = f u → t = u)
    (onto : ∀ x, P x ↔ ∃ t < m, f t = x) :
    Finite (Band K i w b P) ∧
    Nat.card (Band K i w b P) =
      ∑ t ∈ range m, multiplicity K w (Function.update b i (f t)) := by
  let X := fun t : Fin m => Slice K w (Function.update b i (f t.val))
  let phi : (Σ t, X t) → Band K i w b P := fun ⟨t,x⟩ =>
    ⟨x.val,x.property.1,by
      intro j ne
      rw [x.property.2,Function.update_of_ne ne],by
      rw [x.property.2,Function.update_self]
      exact (onto _).mpr ⟨t,t.isLt,rfl⟩⟩
  have bij : Function.Bijective phi := by
    constructor
    · rintro ⟨t,x⟩ ⟨u,y⟩ e
      have same : x.val = y.val := Subtype.mk.inj e
      have pos := congrFun (x.property.2.symm.trans ((congrArg K.gr same).trans y.property.2)) i
      rw [Function.update_self,Function.update_self] at pos
      obtain rfl : t = u := Fin.ext (inj _ t.isLt _ u.isLt pos)
      exact congrArg (Sigma.mk t) (Subtype.ext same)
    · rintro ⟨x,hx,side,p⟩
      obtain ⟨t,ht,e⟩ := (onto _).mp p
      refine ⟨⟨⟨t,ht⟩,⟨x,hx,?_⟩⟩,rfl⟩
      funext j
      by_cases ne : j = i
      · subst j; rw [Function.update_self]; exact e.symm
      · rw [Function.update_of_ne ne,side _ ne]
  have : ∀ t, Finite (X t) := fun _ => instSliceFinite _ _ _
  refine ⟨Finite.of_surjective phi bij.2,?_⟩
  rw [← Nat.card_eq_of_bijective phi bij,Nat.card_sigma,Finset.sum_range]
  rfl

lemma low_sum (K : Crystal L B) (i : I) (w : List I) (b : Grade I) :
    Nat.card (Low K i w b) =
      ∑ t ∈ range (width L i b + 1), multiplicity K w (Function.update b i t) := by
  have onto (x : ℕ) : x ≤ width L i b ↔ ∃ t < width L i b + 1, t = x := by simp
  exact (band_sum K i w b _ _ id (by simp) onto).2

lemma high_sum (K : Crystal L B) (i : I) (w : List I) (b : Grade I) :
    Finite (High K i w b) ∧
    Nat.card (High K i w b) =
      ∑ t ∈ range (width L i b), multiplicity K w (Function.update b i (L i b - t)) := by
  have cut : width L i b ≤ L i b := by unfold width; omega
  exact band_sum K i w b _ _ (fun t => L i b - t) (by intros; omega)
    (by intro x; constructor
        · intro hx; exact ⟨L i b - x,hx.2,by omega⟩
        · rintro ⟨t,ht,rfl⟩; omega)

end

end
end Strings373

/-! ## String pairing at the two ends of the band -/

namespace Strings373
open OMA.S_mo_373361 Finset
open scoped Classical
noncomputable section

variable {I B : Type} {L : I → Grade I → ℕ} {K : Crystal L B}

variable {i : I} {w : List I} {b : Grade I}

def pair (x : Low K i w b) : Slice K (i::w) b ⊕ High K i w b → Prop
  | .inl y => K.stem i y.val = x.val
  | .inr z => K.stem i z.val = K.stem i x.val ∧
               K.gr x.val i + K.gr z.val i = L i b + 1

lemma on_left (h : Strings K) (ht : b i ≤ L i b) (x : Low K i w b) :
    ∃! y, pair x y := by
  obtain ⟨hx,sx,low⟩ := x.property
  change K.gr x.val i ≤ width L i b at low
  unfold width at low
  by_cases e : K.stem i x.val = x.val
  · obtain ⟨y,stem,pos⟩ := K.complete i x.val (b i) (by rw [e]; omega)
      (by rw [e,sx.cap]; omega)
    have gy := (sx.transfer stem).whole pos
    refine ⟨.inl ⟨y,?_,gy⟩,stem.trans e,?_⟩
    · change K.stem i y ∈ demazure K w
      rwa [stem,e]
    · rintro (p|p) hp
      · change K.stem i p.val = x.val at hp
        exact congrArg Sum.inl (Subtype.ext (K.unique i _ _ (hp.trans (stem.trans e).symm)
          ((congrFun p.property.2 i).trans pos.symm)))
      · obtain ⟨s,v⟩ := hp
        have q := K.upper i p.val
        rw [s,e,p.property.2.1.cap] at q
        omega
  · have smaller : K.gr (K.stem i x.val) i < K.gr x.val i :=
      lt_of_le_of_ne (K.lower i x.val) (fun t => e (K.unique i _ _ (K.fixed i x.val) t))
    let j := L i b + 1 - K.gr x.val i
    obtain ⟨z,stem,pos⟩ := K.complete i x.val j (by unfold j; omega)
      (by rw [sx.cap]; unfold j; omega)
    have active := (h _ i _ hx).2 e z stem
    have sz := sx.transfer stem
    refine ⟨.inr ⟨z,active,sz,?_,?_⟩,⟨stem,?_⟩,?_⟩
    · unfold j at pos; omega
    · unfold width; unfold j at pos; omega
    · simp only; unfold j at pos; omega
    · rintro (p|p) hp
      · change K.stem i p.val = x.val at hp
        exact False.elim (e (by rw [← hp,K.fixed]))
      · obtain ⟨s,v⟩ := hp
        apply congrArg Sum.inr
        apply Subtype.ext
        exact K.unique i p.val z (s.trans stem.symm) (by unfold j at pos; omega)

lemma on_right (h : Strings K) (y : Slice K (i::w) b ⊕ High K i w b) :
    ∃! x, pair x y := by
  rcases y with y|z
  · obtain ⟨hy,gy⟩ := y.property
    have sy : Side K i b y.val := fun j _ => congrFun gy j
    have lo := K.lower i y.val
    have hi := K.upper i y.val
    rw [gy] at lo hi
    refine ⟨⟨K.stem i y.val,hy,sy.transfer (K.fixed i y.val),?_⟩,rfl,?_⟩
    · change K.gr _ i ≤ width L i b
      unfold width; omega
    · exact fun x hx => Subtype.ext (Eq.symm hx)
  · obtain ⟨hz,sz,lo,hi⟩ := z.property
    unfold width at hi
    have upper := K.upper i z.val
    rw [sz.cap] at upper
    have ne : K.stem i z.val ≠ z.val := by
      intro e; rw [e] at upper; omega
    let j := L i b + 1 - K.gr z.val i
    obtain ⟨x,stem,pos⟩ := K.complete i z.val j (by unfold j; omega)
      (by rw [sz.cap]; unfold j; omega)
    have active := (h _ i _ hz).2 ne x stem
    refine ⟨⟨x,active,sz.transfer stem,?_⟩,⟨stem.symm,?_⟩,?_⟩
    · change K.gr _ i ≤ width L i b
      unfold width; unfold j at pos; omega
    · simp only; unfold j at pos; omega
    · rintro y ⟨s,v⟩
      exact Subtype.ext (K.unique i y.val x (s.symm.trans stem.symm) (by unfold j at pos; omega))

lemma count_matches {X Y : Type} (r : X → Y → Prop)
    (f : ∀ x, ∃! y, r x y) (g : ∀ y, ∃! x, r x y) : Nat.card X = Nat.card Y := by
  choose phi hp using fun x => (f x).exists
  apply Nat.card_eq_of_bijective phi
  constructor
  · intro x z eq
    exact (g _).unique (hp x) (eq.symm ▸ hp z)
  · intro y
    obtain ⟨x,hx⟩ := (g y).exists
    exact ⟨x,(f x).unique (hp x) hx⟩

lemma recurrence [DecidableEq I] (h : Strings K) (i : I) (w : List I) (b : Grade I) (ht : b i ≤ L i b) :
    multiplicity K (i::w) b =
      (∑ t ∈ range (width L i b + 1), multiplicity K w (Function.update b i t)) -
      ∑ t ∈ range (width L i b), multiplicity K w (Function.update b i (L i b-t)) := by
  obtain ⟨fin,eq⟩ := high_sum K i w b
  have total : Nat.card (Low K i w b) =
      Nat.card (Slice K (i::w) b ⊕ High K i w b) := count_matches pair (on_left h ht) (on_right h)
  rw [Nat.card_sum] at total
  rw [← low_sum,← eq,total,Nat.add_sub_cancel]
  rfl

end
end Strings373

/-! ## Pruning, evaluation and the twisted affine example -/

namespace Strings373
open OMA.S_mo_373361 Finset
open scoped Classical
noncomputable section

variable {I B : Type} {L : I → Grade I → ℕ} {K : Crystal L B}

variable [DecidableEq I]

lemma box (K : Crystal L B) (w : List I) (x : B) (hx : x ∈ demazure K w) :
    K.gr x ≤ bound L w := by
  induction w generalizing x with
  | nil =>
    change x = K.top at hx
    rw [hx,K.origin,bound]
  | cons i w ih =>
    have old := ih (K.stem i x) hx
    intro j
    rw [bound]
    by_cases e : j = i
    · subst j
      rw [Function.update_self]
      have lo := K.upper i x
      rw [← K.constant i _ _ (K.same i x)] at lo
      exact le_trans (by omega : K.gr x i ≤ L i (K.gr (K.stem i x))) (K.monotone i old)
    · rw [Function.update_of_ne e,← K.same i x j e]
      exact old j

lemma eval [Fintype I] (h : Strings K) (w : List I) (b : Grade I) :
    multiplicity K w b = count L w b := by
  induction w generalizing b with
  | nil =>
    rw [count]
    split
    next zero =>
      have top : K.gr K.top = b := K.origin.trans (funext fun i => (zero i).symm)
      let _ : Unique (Slice K [] b) :=
        ⟨⟨⟨K.top,rfl,top⟩⟩,fun x => Subtype.ext x.property.1⟩
      exact Nat.card_unique (α := Slice K [] b)
    next nz =>
      have none : IsEmpty (Slice K [] b) := by
        constructor
        rintro ⟨x,hx,g⟩
        change x = K.top at hx
        exact nz fun i => by rw [← g,hx,K.origin]; rfl
      exact Nat.card_of_isEmpty
  | cons i w ih =>
    rw [count]
    split
    next test =>
      rw [recurrence h i w b test.2]
      simp only [width,ih]
    next no =>
      have none : IsEmpty (Slice K (i::w) b) := by
        constructor
        rintro ⟨x,hx,rfl⟩
        exact no ⟨box K _ x hx,le_trans (Nat.le_add_right _ _) (K.upper i x)⟩
      exact Nat.card_of_isEmpty

set_option maxHeartbeats 1500000 in
lemma five : count twisted reflWord beta = 5 := by decide +kernel

set_option maxHeartbeats 2400000 in
lemma six : count twisted (schedule true [false] 3) beta = 6 := by decide +kernel

lemma whole (K : Crystal twisted B) (h : Strings K) : full K beta = 6 := by
  have cov : covered true [false] beta := by
    intro j ne _
    cases j <;> simp_all
  rw [full_eq h cov,eval h,show off true beta = 3 by decide +kernel,six]

end
end Strings373

open OMA.S_mo_373361 Strings373

theorem OMA.solution : type_of% @OMA.S_mo_373361.main := by
  refine ⟨?_,⟨five,six⟩,?_⟩
  · intro I B _ _ L K h
    refine ⟨Strings373.eval h,fun i w b cov => ⟨Strings373.length _ _ _,attain h cov,?_⟩⟩
    rw [full_eq h cov,Strings373.eval h]
  · intro B K h
    exact ⟨(Strings373.eval h _ _).trans five,whole K h⟩
