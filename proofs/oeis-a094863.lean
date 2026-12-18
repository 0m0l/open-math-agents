import OMAStatements.S_oeis_a094863

/-!
Shorter disproof of A094863 by @LRC07.
@Solfanbtc's original disproof (#34623) uses the 38-letter witness and an explicit
certificate for each suffix table. We keep that witness and adapt the
elementary common-subsequence lemmas from that proof (Apache-2.0).
Here each cell needs just three neighbours. At different letters use
inclusion-exclusion on the two sets of optimal words, subtracting the
diagonal only when it has optimal length. At equal letters prepend that
letter exactly once. No table entries are supplied as input.
-/
namespace OMA.S_oeis_a094863.Rolling

private def lcsSet (x y : List ℕ) : Finset (List ℕ) :=
  (common x y).filter fun w => w.length = lcsLength x y

private lemma mem_common_iff (x y w : List ℕ) :
    w ∈ common x y ↔ List.Sublist w x ∧ List.Sublist w y := by
  simp [common, List.mem_sublists]

private lemma nil_mem_common (x y : List ℕ) : [] ∈ common x y := by
  simp [mem_common_iff]

private lemma length_le_lcsLength {x y w : List ℕ} (hw : w ∈ common x y) :
    w.length ≤ lcsLength x y :=
  Finset.le_sup (f := List.length) hw

private lemma exists_mem_common_lcsLength (x y : List ℕ) :
    ∃ w ∈ common x y, w.length = lcsLength x y := by
  obtain ⟨w, hw, hmax⟩ :=
    Finset.exists_mem_eq_sup (common x y) ⟨[], nil_mem_common x y⟩ List.length
  exact ⟨w, hw, hmax.symm⟩

private lemma lcsCount_of_lcsLength_zero {x y : List ℕ} (h : lcsLength x y = 0) :
    lcsCount x y = 1 := by
  change (lcsSet x y).card = 1
  have hset : lcsSet x y = {[]} := by
    ext w
    simp only [lcsSet, Finset.mem_filter, Finset.mem_singleton, h, List.length_eq_zero_iff]
    constructor
    · rintro ⟨_, rfl⟩
      rfl
    · rintro rfl
      exact ⟨nil_mem_common x y, rfl⟩
  rw [hset, Finset.card_singleton]

private lemma lcsLength_nil_left (y : List ℕ) : lcsLength [] y = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro w hw
  rw [mem_common_iff] at hw
  have : w = [] := List.sublist_nil.mp hw.1
  simp [this]

private lemma lcsLength_nil_right (x : List ℕ) : lcsLength x [] = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro w hw
  rw [mem_common_iff] at hw
  have : w = [] := List.sublist_nil.mp hw.2
  simp [this]

private def lcsPair (x y : List ℕ) : ℕ × ℕ := (lcsLength x y, lcsCount x y)

private lemma lcsPair_nil_left (y : List ℕ) : lcsPair [] y = (0, 1) := by
  simp [lcsPair, lcsLength_nil_left, lcsCount_of_lcsLength_zero]

private lemma lcsPair_nil_right (x : List ℕ) : lcsPair x [] = (0, 1) := by
  simp [lcsPair, lcsLength_nil_right, lcsCount_of_lcsLength_zero]


private theorem trim {a b : ℕ} {w x : List ℕ} (h : List.Sublist (a::w) (b::x)) :
    List.Sublist w x := by
  cases h with
  | cons _ h => exact (List.sublist_cons_self a w).trans h
  | cons_cons _ h => exact h

private theorem skipHead {a b : ℕ} {w x : List ℕ} (h : List.Sublist (a::w) (b::x))
    (hne : a ≠ b) : List.Sublist (a::w) x := by
  cases h with
  | cons _ h => exact h
  | cons_cons => contradiction

private theorem equal (a : ℕ) (x y : List ℕ) :
    lcsPair (a::x) (a::y) = (lcsLength x y+1,lcsCount x y) := by
  have len : lcsLength (a::x) (a::y) = lcsLength x y+1 := by
    apply le_antisymm
    · apply Finset.sup_le
      intro w hw
      rw [mem_common_iff] at hw
      cases w with
      | nil => simp
      | cons z w =>
        have hz := length_le_lcsLength ((mem_common_iff x y w).mpr ⟨trim hw.1,trim hw.2⟩)
        simpa using hz
    · obtain ⟨w,hw,e⟩ := exists_mem_common_lcsLength x y
      rw [mem_common_iff] at hw
      have h := length_le_lcsLength ((mem_common_iff (a::x) (a::y) (a::w)).mpr
        ⟨List.Sublist.cons_cons a hw.1,List.Sublist.cons_cons a hw.2⟩)
      simpa [e] using h
  have eq : lcsSet (a::x) (a::y) = (lcsSet x y).image (List.cons a) := by
    ext w
    simp only [lcsSet,Finset.mem_filter,Finset.mem_image,mem_common_iff,len]
    constructor
    · rintro ⟨⟨u,v⟩,hw⟩
      cases w with
      | nil => simp at hw
      | cons z w =>
        have za : z = a := by
          by_contra h
          have k := length_le_lcsLength ((mem_common_iff x y _).mpr ⟨skipHead u h,skipHead v h⟩)
          omega
        exact ⟨w,⟨⟨trim u,trim v⟩,by simpa using hw⟩,by rw [za]⟩
    · rintro ⟨v,⟨⟨u,w⟩,e⟩,rfl⟩
      exact ⟨⟨List.Sublist.cons_cons a u,List.Sublist.cons_cons a w⟩,by simp [e]⟩
  change (_, (lcsSet (a::x) (a::y)).card) = (_, (lcsSet x y).card)
  rw [len,eq,Finset.card_image_of_injective _ (by intro u v h; simpa using h)]

private def level (m : ℕ) (x y : List ℕ) := (common x y).filter (fun w => w.length = m)

private theorem level_card (m : ℕ) (x y : List ℕ) (le : lcsLength x y ≤ m) :
    (level m x y).card = if lcsLength x y = m then lcsCount x y else 0 := by
  split
  · rename_i e; subst m; rfl
  · rename_i e
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hw
    have := length_le_lcsLength h
    omega

private theorem unequal {a b : ℕ} (ne : a ≠ b) (x y : List ℕ) :
    common (a::x) (b::y) = common (a::x) y ∪ common x (b::y) := by
  ext w
  simp only [Finset.mem_union,mem_common_iff]
  constructor
  · rintro ⟨u,v⟩
    cases w with
    | nil => simp
    | cons c w =>
      by_cases e : c = a
      · exact Or.inl ⟨u,skipHead v (e ▸ ne : c ≠ b)⟩
      · exact Or.inr ⟨skipHead u e,v⟩
  · rintro (⟨u,v⟩|⟨u,v⟩)
    · exact ⟨u,List.Sublist.cons b v⟩
    · exact ⟨List.Sublist.cons a u,v⟩

abbrev Pair := ℕ × ℕ

def step (x y : ℕ) (d u v : Pair) : Pair :=
  if Nat.beq x y then (d.1+1,d.2)
  else
    let m := Nat.max u.1 v.1
    (m,(if Nat.beq u.1 m then u.2 else 0) +
       (if Nat.beq v.1 m then v.2 else 0) -
       (if Nat.beq d.1 m then d.2 else 0))

def build (x : ℕ) : List ℕ → List Pair → List Pair
  | y::ys, d::u::us =>
    let tail := build x ys (u::us)
    step x y u d (tail.headD (0,1)) :: tail
  | _, _ => [(0,1)]

def run (ys : List ℕ) : List ℕ → List Pair
  | [] => List.replicate (ys.length+1) (0,1)
  | x::xs => build x ys (run ys xs)

def count (xs ys : List ℕ) := ((run ys xs).headD (0,1)).2

private theorem recurrence (a b : ℕ) (x y : List ℕ) :
    step a b (lcsPair x y) (lcsPair x (b::y)) (lcsPair (a::x) y) =
      lcsPair (a::x) (b::y) := by
  by_cases h : a=b
  · subst b; rw [equal]; simp [step,lcsPair]
  let m := max (lcsLength x (b::y)) (lcsLength (a::x) y)
  have len : lcsLength (a::x) (b::y) = m := by
    unfold lcsLength
    rw [unequal h,Finset.sup_union,sup_comm]
    rfl
  have inter : level m x (b::y) ∩ level m (a::x) y = level m x y := by
    ext w
    simp only [level,Finset.mem_inter,Finset.mem_filter,mem_common_iff]
    constructor
    · exact fun p => ⟨⟨p.1.1.1,p.2.1.2⟩,p.1.2⟩
    · rintro ⟨⟨u,v⟩,e⟩
      exact ⟨⟨⟨u,List.Sublist.cons b v⟩,e⟩,⟨⟨List.Sublist.cons a u,v⟩,e⟩⟩
  have upper : lcsLength x y ≤ lcsLength x (b::y) := by
    apply Finset.sup_mono
    intro w hw
    rw [mem_common_iff] at hw ⊢
    exact ⟨hw.1,List.Sublist.cons b hw.2⟩
  have lhs : lcsCount (a::x) (b::y) = (level m x (b::y) ∪ level m (a::x) y).card := by
    unfold lcsCount
    rw [len,unequal h,Finset.filter_union,Finset.union_comm]
    rfl
  have c := Finset.card_union_add_card_inter (level m x (b::y)) (level m (a::x) y)
  rw [inter,← lhs,level_card _ _ _ (upper.trans (le_max_left _ _)),
    level_card _ _ _ (le_max_left _ _),level_card _ _ _ (le_max_right _ _)] at c
  simp only [step,Nat.beq_eq,h,if_false,lcsPair,Nat.max_eq_max,len]
  change (m,_) = (m,_)
  rw [← c,Nat.add_sub_cancel]

private def rest (xs : List ℕ) : List ℕ → List Pair
  | [] => []
  | _::ys => lcsPair xs ys :: rest xs ys

private theorem build_ok (a : ℕ) (xs ys : List ℕ) :
    build a ys (lcsPair xs ys :: rest xs ys) =
      lcsPair (a::xs) ys :: rest (a::xs) ys := by
  induction ys with
  | nil => simp [build,rest,lcsPair_nil_right]
  | cons y ys ih => rw [rest,build,ih,List.headD_cons,recurrence,rest]

theorem count_ok (xs ys : List ℕ) : count xs ys = lcsCount xs ys := by
  have h : run ys xs = lcsPair xs ys :: rest xs ys := by
    induction xs with
    | nil =>
      rw [run,List.replicate_succ,lcsPair_nil_left]
      have e : rest [] ys = List.replicate ys.length (0,1) := by
        induction ys with
        | nil => rfl
        | cons a t ih => rw [rest,lcsPair_nil_left,ih,List.length_cons,List.replicate_succ]
      rw [e]
    | cons x xs ih => rw [run,ih,build_ok]
  rw [count,h,List.headD_cons]
  rfl

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3500000 in
theorem beats (p : Fin 4) :
    lcsCount (ascending 4 38) (descending 4 p.val 38) <
      lcsCount (ascending 5 38) (descending 5 2 38) := by
  rw [← count_ok,← count_ok]
  fin_cases p <;> decide +kernel

end OMA.S_oeis_a094863.Rolling

open OMA.S_oeis_a094863 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a094863.main) := by
  intro h
  obtain ⟨p,hp⟩ := h 19 (by decide)
  exact (Rolling.beats p).not_ge (hp (ascending 5 38) (descending 5 2 38)
    (by simp [ascending]) (by simp [descending]))
