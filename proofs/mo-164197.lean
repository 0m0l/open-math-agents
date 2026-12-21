import OMAStatements.S_mo_164197

namespace OMA.Mo164197

open OMA.S_mo_164197

/-! ## Section 0: `finSumInt` and `altSign` Helpers -/

private theorem finSumInt_zero (n : Nat) :
    finSumInt (n := n) (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSumInt, ih]

private theorem finSumInt_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSumInt f = finSumInt g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumInt]
    rw [ih (fun i => h _), h]

private theorem finSumInt_add {n : Nat} (f g : Fin n → Int) :
    finSumInt (fun i => f i + g i) = finSumInt f + finSumInt g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumInt, ih]
    omega

private theorem finSumInt_sub {n : Nat} (f g : Fin n → Int) :
    finSumInt (fun i => f i - g i) = finSumInt f - finSumInt g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumInt, ih]
    omega

private theorem finSumInt_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSumInt (fun i => c * f i) = c * finSumInt f := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih =>
    simp only [finSumInt]
    rw [ih, Int.mul_add]

private theorem finSumInt_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSumInt (fun i => f i * c) = finSumInt f * c := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih =>
    simp only [finSumInt]
    rw [ih, Int.add_mul]

private theorem finSumInt_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    finSumInt (fun i => finSumInt (fun j => f i j)) =
      finSumInt (fun j => finSumInt (fun i => f i j)) := by
  induction m with
  | zero => simp [finSumInt, finSumInt_zero]
  | succ m ih =>
    simp only [finSumInt]
    rw [ih, ← finSumInt_add]

private theorem finSumInt_single {n : Nat} (k : Fin n) (v : Int) :
    finSumInt (fun i : Fin n => if i = k then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finSumInt]
    by_cases hk : k.val = n
    · have h1 : finSumInt (fun i : Fin n =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = k then v else 0) = 0 := by
        rw [finSumInt_congr (g := fun _ => 0)]
        · exact finSumInt_zero n
        · intro i
          have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ k := by
            intro heq
            have : i.val = k.val := congrArg Fin.val heq
            omega
          simp [hne]
      have h2 : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = k := Fin.ext hk.symm
      rw [h1, if_pos h2, Int.zero_add]
    · have hklt : k.val < n := by omega
      let k' : Fin n := ⟨k.val, hklt⟩
      have h1 : finSumInt (fun i : Fin n =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = k then v else 0) =
          finSumInt (fun i : Fin n => if i = k' then v else 0) := by
        apply finSumInt_congr
        intro i
        have hiff : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = k ↔ i = k' := by
          constructor
          · intro h; have hval : i.val = k.val := congrArg Fin.val h; exact Fin.ext hval
          · intro h; have hval : i.val = k.val := congrArg Fin.val h; exact Fin.ext hval
        by_cases hi : i = k'
        · rw [if_pos (hiff.mpr hi), if_pos hi]
        · rw [if_neg (fun h => hi (hiff.mp h)), if_neg hi]
      have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ k := by
        intro heq; exact hk (congrArg Fin.val heq).symm
      rw [h1, ih k', if_neg hne, Int.add_zero]

private theorem finSumInt_single_eq {n : Nat} (k : Fin n) (f : Fin n → Int)
    (h : ∀ i, i ≠ k → f i = 0) : finSumInt f = f k := by
  rw [finSumInt_congr (g := fun i => if i = k then f k else 0)]
  · exact finSumInt_single k (f k)
  · intro i
    by_cases hi : i = k
    · subst hi; simp
    · simp [hi, h i hi]

private theorem finSumInt_succ_front {n : Nat} (f : Fin (n + 1) → Int) :
    finSumInt f = f ⟨0, Nat.zero_lt_succ n⟩ +
      finSumInt (fun i : Fin n => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih =>
    rw [finSumInt, ih (fun i : Fin (n + 1) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), finSumInt]
    dsimp only
    omega

private theorem altSign_succ (k : Nat) : altSign (k + 1) = - altSign k := by
  simp only [altSign]
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [h, h1]

private theorem finSumInt_altSign (n : Nat) :
    finSumInt (fun i : Fin (n + 2) => altSign i.val) = if n % 2 = 0 then 0 else 1 := by
  induction n with
  | zero =>
    simp [finSumInt, altSign]
  | succ n ih =>
    rw [finSumInt, ih]
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      have h2 : (n + 2) % 2 = 0 := by omega
      simp [h, h1, altSign, h2]
    · have h1 : (n + 1) % 2 = 0 := by omega
      have h2 : (n + 2) % 2 ≠ 0 := by omega
      simp [h, h1, altSign, h2]

/-! ## Section 1: Pillar 1 (`HH_0(I(P, Z)) ~= Z^{|P|}`) -/

private theorem isIncElem_incOne (P : FinPoset) : IsIncElem P (incOne P) := by
  intro x y hxy
  simp only [incOne]
  split
  · next h => subst h; rw [P.le_refl] at hxy; cases hxy
  · rfl

private theorem isIncElem_incMul (P : FinPoset) (f g : IncAlg P)
    (_hf : IsIncElem P f) (_hg : IsIncElem P g) : IsIncElem P (incMul P f g) := by
  intro x z hxz
  simp only [incMul]
  rw [finSumInt_congr (g := fun _ => 0)]
  · exact finSumInt_zero P.card
  · intro y
    by_cases h1 : P.le x y = true
    · by_cases h2 : P.le y z = true
      · have := P.le_trans x y z h1 h2
        rw [this] at hxz; cases hxz
      · simp [h2]
    · simp [h1]

private theorem incMul_one_left (P : FinPoset) (f : IncAlg P) (hf : IsIncElem P f) :
    incMul P (incOne P) f = f := by
  funext x z
  simp only [incMul, incOne]
  rw [finSumInt_single_eq x]
  · simp only [P.le_refl, Bool.true_and, ↓reduceIte, Int.one_mul]
    by_cases hxz : P.le x z = true
    · simp [hxz]
    · have hxz' : P.le x z = false := Bool.eq_false_iff.mpr hxz
      simp [hxz', hf x z hxz']
  · intro y hy
    have hxy : x ≠ y := hy.symm
    simp [hxy]

private theorem incMul_one_right (P : FinPoset) (f : IncAlg P) (hf : IsIncElem P f) :
    incMul P f (incOne P) = f := by
  funext x z
  simp only [incMul, incOne]
  rw [finSumInt_single_eq z]
  · simp only [P.le_refl, Bool.and_true, ↓reduceIte, Int.mul_one]
    by_cases hxz : P.le x z = true
    · simp [hxz]
    · have hxz' : P.le x z = false := Bool.eq_false_iff.mpr hxz
      simp [hxz', hf x z hxz']
  · intro y hy
    simp [hy]

private theorem incMul_assoc (P : FinPoset) (f g h : IncAlg P)
    (_hf : IsIncElem P f) (_hg : IsIncElem P g) (_hh : IsIncElem P h) :
    incMul P (incMul P f g) h = incMul P f (incMul P g h) := by
  funext x w
  simp only [incMul]
  have hlhs : finSumInt (fun z =>
      if (P.le x z && P.le z w) = true then
        finSumInt (fun y => if (P.le x y && P.le y z) = true then f x y * g y z else 0) * h z w
      else 0) =
      finSumInt (fun z => finSumInt (fun y =>
        if (P.le x y && P.le y z && P.le z w) = true then f x y * g y z * h z w else 0)) := by
    apply finSumInt_congr; intro z
    by_cases hzw : P.le z w = true
    · by_cases hxz : P.le x z = true
      · simp only [hxz, hzw, Bool.and_self, ↓reduceIte, ← finSumInt_mul_right]
        apply finSumInt_congr; intro y
        by_cases hxy : P.le x y = true <;> by_cases hyz : P.le y z = true <;> simp [hxy, hyz, hzw]
      · simp only [hxz, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [finSumInt_congr (g := fun _ => 0), finSumInt_zero]
        intro y
        by_cases hxy : P.le x y = true
        · by_cases hyz : P.le y z = true
          · exact absurd (P.le_trans x y z hxy hyz) hxz
          · simp [hyz]
        · simp [hxy]
    · simp only [hzw, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rw [finSumInt_congr (g := fun _ => 0), finSumInt_zero]
      intro y; simp [hzw]
  have hrhs : finSumInt (fun y =>
      if (P.le x y && P.le y w) = true then
        f x y * finSumInt (fun z => if (P.le y z && P.le z w) = true then g y z * h z w else 0)
      else 0) =
      finSumInt (fun y => finSumInt (fun z =>
        if (P.le x y && P.le y z && P.le z w) = true then f x y * (g y z * h z w) else 0)) := by
    apply finSumInt_congr; intro y
    by_cases hxy : P.le x y = true
    · by_cases hyw : P.le y w = true
      · simp only [hxy, hyw, Bool.and_self, ↓reduceIte, ← finSumInt_mul_left]
        apply finSumInt_congr; intro z
        by_cases hyz : P.le y z = true <;> by_cases hzw : P.le z w = true <;> simp [hxy, hyz, hzw]
      · simp only [hyw, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rw [finSumInt_congr (g := fun _ => 0), finSumInt_zero]
        intro z
        by_cases hyz : P.le y z = true
        · by_cases hzw : P.le z w = true
          · exact absurd (P.le_trans y z w hyz hzw) hyw
          · simp [hzw]
        · simp [hyz]
    · simp only [hxy, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [finSumInt_congr (g := fun _ => 0), finSumInt_zero]
      intro z; simp [hxy]
  rw [hlhs, hrhs, finSumInt_swap]
  apply finSumInt_congr; intro y
  apply finSumInt_congr; intro z
  split
  · exact Int.mul_assoc _ _ _
  · rfl

private theorem incDiag_incComm (P : FinPoset) (f g : IncAlg P) (x : Fin P.card) :
    incDiag P (incComm P f g) x = 0 := by
  simp only [incDiag, incComm, incMul]
  have h1 : finSumInt (fun y => if (P.le x y && P.le y x) = true then f x y * g y x else 0) =
      f x x * g x x := by
    rw [finSumInt_single_eq x]
    · simp [P.le_refl]
    · intro y hy
      by_cases hxy : P.le x y = true
      · by_cases hyx : P.le y x = true
        · exact absurd (P.le_antisymm x y hxy hyx).symm hy
        · simp [hyx]
      · simp [hxy]
  have h2 : finSumInt (fun y => if (P.le x y && P.le y x) = true then g x y * f y x else 0) =
      g x x * f x x := by
    rw [finSumInt_single_eq x]
    · simp [P.le_refl]
    · intro y hy
      by_cases hxy : P.le x y = true
      · by_cases hyx : P.le y x = true
        · exact absurd (P.le_antisymm x y hxy hyx).symm hy
        · simp [hyx]
      · simp [hxy]
  rw [h1, h2, Int.mul_comm (g x x) (f x x), Int.sub_self]

private theorem incListSum_append (P : FinPoset) (l1 l2 : List (IncAlg P)) :
    incListSum P (l1 ++ l2) = incAdd P (incListSum P l1) (incListSum P l2) := by
  induction l1 with
  | nil =>
    funext x y; simp [incListSum, incAdd, incZero]
  | cons a as ih =>
    funext x y
    simp only [List.cons_append, incListSum, ih, incAdd]
    omega

private theorem incListSum_diag_comm (P : FinPoset) (pairs : List (IncAlg P × IncAlg P))
    (x : Fin P.card) :
    incDiag P (incListSum P (pairs.map fun p => incComm P p.1 p.2)) x = 0 := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, incListSum, incDiag, incAdd]
    have h1 := incDiag_incComm P p.1 p.2 x
    simp only [incDiag] at h1 ih
    omega

private theorem inIncCommSubgrp_iff (P : FinPoset) (h : IncAlg P) (hh : IsIncElem P h) :
    InIncCommSubgrp P h ↔ incDiag P h = fun _ => 0 := by
  constructor
  · rintro ⟨pairs, _, rfl⟩
    funext x
    exact incListSum_diag_comm P pairs x
  · intro hdiag
    -- For each off-diagonal (a, b), [e_{a,a}, h(a,b) * e_{a,b}] = h(a,b) * e_{a,b}
    let mkPair : Fin P.card → Fin P.card → IncAlg P × IncAlg P := fun a b =>
      (incBasis P a a,
       fun u v => if u = a ∧ v = b ∧ a ≠ b ∧ P.le a b = true then h a b else 0)
    let allPairs : List (IncAlg P × IncAlg P) :=
      (List.finRange P.card).flatMap fun a =>
        (List.finRange P.card).map fun b => mkPair a b
    refine ⟨allPairs, ?_, ?_⟩
    · intro p hp
      simp only [allPairs, List.mem_flatMap, List.mem_map] at hp
      obtain ⟨a, _, b, _, rfl⟩ := hp
      constructor
      · intro u v huv
        simp only [mkPair, incBasis]
        split
        · next h1 => rw [h1.1, h1.2.1, h1.2.2] at huv; cases huv
        · rfl
      · intro u v huv
        simp only [mkPair]
        split
        · next h1 =>
          rcases h1 with ⟨rfl, rfl, _, hle⟩
          rw [hle] at huv; cases huv
        · rfl
    · have hcomm_pair : ∀ (a b u v : Fin P.card),
          incComm P (mkPair a b).1 (mkPair a b).2 u v =
            if u = a ∧ v = b ∧ a ≠ b ∧ P.le a b = true then h a b else 0 := by
        intro a b u v
        simp only [incComm, incMul, mkPair, incBasis]
        have h1 : finSumInt (fun y =>
            if (P.le u y && P.le y v) = true then
              (if u = a ∧ y = a ∧ P.le a a = true then (1 : Int) else 0) *
                (if y = a ∧ v = b ∧ a ≠ b ∧ P.le a b = true then h a b else 0)
            else 0) =
            if u = a ∧ v = b ∧ a ≠ b ∧ P.le a b = true then h a b else 0 := by
          rw [finSumInt_single_eq a]
          · by_cases hcond : u = a ∧ v = b ∧ a ≠ b ∧ P.le a b = true
            · rcases hcond with ⟨rfl, rfl, hne, hle⟩
              simp [P.le_refl, hle, hne]
            · simp only [if_neg hcond]
              by_cases hu : u = a
              · subst hu
                by_cases hv : v = b
                · subst hv
                  by_cases hne : u ≠ v
                  · by_cases hle : P.le u v = true
                    · exact absurd ⟨rfl, rfl, hne, hle⟩ hcond
                    · simp [hle]
                  · simp [hne]
                · simp [hv]
              · simp [hu]
          · intro y hy
            simp [hy]
        have h2 : finSumInt (fun y =>
            if (P.le u y && P.le y v) = true then
              (if u = a ∧ y = b ∧ a ≠ b ∧ P.le a b = true then h a b else 0) *
                (if y = a ∧ v = a ∧ P.le a a = true then (1 : Int) else 0)
            else 0) = 0 := by
          rw [finSumInt_congr (g := fun _ => 0), finSumInt_zero]
          intro y
          by_cases hyb : y = b
          · subst hyb
            by_cases hya : y = a
            · subst hya; simp
            · simp [hya]
          · simp [hyb]
        rw [h1, h2, Int.sub_zero]
      -- Helper: sum of a list of off-diagonal singletons
      have hsum_map : ∀ (L : List (IncAlg P × IncAlg P)) (u v : Fin P.card),
          incListSum P (L.map fun p => incComm P p.1 p.2) u v =
            (L.map fun p => incComm P p.1 p.2 u v).foldr (· + ·) 0 := by
        intro L u v
        induction L with
        | nil => rfl
        | cons p ps ih =>
          simp only [List.map_cons, incListSum, incAdd, List.foldr_cons]
          rw [ih]
      have hfoldr_add : ∀ (L1 L2 : List Int),
          (L1 ++ L2).foldr (· + ·) 0 = L1.foldr (· + ·) 0 + L2.foldr (· + ·) 0 := by
        intro L1 L2
        induction L1 with
        | nil => simp
        | cons x xs ih => simp [ih]; omega
      have hfoldr_finRange_single : ∀ (n : Nat) (k : Fin n) (val : Int),
          ((List.finRange n).map fun i => if i = k then val else 0).foldr (· + ·) 0 = val := by
        intro n k val
        have hgo : ∀ (L : List (Fin n)), L.Nodup → k ∈ L →
            (L.map fun i => if i = k then val else 0).foldr (· + ·) 0 = val := by
          intro L hnd hmem
          induction L with
          | nil => cases hmem
          | cons x xs ih =>
            simp only [List.map_cons, List.foldr_cons]
            rw [List.nodup_cons] at hnd
            by_cases hxk : x = k
            · subst hxk
              have hzero : (xs.map fun i => if i = x then val else 0).foldr (· + ·) 0 = 0 := by
                have : ∀ l : List (Fin n), x ∉ l →
                    (l.map fun i => if i = x then val else 0).foldr (· + ·) 0 = 0 := by
                  intro l hl
                  induction l with
                  | nil => rfl
                  | cons y ys ihl =>
                    simp only [List.map_cons, List.foldr_cons]
                    have hyx : y ≠ x := fun h => hl (h ▸ List.mem_cons_self)
                    rw [if_neg hyx, ihl (fun h => hl (List.mem_cons_of_mem _ h)), Int.zero_add]
                exact this xs hnd.1
              rw [if_pos rfl, hzero, Int.add_zero]
            · rw [if_neg hxk, Int.zero_add]
              rcases List.mem_cons.mp hmem with rfl | hmem'
              · exact absurd rfl hxk
              · exact ih hnd.2 hmem'
        exact hgo (List.finRange n) (List.nodup_finRange n) (List.mem_finRange k)
      have hfoldr_zero : ∀ {α : Type} (L : List α) (f : α → Int),
          (∀ x ∈ L, f x = 0) → (L.map f).foldr (· + ·) 0 = 0 := by
        intro α L f hf
        induction L with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.map_cons, List.foldr_cons]
          rw [hf x List.mem_cons_self, ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)), Int.zero_add]
      have hfoldr_flatMap : ∀ {α β : Type} (L : List α) (g : α → List β) (f : β → Int),
          ((L.flatMap g).map f).foldr (· + ·) 0 =
            (L.map fun a => ((g a).map f).foldr (· + ·) 0).foldr (· + ·) 0 := by
        intro α β L g f
        induction L with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.flatMap_cons, List.map_append, List.map_cons, List.foldr_cons]
          rw [hfoldr_add, ih]
      funext u v
      rw [hsum_map]
      simp only [allPairs]
      rw [hfoldr_flatMap]
      have hinner : ∀ a : Fin P.card,
          (((List.finRange P.card).map (fun b => mkPair a b)).map
            (fun p => incComm P p.1 p.2 u v)).foldr (· + ·) 0 =
          if a = u then (if u ≠ v ∧ P.le u v = true then h u v else 0) else 0 := by
        intro a
        rw [List.map_map]
        by_cases hau : a = u
        · subst hau
          rw [if_pos rfl]
          have hcongr : (List.finRange P.card).map ((fun p => incComm P p.1 p.2 a v) ∘ mkPair a) =
              (List.finRange P.card).map (fun b =>
                if b = v then (if a ≠ v ∧ P.le a v = true then h a v else 0) else 0) := by
            apply List.map_congr_left
            intro b _
            simp only [Function.comp_apply, hcomm_pair]
            by_cases hbv : b = v
            · subst hbv; simp
            · have hvb : v ≠ b := fun h => hbv h.symm
              simp [hbv, hvb]
          rw [hcongr]
          exact hfoldr_finRange_single P.card v _
        · rw [if_neg hau]
          apply hfoldr_zero
          intro b _
          simp only [Function.comp_apply, hcomm_pair]
          have hua : u ≠ a := fun h => hau h.symm
          simp [hua]
      have houter : (List.finRange P.card).map (fun a =>
          (((List.finRange P.card).map (fun b => mkPair a b)).map
            (fun p => incComm P p.1 p.2 u v)).foldr (· + ·) 0) =
          (List.finRange P.card).map (fun a =>
            if a = u then (if u ≠ v ∧ P.le u v = true then h u v else 0) else 0) := by
        apply List.map_congr_left
        intro a _; exact hinner a
      rw [houter, hfoldr_finRange_single P.card u _]
      by_cases huv : u = v
      · subst huv
        have h0 : h u u = 0 := congrFun hdiag u
        simp [h0]
      · by_cases hle : P.le u v = true
        · simp [huv, hle]
        · have hle' : P.le u v = false := Bool.eq_false_iff.mpr hle
          simp [huv, hle', hh u v hle']

/-! ## Section 2: Pillar 2 (`HH_n^S(I(P, Z)) = 0` for `n >= 1`) -/

private theorem cyclicChain_const (P : FinPoset) (n : Nat) (c : CyclicChain P n)
    (j : Fin (n + 1)) : c.verts j = c.verts ⟨0, Nat.zero_lt_succ n⟩ := by
  have hle_fwd : ∀ (k : Nat) (hk : k < n + 1),
      P.le (c.verts ⟨0, Nat.zero_lt_succ n⟩) (c.verts ⟨k, hk⟩) = true := by
    intro k
    induction k with
    | zero => intro _; exact P.le_refl _
    | succ k ih =>
      intro hk
      exact P.le_trans _ _ _ (ih (by omega)) (c.step_le ⟨k, by omega⟩)
  have hle_bwd : ∀ (k : Nat) (hk : k < n + 1),
      P.le (c.verts ⟨k, hk⟩) (c.verts ⟨n, Nat.lt_succ_self n⟩) = true := by
    intro k hk
    have hgo : ∀ (d : Nat) (hd : n - d < n + 1),
        P.le (c.verts ⟨n - d, hd⟩) (c.verts ⟨n, Nat.lt_succ_self n⟩) = true := by
      intro d
      induction d with
      | zero => intro _; exact P.le_refl _
      | succ d ih =>
        intro hd
        by_cases hdn : d < n
        · have h1 := c.step_le ⟨n - (d + 1), by omega⟩
          have hidx : (⟨n - (d + 1) + 1, by omega⟩ : Fin (n + 1)) = ⟨n - d, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hidx] at h1
          exact P.le_trans _ _ _ h1 (ih (by omega))
        · have h0 : n - (d + 1) = n - d := by omega
          have hidx : (⟨n - (d + 1), hd⟩ : Fin (n + 1)) = ⟨n - d, by omega⟩ := Fin.ext h0
          rw [hidx]; exact ih (by omega)
    have hidx : (⟨k, hk⟩ : Fin (n + 1)) = ⟨n - (n - k), by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hidx]
    exact hgo (n - k) (by omega)
  exact P.le_antisymm _ _
    (P.le_trans _ _ _ (hle_bwd j.val j.isLt) c.wrap_le)
    (hle_fwd j.val j.isLt)

private def constCyclicChain (P : FinPoset) (n : Nat) (x : Fin P.card) : CyclicChain P n where
  verts := fun _ => x
  step_le := fun _ => P.le_refl x
  wrap_le := P.le_refl x

private theorem cyclicChain_eq_const (P : FinPoset) (n : Nat) (c : CyclicChain P n) :
    c = constCyclicChain P n (c.verts ⟨0, Nat.zero_lt_succ n⟩) := by
  cases c with
  | mk verts step_le wrap_le =>
    simp only [constCyclicChain]
    congr 1
    funext j
    exact cyclicChain_const P n ⟨verts, step_le, wrap_le⟩ j

private theorem relHHBdry_eq (P : FinPoset) (n : Nat) (α : RelHHChain P (n + 1))
    (c : CyclicChain P n) :
    relHHBdry P n α c =
      (if n % 2 = 0 then 0 else 1) *
        α (constCyclicChain P (n + 1) (c.verts ⟨0, Nat.zero_lt_succ n⟩)) := by
  let x := c.verts ⟨0, Nat.zero_lt_succ n⟩
  simp only [relHHBdry]
  have hinner : ∀ i : Fin (n + 2),
      finSumInt (fun y : Fin P.card =>
        if hprev : P.le (c.verts ⟨if i.val = 0 then n else i.val - 1, by split <;> omega⟩) y = true then
          if hnext : P.le y (c.verts ⟨if i.val = n + 1 then 0 else i.val, by split <;> omega⟩) = true then
            α (cyclicInsert P n c i y hprev hnext)
          else 0
        else 0) = α (constCyclicChain P (n + 1) x) := by
    intro i
    rw [finSumInt_single_eq x]
    · have hp : c.verts ⟨if i.val = 0 then n else i.val - 1, by split <;> omega⟩ = x :=
        cyclicChain_const P n c _
      have hn : c.verts ⟨if i.val = n + 1 then 0 else i.val, by split <;> omega⟩ = x :=
        cyclicChain_const P n c _
      have hprev : P.le (c.verts ⟨if i.val = 0 then n else i.val - 1, by split <;> omega⟩) x = true := by
        rw [hp]; exact P.le_refl x
      have hnext : P.le x (c.verts ⟨if i.val = n + 1 then 0 else i.val, by split <;> omega⟩) = true := by
        rw [hn]; exact P.le_refl x
      rw [dif_pos hprev, dif_pos hnext]
      have hceq : cyclicInsert P n c i x hprev hnext = constCyclicChain P (n + 1) x := by
        rw [cyclicChain_eq_const P (n + 1) (cyclicInsert P n c i x hprev hnext)]
        congr 1
        dsimp only [cyclicInsert]
        by_cases hi0 : 0 < i.val
        · rw [dif_pos hi0]
        · have hi0' : 0 = i.val := by omega
          rw [dif_neg hi0, dif_pos hi0']
      rw [hceq]
    · intro y hy
      by_cases hprev : P.le (c.verts ⟨if i.val = 0 then n else i.val - 1, by split <;> omega⟩) y = true
      · by_cases hnext : P.le y (c.verts ⟨if i.val = n + 1 then 0 else i.val, by split <;> omega⟩) = true
        · exfalso
          have hp : c.verts ⟨if i.val = 0 then n else i.val - 1, by split <;> omega⟩ = x :=
            cyclicChain_const P n c _
          have hn : c.verts ⟨if i.val = n + 1 then 0 else i.val, by split <;> omega⟩ = x :=
            cyclicChain_const P n c _
          rw [hp] at hprev; rw [hn] at hnext
          exact hy (P.le_antisymm y x hnext hprev)
        · rw [dif_pos hprev, dif_neg hnext]
      · rw [dif_neg hprev]
  rw [finSumInt_congr (g := fun i : Fin (n + 2) => altSign i.val * α (constCyclicChain P (n + 1) x))
      (fun i => by rw [hinner i])]
  rw [finSumInt_mul_right, finSumInt_altSign]

private theorem pillar2 (P : FinPoset) :
    (∀ n (α : RelHHChain P (n + 2)), relHHBdry P n (relHHBdry P (n + 1) α) = fun _ => 0) ∧
    (∀ α : RelHHChain P 1, relHHBdry P 0 α = fun _ => 0) ∧
    (∀ n (α : RelHHChain P (n + 1)),
      relHHBdry P n α = (fun _ => 0) →
      ∃ β : RelHHChain P (n + 2), relHHBdry P (n + 1) β = α) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n α
    funext c
    rw [relHHBdry_eq, relHHBdry_eq]
    by_cases h : n % 2 = 0
    · simp [h]
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp [h, h1]
  · intro α
    funext c
    rw [relHHBdry_eq]
    simp
  · intro n α hα
    by_cases h : n % 2 = 0
    · refine ⟨fun d => α (constCyclicChain P (n + 1) (d.verts ⟨0, Nat.zero_lt_succ (n + 2)⟩)), ?_⟩
      funext c
      rw [relHHBdry_eq]
      have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp only [h1, ↓reduceIte, Int.one_mul]
      change α (constCyclicChain P (n + 1) (c.verts ⟨0, Nat.zero_lt_succ (n + 1)⟩)) = α c
      rw [← cyclicChain_eq_const P (n + 1) c]
    · refine ⟨fun _ => 0, ?_⟩
      funext c
      rw [relHHBdry_eq]
      have h0 : relHHBdry P n α (constCyclicChain P n (c.verts ⟨0, Nat.zero_lt_succ (n + 1)⟩)) = 0 :=
        congrFun hα _
      rw [relHHBdry_eq] at h0
      simp only [h, ↓reduceIte, Int.one_mul, constCyclicChain] at h0
      rw [Int.mul_zero, cyclicChain_eq_const P (n + 1) c]
      exact h0.symm

/-! ## Section 3: Pillar 3 (Gerstenhaber-Schack & `circlePoset`) -/

private theorem nerveSimplex_le (P : FinPoset) (n : Nat) (σ : NerveSimplex P n)
    (i j : Fin (n + 1)) (hij : i.val ≤ j.val) :
    P.le (σ.verts i) (σ.verts j) = true := by
  have hgo : ∀ (d : Nat) (hd : i.val + d < n + 1),
      P.le (σ.verts i) (σ.verts ⟨i.val + d, hd⟩) = true := by
    intro d
    induction d with
    | zero => intro _; exact P.le_refl _
    | succ d ih =>
      intro hd
      exact P.le_trans _ _ _ (ih (by omega)) (σ.step_le ⟨i.val + d, by omega⟩)
  have hidx : j = ⟨i.val + (j.val - i.val), by omega⟩ := Fin.ext (by dsimp only; omega)
  rw [hidx]
  exact hgo (j.val - i.val) (by omega)

private theorem nerveFace_verts_zero (P : FinPoset) (n : Nat) (i : Fin (n + 2))
    (σ : NerveSimplex P (n + 1)) :
    (nerveFace P n i σ).verts ⟨0, Nat.zero_lt_succ n⟩ =
      if i.val = 0 then σ.verts ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩
      else σ.verts ⟨0, Nat.zero_lt_succ (n + 1)⟩ := by
  simp only [nerveFace]
  by_cases hi : i.val = 0
  · simp [hi]
  · have hpos : 0 < i.val := by omega
    simp [hi, hpos]

private theorem nerveFace_verts_last (P : FinPoset) (n : Nat) (i : Fin (n + 2))
    (σ : NerveSimplex P (n + 1)) :
    (nerveFace P n i σ).verts ⟨n, Nat.lt_succ_self n⟩ =
      if i.val = n + 1 then σ.verts ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩
      else σ.verts ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := by
  simp only [nerveFace]
  by_cases hi : i.val = n + 1
  · have hlt : n < i.val := by omega
    simp [hi, hlt]
  · have hnot : ¬ (n < i.val) := by omega
    simp [hi, hnot]

private theorem nerveFace_nerveFace (P : FinPoset) (n : Nat) (σ : NerveSimplex P (n + 2))
    (i : Fin (n + 2)) (j : Fin (n + 3)) (hij : i.val < j.val) :
    nerveFace P n i (nerveFace P (n + 1) j σ) =
      nerveFace P n ⟨j.val - 1, by omega⟩
        (nerveFace P (n + 1) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ σ) := by
  cases σ with | mk verts step_le =>
  simp only [nerveFace]
  congr 1
  funext k
  by_cases h1 : k.val < i.val
  · have h2 : k.val < j.val := by omega
    have h3 : k.val < j.val - 1 := by omega
    simp [h1, h2, h3]
  · by_cases h2 : k.val + 1 < j.val
    · have h3 : k.val < j.val - 1 := by omega
      simp [h1, h2, h3]
    · have h3 : ¬ (k.val < j.val - 1) := by omega
      have h4 : ¬ (k.val + 1 < i.val) := by omega
      simp [h1, h2, h3, h4]

private theorem simpCobdry_sq (P : FinPoset) (n : Nat) (f : SimpCochain P n) :
    simpCobdry P (n + 1) (simpCobdry P n f) = fun _ => 0 := by
  funext σ
  simp only [simpCobdry]
  -- Expand as double sum over (j, i) ∈ Fin (n + 3) × Fin (n + 2)
  have hexp : finSumInt (fun j : Fin (n + 3) =>
      altSign j.val * finSumInt (fun i : Fin (n + 2) =>
        altSign i.val * f (nerveFace P n i (nerveFace P (n + 1) j σ)))) =
      finSumInt (fun j : Fin (n + 3) => finSumInt (fun i : Fin (n + 2) =>
        altSign j.val * altSign i.val * f (nerveFace P n i (nerveFace P (n + 1) j σ)))) := by
    apply finSumInt_congr; intro j
    rw [← finSumInt_mul_left]
    apply finSumInt_congr; intro i
    exact (Int.mul_assoc _ _ _).symm
  rw [hexp]
  -- Split into i < j and j ≤ i
  have hsplit : ∀ (j : Fin (n + 3)) (i : Fin (n + 2)),
      altSign j.val * altSign i.val * f (nerveFace P n i (nerveFace P (n + 1) j σ)) =
        (if i.val < j.val then altSign j.val * altSign i.val * f (nerveFace P n i (nerveFace P (n + 1) j σ)) else 0) +
        (if j.val ≤ i.val then altSign j.val * altSign i.val * f (nerveFace P n i (nerveFace P (n + 1) j σ)) else 0) := by
    intro j i
    by_cases h : i.val < j.val
    · have h2 : ¬ (j.val ≤ i.val) := by omega
      simp [h, h2]
    · have h2 : j.val ≤ i.val := by omega
      simp [h, h2]
  rw [finSumInt_congr (fun j => finSumInt_congr (fun i => hsplit j i))]
  rw [finSumInt_congr (fun j => finSumInt_add _ _), finSumInt_add]
  -- Show the first sum equals the negation of the second sum
  have hcancel :
      finSumInt (fun j : Fin (n + 3) => finSumInt (fun i : Fin (n + 2) =>
        if i.val < j.val then altSign j.val * altSign i.val * f (nerveFace P n i (nerveFace P (n + 1) j σ)) else 0)) =
      - finSumInt (fun j : Fin (n + 3) => finSumInt (fun i : Fin (n + 2) =>
        if j.val ≤ i.val then altSign j.val * altSign i.val * f (nerveFace P n i (nerveFace P (n + 1) j σ)) else 0)) := by
    -- Reindex first sum: j ∈ Fin (n + 3) has j = 0 giving 0, so shift j = j' + 1 with j' ∈ Fin (n + 2)
    rw [finSumInt_succ_front]
    have hj0 : finSumInt (fun i : Fin (n + 2) =>
        if i.val < 0 then altSign 0 * altSign i.val * f (nerveFace P n i (nerveFace P (n + 1) ⟨0, Nat.zero_lt_succ (n + 2)⟩ σ)) else 0) = 0 := by
      rw [finSumInt_congr (g := fun _ => 0), finSumInt_zero]
      intro i; simp
    rw [hj0, Int.zero_add, finSumInt_swap]
    -- On RHS, j = n + 2 gives 0 since j ≤ i < n + 2 is impossible
    have hlast : finSumInt (fun j : Fin (n + 3) => finSumInt (fun i : Fin (n + 2) =>
        if j.val ≤ i.val then altSign j.val * altSign i.val * f (nerveFace P n i (nerveFace P (n + 1) j σ)) else 0)) =
        finSumInt (fun j : Fin (n + 2) => finSumInt (fun i : Fin (n + 2) =>
          if j.val ≤ i.val then altSign j.val * altSign i.val *
            f (nerveFace P n i (nerveFace P (n + 1) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ σ)) else 0)) := by
      rw [finSumInt]
      have hz : finSumInt (fun i : Fin (n + 2) =>
          if n + 2 ≤ i.val then altSign (n + 2) * altSign i.val *
            f (nerveFace P n i (nerveFace P (n + 1) ⟨n + 2, Nat.lt_succ_self (n + 2)⟩ σ)) else 0) = 0 := by
        rw [finSumInt_congr (g := fun _ => 0), finSumInt_zero]
        intro i
        have : ¬ (n + 2 ≤ i.val) := by omega
        simp [this]
      rw [hz, Int.add_zero]
    rw [hlast]
    have hneg : ∀ (m : Nat) (g : Fin m → Int), - finSumInt g = finSumInt (fun i => - g i) := by
      intro m g
      have h1 : finSumInt (fun i => (-1 : Int) * g i) = (-1 : Int) * finSumInt g :=
        finSumInt_mul_left (-1) g
      simp only [Int.neg_one_mul] at h1
      exact h1.symm
    rw [hneg]
    apply finSumInt_congr; intro i
    rw [hneg]
    apply finSumInt_congr; intro j'
    by_cases hij : i.val ≤ j'.val
    · have hij' : i.val < j'.val + 1 := by omega
      rw [if_pos hij', if_pos hij]
      have hnf := nerveFace_nerveFace P n σ i ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ hij'
      have hjidx : (⟨j'.val + 1 - 1, by omega⟩ : Fin (n + 2)) = j' := Fin.ext (by simp)
      rw [hjidx] at hnf
      rw [hnf, altSign_succ]
      have hcomm : (-altSign j'.val) * altSign i.val = -(altSign i.val * altSign j'.val) := by
        rw [Int.neg_mul, Int.mul_comm]
      rw [hcomm, Int.neg_mul]
    · have hij' : ¬ (i.val < j'.val + 1) := by omega
      rw [if_neg hij', if_neg hij]
      rfl
  rw [hcancel]; omega

private theorem hhCobdryEval_bimod (P : FinPoset) (n : Nat) (φ : RelHHCochain P n)
    (σ : NerveSimplex P (n + 1)) (u v : Fin P.card)
    (huv : u ≠ σ.verts ⟨0, Nat.zero_lt_succ (n + 1)⟩ ∨ v ≠ σ.verts ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) :
    hhCobdryEval P n φ σ u v = 0 := by
  simp only [hhCobdryEval]
  have h1 : incMul P (incBasis P (σ.verts ⟨0, Nat.zero_lt_succ (n + 1)⟩)
      (σ.verts ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩))
      (φ.eval (nerveFace P n ⟨0, Nat.zero_lt_succ (n + 1)⟩ σ)) u v = 0 := by
    simp only [incMul, incBasis]
    rw [finSumInt_congr (g := fun _ => 0), finSumInt_zero]
    intro y
    rcases huv with hu | hv
    · split
      · rw [if_neg (fun h => hu h.1), Int.zero_mul]
      · rfl
    · have hvn : v ≠ (nerveFace P n ⟨0, Nat.zero_lt_succ (n + 1)⟩ σ).verts ⟨n, Nat.lt_succ_self n⟩ := by
        rw [nerveFace_verts_last]; simp [hv]
      rw [φ.bimod _ y v (Or.inr hvn), Int.mul_zero]
      split <;> rfl
  have h2 : finSumInt (fun k : Fin n =>
      altSign (k.val + 1) *
        φ.eval (nerveFace P n ⟨k.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt k.isLt)⟩ σ) u v) = 0 := by
    rw [finSumInt_congr (g := fun _ => 0), finSumInt_zero]
    intro k
    have h0 : φ.eval (nerveFace P n ⟨k.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt k.isLt)⟩ σ) u v = 0 := by
      apply φ.bimod
      rcases huv with hu | hv
      · left
        rw [nerveFace_verts_zero]; simp; exact hu
      · right
        rw [nerveFace_verts_last]
        have hne : k.val ≠ n := by omega
        simp [hne]; exact hv
    rw [h0, Int.mul_zero]
  have h3 : incMul P (φ.eval (nerveFace P n ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ σ))
      (incBasis P (σ.verts ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩)
        (σ.verts ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)) u v = 0 := by
    simp only [incMul, incBasis]
    rw [finSumInt_congr (g := fun _ => 0), finSumInt_zero]
    intro y
    rcases huv with hu | hv
    · have hu0 : u ≠ (nerveFace P n ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ σ).verts ⟨0, Nat.zero_lt_succ n⟩ := by
        rw [nerveFace_verts_zero]; simp; exact hu
      rw [φ.bimod _ u y (Or.inl hu0), Int.zero_mul]
      split <;> rfl
    · simp [hv]
  rw [h1, h2, h3, Int.mul_zero, Int.add_zero, Int.add_zero]

private theorem pillar3_gs (P : FinPoset) :
    ∃ (gs : ∀ n, RelHHCochain P n → SimpCochain P n)
      (gsInv : ∀ n, SimpCochain P n → RelHHCochain P n)
      (hhCobdry : ∀ n, RelHHCochain P n → RelHHCochain P (n + 1)),
      (∀ n φ σ, (hhCobdry n φ).eval σ = hhCobdryEval P n φ σ) ∧
      (∀ n φ, gsInv n (gs n φ) = φ) ∧
      (∀ n f, gs n (gsInv n f) = f) ∧
      (∀ n φ, gs (n + 1) (hhCobdry n φ) = simpCobdry P n (gs n φ)) ∧
      (∀ n f, simpCobdry P (n + 1) (simpCobdry P n f) = fun _ => 0) ∧
      (∀ n φ, (hhCobdry (n + 1) (hhCobdry n φ)).eval = fun _ => incZero P) := by
  let gs : ∀ n, RelHHCochain P n → SimpCochain P n :=
    fun n φ σ => φ.eval σ (σ.verts ⟨0, Nat.zero_lt_succ n⟩) (σ.verts ⟨n, Nat.lt_succ_self n⟩)
  let gsInv : ∀ n, SimpCochain P n → RelHHCochain P n :=
    fun n f =>
      { eval := fun σ u v =>
          if u = σ.verts ⟨0, Nat.zero_lt_succ n⟩ ∧ v = σ.verts ⟨n, Nat.lt_succ_self n⟩ then f σ else 0
        bimod := fun σ u v huv => by
          rcases huv with hu | hv
          · rw [if_neg (fun h => hu h.1)]
          · rw [if_neg (fun h => hv h.2)] }
  let hhCobdry : ∀ n, RelHHCochain P n → RelHHCochain P (n + 1) :=
    fun n φ =>
      { eval := hhCobdryEval P n φ
        bimod := hhCobdryEval_bimod P n φ }
  have hgs_inv : ∀ n φ, gsInv n (gs n φ) = φ := by
    intro n φ
    cases φ with | mk eval bimod =>
    simp only [gsInv, gs]
    congr 1
    funext σ u v
    by_cases hu : u = σ.verts ⟨0, Nat.zero_lt_succ n⟩
    · by_cases hv : v = σ.verts ⟨n, Nat.lt_succ_self n⟩
      · subst hu; subst hv; simp
      · rw [if_neg (fun h => hv h.2), bimod σ u v (Or.inr hv)]
    · rw [if_neg (fun h => hu h.1), bimod σ u v (Or.inl hu)]
  have hgs_comm : ∀ n φ, gs (n + 1) (hhCobdry n φ) = simpCobdry P n (gs n φ) := by
    intro n φ
    funext σ
    simp only [gs, hhCobdry, hhCobdryEval, simpCobdry]
    have hleft : incMul P (incBasis P (σ.verts ⟨0, Nat.zero_lt_succ (n + 1)⟩)
        (σ.verts ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩))
        (φ.eval (nerveFace P n ⟨0, Nat.zero_lt_succ (n + 1)⟩ σ))
        (σ.verts ⟨0, Nat.zero_lt_succ (n + 1)⟩) (σ.verts ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) =
        φ.eval (nerveFace P n ⟨0, Nat.zero_lt_succ (n + 1)⟩ σ)
          ((nerveFace P n ⟨0, Nat.zero_lt_succ (n + 1)⟩ σ).verts ⟨0, Nat.zero_lt_succ n⟩)
          ((nerveFace P n ⟨0, Nat.zero_lt_succ (n + 1)⟩ σ).verts ⟨n, Nat.lt_succ_self n⟩) := by
      simp only [incMul, incBasis]
      rw [finSumInt_single_eq (σ.verts ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩)]
      · have h01 : P.le (σ.verts ⟨0, Nat.zero_lt_succ (n + 1)⟩)
            (σ.verts ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩) = true :=
          nerveSimplex_le P (n + 1) σ ⟨0, Nat.zero_lt_succ (n + 1)⟩ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (Nat.zero_le 1)
        have h1n : P.le (σ.verts ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩)
            (σ.verts ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) = true :=
          nerveSimplex_le P (n + 1) σ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ (Nat.succ_le_succ (Nat.zero_le n))
        simp only [h01, h1n, Bool.and_self, ↓reduceIte]
        rw [nerveFace_verts_zero, nerveFace_verts_last]
        simp
      · intro y hy
        split
        · rw [if_neg (fun h => hy h.2.1), Int.zero_mul]
        · rfl
    have hright : incMul P (φ.eval (nerveFace P n ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ σ))
        (incBasis P (σ.verts ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩)
          (σ.verts ⟨n + 1, Nat.lt_succ_self (n + 1)⟩))
        (σ.verts ⟨0, Nat.zero_lt_succ (n + 1)⟩) (σ.verts ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) =
        φ.eval (nerveFace P n ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ σ)
          ((nerveFace P n ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ σ).verts ⟨0, Nat.zero_lt_succ n⟩)
          ((nerveFace P n ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ σ).verts ⟨n, Nat.lt_succ_self n⟩) := by
      simp only [incMul, incBasis]
      rw [finSumInt_single_eq (σ.verts ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩)]
      · have h0n : P.le (σ.verts ⟨0, Nat.zero_lt_succ (n + 1)⟩)
            (σ.verts ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩) = true :=
          nerveSimplex_le P (n + 1) σ ⟨0, Nat.zero_lt_succ (n + 1)⟩ ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ (Nat.zero_le n)
        have hnn : P.le (σ.verts ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩)
            (σ.verts ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) = true :=
          nerveSimplex_le P (n + 1) σ ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ (Nat.le_succ n)
        simp only [h0n, hnn, Bool.and_self, ↓reduceIte]
        rw [nerveFace_verts_zero, nerveFace_verts_last]
        simp
      · intro y hy; simp [hy]
    rw [hleft, hright]
    -- Split RHS `finSumInt` over `Fin (n + 2)` into `0`, `1..n`, and `n + 1`
    have hrhs : finSumInt (fun i : Fin (n + 1 + 1) =>
        altSign i.val *
          φ.eval (nerveFace P n i σ)
            ((nerveFace P n i σ).verts ⟨0, Nat.zero_lt_succ n⟩)
            ((nerveFace P n i σ).verts ⟨n, Nat.lt_succ_self n⟩)) =
        (altSign 0 *
          φ.eval (nerveFace P n ⟨0, Nat.zero_lt_succ (n + 1)⟩ σ)
            ((nerveFace P n ⟨0, Nat.zero_lt_succ (n + 1)⟩ σ).verts ⟨0, Nat.zero_lt_succ n⟩)
            ((nerveFace P n ⟨0, Nat.zero_lt_succ (n + 1)⟩ σ).verts ⟨n, Nat.lt_succ_self n⟩) +
        finSumInt (fun k : Fin n =>
          altSign (k.val + 1) *
            φ.eval (nerveFace P n ⟨k.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ k.isLt)⟩ σ)
              ((nerveFace P n ⟨k.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ k.isLt)⟩ σ).verts ⟨0, Nat.zero_lt_succ n⟩)
              ((nerveFace P n ⟨k.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ k.isLt)⟩ σ).verts ⟨n, Nat.lt_succ_self n⟩))) +
        altSign (n + 1) *
          φ.eval (nerveFace P n ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ σ)
            ((nerveFace P n ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ σ).verts ⟨0, Nat.zero_lt_succ n⟩)
            ((nerveFace P n ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ σ).verts ⟨n, Nat.lt_succ_self n⟩) := by
      rw [finSumInt, finSumInt_succ_front]
    rw [hrhs]
    have hmid : finSumInt (fun k : Fin n =>
        altSign (k.val + 1) *
          φ.eval (nerveFace P n ⟨k.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt k.isLt)⟩ σ)
            (σ.verts ⟨0, Nat.zero_lt_succ (n + 1)⟩) (σ.verts ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)) =
        finSumInt (fun k : Fin n =>
          altSign (k.val + 1) *
            φ.eval (nerveFace P n ⟨k.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ k.isLt)⟩ σ)
              ((nerveFace P n ⟨k.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ k.isLt)⟩ σ).verts ⟨0, Nat.zero_lt_succ n⟩)
              ((nerveFace P n ⟨k.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ k.isLt)⟩ σ).verts ⟨n, Nat.lt_succ_self n⟩)) := by
      apply finSumInt_congr; intro k
      rw [nerveFace_verts_zero, nerveFace_verts_last]
      have hne : k.val ≠ n := by omega
      simp [hne]
    rw [hmid]
    simp only [altSign, Nat.zero_mod, ↓reduceIte, Int.one_mul]
  refine ⟨gs, gsInv, hhCobdry, fun _ _ _ => rfl, hgs_inv, ?_, hgs_comm, simpCobdry_sq P, ?_⟩
  · intro n f
    funext σ
    simp [gs, gsInv]
  · intro n φ
    have h0 : gs (n + 2) (hhCobdry (n + 1) (hhCobdry n φ)) = fun _ => 0 := by
      rw [hgs_comm, hgs_comm, simpCobdry_sq]
    have h1 : hhCobdry (n + 1) (hhCobdry n φ) = gsInv (n + 2) (fun _ => 0) := by
      rw [← h0, hgs_inv]
    rw [h1]
    funext σ u v
    simp only [gsInv, incZero, ite_self]

/-! ## Section 3b: `circlePoset` Cohomology -/

private def cVert (k : Fin 4) : NerveSimplex circlePoset 0 where
  verts := fun _ => k
  step_le := fun i => Fin.elim0 i

private def cEdge (a b : Fin 4) (hab : circlePoset.le a b = true) : NerveSimplex circlePoset 1 where
  verts := fun i => if i.val = 0 then a else b
  step_le := fun i => by
    have hi : i.val = 0 := by omega
    simpa [hi] using hab

private def cTri (a b c : Fin 4) (hab : circlePoset.le a b = true)
    (hbc : circlePoset.le b c = true) : NerveSimplex circlePoset 2 where
  verts := fun i => if i.val = 0 then a else if i.val = 1 then b else c
  step_le := fun i => by
    match i with
    | ⟨0, _⟩ => simpa using hab
    | ⟨1, _⟩ => simpa using hbc
    | ⟨k + 2, hk⟩ => omega

private theorem circlePoset_H0 :
    ∀ f : SimpCochain circlePoset 0,
      simpCobdry circlePoset 0 f = (fun _ => 0) ↔
      ∃ c : Int, ∀ σ : NerveSimplex circlePoset 0, f σ = c := by
  intro f
  constructor
  · intro hf
    have hedge : ∀ (a b : Fin 4) (hab : circlePoset.le a b = true),
        f (cVert b) - f (cVert a) = 0 := by
      intro a b hab
      have h0 := congrFun hf (cEdge a b hab)
      simp only [simpCobdry, finSumInt, altSign, Int.zero_add, Int.one_mul, Int.neg_one_mul] at h0
      have hf0 : nerveFace circlePoset 0 ⟨0, by decide⟩ (cEdge a b hab) = cVert b := by
        simp only [nerveFace, cEdge, cVert]; congr 1
      have hf1 : nerveFace circlePoset 0 ⟨1, by decide⟩ (cEdge a b hab) = cVert a := by
        simp only [nerveFace, cEdge, cVert]; congr 1; funext j
        simp; rfl
      rw [hf0, hf1] at h0
      simp at h0; omega
    have h02 := hedge ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
    have h12 := hedge ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
    have h03 := hedge ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide)
    refine ⟨f (cVert ⟨0, by decide⟩), fun σ => ?_⟩
    have hσ : σ = cVert (σ.verts ⟨0, by decide⟩) := by
      cases σ with | mk verts step_le =>
      simp only [cVert]; congr 1; funext j
      have hj : j = ⟨0, by decide⟩ := Fin.ext (by omega)
      rw [hj]
    rw [hσ]
    match σ.verts ⟨0, by decide⟩ with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => change f (cVert ⟨1, by decide⟩) = f (cVert ⟨0, by decide⟩); omega
    | ⟨2, _⟩ => change f (cVert ⟨2, by decide⟩) = f (cVert ⟨0, by decide⟩); omega
    | ⟨3, _⟩ => change f (cVert ⟨3, by decide⟩) = f (cVert ⟨0, by decide⟩); omega
    | ⟨k + 4, hk⟩ => exact absurd hk (by simp [circlePoset])
  · rintro ⟨c, hc⟩
    funext σ
    simp only [simpCobdry, finSumInt, altSign, hc]
    simp; omega

private theorem circlePoset_H1 :
    ∃ wind : SimpCochain circlePoset 1 → Int,
      (∀ f g, wind (fun σ => f σ + g σ) = wind f + wind g) ∧
      (∀ f : SimpCochain circlePoset 0, wind (simpCobdry circlePoset 0 f) = 0) ∧
      (∀ k : Int, ∃ ω : SimpCochain circlePoset 1,
        simpCobdry circlePoset 1 ω = (fun _ => 0) ∧ wind ω = k) ∧
      (∀ ω : SimpCochain circlePoset 1,
        simpCobdry circlePoset 1 ω = (fun _ => 0) →
        (wind ω = 0 ↔ ∃ f : SimpCochain circlePoset 0, simpCobdry circlePoset 0 f = ω)) := by
  let e02 := cEdge ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
  let e12 := cEdge ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
  let e13 := cEdge ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)
  let e03 := cEdge ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide)
  let wind : SimpCochain circlePoset 1 → Int :=
    fun ω => ω e02 - ω e12 + ω e13 - ω e03
  have hface_edge : ∀ (a b : Fin 4) (hab : circlePoset.le a b = true),
      nerveFace circlePoset 0 ⟨0, by decide⟩ (cEdge a b hab) = cVert b ∧
      nerveFace circlePoset 0 ⟨1, by decide⟩ (cEdge a b hab) = cVert a := by
    intro a b hab
    constructor
    · simp only [nerveFace, cEdge, cVert]; congr 1
    · simp only [nerveFace, cEdge, cVert]; congr 1; funext j
      simp; rfl
  have hwind_cobdry : ∀ f : SimpCochain circlePoset 0, wind (simpCobdry circlePoset 0 f) = 0 := by
    intro f
    simp only [wind, simpCobdry, finSumInt, altSign, Int.zero_add, Int.one_mul, Int.neg_one_mul]
    rw [(hface_edge _ _ _).1, (hface_edge _ _ _).2,
        (hface_edge _ _ _).1, (hface_edge _ _ _).2,
        (hface_edge _ _ _).1, (hface_edge _ _ _).2,
        (hface_edge _ _ _).1, (hface_edge _ _ _).2]
    omega
  refine ⟨wind, fun f g => by simp only [wind]; omega, hwind_cobdry, ?_, ?_⟩
  · intro k
    let ω : SimpCochain circlePoset 1 := fun σ =>
      if σ.verts ⟨0, by decide⟩ = ⟨0, by decide⟩ ∧ σ.verts ⟨1, by decide⟩ = ⟨2, by decide⟩ then k else 0
    refine ⟨ω, ?_, ?_⟩
    · funext σ
      simp only [simpCobdry, finSumInt, altSign, Int.zero_add, Int.one_mul, Int.neg_one_mul]
      have h01 := σ.step_le ⟨0, by decide⟩
      have h12 := σ.step_le ⟨1, by decide⟩
      simp only [circlePoset, decide_eq_true_eq] at h01 h12
      -- Every 2-simplex in circlePoset has v0 = v1 or v1 = v2
      have hdeg : σ.verts ⟨0, by decide⟩ = σ.verts ⟨1, by decide⟩ ∨
          σ.verts ⟨1, by decide⟩ = σ.verts ⟨2, by decide⟩ := by
        cases h01 with
        | inl h => exact Or.inl h
        | inr h1 =>
          cases h12 with
          | inl h => exact Or.inr h
          | inr h2 =>
            exfalso
            have h1' : 2 ≤ (σ.verts ⟨1, by decide⟩).val := h1.2
            have h2' : (σ.verts ⟨1, by decide⟩).val < 2 := h2.1
            omega
      cases hdeg with
      | inl h =>
        have h0 : nerveFace circlePoset 1 ⟨0, by decide⟩ σ = nerveFace circlePoset 1 ⟨1, by decide⟩ σ := by
          simp only [nerveFace]; congr 1; funext j
          match j with
          | ⟨0, _⟩ => simp; exact h.symm
          | ⟨1, _⟩ => rfl
          | ⟨m + 2, hm⟩ => omega
        have h2 : ω (nerveFace circlePoset 1 ⟨2, by decide⟩ σ) = 0 := by
          simp only [ω, nerveFace]
          have : ¬ (σ.verts ⟨0, by decide⟩ = ⟨0, by decide⟩ ∧ σ.verts ⟨1, by decide⟩ = ⟨2, by decide⟩) := by
            rintro ⟨h1, h2⟩; rw [h1, h2] at h; cases h
          exact if_neg this
        rw [h0, h2]; simp; omega
      | inr h =>
        have h1 : nerveFace circlePoset 1 ⟨1, by decide⟩ σ = nerveFace circlePoset 1 ⟨2, by decide⟩ σ := by
          simp only [nerveFace]; congr 1; funext j
          match j with
          | ⟨0, _⟩ => rfl
          | ⟨1, _⟩ => exact h.symm
          | ⟨m + 2, hm⟩ => omega
        have h0 : ω (nerveFace circlePoset 1 ⟨0, by decide⟩ σ) = 0 := by
          simp only [ω, nerveFace]
          have : ¬ (σ.verts ⟨1, by decide⟩ = ⟨0, by decide⟩ ∧ σ.verts ⟨2, by decide⟩ = ⟨2, by decide⟩) := by
            rintro ⟨h1, h2⟩; rw [h1, h2] at h; cases h
          exact if_neg this
        rw [h1, h0]; simp; omega
    · dsimp only [wind, ω, e02, e12, e13, e03, cEdge]
      rw [if_pos ⟨rfl, rfl⟩, if_neg (by decide), if_neg (by decide), if_neg (by decide)]
      omega
  · intro ω hω
    constructor
    · intro hwind
      have hdiag : ∀ a : Fin 4, ω (cEdge a a (circlePoset.le_refl a)) = 0 := by
        intro a
        have h0 := congrFun hω (cTri a a a (circlePoset.le_refl a) (circlePoset.le_refl a))
        simp only [simpCobdry, finSumInt, altSign, Int.zero_add, Int.one_mul, Int.neg_one_mul] at h0
        have hf0 : nerveFace circlePoset 1 ⟨0, by decide⟩ (cTri a a a (circlePoset.le_refl a) (circlePoset.le_refl a)) =
            cEdge a a (circlePoset.le_refl a) := by
          simp only [nerveFace, cTri, cEdge]; congr 1; funext j
          match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨m + 2, hm⟩ => omega
        have hf1 : nerveFace circlePoset 1 ⟨1, by decide⟩ (cTri a a a (circlePoset.le_refl a) (circlePoset.le_refl a)) =
            cEdge a a (circlePoset.le_refl a) := by
          simp only [nerveFace, cTri, cEdge]; congr 1; funext j
          match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨m + 2, hm⟩ => omega
        have hf2 : nerveFace circlePoset 1 ⟨2, by decide⟩ (cTri a a a (circlePoset.le_refl a) (circlePoset.le_refl a)) =
            cEdge a a (circlePoset.le_refl a) := by
          simp only [nerveFace, cTri, cEdge]; congr 1; funext j
          match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨m + 2, hm⟩ => omega
        rw [hf0, hf1, hf2] at h0
        simp at h0
        omega
      let f : SimpCochain circlePoset 0 := fun σ =>
        match (σ.verts ⟨0, by decide⟩).val with
        | 0 => 0
        | 1 => ω e02 - ω e12
        | 2 => ω e02
        | _ => ω e03
      refine ⟨f, ?_⟩
      funext σ
      have hσ : σ = cEdge (σ.verts ⟨0, by decide⟩) (σ.verts ⟨1, by decide⟩) (σ.step_le ⟨0, by decide⟩) := by
        cases σ with | mk verts step_le =>
        simp only [cEdge]; congr 1; funext j
        match j with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl
        | ⟨m + 2, hm⟩ => omega
      rw [hσ]
      simp only [simpCobdry, finSumInt, altSign, Int.zero_add]
      have hfe := hface_edge (σ.verts ⟨0, by decide⟩) (σ.verts ⟨1, by decide⟩) (σ.step_le ⟨0, by decide⟩)
      rw [hfe.1, hfe.2]
      have hmain : ∀ (a b : Fin 4) (hab : circlePoset.le a b = true),
          (if (0 : Nat) % 2 = 0 then (1 : Int) else -1) * f (cVert b) +
          (if (1 : Nat) % 2 = 0 then (1 : Int) else -1) * f (cVert a) =
          ω (cEdge a b hab) := by
        intro ⟨a, ha_lt⟩ ⟨b, hb_lt⟩ hab
        have hle' : a = b ∨ (a < 2 ∧ 2 ≤ b) := by
          simp only [circlePoset, decide_eq_true_eq, Fin.mk.injEq] at hab
          exact hab
        cases hle' with
        | inl h =>
          subst h
          rw [hdiag ⟨a, ha_lt⟩]
          simp; omega
        | inr h =>
          have hwind' : ω e02 - ω e12 + ω e13 - ω e03 = 0 := hwind
          rcases h with ⟨ha2, hb2⟩
          match a, ha_lt, ha2, b, hb_lt, hb2 with
          | 0, _, _, 2, _, _ => simp [f, cVert]; rfl
          | 0, _, _, 3, _, _ => simp [f, cVert]; rfl
          | 1, _, _, 2, _, _ => simp [f, cVert]; change ω e02 + -(ω e02 - ω e12) = ω e12; omega
          | 1, _, _, 3, _, _ => simp [f, cVert]; change ω e03 + -(ω e02 - ω e12) = ω e13; omega
      exact hmain (σ.verts ⟨0, by decide⟩) (σ.verts ⟨1, by decide⟩) (σ.step_le ⟨0, by decide⟩)
    · rintro ⟨f, rfl⟩
      exact hwind_cobdry f

/-! ## Section 4: Pillar 4 (Group Algebras `Z[G]` and `HH_1(Z[Z/2Z]) != 0`) -/

private theorem isConj_refl (G : FinGrp) (g : Fin G.card) : IsConj G g g := by
  refine ⟨G.one, ?_⟩
  have h1 : G.inv G.one = G.one := by
    have := G.one_mul (G.inv G.one)
    rw [G.mul_inv] at this
    exact this.symm
  rw [G.one_mul, h1, G.mul_one]

private theorem isConj_symm (G : FinGrp) {g h : Fin G.card} (hgh : IsConj G g h) :
    IsConj G h g := by
  obtain ⟨k, rfl⟩ := hgh
  refine ⟨G.inv k, ?_⟩
  rw [G.mul_assoc, G.mul_assoc, G.mul_inv, G.mul_one, ← G.mul_assoc, G.inv_mul, G.one_mul]

private theorem isConj_trans (G : FinGrp) {g h l : Fin G.card}
    (h1 : IsConj G g h) (h2 : IsConj G h l) : IsConj G g l := by
  obtain ⟨k1, rfl⟩ := h1
  obtain ⟨k2, rfl⟩ := h2
  refine ⟨G.mul k2 k1, ?_⟩
  have hinv : G.inv (G.mul k2 k1) = G.mul (G.inv k1) (G.inv k2) := by
    have hmul : G.mul (G.mul k2 k1) (G.mul (G.inv k1) (G.inv k2)) = G.one := by
      rw [G.mul_assoc, ← G.mul_assoc k1, G.mul_inv, G.one_mul, G.mul_inv]
    have h3 := congrArg (G.mul (G.inv (G.mul k2 k1))) hmul
    rw [← G.mul_assoc, G.inv_mul, G.one_mul, G.mul_one] at h3
    exact h3.symm
  rw [hinv, G.mul_assoc, G.mul_assoc, ← G.mul_assoc k1, ← G.mul_assoc (G.mul k1 g), ← G.mul_assoc k2]

private theorem conj_any_iff (G : FinGrp) (g x : Fin G.card) :
    (List.finRange G.card).any (fun k => decide (G.mul (G.mul k g) (G.inv k) = x)) = true ↔
      IsConj G g x := by
  simp only [List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq, IsConj]

private theorem conjClassSum_eq_of_isConj (G : FinGrp) (a : GrpAlg G) (g h : Fin G.card)
    (hgh : IsConj G g h) : conjClassSum G a g = conjClassSum G a h := by
  simp only [conjClassSum]
  apply finSumInt_congr; intro x
  have hiff : ((List.finRange G.card).any (fun k => decide (G.mul (G.mul k g) (G.inv k) = x)) = true) ↔
      ((List.finRange G.card).any (fun k => decide (G.mul (G.mul k h) (G.inv k) = x)) = true) := by
    rw [conj_any_iff, conj_any_iff]
    exact ⟨fun hx => isConj_trans G (isConj_symm G hgh) hx, fun hx => isConj_trans G hgh hx⟩
  by_cases h1 : (List.finRange G.card).any (fun k => decide (G.mul (G.mul k g) (G.inv k) = x)) = true
  · rw [if_pos h1, if_pos (hiff.mp h1)]
  · rw [if_neg h1, if_neg (fun h2 => h1 (hiff.mpr h2))]

private theorem finSumInt_bij {n : Nat} (f g : Fin n → Int) (e : Fin n → Fin n)
    (eInv : Fin n → Fin n) (hL : ∀ i, eInv (e i) = i) (hR : ∀ j, e (eInv j) = j)
    (hfg : ∀ i, f i = g (e i)) : finSumInt f = finSumInt g := by
  -- Compare via List.finRange? Even simpler: ∑_i f i = ∑_i ∑_j (if e i = j then g j else 0) = ∑_j g j!
  have h1 : finSumInt f = finSumInt (fun i => finSumInt (fun j => if j = e i then g j else 0)) := by
    apply finSumInt_congr; intro i
    rw [hfg i, finSumInt_single_eq (e i)]
    · rw [if_pos rfl]
    · intro j hj; simp [hj]
  rw [h1, finSumInt_swap]
  apply finSumInt_congr; intro j
  rw [finSumInt_single_eq (eInv j)]
  · rw [hR j, if_pos rfl]
  · intro i hi
    have hne : j ≠ e i := fun h => hi (by rw [h, hL])
    rw [if_neg hne]

private theorem conjClassSum_grpComm (G : FinGrp) (a b : GrpAlg G) (g : Fin G.card) :
    conjClassSum G (grpComm G a b) g = 0 := by
  simp only [conjClassSum, grpComm, grpMul]
  have hsplit : finSumInt (fun x : Fin G.card =>
      if (List.finRange G.card).any (fun k => decide (G.mul (G.mul k g) (G.inv k) = x)) = true then
        finSumInt (fun k => a k * b (G.mul (G.inv k) x)) -
        finSumInt (fun k => b k * a (G.mul (G.inv k) x))
      else 0) =
      finSumInt (fun x : Fin G.card =>
        if (List.finRange G.card).any (fun k => decide (G.mul (G.mul k g) (G.inv k) = x)) = true then
          finSumInt (fun k => a k * b (G.mul (G.inv k) x))
        else 0) -
      finSumInt (fun x : Fin G.card =>
        if (List.finRange G.card).any (fun k => decide (G.mul (G.mul k g) (G.inv k) = x)) = true then
          finSumInt (fun k => b k * a (G.mul (G.inv k) x))
        else 0) := by
    rw [← finSumInt_sub]
    apply finSumInt_congr; intro x
    split <;> omega
  rw [hsplit]
  have heq : finSumInt (fun x : Fin G.card =>
      if (List.finRange G.card).any (fun k => decide (G.mul (G.mul k g) (G.inv k) = x)) = true then
        finSumInt (fun k => a k * b (G.mul (G.inv k) x))
      else 0) =
      finSumInt (fun x : Fin G.card =>
        if (List.finRange G.card).any (fun k => decide (G.mul (G.mul k g) (G.inv k) = x)) = true then
          finSumInt (fun k => b k * a (G.mul (G.inv k) x))
        else 0) := by
    -- Pull the `if` inside the inner sum, swap, and reindex
    have pull : ∀ (F : Fin G.card → Fin G.card → Int),
        finSumInt (fun x : Fin G.card =>
          if (List.finRange G.card).any (fun k => decide (G.mul (G.mul k g) (G.inv k) = x)) = true then
            finSumInt (fun k => F x k)
          else 0) =
        finSumInt (fun k : Fin G.card => finSumInt (fun x : Fin G.card =>
          if (List.finRange G.card).any (fun c => decide (G.mul (G.mul c g) (G.inv c) = x)) = true then
            F x k
          else 0)) := by
      intro F
      rw [finSumInt_swap]
      apply finSumInt_congr; intro x
      by_cases hx : (List.finRange G.card).any (fun c => decide (G.mul (G.mul c g) (G.inv c) = x)) = true
      · simp [hx]
      · simp [hx, finSumInt_zero]
    rw [pull, pull]
    -- On LHS: ∑_k ∑_x [x ∈ Cl(g)] a k * b (k⁻¹ x)
    -- Reindex x ↦ y = k⁻¹ x (so x = k y), giving ∑_k ∑_y [k y ∈ Cl(g)] a k * b y
    -- On RHS: ∑_y ∑_x [x ∈ Cl(g)] b y * a (y⁻¹ x)
    -- Reindex x ↦ k = y⁻¹ x (so x = y k), giving ∑_y ∑_k [y k ∈ Cl(g)] b y * a k
    -- And k y ∈ Cl(g) ↔ y k ∈ Cl(g) since y k = k⁻¹ (k y) k!
    have hlhs : finSumInt (fun k : Fin G.card => finSumInt (fun x : Fin G.card =>
        if (List.finRange G.card).any (fun c => decide (G.mul (G.mul c g) (G.inv c) = x)) = true then
          a k * b (G.mul (G.inv k) x)
        else 0)) =
        finSumInt (fun k : Fin G.card => finSumInt (fun y : Fin G.card =>
          if (List.finRange G.card).any (fun c => decide (G.mul (G.mul c g) (G.inv c) = G.mul k y)) = true then
            a k * b y
          else 0)) := by
      apply finSumInt_congr; intro k
      refine finSumInt_bij _ _ (fun x => G.mul (G.inv k) x) (fun y => G.mul k y) ?_ ?_ ?_
      · intro x; rw [← G.mul_assoc, G.mul_inv, G.one_mul]
      · intro y; rw [← G.mul_assoc, G.inv_mul, G.one_mul]
      · intro x; rw [← G.mul_assoc, G.mul_inv, G.one_mul]
    have hrhs : finSumInt (fun y : Fin G.card => finSumInt (fun x : Fin G.card =>
        if (List.finRange G.card).any (fun c => decide (G.mul (G.mul c g) (G.inv c) = x)) = true then
          b y * a (G.mul (G.inv y) x)
        else 0)) =
        finSumInt (fun y : Fin G.card => finSumInt (fun k : Fin G.card =>
          if (List.finRange G.card).any (fun c => decide (G.mul (G.mul c g) (G.inv c) = G.mul y k)) = true then
            b y * a k
          else 0)) := by
      apply finSumInt_congr; intro y
      refine finSumInt_bij _ _ (fun x => G.mul (G.inv y) x) (fun k => G.mul y k) ?_ ?_ ?_
      · intro x; rw [← G.mul_assoc, G.mul_inv, G.one_mul]
      · intro k; rw [← G.mul_assoc, G.inv_mul, G.one_mul]
      · intro x; rw [← G.mul_assoc, G.mul_inv, G.one_mul]
    rw [hlhs, hrhs, finSumInt_swap]
    apply finSumInt_congr; intro k
    apply finSumInt_congr; intro y
    have hconj_ky : IsConj G (G.mul k y) (G.mul y k) := by
      refine ⟨G.inv k, ?_⟩
      rw [← G.mul_assoc, G.inv_mul, G.one_mul]
      congr 1
      have h := G.mul_inv (G.inv k)
      have h2 := congrArg (G.mul k) h
      rw [← G.mul_assoc, G.mul_inv, G.one_mul, G.mul_one] at h2
      exact h2
    have hiff : ((List.finRange G.card).any (fun c => decide (G.mul (G.mul c g) (G.inv c) = G.mul k y)) = true) ↔
        ((List.finRange G.card).any (fun c => decide (G.mul (G.mul c g) (G.inv c) = G.mul y k)) = true) := by
      rw [conj_any_iff, conj_any_iff]
      exact ⟨fun h => isConj_trans G h hconj_ky, fun h => isConj_trans G h (isConj_symm G hconj_ky)⟩
    by_cases h1 : (List.finRange G.card).any (fun c => decide (G.mul (G.mul c g) (G.inv c) = G.mul k y)) = true
    · rw [if_pos (hiff.mp h1), if_pos h1, Int.mul_comm]
    · rw [if_neg (fun h2 => h1 (hiff.mpr h2)), if_neg h1]
  exact Int.sub_eq_zero.mpr heq

private theorem grpListSum_conjClassSum (G : FinGrp) (pairs : List (GrpAlg G × GrpAlg G))
    (g : Fin G.card) :
    conjClassSum G (grpListSum G (pairs.map fun p => grpComm G p.1 p.2)) g = 0 := by
  induction pairs with
  | nil =>
    simp only [List.map_nil, grpListSum, conjClassSum, grpZero]
    rw [finSumInt_congr (g := fun _ => 0), finSumInt_zero]
    intro x; split <;> rfl
  | cons p ps ih =>
    simp only [List.map_cons, grpListSum, conjClassSum, grpAdd]
    have hadd : finSumInt (fun x : Fin G.card =>
        if (List.finRange G.card).any (fun k => decide (G.mul (G.mul k g) (G.inv k) = x)) = true then
          grpComm G p.1 p.2 x + grpListSum G (ps.map fun p => grpComm G p.1 p.2) x
        else 0) =
        conjClassSum G (grpComm G p.1 p.2) g +
        conjClassSum G (grpListSum G (ps.map fun p => grpComm G p.1 p.2)) g := by
      simp only [conjClassSum, ← finSumInt_add]
      apply finSumInt_congr; intro x
      split <;> omega
    rw [hadd, conjClassSum_grpComm, ih, Int.add_zero]

private theorem inGrpCommSubgrp_iff (G : FinGrp) (a : GrpAlg G) :
    InGrpCommSubgrp G a ↔ ∀ g : Fin G.card, conjClassSum G a g = 0 := by
  constructor
  · rintro ⟨pairs, rfl⟩ g
    exact grpListSum_conjClassSum G pairs g
  · intro hsum
    -- Canonical representative of each conjugacy class: first element of finRange conjugate to x
    let rep : Fin G.card → Fin G.card := fun x =>
      match (List.finRange G.card).find? (fun y =>
        (List.finRange G.card).any (fun k => decide (G.mul (G.mul k x) (G.inv k) = y))) with
      | some y => y
      | none => x
    have hrep_conj : ∀ x : Fin G.card, IsConj G x (rep x) := by
      intro x
      dsimp only [rep]
      cases hfind : (List.finRange G.card).find? (fun y =>
          (List.finRange G.card).any (fun k => decide (G.mul (G.mul k x) (G.inv k) = y))) with
      | none => exact isConj_refl G x
      | some y =>
        have hmem := List.find?_some hfind
        exact (conj_any_iff G x y).mp hmem
    have hrep_eq_of_conj : ∀ {x y : Fin G.card}, IsConj G x y → rep x = rep y := by
      intro x y hxy
      dsimp only [rep]
      have hpred : (fun z => (List.finRange G.card).any (fun k => decide (G.mul (G.mul k x) (G.inv k) = z))) =
          (fun z => (List.finRange G.card).any (fun k => decide (G.mul (G.mul k y) (G.inv k) = z))) := by
        funext z
        apply Bool.eq_iff_iff.mpr
        rw [conj_any_iff, conj_any_iff]
        exact ⟨fun h => isConj_trans G (isConj_symm G hxy) h, fun h => isConj_trans G hxy h⟩
      rw [hpred]
      cases hfind : (List.finRange G.card).find? (fun z =>
          (List.finRange G.card).any (fun k => decide (G.mul (G.mul k y) (G.inv k) = z))) with
      | some z => rfl
      | none =>
        exfalso
        have hnone := List.find?_eq_none.mp hfind y (List.mem_finRange y)
        have htrue : (List.finRange G.card).any (fun k => decide (G.mul (G.mul k y) (G.inv k) = y)) = true :=
          (conj_any_iff G y y).mpr (isConj_refl G y)
        exact hnone htrue
    -- For each x, choose k_x with k_x * (rep x) * k_x⁻¹ = x
    let mkPair : Fin G.card → GrpAlg G × GrpAlg G := fun x =>
      let k := Classical.choose (isConj_symm G (hrep_conj x))
      (fun u => if u = k then a x else 0,
       fun v => if v = G.mul (G.inv k) x then 1 else 0)
    have hcomm_x : ∀ (x z : Fin G.card),
        grpComm G (mkPair x).1 (mkPair x).2 z =
          (if z = x then a x else 0) - (if z = rep x then a x else 0) := by
      intro x z
      let k := Classical.choose (isConj_symm G (hrep_conj x))
      have hk : G.mul (G.mul k (rep x)) (G.inv k) = x :=
        Classical.choose_spec (isConj_symm G (hrep_conj x))
      have hkx : G.mul (G.inv k) x = G.mul (rep x) (G.inv k) := by
        have h0 := congrArg (G.mul (G.inv k)) hk.symm
        rwa [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul] at h0
      simp only [grpComm, grpMul, mkPair]
      have h1 : finSumInt (fun g =>
          (if g = k then a x else 0) * (if G.mul (G.inv g) z = G.mul (G.inv k) x then (1 : Int) else 0)) =
          if z = x then a x else 0 := by
        rw [finSumInt_single_eq k]
        · have hiff : G.mul (G.inv k) z = G.mul (G.inv k) x ↔ z = x := by
            constructor
            · intro h
              have := congrArg (G.mul k) h
              rwa [← G.mul_assoc, ← G.mul_assoc, G.mul_inv, G.one_mul, G.one_mul] at this
            · intro h; rw [h]
          by_cases hzx : z = x
          · rw [if_pos rfl, if_pos (hiff.mpr hzx), if_pos hzx, Int.mul_one]
          · rw [if_pos rfl, if_neg (fun h => hzx (hiff.mp h)), if_neg hzx, Int.mul_zero]
        · intro g hg; simp [hg]
      have h2 : finSumInt (fun g =>
          (if g = G.mul (G.inv k) x then (1 : Int) else 0) * (if G.mul (G.inv g) z = k then a x else 0)) =
          if z = rep x then a x else 0 := by
        rw [finSumInt_single_eq (G.mul (G.inv k) x)]
        · have hiff : G.mul (G.inv (G.mul (G.inv k) x)) z = k ↔ z = rep x := by
            constructor
            · intro h
              have h3 := congrArg (G.mul (G.mul (G.inv k) x)) h
              rw [← G.mul_assoc, G.mul_inv, G.one_mul] at h3
              rw [hkx, G.mul_assoc, G.inv_mul, G.mul_one] at h3
              exact h3
            · intro h
              rw [h]
              have h4 : G.mul (G.mul (G.inv k) x) k = rep x := by
                rw [hkx, G.mul_assoc, G.inv_mul, G.mul_one]
              rw [← h4, ← G.mul_assoc, G.inv_mul, G.one_mul]
          by_cases hzr : z = rep x
          · rw [if_pos rfl, if_pos (hiff.mpr hzr), if_pos hzr, Int.one_mul]
          · rw [if_pos rfl, if_neg (fun h => hzr (hiff.mp h)), if_neg hzr, Int.mul_zero]
        · intro g hg; simp [hg]
      rw [h1, h2]
    refine ⟨(List.finRange G.card).map mkPair, ?_⟩
    -- Compare list sum with finSumInt
    have hlist_eq_finSum : ∀ (n : Nat) (F : Fin n → Int),
        ((List.finRange n).map F).foldr (· + ·) 0 = finSumInt F := by
      intro n F
      induction n with
      | zero => rfl
      | succ n ih =>
        have hfr : List.finRange (n + 1) =
            (List.finRange n).map (fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ++
              [⟨n, Nat.lt_succ_self n⟩] := by
          apply List.ext_getElem
          · simp
          · intro i h1 h2
            by_cases hi : i < n
            · rw [List.getElem_append_left (by simp [hi])]
              simp
            · have hin : i = n := by simp at h1; omega
              subst hin
              rw [List.getElem_append_right (by simp)]
              simp
        have hfoldr_add : ∀ (L1 L2 : List Int),
            (L1 ++ L2).foldr (· + ·) 0 = L1.foldr (· + ·) 0 + L2.foldr (· + ·) 0 := by
          intro L1 L2
          induction L1 with
          | nil => simp
          | cons x xs ihl => simp [ihl]; omega
        rw [hfr, List.map_append, hfoldr_add, List.map_map]
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Int.add_zero, finSumInt]
        have hcomp : (F ∘ fun i : Fin n => (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1))) =
            fun i : Fin n => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := rfl
        rw [hcomp, ih (fun i : Fin n => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    have hsum_map : ∀ (L : List (GrpAlg G × GrpAlg G)) (z : Fin G.card),
        grpListSum G (L.map fun p => grpComm G p.1 p.2) z =
          (L.map fun p => grpComm G p.1 p.2 z).foldr (· + ·) 0 := by
      intro L z
      induction L with
      | nil => rfl
      | cons p ps ih =>
        simp only [List.map_cons, grpListSum, grpAdd, List.foldr_cons]
        rw [ih]
    funext z
    symm
    rw [hsum_map, List.map_map, hlist_eq_finSum]
    change finSumInt (fun x => grpComm G (mkPair x).1 (mkPair x).2 z) = a z
    rw [finSumInt_congr (fun x => hcomm_x x z), finSumInt_sub]
    have hfirst : finSumInt (fun x : Fin G.card => if z = x then a x else 0) = a z := by
      rw [finSumInt_single_eq z]
      · simp
      · intro x hx; have hzx : z ≠ x := fun h => hx h.symm; simp [hzx]
    have hsecond : finSumInt (fun x : Fin G.card => if z = rep x then a x else 0) = 0 := by
      by_cases hzr : z = rep z
      · have hcongr : finSumInt (fun x : Fin G.card => if z = rep x then a x else 0) =
            conjClassSum G a z := by
          simp only [conjClassSum]
          apply finSumInt_congr; intro x
          have hiff : (z = rep x) ↔
              ((List.finRange G.card).any (fun k => decide (G.mul (G.mul k z) (G.inv k) = x)) = true) := by
            rw [conj_any_iff]
            constructor
            · intro h
              rw [h]
              exact isConj_symm G (hrep_conj x)
            · intro h
              rw [hzr, hrep_eq_of_conj h]
          by_cases h1 : z = rep x
          · rw [if_pos h1, if_pos (hiff.mp h1)]
          · rw [if_neg h1, if_neg (fun h2 => h1 (hiff.mpr h2))]
        rw [hcongr, hsum z]
      · rw [finSumInt_congr (g := fun _ => 0), finSumInt_zero]
        intro x
        have hne : z ≠ rep x := by
          intro h
          have hcz : IsConj G x z := h ▸ hrep_conj x
          have hre : rep x = rep z := hrep_eq_of_conj hcz
          exact hzr (h.trans hre)
        simp [hne]
    rw [hfirst, hsecond, Int.sub_zero]

private theorem z2_bdry_sq (β : Fin z2Grp.card → Fin z2Grp.card → Fin z2Grp.card → Int) :
    grpHHBdry0 z2Grp (grpHHBdry1 z2Grp β) = fun _ => 0 := by
  funext x
  match x with
  | ⟨0, _⟩ => simp [grpHHBdry0, grpHHBdry1, finSumInt, z2Grp]
  | ⟨1, _⟩ => simp [grpHHBdry0, grpHHBdry1, finSumInt, z2Grp]; omega
  | ⟨k + 2, hk⟩ => exact absurd hk (by simp [z2Grp])

private theorem z2_hh1_ne_zero :
    ∃ z : Fin z2Grp.card → Fin z2Grp.card → Int,
      grpHHBdry0 z2Grp z = (fun _ => 0) ∧
      ∀ β : Fin z2Grp.card → Fin z2Grp.card → Fin z2Grp.card → Int,
        grpHHBdry1 z2Grp β ≠ z := by
  let z : Fin z2Grp.card → Fin z2Grp.card → Int :=
    fun x y => if x.val = 1 ∧ y.val = 1 then 1 else 0
  refine ⟨z, ?_, ?_⟩
  · funext x
    match x with
    | ⟨0, _⟩ => simp [grpHHBdry0, finSumInt, z2Grp, z]
    | ⟨1, _⟩ => simp [grpHHBdry0, finSumInt, z2Grp, z]
    | ⟨k + 2, hk⟩ => exact absurd hk (by simp [z2Grp])
  · intro β hβ
    have h11 := congrFun (congrFun hβ ⟨1, by decide⟩) ⟨1, by decide⟩
    simp [grpHHBdry1, finSumInt, z2Grp, z] at h11
    omega

end OMA.Mo164197

theorem OMA.solution : type_of% @OMA.S_mo_164197.main := by
  refine ⟨?_, OMA.Mo164197.pillar2, OMA.Mo164197.pillar3_gs,
    ⟨OMA.Mo164197.circlePoset_H0, OMA.Mo164197.circlePoset_H1⟩,
    ⟨?_, OMA.Mo164197.z2_bdry_sq, OMA.Mo164197.z2_hh1_ne_zero⟩⟩
  · intro P
    refine ⟨OMA.Mo164197.isIncElem_incOne P,
      OMA.Mo164197.isIncElem_incMul P,
      fun f hf => ⟨OMA.Mo164197.incMul_one_left P f hf, OMA.Mo164197.incMul_one_right P f hf⟩,
      OMA.Mo164197.incMul_assoc P,
      OMA.Mo164197.inIncCommSubgrp_iff P,
      fun d => ⟨fun x y => if x = y then d x else 0,
        fun x y hxy => by
          dsimp only
          split
          · next h => subst h; rw [P.le_refl] at hxy; cases hxy
          · rfl,
        by funext x; simp [OMA.S_mo_164197.incDiag]⟩⟩
  · intro G
    exact ⟨OMA.Mo164197.conjClassSum_eq_of_isConj G, OMA.Mo164197.inGrpCommSubgrp_iff G⟩
