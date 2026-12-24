import OMAStatements.S_mo_223315

open OMA.S_mo_223315

/-! ### Part 1: Uniqueness of Exact Growth Degree & Exact Growth of ℤ^k -/

private theorem list_nodup_length_le {G : Type} [DecidableEq G] :
    ∀ (L U : List G), L.Nodup → (∀ x ∈ L, x ∈ U) → L.length ≤ U.length
  | [], _, _, _ => Nat.zero_le _
  | a :: tl, U, hnd, hsub => by
      have ha : a ∈ U := hsub a (List.mem_cons_self ..)
      have hnd_tl : tl.Nodup := (List.nodup_cons.mp hnd).2
      have ha_not_tl : a ∉ tl := (List.nodup_cons.mp hnd).1
      have hsub_erase : ∀ x ∈ tl, x ∈ U.erase a := by
        intro x hx
        have hne : x ≠ a := fun h => ha_not_tl (h ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
      have ih := list_nodup_length_le tl (U.erase a) hnd_tl hsub_erase
      have herase : (U.erase a).length + 1 = U.length := by
        rw [List.length_erase_of_mem ha]
        have hpos : 0 < U.length := List.length_pos_of_mem ha
        omega
      simp only [List.length_cons]
      omega

private theorem nat_pow_mono_exp {s : Nat} (hs : s ≥ 1) :
    ∀ {a b : Nat}, a ≤ b → s ^ a ≤ s ^ b := by
  intro a b hab
  induction b with
  | zero =>
      have : a = 0 := by omega
      subst this; exact Nat.le_refl _
  | succ b ih =>
      by_cases h : a ≤ b
      · have h1 := ih h
        have h2 : s ^ b ≤ s ^ b * s := Nat.le_mul_of_pos_right (s ^ b) hs
        rw [Nat.pow_succ]
        exact Nat.le_trans h1 h2
      · have : a = b + 1 := by omega
        subst this; exact Nat.le_refl _

private theorem nat_pow_pos {s : Nat} (hs : s ≥ 1) : ∀ d : Nat, s ^ d ≥ 1
  | 0 => by simp
  | d + 1 => by
      rw [Nat.pow_succ]
      have ih := nat_pow_pos hs d
      exact Nat.mul_pos ih hs

private theorem growth_le_of_exact {G : Type} [DecidableEq G]
    (gr : GroupData G) (S : List G) {d₁ d₂ : Nat}
    (h1 : HasPolyGrowthUpper gr S d₁) (h2 : HasPolyGrowthLower gr S d₂) : d₂ ≤ d₁ := by
  rcases h1 with ⟨a₁, ha₁, hU⟩
  rcases h2 with ⟨c₂, hc₂, hL⟩
  by_cases hle : d₂ ≤ d₁
  · exact hle
  · exfalso
    have hlt : d₁ + 1 ≤ d₂ := by omega
    let s : Nat := a₁ * c₂ + 1
    have hs : s ≥ 1 := by omega
    rcases hU s hs with ⟨U, hUlen, hUcov⟩
    rcases hL s hs with ⟨L, hLlen, hLnd, hLball⟩
    have hsub : ∀ x ∈ L, x ∈ U := fun x hx => hUcov x (hLball x hx)
    have hlen_le : L.length ≤ U.length := list_nodup_length_le L U hLnd hsub
    have h1_bound : s ^ d₂ ≤ (a₁ * c₂) * s ^ d₁ := by
      have step1 : s ^ d₂ ≤ U.length * c₂ :=
        Nat.le_trans hLlen (Nat.mul_le_mul_right c₂ hlen_le)
      have step2 : U.length * c₂ ≤ (a₁ * s ^ d₁) * c₂ :=
        Nat.mul_le_mul_right c₂ hUlen
      have step3 : (a₁ * s ^ d₁) * c₂ = (a₁ * c₂) * s ^ d₁ := by
        rw [Nat.mul_assoc, Nat.mul_comm (s ^ d₁) c₂, ← Nat.mul_assoc]
      omega
    have h2_bound : s ^ (d₁ + 1) ≤ s ^ d₂ := nat_pow_mono_exp hs hlt
    have hpow_pos : s ^ d₁ ≥ 1 := nat_pow_pos hs d₁
    have hstep : s ^ (d₁ + 1) = (a₁ * c₂) * s ^ d₁ + s ^ d₁ := by
      rw [Nat.pow_succ, Nat.mul_comm (s ^ d₁) s]
      show (a₁ * c₂ + 1) * s ^ d₁ = (a₁ * c₂) * s ^ d₁ + s ^ d₁
      rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem exact_growth_unique (G : Type) [DecidableEq G]
    (gr : GroupData G) (S : List G) (d₁ d₂ : Nat)
    (h1 : HasExactGrowthDeg gr S d₁) (h2 : HasExactGrowthDeg gr S d₂) : d₁ = d₂ :=
  Nat.le_antisymm (growth_le_of_exact gr S h2.1 h1.2) (growth_le_of_exact gr S h1.1 h2.2)

private theorem powG_intVec (k : Nat) (v : Fin k → Int) :
    ∀ r : Nat, ∀ i : Fin k, powG (intVecGroup k) v r i = (r : Int) * v i
  | 0, i => by simp [powG, intVecGroup]
  | r + 1, i => by
      change powG (intVecGroup k) v r i + v i = ((r + 1 : Nat) : Int) * v i
      rw [powG_intVec k v r i]
      have hcast : ((r + 1 : Nat) : Int) = (r : Int) + 1 := Int.natCast_succ r
      rw [hcast, Int.add_mul, Int.one_mul]

private theorem intVec_pow_eq_zero (k : Nat) (v : Fin k → Int) (r : Nat) (hr : r ≥ 1)
    (hpow : powG (intVecGroup k) v r = (intVecGroup k).one) : v = (intVecGroup k).one := by
  funext i
  have hi : powG (intVecGroup k) v r i = 0 := congrFun hpow i
  rw [powG_intVec k v r i] at hi
  have hrpos : (r : Int) ≠ 0 := by omega
  rcases Int.mul_eq_zero.mp hi with h1 | h2
  · exact absurd h1 hrpos
  · exact h2

private theorem intVec_torsionFree (k : Nat) : IsTorsionFree (intVecGroup k) :=
  fun v hv r hr hpow => hv (intVec_pow_eq_zero k v r hr hpow)

private theorem intVec_abelian (k : Nat) : IsAbelian (intVecGroup k) := by
  intro a b
  funext i
  exact Int.add_comm (a i) (b i)

private def consVec {k : Nat} (c : Int) (v : Fin k → Int) : Fin (k + 1) → Int :=
  fun i => if h : i.val = 0 then c else v ⟨i.val - 1, by omega⟩

private theorem consVec_zero {k : Nat} (c : Int) (v : Fin k → Int) :
    consVec c v ⟨0, Nat.zero_lt_succ k⟩ = c := by
  simp [consVec]

private theorem consVec_succ {k : Nat} (c : Int) (v : Fin k → Int) (i : Fin k) :
    consVec c v i.succ = v i := by
  simp [consVec, Fin.succ]

private theorem consVec_inj {k : Nat} {c₁ c₂ : Int} {v₁ v₂ : Fin k → Int}
    (h : consVec c₁ v₁ = consVec c₂ v₂) : c₁ = c₂ ∧ v₁ = v₂ := by
  constructor
  · have h0 := congrFun h ⟨0, Nat.zero_lt_succ k⟩
    simp [consVec] at h0
    exact h0
  · funext i
    have hi := congrFun h i.succ
    simp [consVec, Fin.succ] at hi
    exact hi

private theorem eta_consVec {k : Nat} (v : Fin (k + 1) → Int) :
    consVec (v ⟨0, Nat.zero_lt_succ k⟩) (fun i => v i.succ) = v := by
  funext j
  by_cases h : j.val = 0
  · have hj : j = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext h
    subst hj; simp [consVec]
  · simp only [consVec, dif_neg h]
    congr 1
    apply Fin.ext
    simp [Fin.succ]
    omega

private def intRange : Nat → List Int
  | 0 => [0]
  | s + 1 => ((s + 1 : Nat) : Int) :: (-((s + 1 : Nat) : Int)) :: intRange s

private theorem intRange_length : ∀ s : Nat, (intRange s).length = 2 * s + 1
  | 0 => rfl
  | s + 1 => by
      simp only [intRange, List.length_cons]
      rw [intRange_length s]
      omega

private theorem mem_intRange :
    ∀ (s : Nat) (x : Int), -(s : Int) ≤ x → x ≤ (s : Int) → x ∈ intRange s
  | 0, x, h1, h2 => by
      have : x = 0 := by omega
      subst this; simp [intRange]
  | s + 1, x, h1, h2 => by
      by_cases hp : x = ((s + 1 : Nat) : Int)
      · subst hp; simp [intRange]
      · by_cases hn : x = -((s + 1 : Nat) : Int)
        · subst hn; simp [intRange]
        · simp only [intRange, List.mem_cons]
          right; right
          exact mem_intRange s x (by omega) (by omega)

private def boxVecs : (k : Nat) → (s : Nat) → List (Fin k → Int)
  | 0, _ => [fun i => Fin.elim0 i]
  | k + 1, s => (intRange s).flatMap (fun c => (boxVecs k s).map (consVec c))

private theorem flatMap_map_length {α β γ : Type} (xs : List α) (ys : List β) (f : α → β → γ) :
    (xs.flatMap (fun a => ys.map (f a))).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem boxVecs_length : ∀ (k s : Nat), (boxVecs k s).length = (2 * s + 1) ^ k
  | 0, _ => rfl
  | k + 1, s => by
      simp only [boxVecs]
      rw [flatMap_map_length, intRange_length, boxVecs_length k s, Nat.pow_succ, Nat.mul_comm]

private theorem mem_boxVecs :
    ∀ (k s : Nat) (v : Fin k → Int),
      (∀ i : Fin k, -(s : Int) ≤ v i ∧ v i ≤ (s : Int)) → v ∈ boxVecs k s
  | 0, _, v, _ => by
      simp only [boxVecs, List.mem_singleton]
      funext i; exact Fin.elim0 i
  | k + 1, s, v, hb => by
      rw [← eta_consVec v]
      simp only [boxVecs, List.mem_flatMap, List.mem_map]
      refine ⟨v ⟨0, Nat.zero_lt_succ k⟩, ?_, fun i => v i.succ, ?_, rfl⟩
      · have h0 := hb ⟨0, Nat.zero_lt_succ k⟩
        exact mem_intRange s _ h0.1 h0.2
      · exact mem_boxVecs k s (fun i => v i.succ) (fun i => hb i.succ)

private theorem mem_stdGenZ_bound {k : Nat} {x : Fin k → Int} (hx : x ∈ stdGenZ k) :
    ∀ i : Fin k, -1 ≤ x i ∧ x i ≤ 1 := by
  simp only [stdGenZ, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ⟨j, _, h | h⟩
  · subst h; intro i; simp only [stdBasisVec]; split <;> omega
  · subst h; intro i; simp only [stdBasisVec]; split <;> omega

private theorem wordEval_intVec_bound (k : Nat) :
    ∀ (w : List (Fin k → Int)), (∀ x ∈ w, x ∈ stdGenZ k) →
      ∀ i : Fin k, -(w.length : Int) ≤ wordEval (intVecGroup k) w i ∧
                    wordEval (intVecGroup k) w i ≤ (w.length : Int)
  | [], _, i => by simp [wordEval, intVecGroup]
  | x :: xs, hw, i => by
      have hx := mem_stdGenZ_bound (hw x (List.mem_cons_self ..)) i
      have hxs := wordEval_intVec_bound k xs (fun y hy => hw y (List.mem_cons_of_mem x hy)) i
      change -(((xs.length + 1 : Nat) : Int)) ≤ x i + wordEval (intVecGroup k) xs i ∧
             x i + wordEval (intVecGroup k) xs i ≤ ((xs.length + 1 : Nat) : Int)
      omega

private theorem nat_pow_le_pow_left {a b : Nat} (h : a ≤ b) : ∀ k : Nat, a ^ k ≤ b ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => by
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.mul_le_mul (nat_pow_le_pow_left h k) h

private theorem nat_mul_pow (a b : Nat) : ∀ k : Nat, (a * b) ^ k = a ^ k * b ^ k
  | 0 => rfl
  | k + 1 => by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, nat_mul_pow a b k]
      rw [Nat.mul_assoc, ← Nat.mul_assoc (b ^ k) a b, Nat.mul_comm (b ^ k) a,
          Nat.mul_assoc, ← Nat.mul_assoc]

private theorem intVec_polyUpper (k : Nat) :
    HasPolyGrowthUpper (intVecGroup k) (stdGenZ k) k := by
  refine ⟨3 ^ k, nat_pow_pos (by omega) k, fun s hs => ?_⟩
  refine ⟨boxVecs k s, ?_, ?_⟩
  · rw [boxVecs_length, ← nat_mul_pow 3 s k]
    exact nat_pow_le_pow_left (by omega) k
  · intro v ⟨w, hwlen, hwin, hweval⟩
    subst hweval
    apply mem_boxVecs k s
    intro i
    have hb := wordEval_intVec_bound k w hwin i
    omega

private def natRange : Nat → List Int
  | 0 => [0]
  | m + 1 => ((m + 1 : Nat) : Int) :: natRange m

private theorem natRange_length : ∀ m : Nat, (natRange m).length = m + 1
  | 0 => rfl
  | m + 1 => by simp [natRange, natRange_length m]

private theorem mem_natRange_bounds :
    ∀ (m : Nat) (x : Int), x ∈ natRange m → 0 ≤ x ∧ x ≤ (m : Int)
  | 0, x, hx => by simp [natRange] at hx; subst hx; omega
  | m + 1, x, hx => by
      simp only [natRange, List.mem_cons] at hx
      rcases hx with rfl | htl
      · omega
      · have hb := mem_natRange_bounds m x htl
        omega

private theorem natRange_nodup : ∀ m : Nat, (natRange m).Nodup
  | 0 => by simp [natRange]
  | m + 1 => by
      simp only [natRange, List.nodup_cons]
      refine ⟨?_, natRange_nodup m⟩
      intro hmem
      have hb := mem_natRange_bounds m _ hmem
      omega

private theorem nodup_map_inj {α β : Type} {f : α → β} (hf : ∀ x y, f x = f y → x = y) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: tl, hnd => by
      simp only [List.map_cons, List.nodup_cons]
      have ⟨ha, htl⟩ := List.nodup_cons.mp hnd
      refine ⟨?_, nodup_map_inj hf htl⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨b, hb, hfab⟩
      exact ha (hf b a hfab ▸ hb)

private theorem nodup_append_disjoint {α : Type} :
    ∀ {xs ys : List α}, xs.Nodup → ys.Nodup → (∀ x ∈ xs, x ∉ ys) → (xs ++ ys).Nodup
  | [], _, _, hy, _ => hy
  | a :: tl, ys, hx, hy, hdisj => by
      have ⟨ha, htl⟩ := List.nodup_cons.mp hx
      simp only [List.cons_append, List.nodup_cons]
      refine ⟨?_, nodup_append_disjoint htl hy (fun x hx' => hdisj x (List.mem_cons_of_mem a hx'))⟩
      intro hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · exact ha h1
      · exact hdisj a (List.mem_cons_self ..) h2

private theorem nodup_flatMap_consVec {k : Nat} {ys : List (Fin k → Int)} (hy : ys.Nodup) :
    ∀ {xs : List Int}, xs.Nodup →
      (xs.flatMap (fun c => ys.map (consVec c))).Nodup
  | [], _ => List.nodup_nil
  | c :: tl, hnd => by
      have ⟨hc, htl⟩ := List.nodup_cons.mp hnd
      simp only [List.flatMap_cons]
      apply nodup_append_disjoint
      · exact nodup_map_inj (fun _ _ h => (consVec_inj h).2) hy
      · exact nodup_flatMap_consVec hy htl
      · intro v hv hmem
        rcases List.mem_map.mp hv with ⟨w1, _, rfl⟩
        rcases List.mem_flatMap.mp hmem with ⟨c', hc', hmem'⟩
        rcases List.mem_map.mp hmem' with ⟨w2, _, heq⟩
        have hcc' := (consVec_inj heq).1
        exact hc (hcc' ▸ hc')

private def posBoxVecs : (k : Nat) → (m : Nat) → List (Fin k → Int)
  | 0, _ => [fun i => Fin.elim0 i]
  | k + 1, m => (natRange m).flatMap (fun c => (posBoxVecs k m).map (consVec c))

private theorem posBoxVecs_length : ∀ (k m : Nat), (posBoxVecs k m).length = (m + 1) ^ k
  | 0, _ => rfl
  | k + 1, m => by
      simp only [posBoxVecs]
      rw [flatMap_map_length, natRange_length, posBoxVecs_length k m, Nat.pow_succ, Nat.mul_comm]

private theorem posBoxVecs_nodup : ∀ (k m : Nat), (posBoxVecs k m).Nodup
  | 0, _ => by simp [posBoxVecs]
  | k + 1, m => nodup_flatMap_consVec (posBoxVecs_nodup k m) (natRange_nodup m)

private theorem mem_posBoxVecs_bounds :
    ∀ (k m : Nat) (v : Fin k → Int), v ∈ posBoxVecs k m →
      ∀ i : Fin k, 0 ≤ v i ∧ v i ≤ (m : Int)
  | 0, _, _, _, i => Fin.elim0 i
  | k + 1, m, v, hv, j => by
      simp only [posBoxVecs, List.mem_flatMap, List.mem_map] at hv
      rcases hv with ⟨c, hc, w, hw, rfl⟩
      by_cases hj : j.val = 0
      · have hj0 : j = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hj
        subst hj0
        rw [consVec_zero]
        exact mem_natRange_bounds m c hc
      · have hjs : j = Fin.succ ⟨j.val - 1, by omega⟩ := by
          apply Fin.ext; simp [Fin.succ]; omega
        rw [hjs, consVec_succ]
        exact mem_posBoxVecs_bounds k m w hw ⟨j.val - 1, by omega⟩

private theorem wordEval_append {G : Type} (gr : GroupData G) :
    ∀ (w₁ w₂ : List G), wordEval gr (w₁ ++ w₂) = gr.mul (wordEval gr w₁) (wordEval gr w₂)
  | [], w₂ => by simp [wordEval, gr.one_mul]
  | x :: xs, w₂ => by
      simp only [List.cons_append, wordEval]
      rw [wordEval_append gr xs w₂, gr.mul_assoc]

private theorem mem_stdGenZ_pos (k : Nat) (i : Fin k) :
    stdBasisVec k i 1 ∈ stdGenZ k := by
  simp only [stdGenZ, List.mem_flatMap, List.mem_cons]
  exact ⟨i, List.mem_finRange i, Or.inl rfl⟩

private theorem replicate_basis_eval (k : Nat) (i : Fin k) :
    ∀ (n : Nat), wordEval (intVecGroup k) (List.replicate n (stdBasisVec k i 1)) =
      stdBasisVec k i (n : Int)
  | 0 => by
      funext j
      simp [List.replicate, wordEval, intVecGroup, stdBasisVec]
  | n + 1 => by
      simp only [List.replicate_succ, wordEval]
      rw [replicate_basis_eval k i n]
      funext j
      simp only [intVecGroup, stdBasisVec]
      split
      · have hcast : ((n + 1 : Nat) : Int) = 1 + (n : Int) := by omega
        exact hcast.symm
      · rfl

private theorem lift_word_succ {k : Nat} :
    ∀ (w : List (Fin k → Int)), (∀ x ∈ w, x ∈ stdGenZ k) →
      ∃ w' : List (Fin (k + 1) → Int),
        w'.length = w.length ∧
        (∀ y ∈ w', y ∈ stdGenZ (k + 1)) ∧
        wordEval (intVecGroup (k + 1)) w' = consVec 0 (wordEval (intVecGroup k) w)
  | [], _ => by
      refine ⟨[], rfl, (fun _ h => nomatch h), ?_⟩
      funext j
      by_cases hj : j.val = 0
      · have hj0 : j = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hj
        subst hj0; simp [wordEval, intVecGroup, consVec]
      · simp [wordEval, intVecGroup, consVec, dif_neg hj]
  | x :: xs, hw => by
      have hx := hw x (List.mem_cons_self ..)
      have ⟨w', hw'len, hw'in, hw'eval⟩ :=
        lift_word_succ xs (fun y hy => hw y (List.mem_cons_of_mem x hy))
      simp only [stdGenZ, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with ⟨i, _, h | h⟩
      · subst h
        refine ⟨stdBasisVec (k + 1) i.succ 1 :: w', by simp [hw'len], ?_, ?_⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | htl
          · exact mem_stdGenZ_pos (k + 1) i.succ
          · exact hw'in y htl
        · simp only [wordEval]
          rw [hw'eval]
          funext j
          by_cases hj : j.val = 0
          · have hj0 : j = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hj
            subst hj0
            simp [intVecGroup, stdBasisVec, consVec, Fin.succ]
          · have hjs : j = Fin.succ ⟨j.val - 1, by omega⟩ := by
              apply Fin.ext; simp [Fin.succ]; omega
            rw [hjs]
            change stdBasisVec (k + 1) i.succ 1 (Fin.succ ⟨j.val - 1, by omega⟩) +
                consVec 0 (wordEval (intVecGroup k) xs) (Fin.succ ⟨j.val - 1, by omega⟩) =
              consVec 0 (fun t => stdBasisVec k i 1 t + wordEval (intVecGroup k) xs t)
                (Fin.succ ⟨j.val - 1, by omega⟩)
            rw [consVec_succ, consVec_succ]
            simp only [stdBasisVec]
            by_cases heq : (⟨j.val - 1, by omega⟩ : Fin k) = i
            · rw [heq, if_pos rfl, if_pos rfl]
            · have hne : Fin.succ ⟨j.val - 1, by omega⟩ ≠ i.succ := fun h => heq (Fin.succ_inj.mp h)
              rw [if_neg hne, if_neg heq]
      · subst h
        refine ⟨stdBasisVec (k + 1) i.succ (-1) :: w', by simp [hw'len], ?_, ?_⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | htl
          · simp only [stdGenZ, List.mem_flatMap, List.mem_cons]
            exact ⟨i.succ, List.mem_finRange i.succ, Or.inr (Or.inl rfl)⟩
          · exact hw'in y htl
        · simp only [wordEval]
          rw [hw'eval]
          funext j
          by_cases hj : j.val = 0
          · have hj0 : j = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hj
            subst hj0
            simp [intVecGroup, stdBasisVec, consVec, Fin.succ]
          · have hjs : j = Fin.succ ⟨j.val - 1, by omega⟩ := by
              apply Fin.ext; simp [Fin.succ]; omega
            rw [hjs]
            change stdBasisVec (k + 1) i.succ (-1) (Fin.succ ⟨j.val - 1, by omega⟩) +
                consVec 0 (wordEval (intVecGroup k) xs) (Fin.succ ⟨j.val - 1, by omega⟩) =
              consVec 0 (fun t => stdBasisVec k i (-1) t + wordEval (intVecGroup k) xs t)
                (Fin.succ ⟨j.val - 1, by omega⟩)
            rw [consVec_succ, consVec_succ]
            simp only [stdBasisVec]
            by_cases heq : (⟨j.val - 1, by omega⟩ : Fin k) = i
            · rw [heq, if_pos rfl, if_pos rfl]
            · have hne : Fin.succ ⟨j.val - 1, by omega⟩ ≠ i.succ := fun h => heq (Fin.succ_inj.mp h)
              rw [if_neg hne, if_neg heq]

private theorem posBox_in_wordBall :
    ∀ (k m : Nat) (v : Fin k → Int),
      (∀ i : Fin k, 0 ≤ v i ∧ v i ≤ (m : Int)) →
      InWordBall (intVecGroup k) (stdGenZ k) (k * m) v
  | 0, _, v, _ => by
      refine ⟨[], by simp, (fun _ h => nomatch h), ?_⟩
      funext i; exact Fin.elim0 i
  | k + 1, m, v, hb => by
      have htail : InWordBall (intVecGroup k) (stdGenZ k) (k * m) (fun i => v i.succ) :=
        posBox_in_wordBall k m (fun i => v i.succ) (fun i => hb i.succ)
      rcases htail with ⟨w, hwlen, hwin, hweval⟩
      rcases lift_word_succ w hwin with ⟨w', hw'len, hw'in, hw'eval⟩
      have h0 := hb ⟨0, Nat.zero_lt_succ k⟩
      let n0 : Nat := (v ⟨0, Nat.zero_lt_succ k⟩).toNat
      have hn0_cast : (n0 : Int) = v ⟨0, Nat.zero_lt_succ k⟩ := Int.toNat_of_nonneg h0.1
      have hn0_le : n0 ≤ m := by omega
      let w0 := List.replicate n0 (stdBasisVec (k + 1) ⟨0, Nat.zero_lt_succ k⟩ 1)
      refine ⟨w0 ++ w', ?_, ?_, ?_⟩
      · simp only [w0, List.length_append, List.length_replicate, hw'len]
        have : (k + 1) * m = m + k * m := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        omega
      · intro y hy
        rcases List.mem_append.mp hy with h1 | h2
        · have hy0 := List.eq_of_mem_replicate h1
          subst hy0
          exact mem_stdGenZ_pos (k + 1) ⟨0, Nat.zero_lt_succ k⟩
        · exact hw'in y h2
      · rw [wordEval_append, replicate_basis_eval, hw'eval, hweval, hn0_cast]
        funext j
        by_cases hj : j.val = 0
        · have hj0 : j = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hj
          subst hj0
          simp [intVecGroup, stdBasisVec, consVec]
        · have hjs : j = Fin.succ ⟨j.val - 1, by omega⟩ := by
            apply Fin.ext; simp [Fin.succ]; omega
          rw [hjs]
          change stdBasisVec (k + 1) ⟨0, Nat.zero_lt_succ k⟩ (v ⟨0, Nat.zero_lt_succ k⟩)
                (Fin.succ ⟨j.val - 1, by omega⟩) +
              consVec 0 (fun i => v i.succ) (Fin.succ ⟨j.val - 1, by omega⟩) =
            v (Fin.succ ⟨j.val - 1, by omega⟩)
          have hne : Fin.succ ⟨j.val - 1, by omega⟩ ≠ (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) := by
            intro h; have := congrArg Fin.val h; simp [Fin.succ] at this
          rw [consVec_succ, stdBasisVec, if_neg hne, Int.zero_add]

private theorem inWordBall_mono {G : Type} (gr : GroupData G) (S : List G)
    {r s : Nat} (hrs : r ≤ s) {g : G} (h : InWordBall gr S r g) : InWordBall gr S s g := by
  rcases h with ⟨w, hwlen, hwin, hweval⟩
  exact ⟨w, Nat.le_trans hwlen hrs, hwin, hweval⟩

private theorem intVec_polyLower (k : Nat) :
    HasPolyGrowthLower (intVecGroup k) (stdGenZ k) k := by
  by_cases hk : k = 0
  · subst hk
    refine ⟨1, by omega, fun s _ => ?_⟩
    refine ⟨posBoxVecs 0 0, ?_, posBoxVecs_nodup 0 0, ?_⟩
    · simp [posBoxVecs_length]
    · intro v hv
      exact inWordBall_mono _ _ (Nat.zero_le s)
        (posBox_in_wordBall 0 0 v (mem_posBoxVecs_bounds 0 0 v hv))
  · have hkpos : k ≥ 1 := by omega
    refine ⟨k ^ k, nat_pow_pos hkpos k, fun s _ => ?_⟩
    let m := s / k
    refine ⟨posBoxVecs k m, ?_, posBoxVecs_nodup k m, ?_⟩
    · rw [posBoxVecs_length, ← nat_mul_pow (m + 1) k k]
      have hdiv : s ≤ (m + 1) * k := by
        have h1 : k * m + s % k = s := Nat.div_add_mod s k
        have h2 : s % k < k := Nat.mod_lt s hkpos
        have h3 : (m + 1) * k = k * m + k := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        omega
      exact nat_pow_le_pow_left hdiv k
    · intro v hv
      have hkm : k * m ≤ s := Nat.mul_div_le s k
      exact inWordBall_mono _ _ hkm
        (posBox_in_wordBall k m v (mem_posBoxVecs_bounds k m v hv))

private theorem intVec_exactGrowth (k : Nat) :
    HasExactGrowthDeg (intVecGroup k) (stdGenZ k) k :=
  ⟨intVec_polyUpper k, intVec_polyLower k⟩

/-! ### Part 2: Cheeger–Gromoll Splitting Deck Groups -/

private theorem inWordBall_mul {G : Type} (gr : GroupData G) (S : List G)
    {r₁ r₂ : Nat} {g₁ g₂ : G}
    (h1 : InWordBall gr S r₁ g₁) (h2 : InWordBall gr S r₂ g₂) :
    InWordBall gr S (r₁ + r₂) (gr.mul g₁ g₂) := by
  rcases h1 with ⟨w₁, hl₁, hi₁, he₁⟩
  rcases h2 with ⟨w₂, hl₂, hi₂, he₂⟩
  refine ⟨w₁ ++ w₂, by simp; omega, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hi₁ x h
    · exact hi₂ x h
  · rw [wordEval_append, he₁, he₂]

private theorem cg_word_decomp {n k : Nat} {G : Type} (CG : CheegerGromollDeckData n k G) :
    ∀ (w : List G), (∀ x ∈ w, x ∈ CG.S_G) →
      ∃ t ∈ CG.T, ∃ v : Fin k → Int,
        InWordBall (intVecGroup k) (stdGenZ k) (CG.schreier_bound * w.length) v ∧
        wordEval CG.gr w = CG.gr.mul t (CG.ι v)
  | [], _ => by
      refine ⟨CG.gr.one, CG.one_mem_T, (intVecGroup k).one, ?_, ?_⟩
      · exact ⟨[], by simp, (fun _ h => nomatch h), rfl⟩
      · simp [wordEval, CG.ι_one, CG.gr.one_mul]
  | g :: ws, hw => by
      have hg : g ∈ CG.S_G := hw g (List.mem_cons_self ..)
      have ⟨t, ht, v, hvball, hweq⟩ :=
        cg_word_decomp CG ws (fun x hx => hw x (List.mem_cons_of_mem g hx))
      rcases CG.schreier_step t ht g hg with ⟨t', ht', v₁, hv₁ball, hstep⟩
      refine ⟨t', ht', (intVecGroup k).mul v₁ v, ?_, ?_⟩
      · have hmul := inWordBall_mul (intVecGroup k) (stdGenZ k) hv₁ball hvball
        have hlen : CG.schreier_bound + CG.schreier_bound * ws.length =
            CG.schreier_bound * (g :: ws).length := by
          simp only [List.length_cons]
          rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
        rw [hlen] at hmul
        exact hmul
      · simp only [wordEval]
        rw [hweq, ← CG.gr.mul_assoc, hstep, CG.gr.mul_assoc, ← CG.ι_mul]

private theorem cg_polyUpper {n k : Nat} {G : Type} (CG : CheegerGromollDeckData n k G) :
    HasPolyGrowthUpper CG.gr CG.S_G k := by
  rcases intVec_polyUpper k with ⟨aZ, haZ, hUZ⟩
  let M := CG.schreier_bound
  have hM : M ≥ 1 := CG.schreier_bound_pos
  have hTpos : CG.T.length ≥ 1 := List.length_pos_of_mem CG.one_mem_T
  refine ⟨CG.T.length * aZ * M ^ k, ?_, fun s hs => ?_⟩
  · have h1 : CG.T.length * aZ ≥ 1 := Nat.mul_pos hTpos haZ
    exact Nat.mul_pos h1 (nat_pow_pos hM k)
  · have hMs : M * s ≥ 1 := Nat.mul_pos hM hs
    rcases hUZ (M * s) hMs with ⟨UZ, hUZlen, hUZcov⟩
    refine ⟨CG.T.flatMap (fun t => UZ.map (fun v => CG.gr.mul t (CG.ι v))), ?_, ?_⟩
    · rw [flatMap_map_length]
      have h1 : CG.T.length * UZ.length ≤ CG.T.length * (aZ * (M * s) ^ k) :=
        Nat.mul_le_mul_left CG.T.length hUZlen
      have h2 : CG.T.length * (aZ * (M * s) ^ k) = (CG.T.length * aZ * M ^ k) * s ^ k := by
        rw [nat_mul_pow M s k, Nat.mul_assoc, Nat.mul_assoc]
      omega
    · intro g ⟨w, hwlen, hwin, hweval⟩
      rcases cg_word_decomp CG w hwin with ⟨t, ht, v, hvball, hweq⟩
      have hvball' : InWordBall (intVecGroup k) (stdGenZ k) (M * s) v :=
        inWordBall_mono _ _ (Nat.mul_le_mul_left M hwlen) hvball
      have hvmem : v ∈ UZ := hUZcov v hvball'
      simp only [List.mem_flatMap, List.mem_map]
      exact ⟨t, ht, v, hvmem, by rw [← hweq, hweval]⟩

private theorem cg_embed_ball {n k : Nat} {G : Type} (CG : CheegerGromollDeckData n k G) :
    ∀ (w : List (Fin k → Int)), (∀ x ∈ w, x ∈ stdGenZ k) →
      InWordBall CG.gr CG.S_G (CG.gen_step * w.length) (CG.ι (wordEval (intVecGroup k) w))
  | [], _ => by
      refine ⟨[], by simp, (fun _ h => nomatch h), ?_⟩
      simp [wordEval, CG.ι_one]
  | x :: xs, hw => by
      have hx := CG.lattice_in_ball x (hw x (List.mem_cons_self ..))
      have hxs := cg_embed_ball CG xs (fun y hy => hw y (List.mem_cons_of_mem x hy))
      have hmul := inWordBall_mul CG.gr CG.S_G hx hxs
      have hlen : CG.gen_step + CG.gen_step * xs.length = CG.gen_step * (x :: xs).length := by
        simp only [List.length_cons]
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      rw [hlen] at hmul
      simp only [wordEval, CG.ι_mul]
      exact hmul

private theorem cg_polyLower {n k : Nat} {G : Type} (CG : CheegerGromollDeckData n k G) :
    HasPolyGrowthLower CG.gr CG.S_G k := by
  rcases intVec_polyLower k with ⟨cZ, hcZ, hLZ⟩
  let L0 := CG.gen_step
  have hL0 : L0 ≥ 1 := CG.gen_step_pos
  have hcG : cZ * (2 * L0) ^ k ≥ 1 := Nat.mul_pos hcZ (nat_pow_pos (by omega) k)
  refine ⟨cZ * (2 * L0) ^ k, hcG, fun s hs => ?_⟩
  by_cases hsmall : s < L0
  · refine ⟨[CG.gr.one], ?_, by simp, ?_⟩
    · simp only [List.length_singleton, Nat.one_mul]
      have h1 : s ^ k ≤ (2 * L0) ^ k := nat_pow_le_pow_left (by omega) k
      have h2 : (2 * L0) ^ k ≤ cZ * (2 * L0) ^ k := Nat.le_mul_of_pos_left _ hcZ
      exact Nat.le_trans h1 h2
    · intro g hg
      simp only [List.mem_singleton] at hg
      subst hg
      exact ⟨[], Nat.zero_le s, (fun _ h => nomatch h), rfl⟩
  · let r := s / L0
    have hr : r ≥ 1 := Nat.div_pos (by omega) hL0
    rcases hLZ r hr with ⟨LZ, hLZlen, hLZnd, hLZball⟩
    refine ⟨LZ.map CG.ι, ?_, nodup_map_inj CG.ι_inj hLZnd, ?_⟩
    · simp only [List.length_map]
      have hs_le : s ≤ (2 * L0) * r := by
        have h1 : L0 * r + s % L0 = s := Nat.div_add_mod s L0
        have h2 : s % L0 < L0 := Nat.mod_lt s hL0
        have h3 : (2 * L0) * r = L0 * r + L0 * r := by
          rw [Nat.two_mul, Nat.add_mul]
        have h4 : L0 ≤ L0 * r := Nat.le_mul_of_pos_right L0 hr
        omega
      have hpow : s ^ k ≤ (2 * L0) ^ k * r ^ k := by
        rw [← nat_mul_pow (2 * L0) r k]
        exact nat_pow_le_pow_left hs_le k
      have hmul : (2 * L0) ^ k * r ^ k ≤ (2 * L0) ^ k * (LZ.length * cZ) :=
        Nat.mul_le_mul_left _ hLZlen
      have heq : (2 * L0) ^ k * (LZ.length * cZ) = LZ.length * (cZ * (2 * L0) ^ k) := by
        rw [Nat.mul_comm ((2 * L0) ^ k), Nat.mul_assoc]
      omega
    · intro g hg
      rcases List.mem_map.mp hg with ⟨v, hv, rfl⟩
      rcases hLZball v hv with ⟨w, hwlen, hwin, hweval⟩
      subst hweval
      have hball := cg_embed_ball CG w hwin
      have hstep : L0 * w.length ≤ s :=
        Nat.le_trans (Nat.mul_le_mul_left L0 hwlen) (Nat.mul_div_le s L0)
      exact inWordBall_mono CG.gr CG.S_G hstep hball

private theorem part2_proof (n k : Nat) (G : Type) (CG : CheegerGromollDeckData n k G) :
    HasExactGrowthDeg CG.gr CG.S_G k ∧
    (CG.T = [CG.gr.one] →
      IsAbelian CG.gr ∧ ∀ g : G, ∃ v : Fin k → Int, CG.ι v = g) := by
  refine ⟨⟨cg_polyUpper CG, cg_polyLower CG⟩, fun hT => ?_⟩
  have hsurj : ∀ g : G, ∃ v : Fin k → Int, CG.ι v = g := by
    intro g
    rcases CG.coset_cover g with ⟨t, ht, v, hge⟩
    rw [hT, List.mem_singleton] at ht
    subst ht
    rw [CG.gr.one_mul] at hge
    exact ⟨v, hge.symm⟩
  refine ⟨?_, hsurj⟩
  intro a b
  rcases hsurj a with ⟨u, rfl⟩
  rcases hsurj b with ⟨v, rfl⟩
  rw [← CG.ι_mul, ← CG.ι_mul, intVec_abelian k u v]

/-! ### Part 3: Flat Klein Bottle Group Γ_KB and Γ_KB × ℤ^{n-2} -/

private theorem paritySign_add (a b : Int) :
    paritySign (a + b) = paritySign a * paritySign b := by
  simp only [paritySign]
  have hmod : (a + b) % 2 = (a % 2 + b % 2) % 2 := Int.add_emod a b 2
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [hmod, ha, hb]

private theorem paritySign_sq (a : Int) : paritySign a * paritySign a = 1 := by
  simp only [paritySign]
  split <;> decide

private theorem paritySign_neg (a : Int) : paritySign (-a) = paritySign a := by
  simp only [paritySign]
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases ha with ha | ha
  · have hna : (-a) % 2 = 0 := by omega
    simp [ha, hna]
  · have hna : (-a) % 2 = 1 := by omega
    simp [ha, hna]

private theorem paritySign_zero : paritySign 0 = 1 := by decide

private theorem paritySign_two_mul (k : Int) : paritySign (2 * k) = 1 := by
  simp only [paritySign]
  have : (2 * k) % 2 = 0 := by omega
  simp [this]

private def kbGroup : GroupData (Int × Int) where
  one := (0, 0)
  mul := kbMul
  inv := kbInv
  mul_assoc := fun a b c => by
    apply Prod.ext
    · simp only [kbMul]; exact Int.add_assoc a.1 b.1 c.1
    · simp only [kbMul]; rw [paritySign_add, Int.mul_add, Int.add_assoc, Int.mul_assoc]
  one_mul := fun a => by
    simp only [kbMul, paritySign_zero, Int.zero_add, Int.one_mul]
  mul_one := fun a => by
    simp only [kbMul, Int.add_zero, Int.mul_zero]
  mul_left_inv := fun a => by
    apply Prod.ext
    · simp only [kbMul, kbInv]; exact Int.add_left_neg a.1
    · simp only [kbMul, kbInv]; rw [paritySign_neg]; exact Int.add_left_neg (paritySign a.1 * a.2)
  mul_right_inv := fun a => by
    apply Prod.ext
    · simp only [kbMul, kbInv]; exact Int.add_right_neg a.1
    · simp only [kbMul, kbInv]
      rw [Int.mul_neg, ← Int.mul_assoc, paritySign_sq, Int.one_mul]
      exact Int.add_right_neg a.2

private theorem powG_kb_fst (g : Int × Int) :
    ∀ r : Nat, (powG kbGroup g r).1 = (r : Int) * g.1
  | 0 => by simp [powG, kbGroup]
  | r + 1 => by
      change (powG kbGroup g r).1 + g.1 = ((r + 1 : Nat) : Int) * g.1
      rw [powG_kb_fst g r]
      have hcast : ((r + 1 : Nat) : Int) = (r : Int) + 1 := Int.natCast_succ r
      rw [hcast, Int.add_mul, Int.one_mul]

private theorem powG_kb_zero_snd (b : Int) :
    ∀ r : Nat, powG kbGroup (0, b) r = (0, (r : Int) * b)
  | 0 => by simp [powG, kbGroup]
  | r + 1 => by
      change kbMul (powG kbGroup (0, b) r) (0, b) = (0, ((r + 1 : Nat) : Int) * b)
      rw [powG_kb_zero_snd b r]
      simp only [kbMul, paritySign_zero, Int.zero_add, Int.one_mul]
      apply Prod.ext
      · rfl
      · dsimp only
        have hcast : ((r + 1 : Nat) : Int) = (r : Int) + 1 := Int.natCast_succ r
        rw [hcast, Int.add_mul, Int.one_mul]

private theorem kb_pow_eq_one (g : Int × Int) (r : Nat) (hr : r ≥ 1)
    (hpow : powG kbGroup g r = kbGroup.one) : g = kbGroup.one := by
  rcases g with ⟨a, b⟩
  by_cases ha : a = 0
  · subst ha
    rw [powG_kb_zero_snd b r] at hpow
    have hb : (r : Int) * b = 0 := congrArg Prod.snd hpow
    have hr0 : (r : Int) ≠ 0 := by omega
    rcases Int.mul_eq_zero.mp hb with h1 | h2
    · exact absurd h1 hr0
    · subst h2; rfl
  · have hf : (powG kbGroup (a, b) r).1 = 0 := congrArg Prod.fst hpow
    rw [powG_kb_fst (a, b) r] at hf
    have hr0 : (r : Int) ≠ 0 := by omega
    rcases Int.mul_eq_zero.mp hf with h1 | h2
    · exact absurd h1 hr0
    · exact absurd h2 ha

private theorem kb_torsionFree : IsTorsionFree kbGroup :=
  fun g hg r hr hpow => hg (kb_pow_eq_one g r hr hpow)

private theorem kb_not_abelian : ¬ IsAbelian kbGroup := by
  intro hab
  have h := hab (1, 0) (0, 1)
  have hsnd := congrArg Prod.snd h
  simp [kbGroup, kbMul, paritySign] at hsnd

private theorem kb_act_mul (g h p : Int × Int) :
    kbAct g (kbAct h p) = kbAct (kbMul g h) p := by
  apply Prod.ext
  · simp only [kbAct, kbMul]; omega
  · simp only [kbAct, kbMul]; rw [paritySign_add, Int.mul_add, Int.add_assoc, Int.mul_assoc]

private theorem kb_act_isom (g p q : Int × Int) :
    distSq2 (kbAct g p) (kbAct g q) = distSq2 p q := by
  simp only [distSq2, kbAct]
  have h1 : (p.1 + g.1) - (q.1 + g.1) = p.1 - q.1 := by omega
  have h2 : (g.2 + paritySign g.1 * p.2) - (g.2 + paritySign g.1 * q.2) =
      paritySign g.1 * (p.2 - q.2) := by
    rw [Int.mul_sub]
    omega
  rw [h1, h2]
  have hsq : (paritySign g.1 * (p.2 - q.2)) * (paritySign g.1 * (p.2 - q.2)) =
      (p.2 - q.2) * (p.2 - q.2) := by
    calc (paritySign g.1 * (p.2 - q.2)) * (paritySign g.1 * (p.2 - q.2))
        = (paritySign g.1 * paritySign g.1) * ((p.2 - q.2) * (p.2 - q.2)) := by
            rw [Int.mul_assoc, ← Int.mul_assoc (p.2 - q.2), Int.mul_comm (p.2 - q.2),
                Int.mul_assoc, ← Int.mul_assoc]
      _ = 1 * ((p.2 - q.2) * (p.2 - q.2)) := by rw [paritySign_sq]
      _ = (p.2 - q.2) * (p.2 - q.2) := Int.one_mul _
  rw [hsq]

private theorem kb_act_free (g p : Int × Int) (h : kbAct g p = p) : g = (0, 0) := by
  rcases g with ⟨a, b⟩
  rcases p with ⟨x, y⟩
  have h1 : x + a = x := congrArg Prod.fst h
  have ha : a = 0 := by omega
  subst ha
  have h2 : b + paritySign 0 * y = y := congrArg Prod.snd h
  rw [paritySign_zero, Int.one_mul] at h2
  have hb : b = 0 := by omega
  subst hb
  rfl

private theorem kb_coset_cover (g : Int × Int) :
    ∃ t ∈ ([(0, 0), (1, 0)] : List (Int × Int)),
      ∃ v : Fin 2 → Int, g = kbMul t (kbLatticeEmbed v) := by
  rcases g with ⟨a, b⟩
  by_cases ha : a % 2 = 0
  · refine ⟨(0, 0), by simp, fun i => if i.val = 0 then a / 2 else b, ?_⟩
    apply Prod.ext
    · simp [kbMul, kbLatticeEmbed]; omega
    · simp [kbMul, kbLatticeEmbed, paritySign_zero]
  · refine ⟨(1, 0), by simp, fun i => if i.val = 0 then (a - 1) / 2 else -b, ?_⟩
    have hps : paritySign 1 = -1 := by decide
    apply Prod.ext
    · simp [kbMul, kbLatticeEmbed]; omega
    · simp [kbMul, kbLatticeEmbed, hps]

private theorem kb_lattice_in_ball (x : Fin 2 → Int) (hx : x ∈ stdGenZ 2) :
    InWordBall kbGroup kbGens 2 (kbLatticeEmbed x) := by
  simp only [stdGenZ, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ⟨i, _, rfl | rfl⟩
  · match i with
    | ⟨0, _⟩ =>
        refine ⟨[(1, 0), (1, 0)], by decide, by decide, ?_⟩
        simp [wordEval, kbGroup, kbMul, kbLatticeEmbed, stdBasisVec, paritySign]
    | ⟨1, _⟩ =>
        refine ⟨[(0, 1)], by decide, by decide, ?_⟩
        simp [wordEval, kbGroup, kbMul, kbLatticeEmbed, stdBasisVec, paritySign]
  · match i with
    | ⟨0, _⟩ =>
        refine ⟨[(-1, 0), (-1, 0)], by decide, by decide, ?_⟩
        simp [wordEval, kbGroup, kbMul, kbLatticeEmbed, stdBasisVec, paritySign]
    | ⟨1, _⟩ =>
        refine ⟨[(0, -1)], by decide, by decide, ?_⟩
        simp [wordEval, kbGroup, kbMul, kbLatticeEmbed, stdBasisVec, paritySign]

private theorem kb_schreier_step (t : Int × Int) (ht : t ∈ ([(0, 0), (1, 0)] : List (Int × Int)))
    (g : Int × Int) (hg : g ∈ kbGens) :
    ∃ t' ∈ ([(0, 0), (1, 0)] : List (Int × Int)), ∃ v : Fin 2 → Int,
      InWordBall (intVecGroup 2) (stdGenZ 2) 1 v ∧
      kbMul g t = kbMul t' (kbLatticeEmbed v) := by
  have h0_ball : InWordBall (intVecGroup 2) (stdGenZ 2) 1 (intVecGroup 2).one :=
    ⟨[], by simp, (fun _ h => nomatch h), rfl⟩
  have h1_ball : ∀ (i : Fin 2) (val : Int), (val = 1 ∨ val = -1) →
      InWordBall (intVecGroup 2) (stdGenZ 2) 1 (stdBasisVec 2 i val) := by
    intro i val hv
    refine ⟨[stdBasisVec 2 i val], by simp, ?_, ?_⟩
    · intro y hy
      simp only [List.mem_singleton] at hy
      subst hy
      simp only [stdGenZ, List.mem_flatMap, List.mem_cons]
      rcases hv with rfl | rfl
      · exact ⟨i, List.mem_finRange i, Or.inl rfl⟩
      · exact ⟨i, List.mem_finRange i, Or.inr (Or.inl rfl)⟩
    · simp [wordEval, intVecGroup]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  simp only [kbGens, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases ht with rfl | rfl <;> rcases hg with rfl | rfl | rfl | rfl
  · exact ⟨(1, 0), by simp, (intVecGroup 2).one, h0_ball, by
      simp [kbMul, kbLatticeEmbed, intVecGroup, paritySign]⟩
  · exact ⟨(1, 0), by simp, stdBasisVec 2 ⟨0, by decide⟩ (-1),
      h1_ball ⟨0, by decide⟩ (-1) (Or.inr rfl), by
      simp [kbMul, kbLatticeEmbed, stdBasisVec, paritySign]⟩
  · exact ⟨(0, 0), by simp, stdBasisVec 2 ⟨1, by decide⟩ 1,
      h1_ball ⟨1, by decide⟩ 1 (Or.inl rfl), by
      simp [kbMul, kbLatticeEmbed, stdBasisVec, paritySign]⟩
  · exact ⟨(0, 0), by simp, stdBasisVec 2 ⟨1, by decide⟩ (-1),
      h1_ball ⟨1, by decide⟩ (-1) (Or.inr rfl), by
      simp [kbMul, kbLatticeEmbed, stdBasisVec, paritySign]⟩
  · exact ⟨(0, 0), by simp, stdBasisVec 2 ⟨0, by decide⟩ 1,
      h1_ball ⟨0, by decide⟩ 1 (Or.inl rfl), by
      simp [kbMul, kbLatticeEmbed, stdBasisVec, paritySign]⟩
  · exact ⟨(0, 0), by simp, (intVecGroup 2).one, h0_ball, by
      simp [kbMul, kbLatticeEmbed, intVecGroup, paritySign]⟩
  · exact ⟨(1, 0), by simp, stdBasisVec 2 ⟨1, by decide⟩ (-1),
      h1_ball ⟨1, by decide⟩ (-1) (Or.inr rfl), by
      simp [kbMul, kbLatticeEmbed, stdBasisVec, paritySign]⟩
  · exact ⟨(1, 0), by simp, stdBasisVec 2 ⟨1, by decide⟩ 1,
      h1_ball ⟨1, by decide⟩ 1 (Or.inl rfl), by
      simp [kbMul, kbLatticeEmbed, stdBasisVec, paritySign]⟩

private def kbDeckData : CheegerGromollDeckData 2 2 (Int × Int) where
  dim_le := Nat.le_refl 2
  gr := kbGroup
  S_G := kbGens
  ι := kbLatticeEmbed
  ι_one := by simp [kbLatticeEmbed, intVecGroup, kbGroup]
  ι_mul := fun u v => by
    apply Prod.ext
    · simp only [kbLatticeEmbed, intVecGroup, kbGroup, kbMul]; omega
    · simp only [kbLatticeEmbed, intVecGroup, kbGroup, kbMul, paritySign_two_mul, Int.one_mul]
  ι_inj := fun u v h => by
    have h0 : 2 * u ⟨0, by decide⟩ = 2 * v ⟨0, by decide⟩ := congrArg Prod.fst h
    have h1 : u ⟨1, by decide⟩ = v ⟨1, by decide⟩ := congrArg Prod.snd h
    funext i
    match i with
    | ⟨0, _⟩ => omega
    | ⟨1, _⟩ => exact h1
  T := [(0, 0), (1, 0)]
  one_mem_T := by simp [kbGroup]
  coset_cover := kb_coset_cover
  gen_step := 2
  gen_step_pos := by omega
  lattice_in_ball := kb_lattice_in_ball
  schreier_bound := 1
  schreier_bound_pos := by omega
  schreier_step := kb_schreier_step

private theorem powG_prod {G H : Type} (gG : GroupData G) (gH : GroupData H) (p : G × H) :
    ∀ r : Nat, powG (prodGroup gG gH) p r = (powG gG p.1 r, powG gH p.2 r)
  | 0 => rfl
  | r + 1 => by
      change (gG.mul (powG (prodGroup gG gH) p r).1 p.1,
              gH.mul (powG (prodGroup gG gH) p r).2 p.2) =
             (gG.mul (powG gG p.1 r) p.1, gH.mul (powG gH p.2 r) p.2)
      rw [powG_prod gG gH p r]

private theorem prod_torsionFree {G H : Type} {gG : GroupData G} {gH : GroupData H}
    (hG : ∀ g r, r ≥ 1 → powG gG g r = gG.one → g = gG.one)
    (hH : ∀ h r, r ≥ 1 → powG gH h r = gH.one → h = gH.one) :
    IsTorsionFree (prodGroup gG gH) := by
  intro p hp r hr hpow
  rw [powG_prod] at hpow
  have h1 : powG gG p.1 r = gG.one := congrArg Prod.fst hpow
  have h2 : powG gH p.2 r = gH.one := congrArg Prod.snd hpow
  exact hp (Prod.ext (hG p.1 r hr h1) (hH p.2 r hr h2))

private def splitVec2 (m : Nat) (v : Fin (2 + m) → Int) : (Fin 2 → Int) × (Fin m → Int) :=
  (fun i => v ⟨i.val, by omega⟩, fun j => v ⟨2 + j.val, by omega⟩)

private def joinVec2 (m : Nat) (u : Fin 2 → Int) (w : Fin m → Int) : Fin (2 + m) → Int :=
  fun i => if h : i.val < 2 then u ⟨i.val, h⟩ else w ⟨i.val - 2, by omega⟩

private def prodKbEmbed (m : Nat) (v : Fin (2 + m) → Int) : (Int × Int) × (Fin m → Int) :=
  let (u, w) := splitVec2 m v
  (kbLatticeEmbed u, w)

private theorem joinVec2_basis_left (m : Nat) (i2 : Fin 2) (val : Int) :
    stdBasisVec (2 + m) ⟨i2.val, by omega⟩ val =
    joinVec2 m (stdBasisVec 2 i2 val) (intVecGroup m).one := by
  funext j
  simp only [stdBasisVec, joinVec2, intVecGroup]
  by_cases hj : j.val < 2
  · rw [dif_pos hj]
    by_cases hji : j.val = i2.val
    · have h1 : j = ⟨i2.val, by omega⟩ := Fin.ext hji
      have h2 : (⟨j.val, hj⟩ : Fin 2) = i2 := Fin.ext hji
      rw [if_pos h1, if_pos h2]
    · have h1 : j ≠ ⟨i2.val, by omega⟩ := fun h => hji (congrArg Fin.val h)
      have h2 : (⟨j.val, hj⟩ : Fin 2) ≠ i2 := fun h => hji (congrArg Fin.val h)
      rw [if_neg h1, if_neg h2]
  · rw [dif_neg hj]
    have h1 : j ≠ ⟨i2.val, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    rw [if_neg h1]

private theorem joinVec2_basis_right (m : Nat) (j0 : Fin m) (val : Int) :
    stdBasisVec (2 + m) ⟨2 + j0.val, by omega⟩ val =
    joinVec2 m (intVecGroup 2).one (stdBasisVec m j0 val) := by
  funext i
  simp only [stdBasisVec, joinVec2, intVecGroup]
  by_cases hi : i.val < 2
  · rw [dif_pos hi]
    have h1 : i ≠ ⟨2 + j0.val, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    rw [if_neg h1]
  · rw [dif_neg hi]
    by_cases hij : i.val - 2 = j0.val
    · have h1 : i = ⟨2 + j0.val, by omega⟩ := Fin.ext (by dsimp only; omega)
      have h2 : (⟨i.val - 2, by omega⟩ : Fin m) = j0 := Fin.ext hij
      rw [if_pos h1, if_pos h2]
    · have h1 : i ≠ ⟨2 + j0.val, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      have h2 : (⟨i.val - 2, by omega⟩ : Fin m) ≠ j0 := fun h => hij (congrArg Fin.val h)
      rw [if_neg h1, if_neg h2]

private def prodKb_deckData (m : Nat) :
    CheegerGromollDeckData (2 + m) (2 + m) ((Int × Int) × (Fin m → Int)) where
  dim_le := Nat.le_refl (2 + m)
  gr := prodGroup kbGroup (intVecGroup m)
  S_G := prodGens kbGroup (intVecGroup m) kbGens (stdGenZ m)
  ι := prodKbEmbed m
  ι_one := by
    simp [prodKbEmbed, splitVec2, kbLatticeEmbed, intVecGroup, prodGroup, kbGroup]
  ι_mul := fun u v => by
    apply Prod.ext
    · apply Prod.ext
      · simp only [prodKbEmbed, splitVec2, prodGroup, kbGroup, kbMul, kbLatticeEmbed, intVecGroup]
        omega
      · simp only [prodKbEmbed, splitVec2, prodGroup, kbGroup, kbMul, kbLatticeEmbed, intVecGroup,
          paritySign_two_mul, Int.one_mul]
    · funext j; rfl
  ι_inj := fun u v h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [prodKbEmbed, splitVec2, kbLatticeEmbed] at h1 h2
    have h00 : 2 * u ⟨0, by omega⟩ = 2 * v ⟨0, by omega⟩ := congrArg Prod.fst h1
    have h01 : u ⟨1, by omega⟩ = v ⟨1, by omega⟩ := congrArg Prod.snd h1
    funext i
    by_cases hi0 : i.val = 0
    · have heq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [heq]; omega
    · by_cases hi1 : i.val = 1
      · have heq : i = ⟨1, by omega⟩ := Fin.ext hi1
        rw [heq]; exact h01
      · have hjeq := congrFun h2 ⟨i.val - 2, by omega⟩
        have hieq : (⟨2 + (i.val - 2), by omega⟩ : Fin (2 + m)) = i :=
          Fin.ext (by dsimp only; omega)
        rw [hieq] at hjeq
        exact hjeq
  T := [((0, 0), (intVecGroup m).one), ((1, 0), (intVecGroup m).one)]
  one_mem_T := by simp [prodGroup, kbGroup]
  coset_cover := fun p => by
    rcases p with ⟨g, w⟩
    rcases kb_coset_cover g with ⟨t, ht, u, hge⟩
    refine ⟨(t, (intVecGroup m).one), ?_, joinVec2 m u w, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      rcases ht with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · simp only [prodGroup, prodKbEmbed, splitVec2, joinVec2]
      apply Prod.ext
      · rw [hge]; rfl
      · funext j
        have hnot : ¬ (2 + j.val < 2) := by omega
        simp [intVecGroup, hnot]
  gen_step := 2
  gen_step_pos := by omega
  lattice_in_ball := fun x hx => by
    simp only [stdGenZ, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨i, _, rfl | rfl⟩
    · by_cases hi0 : i.val = 0
      · have heq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [heq]
        refine ⟨[((1, 0), (intVecGroup m).one), ((1, 0), (intVecGroup m).one)],
          by simp, ?_, ?_⟩
        · intro y hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl <;>
            exact List.mem_append_left _ (List.mem_map.mpr ⟨(1, 0), by decide, rfl⟩)
        · simp only [wordEval, prodGroup, kbGroup, kbMul, prodKbEmbed, splitVec2,
            kbLatticeEmbed, stdBasisVec, intVecGroup, paritySign]
          apply Prod.ext
          · simp
          · funext j
            have hne : (⟨2 + j.val, by omega⟩ : Fin (2 + m)) ≠ ⟨0, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp only at this; omega
            simp [hne]
      · by_cases hi1 : i.val = 1
        · have heq : i = ⟨1, by omega⟩ := Fin.ext hi1
          rw [heq]
          refine ⟨[((0, 1), (intVecGroup m).one)], by simp, ?_, ?_⟩
          · intro y hy
            simp only [List.mem_singleton] at hy; subst hy
            exact List.mem_append_left _ (List.mem_map.mpr ⟨(0, 1), by decide, rfl⟩)
          · simp only [wordEval, prodGroup, kbGroup, kbMul, prodKbEmbed, splitVec2,
              kbLatticeEmbed, stdBasisVec, intVecGroup, paritySign]
            apply Prod.ext
            · simp
            · funext j
              have hne : (⟨2 + j.val, by omega⟩ : Fin (2 + m)) ≠ ⟨1, by omega⟩ := by
                intro h; have := congrArg Fin.val h; dsimp only at this; omega
              simp [hne]
        · let j0 : Fin m := ⟨i.val - 2, by omega⟩
          refine ⟨[((0, 0), stdBasisVec m j0 1)], by simp, ?_, ?_⟩
          · intro y hy
            simp only [List.mem_singleton] at hy; subst hy
            exact List.mem_append_right _
              (List.mem_map.mpr ⟨stdBasisVec m j0 1, mem_stdGenZ_pos m j0, rfl⟩)
          · simp only [wordEval, prodGroup, kbGroup, kbMul, prodKbEmbed, splitVec2,
              kbLatticeEmbed, stdBasisVec, intVecGroup, paritySign]
            apply Prod.ext
            · have hne0 : (⟨0, by omega⟩ : Fin (2 + m)) ≠ i := by
                intro h; have := congrArg Fin.val h; dsimp only at this; omega
              have hne1 : (⟨1, by omega⟩ : Fin (2 + m)) ≠ i := by
                intro h; have := congrArg Fin.val h; dsimp only at this; omega
              simp [hne0, hne1]
            · funext j
              by_cases hjj : j = j0
              · subst hjj
                have heq : (⟨2 + (i.val - 2), by omega⟩ : Fin (2 + m)) = i :=
                  Fin.ext (by dsimp only; omega)
                simp [j0, heq]
              · have hne : (⟨2 + j.val, by omega⟩ : Fin (2 + m)) ≠ i := by
                  intro h; apply hjj; apply Fin.ext
                  have := congrArg Fin.val h; dsimp only [j0] at this ⊢; omega
                simp [hjj, hne]
    · by_cases hi0 : i.val = 0
      · have heq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [heq]
        refine ⟨[((-1, 0), (intVecGroup m).one), ((-1, 0), (intVecGroup m).one)],
          by simp, ?_, ?_⟩
        · intro y hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl <;>
            exact List.mem_append_left _ (List.mem_map.mpr ⟨(-1, 0), by decide, rfl⟩)
        · simp only [wordEval, prodGroup, kbGroup, kbMul, prodKbEmbed, splitVec2,
            kbLatticeEmbed, stdBasisVec, intVecGroup, paritySign]
          apply Prod.ext
          · simp
          · funext j
            have hne : (⟨2 + j.val, by omega⟩ : Fin (2 + m)) ≠ ⟨0, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp only at this; omega
            simp [hne]
      · by_cases hi1 : i.val = 1
        · have heq : i = ⟨1, by omega⟩ := Fin.ext hi1
          rw [heq]
          refine ⟨[((0, -1), (intVecGroup m).one)], by simp, ?_, ?_⟩
          · intro y hy
            simp only [List.mem_singleton] at hy; subst hy
            exact List.mem_append_left _ (List.mem_map.mpr ⟨(0, -1), by decide, rfl⟩)
          · simp only [wordEval, prodGroup, kbGroup, kbMul, prodKbEmbed, splitVec2,
              kbLatticeEmbed, stdBasisVec, intVecGroup, paritySign]
            apply Prod.ext
            · simp
            · funext j
              have hne : (⟨2 + j.val, by omega⟩ : Fin (2 + m)) ≠ ⟨1, by omega⟩ := by
                intro h; have := congrArg Fin.val h; dsimp only at this; omega
              simp [hne]
        · let j0 : Fin m := ⟨i.val - 2, by omega⟩
          refine ⟨[((0, 0), stdBasisVec m j0 (-1))], by simp, ?_, ?_⟩
          · intro y hy
            simp only [List.mem_singleton] at hy; subst hy
            have hmem : stdBasisVec m j0 (-1) ∈ stdGenZ m := by
              simp only [stdGenZ, List.mem_flatMap, List.mem_cons]
              exact ⟨j0, List.mem_finRange j0, Or.inr (Or.inl rfl)⟩
            exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hmem, rfl⟩)
          · simp only [wordEval, prodGroup, kbGroup, kbMul, prodKbEmbed, splitVec2,
              kbLatticeEmbed, stdBasisVec, intVecGroup, paritySign]
            apply Prod.ext
            · have hne0 : (⟨0, by omega⟩ : Fin (2 + m)) ≠ i := by
                intro h; have := congrArg Fin.val h; dsimp only at this; omega
              have hne1 : (⟨1, by omega⟩ : Fin (2 + m)) ≠ i := by
                intro h; have := congrArg Fin.val h; dsimp only at this; omega
              simp [hne0, hne1]
            · funext j
              by_cases hjj : j = j0
              · subst hjj
                have heq : (⟨2 + (i.val - 2), by omega⟩ : Fin (2 + m)) = i :=
                  Fin.ext (by dsimp only; omega)
                simp [j0, heq]
              · have hne : (⟨2 + j.val, by omega⟩ : Fin (2 + m)) ≠ i := by
                  intro h; apply hjj; apply Fin.ext
                  have := congrArg Fin.val h; dsimp only [j0] at this ⊢; omega
                simp [hjj, hne]
  schreier_bound := 1
  schreier_bound_pos := by omega
  schreier_step := fun t ht g hg => by
    have ht' : t.1 ∈ ([(0, 0), (1, 0)] : List (Int × Int)) ∧ t.2 = (intVecGroup m).one := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact ⟨by simp, rfl⟩
      · exact ⟨by simp, rfl⟩
    simp only [prodGens, List.mem_append, List.mem_map] at hg
    rcases hg with ⟨g1, hg1, rfl⟩ | ⟨g2, hg2, rfl⟩
    · rcases kb_schreier_step t.1 ht'.1 g1 hg1 with ⟨t1', ht1', v2, hv2ball, hstep⟩
      refine ⟨(t1', (intVecGroup m).one), ?_, joinVec2 m v2 (intVecGroup m).one, ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht1' ⊢
        rcases ht1' with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rcases hv2ball with ⟨w, hwlen, hwin, hweval⟩
        cases w with
        | nil =>
            refine ⟨[], by simp, (fun _ h => nomatch h), ?_⟩
            funext i
            simp only [wordEval, intVecGroup, joinVec2] at hweval ⊢
            split
            · exact congrFun hweval _
            · rfl
        | cons x xs =>
            have hxs : xs = [] := by
              cases xs with
              | nil => rfl
              | cons _ _ => simp at hwlen
            subst hxs
            have hx := hwin x (List.mem_cons_self ..)
            simp only [stdGenZ, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with ⟨i2, _, rfl | rfl⟩
            · refine ⟨[stdBasisVec (2 + m) ⟨i2.val, by omega⟩ 1], by simp, ?_, ?_⟩
              · intro y hy; simp only [List.mem_singleton] at hy; subst hy
                exact mem_stdGenZ_pos (2 + m) ⟨i2.val, by omega⟩
              · have hv2eq : stdBasisVec 2 i2 1 = v2 := by
                  simpa [wordEval, intVecGroup] using hweval
                rw [← hv2eq]
                simpa [wordEval, intVecGroup] using joinVec2_basis_left m i2 1
            · refine ⟨[stdBasisVec (2 + m) ⟨i2.val, by omega⟩ (-1)], by simp, ?_, ?_⟩
              · intro y hy; simp only [List.mem_singleton] at hy; subst hy
                simp only [stdGenZ, List.mem_flatMap, List.mem_cons]
                exact ⟨⟨i2.val, by omega⟩, List.mem_finRange _, Or.inr (Or.inl rfl)⟩
              · have hv2eq : stdBasisVec 2 i2 (-1) = v2 := by
                  simpa [wordEval, intVecGroup] using hweval
                rw [← hv2eq]
                simpa [wordEval, intVecGroup] using joinVec2_basis_left m i2 (-1)
      · simp only [prodGroup, kbGroup, prodKbEmbed, splitVec2, joinVec2]
        apply Prod.ext
        · exact hstep
        · funext j
          have hnot : ¬ (2 + j.val < 2) := by omega
          simp [intVecGroup, hnot, ht'.2]
    · refine ⟨t, ht, joinVec2 m (intVecGroup 2).one g2, ?_, ?_⟩
      · simp only [stdGenZ, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hg2
        rcases hg2 with ⟨j0, _, rfl | rfl⟩
        · refine ⟨[stdBasisVec (2 + m) ⟨2 + j0.val, by omega⟩ 1], by simp, ?_, ?_⟩
          · intro y hy; simp only [List.mem_singleton] at hy; subst hy
            exact mem_stdGenZ_pos (2 + m) ⟨2 + j0.val, by omega⟩
          · simpa [wordEval, intVecGroup] using joinVec2_basis_right m j0 1
        · refine ⟨[stdBasisVec (2 + m) ⟨2 + j0.val, by omega⟩ (-1)], by simp, ?_, ?_⟩
          · intro y hy; simp only [List.mem_singleton] at hy; subst hy
            simp only [stdGenZ, List.mem_flatMap, List.mem_cons]
            exact ⟨⟨2 + j0.val, by omega⟩, List.mem_finRange _, Or.inr (Or.inl rfl)⟩
          · simpa [wordEval, intVecGroup] using joinVec2_basis_right m j0 (-1)
      · simp only [prodGroup, kbGroup, prodKbEmbed, splitVec2, joinVec2]
        apply Prod.ext
        · simp [kbMul, kbLatticeEmbed, intVecGroup, paritySign]
        · funext j
          have hnot : ¬ (2 + j.val < 2) := by omega
          simp [intVecGroup, hnot, ht'.2]

private theorem part3_proof :
    ∃ kbGr : GroupData (Int × Int),
      kbGr.one = (0, 0) ∧
      kbGr.mul = kbMul ∧
      kbGr.inv = kbInv ∧
      IsTorsionFree kbGr ∧
      ¬ IsAbelian kbGr ∧
      (∀ g h p, kbAct g (kbAct h p) = kbAct (kbMul g h) p) ∧
      (∀ g p q, distSq2 (kbAct g p) (kbAct g q) = distSq2 p q) ∧
      (∀ g p, kbAct g p = p → g = (0, 0)) ∧
      (∀ g, ∃ t ∈ ([(0, 0), (1, 0)] : List (Int × Int)),
        ∃ v : Fin 2 → Int, g = kbMul t (kbLatticeEmbed v)) ∧
      HasExactGrowthDeg kbGr kbGens 2 ∧
      (∀ m : Nat,
        let prodGr := prodGroup kbGr (intVecGroup m)
        let prodS := prodGens kbGr (intVecGroup m) kbGens (stdGenZ m)
        IsTorsionFree prodGr ∧
        ¬ IsAbelian prodGr ∧
        HasExactGrowthDeg prodGr prodS (2 + m)) := by
  refine ⟨kbGroup, rfl, rfl, rfl, kb_torsionFree, kb_not_abelian,
    kb_act_mul, kb_act_isom, kb_act_free, kb_coset_cover,
    (part2_proof 2 2 (Int × Int) kbDeckData).1, ?_⟩
  intro m
  refine ⟨prod_torsionFree kb_pow_eq_one (intVec_pow_eq_zero m), ?_,
    (part2_proof (2 + m) (2 + m) ((Int × Int) × (Fin m → Int)) (prodKb_deckData m)).1⟩
  intro hab
  have h := hab ((1, 0), (intVecGroup m).one) ((0, 1), (intVecGroup m).one)
  have hfst := congrArg Prod.fst h
  have hsnd := congrArg Prod.snd hfst
  simp [prodGroup, kbGroup, kbMul, paritySign] at hsnd

/-! ### Part 4: Twisted S^2-Bundle over S^1 and ℂP^2 Euler Characteristic Obstruction -/

private theorem mul_sign_sq_eq (m x : Int) :
    (paritySign m * x) * (paritySign m * x) = x * x := by
  calc (paritySign m * x) * (paritySign m * x)
      = (paritySign m * paritySign m) * (x * x) := by
          rw [Int.mul_assoc, ← Int.mul_assoc x, Int.mul_comm x, Int.mul_assoc, ← Int.mul_assoc]
    _ = 1 * (x * x) := by rw [paritySign_sq]
    _ = x * x := Int.one_mul _

private theorem sphereProdEuler_even (d : Nat) (ds : List Nat) :
    (sphereProdEuler (d :: ds)) % 2 = 0 := by
  simp only [sphereProdEuler]
  split <;> omega

private theorem part4_proof :
    (∀ m₁ m₂ p, twistAct m₁ (twistAct m₂ p) = twistAct (m₁ + m₂) p) ∧
    (∀ m p q, distSq4 (twistAct m p) (twistAct m q) = distSq4 p q) ∧
    (∀ m x y z t,
      let (x', y', z', _) := twistAct m (x, y, z, t)
      x' * x' + y' * y' + z' * z' = x * x + y * y + z * z) ∧
    (∀ m p, twistAct m p = p → m = 0) ∧
    (∀ k x y z t, twistAct (2 * k) (x, y, z, t) = (x, y, z, t + 2 * k)) ∧
    twistFiberDet 1 = -1 ∧
    (∀ dims : List Nat, sphereProdEuler dims ≠ cp2Euler) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m₁ m₂ ⟨x, y, z, t⟩
    simp only [twistAct, paritySign_add, ← Int.mul_assoc]
    have ht : t + m₂ + m₁ = t + (m₁ + m₂) := by omega
    rw [ht]
  · intro m ⟨x1, y1, z1, t1⟩ ⟨x2, y2, z2, t2⟩
    simp only [distSq4, twistAct]
    rw [← Int.mul_sub, ← Int.mul_sub, ← Int.mul_sub,
        mul_sign_sq_eq, mul_sign_sq_eq, mul_sign_sq_eq]
    have ht : (t1 + m) - (t2 + m) = t1 - t2 := by omega
    rw [ht]
  · intro m x y z t
    simp only [twistAct]
    rw [mul_sign_sq_eq, mul_sign_sq_eq, mul_sign_sq_eq]
  · intro m ⟨x, y, z, t⟩ h
    have ht : t + m = t := congrArg (fun q => q.2.2.2) h
    omega
  · intro k x y z t
    simp [twistAct, paritySign_two_mul]
  · decide
  · intro dims h
    cases dims with
    | nil => simp [sphereProdEuler, cp2Euler] at h
    | cons d ds =>
        have hev := sphereProdEuler_even d ds
        rw [h] at hev
        simp [cp2Euler] at hev

/-! ### Main Solution Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_223315.main :=
  ⟨⟨exact_growth_unique,
    fun k => ⟨intVec_torsionFree k, intVec_abelian k, intVec_exactGrowth k⟩⟩,
   part2_proof,
   part3_proof,
   part4_proof⟩

