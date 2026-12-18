import OMAStatements.S_mo_207100
import Mathlib

-- Problem: mo-207100
-- Upstream: https://mathoverflow.net/questions/207100
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P207100
open OMA.S_mo_207100

theorem cext {z w : CInt} (h1 : z.re = w.re) (h2 : z.im = w.im) : z = w := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  simp only at h1 h2
  subst h1; subst h2; rfl

theorem S_congr {n : Nat} {f g : Fin n → CInt} (h : ∀ i, f i = g i) : sumCInt n f = sumCInt n g := by
  have : f = g := funext h
  rw [this]

theorem S_zero (n : Nat) : sumCInt n (fun _ => CInt.zero) = CInt.zero := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumCInt]; rw [ih]; rfl

theorem S_add (n : Nat) (f g : Fin n → CInt) :
    sumCInt n (fun i => CInt.add (f i) (g i)) = CInt.add (sumCInt n f) (sumCInt n g) := by
  induction n with
  | zero => apply cext <;> simp [sumCInt, CInt.add, CInt.zero]
  | succ k ih =>
    simp only [sumCInt]; rw [ih]
    apply cext <;> simp [CInt.add] <;> grind

theorem S_mulL (n : Nat) (z : CInt) (f : Fin n → CInt) :
    CInt.mul z (sumCInt n f) = sumCInt n (fun i => CInt.mul z (f i)) := by
  induction n with
  | zero => apply cext <;> simp [sumCInt, CInt.mul, CInt.zero]
  | succ k ih =>
    simp only [sumCInt]; rw [← ih]
    apply cext <;> simp [CInt.add, CInt.mul] <;> grind

theorem S_mulR (n : Nat) (z : CInt) (f : Fin n → CInt) :
    CInt.mul (sumCInt n f) z = sumCInt n (fun i => CInt.mul (f i) z) := by
  induction n with
  | zero => apply cext <;> simp [sumCInt, CInt.mul, CInt.zero]
  | succ k ih =>
    simp only [sumCInt]; rw [← ih]
    apply cext <;> simp [CInt.add, CInt.mul] <;> grind

theorem S_swap (n m : Nat) (f : Fin n → Fin m → CInt) :
    sumCInt n (fun i => sumCInt m (fun j => f i j)) = sumCInt m (fun j => sumCInt n (fun i => f i j)) := by
  induction n with
  | zero => simp only [sumCInt]; rw [S_zero]
  | succ k ih =>
    simp only [sumCInt]; rw [ih, S_add]

theorem S_delta (n : Nat) (j : Fin n) (f : Fin n → CInt) :
    sumCInt n (fun r => if r = j then f r else CInt.zero) = f j := by
  induction n with
  | zero => exact j.elim0
  | succ k ih =>
    simp only [sumCInt]
    by_cases hj : j.val = k
    · have e : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hj
      subst e
      have : sumCInt k (fun i => if (Fin.castSucc i) = (⟨k, Nat.lt_succ_self k⟩ : Fin (k+1)) then f i.castSucc else CInt.zero)
          = sumCInt k (fun _ => CInt.zero) := by
        apply S_congr; intro i
        have : ¬ (Fin.castSucc i = (⟨k, Nat.lt_succ_self k⟩ : Fin (k+1))) := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [this]
      rw [this, S_zero]
      apply cext <;> simp [CInt.add, CInt.zero]
    · have hl : j.val < k := by omega
      have := ih ⟨j.val, hl⟩ (fun i => f i.castSucc)
      have e2 : sumCInt k (fun i => if (Fin.castSucc i) = j then f i.castSucc else CInt.zero)
          = sumCInt k (fun i => if i = ⟨j.val, hl⟩ then f i.castSucc else CInt.zero) := by
        apply S_congr; intro i
        have : (Fin.castSucc i = j) ↔ (i = ⟨j.val, hl⟩) := by
          constructor
          · intro h; apply Fin.ext; show i.val = j.val; rw [← h]; rfl
          · intro h; apply Fin.ext; show i.val = j.val; rw [h]
        simp only [this]
      rw [e2, this]
      have hne : ¬ ((⟨k, Nat.lt_succ_self k⟩ : Fin (k+1)) = j) := by
        intro h; apply hj; rw [← h]
      simp only [hne, if_false]
      have : (Fin.castSucc (⟨j.val, hl⟩ : Fin k)) = j := Fin.ext rfl
      rw [this]
      apply cext <;> simp [CInt.add, CInt.zero]

theorem S_delta' (n : Nat) (j : Fin n) (f : Fin n → CInt) :
    sumCInt n (fun r => if j = r then f r else CInt.zero) = f j := by
  rw [← S_delta n j f]; apply S_congr; intro r
  by_cases h : r = j
  · subst h; simp
  · have h' : ¬ j = r := fun e => h e.symm
    simp [h, h']

theorem S_const (n : Nat) (z : CInt) : sumCInt n (fun _ => z) = CInt.mul (CInt.ofInt n) z := by
  induction n with
  | zero => apply cext <;> simp [sumCInt, CInt.mul, CInt.zero, CInt.ofInt]
  | succ k ih =>
    simp only [sumCInt]; rw [ih]
    apply cext <;> simp [CInt.add, CInt.mul, CInt.ofInt] <;> grind

theorem mm_assoc {n : Nat} (A B C : Mat n) : matMul (matMul A B) C = matMul A (matMul B C) := by
  funext j k
  simp only [matMul]
  have h1 : sumCInt n (fun r => CInt.mul (sumCInt n (fun s => CInt.mul (A j s) (B s r))) (C r k))
      = sumCInt n (fun r => sumCInt n (fun s => CInt.mul (A j s) (CInt.mul (B s r) (C r k)))) := by
    apply S_congr; intro r; rw [S_mulR]; apply S_congr; intro s
    apply cext <;> simp [CInt.mul] <;> grind
  rw [h1, S_swap]
  apply S_congr; intro s; rw [S_mulL]

theorem mm_oneL {n : Nat} (A : Mat n) : matMul (matOne n) A = A := by
  funext j k
  simp only [matMul, matOne]
  rw [← S_delta' n j (fun r => A r k)]
  apply S_congr; intro r
  by_cases h : j = r
  · simp [h]; apply cext <;> simp [CInt.mul, CInt.one]
  · simp [h]; apply cext <;> simp [CInt.mul, CInt.zero]

theorem mm_oneR {n : Nat} (A : Mat n) : matMul A (matOne n) = A := by
  funext j k
  simp only [matMul, matOne]
  rw [← S_delta n k (fun r => A j r)]
  apply S_congr; intro r
  by_cases h : r = k
  · simp [h]; apply cext <;> simp [CInt.mul, CInt.one]
  · simp [h]; apply cext <;> simp [CInt.mul, CInt.zero]

theorem pow_comm {n : Nat} (W : Mat n) (m : Nat) : matMul W (matPow W m) = matMul (matPow W m) W := by
  induction m with
  | zero => simp only [matPow]; rw [mm_oneL, mm_oneR]
  | succ k ih => simp only [matPow]; rw [← mm_assoc, ih]

theorem L_append (a b : List CInt) : listSumCInt (a ++ b) = CInt.add (listSumCInt a) (listSumCInt b) := by
  induction a with
  | nil => apply cext <;> simp [listSumCInt, CInt.add, CInt.zero]
  | cons z zs ih =>
    simp only [List.cons_append, listSumCInt]; rw [ih]
    apply cext <;> simp [CInt.add] <;> grind

theorem L_finRange (n : Nat) (f : Fin n → CInt) :
    listSumCInt ((List.finRange n).map f) = sumCInt n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.finRange_succ_last, List.map_append, List.map_map, L_append]
    simp only [sumCInt]
    rw [← ih]
    apply cext <;> (simp [listSumCInt, CInt.add, CInt.zero]; try rfl)

theorem L_flatMap {α β : Type} (g : β → CInt) (F : α → List β) (l : List α) :
    listSumCInt ((l.flatMap F).map g) = listSumCInt (l.map (fun s => listSumCInt ((F s).map g))) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_cons, L_append, listSumCInt]
    rw [ih]

theorem L_mul (z : CInt) (l : List CInt) :
    listSumCInt (l.map (fun x => CInt.mul z x)) = CInt.mul z (listSumCInt l) := by
  induction l with
  | nil => apply cext <;> simp [listSumCInt, CInt.mul, CInt.zero]
  | cons a as ih =>
    simp only [List.map_cons, listSumCInt]; rw [ih]
    apply cext <;> simp [CInt.add, CInt.mul] <;> grind

theorem chain_step {n : Nat} (W : Mat n) (L : Nat) (a b : Fin n) :
    chainPartFn W (L+1) a b = sumCInt n (fun s => CInt.mul (W a s) (chainPartFn W L s b)) := by
  simp only [chainPartFn, allSpins]
  rw [L_flatMap, ← L_finRange]
  congr 1
  apply List.map_congr_left
  intro s _
  rw [← L_mul, List.map_map, List.map_map]
  rfl

theorem part2a {n : Nat} (W : Mat n) (L : Nat) (a b : Fin n) :
    chainPartFn W L a b = matPow W (L + 1) a b := by
  induction L generalizing a b with
  | zero =>
    simp only [chainPartFn, allSpins, List.map, listSumCInt, matPow]
    rw [mm_oneL]; apply cext <;> simp [CInt.add, CInt.zero, chainWeight]
  | succ k ih =>
    rw [chain_step]
    have : sumCInt n (fun s => CInt.mul (W a s) (chainPartFn W k s b))
        = matMul W (matPow W (k+1)) a b := by
      simp only [matMul]; apply S_congr; intro s; rw [ih]
    rw [this, pow_comm]; rfl

theorem part1a (n : Nat) (c : Int) (H A : Mat n) (hH : IsComplexHadamard n c H) :
    matTrace (matMul (matAdj H) (matMul A H)) = CInt.mul (CInt.ofInt ((n : Int) * c)) (matTrace A) := by
  simp only [matTrace, matMul, matAdj]
  have h1 : ∀ j, sumCInt n (fun r => CInt.mul (CInt.conj (H r j)) (sumCInt n (fun s => CInt.mul (A r s) (H s j))))
      = sumCInt n (fun r => sumCInt n (fun s => CInt.mul (A r s) (CInt.mul (H s j) (CInt.conj (H r j))))) := by
    intro j; apply S_congr; intro r; rw [S_mulL]; apply S_congr; intro s
    apply cext <;> simp [CInt.mul, CInt.conj] <;> grind
  rw [S_congr h1, S_swap]
  rw [S_mulL]
  apply S_congr; intro r
  rw [S_swap]
  have h2 : ∀ s, sumCInt n (fun j => CInt.mul (A r s) (CInt.mul (H s j) (CInt.conj (H r j))))
      = if s = r then CInt.mul (CInt.ofInt ((n : Int) * c)) (A r s) else CInt.zero := by
    intro s
    rw [← S_mulL]
    have := hH.2 s r
    simp only [matMul, matAdj, matSmul, matOne] at this
    rw [this]
    by_cases h : s = r
    · simp [h]; apply cext <;> simp [CInt.mul, CInt.one] <;> grind
    · simp [h]; apply cext <;> simp [CInt.mul, CInt.zero]
  rw [S_congr h2, S_delta]

theorem part1 : Part1CommutingSquare := by
  intro n c H A hH
  refine ⟨part1a n c H A hH, ?_⟩
  intro j k
  have htr := part1a n c H A hH
  generalize hM : matMul (matAdj H) (matMul A H) = M at htr
  simp only [expDiag, matSmul, matOne]
  by_cases hjk : j = k
  · subst hjk
    simp only [if_true]
    simp only [matMul]
    have h3 : ∀ r, sumCInt n (fun s => CInt.mul (expDiag M r s) (matAdj H s j))
        = CInt.mul (M r r) (CInt.conj (H j r)) := by
      intro r
      simp only [expDiag]
      refine Eq.trans ?_ (S_delta' n r (fun s => CInt.mul (M r r) (matAdj H s j)))
      apply S_congr; intro s
      by_cases h : r = s
      · simp [h]
      · simp [h]; apply cext <;> simp [CInt.mul, CInt.zero]
    rw [S_congr (fun r => congrArg (CInt.mul (H j r)) (h3 r))]
    have h4 : ∀ r, CInt.mul (H j r) (CInt.mul (M r r) (CInt.conj (H j r))) = CInt.mul (CInt.ofInt c) (M r r) := by
      intro r
      have := hH.1 j r
      simp only [CInt.normSq] at this
      apply cext <;> simp [CInt.mul, CInt.conj, CInt.ofInt] <;> grind
    rw [S_congr h4, ← S_mulL]
    have : sumCInt n (fun r => M r r) = matTrace M := rfl
    rw [this, htr]
    apply cext <;> simp [CInt.mul, CInt.ofInt, CInt.one] <;> grind
  · simp only [hjk, if_false]
    apply cext <;> simp [CInt.mul, CInt.zero]

theorem part2 : Part2StatMechBridge := by
  refine ⟨fun n L W a b => part2a W L a b, ?_⟩
  intro n L W
  simp only [cyclePartFn, matTrace]
  apply S_congr; intro a; exact part2a W L a a

theorem part3 : Part3TypeIIAndConcreteModels := by
  refine ⟨?_, by refine ⟨?_, ?_⟩ <;> decide +kernel, by refine ⟨?_, ?_⟩ <;> decide +kernel, ?_⟩
  · intro n c H
    have key : ∀ j k, (CInt.mul (H j k) (matAdj H k j) = CInt.ofInt c) ↔ ((H j k).normSq = c) := by
      intro j k
      simp only [matAdj, CInt.conj, CInt.mul, CInt.ofInt, CInt.normSq]
      constructor
      · intro h; have := congrArg CInt.re h; simp at this; grind
      · intro h; apply cext <;> simp <;> grind
    constructor
    · intro h; exact ⟨fun j k => (key j k).2 (h.1 j k), h.2⟩
    · intro h; exact ⟨fun j k => (key j k).1 (h.1 j k), h.2⟩
  · intro x y
    constructor
    · apply cext <;> simp [cyclePartFn, chainPartFn, allSpins, chainWeight, listSumCInt, sumCInt, isingMat,
        CInt.add, CInt.mul, CInt.zero, CInt.ofInt, List.finRange] <;> grind
    · apply cext <;> simp [cyclePartFn, chainPartFn, allSpins, chainWeight, listSumCInt, sumCInt, isingMat,
        CInt.add, CInt.mul, CInt.zero, CInt.ofInt, List.finRange] <;> grind

theorem part4 : Part4JonesProjection := by
  refine ⟨?_, ?_, ?_⟩
  · intro n j k
    simp only [matMul, matSmul, jonesProj]
    rw [S_const]; apply cext <;> simp [CInt.mul, CInt.one]
  · intro n
    simp only [matTrace, jonesProj]
    rw [S_const]; apply cext <;> simp [CInt.mul, CInt.one, CInt.ofInt]
  · intro n A j k
    simp only [matMul, matSmul, jonesProj, expDiag, matTrace]
    rw [S_mulR]
    apply S_congr; intro r
    have : sumCInt n (fun s => CInt.mul (if r = s then A r r else CInt.zero) CInt.one) = A r r := by
      refine Eq.trans ?_ (S_delta' n r (fun _ => A r r))
      apply S_congr; intro s
      by_cases h : r = s
      · simp [h]; apply cext <;> simp [CInt.mul, CInt.one]
      · simp [h]; apply cext <;> simp [CInt.mul, CInt.zero]
    rw [this]; apply cext <;> simp [CInt.mul, CInt.one]

end OMA.P207100

theorem OMA.solution : type_of% @OMA.S_mo_207100.main :=
  ⟨OMA.P207100.part1, OMA.P207100.part2, OMA.P207100.part3, OMA.P207100.part4⟩
