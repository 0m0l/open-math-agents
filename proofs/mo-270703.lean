import OMAStatements.S_mo_270703
import Mathlib

/-
Proof of all four parts (worker W48).
Part 1: Tietze transformation; relators are the substituted old relators plus one
relator per new generator. Part 2: core length formula for reduced words via the
common initial segment length pl, then ultrametric inequalities and omega; five cone
types by the last letter. Part 3: explicit geodesic and nine sign classes.
Part 4: g k = a t^k a, h m = t^(-m) a; lower bounds from counting flips and moves.
-/

namespace OMA.W48f
open OMA.S_mo_270703

lemma cone_iff (g h : Int × Int) : coneType z2Dist (0, 0) z2Add g h ↔
    ((0 < g.1 → 0 ≤ h.1) ∧ (g.1 < 0 → h.1 ≤ 0) ∧ (0 < g.2 → 0 ≤ h.2) ∧ (g.2 < 0 → h.2 ≤ 0)) := by
  unfold coneType z2Dist z2Add
  simp only [sub_zero, zero_sub, Int.natAbs_neg]
  omega

def rep9 (i : Fin 9) : Int × Int := (((i.val / 3 : ℕ) : ℤ) - 1, ((i.val % 3 : ℕ) : ℤ) - 1)

lemma distinct9 (i j : Fin 9) (hij : i ≠ j) : ∃ h : Int × Int,
    ¬ (coneType z2Dist (0, 0) z2Add (rep9 i) h ↔ coneType z2Dist (0, 0) z2Add (rep9 j) h) := by
  have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hi := i.isLt; have hj := j.isLt
  refine ⟨if i.val / 3 = j.val / 3 then (0, if i.val % 3 + j.val % 3 > 2 then -1 else 1)
    else (if i.val / 3 + j.val / 3 > 2 then -1 else 1, 0), ?_⟩
  rw [cone_iff, cone_iff]
  simp only [rep9]
  split_ifs <;> omega

lemma part3b : ∃ rep : Fin 9 → Int × Int,
    (∀ g : Int × Int, ∃ i : Fin 9, ∀ h : Int × Int,
        coneType z2Dist (0, 0) z2Add g h ↔ coneType z2Dist (0, 0) z2Add (rep i) h) ∧
    (∀ i j : Fin 9, i ≠ j → ∃ h : Int × Int,
        ¬ (coneType z2Dist (0, 0) z2Add (rep i) h ↔
           coneType z2Dist (0, 0) z2Add (rep j) h)) := by
  refine ⟨rep9, fun g => ?_, distinct9⟩
  refine ⟨⟨3 * (if g.1 < 0 then 0 else if g.1 = 0 then 1 else 2) +
    (if g.2 < 0 then 0 else if g.2 = 0 then 1 else 2), by split_ifs <;> omega⟩, fun h => ?_⟩
  rw [cone_iff, cone_iff]
  simp only [rep9]
  split_ifs <;> omega

lemma part3a (δ : Nat) : ∃ (A B C : Int × Int) (L : Nat) (γ_AC : Nat → Int × Int),
    IsZ2Geodesic A C (2 * L) γ_AC ∧ z2Dist A B = L ∧ z2Dist B C = L ∧
    ∀ i : Nat, i ≤ 2 * L → δ < z2Dist B (γ_AC i) := by
  refine ⟨(0, 0), (((δ + 1 : ℕ) : ℤ), 0), (((δ + 1 : ℕ) : ℤ), ((δ + 1 : ℕ) : ℤ)), δ + 1,
    fun i => if i ≤ δ + 1 then (0, (i : ℤ)) else ((i : ℤ) - ((δ + 1 : ℕ) : ℤ),
      ((δ + 1 : ℕ) : ℤ)), ?_, ?_, ?_, ?_⟩
  · unfold IsZ2Geodesic
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp
    · dsimp only
      rw [if_neg (show ¬ (2 * (δ + 1) ≤ δ + 1) by omega)]
      refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
    · simp only [z2Dist]; omega
    · intro i hi
      simp only [z2Dist]
      split_ifs <;> simp only <;> omega
  · simp only [z2Dist]; omega
  · simp only [z2Dist]; omega
  · intro i hi
    simp only [z2Dist]
    split_ifs <;> simp only <;> omega

theorem part3 : Part3Z2NonHyperbolicAndNineCones := by
  unfold Part3Z2NonHyperbolicAndNineCones
  exact ⟨part3a, part3b⟩

section P1

lemma g_inv_unique {G : Type} (grp : Grp G) {a b : G} (h : grp.mul a b = grp.one) :
    b = grp.inv a := by
  calc b = grp.mul grp.one b := (grp.one_mul b).symm
    _ = grp.mul (grp.mul (grp.inv a) a) b := by rw [grp.inv_mul]
    _ = grp.mul (grp.inv a) (grp.mul a b) := grp.mul_assoc _ _ _
    _ = grp.mul (grp.inv a) grp.one := by rw [h]
    _ = grp.inv a := grp.mul_one _

lemma g_inv_inv {G : Type} (grp : Grp G) (a : G) : grp.inv (grp.inv a) = a :=
  (g_inv_unique grp (grp.inv_mul a)).symm

lemma g_inv_one {G : Type} (grp : Grp G) : grp.inv grp.one = grp.one :=
  (g_inv_unique grp (grp.one_mul grp.one)).symm

lemma g_inv_mul {G : Type} (grp : Grp G) (a b : G) :
    grp.inv (grp.mul a b) = grp.mul (grp.inv b) (grp.inv a) := by
  symm; apply g_inv_unique
  rw [grp.mul_assoc, ← grp.mul_assoc b, grp.mul_inv, grp.one_mul, grp.mul_inv]

lemma sinv_inv {n : Nat} (s : SignedGen n) : s.inv.inv = s := by
  cases s; simp [SignedGen.inv]

lemma wordInv_append {n : Nat} (u v : Word n) : wordInv (u ++ v) = wordInv v ++ wordInv u := by
  induction u with
  | nil => simp [wordInv]
  | cons s u ih => simp [wordInv, ih]

lemma wordInv_wordInv {n : Nat} (u : Word n) : wordInv (wordInv u) = u := by
  induction u with
  | nil => rfl
  | cons s u ih => simp [wordInv, wordInv_append, ih, sinv_inv]

lemma eval_append {G : Type} (grp : Grp G) {n : Nat} (gen : Fin n → G) (u v : Word n) :
    evalWord grp gen (u ++ v) = grp.mul (evalWord grp gen u) (evalWord grp gen v) := by
  induction u with
  | nil => simp [evalWord, grp.one_mul]
  | cons s u ih => simp [evalWord, ih, grp.mul_assoc]

lemma evalSigned_inv {G : Type} (grp : Grp G) {n : Nat} (gen : Fin n → G) (s : SignedGen n) :
    evalSigned grp gen s.inv = grp.inv (evalSigned grp gen s) := by
  cases s with
  | mk i p => cases p <;> simp [evalSigned, SignedGen.inv, g_inv_inv]

lemma eval_wordInv {G : Type} (grp : Grp G) {n : Nat} (gen : Fin n → G) (u : Word n) :
    evalWord grp gen (wordInv u) = grp.inv (evalWord grp gen u) := by
  induction u with
  | nil => simp [wordInv, evalWord, g_inv_one]
  | cons s u ih =>
    simp only [wordInv, evalWord, eval_append, ih, evalSigned_inv, g_inv_mul, grp.mul_one]

lemma eval_pair {G : Type} (grp : Grp G) {n : Nat} (gen : Fin n → G) (s : SignedGen n) :
    evalWord grp gen [s, s.inv] = grp.one := by
  simp only [evalWord, evalSigned_inv, grp.mul_one, grp.mul_inv]

lemma nc_ins_triv {n : Nat} {R : List (Word n)} (x u v : Word n)
    (h : InNormalClosure n R (u ++ v)) : InNormalClosure n R (u ++ (x ++ wordInv x) ++ v) := by
  induction x generalizing u v with
  | nil => simpa [wordInv] using h
  | cons s x ih =>
    have h1 := InNormalClosure.insertPair u v s h
    have h2 := ih (u ++ [s]) ([s.inv] ++ v) (by simpa using h1)
    simpa [wordInv] using h2

lemma nc_del_triv {n : Nat} {R : List (Word n)} (x u v : Word n)
    (h : InNormalClosure n R (u ++ (x ++ wordInv x) ++ v)) : InNormalClosure n R (u ++ v) := by
  induction x generalizing u v with
  | nil => simpa [wordInv] using h
  | cons s x ih =>
    have h1 := ih (u ++ [s]) ([s.inv] ++ v) (by simpa [wordInv] using h)
    exact InNormalClosure.cancelPair u v s (by simpa using h1)

lemma nc_ins {n : Nat} {R : List (Word n)} (r u v : Word n) (hr : InNormalClosure n R r)
    (h : InNormalClosure n R (u ++ v)) : InNormalClosure n R (u ++ r ++ v) := by
  have h1 := InNormalClosure.mul _ _ (InNormalClosure.conj u r hr) h
  have h2 := nc_del_triv (wordInv u) (u ++ r) v (by rw [wordInv_wordInv]; simpa using h1)
  simpa using h2

lemma nc_del {n : Nat} {R : List (Word n)} (r u v : Word n) (hr : InNormalClosure n R r)
    (h : InNormalClosure n R (u ++ r ++ v)) : InNormalClosure n R (u ++ v) := by
  have h1 := InNormalClosure.inv _ (InNormalClosure.conj u r hr)
  rw [wordInv_append, wordInv_append, wordInv_wordInv] at h1
  have h2 := InNormalClosure.mul _ _ h1 h
  have h3 := nc_del_triv (wordInv u) (u ++ wordInv r) (r ++ v)
    (by rw [wordInv_wordInv]; simpa using h2)
  have h4 := nc_del_triv (wordInv r) u v (by rw [wordInv_wordInv]; simpa using h3)
  simpa using h4

def substSig {m k : Nat} (f : Fin m → Word k) (s : SignedGen m) : Word k :=
  if s.pos then f s.idx else wordInv (f s.idx)

def sbst {m k : Nat} (f : Fin m → Word k) : Word m → Word k
  | [] => []
  | s :: rest => substSig f s ++ sbst f rest

lemma sbst_append {m k : Nat} (f : Fin m → Word k) (u v : Word m) :
    sbst f (u ++ v) = sbst f u ++ sbst f v := by
  induction u with
  | nil => rfl
  | cons s u ih => simp [sbst, ih]

lemma substSig_inv {m k : Nat} (f : Fin m → Word k) (s : SignedGen m) :
    substSig f s.inv = wordInv (substSig f s) := by
  cases s with
  | mk i p => cases p <;> simp [substSig, SignedGen.inv, wordInv_wordInv]

lemma sbst_wordInv {m k : Nat} (f : Fin m → Word k) (u : Word m) :
    sbst f (wordInv u) = wordInv (sbst f u) := by
  induction u with
  | nil => rfl
  | cons s u ih => simp [wordInv, sbst, sbst_append, ih, substSig_inv, wordInv_append]

lemma eval_sbst {G : Type} (grp : Grp G) {m k : Nat} (gen1 : Fin m → G) (gen2 : Fin k → G)
    (f : Fin m → Word k) (hf : ∀ i, evalWord grp gen2 (f i) = gen1 i) (u : Word m) :
    evalWord grp gen2 (sbst f u) = evalWord grp gen1 u := by
  induction u with
  | nil => rfl
  | cons s u ih =>
    simp only [sbst, evalWord, eval_append, ih]
    congr 1
    cases s with
    | mk i p => cases p <;> simp [substSig, evalSigned, eval_wordInv, hf]

lemma nc_sbst {m k : Nat} (f : Fin m → Word k) (R1 : List (Word m)) (R2 : List (Word k))
    (hR : ∀ r ∈ R1, sbst f r ∈ R2) (w : Word m) (h : InNormalClosure m R1 w) :
    InNormalClosure k R2 (sbst f w) := by
  have e : ∀ s : SignedGen m, sbst f [s, s.inv] = substSig f s ++ wordInv (substSig f s) := by
    intro s; simp [sbst, substSig_inv]
  induction h with
  | nil => exact InNormalClosure.nil
  | mem r hr => exact InNormalClosure.mem _ (hR r hr)
  | inv w _ ih => rw [sbst_wordInv]; exact InNormalClosure.inv _ ih
  | mul u v _ _ ihu ihv => rw [sbst_append]; exact InNormalClosure.mul _ _ ihu ihv
  | conj u w _ ih =>
    rw [sbst_append, sbst_append, sbst_wordInv]; exact InNormalClosure.conj _ _ ih
  | insertPair u v s _ ih =>
    rw [sbst_append] at ih
    rw [sbst_append, sbst_append, e]
    exact nc_ins_triv _ _ _ ih
  | cancelPair u v s _ ih =>
    rw [sbst_append, sbst_append, e] at ih
    rw [sbst_append]
    exact nc_del_triv _ _ _ ih

end P1

section P1b

lemma repl {k m : Nat} (w12 : Fin m → Word k) (w21 : Fin k → Word m) (R2 : List (Word k))
    (hrel : ∀ j : Fin k, ((⟨j, false⟩ : SignedGen k) :: sbst w12 (w21 j)) ∈ R2)
    (s : SignedGen k) (u v : Word k)
    (h : InNormalClosure k R2 (u ++ sbst w12 (substSig w21 s) ++ v)) :
    InNormalClosure k R2 (u ++ [s] ++ v) := by
  obtain ⟨j, p⟩ := s
  have hr := InNormalClosure.mem _ (hrel j)
  cases p with
  | true =>
    simp only [substSig, ↓reduceIte] at h
    have h1 := InNormalClosure.insertPair u (sbst w12 (w21 j) ++ v) ⟨j, true⟩ (by simpa using h)
    have h2 := nc_del (R := R2) _ (u ++ [⟨j, true⟩]) v hr (by simpa [SignedGen.inv] using h1)
    simpa using h2
  | false =>
    simp only [substSig, Bool.false_eq_true, ↓reduceIte, sbst_wordInv] at h
    have hr' := InNormalClosure.inv _ hr
    simp only [wordInv, SignedGen.inv, Bool.not_false] at hr'
    have h1 := InNormalClosure.insertPair (u ++ wordInv (sbst w12 (w21 j))) v ⟨j, true⟩ h
    have h2 := nc_del (R := R2) _ u ([⟨j, false⟩] ++ v) hr' (by simpa [SignedGen.inv] using h1)
    simpa using h2

lemma repl_all {k m : Nat} (w12 : Fin m → Word k) (w21 : Fin k → Word m) (R2 : List (Word k))
    (hrel : ∀ j : Fin k, ((⟨j, false⟩ : SignedGen k) :: sbst w12 (w21 j)) ∈ R2)
    (w u : Word k) (h : InNormalClosure k R2 (u ++ sbst w12 (sbst w21 w))) :
    InNormalClosure k R2 (u ++ w) := by
  induction w generalizing u with
  | nil => simpa [sbst] using h
  | cons s w ih =>
    have h1 : InNormalClosure k R2 (u ++ sbst w12 (substSig w21 s) ++ sbst w12 (sbst w21 w)) := by
      simpa [sbst, sbst_append] using h
    have h2 := repl w12 w21 R2 hrel s u _ h1
    have h3 := ih (u ++ [s]) (by simpa using h2)
    simpa using h3

theorem part1 : Part1FinitePresentationInvariance := by
  unfold Part1FinitePresentationInvariance
  intro G grp m k gen1 gen2 w12 w21 R1 h12 h21 hP
  have hrel : ∀ j : Fin k, ((⟨j, false⟩ : SignedGen k) :: sbst w12 (w21 j)) ∈
      (R1.map (sbst w12) ++ (List.finRange k).map
        (fun j => (⟨j, false⟩ : SignedGen k) :: sbst w12 (w21 j))) := by
    intro j
    exact List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩)
  have hR1 : ∀ r ∈ R1, sbst w12 r ∈ (R1.map (sbst w12) ++ (List.finRange k).map
      (fun j => (⟨j, false⟩ : SignedGen k) :: sbst w12 (w21 j))) := fun r hr =>
    List.mem_append_left _ (List.mem_map_of_mem hr)
  refine ⟨R1.map (sbst w12) ++ (List.finRange k).map
    (fun j => (⟨j, false⟩ : SignedGen k) :: sbst w12 (w21 j)), by simp, ?_⟩
  intro w
  constructor
  · intro hw
    have h1 : evalWord grp gen1 (sbst w21 w) = grp.one := by
      rw [eval_sbst grp gen2 gen1 w21 h21]; exact hw
    have h2 := nc_sbst w12 R1 _ hR1 _ ((hP _).1 h1)
    simpa using repl_all w12 w21 _ hrel w [] (by simpa using h2)
  · intro hw
    induction hw with
    | nil => rfl
    | mem r hr =>
      rcases List.mem_append.1 hr with h | h
      · obtain ⟨r1, hr1, rfl⟩ := List.mem_map.1 h
        rw [eval_sbst grp gen1 gen2 w12 h12]
        exact (hP r1).2 (InNormalClosure.mem _ hr1)
      · obtain ⟨j, -, rfl⟩ := List.mem_map.1 h
        simp only [evalWord, evalSigned, Bool.false_eq_true, ↓reduceIte]
        rw [eval_sbst grp gen1 gen2 w12 h12, h21, grp.inv_mul]
    | inv w _ ih => rw [eval_wordInv, ih, g_inv_one]
    | mul u v _ _ ihu ihv => rw [eval_append, ihu, ihv, grp.one_mul]
    | conj u w _ ih =>
      rw [eval_append, eval_append, ih, eval_wordInv, grp.mul_one, grp.mul_inv]
    | insertPair u v s _ ih =>
      rw [eval_append, eval_append, eval_pair, grp.mul_one, ← eval_append, ih]
    | cancelPair u v s _ ih =>
      rw [eval_append, eval_append, eval_pair, grp.mul_one, ← eval_append] at ih
      exact ih

end P1b

section P2

lemma g2_inv_inv (x : Gen2) : x.inv.inv = x := by cases x <;> rfl

lemma g2_inv_inj {x y : Gen2} (h : x.inv = y.inv) : x = y := by
  rw [← g2_inv_inv x, h, g2_inv_inv]

def pl : List Gen2 → List Gen2 → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | x :: xs, y :: ys => if x = y then pl xs ys + 1 else 0

lemma red_tail {x : Gen2} {l : List Gen2} (h : IsReduced2 (x :: l)) : IsReduced2 l := by
  cases l with
  | nil => trivial
  | cons y l => exact h.2

lemma mul_snoc (L : List Gen2) (z : Gen2) (v : List Gen2) :
    f2MulList (L ++ [z]) v = f2MulList L (f2Cons z v) := by
  simp [f2MulList, f2AppendRev]

lemma pl_zero_of {x : Gen2} {u v : List Gen2} (hu : IsReduced2 (x :: u)) :
    pl u (x.inv :: v) = 0 := by
  cases u with
  | nil => rfl
  | cons z u =>
    have h1 : x ≠ z.inv := hu.1
    simp only [pl]
    rw [if_neg]
    intro h; apply h1; rw [h, g2_inv_inv]

lemma core (u : List Gen2) : ∀ v : List Gen2, IsReduced2 u → IsReduced2 v →
    (f2MulList (f2InvList u) v).length + 2 * pl u v = u.length + v.length := by
  induction u with
  | nil => intro v _ _; simp [f2InvList, f2MulList, f2AppendRev, pl]
  | cons x u ih =>
    intro v hu hv
    rw [show f2InvList (x :: u) = f2InvList u ++ [x.inv] from rfl, mul_snoc]
    rcases v with _ | ⟨y, v⟩
    · have h1 := ih [x.inv] (red_tail hu) trivial
      rw [pl_zero_of hu] at h1
      simp only [f2Cons, pl, List.length_cons, List.length_nil] at h1 ⊢
      omega
    · by_cases hxy : x = y
      · subst hxy
        have h1 := ih v (red_tail hu) (red_tail hv)
        simp [f2Cons, pl] at h1 ⊢
        omega
      · have hne : x.inv ≠ y.inv := fun h => hxy (g2_inv_inj h)
        have hv' : IsReduced2 (x.inv :: y :: v) := ⟨hne, hv⟩
        have h1 := ih (x.inv :: y :: v) (red_tail hu) hv'
        rw [pl_zero_of hu] at h1
        simp only [f2Cons, if_neg hne, pl, if_neg hxy, List.length_cons] at h1 ⊢
        omega

lemma pl_self (a : List Gen2) : pl a a = a.length := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [pl, ih]

lemma pl_comm (a : List Gen2) : ∀ b : List Gen2, pl a b = pl b a := by
  induction a with
  | nil => intro b; cases b <;> rfl
  | cons x a ih =>
    intro b
    cases b with
    | nil => rfl
    | cons y b =>
      by_cases h : x = y
      · subst h; simp [pl, ih]
      · simp [pl, h, Ne.symm h]

lemma pl_le_left (a : List Gen2) : ∀ b : List Gen2, pl a b ≤ a.length := by
  induction a with
  | nil => intro b; simp [pl]
  | cons x a ih =>
    intro b
    cases b with
    | nil => simp [pl]
    | cons y b =>
      have := ih b
      simp only [pl, List.length_cons]
      split_ifs <;> omega

lemma pl_le_right (a b : List Gen2) : pl a b ≤ b.length := by
  rw [pl_comm]; exact pl_le_left b a

lemma pl_ultra (a : List Gen2) : ∀ b c : List Gen2, min (pl a c) (pl c b) ≤ pl a b := by
  induction a with
  | nil => intro b c; simp [pl]
  | cons x a ih =>
    intro b c
    rcases b with _ | ⟨y, b⟩ <;> rcases c with _ | ⟨z, c⟩
    · simp [pl]
    · simp only [pl]; omega
    · simp [pl]
    · by_cases hxz : x = z
      · by_cases hzy : z = y
        · subst hxz; subst hzy
          have := ih b c
          simp [pl] <;> omega
        · simp [pl, hzy]
      · simp [pl, hxz]

lemma dist_eq (u v : Free2) :
    f2Dist u.val v.val + 2 * pl u.val v.val = u.val.length + v.val.length :=
  core u.val v.val u.2 v.2

theorem part2_metric :
    (∀ u : Free2, f2Dist u.val u.val = 0) ∧
    (∀ u v : Free2, f2Dist u.val v.val = f2Dist v.val u.val) ∧
    (∀ u v w : Free2, f2Dist u.val w.val ≤ f2Dist u.val v.val + f2Dist v.val w.val) ∧
    (∀ u v w x : Free2,
      f2Dist u.val x.val + f2Dist x.val v.val = f2Dist u.val v.val →
      f2Dist u.val x.val + f2Dist x.val w.val = f2Dist u.val w.val ∨
      f2Dist v.val x.val + f2Dist x.val w.val = f2Dist v.val w.val) := by
  refine ⟨fun u => ?_, fun u v => ?_, fun u v w => ?_, fun u v w x hx => ?_⟩
  · have := dist_eq u u; rw [pl_self] at this; omega
  · have h1 := dist_eq u v; have h2 := dist_eq v u; rw [pl_comm] at h2; omega
  · have h1 := dist_eq u v; have h2 := dist_eq v w; have h3 := dist_eq u w
    have := pl_ultra u.val w.val v.val
    have := pl_le_left v.val w.val; have := pl_le_right u.val v.val
    omega
  · have d1 := dist_eq u x; have d2 := dist_eq x v; have d3 := dist_eq u v
    have d4 := dist_eq x w; have d5 := dist_eq u w; have d6 := dist_eq v x
    have d7 := dist_eq v w
    have c1 := pl_comm x.val v.val; have c2 := pl_comm w.val u.val
    have c3 := pl_comm x.val w.val; have c4 := pl_comm w.val v.val
    have c5 := pl_comm v.val u.val
    have b1 := pl_le_right u.val x.val; have b2 := pl_le_right v.val x.val
    have b3 := pl_le_right w.val x.val
    have t1 := pl_ultra u.val v.val x.val
    have t2 := pl_ultra u.val w.val x.val
    have t3 := pl_ultra w.val x.val u.val
    have t4 := pl_ultra v.val w.val x.val
    have t5 := pl_ultra w.val x.val v.val
    have t6 := pl_ultra u.val v.val w.val
    have t7 := pl_ultra v.val w.val u.val
    have t8 := pl_ultra u.val w.val v.val
    omega

end P2

section P2e

lemma inv_append2 (a b : List Gen2) : f2InvList (a ++ b) = f2InvList b ++ f2InvList a := by
  induction a with
  | nil => simp [f2InvList]
  | cons x a ih => simp [f2InvList, ih]

lemma inv_inv_list (a : List Gen2) : f2InvList (f2InvList a) = a := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [f2InvList, inv_append2, ih, g2_inv_inv]

lemma len_inv (a : List Gen2) : (f2InvList a).length = a.length := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [f2InvList, ih]

lemma red_snoc (l : List Gen2) (z : Gen2) (hl : IsReduced2 l)
    (hz : ∀ y, l.getLast? = some y → y ≠ z.inv) : IsReduced2 (l ++ [z]) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    cases l with
    | nil => exact ⟨hz x rfl, trivial⟩
    | cons y l =>
      exact ⟨hl.1, ih hl.2 (fun w hw => hz w (by simpa [List.getLast?_cons_cons] using hw))⟩

lemma red_inv (a : List Gen2) (ha : IsReduced2 a) : IsReduced2 (f2InvList a) := by
  induction a with
  | nil => trivial
  | cons x a ih =>
    show IsReduced2 (f2InvList a ++ [x.inv])
    refine red_snoc _ _ (ih (red_tail ha)) (fun y hy => ?_)
    cases a with
    | nil => simp [f2InvList] at hy
    | cons z a =>
      have h1 : x ≠ z.inv := ha.1
      have h2 : (f2InvList (z :: a)).getLast? = some z.inv := by
        show (f2InvList a ++ [z.inv]).getLast? = some z.inv
        simp
      rw [h2] at hy
      cases hy
      rw [g2_inv_inv]
      exact Ne.symm h1

lemma cone_len (g h : List Gen2) : coneType f2Dist [] f2MulList g h ↔
    (f2MulList g h).length = g.length + h.length := Iff.rfl

lemma cone_pl (g h : List Gen2) (hg : IsReduced2 g) (hh : IsReduced2 h) :
    coneType f2Dist [] f2MulList g h ↔ pl (f2InvList g) h = 0 := by
  have := core (f2InvList g) h (red_inv g hg) hh
  rw [inv_inv_list, len_inv] at this
  rw [cone_len]
  omega

lemma pl_head (y : Gen2) (L h : List Gen2) : pl (y :: L) h = 0 ↔ pl [y] h = 0 := by
  cases h with
  | nil => simp [pl]
  | cons z h => by_cases hyz : y = z <;> simp [pl, hyz]

def repL (i : Fin 5) : List Gen2 :=
  match i.val with
  | 0 => []
  | 1 => [Gen2.a]
  | 2 => [Gen2.aInv]
  | 3 => [Gen2.b]
  | _ => [Gen2.bInv]

lemma repL_red (i : Fin 5) : IsReduced2 (repL i) := by
  unfold repL; split <;> trivial

def idx5 : Gen2 → Fin 5
  | .a => 1
  | .aInv => 2
  | .b => 3
  | .bInv => 4

lemma repL_idx (y : Gen2) : repL (idx5 y) = [y] := by cases y <;> rfl

def wit5 (i j : Fin 5) : List Gen2 :=
  if i.val = 0 then f2InvList (repL j) else f2InvList (repL i)

lemma wit5_spec : ∀ i j : Fin 5, i ≠ j →
    ¬ ((f2MulList (repL i) (wit5 i j)).length = (repL i).length + (wit5 i j).length ↔
       (f2MulList (repL j) (wit5 i j)).length = (repL j).length + (wit5 i j).length) := by
  decide

theorem part2_cones : ∃ rep : Fin 5 → Free2,
    (∀ g : Free2, ∃ i : Fin 5, ∀ h : Free2,
        coneType f2Dist [] f2MulList g.val h.val ↔
        coneType f2Dist [] f2MulList (rep i).val h.val) ∧
    (∀ i j : Fin 5, i ≠ j →
        ∃ h : Free2,
          ¬ (coneType f2Dist [] f2MulList (rep i).val h.val ↔
             coneType f2Dist [] f2MulList (rep j).val h.val)) := by
  refine ⟨fun i => ⟨repL i, repL_red i⟩, fun g => ?_, fun i j hij => ?_⟩
  · rcases hg : f2InvList g.val with _ | ⟨y, L⟩
    · refine ⟨0, fun h => ?_⟩
      rw [cone_pl _ _ g.2 h.2, cone_pl _ _ (repL_red 0) h.2, hg]
      rfl
    · refine ⟨idx5 y.inv, fun h => ?_⟩
      rw [cone_pl _ _ g.2 h.2, cone_pl _ _ (repL_red _) h.2, hg]
      simp only [repL_idx]
      rw [show f2InvList [y.inv] = [y] by simp [f2InvList, g2_inv_inv], pl_head]
  · refine ⟨⟨wit5 i j, ?_⟩, ?_⟩
    · unfold wit5; split_ifs <;> exact red_inv _ (repL_red _)
    · rw [cone_len, cone_len]; exact wit5_spec i j hij

theorem part2 : Part2FreeGroupHyperbolicAndFiveCones := by
  unfold Part2FreeGroupHyperbolicAndFiveCones
  obtain ⟨h1, h2, h3, h4⟩ := part2_metric
  exact ⟨h1, h2, h3, h4, part2_cones⟩

end P2e

section P4

def nmv : List LampGen → ℕ
  | [] => 0
  | LampGen.right :: w => nmv w + 1
  | LampGen.left :: w => nmv w + 1
  | LampGen.flip :: w => nmv w

def nfl : List LampGen → ℕ
  | [] => 0
  | LampGen.right :: w => nfl w
  | LampGen.left :: w => nfl w
  | LampGen.flip :: w => nfl w + 1

lemma len_split (w : List LampGen) : w.length = nmv w + nfl w := by
  induction w with
  | nil => rfl
  | cons c w ih => cases c <;> simp only [nmv, nfl, List.length_cons, ih] <;> omega

lemma toggle_len (x : Int) (l : List Int) : (toggleLamp x l).length ≤ l.length + 1 := by
  induction l with
  | nil => simp [toggleLamp]
  | cons y l ih => simp only [toggleLamp]; split_ifs <;> simp <;> omega

lemma toggle_mem {x y : Int} (h : y ≠ x) (l : List Int) : y ∈ toggleLamp x l ↔ y ∈ l := by
  induction l with
  | nil => simp [toggleLamp, h]
  | cons z l ih =>
    simp only [toggleLamp]
    split_ifs with h1 h2
    · simp [h]
    · subst h2; simp [h]
    · simp [ih]

lemma lampB (w : List LampGen) : ∀ s : LampElem,
    ((w.foldl lampStep s).2 - s.2).natAbs ≤ nmv w := by
  induction w with
  | nil => intro s; simp [nmv]
  | cons c w ih =>
    intro s
    have h := ih (lampStep s c)
    rw [List.foldl_cons]
    cases c <;> simp only [lampStep, nmv] at h ⊢ <;> omega

lemma lampA (w : List LampGen) : ∀ s : LampElem,
    (w.foldl lampStep s).1.length ≤ s.1.length + nfl w := by
  induction w with
  | nil => intro s; simp [nfl]
  | cons c w ih =>
    intro s
    have h := ih (lampStep s c)
    have ht := toggle_len s.2 s.1
    rw [List.foldl_cons]
    cases c <;> simp only [lampStep, nfl] at h ⊢ <;> omega

lemma lampC (w : List LampGen) : ∀ (s : LampElem) (x : Int), x ∈ (w.foldl lampStep s).1 →
    x ∉ s.1 → (x - s.2).natAbs + (x - (w.foldl lampStep s).2).natAbs ≤ nmv w := by
  induction w with
  | nil => intro s x h1 h2; exact absurd h1 h2
  | cons c w ih =>
    intro s x h1 h2
    rw [List.foldl_cons] at h1 ⊢
    cases c
    · have := ih (lampStep s LampGen.right) x h1 (by simpa [lampStep] using h2)
      simp only [lampStep, nmv] at this ⊢
      omega
    · have := ih (lampStep s LampGen.left) x h1 (by simpa [lampStep] using h2)
      simp only [lampStep, nmv] at this ⊢
      omega
    · by_cases hx : x = s.2
      · have := lampB w (lampStep s LampGen.flip)
        simp only [lampStep, nmv] at this ⊢
        omega
      · have h3 : x ∉ (lampStep s LampGen.flip).1 := by
          show x ∉ toggleLamp s.2 s.1
          rw [toggle_mem hx]; exact h2
        have := ih (lampStep s LampGen.flip) x h1 h3
        simp only [lampStep, nmv] at this ⊢
        omega

lemma lamp_lower (w : List LampGen) (x : Int) (hx : x ∈ (evalLampWord w).1) :
    (evalLampWord w).1.length + x.natAbs + (x - (evalLampWord w).2).natAbs ≤ w.length := by
  unfold evalLampWord at hx ⊢
  have hA := lampA w lampOne
  have hC := lampC w lampOne x hx (by simp [lampOne])
  have hl := len_split w
  have e1 : lampOne.1.length = 0 := rfl
  have e2 : lampOne.2 = 0 := rfl
  rw [e2, sub_zero] at hC
  omega

def gK (k : ℕ) : LampElem := ([0, (k : ℤ)], (k : ℤ))
def hM (m : ℕ) : LampElem := ([-(m : ℤ)], -(m : ℤ))

lemma fold_right (k : ℕ) : ∀ s : LampElem,
    (List.replicate k LampGen.right).foldl lampStep s = (s.1, s.2 + k) := by
  induction k with
  | zero => intro s; simp
  | succ k ih =>
    intro s
    rw [List.replicate_succ, List.foldl_cons, ih]
    simp only [lampStep, Prod.mk.injEq, true_and]
    push_cast; ring

lemma fold_left (k : ℕ) : ∀ s : LampElem,
    (List.replicate k LampGen.left).foldl lampStep s = (s.1, s.2 - k) := by
  induction k with
  | zero => intro s; simp
  | succ k ih =>
    intro s
    rw [List.replicate_succ, List.foldl_cons, ih]
    simp only [lampStep, Prod.mk.injEq, true_and]
    push_cast; ring

lemma toggle_single_gt {x y : ℤ} (h : y < x) : toggleLamp x [y] = [y, x] := by
  unfold toggleLamp
  rw [if_neg (not_lt.2 h.le), if_neg (ne_of_gt h)]
  rfl

lemma eval_g (k : ℕ) (hk : 1 ≤ k) :
    evalLampWord (LampGen.flip :: (List.replicate k LampGen.right ++ [LampGen.flip])) = gK k := by
  have h0 : ((0:ℤ)) < k := by omega
  unfold evalLampWord
  rw [List.foldl_cons, List.foldl_append, fold_right]
  show lampStep ((lampStep lampOne LampGen.flip).1, (lampStep lampOne LampGen.flip).2 + k)
    LampGen.flip = gK k
  simp only [lampStep, lampOne, gK, zero_add]
  rw [show toggleLamp 0 [] = [0] from rfl, toggle_single_gt h0]

lemma eval_h (m : ℕ) : evalLampWord (List.replicate m LampGen.left ++ [LampGen.flip]) = hM m := by
  unfold evalLampWord
  rw [List.foldl_append, fold_left]
  show lampStep (lampOne.1, lampOne.2 - m) LampGen.flip = hM m
  simp only [lampStep, lampOne, hM, zero_sub]
  rfl

lemma eval_gh (k m : ℕ) (hk : 1 ≤ k) :
    evalLampWord (LampGen.flip :: (List.replicate k LampGen.right ++
      (LampGen.flip :: (List.replicate m LampGen.left ++ [LampGen.flip])))) =
    (toggleLamp ((k:ℤ) - m) [0, (k:ℤ)], (k:ℤ) - m) := by
  have h0 : ((0:ℤ)) < k := by omega
  unfold evalLampWord
  rw [List.foldl_cons, List.foldl_append, fold_right, List.foldl_cons, List.foldl_append,
    fold_left]
  show lampStep (_, _) LampGen.flip = _
  simp only [lampStep, lampOne, zero_add]
  rw [show toggleLamp 0 [] = [0] from rfl, toggle_single_gt h0]

lemma eval_short (k : ℕ) : evalLampWord (List.replicate k LampGen.right ++
    (LampGen.flip :: List.replicate k LampGen.left)) = ([(k:ℤ)], 0) := by
  unfold evalLampWord
  rw [List.foldl_append, fold_right, List.foldl_cons, fold_left]
  simp only [lampStep, lampOne, zero_add, sub_self]
  rfl

lemma mul_gh (k m : ℕ) :
    lampMul (gK k) (hM m) = (toggleLamp ((k:ℤ) - m) [0, (k:ℤ)], (k:ℤ) - m) := by
  simp only [lampMul, gK, hM, List.map_cons, List.map_nil, toggleMany]
  rw [show -(m:ℤ) + k = k - m by ring, show (k:ℤ) + -m = k - m by ring]

lemma wl_g (k : ℕ) (hk : 1 ≤ k) : IsLampWordLen (gK k) (k + 2) := by
  unfold IsLampWordLen
  refine ⟨⟨_, eval_g k hk, by simp⟩, fun w hw => ?_⟩
  have := lamp_lower w (k : ℤ) (by rw [hw]; simp [gK])
  rw [hw] at this
  simp [gK] at this
  omega

lemma wl_h (m : ℕ) : IsLampWordLen (hM m) (m + 1) := by
  unfold IsLampWordLen
  refine ⟨⟨_, eval_h m, by simp⟩, fun w hw => ?_⟩
  have := lamp_lower w (-(m : ℤ)) (by rw [hw]; simp [hM])
  rw [hw] at this
  simp [hM] at this
  omega

lemma wl_unique {s : LampElem} {d1 d2 : ℕ} (h1 : IsLampWordLen s d1)
    (h2 : IsLampWordLen s d2) : d1 = d2 := by
  obtain ⟨⟨w1, e1, l1⟩, b1⟩ := h1
  obtain ⟨⟨w2, e2, l2⟩, b2⟩ := h2
  have := b1 w2 e2; have := b2 w1 e1; omega

lemma cone_gh (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) : InLampCone (gK k) (hM m) ↔ m ≠ k := by
  constructor
  · rintro ⟨dg, dh, hg, hh, hgh⟩ hmk
    rw [hmk] at hh hgh
    have e1 := wl_unique hg (wl_g k hk)
    have e2 := wl_unique hh (wl_h k)
    obtain ⟨-, hb⟩ := hgh
    have := hb (List.replicate k LampGen.right ++ (LampGen.flip :: List.replicate k LampGen.left))
      (by rw [eval_short, mul_gh]; simp [toggleLamp])
    simp at this
    omega
  · intro hmk
    refine ⟨k + 2, m + 1, wl_g k hk, wl_h m, ?_⟩
    unfold IsLampWordLen
    refine ⟨⟨LampGen.flip :: (List.replicate k LampGen.right ++
      (LampGen.flip :: (List.replicate m LampGen.left ++ [LampGen.flip]))),
      by rw [eval_gh k m hk, mul_gh], by simp; omega⟩, fun w hw => ?_⟩
    rw [mul_gh] at hw
    have hmem : (k:ℤ) ∈ (evalLampWord w).1 := by
      rw [hw]
      show (k:ℤ) ∈ toggleLamp ((k:ℤ) - m) [0, (k:ℤ)]
      rw [toggle_mem (x := (k:ℤ) - m) (y := (k:ℤ)) (by omega)]
      simp
    have hlen : (toggleLamp ((k:ℤ) - m) [0, (k:ℤ)]).length = 3 := by
      simp only [toggleLamp]
      split_ifs <;> simp <;> omega
    have := lamp_lower w (k:ℤ) hmem
    rw [hw] at this
    simp only [hlen] at this
    omega

theorem part4 : Part4LamplighterInfiniteConeTypes := by
  unfold Part4LamplighterInfiniteConeTypes
  refine ⟨gK, hM, fun k hk => ⟨wl_g k hk, wl_h k⟩, fun k m hk hm => cone_gh k m hk hm, ?_⟩
  intro k1 k2 h1 h2 hne
  refine ⟨hM k1, fun hiff => ?_⟩
  have a1 := (cone_gh k1 k1 h1 h1).1
  have a2 := (cone_gh k2 k1 h2 h1).2 hne
  exact a1 (hiff.2 a2) rfl

end P4

end OMA.W48f

theorem OMA.solution : type_of% @OMA.S_mo_270703.main := by
  exact ⟨OMA.W48f.part1, OMA.W48f.part2, OMA.W48f.part3, OMA.W48f.part4⟩
