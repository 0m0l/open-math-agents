import OMAStatements.S_mo_270703
import Mathlib.Tactic

open OMA.S_mo_270703

namespace Transfer

variable {n m : Nat} {G : Type} (a : Grp G) (g : Fin n → G)

lemma ii (s : SignedGen n) : s.inv.inv = s := by
  simp [SignedGen.inv]

lemma ia (u v : Word n) : wordInv (u ++ v) = wordInv v ++ wordInv u := by
  induction u <;> simp [wordInv, *, List.append_assoc]

lemma iw (u : Word n) : wordInv (wordInv u) = u := by
  induction u <;> simp [wordInv, ia, ii, *]

lemma ea (u v : Word n) :
    evalWord a g (u ++ v) = a.mul (evalWord a g u) (evalWord a g v) := by
  induction u <;> simp [evalWord, a.one_mul, a.mul_assoc, *]

lemma uniqueInv {x y : G} (h : a.mul x y = a.one) : y = a.inv x := by
  rw [← a.one_mul y, ← a.inv_mul x, a.mul_assoc, h, a.mul_one]

lemma pair (s : SignedGen n) :
    a.mul (evalSigned a g s) (evalSigned a g s.inv) = a.one := by
  rcases s with ⟨i, _ | _⟩ <;> simp [evalSigned, SignedGen.inv, a.mul_inv, a.inv_mul]

lemma ei (w : Word n) : evalWord a g (wordInv w) = a.inv (evalWord a g w) := by
  apply uniqueInv
  induction w with
  | nil => exact a.one_mul _
  | cons s w ih =>
    rw [wordInv, ea, evalWord, evalWord, evalWord, a.mul_one, a.mul_assoc,
      ← a.mul_assoc (evalWord a g w), ih, a.one_mul, pair]

lemma ep (u v : Word n) (s : SignedGen n) :
    evalWord a g (u ++ [s, s.inv] ++ v) = evalWord a g (u ++ v) := by
  simp only [ea, evalWord, a.mul_one, pair]

lemma sound {R : List (Word n)} (hr : ∀ r ∈ R, evalWord a g r = a.one)
    {w} (h : InNormalClosure n R w) : evalWord a g w = a.one := by
  induction h with
  | nil => rfl
  | mem r h => exact hr r h
  | inv w _ ih => rw [ei, ih, ← uniqueInv a (a.one_mul a.one)]
  | mul u v _ _ hu hv => rw [ea, hu, hv, a.one_mul]
  | conj u w _ ih => rw [ea, ea, ei, ih, a.mul_one, a.mul_inv]
  | insertPair u v s _ ih => rwa [ep]
  | cancelPair u v s _ ih => rwa [ep] at ih

def letter (f : Fin m → Word n) (s : SignedGen m) :=
  if s.pos then f s.idx else wordInv (f s.idx)

def sub (f : Fin m → Word n) (w : Word m) := w.flatMap (letter f)

variable (f : Fin m → Word n)

lemma li (s : SignedGen m) : letter f s.inv = wordInv (letter f s) := by
  rcases s with ⟨i, _ | _⟩ <;> simp [letter, SignedGen.inv, iw]

lemma sa (u v : Word m) : sub f (u ++ v) = sub f u ++ sub f v := by
  simp [sub]

lemma si (w : Word m) : sub f (wordInv w) = wordInv (sub f w) := by
  unfold sub
  induction w <;> simp [wordInv, ia, li, *]

lemma es (b : Fin m → G) (hf : ∀ i, evalWord a g (f i) = b i) (w : Word m) :
    evalWord a g (sub f w) = evalWord a b w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    change evalWord a g (letter f s ++ sub f w) = _
    rw [ea, ih, evalWord]
    simp [letter, evalSigned, apply_ite (evalWord a g), ei, hf]

variable {R : List (Word n)}

lemma strip (u v t : Word n) :
    InNormalClosure n R (u ++ t ++ wordInv t ++ v) ↔ InNormalClosure n R (u ++ v) := by
  induction t generalizing u v with
  | nil => simp [wordInv]
  | cons s t ih =>
    rw [show u ++ (s :: t) ++ wordInv (s :: t) ++ v =
        (u ++ [s]) ++ t ++ wordInv t ++ ([s.inv] ++ v) by simp [wordInv],
      ih, show u ++ [s] ++ ([s.inv] ++ v) = u ++ [s, s.inv] ++ v by simp]
    exact ⟨.cancelPair u v s, .insertPair u v s⟩

lemma transport {S : List (Word m)} (h : ∀ r ∈ S, InNormalClosure n R (sub f r))
    {w} (hw : InNormalClosure m S w) : InNormalClosure n R (sub f w) := by
  induction hw with
  | nil => exact .nil
  | mem r hr => exact h r hr
  | inv w _ ih => rw [si]; exact .inv _ ih
  | mul u v _ _ hu hv => rw [sa]; exact .mul _ _ hu hv
  | conj u v _ ih => rw [sa, sa, si]; exact .conj _ _ ih
  | insertPair u v s _ ih =>
    rw [sa, sa, show sub f [s, s.inv] = letter f s ++ wordInv (letter f s) by simp [sub, li],
      ← List.append_assoc, strip, ← sa]
    exact ih
  | cancelPair u v s _ ih =>
    rw [sa, sa, show sub f [s, s.inv] = letter f s ++ wordInv (letter f s) by simp [sub, li],
      ← List.append_assoc, strip, ← sa] at ih
    exact ih

def rel (d : Fin n → Word m) (i : Fin n) : Word n :=
  [⟨i, true⟩] ++ wordInv (sub f (d i))

lemma back (d : Fin n → Word m) (hr : ∀ i, InNormalClosure n R (rel f d i))
    (w : Word n) : InNormalClosure n R (sub f (sub d w)) → InNormalClosure n R w := by
  have step (s : SignedGen n) :
      InNormalClosure n R ([s] ++ wordInv (sub f (letter d s))) := by
    rcases s with ⟨i, _ | _⟩
    · have h := InNormalClosure.conj [⟨i, false⟩] _ (.inv _ (hr i))
      have c := InNormalClosure.cancelPair ([⟨i, false⟩] ++ sub f (d i)) [] ⟨i, false⟩
        (R := R)
      simp [rel, iw, wordInv, SignedGen.inv] at h c
      simpa [letter, si, iw] using c h
    · exact hr i
  suffices ∀ v : Word n, InNormalClosure n R (v ++ sub f (sub d w)) →
      InNormalClosure n R (v ++ w) from this []
  induction w with
  | nil => exact fun _ h => h
  | cons s w ih =>
    intro v h
    let t := sub f (letter d s)
    let z := sub f (sub d w)
    have h' : InNormalClosure n R (v ++ (t ++ z)) := by
      change InNormalClosure n R (v ++ sub f (letter d s ++ sub d w)) at h
      rwa [sa] at h
    have H := InNormalClosure.mul _ _ (.conj v _ (step s)) h'
    have strip' (u b x : Word n) :
        InNormalClosure n R (u ++ wordInv x ++ x ++ b) → InNormalClosure n R (u ++ b) := by
      simpa only [iw] using (strip (R := R) u b (wordInv x)).mp
    have H' := strip' (v ++ [s] ++ wordInv t) (t ++ z) v (by
      simpa only [t, List.append_assoc] using H)
    have H'' := strip' (v ++ [s]) z t (by simpa only [List.append_assoc] using H')
    simpa using ih (v ++ [s]) H''

lemma firstPart : Part1FinitePresentationInvariance := by
  intro G a m k b g f d S hf hd hp
  let R := S.map (sub f) ++ List.ofFn (rel f d)
  have old (r) (h : r ∈ S) : InNormalClosure k R (sub f r) :=
    .mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨r,h,rfl⟩))
  have new (i) : InNormalClosure k R (rel f d i) :=
    .mem _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  refine ⟨R, by simp [R], fun w => ⟨fun h => back f d new w
    (transport f old ((hp _).mp (by rwa [es a b d g hd]))), sound a g ?_⟩⟩
  intro r h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    rw [es a g f b hf]
    exact (hp x).mpr (.mem x hx)
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    rw [rel, ea, ei, es a g f b hf, hd]
    simp [evalWord, evalSigned, a.mul_one, a.mul_inv]

lemma gi (x : Gen2) : x.inv.inv = x := by cases x <;> rfl

lemma tailR {x : Gen2} {u} (h : IsReduced2 (x :: u)) : IsReduced2 u := by
  cases u with
  | nil => trivial
  | cons y ys => exact h.2

lemma invRev (u : List Gen2) : (f2InvList u).reverse = u.map Gen2.inv := by
  induction u <;> simp [f2InvList, *]

lemma diff (u v : List Gen2) (x : Gen2) (h : IsReduced2 (x :: u)) :
    (f2AppendRev (u.map Gen2.inv) (x.inv :: v)).length = u.length + 1 + v.length := by
  induction u generalizing x v with
  | nil => simp [f2AppendRev, Nat.add_comm]
  | cons y u ih =>
    have ne : y.inv ≠ x := Ne.symm h.1
    rw [List.map_cons, f2AppendRev, f2Cons, gi, if_neg ne, ih _ _ (tailR h)]
    simp
    omega

def common : List Gen2 → List Gen2 → Nat
  | x :: u, y :: v => if x = y then common u v + 1 else 0
  | _, _ => 0

lemma distance (u v : List Gen2) (h : IsReduced2 u) :
    f2Dist u v + 2 * common u v = u.length + v.length := by
  unfold f2Dist f2MulList
  rw [invRev]
  induction u generalizing v with
  | nil => simp [common, f2AppendRev]
  | cons x u ih =>
    cases v with
    | nil =>
      rw [List.map_cons, f2AppendRev, f2Cons, diff u [] x h]
      simp [common]
    | cons y v =>
      rw [List.map_cons, f2AppendRev, f2Cons, common]
      by_cases e : x = y
      · subst y
        simp only [if_true, List.length_cons]
        have := ih v (tailR h)
        omega
      · have ne : x.inv ≠ y.inv := fun he => e (by simpa [gi] using congrArg Gen2.inv he)
        rw [if_neg ne, if_neg e, diff _ _ _ h]
        simp only [List.length_cons]
        omega

lemma cself (u : List Gen2) : common u u = u.length := by
  induction u <;> simp [common, *]

lemma csym (u v : List Gen2) : common u v = common v u := by
  induction u generalizing v <;> cases v <;> simp [common, *, eq_comm]

lemma cle (u v : List Gen2) : common u v ≤ u.length := by
  induction u generalizing v <;> cases v <;> simp [common]
  split <;> simp [*]

lemma ctri (u v w : List Gen2) :
    common u v ≤ common u w ∨ common v w ≤ common u w := by
  induction u generalizing v w with
  | nil => simp [common]
  | cons x u ih =>
    cases v with
    | nil => simp [common]
    | cons y v =>
      cases w with
      | nil => simp [common]
      | cons z w =>
        by_cases e : x = y
        · subst y
          by_cases e : x = z
          · subst z
            simpa [common] using ih v w
          · simp [common, e]
        · simp [common, e]

lemma treeIneq (u v w x : List Gen2) :
    common u v + common w x ≥ common u w + common v x ∨
    common u v + common w x ≥ common u x + common v w := by
  have t (a b c) :
      (common a b ≤ common a c ∨ common b c ≤ common a c) ∧
      (common a c ≤ common a b ∨ common b c ≤ common a b) ∧
      (common a b ≤ common b c ∨ common a c ≤ common b c) := by
    refine ⟨ctri a b c, ?_, ?_⟩
    · simpa only [csym c b] using ctri a c b
    · simpa only [csym b a] using ctri b a c
  have t₁ := t u v w
  have t₂ := t u v x
  have t₃ := t u w x
  have t₄ := t v w x
  omega

lemma dsym (u v : Free2) : f2Dist u.val v.val = f2Dist v.val u.val := by
  have h := distance u.val v.val u.property
  have h' := distance v.val u.val v.property
  rw [csym] at h'
  omega

lemma dtri (u v w : Free2) :
    f2Dist u.val w.val ≤ f2Dist u.val v.val + f2Dist v.val w.val := by
  have := distance u.val v.val u.property
  have := distance u.val w.val u.property
  have := distance v.val w.val v.property
  have := cle v.val w.val
  have h := cle v.val u.val
  rw [csym] at h
  have := ctri u.val v.val w.val
  omega

lemma thin (u v w x : Free2)
    (h : f2Dist u.val x.val + f2Dist x.val v.val = f2Dist u.val v.val) :
    f2Dist u.val x.val + f2Dist x.val w.val = f2Dist u.val w.val ∨
    f2Dist v.val x.val + f2Dist x.val w.val = f2Dist v.val w.val := by
  rw [dsym x v] at h
  rw [dsym x w]
  have := distance u.val v.val u.property
  have := distance u.val w.val u.property
  have := distance u.val x.val u.property
  have := distance v.val w.val v.property
  have := distance v.val x.val v.property
  have := distance w.val x.val w.property
  have hu := dtri u x w
  have hv := dtri v x w
  rw [dsym x w] at hu hv
  have := treeIneq u.val v.val w.val x.val
  omega

lemma consMul (x : Gen2) (u v : List Gen2) :
    f2MulList (x :: u) v = f2Cons x (f2MulList u v) := by
  unfold f2MulList
  rw [List.reverse_cons]
  generalize u.reverse = l
  induction l generalizing v with
  | nil => rfl
  | cons y l ih => exact ih (f2Cons y v)

lemma boundMul (u v : List Gen2) :
    (f2MulList u v).length ≤ u.length + v.length ∧
    ((f2MulList u v).length = u.length + v.length → f2MulList u v = u ++ v) := by
  induction u with
  | nil => exact ⟨le_rfl.trans (by simp [f2MulList, f2AppendRev]), fun _ => rfl⟩
  | cons x u ih =>
    rw [consMul, List.length_cons, List.cons_append]
    obtain ⟨b,e⟩ := ih
    cases h : f2MulList u v with
    | nil =>
      rw [h] at b e
      simp only [f2Cons, List.length_cons, List.length_nil] at *
      exact ⟨by omega, fun q => congrArg (List.cons x) (e (by omega))⟩
    | cons y l =>
      rw [h] at b e
      simp only [f2Cons, List.length_cons] at *
      split
      · exact ⟨by omega, by omega⟩
      · simp only [List.length_cons]
        exact ⟨by omega, fun q => congrArg (List.cons x) (e (by omega))⟩

def full (u v : List Gen2) := (f2MulList u v).length = u.length + v.length

lemma dropHead (x y : Gen2) (u v : List Gen2) (h : x ≠ y.inv) :
    full (x :: y :: u) v ↔ full (y :: u) v := by
  unfold full
  rw [consMul, List.length_cons]
  obtain ⟨b,e⟩ := boundMul (y :: u) v
  constructor
  · intro q
    have d (l : List Gen2) : (f2Cons x l).length ≤ l.length + 1 := by
      cases l with
      | nil => exact le_rfl
      | cons y t =>
        rw [f2Cons]
        split <;> simp only [List.length_cons] <;> omega
    have := d (f2MulList (y :: u) v)
    omega
  · intro q
    rw [e q, List.cons_append, f2Cons, if_neg h]
    simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

def fr : Fin 5 → Free2
  | 0 => ⟨[], trivial⟩
  | 1 => ⟨[.a], trivial⟩
  | 2 => ⟨[.aInv], trivial⟩
  | 3 => ⟨[.b], trivial⟩
  | 4 => ⟨[.bInv], trivial⟩

lemma cover (u : List Gen2) (hu : IsReduced2 u) :
    ∃ i, ∀ v, full u v ↔ full (fr i).val v := by
  induction u with
  | nil => exact ⟨0, fun _ => Iff.rfl⟩
  | cons x u ih =>
    cases u with
    | nil =>
      cases x
      · exact ⟨1, fun _ => Iff.rfl⟩
      · exact ⟨2, fun _ => Iff.rfl⟩
      · exact ⟨3, fun _ => Iff.rfl⟩
      · exact ⟨4, fun _ => Iff.rfl⟩
    | cons y u =>
      obtain ⟨i,hi⟩ := ih (tailR hu)
      exact ⟨i, fun v => (dropHead x y u v hu.1).trans (hi v)⟩

lemma secondPart : Part2FreeGroupHyperbolicAndFiveCones := by
  refine ⟨?_, dsym, dtri, thin, fr, ?_, ?_⟩
  · intro u
    have h := distance u.val u.val u.property
    rw [cself] at h
    omega
  · intro g
    obtain ⟨i,hi⟩ := cover g.val g.property
    exact ⟨i, fun h => hi h.val⟩
  · have tests : ∀ i j : Fin 5, i ≠ j → ∃ l : Fin 5,
        ¬ (full (fr i).val (fr l).val ↔ full (fr j).val (fr l).val) := by
      unfold full
      decide
    intro i j h
    obtain ⟨l,hl⟩ := tests i j h
    exact ⟨fr l, hl⟩

def zr (i : Fin 9) : Int × Int :=
  ((i.val / 3 : Nat) - (1 : Int), (i.val % 3 : Nat) - (1 : Int))

def sameSign (x y : Int) := (0 ≤ x ↔ 0 ≤ y) ∧ (x ≤ 0 ↔ y ≤ 0)

lemma zclass (x : Int) : ∃ n : Nat, n < 3 ∧ sameSign x (n - 1) := by
  unfold sameSign
  by_cases h : x < 0
  · exact ⟨0, by omega⟩
  by_cases h' : x = 0
  · exact ⟨1, by omega⟩
  exact ⟨2, by omega⟩

lemma zcone (g h : Int × Int) :
    coneType z2Dist (0,0) z2Add g h ↔
    (g.1 + h.1).natAbs = g.1.natAbs + h.1.natAbs ∧
    (g.2 + h.2).natAbs = g.2.natAbs + h.2.natAbs := by
  simp only [coneType, z2Dist, z2Add, zero_sub, Int.natAbs_neg]
  omega

lemma zsame (x y : Int) (h : sameSign x y) (z : Int) :
    (x + z).natAbs = x.natAbs + z.natAbs ↔ (y + z).natAbs = y.natAbs + z.natAbs := by
  unfold sameSign at h
  omega

lemma thirdPart : Part3Z2NonHyperbolicAndNineCones := by
  refine ⟨?_, zr, ?_, ?_⟩
  · intro δ
    let L := δ + 1
    let p : Nat → Int × Int := fun i =>
      if i ≤ L then (i, 0) else (L, (i : Int) - L)
    refine ⟨(0,0), (0,L), (L,L), L, p, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp [p]
    · simp [p, show ¬ 2 * L ≤ L by omega]
      omega
    · simp [z2Dist]; omega
    · intro i hi
      unfold p
      split <;> split <;> simp only [z2Dist] <;> omega
    · simp [z2Dist]
    · simp [z2Dist]
    · intro i hi
      unfold p
      split <;> simp only [z2Dist] <;> omega
  · intro g
    obtain ⟨x,hx,sx⟩ := zclass g.1
    obtain ⟨y,hy,sy⟩ := zclass g.2
    let i : Fin 9 := ⟨3*x+y, by omega⟩
    have e : zr i = ((x : Int) - 1, (y : Int) - 1) := by
      unfold zr i
      apply Prod.ext <;> dsimp <;> omega
    refine ⟨i, fun h => ?_⟩
    rw [e, zcone, zcone]
    exact and_congr (zsame _ _ sx _) (zsame _ _ sy _)
  · intro i j ne
    by_contra! h
    have x := h (1,0)
    have y := h (-1,0)
    have z := h (0,1)
    have w := h (0,-1)
    simp only [zcone, zr, add_zero, Int.natAbs_zero, and_true, true_and] at x y z w
    omega

lemma toggleBound (p : Int) (l : List Int) :
    (toggleLamp p l).length ≤ l.length + 1 ∧
    ∀ x ∈ toggleLamp p l, x = p ∨ x ∈ l := by
  induction l with
  | nil => simp [toggleLamp]
  | cons y l ih =>
    rw [toggleLamp]
    split
    · simp
    split
    · simp
      grind
    · simp only [List.length_cons, List.mem_cons]
      exact ⟨by omega, fun x hx => by
        rcases hx with rfl | hx
        · exact .inr (.inl rfl)
        exact (ih.2 x hx).imp_right Or.inr⟩

def budget (s : LampElem) (d : Nat) : Prop :=
  ∀ x : Int, x = s.2 ∨ x = 0 ∨ x ∈ s.1 →
    (s.1.length : Int) + 2*x ≤ (d : Int) + s.2

lemma nextBudget (s : LampElem) (d : Nat) (h : budget s d) (a : LampGen) :
    budget (lampStep s a) (d+1) := by
  have b := h s.2 (.inl rfl)
  intro x hx
  cases a <;> simp only [lampStep] at hx ⊢
  · rcases hx with e | e
    · omega
    · have := h x (.inr e)
      omega
  · rcases hx with e | e
    · omega
    · have := h x (.inr e)
      omega
  · obtain ⟨len,mem⟩ := toggleBound s.2 s.1
    have := h x (by
      rcases hx with e | e | e
      · exact .inl e
      · exact .inr (.inl e)
      · exact (mem x e).imp_right Or.inr)
    omega

lemma wordBudget (w : List LampGen) : budget (evalLampWord w) w.length := by
  induction w using List.reverseRecOn with
  | nil =>
    simp [budget, evalLampWord, lampOne]
  | append_singleton w a ih =>
    simpa [evalLampWord, List.foldl_append] using nextBudget _ _ ih a

lemma shortest (s : LampElem) (d : Nat) (w : List LampGen) (hw : evalLampWord w = s)
    (len : w.length = d) (x : Int) (hx : x = s.2 ∨ x = 0 ∨ x ∈ s.1)
    (cost : (d : Int) + s.2 ≤ (s.1.length : Int) + 2*x) : IsLampWordLen s d := by
  refine ⟨⟨w, hw, len⟩, fun v hv => ?_⟩
  have b := wordBudget v
  rw [hv] at b
  have := b x hx
  omega

lemma goR (k : Nat) (l : List Int) (p : Int) :
    (List.replicate k LampGen.right).foldl lampStep (l,p) = (l,p+k) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons, lampStep, ih]
    simp [add_comm, add_left_comm]

lemma goL (k : Nat) (l : List Int) (p : Int) :
    (List.replicate k LampGen.left).foldl lampStep (l,p) = (l,p-k) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons, lampStep, ih]
    apply Prod.ext
    · rfl
    · dsimp; omega

def lg (k : Nat) : LampElem := ([0,k],k)
def lh (m : Nat) : LampElem := ([-(m : Int)],-(m : Int))

def gw (k : Nat) : List LampGen := .flip :: (List.replicate k .right ++ [.flip])
def hw (m : Nat) : List LampGen := List.replicate m .left ++ [.flip]

lemma eg (k : Nat) (hk : 1 ≤ k) : evalLampWord (gw k) = lg k := by
  simp only [evalLampWord, gw, lampOne, List.foldl_cons, List.foldl_append,
    lampStep, toggleLamp, goR, List.foldl_nil, zero_add]
  simp [lg, show k ≠ 0 by omega]

lemma eh (m : Nat) : evalLampWord (hw m) = lh m := by
  simp [evalLampWord, hw, lampOne, List.foldl_append, goL, lampStep, toggleLamp, lh]

lemma lampLengths (k : Nat) (hk : 1 ≤ k) :
    IsLampWordLen (lg k) (k+2) ∧ IsLampWordLen (lh k) (k+1) := by
  constructor
  · apply shortest _ _ (gw k) (eg k hk) (by simp [gw]) k (.inl rfl)
    simp [lg]; omega
  · apply shortest _ _ (hw k) (eh k) (by simp [hw]) 0 (.inr (.inl rfl))
    simp [lh]

lemma lampProd (k m : Nat) :
    lampMul (lg k) (lh m) = (toggleLamp (k - (m : Int)) [0,k], k - (m : Int)) := by
  simp [lampMul, lg, lh, toggleMany, sub_eq_add_neg, add_comm]

lemma prodLen (k m : Nat) (hk : 1 ≤ k) (hm : 1 ≤ m) (hne : m ≠ k) :
    IsLampWordLen (lampMul (lg k) (lh m)) (k+2+(m+1)) := by
  have e : evalLampWord (gw k ++ hw m) = lampMul (lg k) (lh m) := by
    rw [lampProd, evalLampWord, List.foldl_append]
    change (hw m).foldl lampStep (evalLampWord (gw k)) = _
    rw [eg k hk]
    simp [lg, hw, List.foldl_append, goL, lampStep]
  apply shortest _ _ _ e (by simp [gw, hw]; omega) k
  · rw [lampProd]
    right; right
    simp only [toggleLamp]
    split_ifs <;> simp_all only [List.mem_cons, List.not_mem_nil, or_false,
      or_true, true_or] <;> omega
  · rw [lampProd]
    simp only [toggleLamp]
    split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega

lemma uniqLen {s : LampElem} {a b : Nat} (h : IsLampWordLen s a)
    (h' : IsLampWordLen s b) : a = b := by
  obtain ⟨⟨w, hw, rfl⟩, h⟩ := h
  obtain ⟨⟨v, hv, rfl⟩, h'⟩ := h'
  exact Nat.le_antisymm (h v hv) (h' w hw)

lemma lampTest (k m : Nat) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    InLampCone (lg k) (lh m) ↔ m ≠ k := by
  have a := (lampLengths k hk).1
  have b := (lampLengths m hm).2
  constructor
  · rintro ⟨x,y,hx,hy,hxy⟩ rfl
    have := uniqLen hx a
    have := uniqLen hy b
    have e : evalLampWord (List.replicate m .right ++ [.flip] ++ List.replicate m .left) =
        lampMul (lg m) (lh m) := by
      rw [lampProd, sub_self]
      simp [evalLampWord, lampOne, List.foldl_append, goR, goL, lampStep, toggleLamp]
    have hh := hxy.2 _ e
    simp at hh
    omega
  · exact fun h => ⟨_, _, a, b, prodLen k m hk hm h⟩

lemma fourthPart : Part4LamplighterInfiniteConeTypes := by
  refine ⟨lg, lh, lampLengths, lampTest, ?_⟩
  intro i j hi hj ne
  exact ⟨lh i, fun e => (lampTest i i hi hi).mp
    (e.mpr ((lampTest j i hj hi).mpr ne)) rfl⟩

end Transfer

theorem OMA.solution : type_of% @OMA.S_mo_270703.main :=
  ⟨Transfer.firstPart, Transfer.secondPart, Transfer.thirdPart, Transfer.fourthPart⟩
