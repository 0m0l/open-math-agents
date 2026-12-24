import OMAStatements.S_mo_452529
open OMA.S_mo_452529 Nat.Partrec Nat.Partrec.Code 
namespace Aux
open Encodable (encode encodek)

open Computable
lemma cp : Computable₂ Nat.pair := Primrec₂.natPair.to_comp
lemma eqb : Computable₂ (fun x y : ℕ => x == y) := Primrec.beq.to_comp
def L (n : ℕ) := (Nat.unpair n).1
def R (n : ℕ) := (Nat.unpair n).2
lemma cl : Computable L := fst.comp unpair
lemma cr : Computable R := snd.comp unpair
@[simp] lemma lp (a b) : L (Nat.pair a b) = a := by simp [L]
@[simp] lemma rp (a b) : R (Nat.pair a b) = b := by simp [R]

def readQ (q : ℕ) (f : ℕ → ℕ) := bif L q == 0 then R q else f (R q)
def fetch (l : List ℕ) (q : ℕ) : Part ℕ :=
  bif L q == 0 then Part.some (R q) else Part.ofOption l[R q]?

def build (c : Code) (a : ℕ) (l : List ℕ) (n : ℕ) : Part (List ℕ) :=
  Nat.rec (motive := fun _ => Part (List ℕ)) (Part.some [])
    (fun i r => r.bind fun t => (c.eval (Nat.pair a i)).bind fun q =>
      (fetch l q).map fun v => t ++ [v]) n

lemma append_comp {X : Type} [Primcodable X] {l t : X → List ℕ} {q : X → ℕ}
    (hl : Computable l) (ht : Computable t) (hq : Computable q) :
    Partrec fun x => (fetch (l x) (q x)).map fun v => t x ++ [v] := by
  have hf : Partrec fun x => fetch (l x) (q x) :=
    Partrec.cond (eqb.comp (cl.comp hq) (const 0)) (cr.comp hq).partrec
      (list_getElem?.comp hl (cr.comp hq)).ofOption
  have hg : Computable₂ (fun x v => t x ++ [v]) :=
    (Primrec.list_concat.to_comp.comp (ht.comp fst) snd).to₂
  exact hf.map hg

lemma build_comp {X : Type} [Primcodable X] {c : X → Code} {a n : X → ℕ}
    {l : X → List ℕ} (hc : Computable c) (ha : Computable a) (hl : Computable l)
    (hn : Computable n) : Partrec fun x => build (c x) (a x) (l x) (n x) := by
  unfold build
  refine Partrec.nat_rec (h := fun x p => ((c x).eval (Nat.pair (a x) p.1)).bind
    fun q => (fetch (l x) q).map fun v => p.2 ++ [v]) hn (const _).partrec ?_
  unfold Partrec₂
  dsimp only
  refine Partrec.bind (g := fun x q => (fetch (l x.1) q).map fun v => x.2.2 ++ [v])
    (eval_part.comp (hc.comp fst) (cp.comp (ha.comp fst) (fst.comp snd))) ?_
  unfold Partrec₂
  dsimp only
  exact append_comp (hl.comp (fst.comp fst)) (snd.comp (snd.comp fst)) snd

lemma seg_succ (f : ℕ → ℕ) (n : ℕ) :
    initialSegment f (n+1) = initialSegment f n ++ [f n] := by
  unfold initialSegment
  rw [List.ofFn_succ', List.concat_eq_append]
  rfl

def Correct (c : Code) (a : ℕ) (A B : Set ℕ) :=
  ∀ i, ∃ q, c.eval (Nat.pair a i) = Part.some q ∧
    readQ q (characteristic B) = characteristic A i

lemma build_spec {c a A B} (h : Correct c a A B) (n : ℕ) :
    ∃ k, ∀ m, let r := build c a (initialSegment (characteristic B) m) n
              (r.Dom → r = Part.some (initialSegment (characteristic A) n)) ∧
              (k ≤ m → r.Dom) := by
  induction n with
  | zero => exact ⟨0, fun _ => ⟨fun _ => rfl, fun _ => trivial⟩⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨q,hq,he⟩ := h n
    refine ⟨max k (R q + 1), fun m => ?_⟩
    have H := hk m
    dsimp only [build] at H ⊢
    rw [hq, seg_succ, ← he]
    have F : let d := fetch (initialSegment (characteristic B) m) q
             (d.Dom → d = Part.some (readQ q (characteristic B))) ∧ (R q < m → d.Dom) := by
      by_cases h0 : L q = 0
      · simp [fetch, readQ, h0]
      · by_cases hm : R q < m
        · simp [fetch, readQ, Bool.cond_eq_ite, h0, initialSegment, hm]
        · simp [fetch, readQ, Bool.cond_eq_ite, h0, initialSegment, hm]
    simp only [Part.bind_some]
    constructor
    · intro hd
      have u := H.1 hd.1
      rw [u] at hd ⊢
      simp only [Part.bind_some] at hd ⊢
      rw [F.1 hd]
      rfl
    · intro hm
      rw [H.1 (H.2 (le_of_max_le_left hm))]
      exact ⟨trivial, F.2 (le_of_max_le_right hm)⟩

lemma co : Computable ofNatCode := Computable.ofNat Code
@[simp] lemma oe (c : Code) : ofNatCode (encode c) = c :=
  Denumerable.ofNat_encode c

def sim (p : ℕ) (l : List ℕ) :=
  (build (ofNatCode (L p)) (L (R p)) l (L l.length)).bind fun t =>
    (ofNatCode (R (R p))).eval (encode t)

lemma jump_compiler :
    ∃ j : Code → ℕ → ℕ → ℕ, Computable (fun x : Code × ℕ × ℕ => j x.1 x.2.1 x.2.2) ∧
    ∀ c a A B, Correct c a A B → ∀ i, j c a i ∈ turingJump B ↔ i ∈ turingJump A := by
  have hs : Partrec (fun x : ℕ × List ℕ => sim x.1 x.2) := by
    have hb : Partrec (fun x : ℕ × List ℕ => build (ofNatCode (L x.1)) (L (R x.1)) x.2 (L x.2.length)) :=
      build_comp (co.comp (cl.comp fst)) (cl.comp (cr.comp fst)) snd
        (cl.comp (list_length.comp snd))
    have hg : Partrec₂ (fun (x : ℕ × List ℕ) (t : List ℕ) => (ofNatCode (R (R x.1))).eval (encode t)) :=
      (eval_part.comp (co.comp (cr.comp (cr.comp (fst.comp fst)))) (Computable.encode.comp snd)).to₂
    exact hb.bind hg

  have hd : Partrec (fun x : ℕ => (Part.ofOption (Encodable.decode (R x))).bind
      fun t => sim (L x) t) :=
    Partrec.bind (f := fun x : ℕ => Part.ofOption (Encodable.decode (α := List ℕ) (R x))) (g := fun x t => sim (L x) t) (Computable.decode.comp cr).ofOption
      (hs.comp ((cl.comp fst).pair snd)).to₂
  obtain ⟨d,hd⟩ := exists_code.mp (Partrec.nat_iff.mp hd)
  obtain ⟨s,hc,he⟩ := smn
  refine ⟨fun c a i => encode (s d (Nat.pair (encode c) (Nat.pair a i))),
    Computable.encode.comp (hc.comp (const d) (cp.comp (Computable.encode.comp fst)
      (cp.comp (fst.comp snd) (snd.comp snd)))), ?_⟩
  intro c a A B h i
  have hs' (l : List ℕ) : Part.ofOption (some l) = Part.some l := rfl
  have len (n) : (initialSegment (characteristic B) n).length = n := by simp [initialSegment]
  simp only [turingJump, Set.mem_ofPred_eq, oe, he, hd, lp, rp, encodek,
    hs', Part.bind_some, sim, len]
  constructor
  · rintro ⟨m,hm⟩
    obtain ⟨_,hk⟩ := build_spec h (L m)
    rw [(hk m).1 hm.1, Part.bind_some] at hm
    exact ⟨_,hm⟩
  · rintro ⟨n,hn⟩
    obtain ⟨k,hk⟩ := build_spec h n
    refine ⟨Nat.pair n k, ?_⟩
    rw [lp]
    have H := hk (Nat.pair n k)
    rw [H.1 (H.2 (Nat.right_le_pair n k)), Part.bind_some]
    exact hn

def inv (f : ℕ → ℕ) (n : ℕ) := Nat.findGreatest (fun i => n = f i) n
lemma inv_c {f : ℕ → ℕ} (h : Primrec f) : Computable (inv f) := by
  have hh : PrimrecRel (fun n i => n = f i) := Primrec.eq.comp Primrec.fst (h.comp Primrec.snd)
  exact (Primrec.nat_findGreatest Primrec.id hh).to_comp
lemma inv_eq {f : ℕ → ℕ} (h : Function.Injective f) {i} (hi : i ≤ f i) :
    inv f (f i) = i := h (Nat.findGreatest_spec hi (P := fun j => f i = f j) rfl).symm
lemma pp (b : ℕ) : Primrec (fun i : ℕ => b ^ i) := by
  refine (Primrec.nat_rec₁ (f := fun _ x => x * b) 1
    (Primrec.nat_mul.comp Primrec.snd (Primrec.const b)).to₂).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· * b) ih |>.trans (pow_succ b n).symm

def lim (i : ℕ) := 3 * 5 ^ i
lemma pl : Primrec lim := Primrec.nat_mul.comp (Primrec.const _) (pp 5)
lemma li : Function.Injective lim := fun _ _ h =>
  Nat.pow_right_injective (by decide : 2 ≤ 5) (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h)
lemma les (a : ℕ) : a ≤ 2 ^ a := Nat.lt_two_pow_self.le
lemma lel (a : ℕ) : a ≤ lim a := by
  have := (les a).trans (Nat.pow_le_pow_left (by decide : 2 ≤ 5) a)
  unfold lim
  omega
lemma lm (a : ℕ) : lim a % 2 = 1 :=
  Nat.odd_iff.mp (Odd.mul (by decide : Odd (3 : ℕ)) (Odd.pow (by decide : Odd (5 : ℕ))))
lemma sm {a : ℕ} (ha : a ≠ 0) : 2 ^ a % 2 = 0 :=
  Nat.even_iff.mp (Nat.even_pow.mpr ⟨even_two,ha⟩)
lemma ln1 (a : ℕ) : lim a ≠ 1 := by
  unfold lim
  have : 0 < 5 ^ a := by positivity
  omega

def liftQ (n q : ℕ) := bif L q == 0 then q else Nat.pair 1 (Nat.pair n (R q))

def branch (c : Code) (a i : ℕ) : Part ℕ :=
  ((ofNatCode (inv lim a)).eval (L i)).bind fun b =>
    (c.eval (Nat.pair b (R i))).map (liftQ (L i))

lemma bc : Partrec (fun x : Code × ℕ => branch x.1 (L x.2) (R x.2)) := by
  have hf : Partrec (fun x : Code × ℕ => (ofNatCode (inv lim (L x.2))).eval (L (R x.2))) :=
    eval_part.comp (co.comp ((inv_c pl).comp (cl.comp snd))) (cl.comp (cr.comp snd))
  have hg : Partrec (fun x : (Code × ℕ) × ℕ =>
      x.1.1.eval (Nat.pair x.2 (R (R x.1.2)))) :=
    eval_part.comp (fst.comp fst) (cp.comp snd (cr.comp (cr.comp (snd.comp fst))))
  have hh : Computable₂ (fun (x : (Code × ℕ) × ℕ) q => liftQ (L (R x.1.2)) q) :=
    (Computable.cond (eqb.comp (cl.comp snd) (const 0)) snd
      (cp.comp (const 1) (cp.comp (cl.comp (cr.comp (snd.comp (fst.comp fst)))) (cr.comp snd)))).to₂
  exact hf.bind (hg.map hh).to₂

def evenB (a : ℕ) := a % 2 == 0
lemma ce : Computable evenB :=
  eqb.comp (Primrec.nat_mod.to_comp.comp Computable.id (const 2)) (const 0)
abbrev pw := fun a : ℕ => 2 ^ a

lemma char_eq {A B : Set ℕ} {i j : ℕ} (h : i ∈ A ↔ j ∈ B) :
    characteristic A i = characteristic B j := by
  unfold characteristic
  split_ifs <;> first | rfl | tauto

lemma compiler {D : Set ℕ} (hD : Computable (characteristic D)) :
    ∃ c : Code, (∀ B, Correct c 1 D B) ∧
      (∀ a A B, a ≠ 0 → Correct c a A B → Correct c (2^a) (turingJump A) (turingJump B)) ∧
      ∀ e i b, b ∈ Code.eval e (L i) → c.eval (Nat.pair (lim (encode e)) i) =
        (c.eval (Nat.pair b (R i))).map (liftQ (L i)) := by
  obtain ⟨j,hj,H⟩ := jump_compiler
  let F (c : Code) (x : ℕ) : Part ℕ :=
    bif L x == 1 then Part.some (Nat.pair 0 (characteristic D (R x)))
    else bif evenB (L x) then Part.some (Nat.pair 1 (j c (inv pw (L x)) (R x)))
    else branch c (L x) (R x)
  have hc : Partrec₂ F := by
    have hu : Computable (fun x : Code × ℕ => Nat.pair 1 (j x.1 (inv pw (L x.2)) (R x.2))) :=
      cp.comp (const 1) (hj.comp (fst.pair (((inv_c (pp 2)).comp (cl.comp snd)).pair (cr.comp snd))))
    exact Partrec.cond (eqb.comp (cl.comp snd) (const 1))
      (cp.comp (const 0) (hD.comp (cr.comp snd))).partrec
      (Partrec.cond (ce.comp (cl.comp snd)) hu.partrec bc)
  obtain ⟨c,hc⟩ := fixed_point₂ hc
  refine ⟨c, ?_, ?_, ?_⟩
  · intro B i
    exact ⟨Nat.pair 0 (characteristic D i), by rw [hc]; simp [F], by simp [readQ]⟩
  · intro a A B ha h i
    have hi : inv pw (2^a) = a := inv_eq (f := pw) (Nat.pow_right_injective (by decide)) (les a)
    refine ⟨Nat.pair 1 (j c a i), ?_, ?_⟩
    · rw [hc]
      simp [F, Bool.cond_eq_ite, ha, evenB, sm ha, hi]
    · simp [readQ]
      exact char_eq (H c a A B h i)
  · intro e i b hb
    have hi : inv lim (lim (encode e)) = encode e := inv_eq li (lel _)
    rw [congrFun hc]
    simp [F, Bool.cond_eq_ite, ln1, evenB, lm, branch, hi, Part.eq_some_iff.mpr hb]

lemma nz {a} (h : KleeneO a) : a ≠ 0 := by
  cases h <;> positivity

lemma shape {x y} (h : NotationStep x y) :
    (y = 2^x ∧ x ≠ 0) ∨ ∃ e : Code, y = lim (encode e) ∧ ∃ n, x ∈ e.eval n := by
  cases h with
  | succ a h => exact Or.inl ⟨rfl,h⟩
  | limit e n a h => exact Or.inr ⟨e,rfl,n,h⟩

lemma down {y} (h : KleeneO y) :
    Acc NotationStep y ∧ ∀ x, NotationStep x y → KleeneO x := by
  suffices ∀ x, NotationStep x y → Acc NotationStep x ∧ KleeneO x from
    ⟨Acc.intro _ fun x hx => (this x hx).1, fun x hx => (this x hx).2⟩
  induction h with
  | zero =>
    intro x hx
    rcases shape hx with ⟨e,he⟩ | ⟨d,e,_⟩
    · have := sm he
      omega
    · exact (ln1 _ e.symm).elim
  | succ a h ih =>
    intro x hx
    rcases shape hx with ⟨e,_⟩ | ⟨d,e,_⟩
    · have : a = x := Nat.pow_right_injective (by decide : 2 ≤ 2) e
      subst x
      exact ⟨Acc.intro _ fun z hz => (ih z hz).1,h⟩
    · have := sm (nz h)
      have := lm (encode d)
      omega
  | limit e s ev v _ ih =>
    intro x hx
    rcases shape hx with ⟨eq,h⟩ | ⟨d,eq,n,hn⟩
    · change lim (encode e) = _ at eq
      have := sm h
      have := lm (encode e)
      omega
    · have : e = d := Encodable.encode_injective (li eq)
      subst d
      have := Part.mem_unique hn (ev n)
      subst x
      exact ⟨Acc.intro _ fun z hz => (ih n z hz).1,v n⟩

lemma below {x y} (hy : KleeneO y) (hx : kleeneLE x y) : KleeneO x := by
  rcases hx with rfl | h
  · exact hy
  induction h with
  | single h => exact (down hy).2 _ h
  | tail _ h ih => exact ih ((down hy).2 _ h)

noncomputable section
open Classical
def body (D : Set ℕ) (y : ℕ) (f : ∀ x, NotationStep x y → Set ℕ) : Set ℕ :=
  if y = 1 then D else if y % 2 = 0 then
    turingJump (if h : NotationStep (inv pw y) y then f _ h else ∅)
  else {p | ∃ x, x ∈ (ofNatCode (inv lim y)).eval (L p) ∧
    ∃ h : NotationStep x y, R p ∈ f x h}

def H (D : Set ℕ) (y : ℕ) : Set ℕ :=
  if h : Acc NotationStep y then
    WellFounded.fixF (C := fun _ => Set ℕ) (body D) y h else ∅

lemma unfoldH (D : Set ℕ) {y} (h : KleeneO y) :
    H D y = body D y (fun x _ => H D x) := by
  have ha := (down h).1
  unfold H
  rw [dif_pos ha, WellFounded.fixF_eq]
  congr 1
  funext x hx
  rw [dif_pos (ha.inv hx)]

lemma hz (D) : H D 1 = D := by rw [unfoldH D .zero]; simp [body]

lemma hs (D) {a} (ha : a ≠ 0) (h : KleeneO (2^a)) :
    H D (2^a) = turingJump (H D a) := by
  have hi : inv pw (2^a) = a := inv_eq (f := pw) (Nat.pow_right_injective (by decide)) (les a)
  rw [unfoldH D h]
  simp [body, ha, sm ha, hi, NotationStep.succ a ha]

lemma hl (D) (e : Code) (h : KleeneO (lim (encode e))) :
    H D (lim (encode e)) = {p | ∃ a, a ∈ e.eval (L p) ∧ R p ∈ H D a} := by
  rw [unfoldH D h]
  simp only [body, if_neg (ln1 _), lm, if_neg (by decide : (1:ℕ) ≠ 0),
    inv_eq li (lel _), oe]
  ext p
  exact ⟨fun ⟨a,ha,_,hb⟩ => ⟨a,ha,hb⟩,
    fun ⟨a,ha,hb⟩ => ⟨a,ha,NotationStep.limit e _ _ ha,hb⟩⟩

lemma hierarchy (D) {a} (ha : KleeneO a) : JumpHierarchy D a (H D) :=
  ⟨hz D, fun _ hn h => hs D hn (below ha h), fun e h => hl D e (below ha h)⟩
end

lemma oneQuery {A B : Set ℕ} {f : ℕ → ℕ} {g : ℕ → ℕ → ℕ}
    (hf : Computable f) (hg : Computable₂ g)
    (h : ∀ i, g i (characteristic B (f i)) = characteristic A i) : reducesTo A B := by
  let O : Set (ℕ →. ℕ) := {fun i => Part.some (characteristic B i)}
  have liftC {u : ℕ → ℕ} (hu : Computable u) :
      Nat.RecursiveIn O (fun i => Part.some (u i)) :=
    RecursiveIn.iff_nat.mp (hu.partrec.recursiveIn)
  have ho : Nat.RecursiveIn O (fun i => Part.some (characteristic B i)) :=
    .oracle _ (Set.mem_singleton _)
  have hc : Computable (fun n => g (L n) (R n)) := hg.comp cl cr
  have res := (liftC hc).comp ((liftC Computable.id).pair (ho.comp (liftC hf)))
  apply RecursiveIn.iff_nat.mpr
  change Nat.RecursiveIn O (fun i => Part.some (characteristic A i))
  refine Eq.mpr (congrArg (Nat.RecursiveIn O) ?_) res
  funext i
  simp [Seq.seq, h]

lemma reduce_correct {c a A B} (h : Correct c a A B) : reducesTo A B := by
  choose q hq he using h
  have hc : Computable q := by
    have hh := eval_part.comp (const c) (cp.comp (const a) Computable.id)
    exact hh.of_eq hq
  have hg : Computable₂ (fun i v => bif L (q i) == 0 then R (q i) else v) :=
    (Computable.cond (eqb.comp (cl.comp (hc.comp fst)) (const 0))
      (cr.comp (hc.comp fst)) snd).to₂
  exact oneQuery (cr.comp hc) hg he

lemma atLimit (D) (e : Code) (s : ℕ → ℕ) (ev : ∀ n, s n ∈ e.eval n)
    (h : KleeneO (lim (encode e))) (p : ℕ) :
    characteristic (H D (lim (encode e))) p = characteristic (H D (s (L p))) (R p) := by
  apply char_eq
  rw [hl D e h]
  exact ⟨fun ⟨a,ha,hb⟩ => (Part.mem_unique ha (ev _)) ▸ hb, fun hb => ⟨_,ev _,hb⟩⟩

lemma compareH {D : Set ℕ} (hD : Computable (characteristic D)) (E : Set ℕ)
    {a} (h : KleeneO a) : reducesTo (H D a) (H E a) := by
  obtain ⟨c,hz',hs',hl'⟩ := compiler hD
  apply reduce_correct (c := c) (a := a)
  induction h with
  | zero => rw [hz]; exact hz' _
  | succ a ha ih =>
    rw [hs D (nz ha) (.succ a ha), hs E (nz ha) (.succ a ha)]
    exact hs' _ _ _ (nz ha) ih
  | limit e s ev v inc ih =>
    have hv : KleeneO (lim (encode e)) := .limit e s ev v inc
    change Correct c (lim (encode e)) (H D (lim (encode e))) (H E (lim (encode e)))
    intro i
    obtain ⟨q,hq,he⟩ := ih (L i) (R i)
    refine ⟨liftQ (L i) q, ?_, ?_⟩
    · rw [hl' e i _ (ev _), hq]
      rfl
    · rw [atLimit D e s ev hv, ← he]
      by_cases h0 : L q = 0
      · simp [readQ, liftQ, h0]
      · simp [readQ, liftQ, Bool.cond_eq_ite, h0]
        rw [atLimit E e s ev hv, lp, rp]

def z : ℕ → ℕ := fun _ => 0
lemma cg : Computable (characteristic (graph z)) := by
  refine (Computable.cond (eqb.comp (const 0) cr) (const 1) (const 0)).of_eq ?_
  intro n
  unfold characteristic
  by_cases h : n ∈ graph z
  · rw [if_pos h]
    change 0 = R n at h
    simp [← h]
  · rw [if_neg h]
    change ¬ 0 = R n at h
    simp [Bool.cond_eq_ite, h]

lemma joinLeft (A B : Set ℕ) : reducesTo A (turingJoin A B) := by
  refine oneQuery (Primrec.nat_mul.to_comp.comp (const 2) Computable.id)
    (g := fun _ v => v) snd.to₂ ?_
  intro i
  apply char_eq
  simp [turingJoin]

lemma joinRight (A : Set ℕ) : reducesTo (turingJoin A (graph z)) A := by
  have hd : Computable (fun n : ℕ => n / 2) :=
    Primrec.nat_div.to_comp.comp Computable.id (const 2)
  have hg : Computable₂ (fun i v => bif evenB i then v else characteristic (graph z) (i/2)) :=
    (Computable.cond (ce.comp fst) snd (cg.comp (hd.comp fst))).to₂
  refine oneQuery hd hg ?_
  intro i
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;>
    simp [evenB, h] <;> apply char_eq <;> simp [turingJoin, h]

lemma sub {a} (h : KleeneO a) : Subgeneric z a := by
  have ce' : Computable (characteristic ∅) :=
    (const 0).of_eq fun i => by simp [characteristic]
  refine ⟨H ∅, H (graph z), hierarchy _ h, hierarchy _ h, ?_, ?_⟩
  · intro b hb
    exact ⟨TuringReducible.trans (joinRight _) (compareH ce' _ (below h hb)),
      TuringReducible.trans (compareH cg _ (below h hb)) (joinLeft _ _)⟩
  · intro X _ b hb hx
    exact TuringReducible.trans hx (compareH cg _ (below h hb))

def T : Set (List ℕ) := {l | l = initialSegment z l.length}
lemma tree : IsComputableTree T := by
  constructor
  · intro s t h
    change s ++ t = initialSegment z (s ++ t).length at h
    change s = initialSegment z s.length
    have hh := congrArg (List.take s.length) h
    simpa [initialSegment, z] using hh
  · have hp : Primrec (initialSegment z) := by
      refine (Primrec.nat_rec₁ (f := fun _ (x : List ℕ) => x ++ [0]) []
        (Primrec.list_concat.comp Primrec.snd (Primrec.const 0)).to₂).of_eq ?_
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [seg_succ, ← ih]; rfl
    have hc : PrimrecPred (fun s : List ℕ => s = initialSegment z s.length) :=
      Primrec.eq.comp Primrec.id (hp.comp Primrec.list_length)
    exact ⟨_, hc.decide.to_comp, fun s => decide_eq_true_iff⟩

lemma onlyPath {f} (h : IsPath T f) : f = z := by
  funext n
  have he : initialSegment f (n+1) = initialSegment z (initialSegment f (n+1)).length := h _
  simp only [initialSegment, List.length_ofFn] at he
  exact congrFun (List.ofFn_injective he) (Fin.last n)

end Aux
open Aux
theorem OMA.solution : type_of% @OMA.S_mo_452529.main := by
  refine ⟨T, tree, ⟨z, ?_⟩, ?_⟩
  · intro n
    simp [T, initialSegment]
  · intro f hf a ha
    rw [onlyPath hf]
    exact sub ha
