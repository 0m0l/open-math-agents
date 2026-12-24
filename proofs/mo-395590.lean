import OMAStatements.S_mo_395590
open Filter
namespace OMA.S_mo_395590.Hull
noncomputable section
open Classical

private theorem finiteTable (f : ℕ → ℕ) (n : ℕ) :
    ∃ b, ∀ i < n, Nat.beta b i = f i := by
  let l := List.ofFn (fun i : Fin n => f i.val)
  refine ⟨Nat.unbeta l, ?_⟩
  intro i hi
  have hil : i < l.length := by simpa [l] using hi
  simpa [l] using Nat.beta_unbeta_coe l ⟨i, hil⟩

theorem tables {E : Type} [Countable E] (R : E → ℕ → ℕ → ℕ → Prop) :
    ∃ (U : Ultrafilter ℕ) (key : E → ℕ), ∀ (e : E) (a k : ℕ),
      (∃ y, ∀ j < k, R e a y j) →
      ∀ᶠ b in (U : Filter ℕ), ∀ j < k, R e a (Nat.beta b (Nat.pair (key e) a)) j := by
  classical
  obtain ⟨key, hkey⟩ := Countable.exists_injective_nat E
  let addr : E × ℕ → ℕ := fun p => Nat.pair (key p.1) p.2
  have hinj : Function.Injective addr := by
    intro p q h
    have hp := Nat.pair_eq_pair.mp (show Nat.pair (key p.1) p.2 = Nat.pair (key q.1) q.2 from h)
    exact Prod.ext (hkey hp.1) hp.2
  have best (n : ℕ) (p : E × ℕ) : ∃ y, ∀ k ≤ n,
      (∃ z, ∀ j < k, R p.1 p.2 z j) → ∀ j < k, R p.1 p.2 y j := by
    induction n with
    | zero =>
      refine ⟨0, ?_⟩
      intro k hk _ j hj
      omega
    | succ n ih =>
      by_cases h : ∃ z, ∀ j < n + 1, R p.1 p.2 z j
      · obtain ⟨z, hz⟩ := h
        exact ⟨z, fun _ hk _ j hj => hz j (lt_of_lt_of_le hj hk)⟩
      · obtain ⟨y, hy⟩ := ih
        refine ⟨y, ?_⟩
        intro k hk he
        rcases eq_or_lt_of_le hk with rfl | hlt
        · exact (h he).elim
        exact hy k (Nat.le_of_lt_succ hlt) he
  choose val hval using best
  let row (n : ℕ) := Function.extend addr (val n) (fun _ => 0)
  choose code hcode using fun n => finiteTable (row n) n
  refine ⟨Ultrafilter.of (map code atTop), key, ?_⟩
  intro e a k h
  apply Filter.Eventually.filter_mono (Ultrafilter.of_le _)
  apply eventually_map.mpr
  filter_upwards [eventually_ge_atTop k, eventually_gt_atTop (addr (e, a))] with n hk ha
  change ∀ j < k, R e a (Nat.beta (code n) (addr (e, a))) j
  rw [hcode n _ ha, show row n (addr (e, a)) = val n (e, a) from
    hinj.extend_apply (val n) (fun _ => 0) (e, a)]
  exact hval n (e, a) k hk h


def lit (n : ℕ) := node (n * 2 + 13) 0 0
def first := node 14 0 0

lemma parse_node (t a b : ℕ) : parse (node t a b) = .node t (parse a) (parse b) := by
  unfold node
  rw [parse, Nat.unpair_pair, Nat.unpair_pair]

variable {A : Arith} {U : Ultrafilter ℕ}

lemma literal (A : Arith) (n : ℕ) (xs : List ℕ) : val A (lit n) xs = A.num n := by
  rw [lit, val, parse_node, run]
  simp

lemma headVal (A : Arith) (x : ℕ) (xs : List ℕ) : val A first (x :: xs) = x := by
  rw [first, val, parse_node, run]
  rfl

lemma lookupVal (A : Arith) (a b : ℕ) (xs : List ℕ) :
    val A (node 7 a b) xs = A.beta (val A a xs) (val A b xs) := by
  rw [val, parse_node, run]
  rfl

lemma tailVal (A : Arith) (a x : ℕ) (xs : List ℕ) :
    val A (node 8 a 0) (x :: xs) = val A a xs := by
  rw [val, parse_node, run]
  rfl

lemma applyVal (A : Arith) (a b : ℕ) (xs : List ℕ) :
    val A (node 9 a b) xs = val A a [val A b xs] := by
  rw [val, parse_node, run]
  rfl

lemma xorSat (h : PA A) (a b : ℕ) (xs : List ℕ) :
    sat A (node 10 a b) xs ↔ ¬ (sat A a xs ↔ sat A b xs) := by
  unfold sat val
  rw [parse_node, run]
  simp [bit, h.nums.eq_iff]

/-- At position i disagree with the i-th unary formula on numeral i. -/
def diag (i : ℕ) := node 10 (node 7 first (lit i)) (node 9 i (lit i))

lemma build {t a b : ℕ → ℕ} (ht : Primrec t) (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun i => node (t i) (a i) (b i)) :=
  Primrec.nat_add.comp (Primrec₂.natPair.comp ht (Primrec₂.natPair.comp ha hb)) (.const 1)

lemma effective : Computable diag := by
  have hl : Primrec lit := build (Primrec.nat_add.comp
    (Primrec.nat_mul.comp .id (.const 2)) (.const 13)) (.const 0) (.const 0)
  exact (build (.const 10) (build (.const 7) (.const first) hl)
    (build (.const 9) .id hl)).to_comp

lemma diagonal (h : PA A) (i y : ℕ) :
    sat A (diag i) [y] ↔ ¬ (A.beta y (A.num i) = A.num 1 ↔ sat A i [A.num i]) := by
  rw [diag, xorSat h]
  unfold sat
  rw [lookupVal, headVal, literal, applyVal, literal]

lemma finiteDiag (h : PA A) (k : ℕ) : ∃ y, ∀ i < k, sat A (diag i) [y] := by
  obtain ⟨b, hb⟩ := finiteTable (fun i => if sat A i [A.num i] then 0 else 1) k
  refine ⟨A.num b, ?_⟩
  intro i hi
  rw [diagonal h, h.beta_num, hb i hi, h.nums.eq_iff]
  by_cases e : sat A i [A.num i] <;> simp [e]

lemma transfer (U : Ultrafilter ℕ) (n : ℕ) (P Q : List ℕ → Prop)
    (h : ∀ xs, xs.length = n → P xs → Q xs) :
    definablePower U n P → definablePower U n Q := by
  induction n generalizing P Q with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [definablePower, definablePower]
    apply ih
    intro xs hx hp
    exact hp.mono fun x => h _ (by simp [hx])

lemma negate (U : Ultrafilter ℕ) (n : ℕ) (P : List ℕ → Prop) :
    definablePower U n (fun xs => ¬ P xs) ↔ ¬ definablePower U n P := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih =>
    simp only [definablePower, Ultrafilter.eventually_not, ih]

lemma eliminate (h : Defines A U) (n c : ℕ) :
    ∃ d, ∀ a, sat A d [a] ↔ definablePower U n (fun xs => sat A c (a :: xs)) := by
  induction n generalizing c with
  | zero => exact ⟨c, fun _ => Iff.rfl⟩
  | succ n ih =>
    obtain ⟨e, he⟩ := h (n+1) c
    obtain ⟨d, hd⟩ := ih e
    refine ⟨d, fun a => ?_⟩
    rw [hd, definablePower]
    constructor
    · apply transfer
      intro xs hx
      exact (he (a :: xs) (by simp [hx])).mp
    · apply transfer
      intro xs hx
      exact (he (a :: xs) (by simp [hx])).mpr

theorem negative : ¬ QuestionOne := by
  rintro ⟨A, U, ⟨h, _⟩, hp, hs⟩
  obtain ⟨m, f, t, _, _, ht⟩ := hs 0 diag effective (fun k => finiteDiag h k)
  obtain ⟨d, hd⟩ := eliminate hp m (node 7 (node 8 t 0) first)
  have eq := hd (A.num d)
  simp only [sat, lookupVal, tailVal, headVal] at eq
  let P := fun xs => A.beta (val A t xs) (A.num d) = A.num 1
  have bad : definablePower U m (fun xs => ¬ (P xs ↔ definablePower U m P)) := by
    refine transfer U m _ _ ?_ (ht d)
    intro xs _ hx
    simp only [project, List.ofFn_zero, diagonal h] at hx
    exact fun e => hx (e.trans eq.symm)
  by_cases e : definablePower U m P
  · exact (negate U m P).mp (transfer U m _ _ (fun _ _ hn hp' => hn (iff_of_true hp' e)) bad) e
  · exact e (transfer U m _ _ (fun _ _ hn => by by_contra h'; exact hn (iff_of_false h' e)) bad)

def standard : Arith := ⟨id, Nat.succ, Nat.add, Nat.mul, Nat.lt, Nat.pair, Nat.beta⟩

theorem standardPrime : PrimePA standard := by
  refine ⟨⟨Function.injective_id, fun _ => rfl, Nat.succ_ne_zero, Nat.succ_injective,
    Nat.add_zero, Nat.add_succ, Nat.mul_zero, Nat.mul_succ, ?_, ?_, ?_, ?_,
    fun _ _ => rfl⟩, fun x => ⟨lit x, literal standard x []⟩⟩
  · intro x y
    change x < y ↔ ∃ z : ℕ, x + z.succ = y
    constructor
    · intro h
      exact ⟨y - x - 1, by omega⟩
    · rintro ⟨z, hz⟩
      omega
  · intro c xs h0 hs x
    induction x with
    | zero => exact h0
    | succ x ih => exact hs x ih
  · intro x y
    simp [standard, Nat.pair, Nat.lt]
  · intro b i
    let d := (i + 1) * b.unpair.2 + 1
    exact ⟨b.unpair.1, b.unpair.2, b.unpair.1 / d, Nat.pair_unpair b,
      Nat.mod_lt _ (Nat.succ_pos _), Nat.mod_add_div _ d⟩

def pack : List ℕ → ℕ
  | [] => 0
  | x :: xs => (Nat.pair x (pack xs)).succ

lemma pack_inj : Function.Injective pack := by
  intro xs
  induction xs with
  | nil => intro ys; cases ys <;> simp [pack]
  | cons x xs ih =>
    intro ys
    cases ys with
    | nil => simp [pack]
    | cons y ys =>
      simp only [pack, Nat.succ.injEq, Nat.pair_eq_pair, List.cons.injEq]
      exact fun h => ⟨h.1, ih h.2⟩

def tupleTerm : ℕ → ℕ
  | 0 => lit 0
  | n+1 => node 12 (node 6 first (node 8 (tupleTerm n) 0)) 0

lemma pairVal (a b : ℕ) (xs : List ℕ) :
    val standard (node 6 a b) xs = Nat.pair (val standard a xs) (val standard b xs) := by
  rw [val, parse_node, run]
  rfl

lemma succVal (a : ℕ) (xs : List ℕ) :
    val standard (node 12 a 0) xs = (val standard a xs).succ := by
  rw [val, parse_node, run]
  rfl

lemma packed (xs : List ℕ) : val standard (tupleTerm xs.length) xs = pack xs := by
  induction xs with
  | nil => exact literal standard 0 []
  | cons x xs ih =>
    rw [List.length_cons, tupleTerm, succVal, pairVal, headVal, tailVal, ih, pack]

def witness (n key : ℕ) := node 7 first (node 6 (lit key) (node 8 (tupleTerm n) 0))

lemma witnessVal (xs : List ℕ) (key b : ℕ) :
    val standard (witness xs.length key) (b :: xs) = Nat.beta b (Nat.pair key (pack xs)) := by
  rw [witness, lookupVal, headVal, pairVal, literal, tailVal, packed]
  rfl

lemma shifted (xs : List ℕ) (b : ℕ) : project standard xs.length Nat.succ (b :: xs) = xs := by
  unfold project
  convert List.ofFn_get xs using 2
  funext i
  simp

lemma coTransfer (U : Ultrafilter ℕ) (n : ℕ) (P Q : List ℕ → Prop)
    (h : ∀ xs, xs.length = n → P xs → Q xs) :
    coheirPower U n P → coheirPower U n Q := by
  induction n generalizing P Q with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [coheirPower, coheirPower]
    apply ih
    intro xs hx hp
    exact hp.mono fun x => h _ (by simp [hx])

theorem positive : QuestionTwo := by
  let E := {s : ℕ → ℕ // Computable s}
  let R : E → ℕ → ℕ → ℕ → Prop := fun s a y j =>
    sat standard (s.val j) (y :: Function.invFun pack a)
  obtain ⟨U, key, good⟩ := tables R
  refine ⟨standard, U, standardPrime, ?_⟩
  intro n s hs hc
  let e : E := ⟨s, hs⟩
  refine ⟨n+1, Nat.succ, witness n (key e), fun _ _ h => Nat.succ_lt_succ h,
    fun _ h => Nat.succ_lt_succ h, ?_⟩
  intro j
  rw [coheirPower]
  refine coTransfer U n _ _ ?_ (hc (j+1))
  intro xs hx hw
  subst n
  have he : ∃ y, ∀ i < j+1, R e (pack xs) y i := by
    simpa only [R, Function.leftInverse_invFun pack_inj xs] using hw
  filter_upwards [good e (pack xs) (j+1) he] with b hb
  rw [shifted, witnessVal]
  simpa only [R, Function.leftInverse_invFun pack_inj xs] using hb j (Nat.lt_succ_self j)

end
end OMA.S_mo_395590.Hull
open OMA.S_mo_395590

theorem OMA.solution : type_of% @OMA.S_mo_395590.main := ⟨Hull.negative, Hull.positive⟩
