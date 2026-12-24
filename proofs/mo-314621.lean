import OMAStatements.S_mo_314621
import Mathlib

namespace OMA.S_mo_314621.Sol
open OMA.S_mo_314621

abbrev P := Nat → Prop
abbrev Code := List Nat → Option Bool
def Big (A : P) := ∀ n : Nat, ∃ m, n ≤ m ∧ A m
def Cut (A : P) (n : Nat) : P := fun m => n < m ∧ A m
def Inside (C : InfSet) (A : P) := ∀ i, A (C.val i)
def Over (s : List Nat) (A : P) := ∀ m, A m → AboveList s m

lemma bigCut {A : P} (h : Big A) (n : Nat) : Big (Cut A n) := by
  intro k
  obtain ⟨m, hm, ha⟩ := h (k+n+1)
  exact ⟨m, by omega, by omega, ha⟩

lemma grow (A : InfSet) (n : Nat) : n ≤ A.val n := by
  induction n with
  | zero => omega
  | succ n ih => have := A.strictMono n (n+1) (by omega); omega

lemma enum {A : P} (h : Big A) : ∃ B, InRange B = A := by
  have hi : (Set.ofPred A).Infinite := by
    intro hf
    obtain ⟨b,hb⟩ := hf.bddAbove
    obtain ⟨m,hm,ha⟩ := h (b+1)
    exact (Nat.not_lt_of_le (hb (show m ∈ Set.ofPred A from ha))) hm
  refine ⟨⟨Nat.nth A, fun _ _ hlt => Nat.nth_strictMono hi hlt⟩, ?_⟩
  exact Nat.range_nth_of_infinite hi

def tail (C : InfSet) : InfSet :=
  ⟨fun i => C.val (i+1), fun i j h => C.strictMono _ _ (by omega)⟩

lemma prefixTail (C : InfSet) (k : Nat) :
    prefixInf C (k+1) = C.val 0 :: prefixInf (tail C) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [prefixInf, ih, prefixInf]; rfl

def Hit (f : Code) (s : List Nat) (C : InfSet) (b : Bool) :=
  ∃ k, f (s ++ prefixInf C k) = some b ∧ ∀ j, j < k → f (s ++ prefixInf C j) = none

lemma up {f : Code} {s : List Nat} {C : InfSet} {b : Bool}
    (h : f s = none) (e : Hit f (s ++ [C.val 0]) (tail C) b) : Hit f s C b := by
  obtain ⟨k,hk,hj⟩ := e
  refine ⟨k+1, by simpa [prefixTail] using hk, ?_⟩
  rintro (_|j) hj'
  · simpa [prefixInf] using h
  · simpa [prefixTail] using hj j (by omega)

lemma hits {f : Code} {s : List Nat} (h : ClopenAt f s) (C : InfSet)
    (ha : AboveList s (C.val 0)) : ∃ b, Hit f s C b := by
  induction h generalizing C with
  | leaf s c h => exact ⟨c,0,by simpa [prefixInf] using h, by simp⟩
  | branch s h _ ih =>
    have ht : AboveList (s ++ [C.val 0]) ((tail C).val 0) := by
      intro x hx
      have hl := C.strictMono 0 1 (by decide)
      simp at hx
      change x < C.val 1
      rcases hx with hx | rfl
      · exact lt_trans (ha x hx) hl
      · exact hl
    obtain ⟨b,e⟩ := ih _ ha _ ht
    exact ⟨b,up h e⟩

lemma prefLen (C : InfSet) (k : Nat) : (prefixInf C k).length = k := by
  induction k <;> simp_all [prefixInf]

lemma prefGet (C : InfSet) (k i : Nat) (hi : i < (prefixInf C k).length) :
    (prefixInf C k)[i] = C.val i := by
  induction k generalizing C i with
  | zero => simp [prefixInf] at hi
  | succ k ih =>
    simp only [prefixTail] at hi ⊢
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.getElem_cons_succ]
      exact ih (tail C) i (by simpa using hi)

lemma prefPre (C : InfSet) {i j : Nat} (h : i ≤ j) :
    IsPrefixList (prefixInf C i) (prefixInf C j) := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ j _ ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨r ++ [C.val j], by rw [← List.append_assoc,hr]; rfl⟩

lemma extendList (B : InfSet) (s : List Nat) (hi : StrictIncList s) (hr : ListInRange s B) :
    ∃ C, SubInf C B ∧ prefixInf C s.length = s := by
  let f := fun i : Nat => if h : i < s.length then s[i] else B.val (s.sum+i+1)
  have bound (i) (h : i < s.length) : s[i] ≤ s.sum :=
    List.single_le_sum (fun x _ => Nat.zero_le x) _ (List.getElem_mem h)
  have mono : StrictMono f := by
    intro i j hij
    dsimp [f]
    split <;> split
    · exact hi _ _ _ _ hij
    · rename_i h _
      have := bound i h
      have := grow B (s.sum+j+1)
      omega
    · omega
    · exact B.strictMono _ _ (by omega)
  let C : InfSet := ⟨f,fun _ _ h => mono h⟩
  refine ⟨C, ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩
    change InRange B (f i)
    unfold f
    split
    · exact hr _ (List.getElem_mem _)
    · exact ⟨_,rfl⟩
  · apply List.ext_getElem (prefLen C _)
    intro i h h'
    rw [prefGet]
    exact dif_pos h'

lemma barrier (f : Code) (hf : ClopenAt f []) (B : InfSet) (c : Bool) :
    IsHomogeneous f B c ↔
      ∀ s, StrictIncList s → ListInRange s B →
        (∀ p : List Nat, p.length < s.length → IsPrefixList p s → f p = none) →
        ∀ d, f s = some d → d = c := by
  constructor
  · intro h s hi hr hp d hd
    obtain ⟨C,hC,e⟩ := extendList B s hi hr
    obtain ⟨k,hk,hj⟩ := h C hC
    rcases lt_trichotomy k s.length with lt | eq | gt
    · have := hp _ (by rw [prefLen]; exact lt) (e ▸ prefPre C lt.le : IsPrefixList (prefixInf C k) s)
      simp [hk] at this
    · rw [eq,e,hd] at hk
      exact Option.some.inj hk
    · have := hj _ gt
      simp [e,hd] at this
  · intro h C hC
    obtain ⟨b,k,hk,hj⟩ := hits hf C (by simp [AboveList])
    simp only [List.nil_append] at hk hj
    suffices b = c from this ▸ (show EvalClopen f C b from ⟨k,hk,hj⟩)
    apply h _ _ _ _ _ hk
    · intro i j hi hj hij
      rw [prefGet,prefGet]
      exact C.strictMono _ _ hij
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
      exact hC _ ⟨i,(prefGet C k i hi).symm⟩
    · rintro p hl ⟨r,he⟩
      rw [prefLen] at hl
      obtain ⟨t,ht⟩ := prefPre C hl.le
      have ep : p = prefixInf C p.length := by
        have := congrArg (List.take p.length) (he.trans ht.symm)
        simpa [List.take_append, prefLen] using this
      exact ep.symm ▸ hj _ hl

structure Row where
  r : Nat → P
  out : P
  col : Prop

abbrev Tree := List Nat → Row
def blank : Row := ⟨fun _ _ => False, fun _ => False, False⟩
def pick (d : Row) (t : Nat → Row) : P := fun n => d.r n n ∧ (t n).col

def Branch (d : Row) (t : Nat → Row) :=
  (∀ n, (d.r n n → (t n).r 0 = Cut (d.r n) n ∧ d.r (n+1) = (t n).out) ∧
        (¬ d.r n n → d.r (n+1) = d.r n)) ∧
  (d.col ↔ Big (pick d t)) ∧
  (∀ n, d.out n ↔ d.r n n ∧ ((t n).col ↔ d.col))

def Law (v : Option Bool) (d : Row) (t : Nat → Row) :=
  (∃ i, d.r 0 i) → match v with
    | some b => d.out = d.r 0 ∧ (d.col ↔ b = true)
    | none => Branch d t

def Valid (f : Code) (s : List Nat) (A : P) (T : Tree) :=
  (T []).r 0 = A ∧ ∀ p, Law (f (s ++ p)) (T p) (fun n => T (p ++ [n]))

def Good (f : Code) (s : List Nat) (A : P) (d : Row) :=
  Big d.out ∧ (∀ n, d.out n → A n) ∧
  ∀ C, Inside C d.out → ∃ b, (d.col ↔ b = true) ∧ Hit f s C b

def Solves (f : Code) (s : List Nat) (A : P) (T : Tree) :=
  Valid f s A T ∧ Good f s A (T []) ∧
  ∀ U, Valid f s A U → (U []).out = (T []).out ∧ ((U []).col ↔ (T []).col)

def joinT (d : Row) (t : Nat → Tree) : Tree
  | [] => d
  | n :: p => t n p

lemma topLaw {f : Code} {s : List Nat} {A : P} {T : Tree}
    (h : Valid f s A T) (ha : Big A) :
    match f s with
    | some b => (T []).out = (T []).r 0 ∧ ((T []).col ↔ b = true)
    | none => Branch (T []) (fun n => T [n]) := by
  obtain ⟨i,_,hi⟩ := ha 0
  have hh := h.2 [] ⟨i, h.1.symm ▸ hi⟩
  rw [List.append_nil] at hh
  exact hh

lemma fusion {f : Code} {s : List Nat} {A : P} {d : Row} {t : Nat → Row}
    (hf : f s = none) (ha : Big A) (h0 : d.r 0 = A) (br : Branch d t)
    (hg : ∀ n, d.r n n → Good f (s ++ [n]) (Cut (d.r n) n) (t n)) :
    Good f s A d := by
  have step (n i : Nat) (h : d.r (n+1) i) : d.r n i := by
    by_cases hn : d.r n n
    · rw [((br.1 n).1 hn).2] at h
      exact ((hg n hn).2.1 i h).2
    · rwa [(br.1 n).2 hn] at h
  have down {n m : Nat} (h : n ≤ m) (i : Nat) : d.r m i → d.r n i := by
    induction m, h using Nat.le_induction with
    | base => exact id
    | succ m _ ih => exact fun hh => ih (step m i hh)
  have big (n) : Big (d.r n) := by
    induction n with
    | zero => rwa [h0]
    | succ n ih =>
      by_cases hn : d.r n n
      · rw [((br.1 n).1 hn).2]
        exact (hg n hn).1
      · rwa [(br.1 n).2 hn]
  have diag : Big (fun n => d.r n n) := by
    intro k
    by_contra hb
    obtain ⟨i,hi,he⟩ := big k k
    have eq : d.r i = d.r k := by
      clear he
      induction i, hi using Nat.le_induction with
      | base => rfl
      | succ i hi ih =>
        rw [(br.1 i).2 (fun h => hb ⟨i,hi,h⟩)]
        exact ih
    exact hb ⟨i,hi,by change d.r i i; rwa [eq]⟩
  refine ⟨?_, ?_, ?_⟩
  · intro k
    by_cases hc : d.col
    · obtain ⟨n,hn,hr,ht⟩ := br.2.1.mp hc k
      exact ⟨n,hn,(br.2.2 n).mpr ⟨hr,iff_of_true ht hc⟩⟩
    · have h := mt br.2.1.mpr hc
      unfold Big at h
      push Not at h
      obtain ⟨l,hl⟩ := h
      obtain ⟨n,hn,hr⟩ := diag (k+l)
      exact ⟨n,by omega,(br.2.2 n).mpr ⟨hr,iff_of_false
        (fun ht => hl n (by omega) ⟨hr,ht⟩) hc⟩⟩
  · intro n hn
    rw [← h0]
    exact down (Nat.zero_le n) _ ((br.2.2 n).mp hn).1
  · intro C hC
    obtain ⟨hr,he⟩ := (br.2.2 _).mp (hC 0)
    have ht : Inside (tail C) (t (C.val 0)).out := by
      intro i
      rw [← ((br.1 _).1 hr).2]
      exact down (C.strictMono 0 (i+1) (by omega)) _ ((br.2.2 _).mp (hC (i+1))).1
    obtain ⟨b,hb,h⟩ := (hg _ hr).2.2 _ ht
    exact ⟨b,he.symm.trans hb,up hf h⟩

lemma solveTree {f : Code} {s : List Nat} (hf : ClopenAt f s)
    (A : P) (ha : Big A) (ho : Over s A) : ∃ T, Solves f s A T := by
  classical
  induction hf generalizing A with
  | leaf s c h =>
    let d : Row := ⟨fun _ => A,A,c = true⟩
    refine ⟨joinT d (fun _ _ => blank), ⟨rfl, ?_⟩,
      ⟨ha,fun _ => id,fun C _ => ⟨c,Iff.rfl,0,by simpa [prefixInf] using h, by simp⟩⟩, ?_⟩
    · rintro (_|⟨n,p⟩)
      · rw [List.append_nil,h]
        exact fun _ => ⟨rfl,Iff.rfl⟩
      · rintro ⟨i,hi⟩
        exact False.elim hi
    · intro U hu
      have hh := topLaw hu ha
      rw [h] at hh
      exact ⟨hh.1.trans hu.1,hh.2⟩
  | branch s h _ ih =>
    have ex (n : Nat) (D : P) : ∃ T,
        (D n → Big D → (∀ i, D i → A i) → Solves f (s ++ [n]) (Cut D n) T) ∧
        (¬ D n → T = fun _ => blank) := by
      by_cases ok : D n ∧ Big D ∧ (∀ i, D i → A i)
      · obtain ⟨hn,hb,hs⟩ := ok
        obtain ⟨T,ht⟩ := ih n (ho n (hs n hn)) (Cut D n) (bigCut hb n) (by
          intro i hi x hx
          simp at hx
          rcases hx with hx | rfl
          · exact ho _ (hs i hi.2) x hx
          · exact hi.1)
        exact ⟨T, fun _ _ _ => ht, fun hh => (hh hn).elim⟩
      · exact ⟨fun _ => blank,fun a b c => (ok ⟨a,b,c⟩).elim, fun _ => rfl⟩
    choose F spec using ex
    let R : Nat → P := Nat.rec (motive := fun _ => P) A (fun n D => if D n then (F n D []).out else D)
    let T := fun n => F n (R n)
    have step (n : Nat) : R (n+1) = if R n n then (T n []).out else R n := rfl
    have inv (n) : Big (R n) ∧ ∀ i, R n i → A i := by
      induction n with
      | zero => exact ⟨ha,fun _ => id⟩
      | succ n ih =>
        rw [step]
        split
        · rename_i hn
          have hg := ((spec n (R n)).1 hn ih.1 ih.2).2.1
          exact ⟨hg.1,fun i hi => ih.2 i (hg.2.1 i hi).2⟩
        · exact ih
    have sub (n) (hn : R n n) : Solves f (s ++ [n]) (Cut (R n) n) (T n) :=
      (spec n _).1 hn (inv n).1 (inv n).2
    let t := fun n => T n []
    let c := Big (fun n => R n n ∧ (t n).col)
    let d : Row := ⟨R, fun n => R n n ∧ ((t n).col ↔ c), c⟩
    have br : Branch d t := by
      refine ⟨fun n => ⟨fun hn => ⟨(sub n hn).1.1, ?_⟩, fun hn => ?_⟩, Iff.rfl, fun _ => Iff.rfl⟩
      · exact (step n).trans (if_pos hn)
      · exact (step n).trans (if_neg hn)
    refine ⟨joinT d T, ⟨rfl,?_⟩, fusion h ha (d := d) rfl br
      (fun n hn => (sub n hn).2.1), ?_⟩
    · rintro (_|⟨n,p⟩)
      · rw [List.append_nil,h]
        exact fun _ => br
      · by_cases hn : R n n
        · have hh := (sub n hn).1.2 p
          rw [List.append_assoc] at hh
          exact hh
        · rintro ⟨i,hi⟩
          change (T n p).r 0 i at hi
          have ht : T n = fun _ => blank := (spec n _).2 hn
          rw [ht] at hi
          exact False.elim hi
    · intro U hu
      have bu : Branch (U []) (fun n => U [n]) := by
        have hh := topLaw hu ha
        rw [h] at hh
        exact hh
      have child (n) (e : (U []).r n = R n) (hn : R n n) :
          (U [n]).out = (t n).out ∧ ((U [n]).col ↔ (t n).col) := by
        apply (sub n hn).2.2 (fun p => U (n::p))
        refine ⟨?_,fun p => ?_⟩
        · rw [← e]
          exact ((bu.1 n).1 (by rwa [e])).1
        · rw [List.append_assoc]
          exact hu.2 (n::p)
      have er (n) : (U []).r n = R n := by
        induction n with
        | zero => exact hu.1
        | succ n ie =>
          rw [step]
          split
          · rename_i hn
            exact ((bu.1 n).1 (by rwa [ie])).2.trans (child n ie hn).1
          · exact ((bu.1 n).2 (by rwa [ie])).trans ie
      have ep : pick (U []) (fun n => U [n]) = pick d t := by
        funext n
        apply propext
        change (U []).r n n ∧ (U [n]).col ↔ R n n ∧ (t n).col
        rw [er]
        exact and_congr_right (fun hn => (child n (er n) hn).2)
      have ec : (U []).col ↔ d.col := by rw [bu.2.1, ep, br.2.1]
      refine ⟨?_,ec⟩
      change (U []).out = d.out
      funext n
      apply propext
      rw [bu.2.2,br.2.2,er,ec]
      exact and_congr_right (fun hn => iff_congr (child n (er n) hn).2 Iff.rfl)

def key (a b : Nat) := (a+b)*(a+b+1) + (b+b)

lemma twice (a b : Nat) : 2*cantorPair a b = key a b := by
  obtain ⟨k,hk⟩ := Nat.even_mul_succ_self (a+b)
  unfold cantorPair key
  omega

lemma keyInj {a b c d : Nat} (h : key a b = key c d) : a = c ∧ b = d := by
  have lt (x y z w : Nat) (hl : x+y < z+w) : key x y < key z w := by
    unfold key
    have := Nat.mul_le_mul hl (Nat.succ_le_succ hl)
    nlinarith
  have hs : a+b = c+d := le_antisymm
    (le_of_not_gt (fun hl => (lt c d a b hl).ne h.symm))
    (le_of_not_gt (fun hl => (lt a b c d hl).ne h))
  unfold key at h
  rw [hs] at h
  omega

lemma encStep (s : List Nat) (n : Nat) :
    encodeList (s ++ [n]) = cantorPair (encodeList s) n + 1 := by
  simp [encodeList]

lemma encInj : Function.Injective encodeList := by
  intro s
  induction s using List.reverseRecOn with
  | nil =>
    intro t
    induction t using List.reverseRecOn with
    | nil => exact fun _ => rfl
    | append_singleton t n _ => rw [encStep]; change 0 = _ → _; omega
  | append_singleton s n ih =>
    intro t
    rw [encStep]
    induction t using List.reverseRecOn with
    | nil => change _ = 0 → _; omega
    | append_singleton t m _ =>
      rw [encStep]
      intro h
      obtain ⟨he,rfl⟩ := keyInj (a := encodeList s) (b := n) (c := encodeList t) (d := m)
        (by rw [← twice, ← twice, Nat.succ.inj h])
      rw [ih he]

def readRow (X : P) (s : Nat) : Row :=
  ⟨fun n i => X (key s (key (n+1) i + 1)), fun i => X (key s (key 0 i + 1)), X (key s 0)⟩

lemma pack (D : Nat → Row) : ∃ X, ∀ s, readRow X (2*s) = D s := by
  let addr := fun p : Nat × Nat => key p.1 p.2
  have inj : Function.Injective addr := by
    intro x y he
    exact Prod.ext (keyInj he).1 (keyInj he).2
  let F (d : Row) (p : Nat × Nat) := match p.1 with
    | 0 => d.out p.2
    | n+1 => d.r n p.2
  let G (p : Nat × Nat) := match p.2 with
    | 0 => (D (p.1/2)).col
    | j+1 => Function.extend addr (F (D (p.1/2))) (fun _ => False) j
  refine ⟨Function.extend addr G (fun _ => False),fun s => ?_⟩
  have aux (H : Nat × Nat → Prop) (i j : Nat) :
      Function.extend addr H (fun _ => False) (key i j) = H (i,j) :=
    inj.extend_apply _ _ (i,j)
  simp [readRow,aux,G,F]

def decode (X : P) : Tree := fun s => readRow X (2*encodeList s)
def ar (p : Arith0Form) (s : Nat) := evalArith0 (fun _ => s) p
def nextKey (s n : Nat) := key s n + 1 + 1
def rules (p q : Arith0Form) (X : P) :=
  (∀ i, (readRow X 0).r 0 i) ∧
  ∀ s, (∃ i, (readRow X (2*s)).r 0 i) →
    (ar p s → (∀ i, (readRow X (2*s)).out i ↔ (readRow X (2*s)).r 0 i) ∧
      ((readRow X (2*s)).col ↔ ar q s)) ∧
    (¬ ar p s → Branch (readRow X (2*s)) (fun n => readRow X (nextKey s n)))

lemma lawEq (p q : Arith0Form) (X : P) (s : List Nat) :
    Law (arithCode p q s) (decode X s) (fun n => decode X (s ++ [n])) ↔
    ((∃ i, (readRow X (2*encodeList s)).r 0 i) →
    (ar p (encodeList s) → (∀ i, (readRow X (2*encodeList s)).out i ↔
      (readRow X (2*encodeList s)).r 0 i) ∧
      ((readRow X (2*encodeList s)).col ↔ ar q (encodeList s))) ∧
    (¬ ar p (encodeList s) → Branch (readRow X (2*encodeList s))
      (fun n => readRow X (nextKey (encodeList s) n)))) := by
  have e (n : Nat) : 2 * encodeList (s ++ [n]) = nextKey (encodeList s) n := by
    rw [encStep,mul_add,twice]
    unfold nextKey
    omega
  unfold ar
  by_cases hp : evalArith0 (fun _ => encodeList s) p <;>
    simp [Law,arithCode,hp,decode,e,funext_iff]

def full : P := fun _ => True

lemma sound (p q : Arith0Form) (X : P) (h : rules p q X) :
    Valid (arithCode p q) [] full (decode X) := by
  refine ⟨funext (fun i => propext (iff_true_intro (h.1 i))),fun s => ?_⟩
  exact (lawEq p q X s).mpr (h.2 _)

lemma complete (p q : Arith0Form) (T : Tree) (h : Valid (arithCode p q) [] full T) :
    ∃ X, rules p q X ∧ decode X = T := by
  classical
  obtain ⟨X,hx⟩ := pack (Function.extend encodeList T (fun _ => blank))
  have e : decode X = T := by
    funext s
    exact (hx _).trans (encInj.extend_apply _ _ s)
  rw [← e] at h
  refine ⟨X, ⟨?_,?_⟩, e⟩
  · intro i
    change (decode X []).r 0 i
    rw [h.1]
    trivial
  · intro j
    by_cases hj : ∃ s, encodeList s = j
    · obtain ⟨s,rfl⟩ := hj
      exact (lawEq p q X s).mp (h.2 s)
    · rw [hx,Function.extend_apply' _ _ _ hj]
      rintro ⟨i,hi⟩
      exact False.elim hi

abbrev Env := Nat → Nat
def Agree (k : Nat) (a e : Env) := ∀ i, i < k → e (k-1-i) = a i
def N (k : Nat) (t : Env → Nat) :=
  ∃ u, ∀ a e, Agree k a e → evalNumTerm e u = t a
def D (k : Nat) (p : P → Env → Prop) :=
  ∃ f, ∀ X a e, Agree k a e → (evalArith2 X e f ↔ p X a)

variable {k : Nat} {s t : Env → Nat} {p q : P → Env → Prop}

lemma nv {i : Nat} (h : i < k) : N k (fun a => a i) :=
  ⟨.var (k-1-i),fun _ _ ha => ha i h⟩

lemma nz : N k (fun _ => 0) := ⟨.zero,fun _ _ _ => rfl⟩

lemma ns (h : N k s) : N k (fun a => s a + 1) := by
  obtain ⟨u,hu⟩ := h
  exact ⟨.succ u,fun a e ha => congrArg Nat.succ (hu a e ha)⟩

lemma na (h : N k s) (g : N k t) : N k (fun a => s a + t a) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := g
  exact ⟨.add u v,fun a e ha => congrArg₂ Nat.add (hu a e ha) (hv a e ha)⟩

lemma nm (h : N k s) (g : N k t) : N k (fun a => s a * t a) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := g
  exact ⟨.mul u v,fun a e ha => congrArg₂ Nat.mul (hu a e ha) (hv a e ha)⟩

lemma nk (h : N k s) (g : N k t) : N k (fun a => key (s a) (t a)) :=
  na (nm (na h g) (ns (na h g))) (na g g)

lemma dMem (h : N k s) : D k (fun X a => X (s a)) := by
  obtain ⟨u,hu⟩ := h
  exact ⟨.mem u,fun X a e ha => iff_of_eq (congrArg X (hu a e ha))⟩

lemma dLt (h : N k s) (g : N k t) : D k (fun _ a => s a < t a) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := g
  exact ⟨.lt u v,fun _ a e ha => by simp [evalArith2,hu a e ha,hv a e ha]⟩

lemma dn (h : D k p) : D k (fun X a => ¬ p X a) := by
  obtain ⟨f,hf⟩ := h
  exact ⟨.not f,fun X a e he => not_congr (hf X a e he)⟩

lemma da (h : D k p) (g : D k q) : D k (fun X a => p X a ∧ q X a) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨u,hu⟩ := g
  exact ⟨.and f u,fun X a e he => and_congr (hf X a e he) (hu X a e he)⟩

lemma di (h : D k p) (g : D k q) : D k (fun X a => p X a → q X a) := by
  simpa only [not_and,not_not] using dn (da h (dn g))

lemma db (h : D k p) (g : D k q) : D k (fun X a => p X a ↔ q X a) := by
  simpa only [← iff_iff_implies_and_implies] using da (di h g) (di g h)

def push (a : Env) (n : Nat) : Env
  | 0 => n
  | i+1 => a i

lemma agreePush {a e : Env} (ha : Agree k a e) (n : Nat) :
    Agree (k+1) (push a n) (updateEnv e k n) := by
  rintro (_|i) hi
  · simp [push, updateEnv]
  · have hl : i < k := by omega
    rw [show k+1-1-(i+1) = k-1-i by omega]
    simp [push,updateEnv,show k-1-i ≠ k by omega, ha i hl]

lemma de {r : P → Env → Nat → Prop}
    (h : D (k+1) (fun X a => r X (fun i => a (i+1)) (a 0))) :
    D k (fun X a => ∃ n, r X a n) := by
  obtain ⟨f,hf⟩ := h
  exact ⟨.ex k f,fun X a e he => exists_congr (fun n => hf X _ _ (agreePush he n))⟩

lemma du {r : P → Env → Nat → Prop}
    (h : D (k+1) (fun X a => r X (fun i => a (i+1)) (a 0))) :
    D k (fun X a => ∀ n, r X a n) := by
  simpa only [not_exists,not_not] using
    dn (de (r := fun X a n => ¬ r X a n) (dn h))

lemma lift0 (f : Arith0Form) : ∃ g, ∀ X e, evalArith2 X e g ↔ evalArith0 e f := by
  induction f with
  | eq u v => exact ⟨.eq u v,fun _ _ => Iff.rfl⟩
  | lt u v => exact ⟨.lt u v,fun _ _ => Iff.rfl⟩
  | not _ ih =>
    obtain ⟨g,hg⟩ := ih
    exact ⟨.not g,fun X e => not_congr (hg X e)⟩
  | and _ _ ih jh =>
    obtain ⟨g,hg⟩ := ih
    obtain ⟨f,hf⟩ := jh
    exact ⟨.and g f,fun X e => and_congr (hg X e) (hf X e)⟩
  | ex v _ ih =>
    obtain ⟨g,hg⟩ := ih
    exact ⟨.ex v g,fun X e => exists_congr (fun _ => hg X _)⟩

lemma dAr (f : Arith0Form) (hf : OnlyVar0 f) (h : N k s) :
    D k (fun _ a => ar f (s a)) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨g,hg⟩ := lift0 f
  refine ⟨.ex (k+1) (.and (.eq (.var (k+1)) u)
    (.ex 0 (.and (.eq (.var 0) (.var (k+1))) g))), ?_⟩
  intro X a e he
  have he' (n : Nat) : Agree k a (updateEnv e (k+1) n) := by
    intro i hi
    simp [updateEnv, show k-1-i ≠ k+1 by omega, he i hi]
  have hv (n : Nat) : updateEnv e (k+1) n (k+1) = n := by simp [updateEnv]
  have hw (n m : Nat) : updateEnv (updateEnv e (k+1) n) 0 m (k+1) = n := by simp [updateEnv]
  have hz (n m : Nat) : updateEnv (updateEnv e (k+1) n) 0 m 0 = m := by simp [updateEnv]
  simp only [evalArith2,evalNumTerm,hv,hw,hz,hu _ _ (he' _),hg,exists_eq_left]
  exact hf _ _ (by simp [updateEnv])

lemma dR {u : Env → Nat} (hs : N k s) (ht : N k t) (hu : N k u) :
    D k (fun X a => (readRow X (s a)).r (t a) (u a)) :=
  dMem (nk hs (ns (nk (ns ht) hu)))

lemma dO (hs : N k s) (ht : N k t) :
    D k (fun X a => (readRow X (s a)).out (t a)) :=
  dMem (nk hs (ns (nk nz ht)))

lemma dC (hs : N k s) : D k (fun X a => (readRow X (s a)).col) :=
  dMem (nk hs nz)

lemma dLe (hs : N k s) (ht : N k t) : D k (fun _ a => s a ≤ t a) := by
  simpa only [not_lt] using dn (dLt ht hs)

lemma nextN (hs : N k s) (ht : N k t) : N k (fun a => nextKey (s a) (t a)) :=
  ns (ns (nk hs ht))

lemma doubleN (hs : N k s) : N k (fun a => 2 * s a) :=
  nm (ns (ns nz)) hs

set_option maxHeartbeats 1500000 in
lemma dRules (f g : Arith0Form) (hf : OnlyVar0 f) (hg : OnlyVar0 g) :
    D 1 (fun X _ => rules f g X) := by
  simp only [rules,Branch,funext_iff,eq_iff_iff,Cut,Big,pick]
  repeat' first
    | apply da
    | apply db
    | apply dn
    | apply di
    | apply du
    | apply de
    | apply dAr f hf
    | apply dAr g hg
    | apply dLe
    | apply dLt
    | apply dR
    | apply dO
    | apply dC
    | exact nz
    | apply nv; decide
    | apply doubleN
    | apply nextN
    | apply ns

lemma hyp (f g : Arith0Form) (hf : OnlyVar0 f) (hg : OnlyVar0 g)
    (T : Tree) (ht : Solves (arithCode f g) [] full T) : IsHyp (T []).out := by
  have hr := dRules f g hf hg
  have ho : D 1 (fun X a => (readRow X 0).out (a 0)) := dO nz (nv (by decide))
  obtain ⟨X,hx,he⟩ := complete f g T ht.1
  have uniq (Y) (hy : rules f g Y) : (readRow Y 0).out = (T []).out :=
    (ht.2.2 _ (sound f g Y hy)).1
  have agree (n) : Agree 1 (fun _ => n) (fun _ => n) := fun _ _ => rfl
  constructor
  · obtain ⟨p,hp⟩ := da hr ho
    refine ⟨p,fun n => ⟨fun hn => ⟨X,(hp X _ _ (agree n)).mpr ⟨hx,?_⟩⟩,?_⟩⟩
    · rwa [uniq X hx]
    · rintro ⟨Y,hy⟩
      obtain ⟨h1,h2⟩ := (hp Y _ _ (agree n)).mp hy
      rwa [uniq Y h1] at h2
  · obtain ⟨p,hp⟩ := di hr ho
    refine ⟨p,fun n => ⟨fun hn Y => (hp Y _ _ (agree n)).mpr (fun hy => ?_),?_⟩⟩
    · rwa [uniq Y hy]
    · intro h
      have hh := (hp X _ _ (agree n)).mp (h X) hx
      rwa [uniq X hx] at hh

lemma result {f : Code} {A : P} {d : Row} (h : Good f [] A d) :
    ∃ B c, InRange B = d.out ∧ IsHomogeneous f B c := by
  classical
  obtain ⟨B,hB⟩ := enum h.1
  refine ⟨B,decide d.col,hB,?_⟩
  intro C hc
  have hi : Inside C d.out := fun i => by
    rw [← hB]
    exact hc _ ⟨i,rfl⟩
  obtain ⟨b,hb,hit⟩ := h.2.2 _ hi
  have e : decide d.col = b := by simp [hb]
  rw [e]
  simpa only [Hit,List.nil_append,EvalClopen] using hit

lemma ramsey (f : Code) (hf : ClopenAt f []) (A : InfSet) :
    ∃ B c, SubInf B A ∧ IsHomogeneous f B c := by
  obtain ⟨T,ht⟩ := solveTree hf (InRange A)
    (fun n => ⟨_,grow A n,n,rfl⟩) (by simp [Over,AboveList])
  obtain ⟨B,c,e,h⟩ := result ht.2.1
  exact ⟨B,c,fun n hn => ht.2.1.2.1 n (by rwa [← e]),h⟩

lemma basis (f g : Arith0Form) (hf : OnlyVar0 f) (hg : OnlyVar0 g)
    (h : ClopenAt (arithCode f g) []) :
    ∃ B c, IsHomogeneous (arithCode f g) B c ∧ IsHyp (InRange B) := by
  obtain ⟨T,ht⟩ := solveTree h full (fun n => ⟨n,le_rfl,True.intro⟩) (by simp [Over,AboveList])
  obtain ⟨B,c,e,hc⟩ := result ht.2.1
  exact ⟨B,c,hc,by rw [e]; exact hyp f g hf hg T ht⟩

deriving instance Countable for NumTerm
deriving instance Countable for Arith2Form

lemma diagonal (F : Arith2Form → P) :
    ∃ A : P, ¬ ∃ p, ∀ n, A n ↔ F p n := by
  let _ : Nonempty Arith2Form := ⟨.mem .zero⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat Arith2Form
  refine ⟨fun n => ¬ F (f n) n, ?_⟩
  rintro ⟨p,hp⟩
  obtain ⟨n,rfl⟩ := hf p
  have h : ¬ F (f n) n ↔ F (f n) n := hp n
  have hn : ¬ F (f n) n := fun ht => h.mpr ht ht
  exact hn (h.mp hn)

lemma proper :
    (∃ A, ¬ IsSigma11 A ∧ ¬ IsHyp A) ∧ (∃ A, ¬ IsPi11 A ∧ ¬ IsHyp A) := by
  obtain ⟨A,hA⟩ := diagonal (fun f n => ∃ X, evalArith2 X (fun _ => n) f)
  obtain ⟨B,hB⟩ := diagonal (fun f n => ∀ X, evalArith2 X (fun _ => n) f)
  exact ⟨⟨A,hA,fun h => hA h.1⟩,⟨B,hB,fun h => hB h.2⟩⟩

end OMA.S_mo_314621.Sol

open OMA.S_mo_314621.Sol

theorem OMA.solution : type_of% @OMA.S_mo_314621.main :=
  ⟨ramsey, barrier, basis, proper⟩
