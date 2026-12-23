import FormalConjectures.ErdosProblems.«895»
import Mathlib.Combinatorics.Hindman

namespace OMA.E895
open Filter
open scoped BigOperators Classical

inductive Let | A | B | C deriving DecidableEq
inductive Pair | p12 | p13 | p23 deriving DecidableEq
inductive Col | one | two | three | oneTwo | twoThree | all deriving DecidableEq
open Let Pair Col

def proj : Pair → Col → Option Let
  | p12, one => some A | p12, two => some B | p12, three => none | p12, oneTwo => some C | p12, twoThree => some B | p12, all => some C
  | p13, one => some A | p13, two => none | p13, three => some B | p13, oneTwo => some A | p13, twoThree => some B | p13, all => some C
  | p23, one => none | p23, two => some A | p23, three => some B | p23, oneTwo => some A | p23, twoThree => some C | p23, all => some C

def bg : Let → Let → List Col
  | A, B => [one, two, three] | B, A => [three, two, one] | A, C => [one, oneTwo, all]
  | C, A => [all, oneTwo, one] | B, C => [three, twoThree, all] | C, B => [all, twoThree, three] | _, _ => []

def weave : List Let → List Col | a :: b :: w => bg a b ++ weave (b :: w) | _ => []
def eval {X : Type} (f : Let → X → X) (w : List Let) (x : X) : X := w.foldr f x
def adm : List Let → Prop | a :: b :: w => a ≠ b ∧ adm (b :: w) | _ => True

def shift : Let → ℕ → ℕ × ℕ → ℕ × ℕ | A, t, (x, y) => (x + t, y) | B, t, (x, y) => (x, y + t) | C, t, (x, y) => (x + t, y + t)
def move : Col → ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | one, t, (x, y, z) => (x + t, y, z) | two, t, (x, y, z) => (x, y + t, z) | three, t, (x, y, z) => (x, y, z + t)
  | oneTwo, t, (x, y, z) => (x + t, y + t, z) | twoThree, t, (x, y, z) => (x, y + t, z + t) | all, t, (x, y, z) => (x + t, y + t, z + t)
def pick : Pair → ℕ × ℕ × ℕ → ℕ × ℕ | p12, (x, y, _) => (x, y) | p13, (x, _, z) => (x, z) | p23, (_, y, z) => (y, z)

def push (u : Let) : List Let → List Let | [] => [u] | v :: l => if u = v then v :: l else u :: v :: l
def red : List Let → List Let | [] => [] | u :: l => push u (red l)
def code : Bool → Bool → Option Let | false, false => none | true, false => some A | false, true => some B | true, true => some C
def word {n : ℕ} (s t : Fin n → Bool) : List Let := (List.ofFn fun i => code (s i) (t i)).filterMap id
def mSum : {n : ℕ} → (Fin n → Bool) → (Fin n → ℕ) → ℕ
  | 0, _, _ => 0 | _ + 1, s, a => (if s 0 then a 0 else 0) + mSum (fun i => s i.succ) (fun i => a i.succ)

lemma u_ex : ∃ u : Ultrafilter ℕ+, (Ultrafilter.add (M := ℕ+)).add u u = u :=
  let ⟨u, hu, _⟩ := Hindman.exists_idempotent_ultrafilter_le_FS (Stream'.const (1 : ℕ+)); ⟨u, hu⟩
noncomputable def u : Ultrafilter ℕ+ := u_ex.choose
def Q (P : ℕ → Prop) : Prop := ∀ᶠ x : ℕ+ in u, P (x : ℕ)
def op (l : Let) (H : ℕ × ℕ → Prop) (s : ℕ × ℕ) : Prop := Q fun t => H (shift l t s)
def Ty : (k : ℕ) → ((Fin k → ℕ) → Prop) → Prop
  | 0, P => P Fin.elim0 | k + 1, P => Q fun t => Ty k fun a => P (Fin.cases t a)

lemma qadd (P : ℕ → Prop) : Q (fun x => Q fun y => P (x + y)) ↔ Q P := by
  change (∀ᶠ x : ℕ+ in u, ∀ᶠ y : ℕ+ in u, P (((x + y : ℕ+) : ℕ))) ↔ ∀ᶠ x : ℕ+ in u, P (x : ℕ)
  rw [← Ultrafilter.eventually_add u u fun z : ℕ+ => P (z : ℕ)]
  change (∀ᶠ z : ℕ+ in (Ultrafilter.add (M := ℕ+)).add u u, P (z : ℕ)) ↔ _
  rw [show (Ultrafilter.add (M := ℕ+)).add u u = u from u_ex.choose_spec]

lemma qtail (b : ℕ) : Q (b < ·) := by
  induction b with
  | zero => exact Eventually.of_forall fun x : ℕ+ => x.2
  | succ b ih => exact (qadd _).1 (ih.mono fun _ hx => (Eventually.of_forall fun y : ℕ+ => y.pos).mono fun y hy => by have : 0 < (y : ℕ) := hy; omega)

lemma op_idem (l : Let) (H : ℕ × ℕ → Prop) : op l (op l H) = op l H := funext fun ⟨x, y⟩ => propext <| by
  have hs (t v : ℕ) : shift l v (shift l t (x, y)) = shift l (t + v) (x, y) := by cases l <;> simp [shift, Nat.add_assoc]
  simp only [op, hs]; exact qadd fun t => H (shift l t (x, y))

lemma eval_weave (a b : Let) (w : List Let) (h : adm (a :: b :: w)) (p : Pair) (H : ℕ × ℕ → Prop) :
    eval op ((weave (a :: b :: w)).filterMap (proj p)) H = eval op (a :: b :: w) H := by
  have hbg (x y : Let) (hn : x ≠ y) (X : ℕ × ℕ → Prop) : eval op ((bg x y).filterMap (proj p)) X = op x (op y X) := by
    cases x <;> cases y <;> cases p <;> simp_all [bg, proj, eval, List.foldr, List.filterMap, op_idem]
  cases w with
  | nil => simp only [weave, List.append_nil]; exact hbg a b h.1 H
  | cons c cs =>
    have ih := eval_weave b c cs h.2 p H
    rw [show weave (a :: b :: c :: cs) = bg a b ++ weave (b :: c :: cs) from rfl, List.filterMap_append,
      show ∀ l1 l2 X, eval op (l1 ++ l2) X = eval op l1 (eval op l2 X) from fun _ _ _ => by simp [eval, List.foldr_append], hbg a b h.1, ih]
    change op a (op b (op b (eval op (c :: cs) H))) = op a (op b (eval op (c :: cs) H)); rw [op_idem]
termination_by w.length

lemma red_nonedge (H : ℕ × ℕ → Prop) (cov : ∀ x y z, H (x, y) ∨ H (x, z) ∨ H (y, z))
    (a b : Let) (w : List Let) (h : adm (a :: b :: w)) : eval op (a :: b :: w) H (0, 0) := by
  have hproj (v : List Col) (s : ℕ × ℕ × ℕ) :
      eval op (v.filterMap (proj p12)) H (pick p12 s) ∨ eval op (v.filterMap (proj p13)) H (pick p13 s) ∨ eval op (v.filterMap (proj p23)) H (pick p23 s) := by
    induction v generalizing s with
    | nil => exact cov s.1 s.2.1 s.2.2
    | cons c cs ih =>
      have hst (p : Pair) : Q (fun t => eval op (cs.filterMap (proj p)) H (pick p (move c t s))) → eval op ((c :: cs).filterMap (proj p)) H (pick p s) := by
        rcases s with ⟨x, y, z⟩; cases p <;> cases c <;> simp [proj, move, pick, shift, op, eval, List.filterMap, Q, eventually_const]
      have hall : Q fun t => eval op (cs.filterMap (proj p12)) H (pick p12 (move c t s)) ∨
          eval op (cs.filterMap (proj p13)) H (pick p13 (move c t s)) ∨ eval op (cs.filterMap (proj p23)) H (pick p23 (move c t s)) :=
        Eventually.of_forall fun t => ih (move c t s)
      rcases Ultrafilter.eventually_or.1 hall with h1 | h2
      · exact Or.inl (hst p12 h1)
      · rcases Ultrafilter.eventually_or.1 h2 with h2 | h3
        · exact Or.inr (Or.inl (hst p13 h2))
        · exact Or.inr (Or.inr (hst p23 h3))
  have ⟨p, hp⟩ : ∃ p, eval op ((weave (a :: b :: w)).filterMap (proj p)) H (pick p (0, 0, 0)) := by
    rcases hproj (weave (a :: b :: w)) (0, 0, 0) with h1 | h2 | h3
    · exact ⟨p12, h1⟩
    · exact ⟨p13, h2⟩
    · exact ⟨p23, h3⟩
  rw [eval_weave a b w h p H] at hp; cases p <;> exact hp

lemma ty_mono {k : ℕ} {P R : (Fin k → ℕ) → Prop} (h : ∀ a, P a → R a) (hp : Ty k P) : Ty k R := by
  induction k with | zero => exact h _ hp | succ k ih => exact hp.mono fun t ht => ih (fun a => h (Fin.cases t a)) ht

lemma ty_true (k : ℕ) : Ty k fun _ => True := by
  induction k with | zero => trivial | succ k ih => exact Eventually.of_forall fun _ => ih

lemma ty_and {k : ℕ} {P R : (Fin k → ℕ) → Prop} (hp : Ty k P) (hr : Ty k R) : Ty k fun a => P a ∧ R a := by
  induction k with | zero => exact ⟨hp, hr⟩ | succ k ih => exact (hp.and hr).mono fun _ h => ih h.1 h.2

lemma ty_list {ι : Type} {k : ℕ} (L : List ι) (P : ι → (Fin k → ℕ) → Prop) (hp : ∀ j ∈ L, Ty k (P j)) :
    Ty k fun a => ∀ j ∈ L, P j a := by
  induction L with
  | nil => exact ty_mono (fun _ _ _ hj => (List.not_mem_nil hj).elim) (ty_true k)
  | cons i is ih =>
    refine ty_mono (fun a h j hj => ?_) (ty_and (hp i (by simp)) (ih fun j hj => hp j (by simp [hj])))
    rcases List.mem_cons.1 hj with rfl | hj
    · exact h.1
    · exact h.2 j hj

lemma choose_inc {k : ℕ} (P : (Fin k → ℕ) → Prop) (hP : Ty k P) (lo : ℕ) :
    ∃ a, P a ∧ (∀ i, lo < a i) ∧ StrictMono a := by
  induction k generalizing lo with
  | zero => exact ⟨Fin.elim0, hP, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨t, ht, hrest⟩ := ((qtail lo).and hP).exists
    obtain ⟨b, hb, htb, hinc⟩ := ih (fun a => P (Fin.cases t a)) hrest t
    refine ⟨Fin.cases t b, hb, fun i => Fin.cases ht (fun j => Nat.lt_trans ht (htb j)) i, fun i => ?_⟩
    refine Fin.cases (fun j => Fin.cases (fun h => (Nat.lt_irrefl 0 h).elim) (fun j' _ => htb j') j)
      (fun i' j => Fin.cases (fun h => (Nat.not_lt_zero _ h).elim) (fun j' h => hinc (Nat.lt_of_succ_lt_succ h)) j) i

lemma inf_assert (k : ℕ) (G : SimpleGraph ℕ) (hG : G.CliqueFree 3) :
    ∃ a : Fin k → ℕ, StrictMono a ∧ (∀ i, 0 < a i) ∧
      ∀ S T : Finset (Fin k), S.Nonempty → T.Nonempty → (∑ i ∈ S, a i) ≠ (∑ i ∈ T, a i) → ¬ G.Adj (∑ i ∈ S, a i) (∑ i ∈ T, a i) := by
  let H : ℕ × ℕ → Prop := fun s => ¬ G.Adj s.1 s.2
  have cov (x y z : ℕ) : H (x, y) ∨ H (x, z) ∨ H (y, z) := by
    by_cases h1 : G.Adj x y
    · by_cases h2 : G.Adj x z
      · exact Or.inr (Or.inr fun h3 => hG {x, y, z} (G.is3Clique_triple_iff.2 ⟨h1, h2, h3⟩))
      · exact Or.inr (Or.inl h2)
    · exact Or.inl h1
  have hmem_red (v : Let) (l : List Let) : v ∈ red l ↔ v ∈ l := by
    induction l with
    | nil => simp [red]
    | cons a l ih =>
      simp only [red, List.mem_cons]
      cases h : red l with
      | nil => simp [push, ← ih, h]
      | cons b t =>
        rw [← ih, h]
        by_cases ab : a = b
        · subst a; simp [push]
        · simp [push, ab]
  have hadm_red (l : List Let) : adm (red l) := by
    induction l with
    | nil => trivial
    | cons a l ih =>
      change adm (push a (red l))
      cases h : red l with
      | nil => trivial
      | cons b t =>
        by_cases ab : a = b
        · simpa [push, ab, h] using ih
        · simp only [push, if_neg ab]; exact ⟨ab, h ▸ ih⟩
  have hev_red (l : List Let) (X : ℕ × ℕ → Prop) : eval op (red l) X = eval op l X := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      change eval op (push a (red l)) X = op a (eval op l X); rw [← ih]
      cases h : red l with
      | nil => rfl
      | cons b t =>
        by_cases ab : a = b
        · subst a; change eval op (if b = b then b :: t else b :: b :: t) X = _; simp [eval, List.foldr, op_idem]
        · simp [push, ab, eval]
  have hty_ev : ∀ {n : ℕ} (s t : Fin n → Bool) (z : ℕ × ℕ), Ty n (fun v => H (z.1 + mSum s v, z.2 + mSum t v)) ↔ eval op (word s t) H z := by
    intro n; induction n with
    | zero => intro s t z; simp [Ty, mSum, word, eval]
    | succ n ih =>
      intro s t z
      let ss := fun i : Fin n => s i.succ; let tt := fun i : Fin n => t i.succ; let tl := eval op (word ss tt) H
      have h (a : ℕ) : Ty n (fun v => H (z.1 + mSum s (Fin.cases a v), z.2 + mSum t (Fin.cases a v))) ↔ tl (z.1 + (if s 0 then a else 0), z.2 + (if t 0 then a else 0)) := by
        simpa [ss, tt, tl, mSum, Nat.add_assoc] using ih ss tt (z.1 + (if s 0 then a else 0), z.2 + (if t 0 then a else 0))
      have he : word s t = match code (s 0) (t 0) with | none => word ss tt | some u => u :: word ss tt := by
        simp only [word, List.ofFn_succ, List.filterMap_cons, id_eq, ss, tt]; cases code (s 0) (t 0) <;> rfl
      change Q (fun a => Ty n fun v => H (z.1 + mSum s (Fin.cases a v), z.2 + mSum t (Fin.cases a v))) ↔ _
      rw [show (fun a => Ty n fun v => H (z.1 + mSum s (Fin.cases a v), z.2 + mSum t (Fin.cases a v))) =
        (fun a => tl (z.1 + (if s 0 then a else 0), z.2 + (if t 0 then a else 0))) from funext fun a => propext (h a), he]
      cases ha : s 0 <;> cases hb : t 0 <;> simp [ha, hb, code, eval, tl, op, shift, Q, eventually_const]
  have hms : ∀ {n : ℕ} (s : Fin n → Bool) (v : Fin n → ℕ), mSum s v = ∑ i, if s i then v i else 0 := by
    intro n; induction n with
    | zero => intros; simp [mSum]
    | succ n ih =>
      intro s v; rw [Fin.univ_succAbove n 0, Finset.sum_cons, Finset.sum_map, Fin.coe_succAboveEmb, Fin.succAbove_zero]
      change (if s 0 then v 0 else 0) + mSum (fun i => s i.succ) (fun i => v i.succ) = _; rw [ih]
  have hpair (S T : Finset (Fin k)) (hs : S.Nonempty) (ht : T.Nonempty) (hne : S ≠ T) : Ty k fun a => H (∑ i ∈ S, a i, ∑ i ∈ T, a i) := by
    let s := fun i => decide (i ∈ S); let t := fun i => decide (i ∈ T)
    obtain ⟨i, hi⟩ := hs; obtain ⟨j, hj⟩ := ht
    have hd : ∃ d, s d ≠ t d := by_contra fun h => hne (by ext x; push Not at h; have := h x; by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ T <;> simp_all [s, t])
    obtain ⟨d, hdiff⟩ := hd
    have h2 : ∃ a b l, red (word s t) = a :: b :: l := by
      have aux (x : Fin k) {u : Let} (hu : code (s x) (t x) = some u) : u ∈ red (word s t) :=
        (hmem_red ..).2 (List.mem_filterMap.2 ⟨some u, List.mem_ofFn.2 ⟨x, hu⟩, rfl⟩)
      cases he : red (word s t) with
      | nil => cases ht' : t i <;> [have z := aux i (u := A) (by simp [s, hi, ht', code]); have z := aux i (u := C) (by simp [s, hi, ht', code])] <;> simp [he] at z
      | cons a l =>
        cases l with
        | cons b l => exact ⟨a, b, l, rfl⟩
        | nil =>
          have fix (x : Fin k) {u : Let} (hu : code (s x) (t x) = some u) : u = a := by simpa [he] using aux x hu
          cases a with
          | A => cases hh : s j <;> [have := fix j (u := B) (by simp [t, hj, hh, code]); have := fix j (u := C) (by simp [t, hj, hh, code])] <;> contradiction
          | B => cases hh : t i <;> [have := fix i (u := A) (by simp [s, hi, hh, code]); have := fix i (u := C) (by simp [s, hi, hh, code])] <;> contradiction
          | C =>
            cases hh : s d <;> cases hh' : t d
            · simp [hh, hh'] at hdiff
            · have := fix d (u := B) (by simp [code, hh, hh']); contradiction
            · have := fix d (u := A) (by simp [code, hh, hh']); contradiction
            · simp [hh, hh'] at hdiff
    obtain ⟨a, b, l, he⟩ := h2
    have hval := red_nonedge H cov a b l (he ▸ hadm_red (word s t))
    rw [← he, hev_red] at hval
    have := (hty_ev s t (0, 0)).2 hval
    simpa only [zero_add, hms, s, t, decide_eq_true_eq, Finset.sum_ite_mem, Finset.univ_inter] using this
  let L : List (Finset (Fin k)) := Finset.univ.toList
  let P (S T : Finset (Fin k)) (a : Fin k → ℕ) := S.Nonempty → T.Nonempty → S ≠ T → H (∑ i ∈ S, a i, ∑ i ∈ T, a i)
  have hP (S T : Finset (Fin k)) : Ty k (P S T) := by
    by_cases h : S.Nonempty ∧ T.Nonempty ∧ S ≠ T
    · exact ty_mono (fun _ z _ _ _ => z) (hpair S T h.1 h.2.1 h.2.2)
    · exact ty_mono (fun _ _ h1 h2 h3 => (h ⟨h1, h2, h3⟩).elim) (ty_true k)
  obtain ⟨a, ha, hpos, hinc⟩ := choose_inc _ (ty_list L _ fun S _ => ty_list L (P S) fun T _ => hP S T) 0
  exact ⟨a, hinc, hpos, fun S T hs ht hn => ha S (Finset.mem_toList.2 (Finset.mem_univ S)) T (Finset.mem_toList.2 (Finset.mem_univ T)) hs ht fun e => hn (congrArg (fun X => ∑ i ∈ X, a i) e)⟩

end OMA.E895

open OMA.E895 Filter
open scoped BigOperators Classical

theorem OMA.solution : type_of% @Erdos895.erdos_895.variants.hindman := fun k => by
  by_contra hc; rw [eventually_atTop] at hc; push Not at hc
  obtain ⟨N, hN⟩ := Classical.axiomOfChoice fun m : ℕ => hc (m + 1)
  choose gs htri hbad using fun m => by simpa only [not_forall, Classical.not_imp] using (hN m).2
  let emb (m : ℕ) : Set.Icc 1 (N m) ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  let gs' (m : ℕ) := (gs m).map (emb m)
  have htri' (m : ℕ) : (gs' m).CliqueFree 3 :=
    have : Nonempty (Set.Icc 1 (N m)) := ⟨⟨1, le_rfl, by have := (hN m).1; omega⟩⟩
    SimpleGraph.cliqueFree_map_iff.2 (htri m)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let L : SimpleGraph ℕ := ⟨fun x y => ∀ᶠ m in U, (gs' m).Adj x y, ⟨fun _ _ h => h.mono fun _ e => e.symm⟩,
    ⟨fun x h => by obtain ⟨m, hm⟩ := h.exists; exact (gs' m).loopless.irrefl x hm⟩⟩
  have hL : L.CliqueFree 3 := fun t ht => by
    obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := L.is3Clique_iff.1 ht
    obtain ⟨m, he⟩ := (hxy.and (hxz.and hyz)).exists
    exact htri' m {x, y, z} ((gs' m).is3Clique_triple_iff.2 he)
  obtain ⟨a, ha, hp, hi⟩ := inf_assert k L hL
  let sm (S : Finset (Fin k)) := ∑ i ∈ S, a i
  have hb : ∀ᶠ m in U, ∀ S : Finset (Fin k), sm S ≤ N m := eventually_all.2 fun S =>
    ((eventually_ge_atTop (sm S)).filter_mono (Ultrafilter.of_le _)).mono fun m hm => by have := (hN m).1; omega
  have he : ∀ᶠ m in U, ∀ S T : Finset (Fin k), S.Nonempty → T.Nonempty → sm S ≠ sm T → ¬ (gs' m).Adj (sm S) (sm T) :=
    eventually_all.2 fun S => eventually_all.2 fun T => by
      by_cases h : S.Nonempty ∧ T.Nonempty ∧ sm S ≠ sm T
      · exact (U.eventually_not.2 (hi S T h.1 h.2.1 h.2.2)).mono fun _ hm _ _ _ => hm
      · exact Eventually.of_forall fun _ h1 h2 h3 => (h ⟨h1, h2, h3⟩).elim
  obtain ⟨m, hm, hne⟩ := (hb.and he).exists
  let fs : Set ℕ := {x | ∃ S : Finset (Fin k), S.Nonempty ∧ x = sm S}
  have hsub : fs ⊆ Set.Icc 1 (N m) := by
    rintro x ⟨S, ⟨i, hiS⟩, rfl⟩
    exact ⟨(hp i).trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hiS), hm S⟩
  refine hbad m a ha (Subtype.val ⁻¹' fs) ((gs m).isIndepSet_iff.2 fun x hx y hy hxy hAdj => ?_) ?_
  · obtain ⟨S, hS, hs⟩ := hx; obtain ⟨T, hT, ht⟩ := hy
    exact hne S T hS hT (fun e => hxy (Subtype.ext (hs.trans (e.trans ht.symm)))) (by rw [← hs, ← ht]; exact SimpleGraph.map_adj_apply.2 hAdj)
  · ext x; exact ⟨fun ⟨_, hy, h⟩ => h ▸ hy, fun hx => ⟨⟨x, hsub hx⟩, hx, rfl⟩⟩
