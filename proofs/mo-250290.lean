import OMAStatements.S_mo_250290
import Mathlib

open OMA.S_mo_250290

namespace Overlap

abbrev Word := List ℕ
abbrev Table := List Word

def Valid (r : Table) : Prop :=
  2 ≤ r.length ∧ ∀ rhs ∈ r, ∀ i ∈ rhs, i < r.length

def Inside (s : ℕ) (x : Word) : Prop := ∀ i ∈ x, i < s

def image (r : Table) (m : ℕ) (x : Word) := (substitute r)^[m] x

lemma image_add (r : Table) (m k : ℕ) (x : Word) :
    image r (m + k) x = image r m (image r k x) :=
  Function.iterate_add_apply _ _ _ _

@[simp] lemma image_zero (r : Table) (x : Word) : image r 0 x = x := rfl

lemma image_succ (r : Table) (m : ℕ) (x : Word) :
    image r (m + 1) x = image r m (substitute r x) := rfl

@[simp] lemma image_nil (r : Table) (m : ℕ) : image r m [] = [] := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih

lemma image_append (r : Table) (m : ℕ) (x y : Word) :
    image r m (x ++ y) = image r m x ++ image r m y := by
  induction m generalizing x y with
  | zero => rfl
  | succ m ih => simp only [image_succ, substitute, List.flatMap_append, ih]

lemma inside_step {r : Table} (hr : Valid r) (x : Word) :
    Inside r.length (substitute r x) := by
  intro a ha
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ha
  cases h : r[i]? with
  | none => simp [h] at hi
  | some w =>
    rw [h] at hi
    exact hr.2 w (List.mem_of_getElem? h) a hi

lemma inside_image {r : Table} (hr : Valid r) (m : ℕ) {x : Word}
    (hx : Inside r.length x) : Inside r.length (image r m x) := by
  cases m with
  | zero => exact hx
  | succ m =>
    rw [Nat.add_comm m 1, image_add]
    exact inside_step hr _

/- A prefix of fixed length, read in either direction, is compatible with
   concatenation. In particular an empty letter image never costs a position. -/

def orient (back : Bool) (x : Word) := if back then x.reverse else x

def cut (back : Bool) (b : ℕ) (x : Word) := (orient back x).take b

lemma take_congr {b : ℕ} {x x' y y' : Word}
    (hx : x.take b = x'.take b) (hy : y.take b = y'.take b) :
    (x ++ y).take b = (x' ++ y').take b := by
  have h := congrArg List.length hx
  simp only [List.length_take] at h
  have he : b - x.length = b - x'.length := by omega
  have hy' := congrArg (List.take (b - x'.length)) hy
  simp only [List.take_take, Nat.min_eq_left (Nat.sub_le _ _)] at hy'
  rw [List.take_append, List.take_append, hx, he, hy']

lemma cut_congr {d : Bool} {b : ℕ} {x x' y y' : Word}
    (hx : cut d b x = cut d b x') (hy : cut d b y = cut d b y') :
    cut d b (x ++ y) = cut d b (x' ++ y') := by
  cases d
  · exact take_congr hx hy
  · simp only [cut, orient, ↓reduceIte, List.reverse_append] at *
    exact take_congr hy hx

lemma cut_image_congr {r : Table} {d : Bool} {b m k : ℕ}
    (h : ∀ a < r.length, cut d b (image r m [a]) = cut d b (image r k [a]))
    {x : Word} (hx : Inside r.length x) :
    cut d b (image r m x) = cut d b (image r k x) := by
  induction x with
  | nil => simp
  | cons a x ih =>
    rw [← List.singleton_append, image_append, image_append]
    exact cut_congr (h a (hx a (by simp))) (ih (fun i hi => hx i (by simp [hi])))

/-- Encode each truncated letter image as a fixed number of optional symbols. -/
def state (r : Table) (d : Bool) (b m : ℕ) :
    Fin r.length → Fin b → Option (Fin r.length) :=
  fun i j => ((cut d b (image r m [i.val]))[j.val]?).bind fun a =>
    if ha : a < r.length then some ⟨a, ha⟩ else none

lemma read_state {r : Table} (hr : Valid r) (d : Bool) (b m : ℕ)
    (i : Fin r.length) (j : Fin b) :
    (state r d b m i j).map Fin.val = (cut d b (image r m [i.val]))[j.val]? := by
  have hv := inside_image hr m (x := [i.val]) (by simp [Inside])
  unfold state
  cases he : (cut d b (image r m [i.val]))[j.val]? with
  | none => rfl
  | some a =>
    have ha := List.mem_of_getElem? he
    have hm := List.mem_of_mem_take ha
    have hlt : a < r.length := hv a (by cases d <;> simpa [orient] using hm)
    simp [hlt]

lemma state_eq {r : Table} (hr : Valid r) {d : Bool} {b m k : ℕ}
    (h : state r d b m = state r d b k) (a : ℕ) (ha : a < r.length) :
    cut d b (image r m [a]) = cut d b (image r k [a]) := by
  apply List.ext_getElem?'
  intro j hj
  have hj' : j < b := by
    simp only [cut, List.length_take] at hj
    omega
  rw [← read_state hr d b m ⟨a, ha⟩ ⟨j, hj'⟩, h, read_state hr]

/-- A finite observation that determines the next observation can always
    be realized before exhausting its state space. -/
lemma finite_orbit {S : Type} [Fintype S] (f : ℕ → S)
    (step : ∀ i j, f i = f j → f (i + 1) = f (j + 1)) (m : ℕ) :
    ∃ k < Fintype.card S, f k = f m := by
  classical
  obtain ⟨i, j, hij, hne⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card S + 1) => f i.val) (by simp)
  have hdiff : i.val ≠ j.val := fun e => hij (Fin.ext e)
  obtain ⟨u, v, huv, hv, he⟩ : ∃ u v : ℕ, u < v ∧ v ≤ Fintype.card S ∧ f u = f v := by
    rcases lt_or_gt_of_ne hdiff with h | h
    · exact ⟨_, _, h, Nat.le_of_lt_succ j.isLt, hne⟩
    · exact ⟨_, _, h, Nat.le_of_lt_succ i.isLt, hne.symm⟩
  have shift (n : ℕ) : f (u + n) = f (v + n) := by
    induction n with
    | zero => exact he
    | succ n ih => exact step _ _ ih
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m < Fintype.card S
    · exact ⟨m, hm, rfl⟩
    obtain ⟨k, hk, heq⟩ := ih (u + (m - v)) (by omega)
    exact ⟨k, hk, heq.trans ((shift (m - v)).trans (by rw [Nat.add_sub_of_le (by omega)]))⟩

def horizon (s b : ℕ) := ((s + 1) ^ b) ^ s

lemma cut_bounded {r : Table} (hr : Valid r) (d : Bool) (b m : ℕ)
    {x : Word} (hx : Inside r.length x) :
    ∃ k < horizon r.length b, cut d b (image r k x) = cut d b (image r m x) := by
  have step (i j : ℕ) (h : state r d b i = state r d b j) :
      state r d b (i + 1) = state r d b (j + 1) := by
    funext a z
    unfold state
    rw [image_succ, image_succ, cut_image_congr (state_eq hr h) (inside_step hr [a.val])]
  obtain ⟨k, hk, he⟩ := finite_orbit (state r d b) step m
  exact ⟨k, by simpa [horizon, Fintype.card_fun] using hk, cut_image_congr (state_eq hr he) hx⟩

def Small (r : Table) (b : ℕ) : Prop :=
  Valid r ∧ ∃ (m k : ℕ) (w : Word), w ≠ [] ∧ w.length ≤ b ∧
    List.IsPrefix w (image r m [0]) ∧ List.IsSuffix w (image r k [1])

def Test (r : Table) (b : ℕ) : Prop :=
  Valid r ∧ ∃ m < horizon r.length b, ∃ k < horizon r.length b, ∃ t < b,
    (image r m [0]).take (t + 1) ≠ [] ∧
    ((image r m [0]).take (t + 1)).reverse =
      (image r k [1]).reverse.take ((image r m [0]).take (t + 1)).length

lemma shorter {x y : Word} {d : Bool} {b t : ℕ}
    (h : cut d b x = cut d b y) (ht : t ≤ b) : cut d t x = cut d t y := by
  simpa only [cut, List.take_take, Nat.min_eq_left ht] using congrArg (List.take t) h

lemma test_iff (r : Table) (b : ℕ) : Test r b ↔ Small r b := by
  constructor
  · rintro ⟨hr, m, _, k, _, t, ht, hn, he⟩
    refine ⟨hr, m, k, _, hn, ?_, List.take_prefix _ _, ?_⟩
    · rw [List.length_take]
      omega
    · rw [← List.reverse_prefix, List.prefix_iff_eq_take, List.length_reverse]
      exact he
  · rintro ⟨hr, m, k, w, hn, hw, hp, hs⟩
    have h0 : Inside r.length [0] := by simp [Inside]; have := hr.1; omega
    have h1 : Inside r.length [1] := by simp [Inside]; have := hr.1; omega
    obtain ⟨i, hi, ei⟩ := cut_bounded hr false b m h0
    obtain ⟨j, hj, ej⟩ := cut_bounded hr true b k h1
    have pos : 0 < w.length := List.length_pos_of_ne_nil hn
    refine ⟨hr, i, hi, j, hj, w.length - 1, by omega, ?_⟩
    have e : (image r i [0]).take w.length = w :=
      (shorter ei hw).trans (List.prefix_iff_eq_take.mp hp).symm
    rw [Nat.sub_add_cancel pos, e]
    rw [← List.reverse_prefix, List.prefix_iff_eq_take, List.length_reverse] at hs
    exact ⟨hn, hs.trans (shorter ej hw).symm⟩

section Effective

open Primrec

lemma pr_valid : PrimrecPred Valid := by
  have h : PrimrecRel (fun w : Word => fun n : ℕ => ∀ i ∈ w, i < n) :=
    PrimrecRel.forall_mem_list nat_lt
  exact PrimrecPred.and (nat_le.comp (const 2) list_length)
    (h.forall_mem_list.comp .id list_length)

lemma pr_substitute : Primrec₂ substitute := by
  unfold substitute
  exact list_flatMap snd (option_getD.comp
    (list_getElem?.comp (fst.comp fst) snd) (const []))

lemma pr_image {α : Type} [Primcodable α] {r : α → Table} {m : α → ℕ} {x : α → Word}
    (hr : Primrec r) (hm : Primrec m) (hx : Primrec x) :
    Primrec fun a => image (r a) (m a) (x a) :=
  nat_iterate (h := fun a => substitute (r a)) hm hx (pr_substitute.comp (hr.comp fst) snd)

lemma pr_horizon : Primrec₂ horizon := by
  have p : Primrec₂ (fun x y : ℕ => x ^ y) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  exact p.comp (p.comp (succ.comp fst) snd) fst

lemma pr_exists {α : Type} [Primcodable α] {n : α → ℕ} {p : α → ℕ → Prop}
    (hn : Primrec n) (hp : PrimrecPred fun x : α × ℕ => p x.1 x.2) :
    PrimrecPred fun a => ∃ i < n a, p a i := by
  have h : PrimrecRel (fun i a => p a i) := hp.comp (snd.pair fst)
  exact (h.exists_mem_list.comp (list_range.comp hn) .id).of_eq (by simp)

lemma pr_test : PrimrecPred (fun x : Table × ℕ => Test x.1 x.2) := by
  unfold Test
  refine PrimrecPred.and (pr_valid.comp fst) ?_
  refine pr_exists (pr_horizon.comp (list_length.comp fst) snd) ?_
  refine pr_exists (pr_horizon.comp (list_length.comp (fst.comp fst)) (snd.comp fst)) ?_
  refine pr_exists (snd.comp (fst.comp fst)) ?_
  let X := ((Table × ℕ) × ℕ) × ℕ
  have hR : Primrec (fun x : X × ℕ => x.1.1.1.1) := fst.comp (fst.comp (fst.comp fst))
  have hw : Primrec (fun x : X × ℕ => (image x.1.1.1.1 x.1.1.2 [0]).take (x.2 + 1)) :=
    list_take.comp (succ.comp snd) (pr_image hR (snd.comp (fst.comp fst)) (const [0]))
  exact PrimrecPred.and (Primrec.eq.comp hw (const [])).not
    (Primrec.eq.comp (list_reverse.comp hw) (list_take.comp (list_length.comp hw)
      (list_reverse.comp (pr_image hR (snd.comp fst) (const [1])))))

lemma pr_small : PrimrecPred (fun x : Table × ℕ => Small x.1 x.2) :=
  pr_test.of_eq fun x => test_iff x.1 x.2

end Effective

lemma small_sound {r : Table} {b : ℕ} (h : Small r b) : HasOverlap r := by
  obtain ⟨hr, m, k, w, hn, _, hp, hs⟩ := h
  exact ⟨hr.1, hr.2, m, k, w, hn, hp, hs⟩

lemma overlap_iff (r : Table) : HasOverlap r ↔ ∃ b, Small r b := by
  constructor
  · rintro ⟨h, hv, m, k, w, hn, hp, hs⟩
    exact ⟨w.length, ⟨h, hv⟩, m, k, w, hn, le_rfl, hp, hs⟩
  · rintro ⟨_, h⟩
    exact small_sound h

lemma enumerable : REPred HasOverlap := by
  classical
  have h : Partrec (fun r : Table => Nat.rfind fun b => Part.some (decide (Small r b))) :=
    Partrec.rfind pr_small.computablePred.decide.partrec
  apply h.dom_re.of_eq
  intro r
  refine (Nat.rfind_dom (p := fun b => Part.some (decide (Small r b)))).trans ?_
  rw [overlap_iff]
  exact exists_congr fun b => by simp

def Sufficient (f : Table → ℕ) := ∀ r, HasOverlap r → Small r (f r)

lemma of_bound (h : ∃ f : Table → ℕ, Computable f ∧ Sufficient f) :
    ComputablePred HasOverlap := by
  classical
  obtain ⟨f, hf, hb⟩ := h
  have hc : ComputablePred (fun r => Small r (f r)) :=
    (pr_small.computablePred.decide.comp (Computable.id.pair hf)).computablePred
  exact hc.of_eq fun r => ⟨small_sound, hb r⟩

/- Mortality. The same horizon for the one-symbol observation works
   simultaneously for every word on the input alphabet. -/

def depth (r : Table) := horizon r.length 1

lemma dies {r : Table} (hr : Valid r) {x : Word} (hx : Inside r.length x)
    {m : ℕ} (he : image r m x = []) : image r (depth r) x = [] := by
  obtain ⟨k, hk, h⟩ := cut_bounded hr false 1 m hx
  have e : image r k x = [] := by
    rw [he] at h
    cases hp : image r k x with
    | nil => rfl
    | cons i l => rw [hp] at h; cases h
  have hk' : k ≤ depth r := hk.le
  rw [← Nat.sub_add_cancel hk', image_add, e, image_nil]

def erase (r : Table) (x : Word) : Word :=
  x.flatMap fun a => if image r (depth r) [a] = [] then [] else [a]

@[simp] lemma erase_append (r : Table) (x y : Word) :
    erase r (x ++ y) = erase r x ++ erase r y := by simp [erase]

lemma erase_single (r : Table) (a : ℕ) :
    erase r [a] = if image r (depth r) [a] = [] then [] else [a] := by simp [erase]

lemma lift_erase (r : Table) (x : Word) :
    image r (depth r) (erase r x) = image r (depth r) x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [← List.singleton_append, erase_append, image_append, image_append, ih, erase_single]
    split
    · rename_i h
      rw [image_nil, h]
    · rfl

lemma erase_nil_iff (r : Table) (x : Word) :
    erase r x = [] ↔ image r (depth r) x = [] := by
  constructor
  · intro h
    rw [← lift_erase, h, image_nil]
  · induction x with
    | nil => intro; rfl
    | cons a x ih =>
      rw [← List.singleton_append, erase_append, image_append, List.append_eq_nil_iff,
        erase_single]
      rintro ⟨h, h'⟩
      rw [if_pos h, ih h', List.nil_append]

lemma inside_erase {r : Table} {x : Word} (hx : Inside r.length x) :
    Inside r.length (erase r x) := by
  intro i hi
  obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp hi
  split at h
  · contradiction
  · obtain rfl := List.mem_singleton.mp h
    exact hx _ ha

/-- Fill unused rows too, so that the output is everywhere nonerasing. -/
def fill (w : Word) := if w = [] then [0] else w

def clean (r : Table) : Table := r.map fun x => fill (erase r x)

def Nonerasing (r : Table) : Prop := ∀ w ∈ r, w ≠ []

lemma clean_nonempty (r : Table) : Nonerasing (clean r) := by
  intro w hw
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hw
  unfold fill
  split
  · simp
  · assumption

lemma clean_valid {r : Table} (hr : Valid r) : Valid (clean r) := by
  have e : (clean r).length = r.length := by simp [clean]
  refine ⟨by rw [e]; exact hr.1, ?_⟩
  intro w hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  rw [e]
  unfold fill
  split
  · have := hr.1
    simp
    omega
  · exact inside_erase (r := r) (hr.2 x hx)

lemma erase_step {r : Table} (hr : Valid r) {x : Word} (hx : Inside r.length x) :
    erase r (substitute r x) = substitute (clean r) (erase r x) := by
  have one (a : ℕ) (ha : a < r.length) :
      erase r (substitute r [a]) = substitute (clean r) (erase r [a]) := by
    have e : substitute r [a] = r[a] := by simp [substitute, ha]
    have eq : erase r (substitute r [a]) = [] ↔ image r (depth r) [a] = [] := by
      rw [erase_nil_iff, ← image_succ]
      constructor
      · exact dies hr (x := [a]) (by simpa [Inside] using ha)
      · intro h
        rw [Nat.add_comm, image_add, h, image_nil]
    rw [erase_single]
    split
    · rename_i h
      exact eq.mpr h
    · rename_i h
      have hn := mt eq.mp h
      rw [e] at hn ⊢
      simp [substitute, clean, List.getElem?_eq_getElem ha, fill, hn]
  induction x with
  | nil => rfl
  | cons a x ih =>
    have app (s : Table) (u v : Word) :
        substitute s (u ++ v) = substitute s u ++ substitute s v := List.flatMap_append
    rw [← List.singleton_append, app, erase_append, erase_append, app,
      one a (hx a (by simp)), ih (fun i hi => hx i (by simp [hi]))]

lemma erase_image {r : Table} (hr : Valid r) (m : ℕ) {x : Word}
    (hx : Inside r.length x) :
    erase r (image r m x) = image (clean r) m (erase r x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [image_succ, image_succ, ih (inside_step hr x), erase_step hr hx]

def factor (r : Table) := r.flatten.length + 1

def scale (r : Table) := factor r ^ depth r

lemma step_length (r : Table) (x : Word) :
    (substitute r x).length ≤ factor r * x.length := by
  induction x with
  | nil => simp [substitute]
  | cons a x ih =>
    have h : (r[a]?.getD []).length ≤ factor r := by
      cases he : r[a]? with
      | none => exact Nat.zero_le _
      | some w =>
        change w.length ≤ r.flatten.length + 1
        obtain ⟨u, v, e⟩ := List.mem_iff_append.mp (List.mem_of_getElem? he)
        rw [e, List.flatten_append, List.flatten_cons]
        simp only [List.length_append]
        omega
    change (r[a]?.getD [] ++ substitute r x).length ≤ _
    rw [List.length_append, List.length_cons, Nat.mul_succ]
    omega

lemma image_length (r : Table) (m : ℕ) (x : Word) :
    (image r m x).length ≤ factor r ^ m * x.length := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Nat.mul_assoc, Nat.add_comm m 1, image_add]
    exact (step_length r _).trans (Nat.mul_le_mul_left _ ih)

/-- A mortal prefix cannot contain the first nonempty block at the
    common killing depth. Earlier exponents have a direct length bound. -/
lemma mortal_prefix {r : Table} (hr : Valid r) {w : Word} (he : erase r w = [])
    {m : ℕ} (hp : List.IsPrefix w (image r m [0])) : w.length ≤ scale r := by
  by_cases hm : m ≤ depth r
  · have h := (image_length r m [0]).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (show 0 < factor r by unfold factor; omega) hm))
    simpa [scale] using hp.length_le.trans h
  have hx : Inside r.length [0] := by simp [Inside]; have := hr.1; omega
  have hi := inside_image hr (m - depth r) hx
  rw [← Nat.add_sub_of_le (show depth r ≤ m by omega), image_add] at hp
  generalize image r (m - depth r) [0] = x at hi hp
  induction x with
  | nil => exact hp.length_le.trans (by simp)
  | cons a x ih =>
    rw [← List.singleton_append, image_append] at hp
    by_cases ha : image r (depth r) [a] = []
    · rw [ha, List.nil_append] at hp
      exact ih (fun i h => hi i (by simp [h])) hp
    have hb : (image r (depth r) [a]).length ≤ scale r := by
      simpa [scale] using image_length r (depth r) [a]
    by_contra! h
    obtain ⟨y, hy⟩ := hp
    have hl : List.IsPrefix (image r (depth r) [a]) w := by
      have eq := congrArg (List.take (image r (depth r) [a]).length) hy
      rw [List.take_append_of_le_length (by omega)] at eq
      simp only [List.take_append, List.take_length, Nat.sub_self, List.take_zero,
        List.append_nil] at eq
      exact List.prefix_iff_eq_take.mpr eq.symm
    obtain ⟨u, hu⟩ := hl
    have hz := (erase_nil_iff r w).mp he
    rw [← hu, image_append, List.append_eq_nil_iff] at hz
    exact ha (dies hr (x := [a]) (by simpa [Inside] using hi a (by simp))
      (m := depth r + depth r) (by rw [image_add]; exact hz.1))

lemma erase_twice (r : Table) (x : Word) : erase r (erase r x) = erase r x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [← List.singleton_append, erase_append, erase_append, ih, erase_single]
    split
    · rfl
    · rename_i h
      rw [erase_single, if_neg h]

lemma erase_le (r : Table) (x : Word) : (erase r x).length ≤ x.length := by
  induction x with
  | nil => exact le_rfl
  | cons a x ih =>
    rw [← List.singleton_append, erase_append, erase_single]
    split <;> simp only [List.length_append, List.length_nil, List.length_singleton] <;> omega

lemma survives {r : Table} {x w : Word} (hn : w ≠ [])
    (hp : List.IsPrefix w (erase r x)) : image r (depth r) w ≠ [] := by
  intro he
  obtain ⟨v, hv⟩ := hp
  have h := erase_twice r x
  rw [← hv, erase_append, (erase_nil_iff r w).mpr he, List.nil_append] at h
  have e := erase_le r v
  rw [h, List.length_append] at e
  have := List.length_pos_of_ne_nil hn
  omega

def LiveBound (f : Table → ℕ) :=
  ∀ r, Nonerasing r → HasOverlap r → Small r (f r)

lemma erase_reduction {f : Table → ℕ} (hf : LiveBound f) :
    Sufficient (fun r => scale r * (f (clean r) + 1)) := by
  intro r hr'
  obtain ⟨h, hv, m, k, w, hn, hp, hs⟩ := hr'
  have hr : Valid r := ⟨h, hv⟩
  by_cases he : erase r w = []
  · refine ⟨hr, m, k, w, hn, ?_, hp, hs⟩
    change w.length ≤ scale r * (f (clean r) + 1)
    rw [Nat.mul_add, Nat.mul_one]
    exact (mortal_prefix hr he hp).trans (Nat.le_add_left _ _)
  have h0 : Inside r.length [0] := by simp [Inside]; omega
  have h1 : Inside r.length [1] := by simp [Inside]; omega
  obtain ⟨u, hu⟩ := hp
  obtain ⟨v, hv'⟩ := hs
  change w ++ u = image r m [0] at hu
  change v ++ w = image r k [1] at hv'
  have p := congrArg (erase r) hu
  have s := congrArg (erase r) hv'
  rw [erase_append, erase_image hr m h0, erase_single] at p
  rw [erase_append, erase_image hr k h1, erase_single] at s
  have e0 : erase r [0] = [0] := by
    rw [erase_single]
    split
    · rename_i ha
      rw [if_pos ha, image_nil, List.append_eq_nil_iff] at p
      exact (he p.1).elim
    · rfl
  have e1 : erase r [1] = [1] := by
    rw [erase_single]
    split
    · rename_i ha
      rw [if_pos ha, image_nil, List.append_eq_nil_iff] at s
      exact (he s.2).elim
    · rfl
  rw [← erase_single, e0] at p
  rw [← erase_single, e1] at s
  have hc := clean_valid hr
  have hh : HasOverlap (clean r) :=
    ⟨hc.1, hc.2, m, k, _, he, ⟨_, p⟩, ⟨_, s⟩⟩
  obtain ⟨_, i, j, z, hz, hb, ⟨a, ha⟩, ⟨b, hb'⟩⟩ := hf _ (clean_nonempty r) hh
  rw [← e0, ← erase_image hr i h0] at ha
  rw [← e1, ← erase_image hr j h1] at hb'
  refine ⟨hr, depth r + i, depth r + j, image r (depth r) z,
    survives (x := image r i [0]) hz ⟨a, ha⟩,
    (image_length r (depth r) z).trans (Nat.mul_le_mul_left _ (Nat.le.step hb)),
    ⟨image r (depth r) a, ?_⟩, ⟨image r (depth r) b, ?_⟩⟩
  · rw [← image_append, ha, lift_erase, image_add]
  · rw [← image_append, hb', lift_erase, image_add]

section Effective

open Primrec

lemma pr_depth : Primrec depth := pr_horizon.comp list_length (const 1)

lemma pr_erase : Primrec₂ erase := by
  have h : Primrec (fun x : (Table × Word) × ℕ => image x.1.1 (depth x.1.1) [x.2]) :=
    pr_image (fst.comp fst) (pr_depth.comp (fst.comp fst)) (list_cons.comp snd (const []))
  exact list_flatMap snd (Primrec.ite (Primrec.eq.comp h (const []))
    (const []) (list_cons.comp snd (const [])))

lemma pr_clean : Primrec clean := by
  have hf : Primrec fill := Primrec.ite (Primrec.eq.comp .id (const [])) (const [0]) .id
  exact list_map .id (hf.comp pr_erase)

lemma pr_scale : Primrec scale := by
  have p : Primrec₂ (fun x y : ℕ => x ^ y) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  exact p.comp (succ.comp (list_length.comp list_flatten)) pr_depth

lemma of_live_bound (h : ∃ f : Table → ℕ, Computable f ∧ LiveBound f) :
    ComputablePred HasOverlap := by
  obtain ⟨f, hf, hb⟩ := h
  apply of_bound
  refine ⟨_, ?_, erase_reduction hb⟩
  exact nat_mul.to_comp.comp pr_scale.to_comp (succ.to_comp.comp (hf.comp pr_clean.to_comp))

end Effective

/- To prove a uniform bound one need not run a dictionary search.
   A factorization may be chosen by ordinary existence elimination, since
   the estimate below is independent of which factorization was chosen. -/

namespace Reduction

abbrev Map := Word → Word

structure Morph (s t L : ℕ) (h : Map) : Prop where
  app : ∀ x y, h (x ++ y) = h x ++ h y
  maps : ∀ x, Inside s x → Inside t (h x)
  lower : ∀ x, Inside s x → x.length ≤ (h x).length
  upper : ∀ x, Inside s x → (h x).length ≤ L * x.length

variable {s t u L K : ℕ} {f g : Map}

lemma Morph.comp (hg : Morph t u K g) (hf : Morph s t L f) :
    Morph s u (K * L) (g ∘ f) where
  app x y := by simp only [Function.comp_apply, hf.app, hg.app]
  maps x hx := hg.maps _ (hf.maps x hx)
  lower x hx := (hf.lower x hx).trans (hg.lower _ (hf.maps x hx))
  upper x hx := by
    rw [Nat.mul_assoc]
    exact (hg.upper _ (hf.maps x hx)).trans (Nat.mul_le_mul_left _ (hf.upper x hx))

lemma Morph.iter (hf : Morph s s L f) (n : ℕ) : Morph s s (L ^ n) (f^[n]) := by
  induction n with
  | zero =>
    exact ⟨fun _ _ => rfl, fun _ h => h, fun _ _ => le_rfl, fun x _ => by simp⟩
  | succ n ih =>
    rw [pow_succ]
    change Morph s s (L ^ n * L) (f^[n] ∘ f)
    exact ih.comp hf

lemma Morph.weaken (hf : Morph s t L f) (h : L ≤ K) : Morph s t K f :=
  ⟨hf.app, hf.maps, hf.lower, fun x hx => (hf.upper x hx).trans (Nat.mul_le_mul_right _ h)⟩

def Seed (s L : ℕ) (x : Word) := Inside s x ∧ x.length ≤ L

lemma Morph.seed (hf : Morph s t L f) {x : Word} (hx : Seed s K x) :
    Seed t (L * K) (f x) :=
  ⟨hf.maps _ hx.1, (hf.upper _ hx.1).trans (Nat.mul_le_mul_left _ hx.2)⟩

def Witness (h : Map) (A B w : Word) : Prop :=
  w ≠ [] ∧ ∃ m k : ℕ, List.IsPrefix w (h^[m] A) ∧ List.IsSuffix w (h^[k] B)

variable {A B w : Word} {h : Map}

lemma Witness.send (hw : Witness h A B w) (hh : Morph s s K h) (ha : Inside s A)
    (hb : Inside s B) (hf : Morph s t L f) (e : ∀ x, Inside s x → f (h x) = g (f x)) :
    Witness g (f A) (f B) (f w) := by
  obtain ⟨hn, m, k, ⟨x, hx⟩, ⟨y, hy⟩⟩ := hw
  have hi := (hh.iter m).maps _ ha
  rw [← hx] at hi
  have hiw : Inside s w := fun i h' => hi i (by simp [h'])
  have aux (n : ℕ) (z : Word) (hz : Inside s z) : f (h^[n] z) = g^[n] (f z) := by
    induction n generalizing z with
    | zero => rfl
    | succ n ih =>
      change f (h^[n] (h z)) = g^[n] (g (f z))
      rw [ih _ (hh.maps _ hz), e _ hz]
  refine ⟨?_, m, k, ⟨f x, ?_⟩, ⟨f y, ?_⟩⟩
  · exact List.ne_nil_of_length_pos ((List.length_pos_of_ne_nil hn).trans_le (hf.lower _ hiw))
  · rw [← hf.app, hx, aux _ _ ha]
  · rw [← hf.app, hy, aux _ _ hb]

def Bounded (h : Map) (A B : Word) (n : ℕ) :=
  ∀ w, Witness h A B w → ∃ z, Witness h A B z ∧ z.length ≤ n

def Split (s L : ℕ) (h : Map) :=
  ∃ t < s, ∃ f g : Map, Morph s t L f ∧ Morph t s L g ∧
    ∀ x, Inside s x → h x = g (f x)

lemma factor_back (hh : Morph s s K h) (hf : Morph s t L f) (hg : Morph t s L g)
    (e : ∀ x, Inside s x → h x = g (f x)) (ha : Inside s A) (hb : Inside s B)
    {b : ℕ} (small : Bounded (f ∘ g) (f A) (f B) b) :
    Bounded h A B (L * b) := by
  intro w hw
  have forward : Witness (f ∘ g) (f A) (f B) (f w) :=
    hw.send hh ha hb hf (fun x hx => congrArg f (e x hx))
  obtain ⟨z, hz, hlen⟩ := small _ forward
  have back : Witness h (g (f A)) (g (f B)) (g z) :=
    hz.send (hf.comp hg) (hf.maps _ ha) (hf.maps _ hb) hg
      (fun x hx => (e _ (hg.maps _ hx)).symm)
  obtain ⟨hn, m, k, hp, hs⟩ := back
  rw [← e _ ha] at hp
  rw [← e _ hb] at hs
  refine ⟨g z, ⟨hn, m + 1, k + 1, hp, hs⟩, ?_⟩
  obtain ⟨_, i, _, ⟨v, hv⟩, _⟩ := hz
  have hi := ((hf.comp hg).iter i).maps _ (hf.maps _ ha)
  rw [← hv] at hi
  exact (hg.upper z (fun a ha' => hi a (by simp [ha']))).trans (Nat.mul_le_mul_left _ hlen)

lemma powers {p b : ℕ} (hp : 0 < p)
    (small : ∀ i < p, ∀ j < p, Bounded (h^[p]) (h^[i] A) (h^[j] B) b) :
    Bounded h A B b := by
  rintro w ⟨hn, m, k, hm, hk⟩
  have eq (z : Word) (n : ℕ) : (h^[p])^[n / p] (h^[n % p] z) = h^[n] z := by
    rw [← Function.iterate_mul, ← Function.iterate_add_apply, Nat.div_add_mod]
  have e : Witness (h^[p]) (h^[m % p] A) (h^[k % p] B) w :=
    ⟨hn, m / p, k / p, by rw [eq]; exact hm, by rw [eq]; exact hk⟩
  obtain ⟨z, ⟨hz, i, j, hi, hj⟩, hlen⟩ :=
    small _ (Nat.mod_lt m hp) _ (Nat.mod_lt k hp) _ e
  refine ⟨z, ⟨hz, p * i + m % p, p * j + k % p, ?_, ?_⟩, hlen⟩
  · rw [Function.iterate_add_apply, Function.iterate_mul]
    exact hi
  · rw [Function.iterate_add_apply, Function.iterate_mul]
    exact hj

/-- The remaining estimate is only needed when a chosen power has no
    dictionary on fewer symbols. It may be chosen before inspecting seeds. -/
def Core (F : ℕ → ℕ) : Prop :=
  ∀ n s, 0 < n → s ≤ n → ∀ h : Map, Morph s s n h →
    ∃ p : ℕ, 0 < p ∧ p ≤ F n ∧ (¬ Split s (n ^ p) (h^[p]) →
      ∀ A B, Seed s (n ^ (p + 1)) A → Seed s (n ^ (p + 1)) B →
        Bounded (h^[p]) A B (F n))

def grow (F : ℕ → ℕ) (n : ℕ) :=
  n ^ (F n + 1) * n ^ (F n + 1) + F n + n * n + n

lemma grow_le (F : ℕ → ℕ) (n : ℕ) : n ≤ grow F n := by unfold grow; omega

lemma iter_next (G : ℕ → ℕ) (n x : ℕ) : G^[n + 1] x = G (G^[n] x) :=
  Function.iterate_succ_apply' G n x

lemma grow_iter (F : ℕ → ℕ) (n k : ℕ) : n ≤ (grow F)^[k] n := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [iter_next]; exact ih.trans (grow_le F _)

lemma core_reduction {F : ℕ → ℕ} (hc : Core F) (fuel : ℕ) {n : ℕ}
    (hs : s ≤ fuel) (hn : 0 < n) (hsn : s ≤ n) (hh : Morph s s n h)
    (ha : Seed s n A) (hb : Seed s n B) :
    Bounded h A B ((grow F)^[2 * fuel] n) := by
  induction fuel generalizing s n h A B with
  | zero =>
    rintro w ⟨hnw, i, _, ⟨x, hx⟩, _⟩
    have hi := (hh.iter i).maps A ha.1
    rw [← hx] at hi
    cases w with
    | nil => contradiction
    | cons a w => have := hi a (by simp); omega
  | succ fuel ih =>
    obtain ⟨p, hp, hpf, hcore⟩ := hc n s hn hsn h hh
    have small {x : Word} (hx : Seed s n x) (i : ℕ) (hi : i < p) :
        Seed s (n ^ (p + 1)) (h^[i] x) := by
      have hi' := (hh.iter i).seed hx
      rw [← pow_succ] at hi'
      exact ⟨hi'.1, hi'.2.trans (Nat.pow_le_pow_right hn (by omega))⟩
    apply powers hp
    intro i hi j hj
    have ai := small ha i hi
    have bj := small hb j hj
    let N := grow F n
    let M := (grow F)^[2 * fuel] N
    have hN : n ≤ N := grow_le F n
    have hM : N ≤ M := grow_iter F N _
    have eq : (grow F)^[2 * (fuel + 1)] n = grow F M := by
      rw [show 2 * (fuel + 1) = (2 * fuel + 1) + 1 by omega]
      exact iter_next (grow F) (2 * fuel + 1) n
    rw [eq]
    by_cases sp : Split s (n ^ p) (h^[p])
    · obtain ⟨t, ht, f, g, hf, hg, he⟩ := sp
      have h1 : n ^ p ≤ n ^ (F n + 1) := Nat.pow_le_pow_right hn (by omega)
      have h2 : n ^ (p+1) ≤ n ^ (F n + 1) := Nat.pow_le_pow_right hn (by omega)
      have h3 : n ^ (F n + 1) * n ^ (F n + 1) ≤ N := by unfold N grow; omega
      have h4 := (Nat.mul_le_mul h1 h2).trans h3
      have h5 : n ^ p ≤ N :=
        (Nat.le_mul_of_pos_right _ (pow_pos hn (p+1))).trans h4
      have hfg := (hf.comp hg).weaken ((Nat.mul_le_mul h1 h1).trans h3)
      have hfa := hf.seed ai
      have hfb := hf.seed bj
      have recBound : Bounded (f ∘ g) (f (h^[i] A)) (f (h^[j] B)) M :=
        ih (s := t) (n := N) (by omega) (by omega) (by omega) hfg
          ⟨hfa.1, hfa.2.trans h4⟩ ⟨hfb.1, hfb.2.trans h4⟩
      intro w hw
      obtain ⟨z, hz, hl⟩ := factor_back (hh.iter p) hf hg he ai.1 bj.1 recBound w hw
      refine ⟨z, hz, hl.trans ((Nat.mul_le_mul_right M (h5.trans hM)).trans ?_)⟩
      unfold grow
      omega
    · intro w hw
      obtain ⟨z, hz, hl⟩ := hcore sp _ _ ai bj w hw
      have : F n ≤ N := by unfold N grow; omega
      exact ⟨z, hz, hl.trans (this.trans (hM.trans (grow_le _ _)))⟩

def size (r : Table) := factor r + r.length

lemma table_morph {r : Table} (hr : Valid r) (hn : Nonerasing r) :
    Morph r.length r.length (size r) (substitute r) := by
  refine ⟨fun _ _ => List.flatMap_append, fun x _ => inside_step hr x, ?_, ?_⟩
  · intro x hx
    induction x with
    | nil => exact Nat.zero_le _
    | cons a x ih =>
      have ha := hx a (by simp)
      have pos := List.length_pos_of_ne_nil (hn _ (List.getElem_mem ha))
      have aux := ih (fun i hi => hx i (by simp [hi]))
      change (a :: x).length ≤ (r[a]?.getD [] ++ substitute r x).length
      rw [List.getElem?_eq_getElem ha, List.length_cons, List.length_append]
      change x.length + 1 ≤ r[a].length + (substitute r x).length
      omega
  · intro x _
    exact (step_length r x).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

lemma grow_comp {F : ℕ → ℕ} (hf : Computable F) : Computable (grow F) := by
  have p : Primrec₂ (fun x y : ℕ => x ^ y) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have h := p.to_comp.comp Computable.id (Computable.succ.comp hf)
  have add := Primrec.nat_add.to_comp
  have mul := Primrec.nat_mul.to_comp
  exact add.comp (add.comp (add.comp (mul.comp h h) hf)
    (mul.comp Computable.id Computable.id)) Computable.id

lemma iter_comp {g : ℕ → ℕ} (hg : Computable g) {m x : Table → ℕ}
    (hm : Computable m) (hx : Computable x) : Computable fun r => g^[m r] (x r) := by
  have aux : Computable₂ (fun (_ : Table) (p : ℕ × ℕ) => g p.2) :=
    hg.comp (Computable.snd.comp Computable.snd)
  apply (Computable.nat_rec hm hx aux).of_eq
  intro r
  induction m r with
  | zero => rfl
  | succ n ih => rw [iter_next]; exact congrArg g ih

lemma of_core (h : ∃ F : ℕ → ℕ, Computable F ∧ Core F) : ComputablePred HasOverlap := by
  obtain ⟨F, hf, hc⟩ := h
  apply of_live_bound
  refine ⟨fun r => (grow F)^[2 * r.length] (size r), ?_, ?_⟩
  · have sz : Primrec size := Primrec.nat_add.comp
      (Primrec.succ.comp (Primrec.list_length.comp Primrec.list_flatten)) Primrec.list_length
    exact iter_comp (grow_comp hf)
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.list_length).to_comp sz.to_comp
  · rintro r hn ⟨hr, hv, m, k, w, hw, hp, hs⟩
    have hsize : r.length ≤ size r := Nat.le_add_left _ _
    have ha : Seed r.length (size r) [0] := by simp [Seed, Inside]; omega
    have hb : Seed r.length (size r) [1] := by simp [Seed, Inside]; omega
    have val : Valid r := ⟨hr, hv⟩
    obtain ⟨z, ⟨hz, i, j, h1, h2⟩, hl⟩ :=
      core_reduction (n := size r) hc r.length le_rfl (by omega) hsize (table_morph val hn) ha hb
        w ⟨hw, m, k, hp, hs⟩
    exact ⟨val, i, j, z, hz, hl, h1, h2⟩

/- A simultaneous idempotent power for all first/last letter tests.
   Filtering by a singleton gives the occurrence relation as a special case.
   This avoids having to decide which symbols will grow before taking a power. -/

lemma stable_index {S : Type} [Fintype S] (f : ℕ → S)
    (step : ∀ i j, f i = f j → f (i + 1) = f (j + 1)) :
    ∃ p, 0 < p ∧ p ≤ Fintype.card S * Fintype.card S ∧ f p = f (p + p) := by
  classical
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card S + 1) => f i.val) (by simp)
  have hd : i.val ≠ j.val := fun h => hij (Fin.ext h)
  obtain ⟨a, b, hab, hb, e⟩ : ∃ a b : ℕ, a < b ∧ b ≤ Fintype.card S ∧ f a = f b := by
    rcases lt_or_gt_of_ne hd with h | h
    · exact ⟨_, _, h, Nat.le_of_lt_succ j.isLt, he⟩
    · exact ⟨_, _, h, Nat.le_of_lt_succ i.isLt, he.symm⟩
  have shift (n : ℕ) : f (a + n) = f (b + n) := by
    induction n with
    | zero => exact e
    | succ n ih => exact step _ _ ih
  let p := (a + 1) * (b - a)
  have hp : a + 1 ≤ p := Nat.le_mul_of_pos_right _ (by omega)
  have cycle (k : ℕ) : f p = f (p + k * (b - a)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      refine ih.trans ?_
      have eq := shift (p + k * (b - a) - a)
      rw [Nat.add_sub_of_le (by omega)] at eq
      rw [Nat.add_mul, Nat.one_mul]
      exact eq.trans (congrArg f (by omega))
  exact ⟨p, by omega, Nat.mul_le_mul (by omega) (by omega), cycle (a+1)⟩

def select (q : Fin s → Bool) (w : Word) : Word :=
  w.flatMap fun a => if ha : a < s then (if q ⟨a, ha⟩ then [a] else []) else []

def view (q : Fin s → Bool) (d : Bool) (w : Word) := cut d 1 (select q w)

lemma view_inside (q : Fin s → Bool) (d : Bool) (w : Word) :
    Inside s (view q d w) := by
  intro i hi
  have hm := List.mem_of_mem_take hi
  have h : i ∈ select q w := by cases d <;> simpa [orient] using hm
  obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp h
  split at ha
  · rename_i hlt
    split at ha
    · obtain rfl := List.mem_singleton.mp ha
      exact hlt
    · contradiction
  · contradiction

def symbol (s : ℕ) (w : Word) : Option (Fin s) :=
  w.head?.bind fun a => if ha : a < s then some ⟨a, ha⟩ else none

lemma view_read (q : Fin s → Bool) (d : Bool) (w : Word) :
    ((symbol s (view q d w)).map Fin.val).toList = view q d w := by
  have hv := view_inside q d w
  have hl : (view q d w).length ≤ 1 := by simp [view, cut]
  generalize view q d w = x at *
  cases x with
  | nil => rfl
  | cons a x =>
    have ha := hv a (by simp)
    have he : x = [] := by simpa using hl
    simp [symbol, ha, he]

abbrev Summary (s : ℕ) := Fin s → Bool → (Fin s → Bool) → Option (Fin s)

def summary (s : ℕ) (h : Map) (m : ℕ) : Summary s :=
  fun a d q => symbol s (view q d (h^[m] [a.val]))

lemma views_eq (hh : Morph s s L h) {i j : ℕ}
    (he : summary s h i = summary s h j) (q : Fin s → Bool) (d : Bool)
    {x : Word} (hx : Inside s x) : view q d (h^[i] x) = view q d (h^[j] x) := by
  induction x with
  | nil =>
    have nil (n : ℕ) : h^[n] [] = [] := by
      have hl := (hh.iter n).upper [] (by simp [Inside])
      simpa using hl
    rw [nil, nil]
  | cons a x ih =>
    have ha := hx a (by simp)
    have one : view q d (h^[i] [a]) = view q d (h^[j] [a]) := by
      have he' : symbol s (view q d (h^[i] [a])) = symbol s (view q d (h^[j] [a])) :=
        congrFun (congrFun (congrFun he ⟨a, ha⟩) d) q
      rw [← view_read q d (h^[i] [a]), he', view_read]
    rw [← List.singleton_append, (hh.iter i).app, (hh.iter j).app]
    unfold view select
    rw [List.flatMap_append, List.flatMap_append]
    exact cut_congr one (ih (fun b hb => hx b (by simp [hb])))

def Stable (s : ℕ) (h : Map) :=
  ∀ (q : Fin s → Bool) (d : Bool) (x : Word), Inside s x →
    view q d (h x) = view q d (h (h x))

def indexBound (s : ℕ) := (((s + 1) ^ (2 ^ s)) ^ 2) ^ s

lemma stable_power (hh : Morph s s L h) :
    ∃ p : ℕ, 0 < p ∧ p ≤ indexBound s * indexBound s ∧ Stable s (h^[p]) := by
  have step (i j : ℕ) (he : summary s h i = summary s h j) :
      summary s h (i + 1) = summary s h (j + 1) := by
    funext a d q
    exact congrArg (symbol s) (views_eq hh he q d (hh.maps [a.val] (by simp [Inside])))
  obtain ⟨p, hp, hb, he⟩ := stable_index (summary s h) step
  refine ⟨p, hp, by simpa [Summary, Fintype.card_fun, indexBound] using hb, ?_⟩
  intro q d x hx
  rw [← Function.iterate_add_apply]
  exact views_eq hh he q d hx

lemma index_mono {n : ℕ} (hs : s ≤ n) : indexBound s ≤ indexBound n := by
  have e : 2 ^ s ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hs
  have a : (s + 1) ^ (2 ^ s) ≤ (n + 1) ^ (2 ^ n) :=
    (Nat.pow_le_pow_left (Nat.succ_le_succ hs) _).trans (Nat.pow_le_pow_right (by omega) e)
  exact (Nat.pow_le_pow_left (Nat.pow_le_pow_left a 2) s).trans
    (Nat.pow_le_pow_right (by positivity) hs)

lemma index_pr : Primrec indexBound := by
  have p : Primrec₂ (fun x y : ℕ => x ^ y) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  exact p.comp (p.comp (p.comp Primrec.succ (p.comp (.const 2) .id)) (.const 2)) .id

def StableBound (F : ℕ → ℕ) : Prop :=
  ∀ n s L, s ≤ n → L ≤ n → ∀ h : Map, Morph s s L h → Stable s h → ¬ Split s L h →
    ∀ A B, Seed s n A → Seed s n B → Bounded h A B (F n)

lemma of_stable (h : ∃ F : ℕ → ℕ, Computable F ∧ StableBound F) : ComputablePred HasOverlap := by
  obtain ⟨F, hf, hb⟩ := h
  let P := fun n => indexBound n * indexBound n
  let V := fun n : ℕ => n ^ (P n + 1) + n
  apply of_core
  refine ⟨fun n => P n + F (V n), ?_, ?_⟩
  · have cp : Primrec P := Primrec.nat_mul.comp index_pr index_pr
    have pow : Primrec₂ (fun x y : ℕ => x ^ y) := Primrec₂.unpaired'.mp Nat.Primrec.pow
    have cv : Primrec V := Primrec.nat_add.comp (pow.comp .id (Primrec.succ.comp cp)) .id
    exact Primrec.nat_add.to_comp.comp cp.to_comp (hf.comp cv.to_comp)
  · intro n s hn hs g hg
    obtain ⟨p, hp, hle, he⟩ := stable_power hg
    have hp' : p ≤ P n := hle.trans (Nat.mul_le_mul (index_mono hs) (index_mono hs))
    refine ⟨p, hp, hp'.trans (Nat.le_add_right _ _), ?_⟩
    intro hns A B ha hb'
    have hL : n ^ (p + 1) ≤ V n :=
      (Nat.pow_le_pow_right hn (Nat.succ_le_succ hp')).trans (Nat.le_add_right _ _)
    have ha' : Seed s (V n) A := ⟨ha.1, ha.2.trans hL⟩
    have hb'' : Seed s (V n) B := ⟨hb'.1, hb'.2.trans hL⟩
    have hs' : s ≤ V n := hs.trans (Nat.le_add_left _ _)
    have hl : n ^ p ≤ V n := (Nat.pow_le_pow_right hn (Nat.le_succ p)).trans hL
    intro w hw
    obtain ⟨z, hz, hlen⟩ := hb _ _ _ hs' hl _ (hg.iter p) he hns _ _ ha' hb'' _ hw
    exact ⟨z, hz, hlen.trans (Nat.le_add_left _ _)⟩


lemma Morph.nil (hh : Morph s t L h) : h [] = [] := by
  have hl := hh.upper [] (by simp [Inside])
  simpa using hl

lemma Morph.letter (hh : Morph s t L h) {a : ℕ} (ha : a < s) :
    Inside t (h [a]) ∧ 0 < (h [a]).length ∧ (h [a]).length ≤ L := by
  have hi : Inside s [a] := by simpa [Inside] using ha
  exact ⟨hh.maps _ hi, hh.lower _ hi, by simpa using hh.upper _ hi⟩

lemma morph_flat {k : ℕ → Word}
    (hk : ∀ a < s, Inside t (k a) ∧ 0 < (k a).length ∧ (k a).length ≤ L) :
    Morph s t L (fun x => x.flatMap k) := by
  have bounds (x : Word) (hx : Inside s x) :
      x.length ≤ (x.flatMap k).length ∧ (x.flatMap k).length ≤ L * x.length := by
    induction x with
    | nil => simp
    | cons a x ih =>
      obtain ⟨_, hp, hl⟩ := hk a (hx a (by simp))
      obtain ⟨h1, h2⟩ := ih (fun i hi => hx i (by simp [hi]))
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
      constructor <;> omega
  refine ⟨fun _ _ => List.flatMap_append, ?_, fun x hx => (bounds x hx).1,
    fun x hx => (bounds x hx).2⟩
  intro x hx i hi
  obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp hi
  exact (hk a (hx a ha)).1 i h

lemma Morph.of_letters (hf : Morph s t L f) (hg : Morph s t K g)
    (e : ∀ a < s, f [a] = g [a]) (x : Word) (hx : Inside s x) : f x = g x := by
  induction x with
  | nil => rw [hf.nil, hg.nil]
  | cons a x ih =>
    rw [← List.singleton_append, hf.app, hg.app, e a (hx a (by simp)),
      ih (fun i hi => hx i (by simp [hi]))]

lemma detects {c : ℕ} (hc : c < s) (w : Word) :
    view (s := s) (fun a => decide (a.val = c)) false w ≠ [] ↔ c ∈ w := by
  let q : Fin s → Bool := fun a => decide (a.val = c)
  have e : view q false w ≠ [] ↔ select q w ≠ [] := by
    change (select q w).take 1 ≠ [] ↔ select q w ≠ []
    cases select q w <;> simp
  refine e.trans ?_
  constructor
  · intro h
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨a, ha, h'⟩ := List.mem_flatMap.mp hi
    by_cases he : a = c
    · exact he ▸ ha
    · split at h'
      · simp [q, he] at h'
      · contradiction
  · intro hw h
    have : c ∈ select q w := List.mem_flatMap.mpr ⟨c, hw, by simp [q, hc]⟩
    simp [h] at this

lemma reaches (hh : Morph s s L h) (hs : Stable s h) {a b c : ℕ}
    (ha : a < s) (hab : b ∈ h [a]) (hbc : c ∈ h [b]) : c ∈ h [a] := by
  have hb := (hh.letter ha).1 b hab
  have hc := (hh.letter hb).1 c hbc
  rw [← detects hc, hs _ _ _ (by simpa [Inside] using ha), detects hc]
  obtain ⟨x, y, e⟩ := List.mem_iff_append.mp hab
  rw [e, hh.app, ← List.singleton_append, hh.app]
  simp [hbc]

/-- A missing self-occurrence gives a dictionary on all letters except c.
    Strict ancestors of c stand for their whole images. Every other
    dictionary letter stands for itself. -/
lemma self_occurs (hh : Morph s s L h) (hs : Stable s h) (ns : ¬ Split s L h)
    (c : ℕ) (hc : c < s) : c ∈ h [c] := by
  by_contra miss
  let t := s - 1
  let enc := fun i : ℕ => if i = t then c else i
  let dec := fun i : ℕ => if i = c then t else i
  have en (i : ℕ) (hi : i < s) (hne : i ≠ c) : enc i < t ∧ dec (enc i) = i := by
    unfold enc dec t
    split_ifs <;> omega
  have de (i : ℕ) (hi : i < t) : dec i < s := by unfold dec; split <;> omega
  let u := fun a => if c ∈ h [a] then [enc a] else (h [a]).map enc
  let v := fun a => if c ∈ h [dec a] then h [dec a] else [dec a]
  have pos : 0 < L := (hh.letter hc).2.1.trans_le (hh.letter hc).2.2
  have hu : Morph s t L (fun w => w.flatMap u) := by
    apply morph_flat
    intro a ha
    obtain ⟨hi, hp, hl⟩ := hh.letter ha
    unfold u
    split
    · rename_i hca
      have ne : a ≠ c := by rintro rfl; contradiction
      exact ⟨by simpa [Inside] using (en a ha ne).1, by simp, pos⟩
    · rename_i hca
      refine ⟨?_, by simpa using hp, by simpa using hl⟩
      intro i him
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp him
      exact (en b (hi _ hb) (by rintro rfl; contradiction)).1
  have hv : Morph t s L (fun w => w.flatMap v) := by
    apply morph_flat
    intro a ha
    unfold v
    split
    · exact hh.letter (de a ha)
    · exact ⟨by simpa [Inside] using de a ha, by simp, pos⟩
  refine ns ⟨t, by omega, _, _, hu, hv, hh.of_letters (hv.comp hu) ?_⟩
  intro a ha
  rw [show [a].flatMap u = u a by simp]
  unfold u
  split
  · rename_i hca
    have ne : a ≠ c := by rintro rfl; contradiction
    simp [v, (en a ha ne).2, hca]
  · rename_i hca
    have aux (x : Word) (hx : ∀ b ∈ x, b ∈ h [a]) : (x.map enc).flatMap v = x := by
      induction x with
      | nil => rfl
      | cons b x ih =>
        have hb := hx b (by simp)
        have ne : b ≠ c := by rintro rfl; contradiction
        have no : c ∉ h [b] := fun e => hca (reaches hh hs ha hb e)
        have e := (en b ((hh.letter ha).1 _ hb) ne).2
        have eq : v (enc b) = [b] := by simp [v, e, no]
        rw [List.map_cons, List.flatMap_cons, eq, ih (fun i hi => hx i (by simp [hi])),
          List.singleton_append]
    exact (aux _ (fun _ hi => hi)).symm

def NormalBound (F : ℕ → ℕ) : Prop :=
  ∀ n s L, s ≤ n → L ≤ n → ∀ h : Map, Morph s s L h → Stable s h → ¬ Split s L h →
    (∀ a < s, a ∈ h [a]) → ∀ A B, Seed s n A → Seed s n B → Bounded h A B (F n)

lemma of_normal (h : ∃ F : ℕ → ℕ, Computable F ∧ NormalBound F) : ComputablePred HasOverlap := by
  obtain ⟨F, hf, hb⟩ := h
  apply of_stable
  refine ⟨F, hf, ?_⟩
  intro n s L hs hl g hg he hn
  exact hb n s L hs hl g hg he hn (self_occurs hg he hn)


/- Cut each image just before every position connected to a start.
   A position is represented by the nonempty remainder of its image. -/
namespace Alignment

open scoped Classical

def Start (s : ℕ) (h : Map) (x : Word) := ∃ a < s, x = h [a]

def Next (s : ℕ) (h : Map) (x y : Word) : Prop :=
  if x = [] then Start s h y else x = y

def Matching (s : ℕ) (h : Map) (R : Word → Word → Prop) :=
  ∀ x y, R x y → ∃ a u v u' v', x = a :: u ∧ y = a :: v ∧
    Next s h u u' ∧ Next s h v v' ∧ R u' v'

def Marked (s : ℕ) (h : Map) (R : Word → Word → Prop) (x : Word) :=
  ∀ P : Word → Prop, (∀ a < s, P (h [a])) →
    (∀ u v, R u v → (P u ↔ P v)) → P x

variable {R : Word → Word → Prop} {x y : Word}

lemma mark_start (hx : Start s h x) : Marked s h R x := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact fun _ seed _ => seed a ha

lemma mark_eq (e : R x y) : Marked s h R x ↔ Marked s h R y :=
  ⟨fun m p i c => (c _ _ e).mp (m p i c), fun m p i c => (c _ _ e).mpr (m p i c)⟩

noncomputable def piece (M : Word → Prop) : Word → Word
  | [] => []
  | a :: u => a :: (if M u then [] else piece M u)

lemma piece_split (M : Word → Prop) (x : Word) :
    ∃ z, piece M x ++ z = x ∧ (z = [] ∨ M z) := by
  induction x with
  | nil => exact ⟨[], rfl, Or.inl rfl⟩
  | cons a x ih =>
    by_cases h : M x
    · exact ⟨x, by simp [piece, h], Or.inr h⟩
    obtain ⟨z, hz, hm⟩ := ih
    exact ⟨z, by simp [piece, h, hz], hm⟩

lemma piece_pos {M : Word → Prop} (hx : x ≠ []) : 0 < (piece M x).length := by
  cases x with
  | nil => contradiction
  | cons a x => simp [piece]

lemma stops {u v : Word} (hn : Next s h u v) :
    (u = [] ∨ Marked s h R u) ↔ Marked s h R v := by
  unfold Next at hn
  split at hn
  · rename_i he
    exact iff_of_true (Or.inl he) (mark_start hn)
  · rename_i he
    rw [hn] at he ⊢
    simp [he]

lemma pieces_agree (hr : Matching s h R) (e : R x y) :
    piece (Marked s h R) x = piece (Marked s h R) y := by
  induction x generalizing y with
  | nil =>
    obtain ⟨_, _, _, _, _, he, _⟩ := hr _ _ e
    contradiction
  | cons a u ih =>
    obtain ⟨b, u', v, l, r, he, rfl, hl, hv, he'⟩ := hr _ _ e
    obtain ⟨he1, he2⟩ := List.cons.inj he
    subst b
    subst u'
    have eiff := (stops (R := R) hl).trans ((mark_eq (s := s) (h := h) he').trans (stops hv).symm)
    rw [piece, piece]
    congr 1
    by_cases h1 : u = [] ∨ Marked s h R u
    · have h2 := eiff.mp h1
      have stop (w : Word) (hw : w = [] ∨ Marked s h R w) :
          (if Marked s h R w then [] else piece (Marked s h R) w) = [] := by
        rcases hw with rfl | hw
        · simp [piece]
        · rw [if_pos hw]
      exact (stop _ h1).trans (stop _ h2).symm
    · have h2 := mt eiff.mpr h1
      obtain ⟨hu, mu⟩ := not_or.mp h1
      obtain ⟨hv', mv⟩ := not_or.mp h2
      rw [if_neg mu, if_neg mv]
      rw [Next, if_neg hu] at hl
      rw [Next, if_neg hv'] at hv
      exact ih (by rw [hl, hv]; exact he')

lemma exists_piece (hr : Matching s h R) (hx : Marked s h R x) :
    ∃ a < s, piece (Marked s h R) x = piece (Marked s h R) (h [a]) := by
  apply hx (fun z => ∃ a < s, piece (Marked s h R) z = piece (Marked s h R) (h [a]))
  · exact fun a ha => ⟨a, ha, rfl⟩
  · intro u v e
    rw [pieces_agree hr e]

lemma cover (hr : Matching s h R) {D : ℕ → Word}
    (hd : ∀ a < s, ∃ i < t, D i = piece (Marked s h R) (h [a]))
    (hx : Marked s h R x) :
    ∃ u : Word, Inside t u ∧ u.flatMap D = x := by
  suffices aux : ∀ n : ℕ, ∀ y : Word, y.length = n → Marked s h R y →
      ∃ u : Word, Inside t u ∧ u.flatMap D = y from aux x.length x rfl hx
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hlen hx
    by_cases hn : x = []
    · exact ⟨[], by simp [Inside], by simp [hn]⟩
    obtain ⟨a, ha, he⟩ := exists_piece hr hx
    obtain ⟨i, hi, hd'⟩ := hd a ha
    obtain ⟨z, hz, hstop⟩ := piece_split (Marked s h R) x
    have aux : ∃ u : Word, Inside t u ∧ u.flatMap D = z := by
      rcases hstop with rfl | hm
      · exact ⟨[], by simp [Inside], rfl⟩
      have hl := congrArg List.length hz
      rw [List.length_append] at hl
      have hp := piece_pos (M := Marked s h R) hn
      exact ih z.length (by omega) z rfl hm
    obtain ⟨u, hu, eu⟩ := aux
    refine ⟨i :: u, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hi
      · exact hu b hb
    · rw [List.flatMap_cons, hd', ← he, eu, hz]

lemma split_of_cover (hh : Morph s s L h) {D : ℕ → Word}
    (ht : t < s) (hd : Morph t s L (fun u => u.flatMap D))
    (hc : ∀ a < s, ∃ u : Word, Inside t u ∧ u.flatMap D = h [a]) :
    Split s L h := by
  have all (a : ℕ) : ∃ u : Word, a < s → Inside t u ∧ u.flatMap D = h [a] := by
    by_cases ha : a < s
    · obtain ⟨u, hu⟩ := hc a ha
      exact ⟨u, fun _ => hu⟩
    · exact ⟨[], fun ha' => (ha ha').elim⟩
  choose f hf using all
  have hm : Morph s t L (fun x => x.flatMap f) := by
    apply morph_flat
    intro a ha
    obtain ⟨hi, e⟩ := hf a ha
    refine ⟨hi, ?_, (hd.lower _ hi).trans ?_⟩
    · apply List.length_pos_of_ne_nil
      intro he
      rw [he] at e
      exact List.ne_nil_of_length_pos (hh.letter ha).2.1 e.symm
    · rw [e]
      exact (hh.letter ha).2.2
  refine ⟨t, ht, _, _, hm, hd, hh.of_letters (hd.comp hm) ?_⟩
  intro a ha
  rw [show [a].flatMap f = f a by simp]
  exact (hf a ha).2.symm

lemma start_unique (hh : Morph s s L h) (ns : ¬ Split s L h) (hr : Matching s h R)
    {a b : ℕ} (ha : a < s) (hb : b < s)
    (e : piece (Marked s h R) (h [a]) = piece (Marked s h R) (h [b])) : a = b := by
  by_contra ne
  let t := s - 1
  let dec := fun i : ℕ => if i = a then t else i
  let D := fun i => piece (Marked s h R) (h [dec i])
  have hd : Morph t s L (fun u => u.flatMap D) := by
    apply morph_flat
    intro i hi
    have di : dec i < s := by unfold dec; split <;> omega
    obtain ⟨inw, pos, le⟩ := hh.letter di
    obtain ⟨z, hz, _⟩ := piece_split (Marked s h R) (h [dec i])
    refine ⟨?_, piece_pos (List.ne_nil_of_length_pos pos), ?_⟩
    · intro j hj
      apply inw j
      rw [← hz]
      exact List.mem_append.mpr (Or.inl hj)
    · have hp : List.IsPrefix (D i) (h [dec i]) := ⟨z, hz⟩
      exact hp.length_le.trans le
  have other (c : ℕ) (hc : c < s) (he : c ≠ a) : ∃ i < t, dec i = c := by
    by_cases hct : c = t
    · exact ⟨a, by omega, by simp [dec, hct]⟩
    · exact ⟨c, by omega, by simp [dec, he]⟩
  have rep (c : ℕ) (hc : c < s) : ∃ i < t, D i = piece (Marked s h R) (h [c]) := by
    by_cases he : c = a
    · obtain ⟨i, hi, eq⟩ := other b hb (Ne.symm ne)
      exact ⟨i, hi, by unfold D; rw [eq, he, e]⟩
    obtain ⟨i, hi, eq⟩ := other c hc he
    exact ⟨i, hi, by unfold D; rw [eq]⟩
  exact ns (split_of_cover hh (by omega : t < s) hd
    (fun c hc => cover hr rep (mark_start ⟨c, hc, rfl⟩)))

lemma matching_starts (hh : Morph s s L h) (ns : ¬ Split s L h) (hr : Matching s h R)
    {a b : ℕ} (ha : a < s) (hb : b < s) (e : R (h [a]) (h [b])) : a = b :=
  start_unique hh ns hr ha hb (pieces_agree hr e)


def Edge (s : ℕ) (h : Map) (z z' : Word × Word) : Prop :=
  ∃ a u v, z.1 = a :: u ∧ z.2 = a :: v ∧ Next s h u z'.1 ∧ Next s h v z'.2

/-- A repeated pair of positions closes a path into a matching relation.
    Only the words left to read matter, so coincident remainders may be
    merged, regardless of the original letter and offset. -/
lemma repeat_matching (f : ℕ → Word × Word) {i j : ℕ} (lt : i < j) (he : f i = f j)
    (path : ∀ k < j, Edge s h (f k) (f (k + 1))) :
    ∃ R, Matching s h R ∧ R (f 0).1 (f 0).2 := by
  let Q := fun x y => ∃ k < j, f k = (x, y)
  refine ⟨Q, ?_, 0, by omega, rfl⟩
  rintro x y ⟨k, hk, e⟩
  obtain ⟨a, u, v, hx, hy, hl, hr⟩ := path k hk
  rw [e] at hx hy
  refine ⟨a, u, v, _, _, hx, hy, hl, hr, ?_⟩
  by_cases hlast : k + 1 = j
  · exact ⟨i, lt, by rw [hlast]; exact he⟩
  · exact ⟨k + 1, by omega, rfl⟩

lemma long_matching {V : Type} [Fintype V] (f : ℕ → Word × Word) (decode : V → Word × Word)
    (encoded : ∀ k ≤ Fintype.card V, ∃ z, decode z = f k)
    (path : ∀ k < Fintype.card V, Edge s h (f k) (f (k + 1))) :
    ∃ R, Matching s h R ∧ R (f 0).1 (f 0).2 := by
  let code := fun i : Fin (Fintype.card V + 1) =>
    Classical.choose (encoded i.val (Nat.le_of_lt_succ i.isLt))
  have spec (i : Fin (Fintype.card V + 1)) : decode (code i) = f i.val :=
    Classical.choose_spec (encoded i.val (Nat.le_of_lt_succ i.isLt))
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt code (by simp)
  have e : f i.val = f j.val := by rw [← spec i, he, spec]
  have hd : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hd with l | l
  · exact repeat_matching f l e (fun k hk => path k (by omega))
  · exact repeat_matching f l e.symm (fun k hk => path k (by omega))

/-- The part of the current image which is still to be read at offset i. -/
def rest (h : Map) : Word → ℕ → Word
  | [], _ => []
  | a :: x, i => if i < (h [a]).length then (h [a]).drop i
      else rest h x (i - (h [a]).length)

def Boundary (h : Map) (x : Word) (i : ℕ) :=
  ∃ u v : Word, u ++ v = x ∧ (h u).length = i

abbrev Index (s L : ℕ) := Fin s × Fin L

def readAt (h : Map) (p : Index s L) := (h [p.1.val]).drop p.2.val

lemma cons_image (hh : Morph s s L h) (a : ℕ) (x : Word) :
    h (a :: x) = h [a] ++ h x := hh.app [a] x

lemma initial (hh : Morph s s L h) {a : ℕ} (ha : a < s) (x : Word) :
    rest h (a :: x) 0 = h [a] := by
  rw [rest, if_pos (hh.letter ha).2.1, List.drop_zero]

lemma read_rest (hh : Morph s s L h) (hx : Inside s x)
    {i : ℕ} (hi : i < (h x).length) :
    (∃ p : Index s L, readAt h p = rest h x i) ∧
      (rest h x i).head? = (h x)[i]? := by
  induction x generalizing i with
  | nil => simp [hh.nil] at hi
  | cons a x ih =>
    have ha := hx a (by simp)
    rw [cons_image hh, List.length_append] at hi
    rw [cons_image hh a x, rest]
    split
    · rename_i hlt
      refine ⟨⟨(⟨a, ha⟩, ⟨i, hlt.trans_le (hh.letter ha).2.2⟩), rfl⟩, ?_⟩
      rw [List.getElem?_append_left hlt, List.head?_eq_getElem?, List.getElem?_drop, Nat.add_zero]
    · rename_i hge
      rw [List.getElem?_append_right (le_of_not_gt hge)]
      exact ih (fun b hb => hx b (by simp [hb])) (by omega)

lemma advance (hh : Morph s s L h) (hx : Inside s x)
    {i : ℕ} (hi : i + 1 < (h x).length) :
    Next s h (rest h x i).tail (rest h x (i + 1)) ∧
    ((rest h x i).tail = [] → Boundary h x (i + 1)) := by
  induction x generalizing i with
  | nil => simp [hh.nil] at hi
  | cons a x ih =>
    have htail : Inside s x := fun b hb => hx b (by simp [hb])
    rw [cons_image hh, List.length_append] at hi
    simp only [rest]
    by_cases hlt : i < (h [a]).length
    · have tail (w : Word) : w.tail = w.drop 1 := by cases w <;> rfl
      rw [if_pos hlt, tail, List.drop_drop]
      by_cases he : i + 1 < (h [a]).length
      · have hn : (h [a]).drop (i+1) ≠ [] := by
          apply List.ne_nil_of_length_pos
          rw [List.length_drop]
          omega
        rw [if_pos he, Next, if_neg hn]
        exact ⟨rfl, fun h' => (hn h').elim⟩
      have eq : (h [a]).length = i + 1 := by omega
      rw [if_neg he, eq, Nat.sub_self, List.drop_of_length_le (le_of_eq eq), Next, if_pos rfl]
      refine ⟨?_, fun _ => ⟨[a], x, rfl, eq⟩⟩
      cases x with
      | nil => simp [hh.nil] at hi; omega
      | cons b y =>
        have hb := htail b (by simp)
        exact ⟨b, hb, initial hh hb y⟩
    · rw [if_neg hlt, if_neg (by omega : ¬ i + 1 < (h [a]).length),
        show i + 1 - (h [a]).length = i - (h [a]).length + 1 by omega]
      obtain ⟨hn, hb⟩ := ih htail (i := i - (h [a]).length) (by omega)
      refine ⟨hn, fun h' => ?_⟩
      obtain ⟨u, v, e, l⟩ := hb h'
      exact ⟨a :: u, v, by simp [e], by rw [cons_image hh, List.length_append, l]; omega⟩

def MatchAt (h : Map) (x : Word) (i : ℕ) (w : Word) :=
  ∃ u v, u ++ w ++ v = h x ∧ u.length = i

lemma MatchAt.bound {i : ℕ} (e : MatchAt h x i w) : i + w.length ≤ (h x).length := by
  obtain ⟨u, v, he, rfl⟩ := e
  rw [← he, List.length_append, List.length_append]
  omega

lemma MatchAt.read {i j : ℕ} (e : MatchAt h x i w) (hj : j < w.length) :
    (h x)[i+j]? = some w[j] := by
  obtain ⟨u, v, he, rfl⟩ := e
  rw [← he, List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj]

def trace (h : Map) (x y : Word) (i j k : ℕ) :=
  (rest h x (i+k), rest h y (j+k))

def count (s L : ℕ) := (s * L) * (s * L)

variable {i j k : ℕ}

lemma trace_edge (hh : Morph s s L h) (hx : Inside s x) (hy : Inside s y)
    (ex : MatchAt h x i w) (ey : MatchAt h y j w) (hk : k + 1 < w.length) :
    Edge s h (trace h x y i j k) (trace h x y i j (k + 1)) := by
  have h1 := ex.bound
  have h2 := ey.bound
  have ex' := (read_rest hh hx (i := i+k) (by omega)).2.trans (ex.read (by omega : k < w.length))
  have ey' := (read_rest hh hy (i := j+k) (by omega)).2.trans (ey.read (by omega : k < w.length))
  have a := (advance hh hx (i := i+k) (by omega)).1
  have b := (advance hh hy (i := j+k) (by omega)).1
  have head (z : Word) (c : ℕ) (he : z.head? = some c) : z = c :: z.tail := by
    cases z with
    | nil => cases he
    | cons a z =>
      have eq : a = c := Option.some.inj he
      exact congrArg (fun b => b :: z) eq
  unfold trace
  exact ⟨w[k]'(by omega), _, _, head _ _ ex', head _ _ ey', a, b⟩

def Good (s : ℕ) (h : Map) (z : Word × Word) :=
  ∃ R, Matching s h R ∧ R z.1 z.2

lemma trace_good (hh : Morph s s L h) (hx : Inside s x) (hy : Inside s y)
    (ex : MatchAt h x i w) (ey : MatchAt h y j w) (hk : k + count s L < w.length) :
    Good s h (trace h x y i j k) := by
  let V := Index s L × Index s L
  let f := fun m => trace h x y i j (k + m)
  have card : Fintype.card V = count s L := by simp [V, Index, count]
  apply long_matching f (fun z : V => (readAt h z.1, readAt h z.2))
  · intro m hm
    have h1 := ex.bound
    have h2 := ey.bound
    obtain ⟨p, hp⟩ := (read_rest hh hx (i := i+(k+m)) (by omega)).1
    obtain ⟨q, hq⟩ := (read_rest hh hy (i := j+(k+m)) (by omega)).1
    exact ⟨(p,q), Prod.ext hp hq⟩
  · intro m hm
    exact trace_edge hh hx hy ex ey (k := k+m) (by omega)

lemma prefix_bound (hh : Morph s s L h) (ns : ¬ Split s L h)
    {a b : ℕ} (ha : a < s) (hb : b < s) (hne : a ≠ b)
    (hx : Inside s x) (hy : Inside s y)
    (hp : List.IsPrefix w (h (a :: x))) (hq : List.IsPrefix w (h (b :: y))) :
    w.length ≤ count s L := by
  by_contra! hlong
  obtain ⟨u, hu⟩ := hp
  obtain ⟨v, hv⟩ := hq
  have ix : Inside s (a :: x) := by simp [Inside] at hx ⊢; exact ⟨ha, hx⟩
  have iy : Inside s (b :: y) := by simp [Inside] at hy ⊢; exact ⟨hb, hy⟩
  have hg := trace_good hh ix iy (w := w) (i := 0) (j := 0) (k := 0)
    ⟨[], u, hu, rfl⟩ ⟨[], v, hv, rfl⟩ (by omega)
  obtain ⟨R, hr, he⟩ := hg
  simp only [trace, Nat.add_zero, initial hh ha, initial hh hb] at he
  exact hne (matching_starts hh ns hr ha hb he)

lemma good_matching (s : ℕ) (h : Map) :
    Matching s h (fun x y => Good s h (x,y)) := by
  rintro x y ⟨R, hr, e⟩
  obtain ⟨a, u, v, l, r, h1, h2, h3, h4, h5⟩ := hr x y e
  exact ⟨a, u, v, l, r, h1, h2, h3, h4, R, hr, h5⟩

lemma same_piece (hg : Good s h (x,y)) :
    piece (Marked s h (fun u v => Good s h (u,v))) x =
    piece (Marked s h (fun u v => Good s h (u,v))) y :=
  pieces_agree (good_matching s h) hg

lemma next_unique (hh : Morph s s L h) (ns : ¬ Split s L h)
    {u x' : Word} (hx : Next s h u x) (hx' : Next s h u x')
    (e : piece (Marked s h (fun a b => Good s h (a,b))) x =
      piece (Marked s h (fun a b => Good s h (a,b))) x') : x = x' := by
  by_cases hu : u = []
  · rw [Next, if_pos hu] at hx hx'
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hx'
    rw [start_unique hh ns (good_matching s h) ha hb e]
  rw [Next, if_neg hu] at hx hx'
  exact hx.symm.trans hx'

lemma deterministic (hh : Morph s s L h) (ns : ¬ Split s L h)
    {z p q : Word × Word} (hp : Edge s h z p) (hq : Edge s h z q)
    (gp : Good s h p) (gq : Good s h q)
    (hn : ¬ (z.1.tail = [] ∧ z.2.tail = [])) : p = q := by
  obtain ⟨a, u, v, hu, hv, h1, h2⟩ := hp
  obtain ⟨b, l, r, hl, hr, h3, h4⟩ := hq
  have eu := (List.cons.inj (hu.symm.trans hl)).2
  have ev := (List.cons.inj (hv.symm.trans hr)).2
  subst l
  subst r
  rw [hu, hv, List.tail_cons, List.tail_cons] at hn
  have ep := same_piece (x := p.1) (y := p.2) gp
  have eq := same_piece (x := q.1) (y := q.2) gq
  by_cases h : u = []
  · have he : p.2 = q.2 := by
      have hne : v ≠ [] := fun h' => hn ⟨h, h'⟩
      rw [Next, if_neg hne] at h2 h4
      exact h2.symm.trans h4
    rw [he] at ep
    exact Prod.ext (next_unique hh ns h1 h3 (ep.trans eq.symm)) he
  · rw [Next, if_neg h] at h1 h3
    have he := h1.symm.trans h3
    rw [he] at ep
    exact Prod.ext he (next_unique hh ns h2 h4 (ep.symm.trans eq))

def Uncut (h : Map) (x y : Word) (i j n : ℕ) :=
  ∀ k, 0 < k → k < n → ¬ (Boundary h x (i+k) ∧ Boundary h y (j+k))

lemma trace_step (hh : Morph s s L h) (ns : ¬ Split s L h)
    (hx : Inside s x) (hy : Inside s y) (ex : MatchAt h x i w) (ey : MatchAt h y j w)
    (hn : Uncut h x y i j w.length) {l : ℕ}
    (hk : k + 1 + count s L < w.length) (hl : l + 1 + count s L < w.length)
    (he : trace h x y i j k = trace h x y i j l) :
    trace h x y i j (k+1) = trace h x y i j (l+1) := by
  have hq := trace_edge hh hx hy ex ey (k := l) (by omega)
  rw [← he] at hq
  refine deterministic hh ns (trace_edge hh hx hy ex ey (by omega)) hq
    (trace_good hh hx hy ex ey hk) (trace_good hh hx hy ex ey hl) ?_
  intro hboth
  have h1 := ex.bound
  have h2 := ey.bound
  exact hn (k+1) (by omega) (by omega)
    ⟨(advance hh hx (i := i+k) (by omega)).2 hboth.1,
     (advance hh hy (i := j+k) (by omega)).2 hboth.2⟩

/-- A period after at most N initial symbols, up to the final N symbols. -/
def PeriodicMiddle (N : ℕ) (w : Word) :=
  ∃ a p : ℕ, a + p ≤ N ∧ 0 < p ∧
    ∀ b, a ≤ b → b + p + N < w.length → w[b]? = w[b + p]?

lemma uncut_period (hh : Morph s s L h) (ns : ¬ Split s L h)
    (hx : Inside s x) (hy : Inside s y) (ex : MatchAt h x i w) (ey : MatchAt h y j w)
    (hn : Uncut h x y i j w.length) (hw : 2 * count s L < w.length) :
    PeriodicMiddle (count s L) w := by
  let V := Index s L × Index s L
  let f := trace h x y i j
  let decode := fun z : V => (readAt h z.1, readAt h z.2)
  have card : Fintype.card V = count s L := by simp [V, Index, count]
  have h1 := ex.bound
  have h2 := ey.bound
  have enc (m : Fin (count s L + 1)) : ∃ z : V, decode z = f m.val := by
    obtain ⟨p, hp⟩ := (read_rest hh hx (i := i+m.val) (by omega)).1
    obtain ⟨q, hq⟩ := (read_rest hh hy (i := j+m.val) (by omega)).1
    exact ⟨(p,q), Prod.ext hp hq⟩
  choose code spec using enc
  obtain ⟨u, v, ne, same⟩ := Fintype.exists_ne_map_eq_of_card_lt code (by simp [card])
  have e : f u.val = f v.val := by rw [← spec u, same, spec]
  have hd : u.val ≠ v.val := fun h => ne (Fin.ext h)
  obtain ⟨a, c, hac, hc, he⟩ : ∃ a c : ℕ, a < c ∧ c ≤ count s L ∧ f a = f c := by
    rcases lt_or_gt_of_ne hd with h | h
    · exact ⟨_, _, h, Nat.le_of_lt_succ v.isLt, e⟩
    · exact ⟨_, _, h, Nat.le_of_lt_succ u.isLt, e.symm⟩
  have shift (m : ℕ) (hm : c + m + count s L < w.length) : f (a+m) = f (c+m) := by
    induction m with
    | zero => exact he
    | succ m ih =>
      exact trace_step hh ns hx hy ex ey hn (k := a+m) (l := c+m)
        (by omega) (by omega) (ih (by omega))
  have printAt (m : ℕ) (hm : m < w.length) : (f m).1.head? = w[m]? := by
    rw [List.getElem?_eq_getElem hm]
    exact (read_rest hh hx (i := i+m) (by omega)).2.trans (ex.read hm)
  refine ⟨a, c-a, by omega, by omega, ?_⟩
  intro b hb hlen
  have e' := shift (b-a) (by omega)
  rw [Nat.add_sub_of_le hb, show c + (b-a) = b + (c-a) by omega] at e'
  rw [← printAt b (by omega), ← printAt (b + (c-a)) (by omega), e']

def mirror (h : Map) (x : Word) := (h x.reverse).reverse

lemma mirror_mirror (h : Map) : mirror (mirror h) = h := by
  funext x
  simp [mirror]

lemma inside_rev (hx : Inside s x) : Inside s x.reverse := by
  intro a ha
  exact hx a (by simpa using ha)

lemma mirror_morph (hh : Morph s t L h) : Morph s t L (mirror h) where
  app x y := by simp [mirror, hh.app]
  maps x hx := inside_rev (hh.maps _ (inside_rev hx))
  lower x hx := by simpa [mirror] using hh.lower _ (inside_rev hx)
  upper x hx := by simpa [mirror] using hh.upper _ (inside_rev hx)

lemma mirror_nosplit (ns : ¬ Split s L h) : ¬ Split s L (mirror h) := by
  rintro ⟨t, ht, f, g, hf, hg, e⟩
  refine ns ⟨t, ht, mirror f, mirror g, mirror_morph hf, mirror_morph hg, ?_⟩
  intro z hz
  simpa [mirror] using congrArg List.reverse (e _ (inside_rev hz))

lemma mirror_pow (h : Map) (m : ℕ) (x : Word) :
    (mirror h)^[m] x.reverse = (h^[m] x).reverse := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    change (mirror h)^[m] (mirror h x.reverse) = (h^[m] (h x)).reverse
    rw [show mirror h x.reverse = (h x).reverse by simp [mirror], ih]

lemma suffix_bound (hh : Morph s s L h) (ns : ¬ Split s L h)
    {a b : ℕ} (ha : a < s) (hb : b < s) (hne : a ≠ b)
    (hx : Inside s x) (hy : Inside s y)
    (hp : List.IsSuffix w (h (x ++ [a]))) (hq : List.IsSuffix w (h (y ++ [b]))) :
    w.length ≤ count s L := by
  rw [← List.reverse_prefix] at hp hq
  have len : w.reverse.length = w.length := List.length_reverse
  rw [← len]
  apply prefix_bound (mirror_morph hh) (mirror_nosplit ns) ha hb hne
    (inside_rev hx) (inside_rev hy)
  · simpa [mirror] using hp
  · simpa [mirror] using hq


/-- Comparing two final blocks by their lengths is independent of
    the starting points of the words. -/
lemma suffix_le {u v : Word} (e : x ++ u = y ++ v) (hle : u.length ≤ v.length) :
    List.IsSuffix u v := by
  have eq := congrArg List.reverse e
  rw [List.reverse_append, List.reverse_append] at eq
  rw [← List.reverse_prefix, List.prefix_iff_eq_take]
  have a := congrArg (List.take u.reverse.length) eq
  rw [List.take_append_of_le_length (le_refl _), List.take_length,
    List.take_append_of_le_length (by simpa using hle)] at a
  exact a

def Reduced (u v : Word) :=
  (u = [] ↔ v = []) ∧ (u ≠ [] → u.getLast? ≠ v.getLast?)

lemma strip_common {u v r a b z : Word} (red : Reduced u v)
    (e : a ++ z = u ++ w) (e' : b ++ z = (r ++ v) ++ w) :
    ∃ t, w = t ++ z ∧ a = u ++ t ∧ b = (r ++ v) ++ t := by
  by_cases le : z.length ≤ w.length
  · obtain ⟨t, ht⟩ := suffix_le e le
    rw [← ht, ← List.append_assoc] at e e'
    exact ⟨t, ht.symm, List.append_cancel_right e, List.append_cancel_right e'⟩
  obtain ⟨t, ht⟩ := suffix_le e.symm (by omega)
  have hn : t ≠ [] := by
    intro h
    rw [h, List.nil_append] at ht
    exact le (by rw [ht])
  rw [← ht, ← List.append_assoc] at e e'
  have eu := List.append_cancel_right e
  have ev := List.append_cancel_right e'
  have hu : u ≠ [] := by rw [← eu]; simp [hn]
  have hv : v ≠ [] := mt red.1.mpr hu
  apply (red.2 hu).elim
  rw [← List.getLast?_append_of_ne_nil r hv, ← ev, ← eu,
    List.getLast?_append_of_ne_nil _ hn, List.getLast?_append_of_ne_nil _ hn]

def Shortest (h : Map) (w y η : Word) :=
  (w = [] ∧ y = [] ∧ η = []) ∨
  (w ≠ [] ∧ ∃ b z, y = b :: z ∧ η.length < (h [b]).length)

lemma clip (hh : Morph s s L h) (hw : List.IsSuffix w (h y)) :
    ∃ r b η, y = r ++ b ∧ h b = η ++ w ∧ Shortest h w b η := by
  by_cases hn : w = []
  · exact ⟨y, [], [], by simp, by simp [hh.nil, hn], Or.inl ⟨hn, rfl, rfl⟩⟩
  induction y with
  | nil =>
    rw [hh.nil] at hw
    exact (hn (by simpa using hw)).elim
  | cons a y ih =>
    obtain ⟨u, hu⟩ := hw
    rw [cons_image hh] at hu
    by_cases hl : w.length ≤ (h y).length
    · obtain ⟨r,b,η,hr,he,hs⟩ := ih (suffix_le hu hl)
      exact ⟨a :: r,b,η,by simp [hr],he,hs⟩
    have he := congrArg List.length hu
    simp only [List.length_append] at he
    exact ⟨[],a :: y,u,rfl,by rw [cons_image hh, hu],Or.inr ⟨hn,a,y,rfl,by omega⟩⟩

def Step (s L : ℕ) (h : Map) (u v a b α : Word) :=
  α.length ≤ count s L ∧ h a = u ++ α ∧ Reduced a b ∧
  ∃ η, h b = η ++ (v ++ α) ∧ Shortest h (v ++ α) b η

def Peel (s L : ℕ) (h : Map) (u v x y w : Word) :=
  ∃ a b α r m, x = a ++ m ∧ y = r ++ b ++ m ∧ w = α ++ h m ∧ Step s L h u v a b α

lemma empty_image_iff (hh : Morph s t L h) (hx : Inside s x) : h x = [] ↔ x = [] := by
  constructor
  · intro he
    have hl := hh.lower _ hx
    simpa [he] using hl
  · rintro rfl
    exact hh.nil

lemma finish_peel (hh : Morph s s L h) (hx : Inside s x)
    {u v r : Word} (red : Reduced u v) (e : h x = u ++ w) (e' : h y = (r ++ v) ++ w)
    (hl : w.length ≤ count s L) (hne : x ≠ [] → x.getLast? ≠ y.getLast?) :
    Peel s L h u v x y w := by
  obtain ⟨r',b,η,hy,hb,hs⟩ := clip hh (y := y) (w := v ++ w)
    ⟨r, by rw [e', List.append_assoc]⟩
  have hb' : v ++ w = [] ↔ b = [] := by
    rcases hs with ⟨hz,hz',_⟩ | ⟨hz,c,z,hz',_⟩
    · simp [hz,hz']
    · simp [hz,hz']
  have iff' : x = [] ↔ b = [] := by
    rw [← empty_image_iff hh hx, e, ← hb', List.append_eq_nil_iff, List.append_eq_nil_iff,
      red.1]
  refine ⟨x,b,w,r',[],by simp,by simp [hy],by simp [hh.nil],hl,e,⟨iff',?_⟩,η,hb,hs⟩
  intro hn
  have hnb := mt iff'.mpr hn
  rw [← List.getLast?_append_of_ne_nil r' hnb, ← hy]
  exact hne hn

lemma peel (hh : Morph s s L h) (ns : ¬ Split s L h)
    (hx : Inside s x) (hy : Inside s y) {u v r : Word} (red : Reduced u v)
    (e : h x = u ++ w) (e' : h y = (r ++ v) ++ w) :
    Peel s L h u v x y w := by
  induction x using List.reverseRecOn generalizing y w with
  | nil =>
    have hw : w = [] := (List.append_eq_nil_iff.mp (e.symm.trans hh.nil)).2
    exact finish_peel hh hx red e e' (by simp [hw]) (by simp)
  | append_singleton x a ih =>
    obtain ⟨hix, ha⟩ : Inside s x ∧ a < s := by
      exact ⟨fun b hb => hx b (by simp [hb]), hx a (by simp)⟩
    obtain ⟨y', b, ey⟩ : ∃ y' b, y = y' ++ [b] := by
      have decomp (z : Word) : z = [] ∨ ∃ t b, z = t ++ [b] := by
        induction z using List.reverseRecOn with
        | nil => exact Or.inl rfl
        | append_singleton t b _ => exact Or.inr ⟨t,b,rfl⟩
      rcases decomp y with rfl | eq
      ·
        have hz := List.append_eq_nil_iff.mp (e'.symm.trans hh.nil)
        have hv := (List.append_eq_nil_iff.mp hz.1).2
        have hz' := (empty_image_iff hh hx).mp (by simp [e, red.1.mpr hv, hz.2])
        simp at hz'
      · exact eq
    subst y
    have hiy : Inside s y' := fun c hc => hy c (by simp [hc])
    have hb := hy b (by simp)
    by_cases he : a = b
    · subst b
      rw [hh.app] at e e'
      obtain ⟨t, ht, ex, ey⟩ := strip_common red e e'
      obtain ⟨A,B,α,R,M,hA,hB,hM,hs⟩ := ih hix hiy ex ey
      exact ⟨A,B,α,R,M ++ [a], by rw [hA, List.append_assoc],
        by rw [hB, List.append_assoc], by rw [ht, hM, hh.app, List.append_assoc], hs⟩
    apply finish_peel hh hx red e e'
    · exact suffix_bound hh ns ha hb he hix hiy ⟨u,e.symm⟩ ⟨r ++ v,e'.symm⟩
    · intro _
      simp [he]


lemma cut_at (hh : Morph s s L h) {p r : Word} {n : ℕ}
    (e : h x = p ++ w ++ r) (hn : n ≤ w.length)
    (hc : Boundary h x (p.length + n)) :
    ∃ a b, x = a ++ b ∧ h a = p ++ w.take n ∧ h b = w.drop n ++ r := by
  obtain ⟨a,b,rfl,hl⟩ := hc
  have he : h a ++ h b = (p ++ w.take n) ++ (w.drop n ++ r) := by
    rw [← hh.app, e, List.append_assoc, List.append_assoc, ← List.append_assoc (w.take n),
        List.take_append_drop]
  have eq : (h a).length = (p ++ w.take n).length := by
    rw [hl, List.length_append, List.length_take, Nat.min_eq_left hn]
  have eq' := congrArg (List.take (h a).length) he
  rw [List.take_append_of_le_length le_rfl, List.take_length, eq,
      List.take_append_of_le_length le_rfl, List.take_length] at eq'
  rw [eq'] at he
  exact ⟨a,b,rfl,eq',List.append_cancel_left he⟩

structure Context where
  u : Word
  v : Word
  z : Word
  t : Word

def root : Context := ⟨[],[],[],[]⟩

def Fit (c : Context) (x y w : Word) :=
  w ≠ [] ∧ ∃ a b : Word, x = c.u ++ w ++ (c.t.reverse ++ a) ∧
    y = (b ++ c.v) ++ w ++ c.z.reverse

def Back (s L : ℕ) (h : Map) (c d : Context) :=
  ∃ α β : Word, Step s L h c.u c.v d.u d.v α ∧
    Step s L (mirror h) c.z c.t d.z d.t β

def Proper (c : Context) := Reduced c.u c.v ∧ Reduced c.z c.t

lemma root_proper : Proper root := by simp [Proper, root, Reduced]

variable {c d : Context}

lemma Back.proper (e : Back s L h c d) : Proper d := by
  obtain ⟨_,_,h1,h2⟩ := e
  exact ⟨h1.2.2.1,h2.2.2.1⟩

lemma inside_parts {a b : Word} (hx : Inside s x) (e : x = a ++ b) :
    Inside s a ∧ Inside s b := by
  subst x
  exact ⟨fun i hi => hx i (by simp [hi]), fun i hi => hx i (by simp [hi])⟩

def Separate (s : ℕ) (h : Map) (w : Word) :=
  ∃ x y i j, Inside s x ∧ Inside s y ∧ MatchAt h x i w ∧ MatchAt h y j w ∧
    Uncut h x y i j w.length

def Simple (s L : ℕ) (h : Map) (w : Word) :=
  w.length ≤ 2 * count s L ∨ PeriodicMiddle (count s L) w ∧ Separate s h w

lemma descend (hh : Morph s s L h) (ns : ¬ Split s L h)
    (hx : Inside s x) (hy : Inside s y) (hc : Proper c)
    (fit : Fit c (h x) (h y) w) (big : ¬ Simple s L h w) :
    ∃ d w', Back s L h c d ∧ Fit d x y w' := by
  obtain ⟨_,a,b,ex,ey⟩ := fit
  have hp : MatchAt h x c.u.length w := ⟨c.u, _, ex.symm, rfl⟩
  have hq : MatchAt h y (b ++ c.v).length w := ⟨b ++ c.v, _, ey.symm, rfl⟩
  have hl : 2 * count s L < w.length := lt_of_not_ge (fun le => big (Or.inl le))
  have cut : ¬ Uncut h x y c.u.length (b ++ c.v).length w.length :=
    fun hn => big (Or.inr ⟨uncut_period hh ns hx hy hp hq hn hl, x,y,_,_,hx,hy,hp,hq,hn⟩)
  unfold Uncut at cut
  push Not at cut
  obtain ⟨i,_,hi,cx,cy⟩ := cut
  obtain ⟨X,X',eX,pX,qX⟩ := cut_at hh ex hi.le cx
  obtain ⟨Y,Y',eY,pY,qY⟩ := cut_at hh ey hi.le cy
  obtain ⟨ix,ix'⟩ := inside_parts hx eX
  obtain ⟨iy,iy'⟩ := inside_parts hy eY
  obtain ⟨U,V,α,R,M,eu,ev,ew,st⟩ := peel hh ns ix iy hc.1 pX pY
  have ez : mirror h Y'.reverse = c.z ++ (w.drop i).reverse := by
    simp [mirror, qY]
  have et : mirror h X'.reverse = (a.reverse ++ c.t) ++ (w.drop i).reverse := by
    simp [mirror, qX]
  obtain ⟨Z,T,β,S,Q,ez',et',ew',st'⟩ := peel (mirror_morph hh) (mirror_nosplit ns)
    (inside_rev iy') (inside_rev ix') hc.2 ez et
  have revX := congrArg List.reverse et'
  have revY := congrArg List.reverse ez'
  simp only [List.reverse_reverse, List.reverse_append] at revX revY
  refine ⟨⟨U,V,Z,T⟩, M ++ Q.reverse, ⟨α,β,st,st'⟩, ?_, S.reverse,R,?_,?_⟩
  · intro he
    obtain ⟨hm,hq'⟩ := List.append_eq_nil_iff.mp he
    have hlen := congrArg List.length (List.take_append_drop i w)
    have len' := congrArg List.length ew'
    rw [hm, hh.nil, List.append_nil] at ew
    rw [mirror, hq', hh.nil, List.reverse_nil, List.append_nil, List.length_reverse] at len'
    rw [List.length_append, ew] at hlen
    have hα := st.1
    have hβ := st'.1
    omega
  · simp only [eX, eu, revX, List.append_assoc]
  · simp only [eY, ev, revY, List.append_assoc]

lemma ascend (hh : Morph s s L h) (hx : Inside s x)
    (edge : Back s L h c d) (fit : Fit d x y w) :
    ∃ w', Fit c (h x) (h y) w' ∧ w'.length ≤ L * w.length + 2 * count s L := by
  obtain ⟨α,β,⟨hα,hu,_,η,hv,_⟩,⟨hβ,hz,_,θ,ht,_⟩⟩ := edge
  obtain ⟨hn,a,b,ex,ey⟩ := fit
  have hi : Inside s w := (inside_parts (inside_parts hx ex).1 rfl).2
  have hz' := congrArg List.reverse hz
  have ht' := congrArg List.reverse ht
  simp only [mirror, List.reverse_reverse, List.reverse_append] at hz' ht'
  refine ⟨α ++ h w ++ β.reverse, ⟨?_, θ.reverse ++ h a,h b ++ η,?_,?_⟩, ?_⟩
  · have hne := mt (empty_image_iff hh hi).mp hn
    simp [hne]
  · simp only [ex, hh.app, hu, ht', List.append_assoc]
  · simp only [ey, hh.app, hv, hz', List.append_assoc]
  · have hl := hh.upper _ hi
    simp only [List.length_append, List.length_reverse]
    omega

inductive Reach (s L : ℕ) (h : Map) : ℕ → Context → Prop
  | start : Reach s L h 0 root
  | more {r : ℕ} {c d : Context} : Reach s L h r c → Back s L h c d →
      Reach s L h (r+1) d

lemma Reach.proper {r : ℕ} (p : Reach s L h r c) : Proper c := by
  cases p with
  | start => exact root_proper
  | more _ e => exact e.proper

def Terminal (n s L : ℕ) (h : Map) (A B : Word) (r : ℕ) (w : Word) :=
  (w.length ≤ n ∨ Simple s L h w) ∧
    ∃ c, Reach s L h r c ∧ ∃ i j : ℕ, Fit c (h^[i] A) (h^[j] B) w

lemma terminal_of_fit (hh : Morph s s L h) (ns : ¬ Split s L h)
    {n r : ℕ} (ha : Seed s n A) (hb : Seed s n B) (p : Reach s L h r c)
    (fit : Fit c (h^[i] A) (h^[j] B) w) :
    ∃ r' w', Terminal n s L h A B r' w' := by
  induction i generalizing r c j w with
  | zero =>
    refine ⟨r,w,Or.inl ?_,c,p,0,j,fit⟩
    obtain ⟨_,a,b,ex,_⟩ := fit
    change A = _ at ex
    have e := congrArg List.length ex
    simp only [List.length_append] at e
    exact le_trans (by omega) ha.2
  | succ i ih =>
    cases j with
    | zero =>
      refine ⟨r,w,Or.inl ?_,c,p,i+1,0,fit⟩
      obtain ⟨_,a,b,_,ey⟩ := fit
      change B = _ at ey
      have e := congrArg List.length ey
      simp only [List.length_append] at e
      exact le_trans (by omega) hb.2
    | succ j =>
      by_cases short : Simple s L h w
      · exact ⟨r,w,Or.inr short,c,p,i+1,j+1,fit⟩
      have lift (k : ℕ) (z : Word) : h^[k + 1] z = h (h^[k] z) :=
        Function.iterate_succ_apply' h k z
      rw [lift i, lift j] at fit
      obtain ⟨d,w',e,f⟩ := descend hh ns ((hh.iter i).maps _ ha.1)
        ((hh.iter j).maps _ hb.1) p.proper fit short
      exact ih (Reach.more p e) f

lemma terminal_of_witness (hh : Morph s s L h) (ns : ¬ Split s L h)
    {n : ℕ} (ha : Seed s n A) (hb : Seed s n B) (hw : Witness h A B w) :
    ∃ r z, Terminal n s L h A B r z := by
  obtain ⟨hn,i,j,⟨a,ea⟩,⟨b,eb⟩⟩ := hw
  exact terminal_of_fit hh ns ha hb Reach.start (w := w) (i := i) (j := j)
    ⟨hn,a,b,by simpa [root] using ea.symm,by simpa [root] using eb.symm⟩

def inflate (n b : ℕ) := b + (n * b + 2 * count n n)

lemma inflate_mono (n : ℕ) : Monotone (inflate n) := by
  intro a b hab
  exact Nat.add_le_add hab (Nat.add_le_add_right (Nat.mul_le_mul_left _ hab) _)

lemma reach_lift (hh : Morph s s L h) {n r : ℕ} (hs : s ≤ n) (hl : L ≤ n)
    (ha : Inside s A) (p : Reach s L h r c)
    (fit : Fit c (h^[i] A) (h^[j] B) w) :
    ∃ z, Witness h A B z ∧ z.length ≤ (inflate n)^[r] w.length := by
  induction p generalizing w i j with
  | start =>
    obtain ⟨hn,a,b,ex,ey⟩ := fit
    exact ⟨w,⟨hn,i,j,⟨a,by simpa [root] using ex.symm⟩,
      ⟨b,by simpa [root] using ey.symm⟩⟩,le_rfl⟩
  | @more r c d p e ih =>
    obtain ⟨z,hz,len⟩ := ascend hh ((hh.iter i).maps _ ha) e fit
    have lift (k : ℕ) (v : Word) : h (h^[k] v) = h^[k + 1] v :=
      (Function.iterate_succ_apply' h k v).symm
    rw [lift, lift] at hz
    obtain ⟨u,hu,b⟩ := ih hz
    have c1 := Nat.mul_le_mul hs hl
    have c2 : count s L ≤ count n n := Nat.mul_le_mul c1 c1
    have b' : z.length ≤ inflate n w.length :=
      len.trans ((Nat.add_le_add (Nat.mul_le_mul_right _ hl) (Nat.mul_le_mul_left 2 c2)).trans
        (Nat.le_add_left _ _))
    exact ⟨u,hu,b.trans ((inflate_mono n).iterate r b')⟩

def TerminalBound (F : ℕ → ℕ) :=
  ∀ n s L, s ≤ n → L ≤ n → ∀ h : Map, Morph s s L h → Stable s h → ¬ Split s L h →
    (∀ a < s, a ∈ h [a]) → ∀ A B, Seed s n A → Seed s n B →
    (∃ r w, Terminal n s L h A B r w) →
    ∃ r w, Terminal n s L h A B r w ∧ r ≤ F n ∧ w.length ≤ F n

open Primrec in
lemma inflate_pr : Primrec₂ inflate := by
  have p : Primrec (fun x : ℕ × ℕ => x.1 * x.1) := nat_mul.comp fst fst
  exact nat_add.comp snd (nat_add.comp (nat_mul.comp fst snd)
    (nat_mul.comp (const 2) (nat_mul.comp p p)))

lemma lift_comp {F : ℕ → ℕ} (hf : Computable F) :
    Computable fun n => (inflate n)^[F n] (F n) := by
  have aux : Computable₂ (fun n (v : ℕ × ℕ) => inflate n v.2) :=
    inflate_pr.to_comp.comp Computable.fst (Computable.snd.comp Computable.snd)
  apply (Computable.nat_rec hf hf aux).of_eq
  intro n
  suffices step : ∀ k : ℕ, Nat.rec (motive := fun _ => ℕ) (F n)
      (fun _ b => inflate n b) k = (inflate n)^[k] (F n) from step (F n)
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [iter_next]; exact congrArg (inflate n) ih

lemma of_terminal (h : ∃ F : ℕ → ℕ, Computable F ∧ TerminalBound F) :
    ComputablePred HasOverlap := by
  obtain ⟨F,hf,hb⟩ := h
  refine of_normal ⟨_,lift_comp hf,?_⟩
  intro n s L hs hl g hg he hn hr A B ha hB w hw
  obtain ⟨r,z,⟨_,c,p,i,j,fit⟩,h1,h2⟩ :=
    hb n s L hs hl g hg he hn hr A B ha hB (terminal_of_witness hg hn ha hB hw)
  obtain ⟨u,hu,b⟩ := reach_lift hg hs hl ha.1 p fit
  have mono : Monotone (fun k => (inflate n)^[k] (F n)) := by
    apply monotone_nat_of_le_succ
    intro k
    rw [iter_next]
    exact Nat.le_add_right _ _
  exact ⟨u,hu,b.trans (((inflate_mono n).iterate r h2).trans (mono h1))⟩


/- The two searches can be separated completely, provided that their
   lengths are remembered and compared in the terminal test. -/

inductive Side (s L : ℕ) (h : Map) : ℕ → Word → Word → Prop
  | start : Side s L h 0 [] []
  | more {r : ℕ} {u v a b α : Word} : Side s L h r u v → Step s L h u v a b α →
      Side s L h (r+1) a b

lemma reach_iff {r : ℕ} :
    Reach s L h r c ↔ Side s L h r c.u c.v ∧ Side s L (mirror h) r c.z c.t := by
  constructor
  · intro p
    induction p with
    | start => exact ⟨.start,.start⟩
    | more _ e ih =>
      obtain ⟨α,β,he,hf⟩ := e
      exact ⟨.more ih.1 he,.more ih.2 hf⟩
  · rcases c with ⟨u,v,z,t⟩
    change Side s L h r u v ∧ Side s L (mirror h) r z t → _
    rintro ⟨p,q⟩
    induction p generalizing z t with
    | start =>
      cases q
      exact .start
    | @more r u v a b α p e ih =>
      cases q with
      | more q e' => exact .more (ih _ _ q) ⟨_,_,e,e'⟩

variable {u v a b α : Word} {r : ℕ}

lemma Side.reduced (p : Side s L h r u v) : Reduced u v := by
  cases p with
  | start => simp [Reduced]
  | more _ e => exact e.2.2.1

lemma Side.suffix (p : Side s L h r u v) (hh : Morph s s L h) :
    List.IsSuffix (h^[r] u) (h^[r] v) := by
  induction p with
  | start => exact ⟨[],rfl⟩
  | @more r u v a b α p e ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨_,ha,_,η,hb,_⟩ := e
    refine ⟨h^[r] η ++ z, ?_⟩
    change _ ++ h^[r] (h a) = h^[r] (h b)
    rw [ha,hb,(hh.iter r).app,(hh.iter r).app,(hh.iter r).app,← hz]
    simp only [List.append_assoc]

lemma Side.eventual (p : Side s L h r u v) (hh : Morph s s L h)
    {m : ℕ} (hm : r ≤ m) : List.IsSuffix (h^[m] u) (h^[m] v) := by
  obtain ⟨z,hz⟩ := p.suffix hh
  rw [← Nat.sub_add_cancel hm, Function.iterate_add_apply, Function.iterate_add_apply]
  exact ⟨h^[m-r] z, by rw [← (hh.iter _).app, hz]⟩

lemma Step.inside (e : Step s L h u v a b α) (hh : Morph s s L h)
    (ha : Inside s a) (hb : Inside s b) : Inside s u ∧ Inside s v := by
  obtain ⟨_,e1,_,η,e2,_⟩ := e
  exact ⟨(inside_parts (hh.maps _ ha) e1).1,
    (inside_parts (inside_parts (hh.maps _ hb) e2).2 rfl).1⟩

lemma Step.length (e : Step s L h u v a b α) (hh : Morph s s L h)
    (ha : Inside s a) (hb : Inside s b) :
    a.length ≤ u.length + count s L ∧ b.length ≤ v.length + count s L + L := by
  obtain ⟨hn,e1,_,η,e2,hs⟩ := e
  have hη : η.length ≤ L := by
    rcases hs with ⟨_,_,rfl⟩ | ⟨_,c,z,rfl,hc⟩
    · exact Nat.zero_le _
    · exact hc.le.trans (hh.letter (hb c (by simp))).2.2
  have la := hh.lower _ ha
  have lb := hh.lower _ hb
  rw [e1,List.length_append] at la
  rw [e2,List.length_append,List.length_append] at lb
  omega

def Fixed (h : Map) (x : Word) : Prop := ∀ a ∈ x, h [a] = [a]

lemma Fixed.image (f : Fixed h x) (hh : Morph s s L h) : h x = x := by
  induction x with
  | nil => exact hh.nil
  | cons a x ih =>
    rw [cons_image hh, f a (by simp), ih (fun b hb => f b (by simp [hb])), List.singleton_append]

lemma Fixed.iter (f : Fixed h x) (hh : Morph s s L h) (m : ℕ) : h^[m] x = x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change h^[m] (h x) = _
    rw [f.image hh, ih]

lemma Fixed.append {y : Word} (f : Fixed h x) (g : Fixed h y) : Fixed h (x ++ y) := by
  intro i hi
  rcases List.mem_append.mp hi with hi | hi
  · exact f i hi
  · exact g i hi


def Persistent (s : ℕ) (h : Map) := ∀ a < s, a ∈ h [a]

lemma Persistent.occurs (hp : Persistent s h) (hh : Morph s s L h)
    (hx : Inside s x) {i : ℕ} (hi : i ∈ x) (m : ℕ) : i ∈ h^[m] x := by
  induction m with
  | zero => exact hi
  | succ m ih =>
    have ha := hp i (hx _ hi)
    obtain ⟨y,z,he⟩ := List.mem_iff_append.mp ih
    have eq : h^[m+1] x = h (h^[m] x) := Function.iterate_succ_apply' _ _ _
    rw [eq, he, hh.app, cons_image hh]
    simp [ha]

lemma Side.not_fixed (p : Side s L h r u v) (hh : Morph s s L h)
    (hp : Persistent s h) (hu : Inside s u) (hn : v ≠ []) : ¬ Fixed h v := by
  intro fv
  obtain ⟨z,e⟩ := p.suffix hh
  rw [fv.iter hh] at e
  have ne := mt p.reduced.1.mp hn
  have fu : Fixed h u := by
    intro i hi
    apply fv i
    rw [← e]
    exact List.mem_append.mpr (Or.inr (hp.occurs hh hu hi r))
  rw [fu.iter hh] at e
  apply p.reduced.2 ne
  rw [← e, List.getLast?_append_of_ne_nil _ ne]


/-- The final nonfixed letter and its fixed tail. -/
def Last (h : Map) (x : Word) (a : ℕ) (z : Word) :=
  h [a] ≠ [a] ∧ Fixed h z ∧ ∃ y, x = (y ++ [a]) ++ z

variable {l m : ℕ} {z z' : Word}

lemma Last.exists_of_not_fixed (hn : ¬ Fixed h x) : ∃ l z, Last h x l z := by
  induction x generalizing h with
  | nil => exact (hn (by simp [Fixed])).elim
  | cons a x ih =>
    by_cases fx : Fixed h x
    · have na : h [a] ≠ [a] := by
        intro ha
        apply hn
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ha
        · exact fx b hb
      exact ⟨a,x,na,fx,[],rfl⟩
    obtain ⟨l,z,hl,hz,y,he⟩ := ih fx
    exact ⟨l,z,hl,hz,a :: y,by simp [he]⟩

lemma Last.mem (e : Last h x l z) : l ∈ x := by
  obtain ⟨_,_,y,rfl⟩ := e
  simp

lemma Last.prepend (e : Last h x l z) (y : Word) : Last h (y ++ x) l z := by
  obtain ⟨hn,hz,p,rfl⟩ := e
  exact ⟨hn,hz,y ++ p,by simp [List.append_assoc]⟩

lemma Last.length_le (e : Last h x l z) : z.length ≤ x.length := by
  obtain ⟨_,_,p,rfl⟩ := e
  rw [List.length_append]
  exact Nat.le_add_left _ _

lemma Last.compare (e : Last h x l z) (f : Last h x m z')
    (le : z.length ≤ z'.length) : z = z' := by
  obtain ⟨hn,_,p,rfl⟩ := e
  obtain ⟨_,hf,q,eq⟩ := f
  obtain ⟨t,ht⟩ := suffix_le eq le
  rw [← ht, ← List.append_assoc] at eq
  have he := List.append_cancel_right eq
  by_cases ht' : t = []
  · simpa [ht'] using ht
  have hlast := congrArg List.getLast? he
  rw [List.getLast?_append_of_ne_nil _ ht'] at hlast
  have hmem : l ∈ t := by
    have hm : t.getLast? = some l := by simpa using hlast.symm
    exact List.mem_of_mem_getLast? hm
  exact (hn (hf l (by rw [← ht]; simp [hmem]))).elim

lemma Last.unique (e : Last h x l z) (f : Last h x m z') :
    l = m ∧ z = z' := by
  have eq : z = z' := by
    rcases le_total z.length z'.length with h1 | h1
    · exact e.compare f h1
    · exact (f.compare e h1).symm
  subst z'
  obtain ⟨_,_,p,hp⟩ := e
  obtain ⟨_,_,q,hq⟩ := f
  exact ⟨by simpa using congrArg List.getLast? (List.append_cancel_right (hp.symm.trans hq)),rfl⟩

def markers (s : ℕ) (h : Map) (a : Fin s) := decide (h [a.val] ≠ [a.val])

lemma Last.view (e : Last h x l z) (hx : Inside s x) :
    Reduction.view (markers s h) true x = [l] := by
  have hl := hx _ e.mem
  obtain ⟨hn,hf,p,rfl⟩ := e
  have ez : select (markers s h) z = [] := by
    clear hx
    induction z with
    | nil => rfl
    | cons a z ih =>
      have fa := hf a (by simp)
      have fz : Fixed h z := fun i hi => hf i (by simp [hi])
      unfold select at ih ⊢
      rw [List.flatMap_cons, ih fz, List.append_nil]
      split
      · simp [markers, fa]
      · rfl
  have app (u v : Word) : select (markers s h) (u ++ v) =
      select (markers s h) u ++ select (markers s h) v := List.flatMap_append
  have el : select (markers s h) [l] = [l] := by simp [select, markers, hl, hn]
  unfold Reduction.view
  rw [app, app, ez, el, List.append_nil]
  simp [cut, orient]

lemma Last.apply (hh : Morph s s L h) (e : Last h x l z) (f : Last h (h [l]) m z') :
    Last h (h x) m (z' ++ z) := by
  obtain ⟨_,hz,p,rfl⟩ := e
  obtain ⟨hm,hz',q,eq⟩ := f
  exact ⟨hm,hz'.append hz,h p ++ q,by simp only [hh.app, eq, hz.image hh, List.append_assoc]⟩

lemma Last.child (hp : Persistent s h) (hl : l < s)
    (hn : h [l] ≠ [l]) : ∃ m z, Last h (h [l]) m z :=
  Last.exists_of_not_fixed (fun hf => hn (hf _ (hp l hl)))

lemma Last.stays (hh : Morph s s L h) (hp : Persistent s h) (hs : Stable s h)
    (hx : Inside s x) (e : Last h (h x) l z) : ∃ t, Last h (h [l]) l t := by
  have ix := hh.maps _ hx
  obtain ⟨m,t,hm⟩ := Last.child hp (ix _ e.mem) e.1
  have eq := hs (markers s h) true x hx
  rw [e.view ix, (Last.apply hh e hm).view (hh.maps _ ix)] at eq
  obtain rfl := List.singleton_inj.mp eq
  exact ⟨t,hm⟩

lemma Last.cancel (hh : Morph s s L h) (ex : Last h x l z) (ey : Last h y m z')
    {p q : Word} (el : Last h (h [l]) l p) (em : Last h (h [m]) m q)
    (k : ℕ) (hs : List.IsSuffix (h^[k] x) (h^[k] y)) : l = m ∧ z = z' := by
  induction k generalizing x y z z' with
  | zero =>
    obtain ⟨u,hu⟩ := hs
    change u ++ x = y at hu
    rw [← hu] at ey
    exact (ex.prepend u).unique ey
  | succ k ih =>
    obtain ⟨he,ht⟩ := ih (Last.apply hh ex el) (Last.apply hh ey em) hs
    subst m
    have hpq := (el.unique em).2
    rw [← hpq] at ht
    exact ⟨rfl,List.append_cancel_left ht⟩

lemma Last.bound (hh : Morph s s L h) (hp : Persistent s h) (hs : Stable s h)
    (p : Side s L h r u v) (hu : Inside s u) (hv : Inside s v)
    (ex : Last h u l z) (ey : Last h v m z') : z.length ≤ L ∧ z'.length ≤ L := by
  have hl := hu _ ex.mem
  have hm := hv _ ey.mem
  obtain ⟨i,b,ei⟩ := Last.child hp hl ex.1
  obtain ⟨j,c,ej⟩ := Last.child hp hm ey.1
  have eu := Last.apply hh ex ei
  have ev := Last.apply hh ey ej
  obtain ⟨q,eq⟩ := eu.stays hh hp hs hu
  obtain ⟨t,et⟩ := ev.stays hh hp hs hv
  have hf := p.eventual hh (Nat.le_succ r)
  have e := (Last.cancel hh eu ev eq et r hf).2
  have len := congrArg List.length e
  rw [List.length_append, List.length_append] at len
  have h1 := ei.length_le.trans (hh.letter hl).2.2
  have h2 := ej.length_le.trans (hh.letter hm).2.2
  by_cases hz : z = []
  · rw [hz, List.length_nil] at len ⊢
    omega
  by_cases hz' : z' = []
  · rw [hz', List.length_nil] at len ⊢
    omega
  obtain ⟨_,_,x,hx⟩ := ex
  obtain ⟨_,_,y,hy⟩ := ey
  have hn : u ≠ [] := by simp [hx]
  apply (p.reduced.2 hn).elim
  have last := congrArg List.getLast? e
  rw [List.getLast?_append_of_ne_nil _ hz, List.getLast?_append_of_ne_nil _ hz'] at last
  rw [hx, hy, List.getLast?_append_of_ne_nil _ hz, List.getLast?_append_of_ne_nil _ hz']
  exact last

lemma prefix_le {u v : Word} (e : u ++ x = v ++ y) (hle : u.length ≤ v.length) :
    List.IsPrefix u v := by
  have eq := congrArg List.reverse e
  rw [List.reverse_append, List.reverse_append] at eq
  have hs := suffix_le eq (by simpa using hle)
  rwa [← List.reverse_prefix, List.reverse_reverse, List.reverse_reverse] at hs

lemma Side.leading (hh : Morph s s L h) (hp : Persistent s h)
    (p : Side s L h r u v) (hu : Inside s u) (hv : Inside s v)
    (fx : Fixed h x) (px : List.IsPrefix x v) : x.length ≤ count s L := by
  induction p with
  | start =>
    exact px.length_le.trans (Nat.zero_le _)
  | @more r u v a b α p e ih =>
    obtain ⟨iu,iv⟩ := e.inside hh hu hv
    obtain ⟨len,_,_,η,he,hs⟩ := e
    obtain ⟨y,hy⟩ := px
    by_cases hx : x = []
    · simp [hx]
    have hn : b ≠ [] := by rw [← hy]; simp [hx]
    have hη : η = [] := by
      rcases hs with ⟨_,hb,_⟩ | ⟨_,c,w,hb,hl⟩
      · contradiction
      cases x with
      | nil => contradiction
      | cons i x =>
        rw [hb, List.cons_append] at hy
        have hi := (List.cons.inj hy).1
        subst c
        rw [fx i (by simp), List.length_singleton] at hl
        exact List.length_eq_zero_iff.mp (by omega)
    rw [← hy,hh.app,fx.image hh,hη,List.nil_append] at he
    by_cases hle : x.length ≤ v.length
    · exact ih iu iv (prefix_le he hle)
    have hv' : v = [] := by
      by_contra hne
      obtain ⟨t,ht⟩ := prefix_le he.symm (by omega)
      exact p.not_fixed hh hp iu hne (fun i hi => fx i (by rw [← ht]; simp [hi]))
    rw [hv',List.nil_append] at he
    exact (List.IsPrefix.length_le ⟨h y, he⟩).trans len


lemma Fixed.initialPart (f : Fixed h x) (e : List.IsPrefix y x) : Fixed h y := by
  obtain ⟨z,rfl⟩ := e
  exact fun i hi => f i (by simp [hi])

lemma Fixed.suffix (f : Fixed h x) (e : List.IsSuffix y x) : Fixed h y := by
  obtain ⟨z,rfl⟩ := e
  exact fun i hi => f i (by simp [hi])

lemma Last.maximal (e : Last h x l z) (fy : Fixed h y) (sy : List.IsSuffix y x) :
    y.length ≤ z.length := by
  obtain ⟨p,hp⟩ := sy
  obtain ⟨hm,_,q,hq⟩ := e
  have he : q ++ ([l] ++ z) = p ++ y := by rw [← List.append_assoc, hp, hq]
  by_contra! lt
  have sf := suffix_le he (by rw [List.length_append, List.length_singleton]; omega)
  exact hm ((fy.suffix sf) l (by simp))

def EndBound (h : Map) (L : ℕ) (x : Word) :=
  ¬ Fixed h x → ∀ y, Fixed h y → List.IsSuffix y x → y.length ≤ L

lemma Side.ends (hh : Morph s s L h) (hp : Persistent s h) (hs : Stable s h)
    (p : Side s L h r u v) (hu : Inside s u) (hv : Inside s v) :
    EndBound h L u ∧ EndBound h L v := by
  by_cases fu : Fixed h u
  · refine ⟨fun hn => (hn fu).elim, ?_⟩
    intro _ y fy sy
    by_cases hy : y = []
    · simp [hy]
    obtain ⟨b,hb⟩ := sy
    have nv : v ≠ [] := by rw [← hb]; simp [hy]
    have nu := mt p.reduced.1.mp nv
    obtain ⟨a,ha⟩ := p.suffix hh
    rw [fu.iter hh] at ha
    have he := congrArg List.getLast? ha
    rw [List.getLast?_append_of_ne_nil _ nu] at he
    apply (p.reduced.2 nu).elim
    rw [he, ← hb, (hh.iter r).app, fy.iter hh, List.getLast?_append_of_ne_nil _ hy,
      List.getLast?_append_of_ne_nil _ hy]
  have nu : u ≠ [] := by rintro rfl; exact fu (by simp [Fixed])
  have nv := mt p.reduced.1.mpr nu
  obtain ⟨i,x,hx⟩ := Last.exists_of_not_fixed fu
  obtain ⟨j,y,hy⟩ := Last.exists_of_not_fixed (p.not_fixed hh hp hu nv)
  obtain ⟨lx,ly⟩ := Last.bound hh hp hs p hu hv hx hy
  exact ⟨fun _ _ f e => (hx.maximal f e).trans lx, fun _ _ f e => (hy.maximal f e).trans ly⟩

def After (h : Map) (G : ℕ) (x : Word) :=
  ∀ p t q : Word, x = p ++ t ++ q → ¬ Fixed h p → Fixed h t → t.length ≤ G

def Leading (h : Map) (K : ℕ) (x : Word) :=
  ∀ t, Fixed h t → List.IsPrefix t x → t.length ≤ K

lemma append_after {G : ℕ} (ax : After h G x) (ex : EndBound h L x)
    (le : L + y.length ≤ G) : After h G (x ++ y) := by
  intro p t q eq np ft
  rw [List.append_assoc] at eq
  by_cases small : x.length ≤ p.length
  · have := congrArg List.length eq
    simp only [List.length_append] at this
    omega
  obtain ⟨b,hb⟩ := prefix_le eq.symm (by omega)
  have eq' : b ++ y = t ++ q := by
    rw [← hb,List.append_assoc] at eq
    exact List.append_cancel_left eq
  by_cases hl : t.length ≤ b.length
  · obtain ⟨z,hz⟩ := prefix_le eq'.symm hl
    exact ax p t z (by rw [← hb, ← hz, List.append_assoc]) np ft
  have fb := ft.initialPart (prefix_le eq' (by omega))
  have nx : ¬ Fixed h x := fun f => np (f.initialPart ⟨b,hb⟩)
  have bl := ex nx _ fb ⟨p,hb⟩
  have := congrArg List.length eq'
  simp only [List.length_append] at this
  omega

lemma prepend_after {G K : ℕ} (ax : After h G x) (lx : Leading h K x)
    (le : y.length + K ≤ G) : After h G (y ++ x) := by
  intro p t q eq _ ft
  rw [List.append_assoc] at eq
  by_cases small : y.length ≤ p.length
  · obtain ⟨b,hb⟩ := prefix_le eq small
    rw [← hb] at eq
    have ex := List.append_cancel_left (show y ++ x = y ++ (b ++ (t ++ q)) by
      simpa only [List.append_assoc] using eq)
    by_cases fb : Fixed h b
    · have hlen := lx _ (fb.append ft) ⟨q,by rw [ex,List.append_assoc]⟩
      rw [List.length_append] at hlen
      omega
    exact ax b t q (by rw [ex, List.append_assoc]) fb ft
  obtain ⟨b,hb⟩ := prefix_le eq.symm (by omega)
  have len := congrArg List.length hb
  rw [List.length_append] at len
  rw [← hb, List.append_assoc] at eq
  have e := List.append_cancel_left eq
  by_cases hl : t.length ≤ b.length
  · omega
  obtain ⟨z,hz⟩ := prefix_le e (by omega)
  have fz := ft.suffix (show List.IsSuffix z t from ⟨b,hz⟩)
  rw [← hz, List.append_assoc] at e
  have a := lx z fz ⟨q, (List.append_cancel_left e).symm⟩
  have := congrArg List.length hz
  rw [List.length_append] at this
  omega

lemma Side.leading_append (hh : Morph s s L h) (hp : Persistent s h)
    (p : Side s L h r u v) (hu : Inside s u) (hv : Inside s v)
    (len : α.length ≤ count s L) : Leading h (count s L) (v ++ α) := by
  rintro t ft ⟨q,eq⟩
  by_cases hn : v = []
  · rw [hn,List.nil_append] at eq
    exact (List.IsPrefix.length_le ⟨q,eq⟩).trans len
  by_cases hl : t.length ≤ v.length
  · exact p.leading hh hp hu hv ft (prefix_le eq hl)
  exact (p.not_fixed hh hp hu hn (ft.initialPart (prefix_le eq.symm (by omega)))).elim

lemma pulled_after {G : ℕ} (hh : Morph s s L h) (hp : Persistent s h)
    (hx : Inside s x) (ax : After h G (h x)) : After h G x := by
  intro p t q eq np ft
  have hi := (inside_parts (inside_parts hx eq).1 rfl).1
  have nh : ¬ Fixed h (h p) := fun f => np (fun i h' => f i (hp.occurs hh hi h' 1))
  exact ax (h p) t (h q) (by rw [eq,hh.app,hh.app,ft.image hh]) nh ft

def gap (s L : ℕ) := L + count s L

lemma Side.gaps (hh : Morph s s L h) (hp : Persistent s h) (hs : Stable s h)
    (p : Side s L h r u v) (hu : Inside s u) (hv : Inside s v) :
    After h (gap s L) u ∧ After h (gap s L) v := by
  induction p with
  | start =>
    have emp : After h (gap s L) [] := by
      intro a t b e _ _
      have := congrArg List.length e
      simp only [List.length_append, List.length_nil] at this
      omega
    exact ⟨emp,emp⟩
  | @more r u v a b α p e ih =>
    obtain ⟨iu,iv⟩ := e.inside hh hu hv
    obtain ⟨au,av⟩ := ih iu iv
    obtain ⟨eu,ev⟩ := p.ends hh hp hs iu iv
    obtain ⟨len,ea,_,η,eb,short⟩ := e
    have hη : η.length ≤ L := by
      rcases short with ⟨_,_,rfl⟩ | ⟨_,i,z,rfl,hi⟩
      · exact Nat.zero_le _
      · exact hi.le.trans (hh.letter (hv i (by simp))).2.2
    constructor
    · apply pulled_after hh hp hu
      rw [ea]
      exact append_after au eu (Nat.add_le_add_left len _)
    · apply pulled_after hh hp hv
      rw [eb]
      exact prepend_after (append_after av ev (Nat.add_le_add_left len _))
        (p.leading_append hh hp iu iv len) (Nat.add_le_add_right hη _)


def Bulk (h : Map) (B : ℕ) (x : Word) :=
  ∃ p q, x = p ++ q ∧ Fixed h p ∧ q.length ≤ B

lemma first_split (h : Map) (x : Word) :
    Fixed h x ∨ ∃ p a t, x = p ++ [a] ++ t ∧ Fixed h p ∧ h [a] ≠ [a] := by
  induction x with
  | nil => exact Or.inl (by simp [Fixed])
  | cons a x ih =>
    by_cases ha : h [a] = [a]
    · rcases ih with f | ⟨p,b,t,hx,fp,nb⟩
      · exact Or.inl (Fixed.append (x := [a]) (by simpa [Fixed] using ha) f)
      · exact Or.inr ⟨a :: p,b,t,by simp [hx],
          Fixed.append (x := [a]) (by simpa [Fixed] using ha) fp,nb⟩
    exact Or.inr ⟨[],a,x,rfl,by simp [Fixed],ha⟩

lemma Bulk.visible {B : ℕ} (bx : Bulk h B x) (e : x = y ++ [l] ++ z)
    (hn : h [l] ≠ [l]) : 1 + z.length ≤ B := by
  obtain ⟨p,q,hx,hp,hq⟩ := bx
  have eq := e.symm.trans hx
  have lt : p.length < (y ++ [l]).length := by
    by_contra! le
    have hf := hp.initialPart (prefix_le eq le)
    exact hn (hf l (by simp))
  have := congrArg List.length eq
  simp only [List.length_append, List.length_singleton] at this lt
  omega

lemma Bulk.total {B K : ℕ} (bx : Bulk h B x) (lead : Leading h K x) :
    x.length ≤ K + B := by
  obtain ⟨p,q,hx,hp,hq⟩ := bx
  have hl := lead _ hp ⟨q,hx.symm⟩
  rw [hx, List.length_append]
  omega

def Tight (h : Map) (G : ℕ) (x : Word) :=
  ∀ p t q : Word, x = p ++ t ++ q → Fixed h t → t.length ≤ G

lemma marker_growth (hp : Persistent s h)
    (hl : l < s) (hm : h [l] ≠ [l]) : 2 ≤ (h [l]).length := by
  have he := hp l hl
  obtain ⟨u,v,e⟩ := List.mem_iff_append.mp he
  rw [e] at hm ⊢
  cases u with
  | nil =>
    cases v with
    | nil => contradiction
    | cons b v => simp only [List.nil_append, List.length_cons]; omega
  | cons a u => rw [List.length_append, List.length_cons, List.length_cons]; omega

lemma stretch {G : ℕ} (hh : Morph s s L h) (hp : Persistent s h)
    (hx : Inside s x) (g : Tight h G x) :
    x.length ≤ G + (G+1) * ((h x).length - x.length) := by
  suffices aux : ∀ n : ℕ, ∀ x : Word, x.length = n → Inside s x → Tight h G x →
      x.length ≤ G + (G+1) * ((h x).length - x.length) from aux _ x rfl hx g
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x he hx g
    rcases first_split h x with f | ⟨p,a,t,e,fp,hn⟩
    · exact (g [] x [] (by simp) f).trans (Nat.le_add_right _ _)
    have pl := g [] p ([a] ++ t) (by simp [e]) fp
    have hi := inside_parts hx e
    have ha := hi.1 a (by simp)
    have hl := marker_growth hp ha hn
    have tt : Tight h G t := by
      intro u y v eq fy
      exact g (p ++ [a] ++ u) y v (by rw [e,eq]; simp only [List.append_assoc]) fy
    have len : x.length = p.length + 1 + t.length := by
      rw [e, List.length_append, List.length_append, List.length_singleton]
    have hrec := ih t.length (by omega) t rfl hi.2 tt
    have hlen : (h x).length = p.length + (h [a]).length + (h t).length := by
      rw [e,hh.app,hh.app,fp.image hh,List.length_append,List.length_append]
    have step : (h t).length - t.length + 1 ≤ (h x).length - x.length := by
      have := hh.lower _ hi.2
      omega
    have step' := Nat.mul_le_mul_left (G+1) step
    rw [Nat.mul_add, Nat.mul_one] at step'
    omega

def limit (G D : ℕ) := (G+1) * (D+1)

/-- If a marker is followed by a long tail, many positions must expand.
    This compensates for all letters added at the edges of a step. -/
lemma bulk_pull {G D : ℕ} (hh : Morph s s L h) (hp : Persistent s h)
    (hx : Inside s x) (ax : After h G x) (bx : Bulk h (limit G D + D) (h x)) :
    Bulk h (limit G D) x := by
  rcases first_split h x with f | ⟨p,a,t,e,fp,hn⟩
  · exact ⟨x,[],by simp,f,Nat.zero_le _⟩
  refine ⟨p,[a] ++ t,by rw [e,List.append_assoc],fp,?_⟩
  rw [List.length_append, List.length_singleton]
  obtain ⟨hi,ht⟩ := inside_parts hx e
  have tight : Tight h G t := by
    intro u y v eq fy
    refine ax (p ++ [a] ++ u) y v (by rw [e,eq]; simp only [List.append_assoc]) ?_ fy
    exact fun f => hn (f a (by simp))
  have grow := stretch hh hp ht tight
  obtain ⟨u,v,hv⟩ := List.mem_iff_append.mp (hp a (hi a (by simp)))
  have split : h x = (h p ++ u) ++ [a] ++ (v ++ h t) := by
    rw [e,hh.app,hh.app,hv]
    simp [List.append_assoc]
  have bound := bx.visible split hn
  rw [List.length_append] at bound
  by_cases small : (h t).length - t.length ≤ D
  · have sm := Nat.mul_le_mul_left (G+1) small
    unfold limit
    rw [Nat.mul_add, Nat.mul_one]
    omega
  omega

def extra (s L : ℕ) := L + 2 * count s L

def body (s L : ℕ) := limit (gap s L) (extra s L)

lemma Side.bulk (hh : Morph s s L h) (hp : Persistent s h) (hs : Stable s h)
    (p : Side s L h r u v) (hu : Inside s u) (hv : Inside s v) :
    Bulk h (body s L) u ∧ Bulk h (body s L) v := by
  induction p with
  | start =>
    have emp : Bulk h (body s L) [] := ⟨[],[],rfl,by simp [Fixed],Nat.zero_le _⟩
    exact ⟨emp,emp⟩
  | @more r u v a b α p e ih =>
    obtain ⟨iu,iv⟩ := e.inside hh hu hv
    obtain ⟨ga,gb⟩ := (Side.more p e).gaps hh hp hs hu hv
    obtain ⟨⟨x,y,ex,fx,ly⟩,bv⟩ := ih iu iv
    have lv := bv.total (K := count s L) (fun _ f h' => p.leading hh hp iu iv f h')
    obtain ⟨len,ea,_,η,eb,short⟩ := e
    have hη : η.length ≤ L := by
      rcases short with ⟨_,_,rfl⟩ | ⟨_,i,z,rfl,hi⟩
      · exact Nat.zero_le _
      · exact hi.le.trans (hh.letter (hv i (by simp))).2.2
    constructor
    · apply bulk_pull (D := extra s L) hh hp hu ga
      refine ⟨x,y ++ α,by rw [ea,ex,List.append_assoc],fx,?_⟩
      rw [List.length_append]
      change _ ≤ body s L + extra s L
      unfold extra
      omega
    · apply bulk_pull (D := extra s L) hh hp hv gb
      refine ⟨[],h b,rfl,by simp [Fixed],?_⟩
      rw [eb,List.length_append,List.length_append]
      change _ ≤ body s L + extra s L
      unfold extra
      omega

lemma Side.control (hh : Morph s s L h) (hp : Persistent s h) (hs : Stable s h)
    (p : Side s L h r u v) (hu : Inside s u) (hv : Inside s v) :
    Bulk h (body s L) u ∧ v.length ≤ count s L + body s L := by
  obtain ⟨bu,bv⟩ := p.bulk hh hp hs hu hv
  exact ⟨bu,bv.total (fun _ f h' => p.leading hh hp hu hv f h')⟩

lemma select_reverse (q : Fin s → Bool) (x : Word) :
    select q x.reverse = (select q x).reverse := by
  have app (u v : Word) : select q (u ++ v) = select q u ++ select q v := List.flatMap_append
  induction x with
  | nil => rfl
  | cons a x ih =>
    have one : (select q [a]).reverse = select q [a] := by
      unfold select
      by_cases ha : a < s
      · cases he : q ⟨a,ha⟩ <;> simp [ha,he]
      · simp [ha]
    have eq : select q (a :: x) = select q [a] ++ select q x := app [a] x
    rw [List.reverse_cons,app,ih,eq,List.reverse_append,one]

lemma stable_rev (hs : Stable s h) : Stable s (mirror h) := by
  intro q d x hx
  have e := hs q (!d) _ (inside_rev hx)
  unfold mirror
  rw [List.reverse_reverse]
  cases d <;> simpa [Reduction.view,cut,orient,select_reverse] using e

lemma persistent_rev (hp : Persistent s h) : Persistent s (mirror h) := by
  intro a ha
  simpa [mirror] using hp a ha

lemma fit_inside (hx : Inside s x) (hy : Inside s y) (fit : Fit c x y w) :
    Inside s c.u ∧ Inside s c.v ∧ Inside s c.z ∧ Inside s c.t := by
  obtain ⟨_,a,b,ex,ey⟩ := fit
  obtain ⟨ux,ta⟩ := inside_parts hx ex
  obtain ⟨vy,z⟩ := inside_parts hy ey
  have t := (inside_parts ta rfl).1
  exact ⟨(inside_parts ux rfl).1,(inside_parts (inside_parts vy rfl).1 rfl).2,
    by simpa using inside_rev z, by simpa using inside_rev t⟩

lemma context_control (hh : Morph s s L h) (hp : Persistent s h) (hs : Stable s h)
    (p : Reach s L h r c) (hx : Inside s x) (hy : Inside s y) (fit : Fit c x y w) :
    Bulk h (body s L) c.u ∧ c.v.length ≤ count s L + body s L ∧
    Bulk (mirror h) (body s L) c.z ∧ c.t.length ≤ count s L + body s L := by
  obtain ⟨iu,iv,iz,it⟩ := fit_inside hx hy fit
  obtain ⟨left,right⟩ := reach_iff.mp p
  obtain ⟨hu,hv⟩ := left.control hh hp hs iu iv
  exact ⟨hu,hv,right.control (mirror_morph hh) (persistent_rev hp) (stable_rev hs) iz it⟩


/- A common path length is unnecessary. The two inclusions persist at
   every larger exponent, and yield an overlap directly at their maximum. -/

def Aligned (h : Map) (k : ℕ) (u v : Word) :=
  List.IsSuffix (h^[k] u) (h^[k] v)

lemma Aligned.later (hh : Morph s s L h) (e : Aligned h i u v) (hi : i ≤ j) :
    Aligned h j u v := by
  obtain ⟨q,hq⟩ := e
  unfold Aligned
  rw [← Nat.sub_add_cancel hi, Function.iterate_add_apply, Function.iterate_add_apply]
  exact ⟨h^[j-i] q,by rw [← (hh.iter _).app,hq]⟩

lemma aligned_witness (hh : Morph s s L h) (ha : Inside s A) (hb : Inside s B)
    (fit : Fit c (h^[i] A) (h^[j] B) w)
    (left : Aligned h k c.u c.v) (right : Aligned (mirror h) k c.z c.t) :
    ∃ z, Witness h A B z ∧ z.length ≤ L ^ k * (c.u.length + w.length + c.z.length) := by
  obtain ⟨iu,_,iz,_⟩ := fit_inside ((hh.iter i).maps _ ha) ((hh.iter j).maps _ hb) fit
  obtain ⟨hn,a,b,ex,ey⟩ := fit
  have iw := (inside_parts (inside_parts ((hh.iter i).maps _ ha) ex).1 rfl).2
  have hi : Inside s (c.u ++ w ++ c.z.reverse) := by
    intro n hem
    simp only [List.mem_append,List.mem_reverse] at hem
    rcases hem with (h1 | h1) | h1
    · exact iu _ h1
    · exact iw _ h1
    · exact iz _ h1
  obtain ⟨q,hq⟩ := left
  obtain ⟨t,ht⟩ := right
  have rev (x : Word) : (mirror h)^[k] x = (h^[k] x.reverse).reverse := by
    simpa only [List.reverse_reverse] using mirror_pow h k x.reverse
  have ht' := congrArg List.reverse ht
  rw [rev c.z,rev c.t,List.reverse_append,List.reverse_reverse,List.reverse_reverse] at ht'
  have app := (hh.iter k).app
  refine ⟨h^[k] (c.u ++ w ++ c.z.reverse), ⟨?_,k+i,k+j,⟨t.reverse ++ h^[k] a,?_⟩,
    ⟨h^[k] b ++ q,?_⟩⟩,?_⟩
  · apply mt (empty_image_iff (hh.iter k) hi).mp
    simp [hn]
  · rw [Function.iterate_add_apply,ex]
    simp only [app, ← ht',List.append_assoc]
  · rw [Function.iterate_add_apply,ey]
    simp only [app, ← hq,List.append_assoc]
  · simpa only [List.length_append,List.length_reverse] using (hh.iter k).upper _ hi

lemma merge_paths (hh : Morph s s L h) (ha : Inside s A) (hb : Inside s B)
    (fit : Fit c (h^[i] A) (h^[j] B) w)
    (left : Side s L h l c.u c.v) (right : Side s L (mirror h) m c.z c.t) :
    ∃ z, Witness h A B z ∧ z.length ≤ L ^ max l m * (c.u.length + w.length + c.z.length) :=
  aligned_witness hh ha hb fit (left.eventual hh (le_max_left _ _))
    (right.eventual (mirror_morph hh) (le_max_right _ _))


/- Finite saturation of a single stack. A state describes a property of
   a word with a natural-number cost. Only existence and a uniform state
   bound are needed, so the semantic transitions can be chosen classically. -/
namespace Stack

variable {Q : Type} {I : ℕ → Word → Q → Prop} {p q t : Q} {d : ℕ}

def Increasing (I : ℕ → Word → Q → Prop) :=
  ∀ {i j x p}, i ≤ j → I i x p → I j x p

def E (I : ℕ → Word → Q → Prop) (d : ℕ) (p q : Q) :=
  ∀ k x, I k x p → I (k+d) x q

def Push (I : ℕ → Word → Q → Prop) (a : ℕ) (p q : Q) :=
  ∀ k x, I k x p → I (k+1) (x ++ [a]) q

def Pop (I : ℕ → Word → Q → Prop) (a : ℕ) (p q : Q) :=
  ∀ k x, I k (x ++ [a]) p → I (k+1) x q

structure Closed (I : ℕ → Word → Q → Prop) (d : ℕ) : Prop where
  inc : Increasing I
  pos : 0 < d
  close : ∀ p q, E I (2*d+2) p q → E I d p q

lemma E.weaken (e : E I i p q) (inc : Increasing I) (hi : i ≤ j) : E I j p q :=
  fun k x h => inc (Nat.add_le_add_left hi k) (e k x h)

lemma saturation [Fintype Q] (inc : Increasing I) :
    ∃ d ≤ 4 ^ (Fintype.card Q * Fintype.card Q), Closed I d := by
  classical
  let n := Fintype.card Q * Fintype.card Q
  let U := fun r : ℕ => Finset.univ.filter (fun z : Q × Q => E I (4 ^ r) z.1 z.2)
  by_contra fail
  have strict (r : ℕ) (hr : r ≤ n) : U r ⊂ U (r+1) := by
    have le : 2 * 4 ^ r + 2 ≤ 4 ^ (r+1) := by
      have pos : 0 < (4 : ℕ) ^ r := by positivity
      rw [pow_succ]
      omega
    constructor
    · intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hz).2.weaken inc (by omega)⟩
    · intro sub
      apply fail
      refine ⟨4 ^ r,Nat.pow_le_pow_right (by decide) hr,inc,by positivity,?_⟩
      intro p q e
      have hm : (p,q) ∈ U (r+1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.weaken inc le⟩
      exact (Finset.mem_filter.mp (sub hm)).2
  have large (r : ℕ) (hr : r ≤ n+1) : r ≤ (U r).card := by
    induction r with
    | zero => exact Nat.zero_le _
    | succ r ih =>
      exact (ih (by omega)).trans_lt (Finset.card_lt_card (strict r (by omega)))
  have upper : (U (n+1)).card ≤ n := by
    simpa only [n,Fintype.card_prod] using (U (n+1)).card_le_univ
  exact Nat.not_succ_le_self _ ((large _ le_rfl).trans upper)

lemma Closed.refl (hc : Closed I d) (p : Q) : E I d p p :=
  fun _ _ h => hc.inc (Nat.le_add_right _ _) h

lemma Closed.trans (hc : Closed I d) (e : E I d p q) (f : E I d q t) :
    E I d p t := by
  apply hc.close
  intro k x h
  exact hc.inc (by omega) (f _ _ (e k x h))

lemma Closed.wrap (hc : Closed I d) {a : ℕ} {u : Q}
    (e : Push I a p q) (f : E I d q t) (g : Pop I a t u) : E I d p u := by
  apply hc.close
  intro k x h
  exact hc.inc (by omega) (g _ _ (f _ _ (e k x h)))

/-- Read the stack from its bottom. The reversed representation gives
    direct access to the final transition when popping. -/
def Run {Q : Type} (start : Q → Prop) (edge : Q → ℕ → Q → Prop) : Word → Q → Prop
  | [], q => start q
  | a :: x, q => ∃ p, Run start edge x p ∧ edge p a q

def Arc (I : ℕ → Word → Q → Prop) (d : ℕ) (p : Q) (a : ℕ) (q : Q) :=
  ∃ t, Push I a p t ∧ E I d t q

def Read (I : ℕ → Word → Q → Prop) (d : ℕ) (p : Q) (x : Word) (q : Q) :=
  Run (E I d p) (Arc I d) x.reverse q

lemma Read.empty (hc : Closed I d) (p : Q) : Read I d p [] p := hc.refl p

lemma Read.snoc {a : ℕ} :
    Read I d p (x ++ [a]) q ↔ ∃ z, Read I d p x z ∧ Arc I d z a q := by
  simp only [Read,List.reverse_append,List.reverse_singleton,List.singleton_append,Run]

lemma Read.move (hc : Closed I d) (r : Read I d p x q) (e : E I d q t) :
    Read I d p x t := by
  cases x using List.reverseRecOn with
  | nil => exact hc.trans (p := p) (q := q) r e
  | append_singleton x a =>
    obtain ⟨z,rz,u,pu,eu⟩ := Read.snoc.mp r
    exact Read.snoc.mpr ⟨z,rz,u,pu,hc.trans eu e⟩

lemma Read.push (hc : Closed I d) (r : Read I d p x q) (e : Push I l q t) :
    Read I d p (x ++ [l]) t :=
  Read.snoc.mpr ⟨q,r,t,e,hc.refl _⟩

lemma Read.pop (hc : Closed I d) (r : Read I d p (x ++ [l]) q) (e : Pop I l q t) :
    Read I d p x t := by
  obtain ⟨z,rz,u,pu,eu⟩ := Read.snoc.mp r
  exact Read.move hc rz (hc.wrap pu eu e)

lemma Read.sound (hc : Closed I d) (base : I 0 [] p) (r : Read I d p x q) :
    I (d + x.length * (d+1)) x q := by
  induction x using List.reverseRecOn generalizing q with
  | nil =>
    have e : E I d p q := r
    simpa using e _ _ base
  | append_singleton x a ih =>
    obtain ⟨z,rz,u,pu,eu⟩ := Read.snoc.mp r
    have h := eu _ _ (pu _ _ (ih rz))
    refine hc.inc ?_ h
    rw [List.length_append,List.length_singleton,Nat.add_mul,Nat.one_mul]
    omega

end Stack


namespace Stack

abbrev Block (s B : ℕ) := {x : Word // Seed s B x}
abbrev Node (s B : ℕ) := Block s B × Block s B

variable {D d : ℕ}

def code (x : Block s D) (j : Fin D) : Option (Fin s) :=
  x.val[j.val]?.bind fun a => if ha : a < s then some ⟨a,ha⟩ else none

lemma decode (x : Block s D) (j : Fin D) :
    (code x j).map Fin.val = x.val[j.val]? := by
  unfold code
  cases e : x.val[j.val]? with
  | none => rfl
  | some a =>
    have ha := x.property.1 _ (List.mem_of_getElem? e)
    simp [ha]

lemma injective : Function.Injective (code (s := s) (D := D)) := by
  intro x y e
  apply Subtype.ext
  apply List.ext_getElem?'
  intro j hj
  have hd : j < D := hj.trans_le (max_le x.property.2 y.property.2)
  rw [← decode x ⟨j,hd⟩, e, decode]

noncomputable abbrev finiteBlocks (s D : ℕ) : Fintype (Block s D) :=
  Fintype.ofInjective _ injective

def nodes (s D : ℕ) := (s + 1)^D * (s + 1)^D

lemma count_nodes [Fintype (Block s D)] : Fintype.card (Node s D) ≤ nodes s D := by
  have hc : Fintype.card (Block s D) ≤ (s+1)^D := by
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective (code (s := s) (D := D)) injective
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul hc hc

def State (h : Map) (k : ℕ) (x : Word) (p : Node s D) :=
  Fixed h x ∧ Aligned h k (x ++ p.1.val) p.2.val

def empty (s D : ℕ) : Block s D := ⟨[],by simp [Seed,Inside]⟩
def base (s D : ℕ) : Node s D := (empty s D,empty s D)

def Recognized (h : Map) (d : ℕ) (x : Word) (p : Node s D) :=
  Read (State h) d (base s D) x p

lemma state_inc (hh : Morph s s L h) : Increasing (State (s := s) (D := D) h) :=
  by
    intro i j x p hi hm
    exact ⟨hm.1,Aligned.later hh hm.2 hi⟩

lemma Recognized.sound (hc : Closed (State (s := s) (D := D) h) d)
    {p : Node s D} (e : Recognized h d x p) :
    Fixed h x ∧ Aligned h (d + x.length * (d+1)) (x ++ p.1.val) p.2.val :=
  Read.sound hc (p := base s D) ⟨by simp [Fixed],⟨[],rfl⟩⟩ e

lemma seed_parts (hx : Seed s D (x ++ y)) : Seed s D x ∧ Seed s D y := by
  obtain ⟨hi,hl⟩ := hx
  rw [List.length_append] at hl
  obtain ⟨h1,h2⟩ := inside_parts hi rfl
  exact ⟨⟨h1,by omega⟩,⟨h2,by omega⟩⟩

lemma shift_letter (hc : Closed (State (s := s) (D := D) h) d)
    {A B V : Block s D} (ha : h [l] = [l]) (he : A.val = l :: B.val) :
    Recognized h d x (A,V) ↔ Recognized h d (x ++ [l]) (B,V) := by
  constructor
  · intro hx
    refine Read.push hc (q := (A,V)) hx ?_
    intro k y hy
    refine ⟨hy.1.append (by simpa [Fixed] using ha),?_⟩
    have e := (hc.inc (Nat.le_succ k) hy).2
    change Aligned h (k+1) (y ++ A.val) V.val at e
    change Aligned h (k+1) ((y ++ [l]) ++ B.val) V.val
    rw [List.append_assoc, List.singleton_append, ← he]
    exact e
  · intro hx
    refine Read.pop hc (q := (B,V)) hx ?_
    intro k y hy
    refine ⟨hy.1.initialPart ⟨[l],rfl⟩,?_⟩
    have e := (hc.inc (Nat.le_succ k) hy).2
    change Aligned h (k+1) ((y ++ [l]) ++ B.val) V.val at e
    rw [List.append_assoc, List.singleton_append, ← he] at e
    exact e

lemma shift_word (hc : Closed (State (s := s) (D := D) h) d)
    {A B V : Block s D} (fy : Fixed h y) (he : A.val = y ++ B.val) :
    Recognized h d x (A,V) ↔ Recognized h d (x ++ y) (B,V) := by
  induction y generalizing A x with
  | nil =>
    have e : A = B := Subtype.ext he
    rw [e, List.append_nil]
  | cons l y ih =>
    have hw := A.property
    have he' : A.val = [l] ++ (y ++ B.val) := he
    rw [he'] at hw
    let C : Block s D := ⟨y ++ B.val,(seed_parts hw).2⟩
    have e : A.val = l :: C.val := he
    rw [shift_letter hc (B := C) (fy l (by simp)) e,
      ih (A := C) (x := x ++ [l]) (fun i hi => fy i (by simp [hi])) rfl,
      List.append_assoc,List.singleton_append]

lemma rebalance (hc : Closed (State (s := s) (D := D) h) d)
    {A B V : Block s D} (fx : Fixed h x) (fy : Fixed h y) (e : x ++ A.val = y ++ B.val) :
    Recognized h d x (A,V) ↔ Recognized h d y (B,V) := by
  rcases le_total x.length y.length with le | le
  · obtain ⟨t,ht⟩ := prefix_le e le
    have ft := fy.suffix (show List.IsSuffix t y from ⟨x,ht⟩)
    rw [← ht,List.append_assoc] at e
    rw [← ht]
    exact shift_word hc ft (List.append_cancel_left e)
  obtain ⟨t,ht⟩ := prefix_le e.symm le
  have ft := fx.suffix (show List.IsSuffix t x from ⟨y,ht⟩)
  rw [← ht,List.append_assoc] at e
  rw [← ht]
  exact (shift_word hc ft (List.append_cancel_left e.symm)).symm

end Stack

namespace Stack

variable {D d : ℕ}

lemma transfer (hh : Morph s s L h) (hc : Closed (State (s := s) (D := D) h) d)
    {P V F W : Block s D} {η : Word}
    (read : Recognized h d x (P,V)) (fy : Fixed h y)
    (eq : h (y ++ F.val) = (x ++ P.val) ++ α)
    (ev : h W.val = η ++ (V.val ++ α))
    (ha : Seed s D (P.val ++ α)) (hf : Seed s D (h F.val)) (hw : Seed s D (h W.val)) :
    Recognized h d y (F,W) := by
  let A : Block s D := ⟨P.val ++ α, ha⟩
  let B : Block s D := ⟨h F.val, hf⟩
  let T : Block s D := ⟨h W.val, hw⟩
  have move : E (State h) 1 (P,V) (A,T) := by
    intro k z hz
    apply hc.inc (Nat.le_succ k)
    obtain ⟨fx,q,hq⟩ := hz
    change q ++ h^[k] (z ++ P.val) = h^[k] V.val at hq
    refine ⟨fx,h^[k] η ++ q,?_⟩
    change _ ++ h^[k] (z ++ (P.val ++ α)) = h^[k] (h W.val)
    rw [ev,← List.append_assoc z]
    have app := (hh.iter k).app
    rw [app (z ++ P.val),app η,app V.val,← hq]
    simp only [List.append_assoc]
  have r1 : Recognized h d x (A,T) := Read.move hc read (move.weaken hc.inc hc.pos)
  rw [hh.app,fy.image hh,List.append_assoc x] at eq
  have r2 := (rebalance hc (A := A) (B := B) (V := T)
    (Recognized.sound hc read).1 fy eq.symm).mp r1
  have final : E (State h) 1 (B,T) (F,W) := by
    intro k z hz
    refine ⟨hz.1,?_⟩
    change List.IsSuffix (h^[k] (h (z ++ F.val))) (h^[k] (h W.val))
    rw [hh.app,hz.1.image hh]
    exact hz.2
  exact Read.move hc r2 (final.weaken hc.inc hc.pos)

def width (s L : ℕ) := (L+1) * (count s L + body s L)

def Accept (s L : ℕ) (h : Map) (d : ℕ) (u v : Word) :=
  ∃ x : Word, ∃ P V : Block s (width s L), u = x ++ P.val ∧ v = V.val ∧
    P.val.length ≤ body s L ∧ V.val.length ≤ count s L + body s L ∧
    Recognized h d x (P,V)

lemma accepts (hh : Morph s s L h) (hp : Persistent s h) (hs : Stable s h)
    (hc : Closed (State (s := s) (D := width s L) h) d)
    (p : Side s L h r u v) (hu : Inside s u) (hv : Inside s v) :
    Accept s L h d u v := by
  have large : width s L = L * (count s L + body s L) + (count s L + body s L) := by
    rw [width,Nat.add_mul,Nat.one_mul]
  induction p with
  | start =>
    exact ⟨[],empty _ _,empty _ _,rfl,rfl,Nat.zero_le _,Nat.zero_le _,Read.empty hc _⟩
  | @more r u v a b α p e ih =>
    obtain ⟨iu,iv⟩ := e.inside hh hu hv
    obtain ⟨x,P,V,eu,ev,lp,_,rd⟩ := ih iu iv
    obtain ⟨⟨y,z,ea,fy,lz⟩,lb⟩ := (Side.more p e).control hh hp hs hu hv
    have iz := (inside_parts hu ea).2
    let F : Block s (width s L) := ⟨z,iz,by omega⟩
    let W : Block s (width s L) := ⟨b,hv,by omega⟩
    refine ⟨y,F,W,ea,rfl,lz,lb,?_⟩
    obtain ⟨la,eq,_,η,eq',_⟩ := e
    rw [ea,eu] at eq
    rw [ev] at eq'
    apply transfer hh hc rd fy eq eq'
    · have ia := (inside_parts (hh.maps _ hu) (show h a = u ++ α by rw [ea,eu,eq])).2
      exact ⟨by
        intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · exact P.property.1 i hi
        · exact ia i hi, by rw [List.length_append]; omega⟩
    · have hl := (hh.upper z iz).trans
        (Nat.mul_le_mul_left L (show z.length ≤ count s L + body s L by omega))
      exact ⟨hh.maps _ iz,hl.trans (by omega)⟩
    · have hl := (hh.upper b hv).trans (Nat.mul_le_mul_left L lb)
      exact ⟨hh.maps _ hv,hl.trans (by omega)⟩

end Stack


namespace Stack

def cap (n : ℕ) := 4 ^ (nodes n (width n n) * nodes n (width n n))

lemma width_le {n : ℕ} (hs : s ≤ n) (hl : L ≤ n) : width s L ≤ width n n := by
  unfold width body limit gap extra count
  gcongr

lemma node_le {n : ℕ} (hs : s ≤ n) (hl : L ≤ n) :
    nodes s (width s L) ≤ nodes n (width n n) := by
  have hw := width_le hs hl
  have h1 : (s+1)^(width s L) ≤ (n+1)^(width n n) :=
    (Nat.pow_le_pow_left (Nat.succ_le_succ hs) _).trans (Nat.pow_le_pow_right (by omega) hw)
  exact Nat.mul_le_mul h1 h1

lemma choose_cost {n : ℕ} (hs : s ≤ n) (hl : L ≤ n) (hh : Morph s s L h) :
    ∃ d ≤ cap n, Closed (State (s := s) (D := width s L) h) d := by
  let _ := finiteBlocks s (width s L)
  obtain ⟨d,le,hd⟩ := saturation (I := State (s := s) (D := width s L) h) (state_inc (D := width s L) hh)
  have hq := count_nodes.trans (node_le hs hl)
  exact ⟨d,le.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hq hq)),hd⟩

/-- The final language test uses ordinary finite automata only. Their
    states have fixed encodings, but their transition tables are arbitrary.
    No connection between the two iteration exponents is imposed. -/
def RegularOn (Q : Type) (P : Word → Prop) :=
  ∃ (initial : Q → Prop) (edge : Q → ℕ → Q → Prop) (q : Q),
    ∀ x, P x ↔ Run initial edge x.reverse q

def Hit (s L : ℕ) (h : Map) (A B : Word) (p q : Node s (width s L))
    (left right : Word → Prop) (x y w : Word) :=
  left x ∧ right y ∧
    ∃ i j : ℕ, Fit ⟨x ++ p.1.val,p.2.val,y ++ q.1.val,q.2.val⟩ (h^[i] A) (h^[j] B) w

def Demand (n s L : ℕ) (h : Map) (A B : Word) (p q : Node s (width s L))
    (left right : Word → Prop) (x y w : Word) :=
  (w.length ≤ n ∨ Simple s L h w) ∧ Hit s L h A B p q left right x y w

def RegularBound (F : ℕ → ℕ) :=
  ∀ n s L, s ≤ n → L ≤ n → ∀ h : Map, Morph s s L h → Stable s h → ¬ Split s L h →
    Persistent s h → ∀ A B, Seed s n A → Seed s n B →
    ∀ (p q : Node s (width s L)) (left right : Word → Prop),
      RegularOn (Node s (width s L)) left → RegularOn (Node s (width s L)) right →
      (∀ x, left x → Fixed h x) → (∀ y, right y → Fixed (mirror h) y) →
      (∃ x y w, Demand n s L h A B p q left right x y w) →
      ∃ x y w, Hit s L h A B p q left right x y w ∧
        x.length ≤ F n ∧ y.length ≤ F n ∧ w.length ≤ F n

def depthBound (n b : ℕ) := cap n + b * (cap n + 1)

def finalBound (n b : ℕ) := n ^ depthBound n b * (3*b + 2*width n n)

lemma regular_to_normal {F : ℕ → ℕ} (hf : RegularBound F) :
    NormalBound (fun n => finalBound n (F n)) := by
  intro n s L hs hl g hg stable ns hp A B ha hb w hw
  obtain ⟨r,z,short,c,path,i,j,fit⟩ := terminal_of_witness hg ns ha hb hw
  obtain ⟨iu,iv,iz,it⟩ := fit_inside ((hg.iter i).maps _ ha.1) ((hg.iter j).maps _ hb.1) fit
  obtain ⟨pl,pr⟩ := reach_iff.mp path
  obtain ⟨d,hd,dc⟩ := choose_cost hs hl hg
  obtain ⟨e,he,ec⟩ := choose_cost hs hl (mirror_morph hg)
  obtain ⟨x,P,V,eu,ev,_,_,rx⟩ := accepts hg hp stable dc pl iu iv
  obtain ⟨y,Q,T,ez,et,_,_,ry⟩ := accepts (mirror_morph hg) (persistent_rev hp)
    (stable_rev stable) ec pr iz it
  let left := fun a => Recognized g d a (P,V)
  let right := fun b => Recognized (mirror g) e b (Q,T)
  have lreg : RegularOn (Node s (width s L)) left :=
    ⟨E (State g) d (base _ _),Arc (State g) d,(P,V),fun _ => Iff.rfl⟩
  have rreg : RegularOn (Node s (width s L)) right :=
    ⟨E (State (mirror g)) e (base _ _),Arc (State (mirror g)) e,(Q,T),fun _ => Iff.rfl⟩
  have demand : Demand n s L g A B (P,V) (Q,T) left right x y z := by
    refine ⟨short,rx,ry,i,j,?_⟩
    have ec' : c = ⟨x ++ P.val,V.val,y ++ Q.val,T.val⟩ := by
      rw [← eu,← ev,← ez,← et]
    exact ec' ▸ fit
  obtain ⟨u,v,w',⟨ru,rv,k,l,hfit⟩,lu,lv,lw⟩ :=
    hf n s L hs hl g hg stable ns hp A B ha hb (P,V) (Q,T) left right lreg rreg
      (fun _ f => (Recognized.sound dc f).1) (fun _ f => (Recognized.sound ec f).1)
      ⟨x,y,z,demand⟩
  have dl : d + u.length * (d+1) ≤ depthBound n (F n) :=
    Nat.add_le_add hd (Nat.mul_le_mul lu (Nat.succ_le_succ hd))
  have dr : e + v.length * (e+1) ≤ depthBound n (F n) :=
    Nat.add_le_add he (Nat.mul_le_mul lv (Nat.succ_le_succ he))
  obtain ⟨t,ht,lt⟩ := aligned_witness hg ha.1 hb.1 hfit
    (Aligned.later hg (Recognized.sound dc ru).2 dl)
    (Aligned.later (mirror_morph hg) (Recognized.sound ec rv).2 dr)
  refine ⟨t,ht,lt.trans (Nat.mul_le_mul (Nat.pow_le_pow_left hl _) ?_)⟩
  have lP := P.property.2.trans (width_le hs hl)
  have lQ := Q.property.2.trans (width_le hs hl)
  change (u ++ P.val).length + w'.length + (v ++ Q.val).length ≤ 3 * F n + 2 * width n n
  rw [List.length_append,List.length_append]
  omega

open Primrec in
lemma pr_width : Primrec (fun n => width n n) := by
  have sq : Primrec (fun n : ℕ => n * n) := nat_mul.comp .id .id
  have cn : Primrec (fun n => count n n) := nat_mul.comp sq sq
  have gp : Primrec (fun n => gap n n) := nat_add.comp .id cn
  have ex : Primrec (fun n => extra n n) := nat_add.comp .id (nat_mul.comp (const 2) cn)
  have bd : Primrec (fun n => body n n) := nat_mul.comp (succ.comp gp) (succ.comp ex)
  exact nat_mul.comp succ (nat_add.comp cn bd)

open Primrec in
lemma pr_cap : Primrec cap := by
  have p : Primrec₂ (fun x y : ℕ => x ^ y) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have a := p.comp succ pr_width
  have b := nat_mul.comp a a
  exact p.comp (const 4) (nat_mul.comp b b)

open Primrec in
lemma pr_final : Primrec₂ finalBound := by
  have p : Primrec₂ (fun x y : ℕ => x ^ y) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have dep : Primrec₂ depthBound := nat_add.comp (pr_cap.comp fst)
    (nat_mul.comp snd (succ.comp (pr_cap.comp fst)))
  exact nat_mul.comp (p.comp fst dep)
    (nat_add.comp (nat_mul.comp (const 3) snd) (nat_mul.comp (const 2) (pr_width.comp fst)))

lemma of_regular (h : ∃ F : ℕ → ℕ, Computable F ∧ RegularBound F) :
    ComputablePred HasOverlap := by
  obtain ⟨F,hf,hb⟩ := h
  exact of_normal ⟨_,pr_final.to_comp.comp Computable.id hf,regular_to_normal hb⟩

namespace Window

variable {Q R : Type}

/-- A transition table for whole words. Allowing epsilon moves means the
    value at the empty word only needs to act as an identity on the range. -/
structure Chart (Q : Type) where
  path : Word → Q → Q → Prop
  join : ∀ x y p q, path (x ++ y) p q ↔ ∃ r, path x p r ∧ path y r q

def Reads (Q : Type) (P : Word → Prop) :=
  ∃ (M : Chart Q) (I J : Q → Prop), ∀ x, P x ↔ ∃ i j, I i ∧ M.path x i j ∧ J j

lemma run_path (e : Q → ℕ → Q → Prop) (I : Q → Prop) (x y : Word) (q : Q) :
    Run I e (x ++ y) q ↔ ∃ r, Run I e y r ∧ Run (· = r) e x q := by
  induction x generalizing q with
  | nil => simp [Run]
  | cons a x ih =>
    simp only [List.cons_append, Run, ih]
    constructor
    · rintro ⟨p,⟨r,h1,h2⟩,h3⟩
      exact ⟨r,h1,p,h2,h3⟩
    · rintro ⟨r,h1,p,h2,h3⟩
      exact ⟨p,⟨r,h1,h2⟩,h3⟩

lemma regular {P : Word → Prop} (hp : RegularOn Q P) : Reads Q P := by
  obtain ⟨I,e,q,he⟩ := hp
  let M : Chart Q := ⟨fun x i j => Run (· = i) e x.reverse j, by
    intro x y i j
    rw [List.reverse_append,run_path]⟩
  refine ⟨M,I,(· = q),fun x => ?_⟩
  rw [he]
  have eq := run_path e I x.reverse [] q
  simp only [List.append_nil,Run] at eq
  rw [eq]
  exact ⟨fun ⟨i,h1,h2⟩ => ⟨i,q,h1,h2,rfl⟩,by rintro ⟨i,_,h1,h2,rfl⟩; exact ⟨i,h1,h2⟩⟩

def glue (M : Chart Q) (N : Chart R) (J : Q → Prop) (I : R → Prop) (w : Word) :
    Q ⊕ R → Q ⊕ R → Prop
  | .inl p, .inl q => M.path w p q
  | .inr p, .inr q => N.path w p q
  | .inr _, .inl _ => False
  | .inl p, .inr q =>
    ∃ x y i j, w = x ++ y ∧ M.path x p i ∧ J i ∧ I j ∧ N.path y j q

lemma glued (M : Chart Q) (N : Chart R) (J : Q → Prop) (I : R → Prop) :
    ∀ x y p q, glue M N J I (x ++ y) p q ↔ ∃ r, glue M N J I x p r ∧ glue M N J I y r q := by
  intro x y p q
  cases p <;> cases q <;> simp only [Sum.exists,glue,false_and,and_false,
    exists_false,or_false,false_or,M.join,N.join]
  constructor
  · rintro ⟨u,v,i,j,e,hu,hi,hj,hv⟩
    rcases le_total x.length u.length with h | h
    · obtain ⟨t,rfl⟩ := prefix_le e h
      rw [List.append_assoc] at e
      have ey := List.append_cancel_left e
      obtain ⟨r,hr,ht⟩ := (M.join _ _ _ _).mp hu
      exact Or.inl ⟨r,hr,t,v,i,j,ey,ht,hi,hj,hv⟩
    · obtain ⟨t,rfl⟩ := prefix_le e.symm h
      rw [List.append_assoc] at e
      rw [← List.append_cancel_left e] at hv
      obtain ⟨r,ht,hr⟩ := (N.join _ _ _ _).mp hv
      exact Or.inr ⟨r,⟨u,t,i,j,rfl,hu,hi,hj,ht⟩,hr⟩
  · rintro (⟨r,hx,u,v,i,j,rfl,hu,hi,hj,hv⟩ | ⟨r,⟨u,v,i,j,rfl,hu,hi,hj,hv⟩,hy⟩)
    · exact ⟨x ++ u,v,i,j,(List.append_assoc ..).symm,(M.join ..).mpr ⟨r,hx,hu⟩,hi,hj,hv⟩
    · exact ⟨u,v ++ y,i,j,List.append_assoc ..,hu,hi,hj,(N.join ..).mpr ⟨r,hv,hy⟩⟩

def Cat (P S : Word → Prop) (w : Word) := ∃ x y, w = x ++ y ∧ P x ∧ S y

lemma cat {P S : Word → Prop} (hp : Reads Q P) (hs : Reads R S) : Reads (Q ⊕ R) (Cat P S) := by
  obtain ⟨M,A,B,hM⟩ := hp
  obtain ⟨N,C,D,hN⟩ := hs
  refine ⟨⟨glue M N B C,glued M N B C⟩,Sum.elim A (fun _ => False),
    Sum.elim (fun _ => False) D,fun w => ?_⟩
  constructor
  · rintro ⟨x,y,e,hx,hy⟩
    obtain ⟨a,b,ha,hm,hb⟩ := (hM x).mp hx
    obtain ⟨c,d,hc,hn,hd⟩ := (hN y).mp hy
    exact ⟨.inl a,.inr d,ha,⟨x,y,b,c,e,hm,hb,hc,hn⟩,hd⟩
  · rintro ⟨a|a,b|b,ha,h,hb⟩
    · exact False.elim hb
    · obtain ⟨x,y,i,j,e,hx,hi,hj,hy⟩ := h
      exact ⟨x,y,e,(hM x).mpr ⟨a,i,ha,hx,hi⟩,(hN y).mpr ⟨j,b,hj,hy,hb⟩⟩
    · exact False.elim ha
    · exact False.elim ha

lemma literal (v : Word) : Reads (Fin (v.length+1)) (· = v) := by
  let M : Chart (Fin (v.length+1)) := ⟨fun x i j => v.drop i.val = x ++ v.drop j.val, by
    intro x y i j
    constructor
    · intro h
      have le := congrArg List.length h
      simp only [List.length_append,List.length_drop] at le
      refine ⟨⟨i.val + x.length,by omega⟩,?_,?_⟩
      · simp only [← List.drop_drop,h,List.append_assoc,List.drop_left]
      · simp only [← List.drop_drop,h,List.append_assoc,List.drop_left]
    · rintro ⟨k,hk,he⟩
      rw [hk,he,List.append_assoc]⟩
  refine ⟨M,(· = 0),(· = Fin.last v.length),fun x => ?_⟩
  simp [M,eq_comm]

lemma anything : Reads Unit (fun _ => True) :=
  ⟨⟨fun _ _ _ => True,by simp⟩,fun _ => True,fun _ => True,by simp⟩

def observation (M : Chart Q) (s : ℕ) (h : Map) (i : ℕ) (a : Fin s) (p q : Q) :=
  M.path (h^[i] [a.val]) p q

lemma same (M : Chart Q) (hh : Morph s s L h)
    (e : observation M s h i = observation M s h j) (ix : Inside s x) :
    M.path (h^[i] x) = M.path (h^[j] x) := by
  induction x with
  | nil => rw [(hh.iter i).nil,(hh.iter j).nil]
  | cons a x ih =>
    have ha := ix a (by simp)
    have ea := congrFun e ⟨a,ha⟩
    change M.path (h^[i] [a]) = M.path (h^[j] [a]) at ea
    funext p q
    apply propext
    change M.path (h^[i] ([a] ++ x)) p q ↔ M.path (h^[j] ([a] ++ x)) p q
    rw [(hh.iter i).app,(hh.iter j).app,M.join,M.join,ea,ih (fun l hl => ix l (by simp [hl]))]

def states (s r : ℕ) := ((2 ^ r) ^ r) ^ s

lemma realize [Fintype Q] {P : Word → Prop} (hp : Reads Q P) (hh : Morph s s L h)
    (ha : Inside s A) (hit : P (h^[i] A)) : ∃ k < states s (Fintype.card Q), P (h^[k] A) := by
  classical
  obtain ⟨M,I,J,e⟩ := hp
  have step (i j : ℕ) (eq : observation M s h i = observation M s h j) :
      observation M s h (i+1) = observation M s h (j+1) := by
    funext a
    exact same M hh (i := i) (j := j) (x := h [a.val]) eq (hh.maps [a.val] (by simp [Inside]))
  obtain ⟨k,hk,ek⟩ := finite_orbit (observation M s h) step i
  refine ⟨k,by simpa [states,Fintype.card_fun] using hk,?_⟩
  rw [e,same M hh ek ha]
  exact (e _).mp hit

end Window

namespace Window

def room (n b : ℕ) := nodes n (width n n) + (2 * width n n + b + 1 + 1)

def small (n b : ℕ) := b + (n+1) ^ states n (room n b) * n

lemma shrink {n b : ℕ} (hs : s ≤ n) (hl : L ≤ n) (hh : Morph s s L h)
    (ha : Seed s n A) {P : Word → Prop} (hp : RegularOn (Node s (width s L)) P)
    (hw : w.length ≤ 2 * width n n + b) (hx : P x) (e : h^[i] A = x ++ w ++ a) :
    ∃ y, P y ∧ y.length ≤ small n b ∧ ∃ k : ℕ, ∃ z, h^[k] A = y ++ w ++ z := by
  let _ := finiteBlocks s (width s L)
  have read := cat (regular hp) (cat (literal w) anything)
  obtain ⟨k,hk,y,t,eq,hy,v,z,et,ev,_⟩ :=
    realize read hh ha.1 (i := i) ⟨x,w ++ a,by rw [e,List.append_assoc],hx,w,a,rfl,rfl,trivial⟩
  subst t v
  have num : k < states n (room n b) := by
    apply lt_of_lt_of_le hk
    have hq := count_nodes.trans (node_le hs hl)
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
    have le : Fintype.card (Node s (width s L)) + (w.length + 1 + 1) ≤ room n b := by
      unfold room
      omega
    unfold states
    exact (Nat.pow_le_pow_left ((Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2) le)
      _).trans (Nat.pow_le_pow_right (by positivity) le)) _).trans (Nat.pow_le_pow_right (by positivity) hs)
  refine ⟨y,hy,?_,k,z,by simp only [eq,List.append_assoc]⟩
  have len := ((hh.iter k).seed ha).2
  rw [eq] at len
  simp only [List.length_append] at len
  have lp : L ^ k ≤ (n+1) ^ states n (room n b) :=
    (Nat.pow_le_pow_left (show L ≤ n+1 by omega) _).trans (Nat.pow_le_pow_right (by omega) num.le)
  exact (show y.length ≤ L ^ k * n by omega).trans
    ((Nat.mul_le_mul_right n lp).trans (Nat.le_add_left _ _))

def MiddleBound (F : ℕ → ℕ) :=
  ∀ n s L, s ≤ n → L ≤ n → ∀ h : Map, Morph s s L h → Stable s h → ¬ Split s L h →
    Persistent s h → ∀ A B, Seed s n A → Seed s n B →
    ∀ (p q : Node s (width s L)) (left right : Word → Prop),
      RegularOn (Node s (width s L)) left → RegularOn (Node s (width s L)) right →
      (∀ x, left x → Fixed h x) → (∀ y, right y → Fixed (mirror h) y) →
      (∃ x y w, Demand n s L h A B p q left right x y w) →
      ∃ x y w, Hit s L h A B p q left right x y w ∧ w.length ≤ F n

lemma shorten {F : ℕ → ℕ} (hf : MiddleBound F) : RegularBound (fun n => small n (F n)) := by
  intro n s L hs hl h hh st ns hp A B ha hb p q left right pl pr fl fr hit
  obtain ⟨x,y,w,⟨hx,hy,i,j,ne,a,b,ea,eb⟩,lw⟩ :=
    hf n s L hs hl h hh st ns hp A B ha hb p q left right pl pr fl fr hit
  have lim (t : Block s (width s L)) := t.property.2.trans (width_le hs hl)
  obtain ⟨x',px,lx,i',a',ea'⟩ := shrink hs hl hh ha pl (x := x) (i := i)
    (w := p.1.val ++ w ++ q.2.val.reverse) (a := a) (b := F n)
    (by simp only [List.length_append,List.length_reverse]; have := lim p.1; have := lim q.2; omega)
    hx (by simp only [ea,List.append_assoc])
  have rb : Seed s n B.reverse := ⟨inside_rev hb.1,by simpa using hb.2⟩
  obtain ⟨y',py,ly,j',b',eb'⟩ := shrink hs hl (mirror_morph hh) rb pr (x := y) (i := j)
    (w := q.1.val ++ w.reverse ++ p.2.val.reverse) (a := b.reverse) (b := F n)
    (by simp only [List.length_append,List.length_reverse]; have := lim q.1; have := lim p.2; omega)
    hy (by simp only [mirror_pow,eb,List.reverse_append,List.reverse_reverse,List.append_assoc])
  rw [mirror_pow] at eb'
  have back := congrArg List.reverse eb'
  simp only [List.reverse_reverse,List.reverse_append] at back
  refine ⟨x',y',w,⟨px,py,i',j',ne,a',b'.reverse,?_,?_⟩,lx,ly,lw.trans (Nat.le_add_right ..)⟩
  · simp only [ea',List.append_assoc]
  · simp only [back,List.append_assoc,List.reverse_append]

open Primrec in
lemma pr_small_bound : Primrec₂ small := by
  have p : Primrec₂ (fun x y : ℕ => x ^ y) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have a := p.comp succ pr_width
  have r : Primrec₂ room := nat_add.comp ((nat_mul.comp a a).comp fst)
    (succ.comp (succ.comp (nat_add.comp (nat_mul.comp (const 2) (pr_width.comp fst)) snd)))
  have t := p.comp (p.comp (p.comp (const 2) r) r) fst
  exact nat_add.comp snd (nat_mul.comp (p.comp (succ.comp fst) t) fst)

lemma of_middle (h : ∃ F : ℕ → ℕ, Computable F ∧ MiddleBound F) :
    ComputablePred HasOverlap := by
  obtain ⟨F,hf,hb⟩ := h
  exact of_regular ⟨_,pr_small_bound.to_comp.comp Computable.id hf,shorten hb⟩

end Window

namespace Window

/-- Locate the letter block covering an arbitrary position. -/
lemma cover (hh : Morph s s L h) (hx : Inside s x) (hi : i < (h x).length) :
    ∃ u l v, x = u ++ [l] ++ v ∧ l < s ∧
      (h u).length ≤ i ∧ i < (h u).length + (h [l]).length := by
  induction x generalizing i with
  | nil => simp [hh.nil] at hi
  | cons a x ih =>
    by_cases e : i < (h [a]).length
    · exact ⟨[],a,x,rfl,hx a (by simp),by simp [hh.nil],by simpa [hh.nil] using e⟩
    rw [cons_image hh,List.length_append] at hi
    obtain ⟨u,l,v,eq,hl,h1,h2⟩ := ih (fun b hb => hx b (by simp [hb]))
      (i := i - (h [a]).length) (by omega)
    exact ⟨a :: u,l,v,by simp [eq],hl,by rw [cons_image hh,List.length_append]; omega,
      by rw [cons_image hh,List.length_append]; omega⟩

lemma block_inside (ex : MatchAt h x i w) {b : Word}
    (eq : h x = a ++ b ++ z) (lo : i ≤ a.length)
    (hi : a.length + b.length ≤ i + w.length) :
    ∃ p q, w = p ++ b ++ q := by
  obtain ⟨u,v,e,rfl⟩ := ex
  have f := e.trans eq
  rw [List.append_assoc,List.append_assoc a] at f
  obtain ⟨p,rfl⟩ := prefix_le f lo
  rw [List.append_assoc] at f
  have g := List.append_cancel_left f
  rw [← List.append_assoc] at g
  rw [List.length_append] at hi
  obtain ⟨q,hq⟩ := prefix_le g.symm (by rw [List.length_append]; omega)
  exact ⟨p,q,hq.symm⟩

lemma fixed_boundary (hh : Morph s s L h) (hp : Persistent s h)
    (hx : Inside s x) (ex : MatchAt h x i w) (fw : Fixed h w) (len : 2 * L < w.length) :
    Boundary h x (i+L) := by
  obtain ⟨u,l,v,e,hl,h1,h2⟩ := cover hh hx (i := i+L) (by have := ex.bound; omega)
  have lu := (hh.letter hl).2.2
  have eq : h x = h u ++ h [l] ++ h v := by rw [e,hh.app,hh.app]
  obtain ⟨p,q,f⟩ := block_inside ex eq (by omega) (by omega)
  have fix := fw l (by rw [f]; simp [hp l hl])
  rw [fix,List.length_singleton] at h2
  exact ⟨u,[l] ++ v,by rw [← List.append_assoc,e],by omega⟩

lemma tight (hh : Morph s s L h) (hp : Persistent s h) (sep : Separate s h w) :
    Tight h (2*L) w := by
  obtain ⟨x,y,i,j,hx,hy,ex,ey,uncut⟩ := sep
  intro a b c eq fb
  by_contra! len
  have mid {X : Word} {k : ℕ} (e : MatchAt h X k w) : MatchAt h X (k+a.length) b := by
    obtain ⟨u,v,f,rfl⟩ := e
    exact ⟨u ++ a,c ++ v,by simp only [eq,List.append_assoc] at f ⊢; exact f,List.length_append⟩
  have pos : 0 < L := by
    obtain ⟨_,l,_,_,hl,_⟩ := cover hh hx (i := i) (by
      have := ex.bound
      rw [eq] at this
      simp only [List.length_append] at this
      omega)
    exact (hh.letter hl).2.1.trans_le (hh.letter hl).2.2
  apply uncut (a.length + L) (by omega) (by rw [eq]; simp only [List.length_append]; omega)
  rw [← Nat.add_assoc,← Nat.add_assoc]
  exact ⟨fixed_boundary hh hp hx (mid ex) fb len,fixed_boundary hh hp hy (mid ey) fb len⟩

end Window

namespace Window

variable {p : Word}

/-- A path follows the cyclic word p from phase i to phase j. In particular
    the initial phase and the path length determine every letter. -/
def Travels (p x : Word) (i j : Fin p.length) : Prop :=
  (i.val + x.length) % p.length = j.val ∧
    ∀ k < x.length, x[k]? = p[(i.val + k) % p.length]?

def cycle (p : Word) : Chart (Fin p.length) where
  path := Travels p
  join := by
    intro x y i j
    have pos : 0 < p.length := Nat.zero_lt_of_lt i.isLt
    have shift (k : ℕ) : ((i.val + x.length) % p.length + k) % p.length =
        (i.val + (x.length + k)) % p.length := by
      rw [Nat.mod_add_mod,Nat.add_assoc]
    constructor
    · rintro ⟨e,f⟩
      rw [List.length_append] at e
      refine ⟨⟨(i.val+x.length)%p.length,Nat.mod_lt _ pos⟩,⟨rfl,fun k hk => ?_⟩,?_,fun k hk => ?_⟩
      · rw [← f k (by rw [List.length_append];omega),List.getElem?_append_left hk]
      · exact (shift _).trans e
      · change _ = p[((i.val + x.length) % p.length + k) % p.length]?
        rw [shift,← f _ (by rw [List.length_append];omega),List.getElem?_append_right (by omega),
          Nat.add_sub_cancel_left]
    · rintro ⟨r,⟨e,f⟩,g,h⟩
      constructor
      · rw [List.length_append,← shift,e,g]
      · intro k hk
        rw [List.length_append] at hk
        by_cases l : k < x.length
        · rw [List.getElem?_append_left l,f k l]
        · rw [List.getElem?_append_right (by omega),h _ (by omega),← e,shift,
            Nat.add_sub_of_le (by omega)]

lemma deterministic_word {i j : Fin p.length}
    (ex : (cycle p).path x i j) (ey : (cycle p).path y i j) (le : x.length = y.length) :
    x = y := by
  apply List.ext_getElem?'
  intro k hk
  exact (ex.2 k (by omega)).trans (ey.2 k (by omega)).symm

lemma per_path (hp : x.HasPeriod k) (hk : 0 < k) (le : k ≤ x.length) :
    ∃ i j, (cycle (x.take k)).path x i j := by
  have len : (x.take k).length = k := by rw [List.length_take,min_eq_left le]
  refine ⟨⟨0,by omega⟩,⟨x.length % k,by rw [len]; exact Nat.mod_lt _ hk⟩,?_,?_⟩
  · simp [len]
  · intro t ht
    simp only [Nat.zero_add,len,List.getElem?_take,Nat.mod_lt t hk,if_true]
    exact (hp.getElem?_mod _ _ _ ht).symm

def potential (g : Map) (p : Word) (i : Fin p.length) : ℤ :=
  (p.length : ℤ) * (g (p.take i.val)).length - ((g p).length : ℤ) * i.val

/-- The discrepancy between image length and the average slope over one
    turn telescopes. This works even if p is a proper power. -/
lemma slope {g : Map} (hg : Morph s s L g) {i j : Fin p.length}
    (e : (cycle p).path x i j) :
    (p.length : ℤ) * (g x).length - ((g p).length : ℤ) * x.length =
      potential g p j - potential g p i := by
  induction x generalizing i with
  | nil =>
    have eq : i = j := Fin.ext (by simpa [Nat.mod_eq_of_lt i.isLt] using e.1)
    simp [eq,hg.nil]
  | cons a x ih =>
    obtain ⟨r,ha,hx⟩ := ((cycle p).join [a] x i j).mp e
    have ea := ha.2 0 (by simp)
    simp only [List.getElem?_cons_zero,Nat.add_zero,Nat.mod_eq_of_lt i.isLt] at ea
    have add : p.take (i.val+1) = p.take i.val ++ [a] := by
      rw [List.take_add_one,← ea]
      rfl
    have er : (i.val+1) % p.length = r.val := ha.1
    have first : (p.length : ℤ) * (g [a]).length - (g p).length =
        potential g p r - potential g p i := by
      unfold potential
      rcases lt_or_eq_of_le (show i.val + 1 ≤ p.length from i.isLt) with lt|eq
      · rw [Nat.mod_eq_of_lt lt] at er
        rw [← er,add,hg.app,List.length_append]
        push_cast
        ring
      · rw [eq,Nat.mod_self] at er
        rw [eq,List.take_length] at add
        rw [← er,List.take_zero,hg.nil,List.length_nil]
        have hlen := congrArg (fun z => (g z).length) add
        simp only [hg.app,List.length_append] at hlen
        have cast : (i.val : ℤ) + 1 = p.length := by omega
        rw [hlen,← cast]
        push_cast
        ring
    rw [cons_image hg,List.length_append,List.length_cons]
    push_cast
    linear_combination first + ih hx

def mass (g : Map) (x : Word) : ℤ := ((g x).length : ℤ) - x.length

lemma mass_app {g : Map} (hg : Morph s s L g) (x y : Word) :
    mass g (x ++ y) = mass g x + mass g y := by
  simp only [mass,hg.app,List.length_append,Nat.cast_add]
  ring

lemma mass_scale {g : Map} (hg : Morph s s L g) {i j : Fin p.length}
    (e : (cycle p).path x i j) (f : (cycle p).path (g x) i j) :
    (p.length : ℤ) * mass g (g x) = ((g p).length : ℤ) * mass g x := by
  unfold mass
  linear_combination slope hg f - slope hg e

lemma mass_unique {g : Map} (hg : Morph s s L g) {i j : Fin p.length}
    (e : (cycle p).path x i j) (f : (cycle p).path y i j)
    (inc : p.length < (g p).length) (eq : mass g x = mass g y) : x = y := by
  apply deterministic_word e f
  have h : (((g p).length : ℤ) - p.length) * ((x.length : ℤ) - y.length) = 0 := by
    unfold mass at eq
    linear_combination slope hg f - slope hg e + (p.length : ℤ) * eq
  rcases mul_eq_zero.mp h with he|he <;> omega

end Window

namespace Window

lemma cross (hh : Morph s s L h) (hx : Inside s x) (e : h x = u ++ v) (nv : v ≠ []) :
    ∃ a l b y z, x = a ++ [l] ++ b ∧ l < s ∧ h [l] = y ++ z ∧
      u = h a ++ y ∧ v = z ++ h b ∧ z ≠ [] := by
  obtain ⟨a,l,b,f,hl,lo,hi⟩ := cover hh hx (i := u.length)
    (by rw [e,List.length_append]; have := List.length_pos_of_ne_nil nv; omega)
  rw [f,hh.app,hh.app] at e
  rw [List.append_assoc] at e
  obtain ⟨y,ey⟩ := prefix_le e lo
  rw [← ey,List.append_assoc] at e
  have eq := List.append_cancel_left e
  rw [← ey,List.length_append] at hi
  obtain ⟨z,ez⟩ := prefix_le eq.symm (by omega)
  rw [← ez,List.append_assoc] at eq
  refine ⟨a,l,b,y,z,f,hl,ez.symm,ey.symm,(List.append_cancel_left eq).symm,?_⟩
  intro hnil
  rw [hnil,List.append_nil] at ez
  rw [← ez] at hi
  omega

lemma two_cuts (hh : Morph s s L h) (hx : Inside s x) (e : h x = u ++ w ++ v)
    (big : 2 * L < w.length) :
    ∃ a l b r c y z t d, x = a ++ [l] ++ b ++ [r] ++ c ∧ l < s ∧ r < s ∧
      h [l] = y ++ z ∧ h [r] = t ++ d ∧ u = h a ++ y ∧
      w = z ++ h b ++ t ∧ v = d ++ h c ∧ z ≠ [] ∧ t ≠ [] := by
  rw [List.append_assoc] at e
  obtain ⟨a,l,b,y,z,f,hl,el,eu,ev,nz⟩ := cross hh hx e (by
    intro hn; have := congrArg List.length hn; simp only [List.length_append,List.length_nil] at this; omega)
  have le := (hh.letter hl).2.2
  rw [el,List.length_append] at le
  obtain ⟨m,em⟩ := prefix_le ev.symm (by omega)
  rw [← em,List.append_assoc] at ev
  have eb := (List.append_cancel_left ev).symm
  have ib := (inside_parts hx f).2
  have nm : m.reverse ≠ [] := by
    rw [← em,List.length_append] at big
    intro hn
    have eq := congrArg List.length hn
    rw [List.length_reverse,List.length_nil] at eq
    omega
  have rev : mirror h b.reverse = v.reverse ++ m.reverse := by simp [mirror,eb]
  obtain ⟨c,r,B,d,t,g,hr,er,ev',em',nt⟩ := cross (mirror_morph hh) (inside_rev ib) rev nm
  have g' := congrArg List.reverse g
  have er' := congrArg List.reverse er
  have ev'' := congrArg List.reverse ev'
  have em'' := congrArg List.reverse em'
  simp only [mirror,List.reverse_reverse,List.reverse_append,List.reverse_singleton] at g' er' ev'' em''
  exact ⟨a,l,B.reverse,r,c.reverse,y,z,t.reverse,d.reverse,
    by simp only [f,g',List.append_assoc],hl,hr,el,er',eu,by rw [← em,em'',List.append_assoc],ev'',nz,by simpa using nt⟩

end Window

namespace Window

variable {Q R S T : Type} {p : Word} {H J G : Map} {b₀ d₀ : ℤ}

def Preserves (M : Chart Q) (s : ℕ) (H G J : Map) :=
  ∀ x, Inside s x → M.path (H (G x)) = M.path (J x)

/-- G expands a parent word to the current level. H and J are the maps
    used for observation at these two levels. The first step uses id and
    a power of h. Later steps keep the observation map fixed. -/
structure StepData (s K : ℕ) (p : Word) (g H G J : Map) (b d : ℤ) : Prop where
  hg : Morph s s K g
  hh : Morph s s K H
  lift : Morph s s K G
  cyc : Preserves (cycle p) s H G J
  scale : ∀ x, Inside s x → ∀ i j, (cycle p).path (J x) i j →
    b * mass g (H (G x)) = d * mass g (J x)
  pos : 0 < b
  ratio : b ≤ d

structure Tests (Q R : Type) where
  pre : Chart Q
  post : Chart R
  start : Q
  stop : R

def Keeps (M : Tests Q R) (s : ℕ) (H G J : Map) :=
  Preserves M.pre s H G J ∧ Preserves M.post s H G J

abbrev Tag (Q R : Type) (s : ℕ) (p : Word) :=
  Block s 1 × Block s 1 × Q × R × Fin p.length × Fin p.length

def Slice (M : Tests Q R) (g H : Map) (t : Tag Q R s p) (x : Word) (v : ℤ) (n : ℕ) :=
  ∃ a w c : Word, x = a ++ t.1.val ++ w ++ t.2.1.val ++ c ∧
    M.pre.path (H a) M.start t.2.2.1 ∧ M.post.path (H c) t.2.2.2.1 M.stop ∧
    (cycle p).path (H w) t.2.2.2.2.1 t.2.2.2.2.2 ∧ v = mass g (H w) ∧ n = w.length

lemma strip_guards {l r t : Word} (e : l ++ w ++ r = y ++ x ++ t)
    (h1 : l.length ≤ 1) (h2 : r.length ≤ 1) (ny : y ≠ []) (nt : t ≠ []) :
    ∃ z d, y = l ++ z ∧ t = d ++ r ∧ w = z ++ x ++ d := by
  have fy := List.length_pos_of_ne_nil ny
  have ft := List.length_pos_of_ne_nil nt
  have el := e
  rw [List.append_assoc,List.append_assoc y] at el
  obtain ⟨z,rfl⟩ := prefix_le el (by omega)
  obtain ⟨d,rfl⟩ := suffix_le e (by omega)
  refine ⟨z,d,rfl,rfl,?_⟩
  have ee : l ++ (w ++ r) = l ++ ((z ++ x ++ d) ++ r) := by
    simpa only [List.append_assoc] using e
  exact List.append_cancel_right (List.append_cancel_left ee)

lemma mass_limit (hg : Morph s s K g) (hh : Morph s s K H) (ix : Inside s x)
    (le : x.length ≤ K) : 0 ≤ mass g (H x) ∧ mass g (H x) ≤ (↑(K * (K * K)) : ℤ) := by
  have u := (hg.upper _ (hh.maps _ ix)).trans
    (Nat.mul_le_mul_left K ((hh.upper _ ix).trans (Nat.mul_le_mul_left K le)))
  have l := hg.lower _ (hh.maps _ ix)
  unfold mass
  omega

/-- Cut across the two guards together with the interior. The parent
    remembers the crossing letters and the endpoints of three paths. Any
    replacement with these data lifts using the same boundary fragments.
    Their contribution e to the mass is uniformly bounded. -/
lemma slice_step {M : Tests Q R} {t : Tag Q R s p} {v : ℤ} {n : ℕ}
    (sd : StepData s K p g H G J b₀ d₀) (keep : Keeps M s H G J)
    (ix : Inside s x) (sl : Slice M g H t (G x) v n) (big : 2*K < n) :
    ∃ (u : Tag Q R s p) (e v' : ℤ) (n' : ℕ),
      0 ≤ e ∧ e ≤ (↑(2 * (K * (K * K))) : ℤ) ∧
      Slice M g J u x v' n' ∧ b₀ * v = b₀ * e + d₀ * v' ∧
      ∀ y v'' n'', Inside s y → Slice M g J u y v'' n'' →
        ∃ V N, Slice M g H t (G y) V N ∧ b₀ * V = b₀ * e + d₀ * v'' ∧ N ≤ 2*K + K*n'' := by
  obtain ⟨a,w,c,eq,pre,post,cy,rfl,rfl⟩ := sl
  have eq' : G x = a ++ (t.1.val ++ w ++ t.2.1.val) ++ c := by
    simp only [eq,List.append_assoc]
  obtain ⟨A,l,B,r,C,Y,Z,U,V,f,hl,hr,el,er,ea,ew,ec,nz,nu⟩ :=
    two_cuts sd.lift ix eq' (by simp only [List.length_append]; omega)
  obtain ⟨z,d,ez,ed,ww⟩ := strip_guards ew t.1.property.2 t.2.1.property.2 nz nu
  rw [ez] at el
  rw [ed] at er
  have iz := (inside_parts (inside_parts (sd.lift.letter hl).1 el).2 rfl).2
  have idd := (inside_parts (inside_parts (sd.lift.letter hr).1 er).1 rfl).1
  have lz := (sd.lift.letter hl).2.2
  have ld := (sd.lift.letter hr).2.2
  rw [el,List.length_append,List.length_append] at lz
  rw [er,List.length_append,List.length_append] at ld
  have zz := mass_limit sd.hg sd.hh iz (by omega)
  have dd := mass_limit sd.hg sd.hh idd (by omega)
  have parts {a b c : Word} (i : Inside s (a ++ [l] ++ b ++ [r] ++ c)) :
      Inside s a ∧ Inside s b ∧ Inside s c := by
    refine ⟨fun k hk => i k ?_,fun k hk => i k ?_,fun k hk => i k ?_⟩ <;> simp [hk]
  obtain ⟨ia,ib,ic⟩ := parts (f ▸ ix)
  rw [ea,sd.hh.app,M.pre.join,keep.1 _ ia] at pre
  rw [ec,sd.hh.app,M.post.join,keep.2 _ ic] at post
  rw [ww,sd.hh.app,sd.hh.app,(cycle p).join] at cy
  obtain ⟨i,pi,py⟩ := pre
  obtain ⟨j,pv,pj⟩ := post
  obtain ⟨k,ck,cd⟩ := cy
  rw [(cycle p).join,sd.cyc _ ib] at ck
  obtain ⟨m,cz,cm⟩ := ck
  let L' : Block s 1 := ⟨[l],by simp [Seed,Inside,hl]⟩
  let R' : Block s 1 := ⟨[r],by simp [Seed,Inside,hr]⟩
  refine ⟨(L',R',i,j,m,k),mass g (H z) + mass g (H d),_,_,
    by omega,by omega,⟨A,B,C,f,pi,pj,cm,rfl,rfl⟩,?_,?_⟩
  · rw [ww,sd.hh.app,sd.hh.app,mass_app sd.hg,mass_app sd.hg]
    linear_combination sd.scale _ ib m k cm
  · rintro y _ _ iy ⟨a',w',c',ey,pa,pc,pw,rfl,rfl⟩
    change y = a' ++ [l] ++ w' ++ [r] ++ c' at ey
    obtain ⟨ia',iw',ic'⟩ := parts (ey ▸ iy)
    refine ⟨_,_,⟨G a' ++ Y,z ++ G w' ++ d,V ++ G c',?_,?_,?_,?_,rfl,rfl⟩,?_,?_⟩
    · simp only [ey,sd.lift.app,el,er,List.append_assoc]
    · rw [sd.hh.app,M.pre.join,keep.1 _ ia']
      exact ⟨i,pa,py⟩
    · rw [sd.hh.app,M.post.join,keep.2 _ ic']
      exact ⟨j,pv,pc⟩
    · rw [sd.hh.app,sd.hh.app,(cycle p).join]
      refine ⟨k,?_,cd⟩
      rw [(cycle p).join,sd.cyc _ iw']
      exact ⟨m,cz,pw⟩
    · rw [sd.hh.app,sd.hh.app,mass_app sd.hg,mass_app sd.hg]
      linear_combination sd.scale _ iw' m k pw
    · rw [List.length_append,List.length_append]
      have := sd.lift.upper _ iw'
      omega

end Window

namespace Window

variable {Q R S T : Type} {p : Word} {H J : Map} {b₀ d₀ : ℤ}
variable {M : Tests Q R} {N : Tests S T}

def slack (K : ℕ) := 2 * (K * (K * K))
abbrev Carry (K : ℕ) := ↥(Set.Icc (-(slack K : ℤ)) (slack K : ℤ))
abbrev Pair (Q R S T : Type) (s K : ℕ) (p : Word) :=
  Tag Q R s p × Tag S T s p × Carry K

def Joint (M : Tests Q R) (N : Tests S T) (h g H : Map) (A B : Word)
    (t : Pair Q R S T s K p) (m n : ℕ) :=
  ∃ (i j a b : ℕ) (v w : ℤ), Slice M g H t.1 (h^[i] A) v a ∧
    Slice N g H t.2.1 (h^[j] B) w b ∧ v - w = t.2.2.val ∧ m = i+j ∧ n = min a b

/-- The difference of the two interior masses stays bounded under descent.
    The initial difference is zero. After that the slope is at least two. -/
lemma carry_limit {b d e f v w x y : ℤ} {c : Carry K}
    (pb : 0 < b) (inc : 2*b ≤ d ∨ (b ≤ d ∧ c.val = 0))
    (he : 0 ≤ e) (ue : e ≤ (slack K : ℤ)) (hf : 0 ≤ f) (uf : f ≤ (slack K : ℤ))
    (ev : b*v = b*e + d*x) (ew : b*w = b*f + d*y) (eq : v-w = c.val) :
    x-y ∈ Set.Icc (-(slack K : ℤ)) (slack K : ℤ) := by
  obtain ⟨cl,cu⟩ := c.property
  have ee : d * (x-y) = b * (c.val - e + f) := by
    linear_combination -ev + ew + b * eq
  have nn : 0 ≤ (slack K : ℤ) := by positivity
  have hd : 0 < d := by rcases inc with h | h <;> omega
  have aux (a : ℤ) (ha : a ≤ (slack K : ℤ)) (hz : c.val = 0 → a ≤ 0) :
      b * (a + (slack K : ℤ)) ≤ d * (slack K : ℤ) := by
    rcases inc with h | ⟨h,z⟩
    · calc
        _ ≤ b * (2 * (slack K : ℤ)) := mul_le_mul_of_nonneg_left (by omega) pb.le
        _ = 2*b * (slack K : ℤ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h nn
    · exact (mul_le_mul_of_nonneg_left (show a + (slack K : ℤ) ≤ slack K by
        have := hz z; omega) pb.le).trans (mul_le_mul_of_nonneg_right h nn)
  constructor
  · apply le_of_mul_le_mul_left _ hd
    rw [ee,mul_neg]
    have lb := (mul_le_mul_of_nonneg_left (show -(c.val - e + f) ≤ -c.val + slack K by omega)
      pb.le).trans (aux (-c.val) (by omega) (by intro z; omega))
    rw [mul_neg] at lb
    omega
  · apply le_of_mul_le_mul_left _ hd
    rw [ee]
    exact (mul_le_mul_of_nonneg_left (by omega : c.val - e + f ≤ c.val + slack K)
      pb.le).trans (aux c.val cu (by intro z; omega))

def baseSize (K : ℕ) := 2*K + K*K
def raiseSize (K n : ℕ) := 2*K + K*n

lemma joint_step {t : Pair Q R S T s K p} {m n k : ℕ}
    (hh : Morph s s L h) (ha : Seed s K A) (hb : Seed s K B)
    (sd : StepData s K p g H (h^[k]) J b₀ d₀)
    (km : Keeps M s H (h^[k]) J) (kn : Keeps N s H (h^[k]) J)
    (inc : 2*b₀ ≤ d₀ ∨ t.2.2.val = 0)
    (jnt : Joint M N h g H A B t m n) (big : baseSize K < n) :
    ∃ u : Pair Q R S T s K p,
      (∃ m' n', m = k+k+m' ∧ Joint M N h g J A B u m' n') ∧
      ∀ m' n', Joint M N h g J A B u m' n' →
        ∃ m'' n'', Joint M N h g H A B t m'' n'' ∧ n'' ≤ raiseSize K n' := by
  obtain ⟨i,j,a,b,v,w,sa,sb,eq,rfl,rfl⟩ := jnt
  unfold baseSize at big
  have large {P U : Type} {F : Tests P U} {t' : Tag P U s p}
      {C : Word} {l r : ℕ} {z : ℤ} (hc : Seed s K C)
      (f : Slice F g H t' (h^[l] C) z r) (lr : K*K < r) : k ≤ l := by
    by_contra! lt
    obtain ⟨a',x,c,ex,_,_,_,_,rfl⟩ := f
    have lo := (hh.iter (k-l)).lower _ ((hh.iter l).maps _ hc.1)
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel lt.le] at lo
    have up := lo.trans (sd.lift.seed hc).2
    rw [ex] at up
    simp only [List.length_append] at up
    omega
  obtain ⟨i',rfl⟩ := Nat.exists_eq_add_of_le (large ha sa (by omega))
  obtain ⟨j',rfl⟩ := Nat.exists_eq_add_of_le (large hb sb (by omega))
  rw [Function.iterate_add_apply] at sa sb
  obtain ⟨u,e,x,r,he,ue,sx,ev,back⟩ := slice_step sd km ((hh.iter i').maps _ ha.1) sa (by omega)
  obtain ⟨u',f,y,r',hf,uf,sy,ew,back'⟩ := slice_step sd kn ((hh.iter j').maps _ hb.1) sb (by omega)
  have limit := carry_limit (c := t.2.2) sd.pos (inc.imp_right fun z => ⟨sd.ratio,z⟩)
    he ue hf uf ev ew eq
  refine ⟨(u,u',⟨x-y,limit⟩),⟨i'+j',_,by omega,i',j',r,r',x,y,sx,sy,rfl,rfl,rfl⟩,?_⟩
  rintro _ _ ⟨i,j,c,d,z,z',sz,sz',ez,rfl,rfl⟩
  change z-z' = x-y at ez
  obtain ⟨V,a',pa,ea,la⟩ := back _ _ _ ((hh.iter i).maps _ ha.1) sz
  obtain ⟨W,b',pb,eb,lb⟩ := back' _ _ _ ((hh.iter j).maps _ hb.1) sz'
  rw [← Function.iterate_add_apply] at pa pb
  refine ⟨_,_,⟨_,_,_,_,_,_,pa,pb,?_,rfl,rfl⟩,?_⟩
  · rw [← eq]
    apply mul_left_cancel₀ sd.pos.ne'
    linear_combination ea - eb - ev + ew + d₀ * ez
  · unfold raiseSize
    rcases le_total c d with le|le
    · rw [min_eq_left le]
      exact (min_le_left ..).trans la
    · rw [min_eq_right le]
      exact (min_le_right ..).trans lb

end Window

namespace Window

variable {Q R S T : Type} {p : Word} {M : Tests Q R} {N : Tests S T}

def budget (K r : ℕ) := (baseSize K + K + 1) ^ (r+1)

lemma budget_le {r t : ℕ} (le : r ≤ t) : budget K r ≤ budget K t :=
  Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ le)

lemma budget_base (K r : ℕ) : baseSize K ≤ budget K r := by
  apply le_trans _ (budget_le (K := K) (Nat.zero_le r))
  simp [budget]
  omega

lemma budget_next {r n : ℕ} (le : n ≤ budget K r) : raiseSize K n ≤ budget K (r+1) := by
  have pos : 0 < budget K r := by unfold budget; positivity
  have eq : budget K (r+1) = (baseSize K + K + 1) * budget K r := pow_succ' _ _
  rw [eq,add_mul,add_mul]
  have sm : 2*K ≤ baseSize K * budget K r :=
    (Nat.le_add_right _ (K*K)).trans (Nat.le_mul_of_pos_right _ pos)
  have mul := Nat.mul_le_mul_left K le
  unfold raiseSize
  omega

/-- Saturate the set of states admitting a witness below a length bound.
    At the first plateau induction on the sum of exponents shows that every
    realizable state has already appeared. -/
lemma finite_pump [Fintype Q] (F : Q → ℕ → ℕ → Prop)
    (step : ∀ q m n, F q m n → baseSize K < n →
      ∃ u, (∃ m' n', m' < m ∧ F u m' n') ∧
      ∀ m' n', F u m' n' → ∃ a b, F q a b ∧ b ≤ raiseSize K n') :
    ∀ q m n, F q m n → ∃ a b, F q a b ∧ b ≤ budget K (Fintype.card Q) := by
  classical
  let U := fun r => Finset.univ.filter (fun q => ∃ a b, F q a b ∧ b ≤ budget K r)
  have mono {i j : ℕ} (le : i ≤ j) : U i ⊆ U j := by
    intro q hq
    obtain ⟨a,b,f,lb⟩ := (Finset.mem_filter.mp hq).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,b,f,lb.trans (budget_le le)⟩
  have sat : ∃ r ≤ Fintype.card Q, U (r+1) ⊆ U r := by
    by_contra fail
    have large (r : ℕ) (lr : r ≤ Fintype.card Q + 1) : r ≤ (U r).card := by
      induction r with
      | zero => omega
      | succ r ih =>
        have lt : U r ⊂ U (r+1) :=
          ⟨mono (by omega),fun sub => fail ⟨r,by omega,sub⟩⟩
        exact (ih (by omega)).trans_lt (Finset.card_lt_card lt)
    exact Nat.not_succ_le_self _ ((large _ le_rfl).trans (Finset.card_le_univ _))
  obtain ⟨r,hr,sat⟩ := sat
  have all (m : ℕ) : ∀ q n, F q m n → q ∈ U r := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro q n f
      by_cases small : n ≤ baseSize K
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,m,n,f,small.trans (budget_base _ _)⟩
      obtain ⟨u,⟨i,j,lt,f'⟩,lift⟩ := step q m n f (by omega)
      obtain ⟨a,b,fa,lb⟩ := (Finset.mem_filter.mp (ih i lt u j f')).2
      obtain ⟨c,d,fc,ld⟩ := lift _ _ fa
      exact sat (Finset.mem_filter.mpr ⟨Finset.mem_univ _,c,d,fc,ld.trans (budget_next lb)⟩)
  exact fun q m n f => (Finset.mem_filter.mp (mono hr (all m q n f))).2

def tags (K : ℕ) := K * (K * (K * (K * (K * K))))
def records (K : ℕ) := tags K * (tags K * (2 * slack K + 1))
def threshold (K : ℕ) := budget K (records K + 1)

lemma card_tags [Fintype Q] [Fintype R] [Fintype (Block s 1)]
    (hs : s+1 ≤ K) (hp : p.length ≤ K) (hq : Fintype.card Q ≤ K)
    (hr : Fintype.card R ≤ K) : Fintype.card (Tag Q R s p) ≤ tags K := by
  have hc : Fintype.card (Block s 1) ≤ K := by
    apply le_trans _ hs
    simpa [Fintype.card_fun] using
      Fintype.card_le_of_injective (code (s := s) (D := 1)) injective
  simp only [Tag,Fintype.card_prod,Fintype.card_fin,tags]
  gcongr

lemma pair_bound [Fintype Q] [Fintype R] [Fintype S] [Fintype T] [Fintype (Block s 1)]
    (hs : s+1 ≤ K) (hp : p.length ≤ K)
    (hq : Fintype.card Q ≤ K) (hr : Fintype.card R ≤ K)
    (hu : Fintype.card S ≤ K) (ht : Fintype.card T ≤ K) :
    Fintype.card (Pair Q R S T s K p) ≤ records K := by
  have hc : Fintype.card (Carry K) ≤ 2 * slack K + 1 := by
    have := Int.card_fintype_Icc_of_le (a := -(slack K : ℤ)) (b := (slack K : ℤ)) (by omega)
    unfold Carry
    omega
  have bound := Nat.mul_le_mul (card_tags hs hp hq hr) (Nat.mul_le_mul (card_tags hs hp hu ht) hc)
  simpa only [Pair,Tag,records,Fintype.card_prod] using bound

lemma pump [Fintype Q] [Fintype R] [Fintype S] [Fintype T]
    {i k m n : ℕ} {t : Pair Q R S T s K p} {b d : ℤ}
    (hh : Morph s s L h) (ha : Seed s K A) (hb : Seed s K B)
    (hs : s+1 ≤ K) (hp : p.length ≤ K)
    (hq : Fintype.card Q ≤ K) (hr : Fintype.card R ≤ K)
    (hu : Fintype.card S ≤ K) (ht : Fintype.card T ≤ K)
    (hi : Morph s s K (h^[i])) (hk : 0 < k)
    (sd : StepData s K p g (h^[i]) (h^[k]) (h^[i]) b d)
    (km : Keeps M s (h^[i]) (h^[k]) (h^[i])) (kn : Keeps N s (h^[i]) (h^[k]) (h^[i]))
    (inc : 2*b ≤ d) (zero : t.2.2.val = 0) (hit : Joint M N h g id A B t m n) :
    ∃ a c, Joint M N h g id A B t a c ∧ c ≤ threshold K := by
  let _ := finiteBlocks s 1
  by_cases sm : n ≤ baseSize K
  · exact ⟨_,_,hit,sm.trans (budget_base ..)⟩
  have init : StepData s K p g id (h^[i]) (h^[i]) 1 1 :=
    ⟨sd.hg,(hh.iter 0).weaken (by simp; omega),hi,fun _ _ => rfl,
      fun _ _ _ _ _ => rfl,by decide,le_rfl⟩
  obtain ⟨u,⟨x,y,_,f⟩,back⟩ := joint_step hh ha hb init
    ⟨fun _ _ => rfl,fun _ _ => rfl⟩ ⟨fun _ _ => rfl,fun _ _ => rfl⟩
    (Or.inr zero) hit (by omega)
  have res := finite_pump (K := K) (fun q : Pair Q R S T s K p =>
    Joint M N h g (h^[i]) A B q) (by
      intro q l r j big
      obtain ⟨v,⟨a,c,eq,fv⟩,lift⟩ := joint_step hh ha hb sd km kn (Or.inl inc) j big
      exact ⟨v,⟨a,c,by omega,fv⟩,lift⟩) u x y f
  obtain ⟨a,c,j,le⟩ := res
  obtain ⟨a',c',j',lc⟩ := back _ _ j
  exact ⟨_,_,j',lc.trans (budget_next (le.trans (budget_le (pair_bound hs hp hq hr hu ht))))⟩

end Window

namespace Window

variable {Q R S T : Type} {p : Word}

lemma grows (hh : Morph s s L h) (hp : Persistent s h) (ip : Inside s p)
    (nf : ¬ Fixed h p) (k : ℕ) : p.length + k ≤ (h^[k] p).length := by
  unfold Fixed at nf
  push Not at nf
  obtain ⟨a,ha,na⟩ := nf
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    obtain ⟨u,v,e⟩ := List.mem_iff_append.mp (hp.occurs hh ip ha k)
    have ix := (hh.iter k).maps _ ip
    have lu := hh.lower _ (inside_parts ix e).1
    have lv := hh.lower v (fun b hb => ix b (by rw [e]; simp [hb]))
    have la := marker_growth hp (ip a ha) na
    rw [Function.iterate_succ_apply',e,hh.app,cons_image hh]
    rw [e,List.length_append,List.length_cons] at ih
    simp only [List.length_append]
    omega

def powerCap (n : ℕ) := (states n n)^5 * n
def huge (n : ℕ) := (n+1)^powerCap n + n + 1

abbrev Obs (Q : Type) (s : ℕ) := Fin s → Q → Q → Prop

lemma obs_le [Fintype Q] [DecidableEq Q] {n : ℕ} (hs : s ≤ n) (hq : Fintype.card Q ≤ n) :
    Fintype.card (Obs Q s) ≤ states n n := by
  simp only [Obs,Fintype.card_fun,Fintype.card_fin,Fintype.card_prop,states]
  exact (Nat.pow_le_pow_left ((Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2) hq)
    _).trans (Nat.pow_le_pow_right (by positivity) hq)) _).trans (Nat.pow_le_pow_right (by positivity) hs)

lemma extend_obs (M : Chart Q) (hh : Morph s s L h) {m l : ℕ}
    (e : observation M s h m = observation M s h l) (k : ℕ) :
    observation M s h (m+k) = observation M s h (l+k) := by
  funext a
  unfold observation
  rw [Function.iterate_add_apply,Function.iterate_add_apply]
  exact same M hh e ((hh.iter k).maps _ (show Inside s [a.val] by simp [Inside]))

lemma keep_obs (M : Chart Q) (hh : Morph s s L h) {m k : ℕ}
    (e : observation M s h m = observation M s h (m+k)) :
    Preserves M s (h^[m]) (h^[k]) (h^[m]) := by
  intro x ix
  rw [← Function.iterate_add_apply]
  exact same M hh e.symm ix

set_option maxHeartbeats 800000 in
/-- Sample all five transition tables at multiples of the period length.
    A repeated observation then gives a step long enough to double the
    length of any period containing a growing letter. -/
lemma repeat_tests [Fintype Q] [Fintype R] [Fintype S] [Fintype T] {n : ℕ}
    (M : Tests Q R) (N : Tests S T) (hh : Morph s s L h)
    (hs : s ≤ n) (hp : p.length ≤ n)
    (hq : Fintype.card Q ≤ n) (hr : Fintype.card R ≤ n)
    (hu : Fintype.card S ≤ n) (ht : Fintype.card T ≤ n) :
    ∃ i k : ℕ, p.length ≤ k ∧ i+k ≤ powerCap n ∧
      Keeps M s (h^[i]) (h^[k]) (h^[i]) ∧ Keeps N s (h^[i]) (h^[k]) (h^[i]) ∧
      Preserves (cycle p) s (h^[i]) (h^[k]) (h^[i]) := by
  classical
  let _ : Fintype (Obs Q s) := inferInstance
  let _ : Fintype (Obs R s) := inferInstance
  let _ : Fintype (Obs S s) := inferInstance
  let _ : Fintype (Obs T s) := inferInstance
  let _ : Fintype (Obs (Fin p.length) s) := inferInstance
  let f : ℕ → (Obs Q s × Obs R s × Obs S s × Obs T s × Obs (Fin p.length) s) := fun t =>
    (observation M.pre s h (t*p.length), observation M.post s h (t*p.length),
     observation N.pre s h (t*p.length), observation N.post s h (t*p.length),
     observation (cycle p) s h (t*p.length))
  have step (a b : ℕ) (e : f a = f b) : f (a+1) = f (b+1) := by
    simp only [f,Prod.mk.injEq,Nat.succ_mul] at e ⊢
    exact ⟨extend_obs _ hh e.1 _,extend_obs _ hh e.2.1 _,extend_obs _ hh e.2.2.1 _,
      extend_obs _ hh e.2.2.2.1 _,extend_obs _ hh e.2.2.2.2 _⟩
  obtain ⟨a,lt,ea⟩ := finite_orbit f step (Fintype.card (Obs Q s × Obs R s × Obs S s × Obs T s × Obs (Fin p.length) s))
  have card : Fintype.card (Obs Q s × Obs R s × Obs S s × Obs T s × Obs (Fin p.length) s) ≤ (states n n)^5 := by
    have fifth (a : ℕ) : a^5 = a * (a * (a * (a * a))) := by ring
    simp only [Fintype.card_prod,fifth]
    have lp : Fintype.card (Fin p.length) ≤ n := by simpa using hp
    exact Nat.mul_le_mul (obs_le hs hq) (Nat.mul_le_mul (obs_le hs hr)
      (Nat.mul_le_mul (obs_le hs hu) (Nat.mul_le_mul (obs_le hs ht)
        (obs_le hs lp))))
  let k := (Fintype.card (Obs Q s × Obs R s × Obs S s × Obs T s × Obs (Fin p.length) s) - a)*p.length
  have sum : a*p.length+k = Fintype.card (Obs Q s × Obs R s × Obs S s × Obs T s × Obs (Fin p.length) s) * p.length := by
    unfold k
    rw [← Nat.add_mul,Nat.add_sub_of_le lt.le]
  refine ⟨a*p.length,k,Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt lt),
    sum.le.trans (Nat.mul_le_mul card hp),?_⟩
  simp only [f,Prod.mk.injEq] at ea
  rw [← sum] at ea
  exact ⟨⟨keep_obs _ hh ea.1,keep_obs _ hh ea.2.1⟩,
    ⟨keep_obs _ hh ea.2.2.1,keep_obs _ hh ea.2.2.2.1⟩,keep_obs _ hh ea.2.2.2.2⟩

lemma power_morph {n : ℕ} (hh : Morph s s L h) (hl : L ≤ n) (hi : i ≤ powerCap n) :
    Morph s s (huge n) (h^[i]) := by
  apply (hh.iter i).weaken
  have := (Nat.pow_le_pow_left (show L ≤ n+1 by omega) i).trans
    (Nat.pow_le_pow_right (by omega) hi)
  unfold huge
  omega

lemma scale_data {n : ℕ} (hh : Morph s s L h) (hl : L ≤ n)
    (ps : Persistent s h) (ip : Inside s p) (nf : ¬ Fixed h p)
    (pos : 0 < p.length) (pk : p.length ≤ k) (hi : i+k ≤ powerCap n)
    (cy : Preserves (cycle p) s (h^[i]) (h^[k]) (h^[i])) :
    ∃ b d : ℤ, 2*b ≤ d ∧ StepData s (huge n) p (h^[k]) (h^[i]) (h^[k]) (h^[i]) b d := by
  have hg := power_morph hh hl (show k ≤ powerCap n by omega)
  have big := grows hh ps ip nf k
  refine ⟨p.length,(h^[k] p).length,by omega,hg,power_morph hh hl (by omega),hg,cy,?_,by omega,by omega⟩
  intro x ix a b e
  have ec : h^[i] (h^[k] x) = h^[k] (h^[i] x) := by
    rw [← Function.iterate_add_apply,← Function.iterate_add_apply,Nat.add_comm]
  have f : (cycle p).path (h^[i] (h^[k] x)) a b := by rw [cy _ ix]; exact e
  rw [ec] at f ⊢
  exact mass_scale hg e f

end Window

namespace Window

variable {Q R S T : Type} {p : Word}

def Occ (P U : Word → Prop) (h : Map) (A w : Word) :=
  ∃ (i : ℕ) (a b : Word), h^[i] A = a ++ w ++ b ∧ P a ∧ U b

/-- Apply the bounded-state argument with empty guards and equal masses.
    At the end equal mass and equal phases force the same word on both sides. -/
lemma shrink_period [Fintype Q] [Fintype R] [Fintype S] [Fintype T]
    {n : ℕ} {P U V W : Word → Prop} (hh : Morph s s L h) (ps : Persistent s h)
    (ha : Seed s n A) (hb : Seed s n B) (hs : s ≤ n) (hl : L ≤ n)
    (ip : Inside s p) (nf : ¬ Fixed h p) (hp : p.length ≤ n)
    (q : Reads Q P) (r : Reads R U) (u : Reads S V) (t : Reads T W)
    (hq : Fintype.card Q ≤ n) (hr : Fintype.card R ≤ n)
    (hu : Fintype.card S ≤ n) (ht : Fintype.card T ≤ n)
    (cy : ∃ i j, (cycle p).path w i j)
    (oa : Occ P U h A w) (ob : Occ V W h B w) :
    ∃ z, Occ P U h A z ∧ Occ V W h B z ∧ z.length ≤ threshold (huge n) := by
  obtain ⟨q,I,J,eq⟩ := q
  obtain ⟨r,I',J',er⟩ := r
  obtain ⟨u,D,E,eu⟩ := u
  obtain ⟨t,D',E',et⟩ := t
  obtain ⟨l,m,wm⟩ := cy
  obtain ⟨i,a,c,ea,pa,pc⟩ := oa
  obtain ⟨j,b,d,eb,pb,pd⟩ := ob
  obtain ⟨a₁,a₂,ha₁,ma,ha₂⟩ := (eq _).mp pa
  obtain ⟨b₁,b₂,hb₁,mb,hb₂⟩ := (eu _).mp pb
  obtain ⟨c₁,c₂,hc₁,mc,hc₂⟩ := (er _).mp pc
  obtain ⟨d₁,d₂,hd₁,md,hd₂⟩ := (et _).mp pd
  let M : Tests Q R := ⟨q,r,a₁,c₂⟩
  let N : Tests S T := ⟨u,t,b₁,d₂⟩
  have pos : 0 < p.length := Nat.zero_lt_of_lt l.isLt
  obtain ⟨e,k,pk,le,km,kn,cy⟩ := repeat_tests M N hh hs hp hq hr hu ht
  obtain ⟨f,g,inc,sd⟩ := scale_data hh hl ps ip nf pos pk le cy
  have nk : n+1 ≤ huge n := by unfold huge; omega
  have nk' : n ≤ huge n := by omega
  have ha' : Seed s (huge n) A := ⟨ha.1,ha.2.trans nk'⟩
  have hb' : Seed s (huge n) B := ⟨hb.1,hb.2.trans nk'⟩
  let o : Block s 1 := empty s 1
  let key : Pair Q R S T s (huge n) p :=
    ((o,o,a₂,c₁,l,m),(o,o,b₂,d₁,l,m),⟨0,by constructor <;> simp⟩)
  have hit : Joint M N h (h^[k]) id A B key (i+j) w.length := by
    refine ⟨i,j,w.length,w.length,mass (h^[k]) w,mass (h^[k]) w,
      ⟨a,w,c,?_,ma,mc,wm,rfl,rfl⟩,⟨b,w,d,?_,mb,md,wm,rfl,rfl⟩,sub_self _,rfl,(min_self _).symm⟩
    · simpa only [key,o,empty,List.append_nil] using ea
    · simpa only [key,o,empty,List.append_nil] using eb
  obtain ⟨_,_,⟨i',j',_,_,_,_,⟨a',x,c',ea',ma',mc',mx,rfl,rfl⟩,
      ⟨b',y,d',eb',mb',md',my,rfl,rfl⟩,same,_,rfl⟩,bound⟩ :=
    pump hh ha' hb' (by omega) (hp.trans nk') (hq.trans nk') (hr.trans nk')
      (hu.trans nk') (ht.trans nk') sd.hh (by omega) sd km kn inc rfl hit
  have big := grows hh ps ip nf k
  have eqm : mass (h^[k]) x = mass (h^[k]) y := sub_eq_zero.mp same
  have equal := mass_unique (hh.iter k) (p := p) (i := l) (j := m) (x := x) (y := y)
    mx my (by omega) eqm
  subst y
  simp only [key,o,empty,List.append_nil] at ea' eb'
  exact ⟨x,⟨i',a',c',ea',(eq _).mpr ⟨a₁,a₂,ha₁,ma',ha₂⟩,(er _).mpr ⟨c₁,c₂,hc₁,mc',hc₂⟩⟩,
    ⟨j',b',d',eb',(eu _).mpr ⟨b₁,b₂,hb₁,mb',hb₂⟩,(et _).mpr ⟨d₁,d₂,hd₁,md',hd₂⟩⟩,
    by simpa only [min_self] using bound⟩

lemma backwards {P : Word → Prop} (hP : Reads Q P) : Reads Q (fun x => P x.reverse) := by
  obtain ⟨q,I,J,e⟩ := hP
  let r : Chart Q := ⟨fun x i j => q.path x.reverse j i,by
    intro x y i j
    rw [List.reverse_append,q.join]
    exact exists_congr fun _ => and_comm⟩
  refine ⟨r,J,I,fun x => ?_⟩
  change P x.reverse ↔ _
  rw [e]
  exact ⟨fun ⟨i,j,hi,h,hj⟩ => ⟨j,i,hj,h,hi⟩,fun ⟨i,j,hi,h,hj⟩ => ⟨j,i,hj,h,hi⟩⟩

end Window

namespace Window

lemma cut_period {N : ℕ} (per : PeriodicMiddle N w) (iw : Inside s w)
    (tw : Tight h (2*L) w) (big : 3*N+2*L < w.length) :
    ∃ a x c p : Word, w = a ++ x ++ c ∧ a.length = N ∧ c.length = N ∧
      0 < N ∧ Inside s p ∧ ¬ Fixed h p ∧ p.length ≤ N ∧
      ∃ i j, (cycle p).path x i j := by
  obtain ⟨r,k,le,pos,step⟩ := per
  let a := w.take N
  let x := (w.drop N).take (w.length-N-N)
  let c := (w.drop N).drop (w.length-N-N)
  have eq : w = a ++ x ++ c := by
    unfold a x c
    rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  have la : a.length = N := by unfold a; rw [List.length_take]; omega
  have lx : x.length = w.length-N-N := by unfold x; rw [List.length_take,List.length_drop]; omega
  have lc : c.length = N := by unfold c; rw [List.length_drop,List.length_drop]; omega
  have atx (j : ℕ) (hj : j < x.length) : w[N+j]? = x[j]? := by
    conv => lhs; rw [eq,List.append_assoc,List.getElem?_append_right (by omega)]
    rw [la,Nat.add_sub_cancel_left,List.getElem?_append_left hj]
  have perx : x.HasPeriod k := by
    rw [List.hasPeriod_iff_getElem?]
    intro j hj
    rw [← atx j (by omega),← atx (j+k) (by omega),← Nat.add_assoc]
    exact step _ (by omega) (by omega)
  obtain ⟨i,j,cy⟩ := per_path perx pos (by omega)
  have ix := (inside_parts (inside_parts iw eq).1 rfl).2
  refine ⟨a,x,c,x.take k,eq,la,lc,by omega,?_,?_,?_,i,j,cy⟩
  · exact fun l hl => ix l (List.mem_of_mem_take hl)
  · intro fixed
    have fx : Fixed h x := by
      intro l hl
      obtain ⟨t,ht,et⟩ := List.mem_iff_getElem.mp hl
      apply fixed
      exact List.mem_of_getElem? ((cy.2 t ht).symm.trans (by rw [List.getElem?_eq_getElem ht,et]))
    have := tw a x c eq fx
    omega
  · rw [List.length_take]; omega

def envelope (n : ℕ) := nodes n (width n n) + width n n + count n n + n + 2
def answerBound (n : ℕ) := 3*count n n + 2*n + threshold (huge (envelope n))

lemma reduce_hit {n : ℕ} (hs : s ≤ n) (hl : L ≤ n) (hh : Morph s s L h) (ps : Persistent s h)
    (ha : Seed s n A) (hb : Seed s n B) {p q : Node s (width s L)}
    {left right : Word → Prop} (pl : RegularOn (Node s (width s L)) left)
    (pr : RegularOn (Node s (width s L)) right)
    (hit : Hit s L h A B p q left right x y w)
    (per : PeriodicMiddle (count s L) w) (sep : Separate s h w)
    (big : 3*count s L + 2*L < w.length) :
    ∃ x y w, Hit s L h A B p q left right x y w ∧ w.length ≤ answerBound n := by
  let _ := finiteBlocks s (width s L)
  obtain ⟨px,py,i,j,_,a,b,ea,eb⟩ := hit
  have iw := (inside_parts (inside_parts ((hh.iter i).maps _ ha.1) ea).1 rfl).2
  obtain ⟨l,z,r,t,e,l1,l2,pos,it,nf,lt,cy⟩ := cut_period per iw (tight hh ps sep) big
  have c : count s L ≤ count n n := by unfold count; gcongr
  have wd := width_le hs hl
  have nd := count_nodes.trans (node_le hs hl)
  have en : n ≤ envelope n := by unfold envelope; omega
  have hn (d : Block s (width s L)) := d.property.2.trans wd
  let P := Cat left (· = p.1.val ++ l)
  let U := Cat (· = r ++ q.2.val.reverse) (fun _ => True)
  let V := Cat (fun _ => True) (· = p.2.val ++ l)
  let W := Cat (· = r ++ q.1.val.reverse) (fun u => right u.reverse)
  have first : Occ P U h A z :=
    ⟨i,x ++ (p.1.val ++ l),(r ++ q.2.val.reverse) ++ a,by simp only [ea,e,List.append_assoc],
      ⟨x,_,rfl,px,rfl⟩,⟨_,a,rfl,rfl,trivial⟩⟩
  have last : Occ V W h B z :=
    ⟨j,b ++ (p.2.val ++ l),(r ++ q.1.val.reverse) ++ y.reverse,
      by simp only [eb,e,List.reverse_append,List.append_assoc],
      ⟨b,_,rfl,trivial,rfl⟩,⟨_,y.reverse,rfl,rfl,by simpa using py⟩⟩
  have ha' : Seed s (envelope n) A := ⟨ha.1,ha.2.trans en⟩
  have hb' : Seed s (envelope n) B := ⟨hb.1,hb.2.trans en⟩
  have use := shrink_period (w := z) hh ps ha' hb' (hs.trans en) (hl.trans en) it nf
    (lt.trans (c.trans (by unfold envelope; omega)))
    (cat (regular pl) (literal (p.1.val ++ l))) (cat (literal (r ++ q.2.val.reverse)) anything)
    (cat anything (literal (p.2.val ++ l))) (cat (literal (r ++ q.1.val.reverse)) (backwards (regular pr)))
  have lP := hn p.1
  have lQ := hn q.1
  have lV := hn p.2
  have lT := hn q.2
  obtain ⟨z',⟨i',_,_,ea',⟨x',_,rfl,px',rfl⟩,⟨_,a',rfl,rfl,_⟩⟩,
    ⟨j',_,_,eb',⟨b',_,rfl,_,rfl⟩,⟨_,y',rfl,rfl,py'⟩⟩,lz⟩ :=
    use (by simp only [Fintype.card_sum,Fintype.card_fin,List.length_append,envelope]; omega)
      (by simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit,List.length_append,
        List.length_reverse,envelope]; omega)
      (by simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit,List.length_append,envelope]; omega)
      (by simp only [Fintype.card_sum,Fintype.card_fin,List.length_append,List.length_reverse,envelope]; omega)
      cy first last
  refine ⟨x',y'.reverse,l ++ z' ++ r,⟨px',py',i',j',?_,a',b',?_,?_⟩,?_⟩
  · intro nil
    have len := congrArg List.length nil
    simp only [List.length_append,List.length_nil] at len
    omega
  · simp only [ea',List.append_assoc]
  · simp only [eb',List.append_assoc,List.reverse_append,List.reverse_reverse]
  · unfold answerBound
    simp only [List.length_append]
    omega

lemma bounded : MiddleBound answerBound := by
  intro n s L hs hl h hh _ _ ps A B ha hb p q left right pl pr _ _ hit
  obtain ⟨x,y,w,hw,fit⟩ := hit
  by_cases le : w.length ≤ n ∨ w.length ≤ 3*count s L + 2*L
  · have c : count s L ≤ count n n := by unfold count; gcongr
    exact ⟨x,y,w,fit,by unfold answerBound; omega⟩
  rcases hw with h1 | h2
  · omega
  rcases h2 with h2 | ⟨per,sep⟩
  · omega
  exact reduce_hit hs hl hh ps ha hb pl pr fit per sep (by omega)

end Window

namespace Window

open Primrec in
lemma pr_threshold : Primrec threshold := by
  have p : Primrec₂ (fun x y : ℕ => x ^ y) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have two : Primrec (fun x : ℕ => 2*x) := nat_mul.comp (const 2) .id
  have sq : Primrec (fun x : ℕ => x*x) := nat_mul.comp .id .id
  have bs : Primrec baseSize := nat_add.comp two sq
  have sl : Primrec slack := nat_mul.comp (const 2) (nat_mul.comp .id sq)
  have tg : Primrec tags := nat_mul.comp .id (nat_mul.comp .id
    (nat_mul.comp .id (nat_mul.comp .id sq)))
  have recs : Primrec records := nat_mul.comp tg (nat_mul.comp tg (succ.comp (two.comp sl)))
  exact p.comp (succ.comp (nat_add.comp bs .id)) (succ.comp (succ.comp recs))

open Primrec in
lemma pr_huge : Primrec huge := by
  have p : Primrec₂ (fun x y : ℕ => x ^ y) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have st : Primrec (fun n => states n n) := p.comp (p.comp (p.comp (const 2) .id) .id) .id
  have pc : Primrec powerCap := nat_mul.comp (p.comp st (const 5)) .id
  exact succ.comp (nat_add.comp (p.comp succ pc) .id)

open Primrec in
lemma pr_answer : Primrec answerBound := by
  have p : Primrec₂ (fun x y : ℕ => x ^ y) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have a := p.comp succ pr_width
  have sq : Primrec (fun n : ℕ => n*n) := nat_mul.comp .id .id
  have c : Primrec (fun n => count n n) := nat_mul.comp sq sq
  have en : Primrec envelope := nat_add.comp (nat_add.comp (nat_add.comp
    (nat_add.comp (nat_mul.comp a a) pr_width) c) .id) (const 2)
  exact nat_add.comp (nat_add.comp (nat_mul.comp (const 3) c) (nat_mul.comp (const 2) .id))
    (pr_threshold.comp (pr_huge.comp en))

end Window

end Stack

end Alignment

end Reduction

end Overlap

open Overlap

theorem OMA.solution : type_of% @OMA.S_mo_250290.main := by
  apply Reduction.Alignment.Stack.Window.of_middle
  exact ⟨_,Reduction.Alignment.Stack.Window.pr_answer.to_comp,Reduction.Alignment.Stack.Window.bounded⟩
